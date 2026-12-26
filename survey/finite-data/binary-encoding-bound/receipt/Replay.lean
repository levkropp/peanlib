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
s 1
v n2
* 2 3
v n3
+ 4 5
v n4
= 6 7
v n0
+ 7 9
= 10 1
bot
imp 11 12
all 13
imp 14 12
= 2 0
v n1
= 17 7
imp 16 18
+ 1 9
= 20 2
imp 21 12
all 22
imp 23 12
s 3
+ 25 9
= 26 2
imp 27 12
all 28
imp 29 12
* 2 9
+ 31 3
v n5
= 32 33
imp 34 12
all 35
imp 36 12
imp 37 12
imp 30 38
imp 39 12
imp 24 40
imp 41 12
imp 19 42
imp 43 12
= 9 0
imp 16 45
s 17
+ 47 9
= 48 2
imp 49 12
all 50
imp 51 12
* 2 17
+ 53 9
= 54 33
imp 55 12
imp 52 56
imp 57 12
imp 58 12
all 59
imp 60 12
imp 24 61
imp 62 12
imp 46 63
imp 64 12
= 5 17
= 3 9
imp 67 12
imp 66 68
imp 69 12
imp 65 70
imp 44 71
imp 15 72
imp 8 73
all 74
all 75
all 76
all 77
all 78"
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
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
imp 190 99
imp 103 198
all 199
all 200
+ 51 1
= 202 5
imp 203 89
all 204
imp 205 89
imp 206 183
all 207
= 7 17
imp 209 89
all 210
imp 211 89
imp 186 212
all 213
all 214
s 122
+ 216 1
v n5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 216 5
+ 224 107
= 225 218
* 216 1
+ 227 17
= 228 218
imp 229 190
imp 226 230
imp 223 231
all 232
all 233
all 234
all 235
all 236
all 237
s 107
+ 239 1
= 240 218
imp 241 89
all 242
imp 243 89
* 122 107
+ 245 17
= 246 218
imp 247 89
imp 244 248
imp 249 89
= 7 218
imp 251 89
all 252
imp 253 89
* 122 5
+ 255 1
= 256 218
imp 257 89
imp 254 258
imp 259 89
= 107 5
= 17 1
imp 262 89
imp 261 263
imp 264 89
imp 260 265
imp 250 266
all 267
all 268
all 269
all 270
all 271
all 272
= 17 0
= 5 107
imp 274 275
= 202 107
imp 277 89
all 278
imp 279 89
= 155 107
imp 281 89
all 282
imp 283 89
* 107 1
+ 285 17
= 286 122
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 280 293
imp 294 89
imp 276 295
imp 296 89
= 1 107
imp 274 298
= 7 107
imp 300 89
all 301
imp 302 89
+ 285 5
= 304 122
imp 305 89
all 306
imp 307 89
imp 308 89
imp 303 309
imp 310 89
imp 280 311
imp 312 89
imp 299 313
imp 314 89
imp 315 99
imp 297 316
all 317
all 318
all 319
all 320
+ 69 1
= 322 107
imp 323 89
imp 303 324
imp 325 89
imp 326 315
all 327
all 328
all 329
all 330
= 5 0
imp 274 332
= 7 122
imp 334 89
all 335
imp 336 89
* 107 17
+ 338 1
= 339 122
imp 340 89
imp 337 341
imp 342 89
imp 343 89
all 344
imp 345 89
imp 280 346
imp 347 89
imp 333 348
imp 349 89
imp 274 177
+ 143 1
= 352 122
imp 353 89
imp 337 354
imp 355 89
imp 356 89
all 357
imp 358 89
imp 280 359
imp 360 89
imp 351 361
imp 362 89
imp 363 99
imp 350 364
all 365
all 366
all 367
all 368
imp 326 350
all 370
all 371
all 372
all 373
hyp
s 51
= 376 0
= 5 122
imp 377 378
= 202 376
imp 380 89
all 381
imp 382 89
= 155 376
imp 384 89
all 385
imp 386 89
* 376 1
+ 388 17
= 389 218
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 383 396
imp 397 89
imp 379 398
imp 399 89
= 107 122
imp 377 401
= 217 376
imp 403 89
all 404
imp 405 89
+ 388 122
= 407 218
imp 408 89
all 409
imp 410 89
imp 411 89
imp 406 412
imp 413 89
imp 383 414
imp 415 89
imp 402 416
imp 417 89
= 122 218
imp 377 419
+ 219 1
= 421 376
imp 422 89
all 423
imp 424 89
+ 388 218
v n6
= 426 427
imp 428 89
all 429
imp 430 89
imp 431 89
imp 425 432
imp 433 89
imp 383 434
imp 435 89
imp 420 436
imp 437 89
= 1 218
imp 377 439
= 7 376
imp 441 89
all 442
imp 443 89
+ 388 5
= 445 427
imp 446 89
all 447
imp 448 89
imp 449 89
imp 444 450
imp 451 89
imp 383 452
imp 453 89
imp 440 454
imp 455 89
= 122 1
imp 456 457
imp 438 458
= 5 427
imp 377 460
v n7
= 389 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 387 467
imp 468 89
imp 383 469
imp 470 89
imp 461 471
imp 472 89
= 1 427
imp 377 474
= 445 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 444 480
imp 481 89
imp 383 482
imp 483 89
imp 475 484
imp 485 89
imp 486 99
imp 473 487
all 488
= 5 462
imp 274 490
v n8
= 286 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 284 497
imp 498 89
imp 280 499
imp 500 89
imp 491 501
imp 502 89
= 1 462
imp 274 504
= 304 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 303 510
imp 511 89
imp 280 512
imp 513 89
imp 505 514
imp 515 89
imp 516 99
imp 503 517
all 518
all 519
spec 320 122 375
spec 520 376 521
spec 489 107 522
spec 459 5 523
* 376 17
+ 525 107
= 526 122
imp 527 89
imp 406 528
imp 529 89
* 376 107
+ 531 1
= 532 218
imp 533 89
imp 444 534
imp 535 89
imp 536 456
* 376 5
+ 538 1
= 539 427
imp 540 89
imp 444 541
imp 542 89
imp 543 486
all 544
= 322 462
imp 546 89
imp 303 547
imp 548 89
imp 549 516
all 550
all 551
spec 330 122 375
spec 552 376 553
spec 545 17 554
spec 537 107 555
= 123 51
imp 557 89
all 558
imp 559 89
+ 218 1
= 561 5
imp 562 89
all 563
imp 564 89
= 421 6
imp 566 89
all 567
imp 568 89
imp 565 569
spec 161 107 375
spec 570 51 571
mp 560 572 375
mp 406 375 573
mp 527 574 375
intro 575
mp 530 556 576
mp 418 524 577
mp 400 578 375
mp 261 375 579
imp 377 177
= 539 218
imp 582 89
imp 444 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 383 588
imp 589 89
imp 581 590
imp 591 89
imp 377 274
imp 536 89
all 594
imp 595 89
imp 383 596
imp 597 89
imp 593 598
imp 599 89
= 107 0
imp 377 601
* 376 122
+ 603 1
= 604 427
imp 605 89
imp 444 606
imp 607 89
imp 608 89
all 609
imp 610 89
imp 383 611
imp 612 89
imp 602 613
imp 614 89
imp 543 89
all 616
imp 617 89
imp 383 618
imp 619 89
imp 581 620
imp 621 89
= 107 1
imp 622 623
imp 615 624
imp 377 332
+ 525 1
= 627 462
imp 628 89
imp 444 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 383 634
imp 635 89
imp 626 636
imp 637 89
= 539 462
imp 639 89
imp 444 640
imp 641 89
imp 642 89
all 643
imp 644 89
imp 383 645
imp 646 89
imp 581 647
imp 648 89
imp 649 99
imp 638 650
all 651
= 339 492
imp 653 89
imp 337 654
imp 655 89
imp 656 89
all 657
imp 658 89
imp 280 659
imp 660 89
imp 333 661
imp 662 89
= 352 492
imp 664 89
imp 337 665
imp 666 89
imp 667 89
all 668
imp 669 89
imp 280 670
imp 671 89
imp 351 672
imp 673 89
imp 674 99
imp 663 675
all 676
all 677
spec 368 122 375
spec 678 376 679
spec 652 17 680
spec 625 1 681
imp 536 615
imp 543 638
all 684
imp 549 663
all 686
all 687
spec 373 122 375
spec 688 376 689
spec 685 17 690
spec 683 107 691
mp 530 692 576
mp 600 682 693
mp 592 694 375
mp 262 580 695
intro 696
intro 697
intro 698
intro 699
intro 700
gen 701
gen 702
gen 703
gen 704
gen 705
intro 706
= 0 17
= 0 1
imp 709 89
imp 206 710
spec 175 0 375
spec 711 17 712
= 202 6
imp 714 89
all 715
imp 716 89
= 202 154
imp 718 89
all 719
imp 720 89
imp 172 206
imp 721 722
= 202 17
imp 724 89
all 725
imp 726 89
imp 103 206
imp 727 728
all 729
spec 120 51 375
spec 730 179 731
spec 723 17 732
imp 97 717
spec 161 0 375
spec 734 1 735
spec 97 1 375
mp 97 736 737
mp 717 733 738
mp 303 375 375
intro 740
intro 741
mp 325 375 742
intro 743
dne 744
mp 303 739 745
mp 280 713 746
refl 17
law 748
subst 298 17 0 375 749
mp 708 747 750
intro 751
dne 752
intro 753
mp 333 375 754
spec 344 1 375
mp 326 756 375
intro 757
intro 758
mp 347 755 759
intro 760
intro 761
gen 762
gen 763
gen 764
gen 765
mp 374 707 766
intro 767
imp 274 89
mp 347 375 375
intro 770
intro 771
mp 349 375 772
intro 773
dne 774
imp 708 89
= 2 107
imp 777 89
all 778
imp 779 89
imp 710 206
imp 97 781
spec 196 0 375
spec 782 17 783
spec 97 17 375
mp 780 784 785
refl 0
law 787
subst 177 0 17 375 788
mp 274 375 789
intro 790
mp 776 786 791
mp 280 775 792
= 142 218
imp 794 89
imp 254 795
imp 796 89
imp 797 89
all 798
= 202 122
imp 800 89
all 801
imp 802 89
imp 601 332
imp 799 89
imp 803 805
imp 806 89
imp 804 807
mp 806 375 375
intro 809
intro 810
mp 808 375 811
intro 812
dne 813
= 0 107
imp 815 89
= 2 122
imp 817 89
all 818
imp 819 89
spec 782 107 783
spec 97 107 375
mp 820 821 822
subst 177 0 107 375 788
mp 601 375 824
intro 825
mp 816 823 826
mp 803 814 827
= 107 17
imp 829 173
= 155 218
imp 831 89
all 832
imp 833 89
+ 245 5
= 835 218
imp 836 89
imp 834 837
imp 838 89
= 240 427
imp 840 89
all 841
imp 842 89
* 218 122
+ 844 17
= 845 427
imp 846 89
imp 843 847
imp 848 89
= 7 427
imp 850 89
all 851
imp 852 89
* 218 107
+ 854 1
= 855 427
imp 856 89
imp 853 857
imp 858 89
= 122 107
imp 860 263
imp 861 89
imp 859 862
imp 849 863
= 217 462
imp 865 89
all 866
imp 867 89
* 427 218
+ 869 107
= 870 462
imp 871 89
imp 868 872
imp 873 89
= 7 462
imp 875 89
all 876
imp 877 89
* 427 5
+ 879 1
= 880 462
imp 881 89
imp 878 882
imp 883 89
= 218 5
imp 623 89
imp 885 886
imp 887 89
imp 884 888
imp 874 889
all 890
= 240 492
imp 892 89
all 893
imp 894 89
* 462 427
+ 896 17
= 897 492
imp 898 89
imp 895 899
imp 900 89
= 7 492
imp 902 89
all 903
imp 904 89
* 462 5
+ 906 1
= 907 492
imp 908 89
imp 905 909
imp 910 89
= 427 5
imp 912 263
imp 913 89
imp 911 914
imp 901 915
all 916
all 917
v n9
= 240 919
imp 920 89
all 921
imp 922 89
* 492 107
+ 924 17
= 925 919
imp 926 89
imp 923 927
imp 928 89
= 7 919
imp 930 89
all 931
imp 932 89
* 492 5
+ 934 1
= 935 919
imp 936 89
imp 933 937
imp 938 89
imp 939 265
imp 929 940
all 941
all 942
all 943
v n10
= 246 945
imp 946 89
imp 244 947
imp 948 89
= 256 945
imp 950 89
imp 254 951
imp 952 89
imp 953 265
imp 949 954
all 955
all 956
all 957
all 958
spec 272 218 375
spec 959 122 960
spec 944 107 961
spec 918 5 962
spec 891 17 963
spec 864 1 964
mp 839 965 375
mp 797 966 375
mp 829 375 375
intro 968
intro 969
mp 830 967 970
intro 971
dne 972
intro 973
mp 794 375 375
intro 975
intro 976
mp 796 375 977
intro 978
dne 979
mp 794 974 980
intro 981
mp 254 375 375
intro 983
intro 984
mp 796 375 985
intro 986
dne 987
mp 254 982 988
intro 989
mp 797 990 375
mp 829 375 991
intro 992
gen 993
mp 799 828 994
intro 995
dne 996
intro 997
mp 340 375 375
intro 999
intro 1000
mp 342 375 1001
intro 1002
dne 1003
mp 340 998 1004
intro 1005
mp 337 375 375
intro 1007
intro 1008
mp 342 375 1009
intro 1010
dne 1011
mp 337 1006 1012
intro 1013
mp 343 1014 375
mp 37 375 1015
intro 1016
gen 1017
mp 345 793 1018
intro 1019
dne 1020
mp 99 375 1021
intro 1022
= 1 5
mp 351 375 375
intro 1025
intro 1026
mp 362 375 1027
intro 1028
dne 1029
mp 274 1030 375
refl 1
law 1032
subst 1024 1 0 1031 1033
mp 333 375 375
intro 1035
intro 1036
mp 349 375 1037
intro 1038
dne 1039
mp 274 1040 375
subst 262 0 1 1034 1041
mp 99 375 1042
intro 1043
mp 769 1023 1044
intro 1045
dne 1046
intro 1047
intro 1048
gen 1049
gen 1050
gen 1051
gen 1052
mp 369 768 1053
intro 1054
mp 299 375 754
mp 303 375 745
spec 306 5 375
mp 323 375 375
intro 1059
intro 1060
mp 325 375 1061
intro 1062
dne 1063
mp 323 1058 1064
intro 1065
mp 308 1057 1066
intro 1067
intro 1068
mp 312 1056 1069
intro 1070
intro 1071
gen 1072
gen 1073
gen 1074
gen 1075
mp 331 1055 1076
intro 1077
= 240 122
imp 1079 89
all 1080
imp 1081 89
imp 1082 288
imp 1083 89
= 155 122
imp 1085 89
all 1086
imp 1087 89
* 122 1
+ 1089 17
= 1090 218
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 244 1092
imp 1098 89
imp 829 89
imp 99 1100
= 217 218
imp 1102 89
all 1103
imp 1104 89
+ 255 107
= 1106 218
imp 1107 89
imp 1105 1108
imp 1109 89
= 421 427
imp 1111 89
all 1112
imp 1113 89
* 218 17
+ 1115 122
= 1116 427
imp 1117 89
imp 1114 1118
imp 1119 89
* 218 5
+ 1121 1
= 1122 427
imp 1123 89
imp 853 1124
imp 1125 89
imp 457 89
imp 37 1127
imp 1128 89
imp 1126 1129
imp 1120 1130
s 427
+ 1132 1
= 1133 462
imp 1134 89
all 1135
imp 1136 89
* 427 107
+ 1138 218
= 1139 462
imp 1140 89
imp 1137 1141
imp 1142 89
= 218 1
imp 1144 89
imp 261 1145
imp 1146 89
imp 884 1147
imp 1143 1148
all 1149
* 462 122
+ 1151 17
= 1152 492
imp 1153 89
imp 895 1154
imp 1155 89
= 122 5
imp 1157 263
imp 1158 89
imp 911 1159
imp 1156 1160
all 1161
all 1162
spec 944 5 961
spec 1163 107 1164
spec 1150 1 1165
spec 1131 17 1166
mp 1110 1167 375
mp 1099 1168 375
mp 1101 1169 970
intro 1170
dne 1171
intro 1172
mp 244 375 375
mp 1091 1174 375
intro 1175
mp 1099 1173 1176
mp 829 375 1177
intro 1178
gen 1179
mp 1093 375 1180
intro 1181
dne 1182
intro 1183
mp 1094 375 375
intro 1185
intro 1186
mp 1096 375 1187
intro 1188
dne 1189
mp 1094 1184 1190
intro 1191
mp 1088 375 375
intro 1193
intro 1194
mp 1096 375 1195
intro 1196
dne 1197
mp 1088 1192 1198
intro 1199
imp 601 378
imp 803 1097
imp 1202 89
imp 1201 1203
mp 1202 375 375
intro 1205
intro 1206
mp 1204 375 1207
intro 1208
dne 1209
mp 803 1210 827
mp 1097 1200 1211
intro 1212
mp 1082 375 375
mp 287 1214 375
intro 1215
mp 1084 1213 1216
mp 37 375 1217
intro 1218
gen 1219
mp 289 375 1220
intro 1221
dne 1222
intro 1223
mp 290 375 375
intro 1225
intro 1226
mp 292 375 1227
intro 1228
dne 1229
mp 290 1224 1230
intro 1231
mp 284 375 375
intro 1233
intro 1234
mp 292 375 1235
intro 1236
dne 1237
mp 284 1232 1238
intro 1239
mp 294 375 375
intro 1241
intro 1242
mp 296 375 1243
intro 1244
dne 1245
mp 280 1246 792
mp 293 1240 1247
mp 99 375 1248
intro 1249
mp 299 375 375
intro 1251
intro 1252
mp 314 375 1253
intro 1254
dne 1255
mp 274 1256 375
subst 1024 1 107 1257 1033
mp 276 375 375
intro 1259
intro 1260
mp 296 375 1261
intro 1262
dne 1263
mp 274 1264 375
subst 262 107 1 1258 1265
mp 99 375 1266
intro 1267
mp 769 1250 1268
intro 1269
dne 1270
intro 1271
intro 1272
gen 1273
gen 1274
gen 1275
gen 1276
mp 321 1078 1277
intro 1278
= 218 179
imp 1280 89
all 1281
= 202 218
imp 1283 89
all 1284
imp 1285 89
spec 207 122 375
= 202 239
imp 1288 89
all 1289
imp 1290 89
= 202 216
imp 1292 89
all 1293
imp 1294 89
= 217 5
imp 1296 89
all 1297
imp 1298 89
imp 1299 206
imp 1295 1300
spec 730 154 731
spec 1301 122 1302
spec 734 17 735
mp 780 1304 785
mp 1291 1303 1305
intro 1174
intro 1307
mp 249 375 1308
intro 1309
dne 1310
mp 244 1306 1311
mp 1286 1287 1312
= 122 17
imp 261 89
imp 1314 1315
imp 1316 89
= 217 6
imp 1318 89
all 1319
imp 1320 89
* 179 122
+ 1322 107
= 1323 427
imp 1324 89
imp 1321 1325
imp 1326 89
* 179 17
+ 1328 5
= 1329 427
imp 1330 89
imp 159 1331
imp 1332 89
= 108 218
imp 1334 89
all 1335
imp 1336 89
= 561 107
imp 1338 89
all 1339
imp 1340 89
+ 427 1
= 1342 5
imp 1343 89
all 1344
imp 1345 89
= 8 427
imp 1347 89
all 1348
imp 1349 89
imp 1350 1144
imp 1346 1351
spec 200 122 375
spec 1352 17 1353
= 240 154
imp 1355 89
all 1356
imp 1357 89
* 6 107
+ 1359 17
= 1360 462
+ 58 122
= 1362 462
= 8 122
imp 1364 89
all 1365
imp 1366 89
imp 1363 1367
imp 1361 1368
imp 1358 1369
= 217 239
imp 1371 89
all 1372
imp 1373 89
* 154 5
+ 1375 107
= 1376 492
* 154 1
+ 1378 218
= 1379 492
imp 1380 190
imp 1377 1381
imp 1374 1382
all 1383
= 421 216
imp 1385 89
all 1386
imp 1387 89
* 239 5
+ 1389 122
= 1390 919
* 239 1
+ 1392 17
= 1393 919
imp 1394 190
imp 1391 1395
imp 1388 1396
all 1397
all 1398
= 225 945
= 228 945
imp 1401 190
imp 1400 1402
imp 223 1403
all 1404
all 1405
all 1406
v n11
= 225 1408
= 228 1408
imp 1410 190
imp 1409 1411
imp 223 1412
all 1413
all 1414
all 1415
all 1416
spec 237 427 375
spec 1417 1 1418
spec 1407 5 1419
spec 1399 107 1420
spec 1384 17 1421
spec 1370 122 1422
mp 159 1423 375
mp 1330 1424 375
mp 1324 1425 375
mp 1341 1354 1426
= 421 154
imp 1428 89
all 1429
imp 1430 89
* 6 218
+ 1432 122
= 1433 462
+ 58 17
= 1435 462
imp 1436 1350
imp 1434 1437
imp 1431 1438
= 1133 239
imp 1440 89
all 1441
imp 1442 89
+ 1375 218
= 1444 492
+ 1378 107
= 1446 492
imp 1447 190
imp 1445 1448
imp 1443 1449
all 1450
s 462
+ 1452 1
= 1453 216
imp 1454 89
all 1455
imp 1456 89
+ 1389 427
= 1458 919
imp 1459 1395
imp 1457 1460
all 1461
all 1462
spec 1407 107 1419
spec 1463 5 1464
spec 1451 122 1465
spec 1439 17 1466
mp 1321 1467 375
mp 1324 1468 375
mp 1330 1469 375
mp 1337 1427 1470
mp 1314 375 1471
+ 1322 5
= 1323 1473
+ 1 122
= 1475 42
imp 1476 1314
+ 1 218
= 1478 13
imp 1479 885
all 1480
spec 46 107 375
spec 1481 5 1482
spec 1477 1322 1483
= 1433 1
= 462 1
= 1360 1435
refl 122
law 1488
subst 439 122 17 1471 1489
refl 1329
law 1491
subst 1487 17 122 1490 1492
= 1 1360
subst 1494 1329 427 375 1492
subst 1486 1329 1473 1493 1495
subst 1485 427 1473 1496 375
mp 1474 1484 1497
mp 261 1472 1498
intro 1499
intro 1500
mp 1330 375 375
intro 1502
intro 1503
mp 1332 375 1504
intro 1505
dne 1506
mp 1330 1501 1507
intro 1508
mp 159 375 375
intro 1510
intro 1511
mp 1332 375 1512
intro 1513
dne 1514
mp 159 1509 1515
intro 1516
= 240 5
imp 1518 89
all 1519
imp 1520 89
* 1 107
+ 1522 17
= 1523 462
imp 1524 89
imp 1521 1525
imp 1526 89
subst 1527 218 179 375 375
mp 1333 1517 1528
intro 1529
mp 1324 375 375
intro 1531
intro 1532
mp 1326 375 1533
intro 1534
dne 1535
mp 1324 1530 1536
intro 1537
mp 1321 375 375
intro 1539
intro 1540
mp 1326 375 1541
intro 1542
dne 1543
mp 1321 1538 1544
intro 1545
= 421 5
imp 1547 89
all 1548
imp 1549 89
* 1 218
+ 1551 122
= 1552 462
imp 1553 89
imp 1550 1554
imp 1555 89
subst 1556 218 179 375 375
mp 1327 1546 1557
mp 1317 375 1558
intro 1559
gen 1560
mp 1282 1313 1561
intro 1562
dne 1563
intro 1564
intro 1565
gen 1566
gen 1567
gen 1568
gen 1569
gen 1570
gen 1571
mp 273 1279 1572
intro 1573
* 219 17
+ 1575 122
s 1576
+ 1577 1
= 1578 1576
imp 1579 89
all 1580
imp 1581 89
spec 167 225 375
* 219 5
+ 1584 107
+ 1585 1
= 1586 1576
imp 1587 89
all 1588
imp 1589 89
= 1578 1585
imp 1591 89
all 1592
imp 1593 89
* 1132 107
+ 1595 218
s 1596
+ 1597 1
* 1132 17
+ 1599 122
= 1598 1600
imp 1601 89
all 1602
imp 1603 89
+ 1600 1
= 1605 5
imp 1606 89
all 1607
imp 1608 89
= 1598 5
imp 1610 89
all 1611
imp 1612 89
imp 1609 1613
imp 1604 1614
* 1452 122
+ 1616 427
s 1617
+ 1618 1
= 1619 17
imp 1620 89
all 1621
imp 1622 89
= 1619 5
imp 1624 89
all 1625
imp 1626 89
imp 103 1627
imp 1623 1628
all 1629
s 225
spec 120 1631 375
spec 1630 228 1632
spec 1615 225 1633
+ 1575 219
+ 1635 1
= 1636 1585
imp 1637 89
all 1638
imp 1639 89
= 1578 1635
imp 1641 89
all 1642
imp 1643 89
+ 1595 1132
= 1598 1645
imp 1646 89
all 1647
imp 1648 89
+ 1645 1
= 1650 5
imp 1651 89
all 1652
imp 1653 89
imp 1654 1613
imp 1649 1655
+ 224 216
spec 1630 1657 1632
spec 1656 228 1658
+ 1575 216
+ 1660 1
= 1661 1635
imp 1662 89
all 1663
imp 1664 89
= 1578 1660
imp 1666 89
all 1667
imp 1668 89
+ 1595 219
= 1598 1670
imp 1671 89
all 1672
imp 1673 89
+ 1670 1
= 1675 5
imp 1676 89
all 1677
imp 1678 89
imp 1679 1613
imp 1674 1680
+ 224 239
spec 1630 1682 1632
spec 1681 1657 1683
= 1631 1682
= 1577 1
imp 1686 1613
spec 105 1631 375
spec 1687 1682 1688
= 1 1660
addS 224 107
law 1691
refl 1682
law 1693
subst 1690 1682 1631 1692 1694
mp 1685 1689 1695
mp 1669 1684 1696
+ 1575 1
= 1698 1575
imp 1699 89
all 1700
imp 1701 89
+ 1595 1
= 1703 1595
imp 1704 89
all 1705
imp 1706 89
+ 1595 5
= 1675 1708
imp 1709 89
all 1710
imp 1711 89
imp 1550 1712
imp 1707 1713
+ 1616 1
= 1715 1616
imp 1716 89
all 1717
imp 1718 89
+ 1616 17
+ 1720 1
+ 1616 5
= 1721 1722
imp 1723 89
all 1724
imp 1725 89
imp 103 1726
imp 1719 1727
all 1728
s 492
* 1730 218
+ 1731 1
= 1732 107
imp 1733 89
all 1734
imp 1735 89
+ 1731 17
+ 1737 1
= 1738 130
imp 1739 89
all 1740
imp 1741 89
imp 103 1742
imp 1736 1743
all 1744
all 1745
spec 139 224 375
spec 1746 224 1747
spec 1729 239 1748
spec 1714 216 1749
spec 92 224 375
mp 1702 1750 1751
mp 223 1752 375
mp 1665 1697 1753
mp 1644 1659 1754
+ 1584 1
= 1756 1585
imp 1757 89
all 1758
imp 1759 89
= 1636 1584
imp 1761 89
all 1762
imp 1763 89
= 1650 1599
imp 1765 89
all 1766
imp 1767 89
+ 1599 1
= 1769 5
imp 1770 89
all 1771
imp 1772 89
imp 1773 1654
imp 1768 1774
+ 1616 1452
+ 1776 1
= 1777 17
imp 1778 89
all 1779
imp 1780 89
= 1777 5
imp 1782 89
all 1783
imp 1784 89
imp 103 1785
imp 1781 1786
all 1787
spec 120 1657 375
spec 1788 227 1789
spec 1775 228 1790
* 219 154
+ 1792 1
= 1793 1584
imp 1794 89
all 1795
imp 1796 89
= 1636 1792
imp 1798 89
all 1799
imp 1800 89
* 1132 239
= 1650 1802
imp 1803 89
all 1804
imp 1805 89
+ 1802 1
= 1807 5
imp 1808 89
all 1809
imp 1810 89
imp 1811 1654
imp 1806 1812
* 216 6
spec 1788 1814 1789
spec 1813 227 1815
= 1657 1814
= 1635 1
imp 1818 1654
spec 105 1657 375
spec 1819 1814 1820
= 1 1792
mulS 216 5
law 1823
refl 1814
law 1825
subst 1822 1814 1657 1824 1826
mp 1817 1821 1827
mp 1801 1816 1828
= 421 219
imp 1830 89
all 1831
imp 1832 89
= 1133 1132
imp 1834 89
all 1835
imp 1836 89
* 1132 5
= 1807 1838
imp 1839 89
all 1840
imp 1841 89
imp 1521 1842
imp 1837 1843
= 1453 1452
imp 1845 89
all 1846
imp 1847 89
* 1452 17
+ 1849 1
* 1452 5
= 1850 1851
imp 1852 89
all 1853
imp 1854 89
imp 103 1855
imp 1848 1856
all 1857
+ 1730 1
= 1859 107
imp 1860 89
all 1861
imp 1862 89
* 1730 17
+ 1864 1
= 1865 143
imp 1866 89
all 1867
imp 1868 89
imp 103 1869
imp 1863 1870
all 1871
all 1872
spec 152 216 375
spec 1873 216 1874
spec 1858 6 1875
spec 1844 1 1876
spec 92 216 375
mp 1833 1877 1878
mp 172 1879 375
mp 1797 1829 1880
mp 1764 1791 1881
= 228 228
spec 1758 17 375
refl 228
law 1885
mp 1883 1884 1886
intro 1887
mp 1760 1882 1888
mp 1640 1755 1889
mp 1594 1634 1890
= 228 225
= 1585 1
imp 1893 1609
spec 105 228 375
spec 1894 225 1895
= 1 1576
refl 225
law 1898
subst 1897 225 218 375 1899
subst 1893 218 225 1900 375
mp 1892 1896 1901
mp 1590 1891 1902
mp 1582 1583 1903
intro 1904
imp 190 89
spec 214 1 375
spec 213 5 1907
mp 1906 1908 375
mp 172 1905 1909
intro 1910
dne 1911
intro 1912
intro 1913
intro 1914
gen 1915
gen 1916
gen 1917
gen 1918
gen 1919
gen 1920
mp 238 1574 1921
intro 1922
imp 1024 89
spec 196 1 375
spec 195 5 1925
imp 116 89
= 8 107
imp 1928 89
all 1929
imp 1930 89
imp 1927 1931
spec 192 5 375
spec 1932 1 1933
mp 186 1934 375
mp 190 1926 1935
imp 262 116
spec 105 5 375
spec 1937 1 1938
subst 1024 1 5 375 1033
mp 99 1939 1940
mp 103 375 1941
intro 1942
mp 1924 1936 1943
intro 1944
gen 1945
gen 1946
mp 215 1923 1947
intro 1948
spec 184 1 375
spec 711 1 712
mp 206 1951 375
subst 1024 1 0 375 1033
mp 709 1952 1953
intro 1954
mp 178 1950 1955
intro 1956
gen 1957
mp 208 1949 1958
intro 1959
= 155 17
imp 1961 89
all 1962
imp 1963 89
spec 167 5 375
= 240 17
imp 1966 89
all 1967
imp 1968 89
imp 103 1521
imp 1969 1970
= 217 17
imp 1972 89
all 1973
imp 1974 89
imp 103 1299
imp 1975 1976
all 1977
spec 120 6 375
spec 1978 1 1979
spec 1971 5 1980
imp 263 1521
imp 116 1982
spec 196 5 375
spec 1983 1 1984
mp 103 1985 375
mp 173 1986 375
mp 172 1981 1987
mp 190 1988 375
mp 1964 1965 1989
intro 1990
dne 1991
intro 1992
intro 1993
gen 1994
gen 1995
mp 201 1960 1996
intro 1997
mp 178 1950 375
= 217 107
imp 2000 89
all 2001
imp 2002 89
spec 2001 1 375
+ 216 5
= 2005 1
= 1 128
refl 130
law 2008
subst 2007 130 17 375 2009
subst 298 17 130 2010 749
= 2005 123
= 1 17
refl 5
law 2014
subst 2013 5 179 375 2015
+ 1 107
+ 51 2017
+ 107 179
+ 122 6
= 1 2020
= 2020 1
+ 107 202
+ 51 5
+ 122 2024
= 2025 1
+ 51 108
+ 122 5
+ 51 2028
= 2029 202
= 123 1475
spec 15 107 375
spec 2031 1 2032
refl 2027
law 2034
subst 2030 108 2017 2033 2035
+ 122 202
+ 51 123
= 2037 2038
+ 218 8
+ 5 561
= 2040 2041
all 2042
spec 34 107 375
spec 2043 51 2044
spec 2039 1 2045
subst 2026 2027 2018 2036 2046
= 2020 123
= 6 1
+ 1 51
spec 15 1 375
spec 14 51 2051
+ 5 51
= 1 2053
= 2053 1
+ 1 0
s 2056
+ 5 0
s 2058
= 2059 179
add0 1
law 2061
refl 2057
law 2063
subst 2060 2056 1 2062 2064
addS 1 0
law 2066
subst 2055 2057 179 2065 2067
refl 2050
law 2069
subst 2054 2050 179 2068 2070
subst 2049 2050 202 2052 2071
refl 2019
law 2073
subst 2048 179 202 2072 2074
subst 2022 2023 2018 2047 2075
subst 2021 2019 2018 2076 2074
+ 51 107
+ 2078 1
+ 51 122
+ 2080 5
= 2081 1
+ 2080 1
= 2083 2038
+ 2024 1
+ 51 8
= 2085 2086
all 2087
spec 23 51 375
spec 2088 107 2089
spec 2084 1 2090
subst 2082 2027 2018 2036 2091
= 2005 13
= 216 1
+ 107 51
spec 2031 51 2032
+ 122 51
= 1 2097
= 2097 1
+ 107 0
s 2100
+ 122 0
s 2102
= 2103 179
add0 107
law 2105
refl 2101
law 2107
subst 2104 2100 107 2106 2108
addS 107 0
law 2110
subst 2099 2101 239 2109 2111
refl 2095
law 2113
subst 2098 2095 239 2112 2114
subst 2094 2095 2078 2096 2115
refl 240
law 2117
subst 2093 239 2078 2116 2118
subst 2006 2079 2018 2092 2119
subst 2006 2018 2019 2077 2120
subst 2012 179 5 2016 2121
subst 2006 130 17 2011 2122
mp 1966 2004 2123
intro 2124
mp 2003 375 2125
intro 2126
gen 2127
mp 182 1999 2128
intro 2129
dne 2130
mp 1969 375 2131
intro 2132
= 107 108
= 1 2100
+ 17 0
add0 17
law 2137
refl 2136
law 2139
subst 2135 2136 17 2138 2140
subst 2134 0 1 1953 2141
subst 623 25 5 375 2142
mp 37 375 2143
intro 2144
dne 2145
mp 1969 375 2146
intro 2147
mp 178 2133 2148
intro 2149
dne 2150
mp 1969 375 2151
intro 2152
gen 2153
mp 102 375 2154
intro 2155
dne 2156
intro 2157
intro 2158
gen 2159
gen 2160
mp 197 1998 2161
intro 2162
imp 172 89
= 8 154
imp 2165 89
all 2166
imp 2167 89
imp 2164 2168
all 2169
imp 192 2170
all 2171
imp 97 89
= 8 0
imp 2174 89
all 2175
imp 2176 89
imp 2173 2177
all 2178
ind 192
mp 97 375 737
intro 2181
dne 2182
intro 2183
gen 2184
mp 2179 2180 2185
= 25 239
imp 2187 89
all 2188
imp 2189 89
= 8 216
imp 2191 89
all 2192
imp 2193 89
spec 161 1 375
spec 160 17 2195
= 123 5
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2201 1367
spec 2202 1 375
imp 2200 1321
spec 161 17 375
spec 2204 1 2205
mp 116 2206 375
subst 1299 179 5 2016 2207
mp 1969 375 2208
intro 2209
mp 1927 2203 2210
mp 1931 2196 2211
subst 2194 179 5 2016 2212
mp 2190 375 2213
intro 2214
gen 2215
mp 182 1999 2216
intro 2217
dne 2218
mp 2168 375 2219
intro 2220
= 8 239
imp 2222 89
all 2223
imp 2224 89
spec 97 6 375
subst 2225 0 1 1953 2226
mp 2168 375 2227
intro 2228
mp 178 2221 2229
intro 2230
dne 2231
intro 2232
gen 2233
intro 2234
gen 2235
mp 2172 2186 2236
mp 193 2163 2237
intro 2238
= 179 0
imp 2240 89
= 6 179
imp 2242 89
all 2243
imp 2244 89
imp 2241 2245
imp 184 2246
all 2247
= 0 0
imp 2249 89
= 0 179
imp 2251 89
all 2252
imp 2253 89
imp 2250 2254
ind 184
mp 2249 375 788
intro 2257
dne 2258
intro 2259
mp 2255 2256 2260
= 179 179
spec 2243 1 375
refl 179
law 2264
mp 2262 2263 2265
intro 2266
intro 2267
intro 2268
gen 2269
mp 2248 2261 2270
mp 185 2239 2271
intro 2272
mp 172 1981 375
spec 105 1 375
spec 104 5 2275
subst 2013 5 1 375 2015
mp 1024 2276 2277
mp 190 2274 2278
mp 1964 1965 2279
intro 2280
intro 2281
gen 2282
gen 2283
mp 176 2273 2284
intro 2285
nz 1
law 2287
+ 5 179
= 2289 2058
+ 1 6
= 2291 2056
= 6 0
imp 2292 2293
+ 1 154
= 2295 13
= 154 5
imp 2296 2297
all 2298
spec 46 179 375
spec 2299 0 2300
spec 2294 5 2301
+ 17 6
= 2303 1
+ 154 5
= 2305 1
= 1 2136
add0 5
law 2308
refl 2058
law 2310
subst 2307 2058 5 2309 2311
subst 2306 5 2058 2312 375
+ 51 13
= 1 2305
+ 51 17
+ 2316 5
= 2317 1
+ 51 18
= 2319 202
= 25 42
spec 15 5 375
spec 2321 1 2322
refl 2086
law 2324
subst 2320 8 13 2323 2325
+ 2316 1
+ 51 25
= 2327 2328
spec 2088 5 2089
spec 2329 1 2330
subst 2318 2086 2314 2326 2331
= 2305 13
= 154 1
spec 2321 51 2322
+ 17 51
= 1 2336
= 2336 1
s 2136
= 2339 179
refl 2059
law 2341
subst 2340 2058 5 2309 2342
addS 5 0
law 2344
subst 2338 2059 6 2343 2345
refl 2053
law 2347
subst 2337 2053 6 2346 2348
subst 2334 2053 2024 2335 2349
refl 7
law 2351
subst 2333 6 2024 2350 2352
subst 2306 2085 2314 2332 2353
subst 2315 7 2314 2354 2352
+ 5 202
+ 17 2024
= 2357 1
+ 17 202
= 2359 2328
+ 107 8
+ 5 108
= 2361 2362
all 2363
spec 34 5 375
spec 2364 51 2365
spec 2360 1 2366
subst 2358 2086 2314 2326 2367
= 2303 25
refl 2289
law 2370
subst 2369 179 202 2072 2371
subst 2304 2356 2314 2368 2372
subst 2304 2314 7 2355 2373
subst 2304 7 2058 2313 2374
mp 2290 2302 2375
mp 2240 2288 2376
mp 89 375 2377
intro 2378
gen 2379
mp 165 375 2380
intro 2381
dne 2382
intro 2383
gen 2384
mp 168 2286 2385
intro 2386
spec 1356 1 375
+ 239 5
= 2389 179
= 1 130
refl 25
law 2392
subst 2391 25 5 375 2393
subst 2013 5 25 2394 2015
= 2389 1
+ 51 42
s 25
s 130
= 1 2399
= 2399 1
+ 42 51
+ 5 107
+ 2403 51
= 2404 1
+ 1 2316
= 2356 2086
spec 34 1 375
spec 33 51 2408
spec 2407 17 2409
+ 1 2336
+ 5 2095
= 2412 8
= 108 2017
spec 15 17 375
spec 2414 51 2415
refl 2411
law 2417
subst 2413 2336 2316 2416 2418
+ 2403 1
= 2420 2362
spec 23 1 375
spec 22 17 2422
spec 2421 51 2423
subst 2405 2411 2406 2419 2424
subst 2405 2406 2397 2410 2425
s 42
= 1 2404
+ 42 0
s 2429
+ 2403 0
s 2431
= 2432 179
add0 42
law 2434
refl 2430
law 2436
subst 2433 2429 42 2435 2437
addS 42 0
law 2439
subst 2405 2430 2427 2438 2440
refl 2402
law 2442
subst 2428 2402 2427 2441 2443
= 2399 179
spec 2414 1 2415
refl 2398
law 2447
subst 2445 25 42 2446 2448
subst 2401 2427 2402 2444 2449
subst 2401 2402 2397 2426 2450
subst 2400 2398 2397 2451 2448
+ 2078 5
= 2453 1
+ 51 130
= 2455 202
refl 2328
law 2457
subst 2456 25 42 2446 2458
= 2079 2027
spec 2088 17 2089
spec 2460 1 2461
subst 2454 2328 2397 2459 2462
= 2389 13
= 239 1
= 1 2095
= 2095 1
= 2101 179
refl 2339
law 2469
subst 2468 2136 17 2138 2470
addS 17 0
law 2472
subst 2467 2339 154 2471 2473
refl 2336
law 2475
subst 2466 2336 154 2474 2476
subst 2465 2336 2316 2416 2477
refl 155
law 2479
subst 2464 154 2316 2478 2480
subst 2396 2327 2397 2463 2481
subst 2396 2397 2398 2452 2482
subst 2390 25 5 2395 2483
mp 156 2388 2484
intro 2485
mp 1358 375 2486
intro 2487
gen 2488
mp 102 375 2489
intro 2490
dne 2491
intro 2492
gen 2493
gen 2494
mp 162 2387 2495
intro 2496
= 855 141
imp 2498 89
all 2499
imp 2500 89
* 427 122
+ 2502 1
= 2503 854
imp 2504 89
all 2505
imp 2506 89
* 5 107
+ 2508 1089
+ 854 2509
= 2510 141
spec 2505 2509 375
* 17 122
+ 2513 64
+ 2502 2514
= 2515 1522
+ 218 5
+ 427 17
= 1 2518
refl 2517
law 2520
subst 2519 2517 122 375 2521
subst 439 122 2517 2522 1489
* 2518 5
+ 2513 2524
+ 2502 2525
* 2518 1
= 2526 2527
= 1 2028
refl 108
law 2530
subst 2529 108 17 375 2531
subst 298 17 108 2532 749
= 2526 1
* 107 218
+ 2508 2535
+ 1551 2536
+ 64 2537
* 2517 108
* 2518 2028
= 1 2540
= 2540 1
+ 5 218
* 2543 2017
+ 17 427
+ 5 122
* 2545 2546
= 2547 1
+ 64 2508
+ 1551 2535
+ 2549 2550
* 5 17
+ 2552 2513
* 5 427
* 122 427
+ 2554 2555
+ 2553 2556
= 2557 1
+ 2508 2550
+ 64 2559
+ 2513 2556
+ 2552 2561
+ 2552 1
= 2562 2563
+ 2554 1
+ 2513 2565
+ 2513 1
+ 2554 2567
= 2566 2568
+ 2535 8
+ 2535 1
+ 5 2571
= 2570 2572
all 2573
spec 34 2508 375
spec 2574 1551 2575
spec 2569 2535 2576
refl 2560
law 2578
subst 2564 2559 2537 2577 2579
+ 2553 1
+ 2552 2567
= 2581 2582
* 17 107
+ 2584 5
+ 2585 1
+ 2584 8
= 2586 2587
all 2588
spec 23 64 375
spec 2589 2508 2590
spec 2583 2550 2591
subst 2558 2560 2538 2580 2592
* 5 2017
* 218 2017
+ 2594 2595
* 17 2546
* 427 2546
+ 2597 2598
= 2599 1
+ 2549 2595
+ 2553 2598
= 2602 2581
= 2598 1
* 218 1
+ 2605 854
+ 879 2502
= 2607 1
+ 1551 854
+ 2554 2502
= 2610 2565
* 427 1
* 1 427
= 2612 2613
spec 66 218 375
spec 2614 107 2615
refl 2609
law 2617
subst 2611 854 2535 2616 2618
+ 1 2502
= 2607 2620
spec 2614 1 2615
refl 2606
law 2623
subst 2621 2605 1551 2622 2624
subst 2608 2609 2550 2619 2625
* 427 8
+ 879 2612
= 2627 2628
* 462 8
* 462 1
+ 906 2631
= 2630 2632
all 2633
spec 74 218 375
spec 2634 1 2635
spec 2629 107 2636
subst 2604 2606 2550 2626 2637
refl 2601
law 2639
subst 2603 2595 2550 2638 2640
+ 1 2598
= 2599 2642
= 2597 1
+ 59 2508
+ 69 2513
+ 1 2513
= 2646 2647
* 1 17
= 70 2649
spec 66 5 375
spec 2650 1 2651
refl 2645
law 2653
subst 2648 59 64 2652 2654
* 107 8
+ 143 285
= 2656 2657
all 2658
spec 74 5 375
spec 2659 1 2660
spec 72 107 2661
subst 2644 2645 2549 2655 2662
refl 2596
law 2664
subst 2643 2594 2549 2663 2665
subst 2600 2601 2551 2641 2666
* 2545 1
+ 70 2612
= 2668 2669
* 130 1
+ 285 59
= 2671 2672
all 2673
spec 80 5 375
spec 2674 218 2675
spec 2670 2017 2676
subst 2548 2596 2551 2667 2677
subst 2548 2551 2538 2593 2678
* 2543 108
* 2545 2028
= 2681 2668
refl 2680
law 2683
subst 2682 108 2017 2033 2684
* 1 2028
= 2540 2686
+ 1 427
= 1342 2688
spec 15 218 375
spec 2689 5 2690
refl 2539
law 2692
subst 2687 2517 2543 2691 2693
subst 2542 2680 2544 2685 2694
subst 2542 2544 2538 2679 2695
subst 2541 2539 2538 2696 2693
+ 1551 2508
+ 64 2698
+ 2535 2699
+ 2554 2513
+ 2552 2701
+ 2555 2702
= 2703 1
+ 2535 2698
+ 64 2705
+ 2555 2701
+ 2552 2707
= 2708 2563
= 2707 1
+ 2535 2508
+ 1551 2711
+ 2555 2513
+ 2554 2713
= 2714 2565
+ 2555 1
+ 1 2555
= 2716 2717
spec 15 2535 375
spec 2718 2508 2719
refl 2712
law 2721
subst 2715 2711 2536 2720 2722
+ 2555 2565
+ 2554 2716
= 2724 2725
* 218 462
+ 2727 8
+ 2727 1
+ 5 2729
= 2728 2730
all 2731
spec 34 2535 375
spec 2732 1551 2733
spec 2726 2508 2734
subst 2710 2712 2537 2723 2735
refl 2706
law 2737
subst 2709 2705 2537 2736 2738
+ 2555 2563
+ 2552 2716
= 2740 2741
spec 2732 64 2733
spec 2742 2698 2743
subst 2704 2706 2538 2739 2744
* 2517 1
+ 2508 2746
+ 2535 2747
+ 2555 2525
= 2749 2716
= 2525 1
+ 64 1551
+ 2508 2752
+ 2552 2554
+ 2513 2754
= 2755 1
+ 2508 1551
+ 64 2757
+ 2513 2554
+ 2552 2759
= 2760 2563
= 2567 2647
spec 15 2508 375
spec 2762 1551 2763
refl 2758
law 2765
subst 2761 2757 2698 2764 2766
+ 2513 2563
= 2768 2582
spec 2574 64 2575
spec 2769 1551 2770
subst 2756 2758 2699 2767 2771
= 2525 2567
= 2524 1
* 2543 1
* 2545 5
= 2776 1
+ 59 2605
+ 69 879
= 2779 1
+ 64 2605
+ 2552 879
= 2782 2563
refl 2781
law 2784
subst 2783 2605 1551 2622 2785
+ 1 879
= 2779 2787
refl 2778
law 2789
subst 2788 59 64 2652 2790
subst 2780 2781 2752 2786 2791
spec 2670 1 2676
subst 2777 2778 2752 2792 2793
= 2524 64
refl 2746
law 2796
subst 2795 2517 2543 2691 2797
subst 2774 2775 2752 2794 2798
refl 2747
law 2800
subst 2773 2746 2752 2799 2801
subst 2751 2753 2699 2772 2802
refl 2748
law 2804
subst 2750 2747 2699 2803 2805
+ 1 2525
= 2526 2807
+ 854 2747
refl 2809
law 2810
subst 2808 854 2535 2616 2811
subst 2534 2748 2700 2806 2812
subst 2534 2700 2538 2745 2813
subst 2534 2538 2539 2697 2814
subst 2528 108 17 2533 2815
subst 2516 2517 122 2523 2816
mp 2511 2512 2817
intro 2818
mp 2507 375 2819
intro 2820
gen 2821
mp 111 375 2822
intro 2823
dne 2824
mp 2501 375 2825
intro 2826
gen 2827
mp 126 375 2828
intro 2829
dne 2830
intro 2831
intro 2832
gen 2833
gen 2834
gen 2835
gen 2836
mp 153 2497 2837
intro 2838
+ 218 107
+ 2840 1
= 2841 128
imp 2842 89
all 2843
imp 2844 89
+ 427 122
+ 2846 1
= 2847 2840
imp 2848 89
all 2849
imp 2850 89
+ 2840 8
= 2852 128
spec 2849 8 375
+ 2846 18
= 2855 2017
+ 2518 1
= 2855 2857
= 2855 1
+ 107 218
+ 5 2860
+ 1 2861
+ 2517 108
+ 2518 2028
= 1 2864
= 2864 1
+ 2543 2017
+ 2545 2546
= 2868 1
+ 1 2860
+ 5 2870
spec 2364 1 2365
spec 32 2860 2872
+ 218 2017
+ 5 2874
+ 427 2546
+ 17 2876
= 2877 25
= 2876 1
+ 1 2840
+ 5 2846
= 2881 8
spec 2689 107 2690
refl 2880
law 2884
subst 2882 2840 2860 2883 2885
+ 427 8
+ 5 1342
= 2887 2888
+ 462 8
+ 462 1
+ 5 2891
= 2890 2892
all 2893
spec 34 218 375
spec 2894 1 2895
spec 2889 107 2896
subst 2879 2880 2870 2886 2897
refl 2875
law 2899
subst 2878 2874 2870 2898 2900
+ 2545 1
+ 17 1342
= 2902 2903
+ 130 1
= 2905 2361
all 2906
spec 23 5 375
spec 2907 218 2908
spec 2904 2017 2909
subst 2869 2875 2871 2901 2910
subst 2869 2871 2862 2873 2911
+ 2543 108
+ 2545 2028
= 2914 2902
refl 2913
law 2916
subst 2915 108 2017 2033 2917
+ 1 2028
= 2864 2919
refl 2863
law 2921
subst 2920 2517 2543 2691 2922
subst 2866 2913 2867 2918 2923
subst 2866 2867 2862 2912 2924
subst 2865 2863 2862 2925 2922
+ 2860 13
+ 122 427
+ 5 17
+ 2928 2929
= 2930 1
+ 1 2543
+ 107 2932
+ 5 2545
+ 122 2934
= 2935 1
+ 107 2543
+ 1 2937
+ 122 2545
+ 5 2939
= 2940 8
+ 122 25
+ 17 123
= 2942 2943
spec 2043 5 2044
spec 2944 218 2945
refl 2938
law 2947
subst 2941 2937 2861 2946 2948
+ 122 8
+ 5 123
= 2950 2951
spec 2043 1 2044
spec 2952 2543 2953
subst 2936 2938 2862 2949 2954
+ 218 13
+ 107 2956
+ 427 2929
+ 122 2958
= 2959 123
= 2958 1
+ 1 2517
+ 5 2518
= 2963 8
refl 2962
law 2965
subst 2964 2517 2543 2691 2966
spec 2889 5 2896
subst 2961 2962 2932 2967 2968
refl 2957
law 2970
subst 2960 2956 2932 2969 2971
+ 2928 1
+ 122 1342
= 2973 2974
+ 2517 1
= 2976 2040
all 2977
spec 23 107 375
spec 2978 218 2979
spec 2975 13 2980
subst 2931 2957 2933 2972 2981
subst 2931 2933 2862 2955 2982
+ 2860 8
+ 2928 18
= 2985 2973
refl 2984
law 2987
subst 2986 8 13 2323 2988
+ 1 18
= 2855 2990
refl 2852
law 2992
subst 2991 2840 2860 2883 2993
subst 2859 2984 2927 2989 2994
subst 2859 2927 2862 2983 2995
subst 2859 2862 2863 2926 2996
subst 2858 108 17 2533 2997
subst 2856 2517 122 2523 2998
mp 2853 2854 2999
intro 3000
mp 2851 375 3001
intro 3002
gen 3003
mp 111 375 3004
intro 3005
dne 3006
mp 2845 375 3007
intro 3008
gen 3009
mp 126 375 3010
intro 3011
dne 3012
intro 3013
intro 3014
gen 3015
gen 3016
gen 3017
gen 3018
mp 140 2839 3019
intro 3020
= 123 17
imp 3022 89
all 3023
imp 3024 89
= 2950 17
spec 1339 8 375
+ 218 18
= 3028 1
= 3028 13
= 1 122
+ 218 17
= 1 3032
refl 2028
law 3034
subst 3033 2028 107 375 3035
refl 107
law 3037
subst 3031 107 2028 3036 3038
+ 1 2546
+ 2028 1
+ 3032 5
= 1 3042
= 3042 1
+ 2546 1
+ 17 218
+ 3046 5
= 3047 1
+ 5 1475
spec 32 122 2872
+ 17 2517
= 3051 25
= 561 1478
spec 15 122 375
spec 3053 1 3054
refl 2951
law 3056
subst 3052 123 1475 3055 3057
+ 3046 1
+ 17 561
= 3059 3060
spec 2907 122 2908
spec 3061 1 3062
subst 3048 2951 3049 3058 3063
subst 3048 3049 3040 3050 3064
= 3042 13
spec 3053 5 3054
refl 3041
law 3068
subst 3066 2028 2546 3067 3069
subst 3044 3045 3040 3065 3070
subst 3043 3041 3040 3071 3069
+ 122 13
+ 218 2929
= 3074 1
+ 5 3032
= 3076 8
refl 2919
law 3078
subst 3077 2028 2546 3067 3079
all 2889
spec 34 122 375
spec 3081 1 3082
spec 2042 5 3083
subst 3075 2919 3040 3080 3084
= 3028 561
refl 2950
law 3087
subst 3086 8 13 2323 3088
subst 3029 3073 3040 3085 3089
subst 3029 3040 3041 3072 3090
subst 3030 2028 107 3039 3091
subst 3029 108 17 2533 3092
mp 3026 3027 3093
intro 3094
mp 1341 375 3095
intro 3096
gen 3097
mp 111 375 3098
intro 3099
dne 3100
mp 3025 375 3101
intro 3102
gen 3103
mp 111 375 3104
intro 3105
dne 3106
intro 3107
intro 3108
gen 3109
gen 3110
gen 3111
mp 121 3021 3112
intro 3113
= 2058 1
spec 101 0 375
= 2136 1
subst 3117 5 1 375 2309
mp 3115 3116 3118
intro 3119
intro 3120
gen 3121
gen 3122
mp 106 3114 3123
intro 3124
spec 95 1 375
spec 3 1 375
mp 3 3126 3127
intro 3128
gen 3129
mp 98 3125 3130
intro 3131
= 2056 1
spec 90 0 375
mp 3133 3134 2062
intro 3135
gen 3136
mp 93 3132 3137
intro 3138
* 69 179
* 5 179
* 17 3141
= 3140 3142
imp 84 3143
all 3144
* 59 0
* 1 0
* 5 3147
= 3146 3148
ind 84
* 69 0
= 3151 1
* 5 0
* 17 0
= 3154 70
= 1 3153
mul0 1
law 3157
refl 3147
law 3159
subst 3156 3147 0 3158 3160
refl 3153
law 3162
subst 3155 0 3147 3161 3163
= 1 3154
mul0 5
law 3166
subst 3165 3153 0 3167 3163
subst 709 3153 3148 3164 3168
mul0 59
law 3170
subst 3152 0 3148 3169 3171
mp 3149 3150 3172
* 338 6
= 3174 1
+ 82 69
* 338 5
+ 3177 338
= 3178 1
+ 83 69
* 107 69
+ 3181 338
= 3182 1
+ 59 5
* 17 3184
+ 69 17
* 107 3186
= 3187 285
* 17 6
= 1 3189
mulS 5 1
law 3191
refl 3141
law 3193
subst 3190 3141 3184 3192 3194
refl 3185
law 3196
subst 3188 3184 3141 3195 3197
= 1 3187
* 107 322
+ 3181 285
= 3200 3201
* 122 8
+ 255 1089
= 3203 3204
all 3205
spec 74 17 375
spec 3206 59 3207
spec 3202 5 3208
subst 3199 3185 3180 3209 3197
subst 3183 3185 3142 3198 3210
+ 1 338
= 3178 3212
refl 3176
law 3214
subst 3213 82 83 375 3215
subst 3179 3180 3142 3211 3216
mulS 69 1
law 3218
subst 3175 3176 3142 3217 3219
intro 3220
gen 3221
mp 3145 3173 3222
gen 3223
gen 3224
mp 87 3139 3225
intro 3226
+ 107 17
* 3228 5
= 3229 1
* 1 18
* 5 3228
= 3232 1
+ 2649 64
+ 2508 2552
= 3235 1
+ 70 64
+ 143 2552
= 3238 352
spec 66 1 375
spec 65 5 3240
refl 3237
law 3242
subst 3239 64 59 3241 3243
+ 1 2552
= 3235 3245
spec 65 17 3240
refl 3234
law 3248
subst 3246 2649 70 3247 3249
subst 3236 3237 77 3244 3250
* 5 108
+ 2508 59
= 3252 3253
spec 74 1 375
spec 73 17 3255
spec 3254 5 3256
subst 3233 3234 77 3251 3257
* 3228 1
* 1 3228
= 3259 3260
spec 66 18 375
spec 3261 1 3262
subst 3230 3231 77 3258 3263
gen 3264
gen 3265
gen 3266
mp 81 3227 3267
intro 3268
* 17 2289
* 17 179
+ 69 3271
= 3270 3272
imp 72 3273
all 3274
* 5 2056
+ 59 3153
= 3276 3277
ind 72
* 17 2058
= 3280 1
= 69 1
+ 59 0
+ 69 0
= 3284 322
refl 3283
law 3286
subst 3285 0 3153 3168 3287
= 1 3284
add0 59
law 3290
subst 3289 3283 59 3291 3287
subst 3282 3283 3277 3288 3292
= 3280 70
refl 3276
law 3295
subst 3294 2056 1 2062 3296
subst 3281 59 3277 3293 3297
mp 3278 3279 3298
* 107 2303
= 3300 1
* 17 9
s 18
* 107 3303
= 3304 1
+ 68 17
* 107 18
+ 3307 107
= 3308 1
+ 71 17
+ 338 143
+ 3311 107
= 3312 1
+ 70 17
+ 69 3314
+ 143 107
+ 338 3316
= 3317 339
* 107 6
= 1 3319
mulS 17 1
law 3321
refl 3271
law 3323
subst 3320 3271 3314 3322 3324
refl 3315
law 3326
subst 3318 3314 3271 3325 3327
+ 3311 1
+ 338 352
= 3329 3330
+ 835 1
+ 245 8
= 3332 3333
all 3334
spec 23 69 375
spec 3335 70 3336
spec 3331 17 3337
subst 3313 3315 3272 3328 3338
= 3308 2017
refl 3306
law 3341
subst 3340 68 71 375 3342
subst 3309 3310 3272 3339 3343
mulS 17 8
law 3345
subst 3305 3306 3272 3344 3346
= 3300 285
addS 5 1
law 3349
refl 3270
law 3351
subst 3348 2289 9 3350 3352
subst 3301 3302 3272 3347 3353
intro 3354
gen 3355
mp 3275 3299 3356
gen 3357
gen 3358
mp 75 3269 3359
intro 3360
* 179 5
= 3141 3362
imp 65 3363
all 3364
= 3147 48
ind 65
= 3153 1
* 0 5
= 1 3369
spec 49 1 375
refl 48
law 3372
subst 3370 48 0 3371 3373
subst 3368 0 48 3374 3158
mp 3366 3367 3375
= 3189 1
= 3186 1
+ 64 5
* 6 17
= 1 3380
spec 62 1 375
spec 61 5 3382
refl 3362
law 3384
subst 3381 3362 3379 3383 3385
= 3186 42
refl 3184
law 3388
subst 3387 59 64 375 3389
subst 3378 3379 3362 3386 3390
subst 3377 3184 3362 3391 3192
intro 3392
gen 3393
mp 3365 3376 3394
gen 3395
mp 67 3361 3396
intro 3397
* 6 179
+ 3141 179
= 3399 3400
imp 61 3401
all 3402
* 179 0
+ 3147 0
= 3404 3405
ind 61
* 6 0
= 3408 1
+ 3153 0
= 1 3410
add0 3147
law 3412
refl 3405
law 3414
subst 3411 3405 3147 3413 3415
subst 709 3147 3405 3416 3161
mul0 179
law 3418
subst 3409 0 3405 3417 3419
mp 3406 3407 3420
* 154 6
= 3422 1
+ 58 6
+ 1375 154
= 3425 1
+ 60 6
+ 69 5
+ 3428 154
= 3429 1
+ 60 5
s 3431
+ 3428 17
s 3433
= 3434 1
+ 3184 1
s 3436
+ 3186 5
s 3438
= 3439 1
+ 3184 179
+ 3186 6
= 3442 2291
refl 3441
law 3444
subst 3443 3184 3141 3195 3445
= 1 3442
addS 3184 1
law 3448
subst 3447 3441 3437 3449 3445
subst 3440 3441 3400 3446 3450
= 3434 179
+ 3428 1
+ 322 5
= 3453 3454
+ 338 5
+ 3456 1
+ 339 5
= 3457 3458
all 3459
spec 29 59 375
spec 3460 1 3461
spec 3455 5 3462
refl 3432
law 3464
subst 3452 3431 3436 3463 3465
subst 3435 3437 3400 3451 3466
addS 60 5
law 3468
subst 3430 3432 3400 3467 3469
= 3425 2295
refl 3424
law 3472
subst 3471 58 60 375 3473
subst 3426 3427 3400 3470 3474
mulS 6 1
law 3476
subst 3423 3424 3400 3475 3477
intro 3478
gen 3479
mp 3403 3421 3480
gen 3481
mp 63 3398 3482
intro 3483
* 51 179
= 3485 179
imp 56 3486
all 3487
* 51 0
= 3489 0
ind 56
mul0 51
law 3492
mp 3490 3491 3493
* 51 6
= 3495 1
+ 55 51
* 51 5
+ 3498 51
= 3499 1
+ 55 0
s 3501
+ 3498 0
s 3503
= 3504 1
s 55
s 3498
= 3507 179
refl 3506
law 3509
subst 3508 55 1 375 3510
= 3504 179
add0 55
law 3513
refl 3502
law 3515
subst 3512 3501 55 3514 3516
subst 3505 3506 179 3511 3517
addS 55 0
law 3519
subst 3500 3502 179 3518 3520
mulS 51 1
law 3522
subst 3496 3497 179 3521 3523
intro 3524
gen 3525
mp 3488 3494 3526
mp 57 3484 3527
intro 3528
* 5 51
= 3530 1
+ 3147 1
+ 3153 5
= 3533 1
= 3533 13
refl 3532
law 3536
subst 3535 3147 0 3158 3537
subst 3534 2 1 3127 3538
mulS 1 0
law 3540
subst 3531 3532 1 3539 3541
gen 3542
mp 54 3529 3543
intro 3544
* 0 179
= 3546 0
imp 49 3547
all 3548
* 0 0
= 3550 0
ind 49
mul0 0
law 3553
mp 3551 3552 3554
* 0 6
= 3556 1
+ 48 0
+ 3369 0
= 3559 1
add0 48
law 3561
subst 3560 48 0 375 3562
mulS 0 1
law 3564
subst 3557 3558 0 3563 3565
intro 3566
gen 3567
mp 3549 3555 3568
mp 50 3545 3569
intro 3570
= 108 25
imp 3572 829
= 123 8
imp 3574 1157
all 3575
spec 40 17 375
spec 3576 5 3577
spec 3573 1 3578
= 130 1
= 2403 1
spec 14 5 2051
subst 3581 13 8 3582 375
subst 3580 42 8 3583 2446
mp 36 3579 3584
intro 3585
gen 3586
gen 3587
gen 3588
mp 47 3571 3589
intro 3590
+ 17 179
= 3592 2289
imp 3593 37
imp 38 3594
all 3595
= 2058 2056
imp 3597 99
ind 38
subst 3117 2056 1 2062 375
subst 262 2058 1 3600 2312
intro 3601
mp 3598 3599 3602
= 2398 9
inj 25 8
law 3605
+ 107 6
= 3607 1
subst 3608 2289 9 3350 375
= 1 3607
addS 17 1
law 3611
refl 3592
law 3613
subst 3610 3592 2398 3612 3614
subst 2401 3592 9 3609 3615
mp 3604 3606 3616
mp 36 375 3617
intro 3618
intro 3619
gen 3620
mp 3596 3603 3621
gen 3622
gen 3623
mp 41 3591 3624
intro 3625
+ 107 18
= 3627 1
+ 3228 5
= 3629 1
+ 2929 1
+ 17 107
+ 3632 1
+ 17 108
= 3633 3634
spec 2907 17 2908
spec 3635 1 3636
= 3629 13
spec 2414 5 2415
refl 19
law 3640
subst 3638 18 2929 3639 3641
subst 3630 3631 31 3637 3642
= 1 3629
+ 3228 1
+ 107 25
= 3645 3646
= 3041 2950
all 3648
spec 23 17 375
spec 3649 5 3650
spec 3647 1 3651
subst 3644 19 20 3652 3641
subst 3628 19 31 3643 3653
gen 3654
gen 3655
gen 3656
mp 35 3626 3657
intro 3658
+ 17 13
+ 130 17
= 1 3661
spec 3649 1 3650
spec 2906 5 3663
refl 26
law 3665
subst 3662 26 3660 3664 3666
= 3627 108
refl 20
law 3669
subst 3668 8 13 2323 3670
subst 3628 3660 26 3667 3671
subst 3630 20 26 3672 3652
gen 3673
gen 3674
gen 3675
mp 30 3659 3676
intro 3677
+ 18 179
+ 17 2289
= 3679 3680
imp 21 3681
all 3682
+ 8 0
+ 5 2056
= 3684 3685
ind 21
+ 18 0
= 3688 1
= 18 25
= 1 2058
refl 2056
law 3692
subst 3691 2056 1 2062 3693
refl 8
law 3695
subst 3690 1 2056 3694 3696
add0 8
law 3698
subst 3689 8 3685 3697 3699
mp 3686 3687 3700
+ 3228 6
= 3702 1
s 19
s 3629
= 3705 1
s 20
s 3627
= 3708 1
+ 17 9
+ 107 3303
= 3711 108
= 1 2303
subst 3713 2289 9 3350 2371
refl 3710
law 3715
subst 3712 9 2289 3714 3716
= 1 3711
addS 17 8
law 3719
subst 3718 3710 3707 3720 3716
subst 3709 3710 3680 3717 3721
= 3705 179
refl 3704
law 3724
subst 3723 19 20 375 3725
subst 3706 3707 3680 3722 3726
addS 18 1
law 3728
subst 3703 3704 3680 3727 3729
intro 3730
gen 3731
mp 3683 3701 3732
gen 3733
gen 3734
mp 24 3678 3735
intro 3736
+ 179 5
= 2289 3738
imp 14 3739
all 3740
= 2056 2
ind 14
+ 0 5
= 1 3744
refl 2
law 3746
subst 3745 2 1 3127 3747
subst 3115 1 2 3748 2062
mp 3742 3743 3749
= 3303 1
s 13
+ 6 17
= 1 3753
spec 11 1 375
spec 10 5 3755
refl 3738
law 3757
subst 3754 3738 3752 3756 3758
= 3303 179
refl 9
law 3761
subst 3760 8 13 375 3762
subst 3751 3752 3738 3759 3763
subst 2304 9 3738 3764 3350
intro 3765
gen 3766
mp 3741 3750 3767
gen 3768
mp 16 3737 3769
intro 3770
+ 6 179
s 2289
= 3772 3773
imp 10 3774
all 3775
+ 179 0
= 3777 2057
ind 10
+ 6 0
= 3780 1
subst 2242 1 2056 3694 2265
add0 179
law 3783
subst 3781 179 2057 3782 3784
mp 3778 3779 3785
+ 154 6
= 3787 1
s 7
s 2305
= 3790 1
s 9
s 3303
= 3793 179
refl 3792
law 3795
subst 3794 9 2289 3714 3796
= 3790 179
refl 3789
law 3799
subst 3798 7 9 375 3800
subst 3791 3792 3773 3797 3801
addS 6 1
law 3803
subst 3788 3789 3773 3802 3804
intro 3805
gen 3806
mp 3776 3786 3807
gen 3808
mp 12 3771 3809
intro 3810
+ 0 179
= 3812 179
imp 3 3813
all 3814
+ 0 0
= 3816 0
ind 3
add0 0
law 3819
mp 3817 3818 3820
+ 0 6
= 3822 1
s 2
s 3744
= 3825 179
refl 3824
law 3827
subst 3826 2 1 375 3828
addS 0 1
law 3830
subst 3823 3824 179 3829 3831
intro 3832
gen 3833
mp 3815 3821 3834
mp 4 3811 3835"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → (((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((n1 = n3) → ((n2 = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n4) + n5) = n0))))) → ((n1 = n3) ∧ (n2 = n4))))))))))) :=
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
