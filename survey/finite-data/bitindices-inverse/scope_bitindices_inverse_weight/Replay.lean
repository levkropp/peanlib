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
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
* 83 40
s 84
= 3 85
imp 86 10
all 87
imp 88 10
v n9
* 2 85
+ 91 0
= 90 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 89 97
imp 98 10
s 83
+ 100 2
* 83 26
s 102
= 101 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 83
= 33 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
v n5
s 117
* 118 40
s 119
= 25 120
imp 121 10
all 122
imp 123 10
* 2 120
+ 125 14
= 90 126
imp 127 10
all 128
imp 129 10
imp 130 10
imp 124 131
imp 132 10
* 118 26
s 134
= 32 135
imp 136 10
all 137
imp 138 10
* 2 135
+ 140 6
= 33 141
imp 142 10
all 143
imp 144 10
imp 145 10
imp 139 146
imp 147 10
= 3 40
imp 149 10
all 150
imp 151 10
v n11
* 1 153
s 154
= 25 155
imp 156 10
all 157
imp 158 10
v n12
* 2 155
+ 161 14
= 160 162
imp 163 10
all 164
imp 165 10
imp 166 10
imp 159 167
imp 168 10
* 1 90
s 170
= 32 171
imp 172 10
all 173
imp 174 10
v n10
* 2 171
+ 177 6
= 176 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 175 183
imp 184 10
* 40 0
* 6 33
+ 186 187
s 188
+ 189 2
s 5
* 191 160
s 192
= 190 193
imp 194 10
all 195
imp 196 10
v n13
* 2 193
+ 199 188
= 198 200
imp 201 10
all 202
imp 203 10
imp 204 10
imp 197 205
imp 206 10
* 14 40
+ 208 6
s 209
+ 210 2
* 191 176
s 212
= 211 213
imp 214 10
all 215
imp 216 10
* 2 213
+ 218 209
= 153 219
imp 220 10
all 221
imp 222 10
imp 223 10
imp 217 224
imp 225 10
imp 226 10
imp 207 227
imp 228 10
imp 229 10
all 230
imp 231 10
imp 185 232
imp 169 233
imp 152 234
all 235
all 236
all 237
* 2 14
= 6 239
imp 238 240
imp 148 241
imp 133 242
imp 116 243
imp 99 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
all 253
= 100 82
= 6 82
imp 255 256
+ 83 2
= 258 100
imp 259 10
all 260
imp 261 10
= 32 100
imp 263 10
all 264
imp 265 10
* 100 14
+ 267 2
* 100 0
= 268 269
imp 270 10
imp 266 271
imp 272 10
imp 273 10
all 274
imp 275 10
imp 262 276
imp 277 10
imp 257 278
imp 279 10
= 2 267
imp 255 281
* 100 2
+ 283 6
= 284 269
imp 285 10
all 286
imp 287 10
imp 288 10
imp 266 289
imp 290 10
imp 262 291
imp 292 10
imp 282 293
imp 294 10
= 6 14
= 2 82
imp 297 10
imp 296 298
imp 299 10
imp 295 300
imp 280 301
all 302
all 303
all 304
+ 269 83
= 268 306
imp 307 10
imp 266 308
imp 309 10
imp 310 10
all 311
imp 312 10
imp 262 313
imp 314 10
imp 257 315
imp 316 10
+ 267 83
= 2 318
imp 255 319
= 284 306
imp 321 10
all 322
imp 323 10
imp 324 10
imp 266 325
imp 326 10
imp 262 327
imp 328 10
imp 320 329
imp 330 10
= 2 83
imp 332 10
imp 296 333
imp 334 10
imp 331 335
imp 317 336
all 337
all 338
all 339
* 83 33
s 341
= 258 342
imp 343 10
all 344
imp 345 10
* 2 342
+ 347 82
= 40 348
imp 349 10
all 350
imp 351 10
imp 352 10
imp 346 353
imp 354 10
* 83 117
s 356
= 258 357
imp 358 10
all 359
imp 360 10
* 2 357
+ 362 82
= 26 363
imp 364 10
all 365
imp 366 10
imp 367 10
imp 361 368
imp 369 10
* 5 33
s 371
= 25 372
imp 373 10
all 374
imp 375 10
* 2 372
+ 377 14
= 40 378
imp 379 10
all 380
imp 381 10
imp 382 10
imp 376 383
imp 384 10
* 5 117
s 386
= 32 387
imp 388 10
all 389
imp 390 10
* 2 387
+ 392 6
= 26 393
imp 394 10
all 395
imp 396 10
imp 397 10
imp 391 398
imp 399 10
= 3 33
imp 401 10
all 402
imp 403 10
* 1 176
s 405
= 25 406
imp 407 10
all 408
imp 409 10
* 2 406
+ 411 14
= 153 412
imp 413 10
all 414
imp 415 10
imp 416 10
imp 410 417
imp 418 10
* 1 40
s 420
= 32 421
imp 422 10
all 423
imp 424 10
* 2 421
+ 426 6
= 90 427
imp 428 10
all 429
imp 430 10
imp 431 10
imp 425 432
imp 433 10
+ 6 0
s 435
+ 436 2
* 191 153
s 438
= 437 439
imp 440 10
all 441
imp 442 10
* 2 439
+ 444 435
= 160 445
imp 446 10
all 447
imp 448 10
imp 449 10
imp 443 450
imp 451 10
* 33 6
+ 453 14
s 454
+ 455 2
* 191 90
s 457
= 456 458
imp 459 10
all 460
imp 461 10
* 2 458
+ 463 454
= 176 464
imp 465 10
all 466
imp 467 10
imp 468 10
imp 462 469
imp 470 10
imp 471 10
imp 452 472
imp 473 10
imp 474 10
all 475
imp 476 10
imp 434 477
imp 419 478
imp 404 479
all 480
all 481
all 482
* 14 6
= 2 484
imp 483 485
imp 400 486
imp 385 487
imp 370 488
imp 355 489
all 490
all 491
all 492
all 493
all 494
all 495
all 496
all 497
* 83 6
s 499
= 101 500
imp 501 10
all 502
imp 503 10
* 2 500
+ 505 83
= 14 506
imp 507 10
all 508
imp 509 10
imp 510 10
imp 504 511
imp 512 10
= 25 90
imp 514 10
all 515
imp 516 10
* 6 100
s 518
+ 519 2
s 24
* 521 0
s 522
= 520 523
imp 524 10
all 525
imp 526 10
* 2 523
+ 528 518
= 4 529
imp 530 10
all 531
imp 532 10
imp 533 10
imp 527 534
imp 535 10
imp 64 536
imp 517 537
all 538
all 539
+ 118 2
s 33
* 542 6
s 543
= 541 544
imp 545 10
all 546
imp 547 10
* 2 544
+ 549 117
= 14 550
imp 551 10
all 552
imp 553 10
imp 554 10
imp 548 555
imp 556 10
imp 557 10
imp 540 558
imp 559 10
imp 560 10
imp 513 561
imp 562 10
imp 563 10
all 564
imp 565 10
imp 566 10
all 567
imp 568 10
= 25 40
imp 570 10
all 571
imp 572 10
imp 573 537
all 574
all 575
+ 5 2
s 26
* 578 6
s 579
= 577 580
imp 581 10
all 582
imp 583 10
* 2 580
+ 585 4
= 14 586
imp 587 10
all 588
imp 589 10
imp 590 10
imp 584 591
imp 592 10
imp 593 10
imp 576 594
imp 595 10
imp 596 10
imp 513 597
imp 598 10
imp 599 10
all 600
imp 601 10
imp 602 10
all 603
imp 604 10
+ 90 40
= 25 606
imp 607 10
all 608
imp 609 10
imp 610 537
all 611
all 612
+ 33 26
s 614
* 615 6
s 616
= 3 617
imp 618 10
all 619
imp 620 10
* 2 617
+ 622 0
= 14 623
imp 624 10
all 625
imp 626 10
imp 627 10
imp 621 628
imp 629 10
imp 630 10
imp 613 631
imp 632 10
imp 633 10
imp 513 634
imp 635 10
imp 636 10
all 637
imp 638 10
imp 639 10
all 640
imp 641 10
imp 642 485
imp 605 643
imp 569 644
all 645
all 646
all 647
all 648
all 649
* 518 2
+ 6 651
+ 283 83
* 6 653
= 652 654
all 655
all 656
imp 657 10
imp 650 658
imp 659 10
imp 660 10
imp 498 661
imp 662 10
imp 663 10
imp 340 664
imp 665 10
imp 666 10
imp 305 667
imp 668 10
imp 669 10
imp 254 670
imp 671 10
imp 672 10
imp 81 673
imp 674 10"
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
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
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
imp 229 369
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
* 283 364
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
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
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
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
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
imp 264 497
imp 229 498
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
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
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
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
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
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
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
imp 699 325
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
* 51 690
s 717
= 665 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 112
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
s 51
+ 733 1
* 51 512
s 735
= 734 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 51
= 519 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
* 563 690
s 750
= 169 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 17
= 723 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
* 563 512
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 519 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
= 665 690
imp 780 89
all 781
imp 782 89
v n11
* 283 784
s 785
= 169 786
imp 787 89
all 788
imp 789 89
v n12
* 1 786
+ 792 17
= 791 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 790 798
imp 799 89
* 283 723
s 801
= 7 802
imp 803 89
all 804
imp 805 89
v n10
* 1 802
+ 808 5
= 807 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 806 814
imp 815 89
* 690 112
* 5 519
+ 817 818
s 819
+ 820 1
s 561
* 822 791
s 823
= 821 824
imp 825 89
all 826
imp 827 89
v n13
* 1 824
+ 830 819
= 829 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 828 836
imp 837 89
* 17 690
+ 839 5
s 840
+ 841 1
* 822 807
s 843
= 842 844
imp 845 89
all 846
imp 847 89
* 1 844
+ 849 840
= 784 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 848 855
imp 856 89
imp 857 89
imp 838 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 816 863
imp 800 864
imp 783 865
all 866
all 867
all 868
* 1 17
= 5 870
imp 869 871
imp 779 872
imp 764 873
imp 749 874
imp 732 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
all 883
all 884
= 665 364
imp 886 89
all 887
imp 888 89
* 127 112
+ 890 17
= 891 364
imp 892 89
imp 889 893
imp 894 89
= 7 364
imp 896 89
all 897
imp 898 89
* 127 5
+ 900 1
= 901 364
imp 902 89
imp 899 903
imp 904 89
= 112 5
= 17 1
imp 907 89
imp 906 908
imp 909 89
imp 905 910
imp 895 911
all 912
all 913
all 914
all 915
all 916
all 917
= 17 0
= 5 0
imp 919 920
= 7 127
imp 922 89
all 923
imp 924 89
+ 348 1
= 926 127
imp 927 89
imp 925 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 493 933
imp 934 89
imp 921 935
imp 936 89
imp 919 191
+ 148 1
= 939 127
imp 940 89
imp 925 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 493 946
imp 947 89
imp 938 948
imp 949 89
imp 950 104
imp 937 951
all 952
all 953
all 954
all 955
+ 69 1
= 957 112
imp 958 89
imp 423 959
imp 960 89
imp 961 937
all 962
all 963
all 964
all 965
= 5 112
imp 919 967
= 169 112
imp 969 89
all 970
imp 971 89
+ 238 17
= 973 127
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 493 980
imp 981 89
imp 968 982
imp 983 89
= 1 112
imp 919 985
+ 238 5
= 987 127
imp 988 89
all 989
imp 990 89
imp 991 89
imp 423 992
imp 993 89
imp 493 994
imp 995 89
imp 986 996
imp 997 89
imp 998 104
imp 984 999
all 1000
all 1001
all 1002
all 1003
imp 961 998
all 1005
all 1006
all 1007
all 1008
= 733 0
imp 1010 920
= 216 733
imp 1012 89
all 1013
imp 1014 89
= 7 733
imp 1016 89
all 1017
imp 1018 89
* 733 17
+ 1020 1
* 733 112
= 1021 1022
imp 1023 89
imp 1019 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1015 1029
imp 1030 89
imp 1011 1031
imp 1032 89
= 1 1020
imp 1010 1034
* 733 1
+ 1036 5
= 1037 1022
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1019 1042
imp 1043 89
imp 1015 1044
imp 1045 89
imp 1035 1046
imp 1047 89
= 5 17
imp 1049 192
imp 1050 89
imp 1048 1051
imp 1033 1052
all 1053
all 1054
all 1055
+ 1022 51
= 1021 1057
imp 1058 89
imp 1019 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1015 1064
imp 1065 89
imp 1011 1066
imp 1067 89
+ 1020 51
= 1 1069
imp 1010 1070
= 1037 1057
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1019 1076
imp 1077 89
imp 1015 1078
imp 1079 89
imp 1071 1080
imp 1081 89
= 1 51
imp 1083 89
imp 1049 1084
imp 1085 89
imp 1082 1086
imp 1068 1087
all 1088
all 1089
all 1090
* 51 519
s 1092
= 216 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 0
= 690 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
* 51 364
s 1107
= 216 1108
imp 1109 89
all 1110
imp 1111 89
* 1 1108
+ 1113 0
= 512 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1112 1119
imp 1120 89
* 561 519
s 1122
= 169 1123
imp 1124 89
all 1125
imp 1126 89
* 1 1123
+ 1128 17
= 690 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1127 1134
imp 1135 89
* 561 364
s 1137
= 7 1138
imp 1139 89
all 1140
imp 1141 89
* 1 1138
+ 1143 5
= 512 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1142 1149
imp 1150 89
= 665 519
imp 1152 89
all 1153
imp 1154 89
* 283 807
s 1156
= 169 1157
imp 1158 89
all 1159
imp 1160 89
* 1 1157
+ 1162 17
= 784 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1161 1168
imp 1169 89
* 283 690
s 1171
= 7 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 5
= 723 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
+ 5 112
s 1186
+ 1187 1
* 822 784
s 1189
= 1188 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 1186
= 791 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
* 519 5
+ 1204 17
s 1205
+ 1206 1
* 822 723
s 1208
= 1207 1209
imp 1210 89
all 1211
imp 1212 89
* 1 1209
+ 1214 1205
= 807 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1213 1220
imp 1221 89
imp 1222 89
imp 1203 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1185 1228
imp 1170 1229
imp 1155 1230
all 1231
all 1232
all 1233
= 1 69
imp 1234 1235
imp 1151 1236
imp 1136 1237
imp 1121 1238
imp 1106 1239
all 1240
all 1241
all 1242
all 1243
all 1244
all 1245
all 1246
all 1247
* 51 5
s 1249
= 734 1250
imp 1251 89
all 1252
imp 1253 89
* 1 1250
+ 1255 51
= 17 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1254 1261
imp 1262 89
= 169 0
imp 1264 89
all 1265
imp 1266 89
* 5 512
s 1268
+ 1269 1
s 168
* 1271 112
s 1272
= 1270 1273
imp 1274 89
all 1275
imp 1276 89
* 1 1273
+ 1278 1268
= 127 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 1277 1284
imp 1285 89
imp 325 1286
imp 1267 1287
all 1288
all 1289
= 665 1250
imp 1291 89
all 1292
imp 1293 89
+ 1255 112
= 17 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1294 1300
imp 1301 89
imp 1302 89
imp 1290 1303
imp 1304 89
imp 1305 89
imp 1263 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 1083
all 1315
all 1316
s 512
= 169 1318
imp 1319 89
all 1320
imp 1321 89
s 818
+ 1323 1
= 1324 1273
imp 1325 89
all 1326
imp 1327 89
+ 1278 818
= 127 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1328 1334
imp 1335 89
imp 325 1336
imp 1322 1337
all 1338
all 1339
* 822 5
s 1341
= 665 1342
imp 1343 89
all 1344
imp 1345 89
* 1 1342
+ 1347 112
= 17 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1346 1353
imp 1354 89
imp 1355 89
imp 1340 1356
imp 1357 89
imp 1358 89
imp 1263 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
= 169 519
imp 1368 89
all 1369
imp 1370 89
* 5 690
s 1372
+ 1373 1
= 1374 1273
imp 1375 89
all 1376
imp 1377 89
+ 1278 1372
= 127 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1378 1384
imp 1385 89
imp 325 1386
imp 1371 1387
all 1388
all 1389
* 563 5
s 1391
= 665 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 112
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1390 1406
imp 1407 89
imp 1408 89
imp 1263 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
* 1 112
= 5 1418
imp 1419 89
imp 1417 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1367 1425
all 1426
all 1427
all 1428
= 562 1392
imp 1430 89
all 1431
imp 1432 89
+ 1397 127
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
imp 1441 89
imp 1390 1442
imp 1443 89
imp 1444 89
imp 1263 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1417 104
imp 1453 1454
all 1455
all 1456
all 1457
all 1458
* 168 690
s 1460
= 7 1461
imp 1462 89
all 1463
imp 1464 89
* 1 1461
+ 1466 5
= 723 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1465 1472
imp 1473 89
imp 1474 528
imp 511 1475
all 1476
all 1477
= 364 643
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 641 1483
imp 1484 89
imp 1485 528
imp 972 1486
imp 1478 1487
all 1488
all 1489
all 1490
all 1491
all 1492
all 1493
all 1494
imp 683 1337
all 1496
all 1497
imp 679 89
imp 1498 1499
imp 1500 89
imp 1501 89
imp 1263 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
* 112 364
s 1511
+ 1512 1
= 1513 1342
imp 1514 89
all 1515
imp 1516 89
+ 1347 1511
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 1525 89
imp 1340 1526
imp 1527 89
imp 1528 89
imp 1263 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1510 1537
all 1538
all 1539
all 1540
* 5 723
s 1542
+ 1543 1
= 1544 1273
imp 1545 89
all 1546
imp 1547 89
+ 1278 1542
= 127 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 325 1556
imp 683 1557
all 1558
all 1559
imp 1560 1499
imp 1561 89
imp 1562 89
imp 1263 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
+ 690 512
= 169 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 1557
all 1577
all 1578
* 364 112
s 1580
+ 1581 1
+ 512 127
s 1583
* 1584 5
s 1585
= 1582 1586
imp 1587 89
all 1588
imp 1589 89
* 1 1586
+ 1591 1580
= 17 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1590 1597
imp 1598 89
imp 1599 89
imp 1579 1600
imp 1601 89
imp 1602 89
imp 1263 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1571 1611
all 1612
all 1613
imp 1510 1614
all 1615
all 1616
all 1617
= 169 723
imp 1619 89
all 1620
imp 1621 89
* 5 733
s 1623
+ 1624 1
= 1625 1273
imp 1626 89
all 1627
imp 1628 89
+ 1278 1623
= 127 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1629 1635
imp 1636 89
imp 325 1637
imp 1622 1638
all 1639
all 1640
+ 563 1
s 519
* 1643 5
s 1644
= 1642 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 364
= 17 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1649 1656
imp 1657 89
imp 1658 89
imp 1641 1659
imp 1660 89
imp 1661 89
imp 1263 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
= 169 690
imp 1671 89
all 1672
imp 1673 89
imp 1674 1638
all 1675
all 1676
* 1318 5
s 1678
= 562 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 127
= 17 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
imp 1692 89
imp 1677 1693
imp 1694 89
imp 1695 89
imp 1263 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
+ 723 690
= 169 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 1638
all 1710
all 1711
+ 519 512
s 1713
* 1714 5
s 1715
= 665 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 112
= 17 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
imp 1729 89
imp 1712 1730
imp 1731 89
imp 1732 89
imp 1263 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 1235
imp 1704 1742
imp 1670 1743
all 1744
all 1745
all 1746
all 1747
all 1748
* 1623 1
+ 5 1750
+ 1036 51
* 5 1752
= 1751 1753
all 1754
all 1755
imp 1756 89
imp 1749 1757
imp 1758 89
imp 1759 89
imp 1248 1760
imp 1761 89
imp 1762 89
imp 1091 1763
imp 1764 89
imp 1765 89
imp 1056 1766
imp 1767 89
imp 1768 89
imp 885 1769
imp 1770 89
hyp
mp 716 1772 1772
mp 885 1772 1772
mp 1056 1772 1772
mp 1091 1772 1772
mp 1248 1772 1772
mp 1749 1772 1772
mp 1756 1778 1772
intro 1779
mp 1759 1777 1780
intro 1781
mp 1762 1776 1782
intro 1783
mp 1765 1775 1784
intro 1785
mp 1768 1774 1786
intro 1787
mp 1771 1773 1788
intro 1789
intro 1790
* 17 733
* 1792 5
+ 17 1793
= 1794 1
+ 64 5
+ 64 1796
* 733 5
+ 1798 51
* 17 1799
= 1 1800
= 1800 1
+ 1 1
+ 51 1803
* 5 1804
+ 5 5
+ 51 1806
* 17 1807
= 1808 1
+ 64 64
+ 5 1810
* 5 17
+ 1812 1812
+ 17 1813
= 1814 1
+ 5 64
+ 64 1816
+ 17 1812
+ 1812 1818
+ 1812 1
= 1819 1820
= 25 42
spec 15 5 1772
spec 1822 64 1823
refl 1817
law 1825
subst 1821 1816 1796 1824 1826
+ 17 1820
+ 1812 25
= 1828 1829
+ 112 8
+ 5 113
= 1831 1832
all 1833
spec 34 5 1772
spec 1834 64 1835
spec 1830 64 1836
subst 1815 1817 1797 1827 1837
* 5 51
* 5 1803
+ 1839 1840
* 17 51
* 17 1806
+ 1842 1843
= 1844 1
+ 5 1840
+ 17 1843
= 1847 25
= 1843 1
+ 59 59
+ 69 69
= 1851 1
+ 64 59
+ 1812 69
= 1854 1820
= 70 870
spec 66 5 1772
spec 1856 1 1857
refl 1853
law 1859
subst 1855 59 64 1858 1860
+ 1 69
= 1851 1862
refl 1850
law 1864
subst 1863 59 64 1858 1865
subst 1852 1853 1810 1861 1866
* 112 8
+ 148 238
= 1868 1869
all 1870
spec 74 5 1772
spec 1871 1 1872
spec 72 1 1873
subst 1849 1850 1810 1867 1874
refl 1846
law 1876
subst 1848 1840 1810 1875 1877
+ 1 1843
= 1844 1879
spec 53 5 1772
refl 1841
law 1882
subst 1880 1839 5 1881 1883
subst 1845 1846 1811 1878 1884
* 17 216
+ 1842 70
= 1886 1887
spec 1871 51 1872
spec 1888 1803 1889
subst 1809 1841 1811 1885 1890
subst 1809 1811 1797 1838 1891
= 1800 70
= 1799 1
+ 1803 51
+ 1806 51
= 1896 1
+ 1 216
+ 5 216
+ 51 8
= 1899 1900
spec 34 1 1772
spec 33 51 1902
spec 1901 1 1903
+ 1 51
+ 1 1905
+ 5 51
+ 5 1907
= 1908 8
spec 15 1 1772
spec 14 51 1910
refl 1906
law 1912
subst 1909 1905 216 1911 1913
+ 1806 1
+ 5 8
= 1915 1916
spec 23 1 1772
spec 22 1 1918
spec 1917 51 1919
subst 1897 1906 1898 1914 1920
subst 1897 1898 1804 1904 1921
= 1799 1905
= 1798 1
+ 51 51
* 1925 1
* 1925 5
= 1927 1
+ 55 55
+ 1249 1249
= 1930 1
+ 1 55
+ 5 1249
= 1933 8
spec 56 1 1772
refl 1932
law 1936
subst 1934 55 1 1935 1937
+ 1 1249
= 1930 1939
refl 1929
law 1941
subst 1940 55 1 1935 1942
subst 1931 1932 1803 1938 1943
= 1926 1929
+ 51 5
* 1946 1
+ 55 59
= 1947 1948
all 1949
spec 80 51 1772
spec 1950 51 1951
spec 1945 1 1952
subst 1928 1929 1803 1944 1953
= 1798 64
= 1 1925
= 1925 1
+ 51 0
s 1958
= 1959 193
add0 51
law 1961
refl 1959
law 1963
subst 1960 1958 51 1962 1964
addS 51 0
law 1966
subst 1957 1959 733 1965 1967
refl 1925
law 1969
subst 1956 1925 733 1968 1970
refl 1036
law 1972
subst 1955 733 1925 1971 1973
subst 1924 1926 1803 1954 1974
refl 1752
law 1976
subst 1923 1036 1803 1975 1977
subst 1894 1895 1804 1922 1978
refl 1753
law 1980
subst 1893 1752 1804 1979 1981
subst 1802 1805 1797 1892 1982
subst 1801 1753 1797 1983 1981
= 1794 25
= 1793 1
* 1806 1
+ 17 17
* 1988 5
= 1989 1
* 1988 1
+ 70 70
= 1991 1992
* 135 1
+ 238 59
= 1994 1995
all 1996
spec 80 5 1772
spec 1997 5 1998
spec 1993 1 1999
subst 1990 1850 1810 1867 2000
= 1793 64
= 1792 1
* 5 1925
* 17 1925
= 2005 1
+ 1839 1839
+ 1842 1842
= 2008 1
+ 5 1839
+ 17 1842
= 2011 25
refl 2010
law 2013
subst 2012 1839 5 1881 2014
+ 1 1842
= 2008 2016
refl 2007
law 2018
subst 2017 1839 5 1881 2019
subst 2009 2010 1806 2015 2020
spec 1888 51 1889
subst 2006 2007 1806 2021 2022
= 1792 70
refl 1623
law 2025
subst 2024 733 1925 1971 2026
subst 2003 2004 1806 2023 2027
refl 1750
law 2029
subst 2002 1623 1806 2028 2030
subst 1986 1987 1810 2001 2031
refl 1751
law 2033
subst 1985 1750 1810 2032 2034
subst 1795 1811 1797 1838 2035
subst 1795 1797 1753 1984 2036
gen 2037
gen 2038
mp 1756 1791 2039
intro 2040
* 364 127
s 2042
+ 2043 1
= 2044 1716
imp 2045 89
all 2046
imp 2047 89
+ 1721 2042
= 17 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2048 2054
imp 2055 89
imp 2056 89
imp 1712 2057
imp 2058 89
imp 2059 89
imp 1263 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
+ 807 723
= 169 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 1638
all 2074
all 2075
+ 690 519
s 2077
* 2078 5
s 2079
= 562 2080
imp 2081 89
all 2082
imp 2083 89
* 1 2080
+ 2085 127
= 17 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2084 2091
imp 2092 89
imp 2093 89
imp 2076 2094
imp 2095 89
imp 2096 89
imp 1263 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
= 665 2080
imp 2106 89
all 2107
imp 2108 89
+ 2085 112
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
imp 2117 89
imp 2076 2118
imp 2119 89
imp 2120 89
imp 1263 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 104
imp 2105 2130
+ 784 807
= 169 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 1638
all 2137
all 2138
s 1705
* 2140 5
s 2141
= 562 2142
imp 2143 89
all 2144
imp 2145 89
* 1 2142
+ 2147 127
= 17 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2146 2153
imp 2154 89
imp 2155 89
imp 2139 2156
imp 2157 89
imp 2158 89
imp 1263 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
= 665 2142
imp 2168 89
all 2169
imp 2170 89
+ 2147 112
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2171 2177
imp 2178 89
imp 2179 89
imp 2139 2180
imp 2181 89
imp 2182 89
imp 1263 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 104
imp 2167 2192
all 2193
imp 1371 1638
all 2195
all 2196
imp 2197 1442
imp 2198 89
imp 2199 89
imp 1263 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2197 1406
imp 2209 89
imp 2210 89
imp 1263 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 104
imp 2208 2220
all 2221
all 2222
+ 127 112
spec 1458 733 1772
spec 2223 2224 2225
spec 2194 1 2226
spec 2131 69 2227
mp 1741 2228 1772
= 665 1645
imp 2230 89
all 2231
imp 2232 89
+ 1650 112
= 17 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2233 2239
imp 2240 89
imp 2241 89
imp 1641 2242
imp 2243 89
imp 2244 89
imp 1263 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
* 512 112
s 2254
+ 2255 1
= 2256 2080
imp 2257 89
all 2258
imp 2259 89
+ 2085 2254
= 17 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 2268 89
imp 2076 2269
imp 2270 89
imp 2271 89
imp 1263 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2253 2280
imp 683 1638
all 2282
all 2283
imp 2284 1499
imp 2285 89
imp 2286 89
imp 1263 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
+ 784 512
= 169 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 1638
all 2301
all 2302
* 519 112
s 2304
+ 2305 1
+ 723 127
s 2307
* 2308 5
s 2309
= 2306 2310
imp 2311 89
all 2312
imp 2313 89
* 1 2310
+ 2315 2304
= 17 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2314 2321
imp 2322 89
imp 2323 89
imp 2303 2324
imp 2325 89
imp 2326 89
imp 1263 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2295 2335
all 2336
= 169 807
imp 2338 89
all 2339
imp 2340 89
imp 2341 1638
all 2342
all 2343
s 690
* 2345 5
s 2346
= 665 2347
imp 2348 89
all 2349
imp 2350 89
* 1 2347
+ 2352 112
= 17 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2351 2358
imp 2359 89
imp 2360 89
imp 2344 2361
imp 2362 89
imp 2363 89
imp 1263 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
+ 791 512
= 169 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 1638
all 2378
all 2379
+ 807 127
s 2381
* 2382 5
s 2383
= 1582 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 1580
= 17 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2397 89
imp 2380 2398
imp 2399 89
imp 2400 89
imp 1263 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2295 2409
all 2410
all 2411
imp 2372 2412
imp 1576 1638
all 2414
all 2415
imp 2416 1600
imp 2417 89
imp 2418 89
imp 1263 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2295 2427
all 2428
all 2429
imp 2295 2430
all 2431
spec 1617 733 1772
spec 2432 127 2433
spec 2413 17 2434
mp 1670 2435 1772
spec 2337 112 2436
spec 2281 5 2437
mp 1704 2438 1772
mp 2068 2229 2439
intro 2440
intro 2441
intro 2442
gen 2443
gen 2444
gen 2445
gen 2446
gen 2447
mp 1749 2041 2448
intro 2449
imp 1322 1557
all 2451
all 2452
imp 2453 1356
imp 2454 89
imp 2455 89
imp 1263 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
+ 690 1318
= 169 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 1557
all 2470
all 2471
+ 512 561
s 2473
* 2474 5
s 2475
= 1582 2476
imp 2477 89
all 2478
imp 2479 89
* 1 2476
+ 2481 1580
= 17 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2480 2487
imp 2488 89
imp 2489 89
imp 2472 2490
imp 2491 89
imp 2492 89
imp 1263 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2464 2501
all 2502
imp 1613 2503
all 2504
imp 1267 1387
all 2506
all 2507
imp 2508 1303
imp 2509 89
imp 2510 89
imp 1263 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
+ 519 0
= 169 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 1387
all 2525
all 2526
s 890
+ 2528 1
+ 364 0
s 2530
* 2531 5
s 2532
= 2529 2533
imp 2534 89
all 2535
imp 2536 89
* 1 2533
+ 2538 890
= 17 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2537 2544
imp 2545 89
imp 2546 89
imp 2527 2547
imp 2548 89
imp 2549 89
imp 1263 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2519 2558
all 2559
ind 1613
+ 690 0
= 169 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 1557
all 2567
all 2568
+ 512 0
s 2570
* 2571 5
s 2572
= 665 2573
imp 2574 89
all 2575
imp 2576 89
* 1 2573
+ 2578 112
= 17 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2577 2584
imp 2585 89
imp 2586 89
imp 2569 2587
imp 2588 89
imp 2589 89
imp 1263 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
= 70 17
= 1 5
imp 1267 1557
all 2601
all 2602
imp 2603 1303
imp 2604 89
imp 2605 89
imp 1263 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 1083
spec 1316 112 1772
spec 2615 1 2616
mp 2519 2617 1772
refl 1
law 2619
subst 2600 1 51 2618 2620
subst 2599 51 1 2621 1881
refl 59
law 2623
subst 1235 59 5 2622 2624
imp 511 1557
all 2626
all 2627
* 283 5
s 2629
= 1642 2630
imp 2631 89
all 2632
imp 2633 89
* 1 2630
+ 2635 364
= 17 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2634 2641
imp 2642 89
imp 2643 89
imp 2628 2644
imp 2645 89
imp 2646 89
imp 1263 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
+ 17 0
+ 112 0
= 1 2657
add0 17
law 2659
refl 2656
law 2661
subst 2658 2656 17 2660 2662
subst 2655 17 2656 2663 1772
subst 2598 5 59 2625 2664
intro 2665
gen 2666
mp 2560 2561 2667
* 5 807
s 2669
+ 2670 1
= 2671 1273
imp 2672 89
all 2673
imp 2674 89
+ 1278 2669
= 127 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2675 2681
imp 2682 89
imp 325 2683
imp 1371 2684
all 2685
all 2686
imp 2687 1406
imp 2688 89
imp 2689 89
imp 1263 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
* 1 364
= 5 2699
imp 2700 89
imp 2698 2701
imp 2702 89
imp 2703 89
all 2704
= 169 1643
imp 2706 89
all 2707
imp 2708 89
imp 2709 2684
all 2710
all 2711
s 563
* 2713 5
s 2714
= 665 2715
imp 2716 89
all 2717
imp 2718 89
* 1 2715
+ 2720 112
= 17 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2719 2726
imp 2727 89
imp 2728 89
imp 2712 2729
imp 2730 89
imp 2731 89
imp 1263 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
* 5 784
s 2741
+ 2742 1
= 2743 1273
imp 2744 89
all 2745
imp 2746 89
+ 1278 2741
= 127 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2747 2753
imp 2754 89
imp 325 2755
imp 1674 2756
all 2757
all 2758
= 665 1679
imp 2760 89
all 2761
imp 2762 89
+ 1684 112
= 17 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2763 2769
imp 2770 89
imp 2771 89
imp 2759 2772
imp 2773 89
imp 2774 89
imp 1263 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
* 1 512
= 5 2784
imp 2785 89
imp 2783 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2740 2791
imp 1322 2756
all 2793
all 2794
imp 2795 1356
imp 2796 89
imp 2797 89
imp 1263 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
* 5 791
s 2807
+ 2808 1
= 2809 1273
imp 2810 89
all 2811
imp 2812 89
+ 1278 2807
= 127 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2813 2819
imp 2820 89
imp 325 2821
imp 1371 2822
all 2823
all 2824
imp 2825 1406
imp 2826 89
imp 2827 89
imp 1263 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
* 1 519
= 5 2837
imp 2838 89
imp 2836 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2806 2844
all 2845
spec 1428 127 1772
spec 2846 5 2847
spec 2792 1 2848
mp 2464 2849 1772
+ 723 1643
= 169 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 2684
all 2856
all 2857
* 512 127
s 2859
+ 2860 1
+ 519 563
s 2862
* 2863 5
s 2864
= 2861 2865
imp 2866 89
all 2867
imp 2868 89
* 1 2865
+ 2870 2859
= 17 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2869 2876
imp 2877 89
imp 2878 89
imp 2858 2879
imp 2880 89
imp 2881 89
imp 1263 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
+ 807 2345
= 169 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 2756
all 2896
all 2897
s 2465
* 2899 5
s 2900
= 665 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 112
= 17 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
imp 2914 89
imp 2898 2915
imp 2916 89
imp 2917 89
imp 1263 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
* 238 364
* 900 512
= 2928 1
* 112 2699
* 127 1268
* 127 1
= 2931 2932
= 1 17
refl 5
law 2935
subst 2934 5 2699 1772 2936
refl 2930
law 2938
subst 2933 2699 5 2937 2939
* 1 1511
= 1 2931
= 2931 1
* 1418 364
* 5 127
* 2945 1
* 5 2932
= 2946 2947
spec 86 1 1772
spec 85 112 2949
spec 2948 364 2950
= 2928 2784
* 1 127
= 2932 2953
spec 66 112 1772
spec 2954 1 2955
refl 2927
law 2957
subst 2952 238 1418 2956 2958
= 1 2928
* 900 1
* 127 59
= 2961 2962
* 364 5
* 2964 1
* 364 59
= 2965 2966
all 2967
spec 86 112 1772
spec 2968 1 2969
spec 2963 364 2970
subst 2960 2927 2930 2971 2958
subst 2943 2927 2944 2959 2972
subst 2943 2944 2941 2951 2973
subst 2942 2930 2941 2974 2939
subst 2929 2944 2941 2951 2959
subst 2929 2941 2930 2975 2976
subst 2929 2930 148 2940 2977
imp 511 2756
all 2979
all 2980
* 519 127
* 2982 723
s 2983
+ 2984 1
= 2985 2630
imp 2986 89
all 2987
imp 2988 89
+ 2635 2983
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
imp 2997 89
imp 2981 2998
imp 2999 89
imp 3000 89
imp 1263 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
s 133
+ 127 168
+ 364 112
s 3012
= 3013 1
+ 17 127
+ 51 3015
+ 364 283
= 1 3017
= 3017 1
+ 51 17
+ 127 3020
+ 51 112
+ 364 3022
= 3023 1
+ 51 133
+ 51 3012
= 3026 216
+ 364 1
+ 1 364
= 3028 3029
spec 15 127 1772
spec 3030 17 3031
refl 3025
law 3033
subst 3027 133 3015 3032 3034
+ 364 216
+ 51 3028
= 3036 3037
+ 512 8
+ 512 1
+ 5 3040
= 3039 3041
all 3042
spec 34 127 1772
spec 3043 51 3044
spec 3038 17 3045
subst 3024 3025 3016 3035 3046
= 3017 3028
= 283 1
+ 17 51
+ 1 112
= 113 3051
spec 15 17 1772
spec 3052 51 3053
+ 112 51
= 1 3055
= 3055 1
s 2656
s 2657
= 3059 193
refl 3058
law 3061
subst 3060 2656 17 2660 3062
addS 17 0
law 3064
subst 3057 3058 168 3063 3065
refl 3050
law 3067
subst 3056 3050 168 3066 3068
subst 3049 3050 3020 3054 3069
refl 3011
law 3071
subst 3048 168 3020 3070 3072
subst 3019 3021 3016 3047 3073
subst 3018 3011 3016 3074 3072
+ 3015 51
+ 112 364
+ 3077 51
= 3078 1
+ 51 127
+ 17 3080
+ 112 216
+ 51 113
= 3082 3083
+ 127 8
+ 5 128
= 3085 3086
all 3087
spec 34 17 1772
spec 3088 51 3089
spec 3084 127 3090
+ 127 51
+ 17 3092
+ 364 51
+ 112 3094
= 3095 113
spec 3030 51 3031
refl 3093
law 3098
subst 3096 3092 3080 3097 3099
+ 3077 1
+ 112 3028
= 3101 3102
+ 127 5
+ 3104 1
= 3105 3085
all 3106
spec 23 17 1772
spec 3107 127 3108
spec 3103 51 3109
subst 3079 3093 3081 3100 3110
subst 3079 3081 3016 3091 3111
s 3015
= 1 3078
+ 3015 0
s 3115
+ 3077 0
s 3117
= 3118 193
add0 3015
law 3120
refl 3116
law 3122
subst 3119 3115 3015 3121 3123
addS 3015 0
law 3125
subst 3079 3116 3113 3124 3126
refl 3076
law 3128
subst 3114 3076 3113 3127 3129
= 3013 193
refl 3010
law 3132
subst 3131 133 3015 3032 3133
subst 3014 3113 3076 3130 3134
subst 3014 3076 3016 3112 3135
subst 3014 3016 3011 3075 3136
+ 723 519
= 169 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 2684
all 3143
all 3144
+ 519 364
s 3146
* 3147 5
s 3148
= 2256 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 2254
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
imp 3162 89
imp 3145 3163
imp 3164 89
imp 3165 89
imp 1263 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
+ 807 690
= 169 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 2756
all 3180
all 3181
s 1572
* 3183 5
s 3184
= 665 3185
imp 3186 89
all 3187
imp 3188 89
* 1 3185
+ 3190 112
= 17 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3189 3196
imp 3197 89
imp 3198 89
imp 3182 3199
imp 3200 89
imp 3201 89
imp 1263 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
s 3175
= 169 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 2756
all 3216
all 3217
* 112 723
s 3219
+ 3220 1
s 3183
* 3222 5
s 3223
= 3221 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 3219
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
imp 3237 89
imp 3218 3238
imp 3239 89
imp 3240 89
imp 1263 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3210 3249
imp 683 2822
all 3251
all 3252
imp 3253 1499
imp 3254 89
imp 3255 89
imp 1263 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 1322 2822
all 3265
all 3266
* 112 807
s 3268
+ 3269 1
= 3270 1342
imp 3271 89
all 3272
imp 3273 89
+ 1347 3268
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3274 3280
imp 3281 89
imp 3282 89
imp 3267 3283
imp 3284 89
imp 3285 89
imp 1263 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3264 3294
all 3295
spec 1540 364 1772
spec 3296 133 3297
spec 3250 238 3298
= 2306 3185
imp 3300 89
all 3301
imp 3302 89
+ 3190 2304
= 17 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3303 3309
imp 3310 89
imp 3311 89
imp 3182 3312
imp 3313 89
imp 3314 89
imp 1263 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 2783 3323
spec 3324 1 1772
mp 2698 3325 1772
mp 3174 3299 3326
subst 3009 3010 3011 3137 3327
subst 2926 2927 148 2978 3328
intro 3329
mp 2700 1772 1772
intro 3331
intro 3332
mp 2702 1772 3333
intro 3334
dne 3335
mp 2700 3330 3336
intro 3337
mp 2698 1772 1772
intro 3339
intro 3340
mp 2702 1772 3341
intro 3342
dne 3343
mp 2698 3338 3344
intro 3345
mp 2703 3346 1772
mp 2890 1772 3347
intro 3348
gen 3349
mp 2705 2850 3350
intro 3351
dne 3352
intro 3353
gen 3354
intro 3355
gen 3356
mp 2505 2668 3357
intro 3358
gen 3359
gen 3360
gen 3361
mp 1618 2450 3362
intro 3363
imp 2709 1387
all 3365
all 3366
* 127 512
s 3368
+ 3369 1
= 3370 2715
imp 3371 89
all 3372
imp 3373 89
+ 2720 3368
= 17 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3374 3380
imp 3381 89
imp 3382 89
imp 3367 3383
imp 3384 89
imp 3385 89
imp 1263 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
= 169 2345
imp 3395 89
all 3396
imp 3397 89
imp 3398 1557
all 3399
all 3400
* 364 519
s 3402
+ 3403 1
s 1318
* 3405 5
s 3406
= 3404 3407
imp 3408 89
all 3409
imp 3410 89
* 1 3407
+ 3412 3402
= 17 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3411 3418
imp 3419 89
imp 3420 89
imp 3401 3421
imp 3422 89
imp 3423 89
imp 1263 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
= 7 381
imp 3433 89
all 3434
imp 3435 89
* 1 381
+ 3437 5
= 512 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3436 3443
imp 3444 89
imp 3445 325
imp 3398 3446
all 3447
all 3448
imp 3449 89
imp 3420 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
s 1643
* 3458 5
s 3459
= 665 3460
imp 3461 89
all 3462
imp 3463 89
* 1 3460
+ 3465 112
= 17 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
s 723
= 169 3474
imp 3475 89
all 3476
imp 3477 89
imp 528 325
imp 3478 3479
all 3480
all 3481
imp 3482 89
imp 3473 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
* 17 127
= 723 692
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 689 3497
imp 3498 89
imp 3499 325
imp 683 3500
all 3501
all 3502
imp 3503 89
imp 679 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
all 3512
all 3513
spec 715 5 1772
spec 3514 1 3515
spec 713 283 3516
spec 3491 3492 3517
imp 3478 2684
all 3519
all 3520
* 512 690
s 3522
+ 3523 1
= 3524 3460
imp 3525 89
all 3526
imp 3527 89
+ 3465 3522
= 17 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3528 3534
imp 3535 89
imp 3536 89
imp 3521 3537
imp 3538 89
imp 3539 89
imp 1263 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
s 807
= 169 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 2756
all 3554
all 3555
* 519 723
s 3557
+ 3558 1
s 2345
* 3560 5
s 3561
= 3559 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 3557
= 17 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
imp 3575 89
imp 3556 3576
imp 3577 89
imp 3578 89
imp 1263 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
= 112 1256
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 1254 3592
imp 3593 89
= 364 318
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 307 3599
imp 3600 89
= 364 2676
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 2675 3606
imp 3607 89
imp 3601 3608
imp 3478 3609
all 3610
all 3611
= 112 3529
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3528 3617
imp 3618 89
imp 3619 89
imp 3612 3620
imp 3621 89
imp 3622 89
imp 3594 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
spec 3585 5 1772
spec 3626 1 1772
* 51 112
s 3631
= 734 3632
imp 3633 89
all 3634
imp 3635 89
* 1 3632
+ 3637 51
= 127 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3636 3643
imp 3644 89
= 216 1318
imp 3646 89
all 3647
imp 3648 89
= 216 1643
imp 3650 89
all 3651
imp 3652 89
* 51 127
s 3654
= 7 3655
imp 3656 89
all 3657
imp 3658 89
* 1 3655
+ 3660 5
= 364 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3659 3666
imp 3667 89
* 51 17
s 3669
= 7 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 5
= 112 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
imp 3668 3683
imp 3653 3684
spec 3448 0 1772
spec 3685 51 3686
spec 220 364 1772
mp 3649 3687 3688
mp 3645 3689 1772
mp 1263 1772 3690
= 5 519
imp 3692 89
* 1271 364
s 3694
= 1544 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 1542
= 512 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
+ 1271 1
= 3709 2345
imp 3710 89
all 3711
imp 3712 89
s 283
+ 3714 1
= 3715 3474
imp 3716 89
all 3717
imp 3718 89
* 3714 512
s 3720
= 7 3721
imp 3722 89
all 3723
imp 3724 89
* 1 3721
+ 3726 5
= 519 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3725 3732
imp 3733 89
* 3714 127
s 3735
= 7 3736
imp 3737 89
all 3738
imp 3739 89
* 1 3736
+ 3741 5
= 364 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3740 3747
imp 3748 89
imp 3734 3749
imp 3719 3750
* 1 690
imp 699 3445
imp 3553 3753
all 3754
spec 3755 6 1772
spec 3751 3752 3756
= 665 5
imp 3758 89
all 3759
imp 3760 89
= 3715 6
imp 3762 89
all 3763
imp 3764 89
imp 3761 3765
spec 175 6 1772
spec 3766 519 3767
mp 1674 3768 1772
mp 3713 3757 3769
= 665 723
imp 3771 89
all 3772
imp 3773 89
* 283 512
s 3775
= 7 3776
imp 3777 89
all 3778
imp 3779 89
* 1 3776
+ 3781 5
= 519 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 3780 3787
imp 3788 89
= 2671 3721
imp 3790 89
all 3791
imp 3792 89
+ 3726 2669
= 519 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3793 3799
imp 3800 89
imp 3789 3801
imp 3774 3802
* 1271 519
s 3804
= 2743 3805
imp 3806 89
all 3807
imp 3808 89
* 1 3805
+ 3810 2741
= 690 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3809 3816
imp 3817 89
imp 699 3818
imp 2341 3819
all 3820
spec 3821 5 1772
spec 3803 1 3822
mp 1674 3823 1772
all 3755
s 784
= 169 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 1475
all 3831
all 3832
= 665 3474
imp 3834 89
all 3835
imp 3836 89
imp 624 3789
imp 3837 3838
imp 3833 3839
s 791
= 169 3841
imp 3842 89
all 3843
imp 3844 89
* 168 723
s 3846
= 7 3847
imp 3848 89
all 3849
imp 3850 89
* 1 3847
+ 3852 5
= 807 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3851 3858
imp 3859 89
imp 3860 699
imp 3845 3861
all 3862
all 3863
imp 3445 699
imp 3553 3865
imp 3864 3866
all 3867
* 168 807
s 3869
= 7 3870
imp 3871 89
all 3872
imp 3873 89
* 1 3870
+ 3875 5
= 784 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3874 3881
imp 3882 89
imp 3883 1474
imp 511 3884
all 3885
all 3886
imp 528 1474
imp 972 3888
imp 3887 3889
all 3890
all 3891
* 168 784
s 3893
= 7 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 5
= 791 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
= 807 521
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 518 3912
imp 3913 89
imp 3907 3914
imp 511 3915
all 3916
all 3917
= 690 643
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 641 3923
imp 3924 89
imp 3925 3860
imp 972 3926
imp 3918 3927
all 3928
all 3929
all 3930
* 168 791
s 3932
= 7 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 5
= 829 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
imp 3946 528
imp 511 3947
all 3948
all 3949
imp 1485 3883
imp 972 3951
imp 3950 3952
all 3953
all 3954
all 3955
all 3956
v n14
= 3958 1467
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 1465 3963
imp 3964 89
imp 3965 528
imp 511 3966
all 3967
all 3968
= 791 521
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 518 3974
imp 3975 89
imp 1485 3976
imp 972 3977
imp 3969 3978
all 3979
all 3980
all 3981
all 3982
all 3983
spec 1494 364 1772
spec 3984 127 3985
spec 3957 112 3986
spec 3931 17 3987
spec 3892 1643 3988
spec 3868 5 3989
spec 3840 1 3990
mp 3825 3991 1772
mp 3398 3992 1772
mp 325 3993 1772
mp 3445 3824 3994
mp 3708 3770 3995
intro 3996
= 25 690
imp 3998 89
all 3999
imp 4000 89
imp 908 3761
imp 121 4002
spec 210 5 1772
spec 4003 519 4004
= 665 6
imp 4006 89
all 4007
imp 4008 89
imp 4009 121
spec 252 5 1772
spec 4010 519 4011
mp 3398 4012 1772
mp 4001 4005 4013
mp 3693 4014 1772
mp 1674 3997 4015
mp 1556 1772 4016
intro 4017
* 17 807
s 4019
+ 4020 1
s 6
* 4022 127
s 4023
= 4021 4024
imp 4025 89
all 4026
imp 4027 89
* 1 4024
+ 4029 4019
= 364 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4028 4035
imp 4036 89
subst 2934 5 519 1772 2936
s 3474
* 4039 127
s 4040
= 2671 4041
imp 4042 89
all 4043
imp 4044 89
* 1 4041
+ 4046 2669
= 364 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4045 4052
imp 4053 89
* 2345 112
s 4055
= 7 4056
imp 4057 89
all 4058
imp 4059 89
* 1 4056
+ 4061 5
= 127 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4060 4067
imp 4068 89
+ 1643 1
= 4070 4056
imp 4071 89
all 4072
imp 4073 89
+ 4061 519
= 127 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4074 4080
imp 4081 89
+ 2345 1
* 3474 127
s 4084
= 4083 4085
imp 4086 89
all 4087
imp 4088 89
* 1 4085
+ 4090 690
= 364 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4089 4096
imp 4097 89
= 7 4085
imp 4099 89
all 4100
imp 4101 89
+ 4090 5
= 364 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4102 4108
imp 4109 89
= 519 1
imp 4110 4111
imp 4098 4112
* 3549 364
s 4114
= 169 4115
imp 4116 89
all 4117
imp 4118 89
* 1 4115
+ 4120 17
= 512 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4119 4126
imp 4127 89
= 7 4115
imp 4129 89
all 4130
imp 4131 89
+ 4120 5
= 512 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 4132 4138
imp 4139 89
imp 4140 104
imp 4128 4141
all 4142
= 169 3776
imp 4144 89
all 4145
imp 4146 89
+ 3781 17
= 519 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4147 4153
imp 4154 89
imp 3789 104
imp 4155 4156
all 4157
all 4158
= 690 462
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 460 4164
imp 4165 89
= 690 617
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 616 4171
imp 4172 89
imp 4173 104
imp 4166 4174
all 4175
all 4176
all 4177
spec 630 112 1772
spec 4178 17 4179
spec 4159 519 4180
spec 4143 512 4181
spec 4113 1 4182
* 2345 364
s 4184
= 4070 4185
imp 4186 89
all 4187
imp 4188 89
* 1 4185
+ 4190 519
= 512 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4189 4196
imp 4197 89
= 4083 2345
imp 4199 89
all 4200
imp 4201 89
+ 3474 1
= 4203 3474
imp 4204 89
all 4205
imp 4206 89
* 3474 512
s 4208
= 7 4209
imp 4210 89
all 4211
imp 4212 89
* 1 4209
+ 4214 5
= 519 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4213 4220
imp 4221 89
imp 4222 4110
imp 4207 4223
spec 3755 519 1772
spec 4224 512 4225
spec 92 1643 1772
mp 4202 4226 4227
mp 4198 4228 1772
mp 4082 4183 4229
= 169 425
imp 4231 89
all 4232
imp 4233 89
* 1 425
+ 4235 17
= 364 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4234 4241
imp 4242 89
subst 4243 5 519 1772 1772
mp 4069 4230 4244
subst 4054 512 1 4245 1772
subst 4037 519 5 4038 4246
mp 1556 1772 4247
intro 4248
mp 3693 4018 4249
intro 4250
dne 4251
intro 4252
intro 4253
gen 4254
gen 4255
mp 3401 1772 4256
mp 3420 4257 1772
intro 4258
mp 3423 3691 4259
intro 4260
mp 3426 3630 4261
intro 4262
mp 3628 3629 4263
intro 4264
intro 4265
mp 3449 1772 1772
intro 4267
intro 4268
mp 3451 1772 4269
intro 4270
dne 4271
mp 3449 4266 4272
intro 4273
mp 3420 1772 1772
intro 4275
intro 4276
mp 3451 1772 4277
intro 4278
dne 4279
mp 3420 4274 4280
intro 4281
mp 3452 4282 1772
mp 3587 1772 4283
intro 4284
gen 4285
mp 3454 1772 4286
intro 4287
dne 4288
mp 3548 1772 4289
intro 4290
gen 4291
mp 3457 3518 4292
intro 4293
dne 4294
intro 4295
mp 679 1772 1772
intro 4297
intro 4298
mp 1500 1772 4299
intro 4300
dne 4301
mp 679 4296 4302
intro 4303
mp 1498 1772 1772
intro 4305
intro 4306
mp 1500 1772 4307
intro 4308
dne 4309
mp 1498 4304 4310
intro 4311
mp 1501 1772 1772
intro 4313
intro 4314
mp 1503 1772 4315
intro 4316
dne 4317
mp 1501 4312 4318
intro 4319
mp 1263 1772 1772
intro 4321
intro 4322
mp 1503 1772 4323
intro 4324
dne 4325
mp 1263 4320 4326
intro 4327
mp 1504 4328 1772
mp 3432 1772 4329
intro 4330
gen 4331
mp 1506 1772 4332
intro 4333
dne 4334
mp 3394 1772 4335
intro 4336
gen 4337
mp 1509 1772 4338
intro 4339
dne 4340
intro 4341
gen 4342
gen 4343
gen 4344
mp 1541 3364 4345
intro 4346
* 283 519
s 4348
= 7 4349
imp 4350 89
all 4351
imp 4352 89
* 1 4349
+ 4354 5
= 690 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4353 4360
imp 4361 89
imp 4362 89
all 4363
imp 1474 89
all 4365
imp 4366 89
= 807 318
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 307 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
all 4377
spec 335 512 1772
spec 4378 364 4379
spec 4367 5 4380
= 169 4349
imp 4382 89
all 4383
imp 4384 89
+ 4354 17
= 690 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4385 4391
imp 4392 89
* 561 690
s 4394
= 7 4395
imp 4396 89
all 4397
imp 4398 89
* 1 4395
+ 4400 5
= 723 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4399 4406
imp 4407 89
= 169 384
imp 4409 89
all 4410
imp 4411 89
* 1 384
+ 4413 17
= 512 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4412 4419
imp 4420 89
= 7 384
imp 4422 89
all 4423
imp 4424 89
+ 4413 5
= 512 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 4425 4431
imp 4432 89
* 561 512
s 4434
= 169 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 17
= 519 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
= 7 4435
imp 4449 89
all 4450
imp 4451 89
+ 4440 5
= 519 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4452 4458
imp 4459 89
imp 4460 104
imp 4448 4461
* 563 519
s 4463
= 169 4464
imp 4465 89
all 4466
imp 4467 89
* 1 4464
+ 4469 17
= 690 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4468 4475
imp 4476 89
= 7 4464
imp 4478 89
all 4479
imp 4480 89
+ 4469 5
= 690 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4481 4487
imp 4488 89
imp 4489 104
imp 4477 4490
all 4491
= 169 1172
imp 4493 89
all 4494
imp 4495 89
+ 1177 17
= 723 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4496 4502
imp 4503 89
imp 1185 104
imp 4504 4505
all 4506
all 4507
= 807 462
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 460 4513
imp 4514 89
= 807 617
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 616 4520
imp 4521 89
imp 4522 104
imp 4515 4523
all 4524
all 4525
all 4526
spec 630 364 1772
spec 4527 127 4528
spec 4508 17 4529
spec 4492 1 4530
spec 4462 5 4531
= 665 127
imp 4533 89
all 4534
imp 4535 89
= 562 364
imp 4537 89
all 4538
imp 4539 89
imp 4408 4460
imp 4540 4541
imp 683 3861
all 4543
spec 4544 17 1772
spec 4542 1 4545
mp 4536 4546 1772
mp 4362 4547 1772
mp 4433 4532 4548
mp 4421 4549 1772
subst 4408 1 5 4550 1772
mp 4393 1772 4551
intro 4552
gen 4553
mp 4364 4381 4554
intro 4555
dne 4556
intro 4557
intro 4558
intro 4559
gen 4560
gen 4561
gen 4562
gen 4563
gen 4564
gen 4565
gen 4566
mp 1495 4347 4567
intro 4568
= 562 2715
imp 4570 89
all 4571
imp 4572 89
+ 2720 127
= 17 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4573 4579
imp 4580 89
imp 4581 89
imp 3367 4582
imp 4583 89
imp 4584 89
imp 1263 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 3367 2729
imp 4594 89
imp 4595 89
imp 1263 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 104
imp 4593 4605
all 4606
all 4607
imp 1457 4608
all 4609
imp 1267 1337
all 4611
all 4612
= 562 1250
imp 4614 89
all 4615
imp 4616 89
+ 1255 127
= 17 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4617 4623
imp 4624 89
imp 4625 89
imp 4613 4626
imp 4627 89
imp 4628 89
imp 1263 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4613 1303
imp 4638 89
imp 4639 89
imp 1263 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 104
imp 4637 4649
all 4650
all 4651
ind 1457
imp 2519 1083
spec 1316 17 1772
spec 4654 1 4655
mp 4648 4656 1772
subst 2600 1 51 4657 2620
spec 4654 5 4655
mp 4637 4659 1772
subst 907 51 1 4658 4660
intro 4661
intro 4662
gen 4663
gen 4664
mp 4652 4653 4665
imp 1674 1557
all 4667
all 4668
imp 4669 2772
imp 4670 89
imp 4671 89
imp 1263 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
= 17 2953
imp 4681 89
imp 4680 4682
imp 4683 89
imp 4684 89
all 4685
= 665 3407
imp 4687 89
all 4688
imp 4689 89
+ 3412 112
= 17 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 4690 4696
imp 4697 89
imp 4698 89
imp 3401 4699
imp 4700 89
imp 4701 89
imp 1263 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 1622 2684
all 4711
all 4712
imp 4713 2242
imp 4714 89
imp 4715 89
imp 1263 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 2701
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4710 4729
imp 1322 2684
all 4731
all 4732
imp 4733 1356
imp 4734 89
imp 4735 89
imp 1263 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 1371 2756
all 4745
all 4746
imp 4747 1406
imp 4748 89
imp 4749 89
imp 1263 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 2786
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4744 4763
all 4764
spec 1428 112 1772
spec 4765 17 4766
spec 4730 5 4767
mp 4593 4768 1772
= 17 2699
imp 4770 89
imp 4724 4771
imp 4772 89
imp 4773 89
all 4774
= 562 3407
imp 4776 89
all 4777
imp 4778 89
+ 3412 127
= 17 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4779 4785
imp 4786 89
imp 4787 89
imp 3401 4788
imp 4789 89
imp 4790 89
imp 1263 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 3473 89
imp 3521 4800
imp 4801 89
imp 4802 89
imp 1263 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 2341 2756
all 4812
all 4813
imp 4814 2361
imp 4815 89
imp 4816 89
imp 1263 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 2786
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4811 4830
spec 2846 112 2847
spec 4831 5 4832
mp 4799 4833 1772
= 112 17
= 127 1
* 5 364
* 17 512
= 4838 1
mp 4770 1772 1772
intro 4840
intro 4841
mp 4772 1772 4842
intro 4843
dne 4844
refl 17
law 4846
subst 985 17 2699 4845 4847
= 4838 2784
= 562 1645
imp 4850 89
all 4851
imp 4852 89
+ 1650 127
= 17 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4853 4859
imp 4860 89
imp 4861 89
imp 4713 4862
imp 4863 89
imp 4864 89
imp 1263 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
= 1642 2347
imp 4874 89
all 4875
imp 4876 89
+ 2352 364
= 17 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4877 4883
imp 4884 89
imp 4885 89
imp 4814 4886
imp 4887 89
imp 4888 89
imp 1263 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4825 907
imp 4897 4898
= 169 784
imp 4900 89
all 4901
imp 4902 89
imp 4903 2822
all 4904
all 4905
* 3474 5
s 4907
= 562 4908
imp 4909 89
all 4910
imp 4911 89
* 1 4908
+ 4913 127
= 17 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4912 4919
imp 4920 89
imp 4921 89
imp 4906 4922
imp 4923 89
imp 4924 89
imp 1263 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
= 665 4908
imp 4934 89
all 4935
imp 4936 89
+ 4913 112
= 17 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4937 4943
imp 4944 89
imp 4945 89
imp 4906 4946
imp 4947 89
imp 4948 89
imp 1263 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 104
imp 4933 4958
all 4959
spec 4960 5 1772
spec 4899 1 4961
= 112 4837
imp 4963 89
imp 4873 4964
mp 4873 1772 1772
intro 4966
intro 4967
mp 4965 1772 4968
intro 4969
dne 4970
mp 4873 4962 4971
mp 4724 1772 1772
intro 4973
intro 4974
mp 4772 1772 4975
intro 4976
dne 4977
mp 4724 4972 4978
refl 4837
law 4980
subst 4849 5 1 4979 4981
subst 4839 2699 17 4848 4982
mp 4963 1772 1772
intro 4984
intro 4985
mp 4965 1772 4986
intro 4987
dne 4988
subst 4836 4837 17 4983 4989
mp 4835 1772 4990
intro 4991
gen 4992
mp 4775 4834 4993
intro 4994
dne 4995
mp 37 1772 4996
intro 4997
gen 4998
mp 4686 4769 4999
intro 5000
dne 5001
intro 5002
intro 5003
gen 5004
gen 5005
intro 5006
gen 5007
mp 4610 4666 5008
gen 5009
mp 1459 4569 5010
intro 5011
imp 4686 89
= 112 2699
imp 5014 89
imp 4724 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
* 563 17
s 5021
= 7 5022
imp 5023 89
all 5024
imp 5025 89
* 1 5022
+ 5027 5
= 112 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5026 5033
imp 5034 89
imp 5035 89
all 5036
imp 3601 89
all 5038
imp 5039 89
all 5040
spec 335 5 1772
spec 5041 1 5042
spec 333 112 5043
= 127 2784
imp 5045 89
imp 4825 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
spec 5049 1 1772
= 127 1256
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 1254 5057
imp 5058 89
= 512 318
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 307 5064
imp 5065 89
= 512 1549
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 1548 5071
imp 5072 89
imp 5066 5073
imp 1674 5074
all 5075
all 5076
= 169 1679
imp 5078 89
all 5079
imp 5080 89
+ 1684 17
= 127 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5081 5087
imp 5088 89
imp 5089 89
imp 5077 5090
imp 5091 89
imp 5092 89
imp 5059 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
spec 4722 17 1772
= 734 3670
imp 5100 89
all 5101
imp 5102 89
+ 3675 51
= 112 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5103 5109
imp 5110 89
* 1271 127
s 5112
= 1374 5113
imp 5114 89
all 5115
imp 5116 89
* 1 5113
+ 5118 1372
= 364 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5117 5124
imp 5125 89
imp 1485 5126
imp 1371 5127
all 5128
all 5129
imp 5130 5036
imp 5131 89
imp 5132 89
imp 5111 5133
imp 5134 89
spec 5096 5 1772
mp 5111 1772 1772
= 665 2345
imp 5138 89
all 5139
imp 5140 89
* 3714 364
s 5142
= 1544 5143
imp 5144 89
all 5145
imp 5146 89
* 1 5143
+ 5148 1542
= 512 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5147 5154
imp 5155 89
imp 4433 5156
imp 5141 5157
* 1271 512
s 5159
= 2671 5160
imp 5161 89
all 5162
imp 5163 89
* 1 5160
+ 5165 2669
= 519 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5164 5171
imp 5172 89
imp 528 5173
imp 3478 5174
all 5175
spec 5176 5 1772
spec 5158 1 5177
+ 519 1
= 5179 1643
imp 5180 89
all 5181
imp 5182 89
+ 690 1
= 5184 5
imp 5185 89
all 5186
imp 5187 89
imp 5188 3761
imp 783 5189
= 562 17
imp 5191 89
all 5192
imp 5193 89
= 562 5
imp 5195 89
all 5196
imp 5197 89
imp 108 5198
imp 5194 5199
all 5200
spec 125 6 1772
spec 5201 512 5202
spec 5190 1318 5203
mp 1371 5204 1772
spec 102 512 1772
mp 5183 5205 5206
mp 2709 5178 5207
mp 1485 5208 1772
intro 5209
intro 5210
gen 5211
gen 5212
mp 5130 1772 5213
mp 5035 5214 1772
intro 5215
mp 5132 5137 5216
intro 5217
mp 5135 5136 5218
intro 5219
mp 5098 5099 5220
intro 5221
mp 4724 1772 5222
* 2713 17
s 5224
= 1270 5225
imp 5226 89
all 5227
imp 5228 89
* 1 5225
+ 5230 1268
= 112 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 5229 5236
imp 5237 89
= 562 5225
imp 5239 89
all 5240
imp 5241 89
+ 5230 127
= 112 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5242 5248
imp 5249 89
* 3405 112
s 5251
= 1642 5252
imp 5253 89
all 5254
imp 5255 89
* 1 5252
+ 5257 364
= 127 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5256 5263
imp 5264 89
= 7 5252
imp 5266 89
all 5267
imp 5268 89
+ 5257 5
= 127 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 5269 5275
imp 5276 89
imp 5277 4836
imp 5265 5278
* 3458 127
s 5280
= 169 5281
imp 5282 89
all 5283
imp 5284 89
* 1 5281
+ 5286 17
= 364 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5285 5292
imp 5293 89
= 7 5281
imp 5295 89
all 5296
imp 5297 89
+ 5286 5
= 364 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5298 5304
imp 5305 89
imp 5306 104
imp 5294 5307
all 5308
imp 4433 104
imp 4421 5310
all 5311
all 5312
= 519 462
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 460 5318
imp 5319 89
= 519 617
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 616 5325
imp 5326 89
imp 5327 104
imp 5320 5328
all 5329
all 5330
all 5331
spec 630 17 1772
spec 5332 5 5333
spec 5313 561 5334
spec 5309 112 5335
spec 5279 2699 5336
mp 5250 5337 1772
= 1642 563
imp 5339 89
all 5340
imp 5341 89
+ 1318 1
= 5343 1318
imp 5344 89
all 5345
imp 5346 89
* 1318 112
s 5348
= 7 5349
imp 5350 89
all 5351
imp 5352 89
* 1 5349
+ 5354 5
= 127 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 5353 5360
imp 5361 89
= 1324 5252
imp 5363 89
all 5364
imp 5365 89
+ 5257 818
= 127 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5366 5372
imp 5373 89
imp 5362 5374
imp 5347 5375
imp 2709 5127
all 5377
spec 5378 127 1772
spec 5376 1 5379
spec 92 561 1772
mp 5342 5380 5381
mp 5035 5382 1772
mp 5238 5338 5383
mp 5014 5223 5384
intro 5385
mp 5017 5052 5386
intro 5387
mp 5051 1772 5388
intro 5389
gen 5390
mp 5037 5044 5391
intro 5392
dne 5393
intro 5394
mp 1355 1772 1772
intro 5396
intro 5397
mp 1357 1772 5398
intro 5399
dne 5400
mp 1355 5395 5401
intro 5402
mp 1340 1772 1772
intro 5404
intro 5405
mp 1357 1772 5406
intro 5407
dne 5408
mp 1340 5403 5409
intro 5410
mp 1358 1772 1772
intro 5412
intro 5413
mp 1360 1772 5414
intro 5415
dne 5416
mp 1358 5411 5417
intro 5418
mp 1360 1772 4323
intro 5420
dne 5421
mp 1263 5419 5422
intro 5423
mp 1361 5424 1772
mp 5020 1772 5425
intro 5426
gen 5427
mp 1363 1772 5428
intro 5429
dne 5430
mp 5013 1772 5431
intro 5432
gen 5433
mp 1366 1772 5434
intro 5435
dne 5436
intro 5437
gen 5438
gen 5439
gen 5440
mp 1429 5012 5441
intro 5442
= 5 51
= 17 51
= 562 3670
imp 5446 89
all 5447
imp 5448 89
+ 3675 127
= 112 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5449 5455
imp 5456 89
= 112 1
imp 3683 5458
imp 5457 5459
= 169 3632
imp 5461 89
all 5462
imp 5463 89
+ 3637 17
= 127 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5464 5470
imp 5471 89
= 7 3632
imp 5473 89
all 5474
imp 5475 89
+ 3637 5
= 127 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5476 5482
imp 5483 89
imp 5484 104
imp 5472 5485
all 5486
= 512 462
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 460 5492
imp 5493 89
= 512 617
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 616 5499
imp 5500 89
imp 5501 104
imp 5494 5502
all 5503
all 5504
all 5505
spec 630 5 1772
spec 5506 1 5507
spec 628 0 5508
spec 5487 17 5509
spec 5460 51 5510
mp 1302 5511 1772
mp 1263 5512 1772
intro 5513
mp 1302 1772 1772
intro 5515
intro 5516
mp 1304 1772 5517
intro 5518
dne 5519
mp 1302 5514 5520
intro 5521
mp 1290 1772 1772
intro 5523
intro 5524
mp 1304 1772 5525
intro 5526
dne 5527
mp 1290 5522 5528
intro 5529
mp 1305 1772 1772
intro 5531
intro 5532
mp 1307 1772 5533
intro 5534
dne 5535
mp 1305 5530 5536
intro 5537
mp 1307 1772 4323
intro 5539
dne 5540
mp 1263 5538 5541
intro 5542
mp 1308 5543 1772
mp 5445 1772 5544
intro 5545
gen 5546
mp 1310 1772 5547
intro 5548
dne 5549
mp 5444 1772 5550
intro 5551
gen 5552
mp 1313 1772 5553
intro 5554
dne 5555
intro 5556
gen 5557
gen 5558
mp 1317 5443 5559
intro 5560
= 8 364
imp 5562 89
all 5563
imp 5564 89
= 1 2964
imp 1185 5566
imp 1170 5567
all 5568
all 5569
imp 5565 5570
all 5571
= 665 751
imp 5573 89
all 5574
imp 5575 89
+ 756 112
= 723 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
= 1 348
imp 779 5585
imp 5584 5586
* 1318 723
s 5588
= 169 5589
imp 5590 89
all 5591
imp 5592 89
* 1 5589
+ 5594 17
= 807 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5593 5600
imp 5601 89
* 1318 519
s 5603
= 7 5604
imp 5605 89
all 5606
imp 5607 89
* 1 5604
+ 5609 5
= 690 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5608 5615
imp 5616 89
= 1 900
imp 5617 5618
imp 5602 5619
all 5620
= 128 127
imp 5622 89
all 5623
imp 5624 89
spec 5571 112 1772
spec 92 112 1772
mp 5625 5626 5627
spec 5621 5 5628
spec 5587 1 5629
mp 1136 5630 1772
mp 1151 5631 1772
intro 5632
* 3714 807
s 5634
= 169 5635
imp 5636 89
all 5637
imp 5638 89
* 1 5635
+ 5640 17
= 784 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
* 3714 690
s 5649
= 7 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 5
= 723 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
imp 5663 5566
imp 5648 5664
all 5665
all 5666
imp 899 5667
imp 5571 5668
all 5669
= 2 127
imp 5671 89
all 5672
imp 5673 89
* 51 723
s 5675
= 169 5676
imp 5677 89
all 5678
imp 5679 89
* 1 5676
+ 5681 17
= 807 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5680 5687
imp 5688 89
= 7 1093
imp 5690 89
all 5691
imp 5692 89
+ 1098 5
= 690 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5693 5699
imp 5700 89
imp 5701 5618
imp 5689 5702
all 5703
all 5704
imp 5674 5705
ind 5571
* 364 17
= 1 5708
= 216 718
imp 5710 89
all 5711
imp 5712 89
+ 724 0
= 723 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5713 5719
imp 5720 89
= 7 718
imp 5722 89
all 5723
imp 5724 89
+ 724 5
= 723 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5725 5731
imp 5732 89
= 0 1
imp 5733 5734
imp 5721 5735
= 7 5676
imp 5737 89
all 5738
imp 5739 89
+ 5681 5
= 807 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5740 5746
imp 5747 89
imp 5748 104
imp 5689 5749
all 5750
= 7 1157
imp 5752 89
all 5753
imp 5754 89
+ 1162 5
= 784 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5755 5761
imp 5762 89
imp 5763 104
imp 1170 5764
all 5765
all 5766
= 791 462
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 460 5772
imp 5773 89
= 791 617
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 616 5779
imp 5780 89
imp 5781 104
imp 5774 5782
all 5783
all 5784
all 5785
spec 630 519 1772
spec 5786 512 5787
spec 5767 0 5788
spec 5751 0 5789
spec 5736 1 5790
mp 1106 5791 1772
mp 5701 5792 1772
* 364 1
= 0 5794
= 216 5676
imp 5796 89
all 5797
imp 5798 89
+ 5681 0
= 807 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5799 5805
imp 5806 89
* 51 807
s 5808
= 216 5809
imp 5810 89
all 5811
imp 5812 89
* 1 5809
+ 5814 0
= 784 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5813 5820
imp 5821 89
= 7 5809
imp 5823 89
all 5824
imp 5825 89
+ 5814 5
= 784 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5826 5832
imp 5833 89
imp 5834 5734
imp 5822 5835
* 51 784
s 5837
= 169 5838
imp 5839 89
all 5840
imp 5841 89
* 1 5838
+ 5843 17
= 791 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5842 5849
imp 5850 89
= 7 5838
imp 5852 89
all 5853
imp 5854 89
+ 5843 5
= 791 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5855 5861
imp 5862 89
imp 5863 104
imp 5851 5864
all 5865
* 283 791
s 5867
= 169 5868
imp 5869 89
all 5870
imp 5871 89
* 1 5868
+ 5873 17
= 829 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5872 5879
imp 5880 89
= 7 5868
imp 5882 89
all 5883
imp 5884 89
+ 5873 5
= 829 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5885 5891
imp 5892 89
imp 5893 104
imp 5881 5894
all 5895
all 5896
= 3958 462
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 460 5902
imp 5903 89
= 3958 617
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 616 5909
imp 5910 89
imp 5911 104
imp 5904 5912
all 5913
all 5914
all 5915
spec 630 723 1772
spec 5916 690 5917
spec 5897 0 5918
spec 5866 0 5919
spec 5836 5 5920
mp 5807 5921 1772
mp 5689 5922 1772
* 364 0
= 1 5924
* 127 0
mul0 127
law 5927
refl 5926
law 5929
subst 5925 5926 0 5928 5930
subst 5795 0 5 5923 5931
subst 5709 0 1 5793 5932
intro 5933
intro 5934
gen 5935
gen 5936
intro 5937
mp 5706 5707 5938
* 561 784
s 5940
= 7 5941
imp 5942 89
all 5943
imp 5944 89
* 1 5941
+ 5946 5
= 791 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5945 5952
imp 5953 89
imp 5954 89
all 5955
imp 3946 89
all 5957
imp 5958 89
= 3958 318
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 307 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
all 5969
spec 335 807 1772
spec 5970 723 5971
spec 5959 17 5972
* 512 17
= 5 5974
* 563 807
s 5976
= 7 5977
imp 5978 89
all 5979
imp 5980 89
* 1 5977
+ 5982 5
= 784 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5981 5988
imp 5989 89
imp 5990 89
all 5991
imp 3907 89
all 5993
imp 5994 89
= 829 318
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 307 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
all 6005
spec 335 723 1772
spec 6006 690 6007
spec 5995 112 6008
= 17 2304
* 3405 829
s 6011
= 1188 6012
imp 6013 89
all 6014
imp 6015 89
* 1 6012
+ 6017 1186
= 3958 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6016 6023
imp 6024 89
* 723 5
+ 6026 17
s 6027
+ 6028 1
* 3405 784
s 6030
= 6029 6031
imp 6032 89
all 6033
imp 6034 89
* 1 6031
+ 6036 6027
= 791 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6035 6042
imp 6043 89
imp 6044 89
imp 6025 6045
imp 6046 89
imp 6047 89
all 6048
* 563 791
s 6050
= 169 6051
imp 6052 89
all 6053
imp 6054 89
* 1 6051
+ 6056 17
= 829 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6055 6062
imp 6063 89
= 1642 723
imp 6065 89
all 6066
imp 6067 89
= 5343 807
imp 6069 89
all 6070
imp 6071 89
* 1318 829
s 6073
= 665 6074
imp 6075 89
all 6076
imp 6077 89
* 1 6074
+ 6079 112
= 3958 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6078 6085
imp 6086 89
* 1318 784
s 6088
= 7 6089
imp 6090 89
all 6091
imp 6092 89
* 1 6089
+ 6094 5
= 791 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6093 6100
imp 6101 89
+ 5 127
s 6103
+ 6104 1
* 3458 3958
s 6106
= 6105 6107
imp 6108 89
all 6109
imp 6110 89
v n15
* 1 6107
+ 6113 6103
= 6112 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6111 6119
imp 6120 89
* 807 5
+ 6122 17
s 6123
+ 6124 1
* 3458 791
s 6126
= 6125 6127
imp 6128 89
all 6129
imp 6130 89
* 1 6127
+ 6132 6123
= 829 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6131 6138
imp 6139 89
imp 6140 89
imp 6121 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6102 6146
imp 6087 6147
imp 6072 6148
= 4070 784
imp 6150 89
all 6151
imp 6152 89
* 1643 3958
s 6154
= 169 6155
imp 6156 89
all 6157
imp 6158 89
* 1 6155
+ 6160 17
= 6112 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6159 6166
imp 6167 89
* 1643 791
s 6169
= 7 6170
imp 6171 89
all 6172
imp 6173 89
* 1 6170
+ 6175 5
= 829 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6174 6181
imp 6182 89
* 3560 6112
s 6184
= 1188 6185
imp 6186 89
all 6187
imp 6188 89
v n16
* 1 6185
+ 6191 1186
= 6190 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 6189 6197
imp 6198 89
* 784 5
+ 6200 17
s 6201
+ 6202 1
* 3560 829
s 6204
= 6203 6205
imp 6206 89
all 6207
imp 6208 89
* 1 6205
+ 6210 6201
= 3958 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6209 6216
imp 6217 89
imp 6218 89
imp 6199 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6183 6224
imp 6168 6225
imp 6153 6226
all 6227
= 665 791
imp 6229 89
all 6230
imp 6231 89
* 283 6112
s 6233
= 169 6234
imp 6235 89
all 6236
imp 6237 89
* 1 6234
+ 6239 17
= 6190 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6238 6245
imp 6246 89
* 283 829
s 6248
= 7 6249
imp 6250 89
all 6251
imp 6252 89
* 1 6249
+ 6254 5
= 3958 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6253 6260
imp 6261 89
* 822 6190
s 6263
= 1188 6264
imp 6265 89
all 6266
imp 6267 89
v n17
* 1 6264
+ 6270 1186
= 6269 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6268 6276
imp 6277 89
* 791 5
+ 6279 17
s 6280
+ 6281 1
* 822 3958
s 6283
= 6282 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 6280
= 6112 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
imp 6297 89
imp 6278 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6262 6303
imp 6247 6304
imp 6232 6305
all 6306
all 6307
spec 6308 127 1772
spec 6228 5 6309
spec 6149 1 6310
mp 6068 6311 1772
mp 6064 6312 1772
mp 5990 6313 1772
* 690 127
= 112 6315
* 723 364
= 1 6317
* 690 1
+ 6319 5
= 562 6031
imp 6321 89
all 6322
imp 6323 89
+ 6036 127
= 791 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6324 6330
imp 6331 89
* 807 17
+ 6333 112
s 6334
+ 6335 1
= 6336 6127
imp 6337 89
all 6338
imp 6339 89
+ 6132 6334
= 829 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6340 6346
imp 6347 89
= 7 6127
imp 6349 89
all 6350
imp 6351 89
+ 6132 5
= 829 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6352 6358
imp 6359 89
= 6027 1
imp 6360 6361
imp 6348 6362
= 169 6205
imp 6364 89
all 6365
imp 6366 89
+ 6210 17
= 3958 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6367 6373
imp 6374 89
= 7 6205
imp 6376 89
all 6377
imp 6378 89
+ 6210 5
= 3958 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6379 6385
imp 6386 89
imp 6387 104
imp 6375 6388
all 6389
* 283 3958
s 6391
= 169 6392
imp 6393 89
all 6394
imp 6395 89
* 1 6392
+ 6397 17
= 6112 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6396 6403
imp 6404 89
= 7 6392
imp 6406 89
all 6407
imp 6408 89
+ 6397 5
= 6112 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6409 6415
imp 6416 89
imp 6417 104
imp 6405 6418
all 6419
all 6420
= 6190 462
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 460 6426
imp 6427 89
= 6190 617
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 616 6433
imp 6434 89
imp 6435 104
imp 6428 6436
all 6437
all 6438
all 6439
spec 630 784 1772
spec 6440 807 6441
spec 6421 563 6442
spec 6390 6320 6443
spec 6363 112 6444
mp 6044 6445 1772
mp 6332 6446 1772
* 723 1
= 6027 6448
= 1642 6012
imp 6450 89
all 6451
imp 6452 89
+ 6017 364
= 3958 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6453 6459
imp 6460 89
+ 3113 1
= 6462 6107
imp 6463 89
all 6464
imp 6465 89
+ 6113 3015
= 6112 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6466 6472
imp 6473 89
= 7 6107
imp 6475 89
all 6476
imp 6477 89
+ 6113 5
= 6112 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6478 6484
imp 6485 89
= 1186 1
imp 6486 6487
imp 6474 6488
= 169 6185
imp 6490 89
all 6491
imp 6492 89
+ 6191 17
= 6190 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6493 6499
imp 6500 89
= 7 6185
imp 6502 89
all 6503
imp 6504 89
+ 6191 5
= 6190 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6505 6511
imp 6512 89
imp 6513 104
imp 6501 6514
all 6515
* 283 6190
s 6517
= 169 6518
imp 6519 89
all 6520
imp 6521 89
* 1 6518
+ 6523 17
= 6269 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6522 6529
imp 6530 89
= 7 6518
imp 6532 89
all 6533
imp 6534 89
+ 6523 5
= 6269 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6535 6541
imp 6542 89
imp 6543 104
imp 6531 6544
all 6545
all 6546
v n18
= 6548 462
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 460 6553
imp 6554 89
= 6548 617
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 616 6560
imp 6561 89
imp 6562 104
imp 6555 6563
all 6564
all 6565
all 6566
spec 630 829 1772
spec 6567 791 6568
spec 6547 563 6569
spec 6516 42 6570
spec 6489 127 6571
mp 6025 6572 1772
mp 6461 6573 1772
+ 6026 1
* 723 1186
= 6575 6576
* 690 17
= 169 6089
imp 6579 89
all 6580
imp 6581 89
+ 6094 17
= 791 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6582 6588
imp 6589 89
= 562 6155
imp 6591 89
all 6592
imp 6593 89
+ 6160 127
= 6112 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6594 6600
imp 6601 89
* 723 112
= 1 6603
imp 6183 6604
imp 6602 6605
* 2345 6112
s 6607
= 169 6608
imp 6609 89
all 6610
imp 6611 89
* 1 6608
+ 6613 17
= 6190 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6612 6619
imp 6620 89
* 2345 829
s 6622
= 7 6623
imp 6624 89
all 6625
imp 6626 89
* 1 6623
+ 6628 5
= 3958 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6627 6634
imp 6635 89
= 1 6122
imp 6636 6637
imp 6621 6638
all 6639
= 3040 807
imp 6641 89
all 6642
imp 6643 89
= 3040 1318
imp 6645 89
all 6646
imp 6647 89
= 4070 5
imp 6649 89
all 6650
imp 6651 89
= 5179 5
imp 6653 89
all 6654
imp 6655 89
imp 6652 6656
imp 5183 6657
= 5184 17
imp 6659 89
all 6660
imp 6661 89
imp 108 5188
imp 6662 6663
all 6664
spec 125 364 1772
spec 6665 563 6666
spec 6658 723 6667
spec 102 364 1772
mp 6648 6668 6669
mp 6072 6670 1772
mp 6644 1772 6671
spec 6640 17 6672
spec 6606 5 6673
mp 6087 6674 1772
mp 6590 6675 1772
subst 2934 5 6578 6676 2936
+ 6026 6603
= 6678 1
+ 3752 839
* 690 42
= 1 6576
= 6576 1
+ 6319 6578
+ 3752 6578
+ 1542 6603
+ 1542 1
= 6686 6687
* 1 723
= 6448 6689
spec 66 690 1772
spec 6690 17 6691
refl 6685
law 6693
subst 6688 6578 839 6692 6694
+ 1 6603
= 6678 6696
spec 6690 1 6691
refl 6684
law 6699
subst 6697 6319 3752 6698 6700
subst 6679 6685 6680 6695 6701
* 723 8
+ 6026 6448
= 6703 6704
* 807 8
* 807 1
+ 6122 6707
= 6706 6708
all 6709
spec 74 690 1772
spec 6710 1 6711
spec 6705 17 6712
subst 6683 6684 6680 6702 6713
refl 6681
law 6715
subst 6682 6681 6680 6714 6716
subst 6679 6680 6681 6717 6702
subst 6577 6578 5 6677 6718
subst 6449 42 127 6574 6719
subst 6318 6320 112 6447 6720
intro 6721
mp 6044 1772 1772
intro 6723
intro 6724
mp 6046 1772 6725
intro 6726
dne 6727
mp 6044 6722 6728
intro 6729
mp 6025 1772 1772
intro 6731
intro 6732
mp 6046 1772 6733
intro 6734
dne 6735
mp 6025 6730 6736
intro 6737
mp 6047 6738 1772
mp 6316 1772 6739
intro 6740
gen 6741
mp 6049 6314 6742
intro 6743
dne 6744
mp 6010 1772 6745
intro 6746
gen 6747
mp 5992 6009 6748
intro 6749
dne 6750
mp 5975 1772 6751
intro 6752
gen 6753
mp 5956 5973 6754
intro 6755
dne 6756
intro 6757
intro 6758
gen 6759
gen 6760
intro 6761
intro 6762
gen 6763
mp 5670 5939 6764
mp 5572 5633 6765
intro 6766
intro 6767
intro 6768
intro 6769
intro 6770
gen 6771
gen 6772
gen 6773
gen 6774
gen 6775
gen 6776
gen 6777
gen 6778
mp 1248 5561 6779
intro 6780
imp 1010 919
+ 1022 1
= 6783 1057
imp 6784 89
imp 1019 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 1015 6790
imp 6791 89
imp 6782 6792
imp 6793 89
* 733 127
+ 6795 51
= 6783 6796
imp 6797 89
imp 1019 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 1015 6803
imp 6804 89
imp 6782 6805
imp 6806 89
imp 1010 191
+ 1798 1
= 6809 6796
imp 6810 89
imp 1019 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 1015 6816
imp 6817 89
imp 6808 6818
imp 6819 89
imp 6820 907
imp 6807 6821
* 733 364
+ 6823 51
= 1021 6824
imp 6825 89
imp 1019 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 1015 6831
imp 6832 89
imp 1011 6833
imp 6834 89
= 6809 6824
imp 6836 89
imp 1019 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 1015 6842
imp 6843 89
imp 6808 6844
imp 6845 89
imp 6846 104
imp 6835 6847
all 6848
* 733 512
+ 6850 51
= 926 6851
imp 6852 89
imp 925 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 493 6858
imp 6859 89
imp 921 6860
imp 6861 89
= 939 6851
imp 6863 89
imp 925 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 493 6869
imp 6870 89
imp 938 6871
imp 6872 89
imp 6873 104
imp 6862 6874
all 6875
all 6876
spec 955 1069 1772
spec 6877 733 6878
spec 6849 5 6879
spec 6822 17 6880
mp 1068 6881 1772
= 734 733
imp 6883 89
all 6884
imp 6885 89
= 1069 1069
imp 6887 89
imp 6886 6888
imp 6889 89
= 112 0
imp 1010 6891
+ 6795 1
= 6893 6796
imp 6894 89
imp 1019 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 1015 6900
imp 6901 89
imp 6892 6902
imp 6903 89
imp 6787 6904
imp 6813 6835
all 6906
= 957 6824
imp 6908 89
imp 423 6909
imp 6910 89
imp 6911 6862
all 6912
all 6913
spec 965 1069 1772
spec 6914 733 6915
spec 6907 17 6916
spec 6905 51 6917
spec 92 733 1772
mp 6886 1772 6919
refl 1069
law 6921
mp 6887 6920 6922
intro 6923
mp 6890 6918 6924
mp 6794 6882 6925
mp 1049 1772 6926
= 51 1069
imp 1010 6928
= 1752 1057
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6886 6934
imp 6935 89
imp 1015 6936
imp 6937 89
imp 6929 6938
imp 6939 89
= 5 1057
imp 1010 6941
= 169 733
imp 6943 89
all 6944
imp 6945 89
+ 1036 17
= 6947 6796
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6946 6952
imp 6953 89
imp 1015 6954
imp 6955 89
imp 6942 6956
imp 6957 89
= 1 1057
imp 1010 6959
= 1037 6796
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 1019 6965
imp 6966 89
imp 1015 6967
imp 6968 89
imp 6960 6969
imp 6970 89
imp 6971 104
imp 6958 6972
= 5 6796
imp 1010 6974
= 6947 6824
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6946 6980
imp 6981 89
imp 1015 6982
imp 6983 89
imp 6975 6984
imp 6985 89
= 1 6796
imp 1010 6987
= 1037 6824
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 1019 6993
imp 6994 89
imp 1015 6995
imp 6996 89
imp 6988 6997
imp 6998 89
imp 6999 104
imp 6986 7000
all 7001
= 5 6824
imp 919 7003
= 973 6851
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 972 7009
imp 7010 89
imp 493 7011
imp 7012 89
imp 7004 7013
imp 7014 89
= 1 6824
imp 919 7016
= 987 6851
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 423 7022
imp 7023 89
imp 493 7024
imp 7025 89
imp 7017 7026
imp 7027 89
imp 7028 104
imp 7015 7029
all 7030
all 7031
spec 1003 1069 1772
spec 7032 733 7033
spec 7002 1 7034
spec 6973 51 7035
mp 1082 7036 1772
imp 6787 6971
imp 6813 6999
all 7039
imp 6911 7028
all 7041
all 7042
spec 1008 1069 1772
spec 7043 733 7044
spec 7040 17 7045
spec 7038 51 7046
mp 6890 7047 6924
mp 6940 7037 7048
mp 1083 6927 7049
intro 7050
intro 7051
intro 7052
gen 7053
gen 7054
gen 7055
mp 1091 6781 7056
intro 7057
= 6783 1022
imp 7059 89
imp 1019 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 1015 7065
imp 7066 89
imp 6782 7067
imp 7068 89
= 6783 6795
imp 7070 89
imp 1019 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 1015 7076
imp 7077 89
imp 6782 7078
imp 7079 89
= 6809 6795
imp 7081 89
imp 1019 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 1015 7087
imp 7088 89
imp 6808 7089
imp 7090 89
imp 7091 907
imp 7080 7092
= 1021 6823
imp 7094 89
imp 1019 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 1015 7100
imp 7101 89
imp 1011 7102
imp 7103 89
= 6809 6823
imp 7105 89
imp 1019 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 1015 7111
imp 7112 89
imp 6808 7113
imp 7114 89
imp 7115 104
imp 7104 7116
all 7117
= 926 6850
imp 7119 89
imp 925 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 493 7125
imp 7126 89
imp 921 7127
imp 7128 89
= 939 6850
imp 7130 89
imp 925 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 493 7136
imp 7137 89
imp 938 7138
imp 7139 89
imp 7140 104
imp 7129 7141
all 7142
all 7143
spec 955 1020 1772
spec 7144 733 7145
spec 7118 5 7146
spec 7093 17 7147
mp 1033 7148 1772
+ 1020 0
= 7150 1020
imp 7151 89
imp 1015 7152
imp 7153 89
= 6893 6795
imp 7155 89
imp 1019 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 1015 7161
imp 7162 89
imp 6892 7163
imp 7164 89
imp 7062 7165
imp 7084 7104
all 7167
= 957 6823
imp 7169 89
imp 423 7170
imp 7171 89
imp 7172 7129
all 7173
all 7174
spec 965 1020 1772
spec 7175 733 7176
spec 7168 17 7177
spec 7166 0 7178
spec 220 51 1772
mp 1015 1772 7180
+ 1022 0
= 7182 1
= 1 1022
= 1022 1
* 1925 17
* 1925 112
= 7187 1
+ 3669 3669
+ 3631 3631
= 7190 1
+ 17 3669
+ 112 3631
= 7193 113
spec 56 17 1772
refl 7192
law 7196
subst 7194 3669 17 7195 7197
+ 1 3631
= 7190 7199
refl 7189
law 7201
subst 7200 3669 17 7195 7202
subst 7191 7192 1988 7198 7203
spec 1945 17 1952
subst 7188 7189 1988 7204 7205
= 1022 1418
refl 1020
law 7208
subst 7207 733 1925 1971 7209
subst 7185 7186 1988 7206 7210
subst 7184 1020 1988 7211 7209
+ 1988 0
add0 1988
law 7214
+ 1 0
= 7182 7216
refl 7150
law 7218
subst 7217 1020 1988 7211 7219
subst 7183 7213 1988 7215 7220
subst 7183 1988 1020 7212 7221
mp 7151 7181 7222
intro 7223
mp 7154 7179 7224
mp 7069 7149 7225
mp 1049 1772 7226
= 0 1020
imp 1010 7228
+ 1036 0
= 7230 1022
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 1015 7235
imp 7236 89
imp 1015 7237
imp 7238 89
imp 7229 7239
imp 7240 89
= 5 1022
imp 1010 7242
= 6947 6795
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 6946 7248
imp 7249 89
imp 1015 7250
imp 7251 89
imp 7243 7252
imp 7253 89
imp 1010 7184
= 1037 6795
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 1019 7260
imp 7261 89
imp 1015 7262
imp 7263 89
imp 7255 7264
imp 7265 89
imp 7266 104
imp 7254 7267
= 5 6795
imp 1010 7269
= 6947 6823
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 6946 7275
imp 7276 89
imp 1015 7277
imp 7278 89
imp 7270 7279
imp 7280 89
= 1 6795
imp 1010 7282
= 1037 6823
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 1019 7288
imp 7289 89
imp 1015 7290
imp 7291 89
imp 7283 7292
imp 7293 89
imp 7294 104
imp 7281 7295
all 7296
= 5 6823
imp 919 7298
= 973 6850
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 972 7304
imp 7305 89
imp 493 7306
imp 7307 89
imp 7299 7308
imp 7309 89
= 1 6823
imp 919 7311
= 987 6850
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 423 7317
imp 7318 89
imp 493 7319
imp 7320 89
imp 7312 7321
imp 7322 89
imp 7323 104
imp 7310 7324
all 7325
all 7326
spec 1003 1020 1772
spec 7327 733 7328
spec 7297 1 7329
spec 7268 0 7330
mp 1048 7331 1772
imp 7062 7266
imp 7084 7294
all 7334
imp 7172 7323
all 7336
all 7337
spec 1008 1020 1772
spec 7338 733 7339
spec 7335 17 7340
spec 7333 0 7341
mp 7154 7342 7224
mp 7241 7332 7343
mp 191 7227 7344
intro 7345
intro 7346
intro 7347
gen 7348
gen 7349
gen 7350
mp 1056 7058 7351
intro 7352
= 0 17
imp 5734 89
imp 229 7355
spec 189 0 1772
spec 7356 17 7357
= 216 168
imp 7359 89
all 7360
imp 7361 89
imp 186 229
imp 7362 7363
imp 108 229
imp 225 7365
all 7366
spec 125 51 1772
spec 7367 193 7368
spec 7364 17 7369
imp 97 220
spec 175 0 1772
spec 7371 1 7372
spec 97 1 1772
mp 97 7373 7374
mp 220 7370 7375
mp 423 1772 1772
intro 7377
intro 7378
mp 960 1772 7379
intro 7380
dne 7381
mp 423 7376 7382
mp 493 7358 7383
subst 985 17 0 1772 4847
mp 7354 7384 7385
intro 7386
dne 7387
intro 7388
mp 986 1772 7389
mp 423 1772 7382
spec 989 5 1772
mp 958 1772 1772
intro 7393
intro 7394
mp 960 1772 7395
intro 7396
dne 7397
mp 958 7392 7398
intro 7399
mp 991 7391 7400
intro 7401
intro 7402
mp 995 7390 7403
intro 7404
intro 7405
gen 7406
gen 7407
gen 7408
gen 7409
mp 1009 7353 7410
intro 7411
imp 919 89
imp 4536 975
imp 7414 89
= 169 127
imp 7416 89
all 7417
imp 7418 89
+ 2932 17
= 7420 364
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7419 7425
imp 7426 89
imp 889 7422
imp 7428 89
imp 4835 89
imp 104 7430
+ 900 112
= 7432 364
imp 7433 89
imp 4540 7434
imp 7435 89
= 1642 512
imp 7437 89
all 7438
imp 7439 89
+ 5708 127
= 7441 512
imp 7442 89
imp 7440 7443
imp 7444 89
= 7 512
imp 7446 89
all 7447
imp 7448 89
+ 2964 1
= 7450 512
imp 7451 89
imp 7449 7452
imp 7453 89
imp 4836 89
imp 37 7455
imp 7456 89
imp 7454 7457
imp 7445 7458
= 5343 519
imp 7460 89
all 7461
imp 7462 89
+ 2254 364
= 7464 519
imp 7465 89
imp 7463 7466
imp 7467 89
= 7 519
imp 7469 89
all 7470
imp 7471 89
* 512 5
+ 7473 1
= 7474 519
imp 7475 89
imp 7472 7476
imp 7477 89
= 364 1
imp 7479 89
imp 906 7480
imp 7481 89
imp 7478 7482
imp 7468 7483
all 7484
+ 2982 17
= 7486 690
imp 7487 89
imp 783 7488
imp 7489 89
= 7 690
imp 7491 89
all 7492
imp 7493 89
+ 1204 1
= 7495 690
imp 7496 89
imp 7494 7497
imp 7498 89
= 127 5
imp 7500 908
imp 7501 89
imp 7499 7502
imp 7490 7503
all 7504
all 7505
+ 817 17
= 7507 723
imp 7508 89
imp 3774 7509
imp 7510 89
= 7 723
imp 7512 89
all 7513
imp 7514 89
* 690 5
+ 7516 1
= 7517 723
imp 7518 89
imp 7515 7519
imp 7520 89
imp 7521 910
imp 7511 7522
all 7523
all 7524
all 7525
= 891 807
imp 7527 89
imp 889 7528
imp 7529 89
= 901 807
imp 7531 89
imp 899 7532
imp 7533 89
imp 7534 910
imp 7530 7535
all 7536
all 7537
all 7538
all 7539
spec 917 364 1772
spec 7540 127 7541
spec 7526 5 7542
spec 7506 112 7543
spec 7485 1 7544
spec 7459 17 7545
mp 7436 7546 1772
mp 7429 7547 1772
mp 4835 1772 1772
intro 7549
intro 7550
mp 7431 7548 7551
intro 7552
dne 7553
intro 7554
mp 889 1772 1772
mp 7421 7556 1772
intro 7557
mp 7429 7555 7558
mp 4835 1772 7559
intro 7560
gen 7561
mp 7423 1772 7562
intro 7563
dne 7564
intro 7565
mp 7424 1772 1772
intro 7567
intro 7568
mp 7426 1772 7569
intro 7570
dne 7571
mp 7424 7566 7572
intro 7573
mp 7419 1772 1772
intro 7575
intro 7576
mp 7426 1772 7577
intro 7578
dne 7579
mp 7419 7574 7580
intro 7581
= 5 127
imp 6891 7583
imp 359 7427
imp 7585 89
imp 7584 7586
mp 7585 1772 1772
intro 7588
intro 7589
mp 7587 1772 7590
intro 7591
dne 7592
= 0 112
imp 7594 89
imp 7355 229
imp 97 7596
spec 210 0 1772
spec 7597 112 7598
spec 97 112 1772
mp 5674 7599 7600
refl 0
law 7602
subst 191 0 112 1772 7603
mp 6891 1772 7604
intro 7605
mp 7595 7601 7606
mp 359 7593 7607
mp 7427 7582 7608
intro 7609
mp 4536 1772 1772
mp 974 7611 1772
intro 7612
mp 7415 7610 7613
mp 37 1772 7614
intro 7615
gen 7616
mp 976 1772 7617
intro 7618
dne 7619
intro 7620
mp 977 1772 1772
intro 7622
intro 7623
mp 979 1772 7624
intro 7625
dne 7626
mp 977 7621 7627
intro 7628
mp 972 1772 1772
intro 7630
intro 7631
mp 979 1772 7632
intro 7633
dne 7634
mp 972 7629 7635
intro 7636
mp 981 1772 1772
intro 7638
intro 7639
mp 983 1772 7640
intro 7641
dne 7642
imp 7354 89
= 2 112
imp 7645 89
all 7646
imp 7647 89
spec 7597 17 7598
spec 97 17 1772
mp 7648 7649 7650
subst 191 0 17 1772 7603
mp 919 1772 7652
intro 7653
mp 7644 7651 7654
mp 493 7643 7655
mp 980 7637 7656
mp 104 1772 7657
intro 7658
mp 986 1772 1772
intro 7660
intro 7661
mp 997 1772 7662
intro 7663
dne 7664
mp 919 7665 1772
subst 2600 1 112 7666 2620
mp 968 1772 1772
intro 7668
intro 7669
mp 983 1772 7670
intro 7671
dne 7672
mp 919 7673 1772
subst 907 112 1 7667 7674
mp 104 1772 7675
intro 7676
mp 7413 7659 7677
intro 7678
dne 7679
intro 7680
intro 7681
gen 7682
gen 7683
gen 7684
gen 7685
mp 1004 7412 7686
intro 7687
mp 921 1772 7389
spec 931 1 1772
mp 961 7690 1772
intro 7691
intro 7692
mp 934 7689 7693
intro 7694
intro 7695
gen 7696
gen 7697
gen 7698
gen 7699
mp 966 7688 7700
intro 7701
mp 934 1772 1772
intro 7703
intro 7704
mp 936 1772 7705
intro 7706
dne 7707
mp 493 7708 7655
= 147 364
imp 7710 89
imp 899 7711
imp 7712 89
imp 7713 89
all 7714
imp 6891 920
imp 7715 89
imp 359 7717
imp 7718 89
imp 7716 7719
mp 7718 1772 1772
intro 7721
intro 7722
mp 7720 1772 7723
intro 7724
dne 7725
mp 359 7726 7607
imp 4835 187
+ 890 5
= 7729 364
imp 7730 89
imp 511 7731
imp 7732 89
= 665 512
imp 7734 89
all 7735
imp 7736 89
+ 2042 17
= 7738 512
imp 7739 89
imp 7737 7740
imp 7741 89
+ 1580 1
= 7743 512
imp 7744 89
imp 7449 7745
imp 7746 89
= 127 112
imp 7748 908
imp 7749 89
imp 7747 7750
imp 7742 7751
= 562 519
imp 7753 89
all 7754
imp 7755 89
* 512 364
+ 7757 112
= 7758 519
imp 7759 89
imp 7756 7760
imp 7761 89
= 364 5
imp 5458 89
imp 7763 7764
imp 7765 89
imp 7478 7766
imp 7762 7767
all 7768
* 519 512
+ 7770 17
= 7771 690
imp 7772 89
imp 783 7773
imp 7774 89
= 512 5
imp 7776 908
imp 7777 89
imp 7499 7778
imp 7775 7779
all 7780
all 7781
spec 7526 112 7542
spec 7782 5 7783
spec 7769 17 7784
spec 7752 1 7785
mp 7733 7786 1772
mp 7713 7787 1772
mp 7728 7788 7551
intro 7789
dne 7790
intro 7791
mp 7710 1772 1772
intro 7793
intro 7794
mp 7712 1772 7795
intro 7796
dne 7797
mp 7710 7792 7798
intro 7799
mp 899 1772 1772
intro 7801
intro 7802
mp 7712 1772 7803
intro 7804
dne 7805
mp 899 7800 7806
intro 7807
mp 7713 7808 1772
mp 4835 1772 7809
intro 7810
gen 7811
mp 7715 7727 7812
intro 7813
dne 7814
intro 7815
mp 927 1772 1772
intro 7817
intro 7818
mp 929 1772 7819
intro 7820
dne 7821
mp 927 7816 7822
intro 7823
mp 925 1772 1772
intro 7825
intro 7826
mp 929 1772 7827
intro 7828
dne 7829
mp 925 7824 7830
intro 7831
mp 930 7832 1772
mp 37 1772 7833
intro 7834
gen 7835
mp 932 7709 7836
intro 7837
dne 7838
mp 104 1772 7839
intro 7840
mp 938 1772 1772
intro 7842
intro 7843
mp 949 1772 7844
intro 7845
dne 7846
mp 919 7847 1772
subst 2600 1 0 7848 2620
mp 921 1772 1772
intro 7850
intro 7851
mp 936 1772 7852
intro 7853
dne 7854
mp 919 7855 1772
subst 907 0 1 7849 7856
mp 104 1772 7857
intro 7858
mp 7413 7841 7859
intro 7860
dne 7861
intro 7862
intro 7863
gen 7864
gen 7865
gen 7866
gen 7867
mp 956 7702 7868
intro 7869
= 364 193
imp 7871 89
all 7872
= 216 364
imp 7874 89
all 7875
imp 7876 89
spec 337 127 1772
= 216 283
imp 7879 89
all 7880
imp 7881 89
= 216 561
imp 7883 89
all 7884
imp 7885 89
imp 5198 229
imp 7886 7887
spec 7367 168 7368
spec 7888 127 7889
spec 7371 17 7372
mp 7648 7891 7650
mp 7882 7890 7892
intro 7556
intro 7894
mp 894 1772 7895
intro 7896
dne 7897
mp 889 7893 7898
mp 7877 7878 7899
= 127 17
imp 906 89
imp 7901 7902
imp 7903 89
= 562 6
imp 7905 89
all 7906
imp 7907 89
* 193 127
+ 7909 112
= 7910 512
imp 7911 89
imp 7908 7912
imp 7913 89
* 193 17
+ 7915 5
= 7916 512
imp 7917 89
imp 173 7918
imp 7919 89
= 113 364
imp 7921 89
all 7922
imp 7923 89
= 3028 112
imp 7925 89
all 7926
imp 7927 89
= 3040 5
imp 7929 89
all 7930
imp 7931 89
= 8 512
imp 7933 89
all 7934
imp 7935 89
imp 7936 7479
imp 7932 7937
spec 214 127 1772
spec 7938 17 7939
= 665 168
imp 7941 89
all 7942
imp 7943 89
* 6 112
+ 7945 17
= 7946 519
+ 58 127
= 7948 519
imp 7949 363
imp 7947 7950
imp 7944 7951
= 562 283
imp 7953 89
all 7954
imp 7955 89
* 168 5
+ 7957 112
= 7958 690
* 168 1
+ 7960 364
= 7961 690
imp 7962 204
imp 7959 7963
imp 7956 7964
all 7965
= 1642 561
imp 7967 89
all 7968
imp 7969 89
+ 2629 127
= 7971 723
= 587 723
imp 7973 204
imp 7972 7974
imp 7970 7975
all 7976
all 7977
= 569 807
= 572 807
imp 7980 204
imp 7979 7981
imp 567 7982
all 7983
all 7984
all 7985
= 569 784
= 572 784
imp 7988 204
imp 7987 7989
imp 567 7990
all 7991
all 7992
all 7993
all 7994
spec 581 512 1772
spec 7995 1 7996
spec 7986 5 7997
spec 7978 112 7998
spec 7966 17 7999
spec 7952 127 8000
mp 173 8001 1772
mp 7917 8002 1772
mp 7911 8003 1772
mp 7928 7940 8004
= 1642 168
imp 8006 89
all 8007
imp 8008 89
* 6 364
+ 8010 127
= 8011 519
+ 58 17
= 8013 519
imp 8014 7936
imp 8012 8015
imp 8009 8016
= 5343 283
imp 8018 89
all 8019
imp 8020 89
+ 7957 364
= 8022 690
+ 7960 112
= 8024 690
imp 8025 204
imp 8023 8026
imp 8021 8027
all 8028
= 4070 561
imp 8030 89
all 8031
imp 8032 89
+ 2629 512
= 8034 723
imp 8035 7974
imp 8033 8036
all 8037
all 8038
spec 7986 112 7997
spec 8039 5 8040
spec 8029 127 8041
spec 8017 17 8042
mp 7908 8043 1772
mp 7911 8044 1772
mp 7917 8045 1772
mp 7924 8005 8046
mp 7901 1772 8047
+ 7909 5
= 7910 8049
+ 1 127
= 8051 42
imp 8052 7901
= 3029 13
imp 8054 7763
all 8055
spec 46 112 1772
spec 8056 5 8057
spec 8053 7909 8058
= 8011 1
= 7946 8013
= 1 364
refl 127
law 8063
subst 8062 127 17 8047 8064
refl 7916
law 8066
subst 8061 17 127 8065 8067
= 1 7946
subst 8069 7916 512 1772 8067
subst 4111 7916 8049 8068 8070
subst 8060 512 8049 8071 1772
mp 8050 8059 8072
mp 906 8048 8073
intro 8074
intro 8075
mp 7917 1772 1772
intro 8077
intro 8078
mp 7919 1772 8079
intro 8080
dne 8081
mp 7917 8076 8082
intro 8083
mp 173 1772 1772
intro 8085
intro 8086
mp 7919 1772 8087
intro 8088
dne 8089
mp 173 8084 8090
intro 8091
+ 1418 17
= 8093 519
imp 8094 89
imp 3761 8095
imp 8096 89
subst 8097 364 193 1772 1772
mp 7920 8092 8098
intro 8099
mp 7911 1772 1772
intro 8101
intro 8102
mp 7913 1772 8103
intro 8104
dne 8105
mp 7911 8100 8106
intro 8107
mp 7908 1772 1772
intro 8109
intro 8110
mp 7913 1772 8111
intro 8112
dne 8113
mp 7908 8108 8114
intro 8115
= 1642 5
imp 8117 89
all 8118
imp 8119 89
+ 2699 127
= 8121 519
imp 8122 89
imp 8120 8123
imp 8124 89
subst 8125 364 193 1772 1772
mp 7914 8116 8126
mp 7904 1772 8127
intro 8128
gen 8129
mp 7873 7900 8130
intro 8131
dne 8132
intro 8133
intro 8134
gen 8135
gen 8136
gen 8137
gen 8138
gen 8139
gen 8140
mp 918 7870 8141
intro 8142
imp 816 2700
imp 800 8144
all 8145
all 8146
imp 7936 8147
all 8148
= 665 5589
imp 8150 89
all 8151
imp 8152 89
+ 5594 112
= 807 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8153 8159
imp 8160 89
= 17 1418
imp 5617 8162
imp 8161 8163
* 1643 807
s 8165
= 169 8166
imp 8167 89
all 8168
imp 8169 89
* 1 8166
+ 8171 17
= 784 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8170 8177
imp 8178 89
* 1643 690
s 8180
= 7 8181
imp 8182 89
all 8183
imp 8184 89
* 1 8181
+ 8186 5
= 723 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8185 8192
imp 8193 89
= 5 2953
imp 8194 8195
imp 8179 8196
all 8197
= 3028 364
imp 8199 89
all 8200
imp 8201 89
spec 8148 127 1772
spec 92 127 1772
mp 8202 8203 8204
spec 8198 5 8205
spec 8164 1 8206
mp 764 8207 1772
mp 779 8208 1772
intro 8209
* 3714 784
s 8211
= 169 8212
imp 8213 89
all 8214
imp 8215 89
* 1 8212
+ 8217 17
= 791 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 8216 8223
imp 8224 89
* 3714 723
s 8226
= 7 8227
imp 8228 89
all 8229
imp 8230 89
* 1 8227
+ 8232 5
= 807 8233
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 8231 8238
imp 8239 89
imp 8240 2700
imp 8225 8241
all 8242
all 8243
imp 7449 8244
imp 8148 8245
all 8246
= 2 364
imp 8248 89
all 8249
imp 8250 89
= 169 5809
imp 8252 89
all 8253
imp 8254 89
+ 5814 17
= 784 8256
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 8255 8261
imp 8262 89
imp 5733 8195
imp 8263 8264
all 8265
all 8266
imp 8251 8267
ind 8148
= 734 718
imp 8270 89
all 8271
imp 8272 89
+ 724 51
= 723 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8273 8279
imp 8280 89
= 734 5676
imp 8282 89
all 8283
imp 8284 89
+ 5681 51
= 807 8286
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 8285 8291
imp 8292 89
= 51 1
imp 5748 8294
imp 8293 8295
imp 5834 104
imp 8263 8297
all 8298
= 7 786
imp 8300 89
all 8301
imp 8302 89
+ 792 5
= 791 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8303 8309
imp 8310 89
imp 8311 104
imp 800 8312
all 8313
all 8314
= 829 462
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 460 8320
imp 8321 89
= 829 617
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 616 8327
imp 8328 89
imp 8329 104
imp 8322 8330
all 8331
all 8332
all 8333
spec 630 690 1772
spec 8334 519 8335
spec 8315 0 8336
spec 8299 51 8337
spec 8296 1 8338
mp 8281 8339 1772
mp 5733 8340 1772
= 1 1107
= 1642 5809
imp 8343 89
all 8344
imp 8345 89
+ 5814 364
= 784 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8346 8352
imp 8353 89
= 5343 5838
imp 8355 89
all 8356
imp 8357 89
+ 5843 512
= 791 8359
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 8358 8364
imp 8365 89
imp 5863 7479
imp 8366 8367
* 51 791
s 8369
= 169 8370
imp 8371 89
all 8372
imp 8373 89
* 1 8370
+ 8375 17
= 829 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8374 8381
imp 8382 89
= 7 8370
imp 8384 89
all 8385
imp 8386 89
+ 8375 5
= 829 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8387 8393
imp 8394 89
imp 8395 104
imp 8383 8396
all 8397
= 169 6249
imp 8399 89
all 8400
imp 8401 89
+ 6254 17
= 3958 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 8402 8408
imp 8409 89
imp 6262 104
imp 8410 8411
all 8412
all 8413
= 6112 462
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 460 8419
imp 8420 89
= 6112 617
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 616 8426
imp 8427 89
imp 8428 104
imp 8421 8429
all 8430
all 8431
all 8432
spec 630 807 1772
spec 8433 723 8434
spec 8414 0 8435
spec 8398 127 8436
spec 8368 5 8437
mp 8354 8438 1772
mp 8263 8439 1772
spec 56 127 1772
refl 3654
law 8442
subst 8342 3654 127 8441 8443
subst 8342 127 5 8440 8444
subst 4770 51 1 8341 8445
intro 8446
intro 8447
gen 8448
gen 8449
intro 8450
mp 8268 8269 8451
* 561 791
s 8453
= 7 8454
imp 8455 89
all 8456
imp 8457 89
* 1 8454
+ 8459 5
= 829 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8458 8465
imp 8466 89
imp 8467 89
all 8468
* 168 829
s 8470
= 7 8471
imp 8472 89
all 8473
imp 8474 89
* 1 8471
+ 8476 5
= 3958 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8475 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
= 6112 318
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 307 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
all 8497
spec 335 784 1772
spec 8498 807 8499
spec 8487 17 8500
= 17 1268
* 563 784
s 8503
= 7 8504
imp 8505 89
all 8506
imp 8507 89
* 1 8504
+ 8509 5
= 791 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8508 8515
imp 8516 89
imp 8517 89
all 8518
spec 5959 112 5972
* 17 519
= 112 8521
* 807 112
+ 8523 1542
s 8524
+ 8525 1
* 3405 3958
s 8527
= 8526 8528
imp 8529 89
all 8530
imp 8531 89
* 1 8528
+ 8533 8524
= 6112 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8532 8539
imp 8540 89
+ 4019 5
s 8542
+ 8543 1
* 3405 791
s 8545
= 8544 8546
imp 8547 89
all 8548
imp 8549 89
* 1 8546
+ 8551 8542
= 829 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8550 8557
imp 8558 89
imp 8559 89
imp 8541 8560
imp 8561 89
imp 8562 89
all 8563
* 563 829
s 8565
= 169 8566
imp 8567 89
all 8568
imp 8569 89
* 1 8566
+ 8571 17
= 3958 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8570 8577
imp 8578 89
= 1642 807
imp 8580 89
all 8581
imp 8582 89
= 5343 784
imp 8584 89
all 8585
imp 8586 89
* 1318 3958
s 8588
= 665 8589
imp 8590 89
all 8591
imp 8592 89
* 1 8589
+ 8594 112
= 6112 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8593 8600
imp 8601 89
* 1318 791
s 8603
= 7 8604
imp 8605 89
all 8606
imp 8607 89
* 1 8604
+ 8609 5
= 829 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8608 8615
imp 8616 89
* 784 127
+ 8618 2669
s 8619
+ 8620 1
* 3458 6112
s 8622
= 8621 8623
imp 8624 89
all 8625
imp 8626 89
* 1 8623
+ 8628 8619
= 6190 8629
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
imp 8627 8634
imp 8635 89
* 17 784
+ 8637 5
s 8638
+ 8639 1
* 3458 829
s 8641
= 8640 8642
imp 8643 89
all 8644
imp 8645 89
* 1 8642
+ 8647 8638
= 3958 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8646 8653
imp 8654 89
imp 8655 89
imp 8636 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8617 8661
imp 8602 8662
imp 8587 8663
= 4070 791
imp 8665 89
all 8666
imp 8667 89
* 1643 6112
s 8669
= 169 8670
imp 8671 89
all 8672
imp 8673 89
* 1 8670
+ 8675 17
= 6190 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8674 8681
imp 8682 89
* 1643 829
s 8684
= 7 8685
imp 8686 89
all 8687
imp 8688 89
* 1 8685
+ 8690 5
= 3958 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8689 8696
imp 8697 89
* 791 112
+ 8699 2741
s 8700
+ 8701 1
* 3560 6190
s 8703
= 8702 8704
imp 8705 89
all 8706
imp 8707 89
* 1 8704
+ 8709 8700
= 6269 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8708 8715
imp 8716 89
* 17 791
+ 8718 5
s 8719
+ 8720 1
* 3560 3958
s 8722
= 8721 8723
imp 8724 89
all 8725
imp 8726 89
* 1 8723
+ 8728 8719
= 6112 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8727 8734
imp 8735 89
imp 8736 89
imp 8717 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8698 8742
imp 8683 8743
imp 8668 8744
all 8745
= 665 829
imp 8747 89
all 8748
imp 8749 89
* 829 112
+ 8751 2807
s 8752
+ 8753 1
* 822 6269
s 8755
= 8754 8756
imp 8757 89
all 8758
imp 8759 89
* 1 8756
+ 8761 8752
= 6548 8762
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 8760 8767
imp 8768 89
* 17 829
+ 8770 5
s 8771
+ 8772 1
* 822 6112
s 8774
= 8773 8775
imp 8776 89
all 8777
imp 8778 89
* 1 8775
+ 8780 8771
= 6190 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 8779 8786
imp 8787 89
imp 8788 89
imp 8769 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 6417 8794
imp 6531 8795
imp 8750 8796
all 8797
all 8798
spec 8799 127 1772
spec 8746 5 8800
spec 8664 1 8801
mp 8583 8802 1772
mp 8579 8803 1772
mp 8517 8804 1772
* 112 690
= 127 8806
= 364 6689
= 562 8546
imp 8809 89
all 8810
imp 8811 89
+ 8551 127
= 829 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8812 8818
imp 8819 89
* 112 784
+ 8821 17
s 8822
+ 8823 1
= 8824 8642
imp 8825 89
all 8826
imp 8827 89
+ 8647 8822
= 3958 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 8828 8834
imp 8835 89
= 7 8642
imp 8837 89
all 8838
imp 8839 89
+ 8647 5
= 3958 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 8840 8846
imp 8847 89
= 8542 1
imp 8848 8849
imp 8836 8850
= 169 8723
imp 8852 89
all 8853
imp 8854 89
+ 8728 17
= 6112 8856
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 8855 8861
imp 8862 89
= 7 8723
imp 8864 89
all 8865
imp 8866 89
+ 8728 5
= 6112 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8867 8873
imp 8874 89
imp 8875 104
imp 8863 8876
all 8877
= 7 6234
imp 8879 89
all 8880
imp 8881 89
+ 6239 5
= 6190 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8882 8888
imp 8889 89
imp 8890 104
imp 6247 8891
all 8892
all 8893
= 6269 462
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 460 8899
imp 8900 89
= 6269 617
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 616 8906
imp 8907 89
imp 8908 104
imp 8901 8909
all 8910
all 8911
all 8912
spec 630 791 1772
spec 8913 784 8914
spec 8894 563 8915
spec 8878 6687 8916
spec 8851 112 8917
mp 8559 8918 1772
mp 8820 8919 1772
* 8542 723
= 1 8921
* 723 17
+ 8923 3752
= 1642 8528
imp 8925 89
all 8926
imp 8927 89
+ 8533 364
= 6112 8929
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 8928 8934
imp 8935 89
+ 8618 4019
s 8937
+ 8938 1
= 8939 8623
imp 8940 89
all 8941
imp 8942 89
+ 8628 8937
= 6190 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8943 8949
imp 8950 89
= 7 8623
imp 8952 89
all 8953
imp 8954 89
+ 8628 5
= 6190 8956
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 8955 8961
imp 8962 89
= 8524 1
imp 8963 8964
imp 8951 8965
= 169 8704
imp 8967 89
all 8968
imp 8969 89
+ 8709 17
= 6269 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8970 8976
imp 8977 89
= 7 8704
imp 8979 89
all 8980
imp 8981 89
+ 8709 5
= 6269 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8982 8988
imp 8989 89
imp 8990 104
imp 8978 8991
all 8992
* 283 6269
s 8994
= 169 8995
imp 8996 89
all 8997
imp 8998 89
* 1 8995
+ 9000 17
= 6548 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 8999 9006
imp 9007 89
= 7 8995
imp 9009 89
all 9010
imp 9011 89
+ 9000 5
= 6548 9013
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
imp 9012 9018
imp 9019 89
imp 9020 104
imp 9008 9021
all 9022
all 9023
v n19
= 9025 462
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 460 9030
imp 9031 89
= 9025 617
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 616 9037
imp 9038 89
imp 9039 104
imp 9032 9040
all 9041
all 9042
all 9043
spec 630 3958 1772
spec 9044 829 9045
spec 9024 563 9046
spec 8993 8924 9047
spec 8966 127 9048
mp 8541 9049 1772
mp 8936 9050 1772
+ 6707 1542
= 9052 8921
= 169 8604
imp 9054 89
all 9055
imp 9056 89
+ 8609 17
= 829 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9057 9063
imp 9064 89
= 562 8670
imp 9066 89
all 9067
imp 9068 89
+ 8675 127
= 6190 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9069 9075
imp 9076 89
= 112 6689
imp 8698 9078
imp 9077 9079
* 2345 6190
s 9081
= 169 9082
imp 9083 89
all 9084
imp 9085 89
* 1 9082
+ 9087 17
= 6269 9088
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 9086 9093
imp 9094 89
* 2345 3958
s 9096
= 7 9097
imp 9098 89
all 9099
imp 9100 89
* 1 9097
+ 9102 5
= 6112 9103
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 9101 9108
imp 9109 89
* 1 807
= 5 9111
imp 9110 9112
imp 9095 9113
all 9114
= 3040 784
imp 9116 89
all 9117
imp 9118 89
spec 6658 807 6667
mp 6648 9120 6669
mp 8587 9121 1772
mp 9119 1772 9122
spec 9115 17 9123
spec 9080 5 9124
mp 8602 9125 1772
mp 9065 9126 1772
subst 985 17 1372 9127 4847
* 17 723
* 807 9129
+ 9130 1542
= 9131 1
* 690 723
* 5 9133
+ 3752 9134
* 6687 690
= 8921 1
+ 1 1542
* 9138 690
+ 5 4019
* 9140 723
= 9141 1
* 1542 690
+ 3752 9143
* 4019 723
+ 1542 9145
= 9146 6687
= 9145 1
* 723 690
* 5 9149
* 807 723
* 17 9151
= 9152 70
= 6707 9111
spec 66 723 1772
spec 9154 690 9155
refl 9150
law 9157
subst 9153 9149 9133 9156 9158
* 4019 1
* 17 6707
= 9160 9161
* 148 1
* 112 59
= 9163 9164
all 9165
spec 86 5 1772
spec 9166 723 9167
spec 9162 690 9168
subst 9148 9150 9134 9159 9169
refl 9144
law 9171
subst 9147 9143 9134 9170 9172
* 9140 1
+ 59 9160
= 9174 9175
spec 80 1 1772
spec 79 1542 9177
spec 9176 690 9178
subst 9142 9144 9135 9173 9179
= 8921 6689
+ 4019 1
+ 1 4019
= 9182 9183
spec 15 1542 1772
spec 9184 1 9185
refl 9136
law 9187
subst 9181 6687 9138 9186 9188
subst 9137 9139 9135 9180 9189
subst 8922 9136 9135 9190 9188
+ 9134 3752
* 723 807
* 17 9193
+ 9194 1
+ 1 9194
= 9195 9196
spec 15 9134 1772
spec 9197 3752 9198
= 9131 9138
* 723 1372
= 9130 1
* 6026 690
* 6333 723
= 9204 6689
spec 9154 5 9155
refl 9203
law 9207
subst 9205 6026 1542 9206 9208
= 1 9204
* 6333 1
* 807 70
= 9211 9212
* 6200 1
* 784 59
= 9214 9215
all 9216
spec 86 723 1772
spec 9217 5 9218
spec 9213 690 9219
subst 9210 9203 9201 9220 9208
subst 9202 9203 9143 9209 9221
subst 9202 9143 9150 9169 9222
subst 9202 9150 9134 9159 9223
+ 9201 3752
refl 9225
law 9226
subst 9200 9201 9134 9224 9227
subst 9132 9192 9135 9199 9228
subst 9132 9135 9136 9191 9229
subst 9053 1372 17 9128 9230
subst 8922 8924 127 9051 9231
subst 8808 6687 112 8920 9232
intro 9233
mp 8559 1772 1772
intro 9235
intro 9236
mp 8561 1772 9237
intro 9238
dne 9239
mp 8559 9234 9240
intro 9241
mp 8541 1772 1772
intro 9243
intro 9244
mp 8561 1772 9245
intro 9246
dne 9247
mp 8541 9242 9248
intro 9249
mp 8562 9250 1772
mp 8807 1772 9251
intro 9252
gen 9253
mp 8564 8805 9254
intro 9255
dne 9256
mp 8522 1772 9257
intro 9258
gen 9259
mp 8519 8520 9260
intro 9261
dne 9262
mp 8502 1772 9263
intro 9264
gen 9265
mp 8469 8501 9266
intro 9267
dne 9268
intro 9269
intro 9270
gen 9271
gen 9272
intro 9273
intro 9274
gen 9275
mp 8247 8452 9276
mp 8149 8210 9277
intro 9278
intro 9279
intro 9280
intro 9281
intro 9282
gen 9283
gen 9284
gen 9285
gen 9286
gen 9287
gen 9288
gen 9289
gen 9290
gen 9291
mp 885 8143 9292
intro 9293
imp 363 268
imp 229 9295
all 9296
+ 364 17
+ 9298 1
= 9299 5
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9297 9304
imp 9305 89
imp 9306 89
imp 229 9307
imp 9308 89
imp 9309 89
all 9310
+ 512 112
+ 9312 1
= 9313 5
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 271 9318
imp 9319 89
imp 9320 89
imp 229 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
spec 281 113 1772
spec 9326 5 9327
imp 1474 325
imp 1371 9329
all 9330
all 9331
imp 9332 89
imp 1441 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 699 650
imp 683 9342
all 9343
all 9344
imp 9345 89
all 9346
= 3028 5
imp 9348 89
all 9349
imp 9350 89
imp 5565 268
imp 229 9352
all 9353
imp 1474 650
imp 1371 9355
all 9356
all 9357
imp 9358 89
all 9359
imp 9360 89
imp 7932 9361
imp 9354 9362
imp 229 9363
imp 3860 650
imp 511 9365
all 9366
all 9367
imp 9368 89
all 9369
imp 9370 89
imp 6656 9371
imp 271 9372
imp 229 9373
all 9374
= 784 521
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 518 9380
imp 9381 89
imp 9382 650
imp 511 9383
all 9384
all 9385
imp 9386 89
all 9387
imp 9388 89
imp 5188 9389
imp 271 9390
imp 229 9391
all 9392
all 9393
spec 663 127 1772
spec 9394 112 9395
spec 9375 17 9396
spec 9364 1 9397
mp 229 9398 1772
mp 9297 9399 1772
= 3028 9298
imp 9401 89
all 9402
imp 9403 89
= 3040 9312
imp 9405 89
all 9406
imp 9407 89
imp 9317 7932
imp 9408 9409
= 5179 17
imp 9411 89
all 9412
imp 9413 89
imp 108 6656
imp 9414 9415
all 9416
spec 125 127 1772
spec 9417 3104 9418
spec 9410 1 9419
= 3104 3104
spec 9402 5 1772
refl 3104
law 9423
mp 9421 9422 9424
intro 9425
mp 9404 9420 9426
mp 9303 9427 1772
mp 9351 9400 9428
= 1642 1679
imp 9430 89
all 9431
imp 9432 89
+ 1684 364
= 17 9434
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 9433 9439
imp 9440 89
imp 3860 325
imp 1674 9442
all 9443
all 9444
imp 9445 89
imp 9441 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
* 563 112
s 9455
= 562 9456
imp 9457 89
all 9458
imp 9459 89
* 1 9456
+ 9461 127
= 5 9462
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 9460 9467
imp 9468 89
= 127 3438
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
imp 3436 9474
imp 9475 89
= 112 3438
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 3436 9481
imp 9482 89
imp 9476 9483
imp 1371 9484
all 9485
all 9486
imp 9487 89
imp 9469 9488
imp 9489 89
imp 9490 89
all 9491
imp 5565 416
imp 229 9493
all 9494
imp 7936 497
imp 229 9496
all 9497
* 1318 127
s 9499
= 169 9500
imp 9501 89
all 9502
imp 9503 89
* 1 9500
+ 9505 17
= 5 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9504 9511
imp 9512 89
= 364 521
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 518 9518
imp 9519 89
imp 9520 535
imp 1674 9521
all 9522
all 9523
imp 9524 89
imp 9513 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 264 9530
imp 9498 9531
imp 493 9532
imp 264 368
imp 229 9534
all 9535
= 5 4414
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 4412 9541
imp 9542 89
= 512 692
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 689 9548
imp 9549 89
= 112 692
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 689 9555
imp 9556 89
imp 9550 9557
imp 511 9558
all 9559
all 9560
imp 9561 89
imp 9543 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 363 9567
imp 9536 9568
imp 359 9569
all 9570
spec 551 1 1772
spec 550 5 9572
spec 9571 112 9573
spec 9533 17 9574
mp 225 9575 1772
mp 9495 9576 1772
= 9313 17
imp 9578 89
all 9579
imp 9580 89
= 113 9312
imp 9582 89
all 9583
imp 9584 89
+ 519 127
= 128 9586
imp 9587 89
all 9588
imp 9589 89
+ 9586 1
= 9591 5
imp 9592 89
all 9593
imp 9594 89
imp 9595 635
imp 9590 9596
= 3028 17
imp 9598 89
all 9599
imp 9600 89
imp 108 9351
imp 9601 9602
all 9603
spec 125 17 1772
spec 9604 9298 9605
spec 9597 5 9606
+ 17 364
= 9608 9298
spec 9583 364 1772
spec 3052 364 3053
mp 9609 9610 9611
intro 9612
mp 9585 9607 9613
mp 9581 9614 1772
mp 117 9577 9615
= 5343 1645
imp 9617 89
all 9618
imp 9619 89
+ 1650 512
= 17 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9620 9626
imp 9627 89
imp 3883 325
imp 1622 9629
all 9630
all 9631
imp 9632 89
imp 9628 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
spec 9639 1 1772
imp 1474 9483
imp 1371 9643
all 9644
all 9645
imp 9646 89
imp 9469 9647
imp 9648 89
spec 9449 17 1772
mp 9469 1772 1772
= 364 3782
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 3780 9656
imp 9657 89
= 127 3782
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 3780 9663
imp 9664 89
imp 9658 9665
imp 783 9666
= 364 692
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
imp 689 9672
imp 9673 89
imp 9550 9674
imp 1622 9675
all 9676
spec 9677 5 1772
spec 9667 1 9678
mp 1371 9679 1772
imp 816 9658
imp 783 9681
imp 3883 9550
imp 1622 9683
all 9684
spec 9685 5 1772
spec 9682 1 9686
mp 1371 9687 1772
mp 1474 9688 1772
mp 9476 9680 9689
intro 9690
intro 9691
gen 9692
gen 9693
mp 9646 9651 9694
intro 9695
mp 9649 9650 9696
intro 9697
mp 9451 9642 9698
intro 9699
intro 9700
mp 9487 1772 1772
intro 9702
intro 9703
mp 9489 1772 9704
intro 9705
dne 9706
mp 9487 9701 9707
intro 9708
intro 9651
intro 9710
mp 9489 1772 9711
intro 9712
dne 9713
mp 9469 9709 9714
intro 9715
mp 9490 9716 1772
mp 9641 1772 9717
intro 9718
gen 9719
mp 9492 9616 9720
intro 9721
dne 9722
mp 9454 1772 9723
intro 9724
gen 9725
mp 9347 9429 9726
intro 9727
dne 9728
intro 9729
mp 9303 1772 1772
intro 9731
intro 9732
mp 9305 1772 9733
intro 9734
dne 9735
mp 9303 9730 9736
intro 9737
mp 9297 1772 1772
intro 9739
intro 9740
mp 9305 1772 9741
intro 9742
dne 9743
mp 9297 9738 9744
intro 9745
mp 9306 1772 1772
intro 9747
intro 9748
mp 9308 1772 9749
intro 9750
dne 9751
mp 9306 9746 9752
intro 9753
mp 229 1772 1772
intro 9755
intro 9756
mp 9308 1772 9757
intro 9758
dne 9759
mp 229 9754 9760
intro 9761
mp 9309 9762 1772
mp 9341 1772 9763
intro 9764
gen 9765
mp 9311 9328 9766
intro 9767
dne 9768
gen 9769
gen 9770
gen 9771
gen 9772
mp 716 9294 9773
intro 9774
imp 699 9483
imp 7419 9776
all 9777
all 9778
imp 9779 89
all 9780
imp 9781 89
imp 264 9782
all 9783
= 25 17
imp 9785 89
all 9786
imp 9787 89
spec 9783 5 1772
spec 92 5 1772
mp 9788 9789 9790
intro 9791
= 169 561
imp 9793 89
all 9794
imp 9795 89
imp 9796 9776
all 9797
all 9798
imp 9799 89
all 9800
imp 9801 89
imp 423 9802
imp 9783 9803
all 9804
= 2 17
imp 9806 89
all 9807
imp 9808 89
imp 1267 651
all 9810
all 9811
imp 9812 89
all 9813
imp 9814 89
imp 9809 9815
ind 9783
= 0 318
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 307 9822
imp 9823 89
imp 3445 9824
imp 1267 9825
all 9826
all 9827
spec 9813 0 1772
= 169 17
imp 9830 89
all 9831
imp 9832 89
spec 181 5 1772
= 665 0
imp 9835 89
all 9836
imp 9837 89
imp 97 3761
imp 9838 9839
spec 5201 0 5202
spec 9840 5 9841
mp 1267 9842 1772
spec 97 5 1772
mp 9809 9843 9844
mp 9833 9834 9845
intro 9846
dne 9847
intro 9848
intro 9849
gen 9850
gen 9851
mp 9828 9829 9852
intro 9853
intro 9854
mp 9816 9817 9855
mp 264 1772 1772
= 169 563
imp 9858 89
all 9859
imp 9860 89
imp 1474 535
imp 9861 9862
all 9863
all 9864
imp 9865 89
all 9866
imp 9867 89
imp 3789 89
all 9869
imp 699 89
all 9871
imp 9872 89
= 723 318
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 307 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
all 9883
spec 335 364 1772
spec 9884 127 9885
spec 9873 5 9886
imp 3860 9557
imp 1322 9888
all 9889
all 9890
imp 9891 89
all 9892
imp 9893 89
= 169 1138
imp 9895 89
all 9896
imp 9897 89
+ 1143 17
= 5 9899
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 9898 9904
imp 9905 89
imp 9674 9557
imp 683 9907
all 9908
all 9909
imp 9910 89
imp 9906 9911
imp 9912 89
imp 9913 89
all 9914
= 59 512
imp 9916 89
all 9917
imp 9918 89
imp 5565 9919
imp 229 9920
all 9921
= 169 766
imp 9923 89
all 9924
imp 9925 89
+ 771 17
= 5 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 9926 9932
imp 9933 89
= 512 1467
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 1465 9939
imp 9940 89
= 112 1467
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 1465 9946
imp 9947 89
imp 9941 9948
imp 1371 9949
all 9950
all 9951
imp 9952 89
imp 9934 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 5565 9958
imp 9922 9959
imp 7877 9960
= 216 512
imp 9962 89
all 9963
imp 9964 89
= 59 519
imp 9966 89
all 9967
imp 9968 89
imp 264 9969
imp 229 9970
all 9971
= 5 4386
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 4385 9977
imp 9978 89
= 519 3853
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 3851 9984
imp 9985 89
= 112 3853
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 3851 9991
imp 9992 89
imp 9986 9993
imp 511 9994
all 9995
all 9996
imp 9997 89
imp 9979 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 7936 10003
imp 9972 10004
imp 9965 10005
all 10006
= 690 521
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 518 10012
imp 10013 89
imp 10014 535
imp 511 10015
all 10016
all 10017
imp 10018 89
imp 507 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 264 10024
imp 500 10025
imp 493 10026
all 10027
all 10028
spec 551 5 1772
spec 10029 112 10030
spec 10007 17 10031
spec 9961 1 10032
mp 359 10033 1772
= 8 519
imp 10035 89
all 10036
imp 10037 89
imp 10038 9919
imp 229 10039
spec 10040 1 1772
mp 229 10041 1772
= 128 512
imp 10043 89
all 10044
imp 10045 89
= 25 364
imp 10047 89
all 10048
imp 10049 89
imp 9351 108
imp 10050 10051
spec 125 1 1772
spec 124 112 10053
spec 10052 364 10054
mp 363 10055 1772
mp 10046 10056 1772
mp 7936 10042 10057
intro 10058
intro 10059
gen 10060
mp 371 10034 10061
= 5179 127
imp 10063 89
all 10064
imp 10065 89
imp 5188 108
imp 4001 10067
spec 124 512 10053
spec 10068 112 10069
= 7 1123
imp 10071 89
all 10072
imp 10073 89
+ 1128 5
= 690 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 10074 10080
imp 10081 89
= 8 690
imp 10083 89
all 10084
imp 10085 89
imp 10082 10086
= 8 723
imp 10088 89
all 10089
imp 10090 89
imp 1474 10091
all 10092
= 8 807
imp 10094 89
all 10095
imp 10096 89
imp 4374 10097
all 10098
all 10099
spec 556 512 1772
spec 10100 364 10101
spec 10093 17 10102
spec 10087 1 10103
mp 3789 10104 1772
mp 10038 10070 10105
mp 10066 10106 1772
mp 363 10062 10107
imp 3883 9948
imp 2709 10109
all 10110
all 10111
imp 10112 89
all 10113
imp 10114 89
spec 10113 1 1772
= 5 364
imp 10117 89
= 512 1178
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 1176 10123
imp 10124 89
= 127 1178
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 1176 10130
imp 10131 89
imp 10125 10132
imp 1155 10133
= 364 3853
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 3851 10139
imp 10140 89
imp 9986 10141
imp 1674 10142
all 10143
spec 10144 5 1772
spec 10134 1 10145
mp 683 10146 1772
imp 5763 10125
imp 1155 10148
imp 3907 9986
imp 1674 10150
all 10151
spec 10152 5 1772
spec 10149 1 10153
mp 683 10154 1772
mp 3860 10155 1772
mp 9674 10147 10156
intro 10157
= 25 512
imp 10159 89
all 10160
imp 10161 89
spec 4003 364 4004
spec 4010 364 4011
mp 1322 10164 1772
mp 10162 10163 10165
mp 10118 10166 1772
mp 683 10158 10167
mp 9557 1772 10168
intro 10169
* 6 690
s 10171
= 169 10172
imp 10173 89
all 10174
imp 10175 89
* 1 10172
+ 10177 17
= 127 10178
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 10176 10183
imp 10184 89
subst 2934 5 364 1772 2936
= 7 5589
imp 10187 89
all 10188
imp 10189 89
+ 5594 5
= 807 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 10190 10196
imp 10197 89
= 127 8187
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 8185 10203
imp 10204 89
= 562 5589
imp 10206 89
all 10207
imp 10208 89
+ 5594 127
= 807 10210
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 10209 10215
imp 10216 89
= 1642 8166
imp 10218 89
all 10219
imp 10220 89
+ 8171 364
= 784 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 10221 10227
imp 10228 89
= 7 8166
imp 10230 89
all 10231
imp 10232 89
+ 8171 5
= 784 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10233 10239
imp 10240 89
imp 10241 4836
imp 10229 10242
* 2345 784
s 10244
= 169 10245
imp 10246 89
all 10247
imp 10248 89
* 1 10245
+ 10250 17
= 791 10251
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10249 10256
imp 10257 89
= 7 10245
imp 10259 89
all 10260
imp 10261 89
+ 10250 5
= 791 10263
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10262 10268
imp 10269 89
imp 10270 104
imp 10258 10271
all 10272
spec 5897 364 5918
spec 10273 112 10274
spec 10243 1 10275
mp 10217 10276 1772
mp 10198 10277 1772
subst 10205 112 1 10278 1772
intro 10279
* 6 807
s 10281
= 169 10282
imp 10283 89
all 10284
imp 10285 89
* 1 10282
+ 10287 17
= 784 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10286 10293
imp 10294 89
= 1 512
refl 364
law 10297
subst 10296 364 5 10186 10298
subst 10295 5 364 10299 1772
mp 10198 10280 10300
subst 10185 364 5 10186 10301
mp 9557 1772 10302
intro 10303
mp 10118 10170 10304
intro 10305
dne 10306
intro 10307
intro 10308
gen 10309
gen 10310
mp 9891 10116 10311
intro 10312
intro 10313
mp 9910 1772 1772
intro 10315
intro 10316
mp 9912 1772 10317
intro 10318
dne 10319
mp 9910 10314 10320
intro 10321
mp 9906 1772 1772
intro 10323
intro 10324
mp 9912 1772 10325
intro 10326
dne 10327
mp 9906 10322 10328
intro 10329
mp 9913 10330 1772
mp 10115 1772 10331
intro 10332
gen 10333
mp 9915 10108 10334
intro 10335
dne 10336
mp 9894 1772 10337
intro 10338
gen 10339
mp 9870 9887 10340
intro 10341
dne 10342
mp 9868 1772 10343
intro 10344
gen 10345
mp 9781 9857 10346
intro 10347
dne 10348
intro 10349
= 25 168
imp 10351 89
all 10352
imp 10353 89
imp 186 108
imp 10354 10355
spec 124 193 10053
spec 10356 17 10357
spec 102 1 1772
mp 102 10358 10359
mp 423 10360 1772
mp 264 10350 10361
intro 10362
intro 10363
gen 10364
mp 9805 9856 10365
mp 9784 9792 10366
intro 10367
intro 10368
intro 10369
gen 10370
gen 10371
gen 10372
gen 10373
mp 664 9775 10374
intro 10375
+ 470 5
= 10377 364
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
imp 616 10382
imp 10383 89
+ 470 17
= 10385 364
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
imp 460 10390
imp 10391 89
= 665 1138
imp 10393 89
all 10394
imp 10395 89
* 1138 1
+ 10397 112
= 10398 512
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
imp 10396 10403
imp 10404 89
+ 10397 5
= 10406 512
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 1142 10411
imp 10412 89
imp 10413 907
imp 10405 10414
* 766 1
+ 10416 17
= 10417 519
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 9926 10422
imp 10423 89
+ 10416 5
= 10425 519
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 770 10430
imp 10431 89
imp 10432 104
imp 10424 10433
all 10434
= 587 690
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 586 10440
imp 10441 89
= 289 690
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 287 10447
imp 10448 89
imp 10449 104
imp 10442 10450
all 10451
all 10452
spec 606 127 1772
spec 10453 302 10454
spec 10435 5 10455
spec 10415 1 10456
imp 1151 10413
* 514 1
+ 10459 5
= 10460 519
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 518 10465
imp 10466 89
imp 528 10467
all 10468
= 690 318
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 307 10474
imp 10475 89
= 309 690
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 307 10481
imp 10482 89
imp 10476 10483
all 10484
all 10485
spec 611 127 1772
spec 10486 112 10487
spec 10469 17 10488
spec 10458 5 10489
mp 469 10490 1772
mp 10392 10457 10491
spec 10458 1 10489
mp 624 10493 1772
mp 10384 10492 10494
intro 10495
intro 10496
gen 10497
gen 10498
gen 10499
gen 10500
gen 10501
mp 631 10376 10502
intro 10503
mp 307 1772 1772
intro 10505
intro 10506
mp 324 1772 10507
intro 10508
dne 10509
mp 307 1772 10510
mp 322 1772 1772
intro 10512
intro 10513
mp 324 1772 10514
intro 10515
dne 10516
spec 10387 1 1772
* 428 5
+ 10519 17
= 10520 1
subst 8062 127 318 1772 8064
= 10520 42
= 470 461
spec 66 303 1772
spec 10524 1 10525
refl 309
law 10527
subst 10523 308 317 10526 10528
subst 10521 318 127 10522 10529
mp 310 10518 10530
intro 10531
mp 10389 1772 10532
intro 10533
gen 10534
mp 321 10517 10535
intro 10536
dne 10537
mp 313 10511 10538
intro 10539
intro 10540
gen 10541
gen 10542
gen 10543
gen 10544
mp 612 10504 10545
intro 10546
imp 573 89
all 10548
+ 568 17
= 569 10550
= 8051 3051
imp 10552 7748
spec 8056 17 8057
spec 10553 568 10554
+ 5021 127
= 10556 1
= 512 1
* 563 1
+ 10559 112
+ 5021 112
= 10560 10561
imp 264 907
imp 121 10563
spec 214 5 1772
spec 10564 1 10565
= 665 563
imp 10567 89
all 10568
imp 10569 89
= 562 1318
imp 10571 89
all 10572
imp 10573 89
+ 1391 112
= 10575 512
+ 10559 127
= 10577 512
imp 10578 204
imp 10576 10579
imp 10574 10580
= 1642 1643
imp 10582 89
all 10583
imp 10584 89
+ 1678 127
= 10586 519
* 1318 1
+ 10588 364
= 10589 519
imp 10590 204
imp 10587 10591
imp 10585 10592
all 10593
= 5343 2345
imp 10595 89
all 10596
imp 10597 89
+ 1644 364
= 10599 690
* 1643 1
+ 10601 17
= 10602 690
imp 10603 204
imp 10600 10604
imp 10598 10605
all 10606
all 10607
= 562 3474
imp 10609 89
all 10610
imp 10611 89
+ 2346 112
= 10613 723
* 2345 1
+ 10615 17
= 10616 723
imp 10617 204
imp 10614 10618
imp 10612 10619
all 10620
all 10621
all 10622
all 7986
spec 581 364 1772
spec 10624 127 10625
spec 10623 17 10626
spec 10608 112 10627
spec 10594 1 10628
spec 10581 5 10629
mp 10570 10630 1772
mp 573 10631 1772
mp 570 10632 1772
mp 108 10566 10633
= 1642 1318
imp 10635 89
all 10636
imp 10637 89
= 10556 512
= 10560 512
imp 10640 264
imp 10639 10641
imp 10638 10642
= 5343 1643
imp 10644 89
all 10645
imp 10646 89
+ 1678 364
= 10648 519
+ 10588 127
= 10650 519
imp 10651 204
imp 10649 10652
imp 10647 10653
all 10654
= 4070 2345
imp 10656 89
all 10657
imp 10658 89
+ 1644 512
= 10660 690
imp 10661 10604
imp 10659 10662
all 10663
all 10664
spec 10623 112 10626
spec 10665 17 10666
spec 10655 5 10667
spec 10643 1 10668
mp 567 10669 1772
mp 570 10670 1772
mp 573 10671 1772
mp 204 10634 10672
subst 2934 5 1 10673 2936
subst 2600 1 5 10674 2620
refl 10550
law 10676
subst 10562 5 1 10675 10677
= 1 10575
refl 572
law 10680
subst 10679 572 364 1772 10681
subst 10558 572 10550 10678 10682
subst 10557 364 10550 10683 1772
mp 10551 10555 10684
mp 4835 1772 10685
intro 10686
gen 10687
mp 10549 1772 10688
intro 10689
dne 10690
mp 37 1772 10691
intro 10692
gen 10693
mp 590 1772 10694
intro 10695
dne 10696
intro 10697
mp 598 1772 1772
intro 10699
intro 10700
mp 600 1772 10701
intro 10702
dne 10703
mp 598 10698 10704
intro 10705
mp 287 1772 1772
intro 10707
intro 10708
mp 600 1772 10709
intro 10710
dne 10711
mp 287 10706 10712
intro 10713
mp 601 10714 1772
intro 10715
mp 591 1772 1772
intro 10717
intro 10718
mp 593 1772 10719
intro 10720
dne 10721
mp 591 10716 10722
intro 10723
mp 586 1772 1772
intro 10725
intro 10726
mp 593 1772 10727
intro 10728
dne 10729
mp 586 10724 10730
intro 10731
mp 594 10732 1772
intro 10733
intro 10734
gen 10735
gen 10736
gen 10737
gen 10738
mp 607 10547 10739
intro 10740
s 10556
+ 10742 1
= 10743 10556
imp 10744 89
all 10745
imp 10746 89
spec 181 569 1772
+ 10575 1
= 10749 10556
imp 10750 89
all 10751
imp 10752 89
= 10743 10575
imp 10754 89
all 10755
imp 10756 89
+ 5348 364
s 10758
+ 10759 1
* 1318 17
+ 10761 127
= 10760 10762
imp 10763 89
all 10764
imp 10765 89
+ 10762 1
= 10767 5
imp 10768 89
all 10769
imp 10770 89
= 10760 5
imp 10772 89
all 10773
imp 10774 89
imp 10771 10775
imp 10766 10776
* 1643 127
+ 10778 512
s 10779
+ 10780 1
= 10781 17
imp 10782 89
all 10783
imp 10784 89
= 10781 5
imp 10786 89
all 10787
imp 10788 89
imp 108 10789
imp 10785 10790
all 10791
s 569
spec 125 10793 1772
spec 10792 572 10794
spec 10777 569 10795
+ 5021 563
+ 10797 1
= 10798 10575
imp 10799 89
all 10800
imp 10801 89
= 10743 10797
imp 10803 89
all 10804
imp 10805 89
+ 5348 1318
= 10760 10807
imp 10808 89
all 10809
imp 10810 89
+ 10807 1
= 10812 5
imp 10813 89
all 10814
imp 10815 89
imp 10816 10775
imp 10811 10817
+ 568 561
spec 10792 10819 10794
spec 10818 572 10820
+ 5021 561
+ 10822 1
= 10823 10797
imp 10824 89
all 10825
imp 10826 89
= 10743 10822
imp 10828 89
all 10829
imp 10830 89
+ 5348 563
= 10760 10832
imp 10833 89
all 10834
imp 10835 89
+ 10832 1
= 10837 5
imp 10838 89
all 10839
imp 10840 89
imp 10841 10775
imp 10836 10842
+ 568 283
spec 10792 10844 10794
spec 10843 10819 10845
= 10793 10844
= 10742 1
imp 10848 10775
spec 110 10793 1772
spec 10849 10844 10850
= 1 10822
addS 568 112
law 10853
refl 10844
law 10855
subst 10852 10844 10793 10854 10856
mp 10847 10851 10857
mp 10831 10846 10858
+ 5021 1
= 10860 5021
imp 10861 89
all 10862
imp 10863 89
+ 5348 1
= 10865 5348
imp 10866 89
all 10867
imp 10868 89
+ 5348 5
= 10837 10870
imp 10871 89
all 10872
imp 10873 89
imp 8120 10874
imp 10869 10875
+ 10778 1
= 10877 10778
imp 10878 89
all 10879
imp 10880 89
+ 10778 17
+ 10882 1
+ 10778 5
= 10883 10884
imp 10885 89
all 10886
imp 10887 89
imp 108 10888
imp 10881 10889
all 10890
+ 4184 1
= 10892 112
imp 10893 89
all 10894
imp 10895 89
+ 4184 17
+ 10897 1
= 10898 135
imp 10899 89
all 10900
imp 10901 89
imp 108 10902
imp 10896 10903
all 10904
all 10905
spec 144 568 1772
spec 10906 568 10907
spec 10891 283 10908
spec 10876 561 10909
spec 92 568 1772
mp 10864 10910 10911
mp 567 10912 1772
mp 10827 10859 10913
mp 10806 10821 10914
+ 1391 1
= 10916 10575
imp 10917 89
all 10918
imp 10919 89
= 10798 1391
imp 10921 89
all 10922
imp 10923 89
= 10812 10761
imp 10925 89
all 10926
imp 10927 89
+ 10761 1
= 10929 5
imp 10930 89
all 10931
imp 10932 89
imp 10933 10816
imp 10928 10934
+ 10778 1643
+ 10936 1
= 10937 17
imp 10938 89
all 10939
imp 10940 89
= 10937 5
imp 10942 89
all 10943
imp 10944 89
imp 108 10945
imp 10941 10946
all 10947
spec 125 10819 1772
spec 10948 571 10949
spec 10935 572 10950
* 563 168
+ 10952 1
= 10953 1391
imp 10954 89
all 10955
imp 10956 89
= 10798 10952
imp 10958 89
all 10959
imp 10960 89
* 1318 283
= 10812 10962
imp 10963 89
all 10964
imp 10965 89
+ 10962 1
= 10967 5
imp 10968 89
all 10969
imp 10970 89
imp 10971 10816
imp 10966 10972
* 561 6
spec 10948 10974 10949
spec 10973 571 10975
= 10819 10974
= 10797 1
imp 10978 10816
spec 110 10819 1772
spec 10979 10974 10980
= 1 10952
mulS 561 5
law 10983
refl 10974
law 10985
subst 10982 10974 10819 10984 10986
mp 10977 10981 10987
mp 10961 10976 10988
= 10967 1678
imp 10990 89
all 10991
imp 10992 89
imp 3761 10993
imp 5347 10994
= 4070 1643
imp 10996 89
all 10997
imp 10998 89
* 1643 17
+ 11000 1
= 11001 1644
imp 11002 89
all 11003
imp 11004 89
imp 108 11005
imp 10999 11006
all 11007
= 4083 112
imp 11009 89
all 11010
imp 11011 89
* 2345 17
+ 11013 1
= 11014 148
imp 11015 89
all 11016
imp 11017 89
imp 108 11018
imp 11012 11019
all 11020
all 11021
spec 157 561 1772
spec 11022 561 11023
spec 11008 6 11024
spec 10995 1 11025
mp 5342 11026 5381
mp 186 11027 1772
mp 10957 10989 11028
mp 10924 10951 11029
= 572 572
spec 10918 17 1772
mp 11031 11032 10681
intro 11033
mp 10920 11030 11034
mp 10802 10915 11035
mp 10757 10796 11036
= 572 569
= 10575 1
imp 11039 10771
spec 110 572 1772
spec 11040 569 11041
= 1 10556
refl 569
law 11044
subst 11043 569 364 1772 11045
subst 11039 364 569 11046 1772
mp 11038 11042 11047
mp 10753 11037 11048
mp 10747 10748 11049
intro 11050
imp 204 89
spec 559 1 1772
spec 558 5 11053
mp 11052 11054 1772
mp 186 11051 11055
intro 11056
dne 11057
intro 11058
intro 11059
intro 11060
gen 11061
gen 11062
gen 11063
gen 11064
gen 11065
gen 11066
mp 582 10741 11067
intro 11068
imp 2600 89
spec 210 1 1772
spec 209 5 11071
imp 272 264
spec 206 5 1772
spec 11073 1 11074
mp 200 11075 1772
mp 204 11072 11076
imp 907 121
spec 110 5 1772
spec 11078 1 11079
subst 2600 1 5 1772 2620
mp 104 11080 11081
mp 108 1772 11082
intro 11083
mp 11070 11077 11084
intro 11085
gen 11086
gen 11087
mp 560 11069 11088
intro 11089
+ 5 317
= 11091 127
spec 10048 317 1772
* 5 428
+ 17 11094
= 11095 1
spec 1822 317 1823
subst 11096 318 127 10522 11097
mp 11092 11093 11098
intro 11099
mp 10050 1772 11100
intro 11101
gen 11102
mp 321 10517 11103
intro 11104
dne 11105
intro 11106
gen 11107
gen 11108
gen 11109
gen 11110
mp 557 11090 11111
intro 11112
s 8010
* 11114 1
* 1138 17
s 11116
= 11115 11117
imp 11118 89
all 11119
imp 11120 89
imp 925 11121
all 11122
imp 11123 89
all 11124
imp 204 368
imp 229 11126
all 11127
* 6 512
s 11129
* 11130 1
* 3776 17
s 11132
= 11131 11133
imp 11134 89
all 11135
imp 11136 89
imp 423 11137
all 11138
imp 11139 89
all 11140
imp 11141 89
imp 11128 11142
imp 359 11143
spec 442 17 1772
spec 11144 5 11145
mp 493 11146 1772
mp 500 11147 1772
+ 1143 112
= 5 11149
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
imp 10396 11154
imp 11155 89
imp 699 9557
imp 683 11157
all 11158
all 11159
imp 11160 89
imp 11156 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
s 10519
* 427 364
+ 11168 17
* 11167 11169
+ 364 11170
= 11171 462
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 460 11176
imp 11177 89
* 766 112
s 11179
* 765 519
+ 11181 127
* 11180 11182
+ 519 11183
= 11184 521
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 518 11189
imp 11190 89
imp 528 11191
imp 511 11192
all 11193
all 11194
imp 11195 89
imp 11178 11196
imp 11197 89
s 308
* 302 127
+ 11200 5
* 11199 11201
+ 127 11202
spec 11164 11203 1772
= 25 427
imp 11205 89
all 11206
imp 11207 89
imp 121 4009
spec 175 5 1772
spec 11209 302 11210
= 128 427
imp 11212 89
all 11213
imp 11214 89
= 25 127
imp 11216 89
all 11217
imp 11218 89
imp 9351 121
imp 7924 11220
= 128 17
imp 11222 89
all 11223
imp 11224 89
imp 108 635
imp 11225 11226
all 11227
spec 125 5 1772
spec 11228 112 11229
spec 11221 302 11230
mp 11219 11231 1772
+ 3654 1
= 11233 427
imp 11234 89
all 11235
imp 11236 89
= 128 3654
imp 11238 89
all 11239
imp 11240 89
= 3028 1107
imp 11242 89
all 11243
imp 11244 89
+ 1107 1
= 11246 5
imp 11247 89
all 11248
imp 11249 89
imp 11250 9351
imp 11245 11251
= 3040 17
imp 11253 89
all 11254
imp 11255 89
imp 108 7932
imp 11256 11257
all 11258
spec 125 112 1772
spec 11259 3631 11260
spec 11252 302 11261
= 112 3631
imp 4836 9351
spec 110 112 1772
spec 11264 3631 11265
= 1 3654
spec 56 112 1772
refl 3631
law 11269
subst 11267 3631 112 11268 11270
mp 11263 11266 11271
mp 11241 11262 11272
= 11246 568
imp 11274 89
all 11275
imp 11276 89
imp 9351 11277
imp 7886 11278
= 216 563
imp 11280 89
all 11281
imp 11282 89
+ 3669 1
= 11284 1391
imp 11285 89
all 11286
imp 11287 89
imp 108 11288
imp 11283 11289
all 11290
= 11284 148
imp 11292 89
all 11293
imp 11294 89
imp 108 11295
imp 493 11296
all 11297
all 11298
spec 157 51 1772
spec 11299 168 11300
spec 11291 112 11301
spec 11279 112 11302
spec 220 17 1772
mp 7882 11303 11304
mp 5625 11305 5627
mp 11237 11273 11306
mp 11215 11232 11307
mp 11208 11211 11308
mp 460 1772 11309
* 1 11201
+ 11311 127
* 11312 303
+ 11313 5
= 11203 11314
spec 11173 11312 1772
s 470
* 11317 11169
+ 364 11318
* 1 11169
+ 11320 364
* 11321 428
+ 11322 17
= 11319 11323
s 10397
* 1137 512
+ 11326 5
* 11325 11327
+ 512 11328
* 1 11327
+ 11330 512
* 11331 1138
+ 11332 5
= 11329 11333
all 11334
s 10416
* 765 17
+ 11337 5
* 11336 11338
+ 17 11339
* 1 11338
+ 11341 17
* 11342 766
+ 11343 5
= 11340 11344
all 11345
all 11346
spec 455 302 1772
spec 11347 127 11348
spec 11335 5 11349
spec 11324 1 11350
mp 11315 11316 11351
intro 11352
mp 11175 11310 11353
intro 11354
mp 11178 1772 11355
= 10459 11183
imp 11357 89
all 11358
imp 11359 89
* 4349 1
= 11361 5
imp 11362 89
all 11363
imp 11364 89
+ 690 5
= 11366 4386
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 4385 11371
imp 11372 89
imp 11365 11373
imp 4393 11374
+ 11326 112
* 11117 11376
= 169 4395
imp 11378 89
all 11379
imp 11380 89
+ 4400 17
= 723 11382
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 11381 11387
imp 11388 89
* 4395 1
= 11390 5
imp 11391 89
all 11392
imp 11393 89
+ 723 5
= 11395 11382
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 11381 11400
imp 11401 89
imp 11394 11402
imp 11389 11403
all 11404
= 169 802
imp 11406 89
all 11407
imp 11408 89
+ 808 17
= 807 11410
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 11409 11415
imp 11416 89
* 802 1
= 11418 5
imp 11419 89
all 11420
imp 11421 89
+ 807 5
= 11423 11410
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 11409 11428
imp 11429 89
imp 11422 11430
imp 11417 11431
all 11432
all 11433
= 784 462
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 460 11439
imp 11440 89
+ 784 5
= 11442 462
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 460 11447
imp 11448 89
imp 474 11449
imp 11441 11450
all 11451
all 11452
all 11453
spec 488 512 1772
spec 11454 364 11455
spec 11434 5 11456
spec 11405 1 11457
spec 11375 11377 11458
mp 528 11459 1772
= 10459 11180
imp 11461 89
all 11462
imp 11463 89
* 5604 127
s 11465
= 11361 11466
imp 11467 89
all 11468
imp 11469 89
* 11466 5
= 11361 11471
imp 11472 89
all 11473
imp 11474 89
imp 11470 11475
= 11390 17
imp 11477 89
all 11478
imp 11479 89
= 11390 69
imp 11481 89
all 11482
imp 11483 89
imp 11480 11484
all 11485
spec 249 11114 1772
spec 11486 11117 11487
spec 11476 11376 11488
* 6 519
s 11490
* 11491 1
= 11492 11466
imp 11493 89
all 11494
imp 11495 89
imp 7449 11496
spec 11497 5 1772
mp 511 11498 1772
mp 11464 11489 11499
mp 11360 11460 11500
intro 11501
intro 11502
gen 11503
gen 11504
mp 11195 11356 11505
intro 11506
mp 11198 11204 11507
intro 11508
mp 11166 1772 11509
intro 11510
gen 11511
mp 11125 11148 11512
intro 11513
dne 11514
intro 11515
intro 11516
intro 11517
gen 11518
gen 11519
gen 11520
gen 11521
mp 552 11113 11522
intro 11523
mp 460 1772 1772
intro 11525
intro 11526
mp 468 1772 11527
intro 11528
dne 11529
mp 460 1772 11530
mp 466 1772 1772
intro 11532
intro 11533
mp 468 1772 11534
intro 11535
dne 11536
+ 512 17
= 11538 11149
imp 11539 89
all 11540
imp 11541 89
= 10397 17
imp 11543 89
all 11544
+ 519 112
+ 771 127
= 11546 11547
imp 11548 89
all 11549
imp 11550 89
* 8 1138
+ 11552 112
= 11538 11553
spec 11549 8 1772
* 18 766
+ 11556 127
= 3051 11557
* 5 1138
+ 11559 112
= 1 519
refl 512
law 11562
subst 11561 512 11560 1772 11563
* 17 766
+ 11565 127
+ 11566 1
= 11567 11557
* 766 5
= 1 11569
refl 10397
law 11571
subst 11570 10397 17 1772 11572
subst 985 17 10397 11573 4847
+ 11566 11569
= 11575 1
* 127 364
* 1 11577
* 5 11577
+ 4837 112
+ 11579 11580
+ 5 11581
+ 2699 11582
+ 11578 11583
+ 1 11584
= 1 11557
= 11557 1
+ 11579 4837
+ 5 11588
+ 2699 11589
+ 11578 11590
+ 1 11591
+ 11592 112
* 364 512
* 5 11594
* 17 11594
+ 11596 4838
+ 17 11597
+ 1268 11598
+ 11595 11599
+ 5 11600
+ 11601 127
= 11602 1
+ 11591 112
+ 1 11604
+ 11600 127
+ 5 11606
= 11607 8
= 11606 1
+ 11590 112
+ 11578 11610
+ 11599 127
+ 11595 11612
+ 11595 1
= 11613 11614
= 11612 1
+ 11589 112
+ 2699 11617
+ 11598 127
+ 1268 11619
+ 1268 1
= 11620 11621
= 11619 1
+ 11588 112
+ 5 11624
+ 11597 127
+ 17 11626
= 11627 25
+ 11597 1
+ 4838 1
+ 11596 11630
= 11629 11631
* 512 519
* 112 11633
+ 11634 5
+ 11635 1
+ 11634 8
= 11636 11637
all 11638
spec 23 11579 1772
spec 11639 4837 11640
spec 11632 112 11641
refl 11625
law 11643
subst 11628 11624 11581 11642 11644
+ 11598 1
+ 17 11629
= 11646 11647
= 159 1831
all 11649
spec 23 5 1772
spec 11650 11588 11651
spec 11648 112 11652
subst 11623 11625 11582 11645 11653
refl 11618
law 11655
subst 11622 11617 11582 11654 11656
+ 11599 1
+ 1268 11646
= 11658 11659
+ 8521 5
+ 11661 1
+ 8521 8
= 11662 11663
all 11664
spec 23 2699 1772
spec 11665 11589 11666
spec 11660 112 11667
subst 11616 11618 11583 11657 11668
refl 11611
law 11670
subst 11615 11610 11583 11669 11671
+ 11600 1
+ 11595 11658
= 11673 11674
* 17 11633
+ 11676 5
+ 11677 1
+ 11676 8
= 11678 11679
all 11680
spec 23 11578 1772
spec 11681 11590 11682
spec 11675 112 11683
subst 11609 11611 11584 11672 11684
refl 11605
law 11686
subst 11608 11604 11584 11685 11687
+ 11601 1
+ 5 11673
= 11689 11690
spec 22 11591 1918
spec 11691 112 11692
subst 11603 11605 11585 11688 11693
= 11557 8051
= 11556 1
+ 11577 364
+ 51 11697
* 13 11698
+ 5 17
+ 11594 512
+ 51 11701
* 11700 11702
= 11703 1
+ 11578 2699
+ 1 11705
+ 11706 11589
+ 11595 1268
+ 5 11708
+ 11709 11598
= 11710 1
+ 11705 11589
+ 1 11712
+ 11708 11598
+ 5 11714
= 11715 8
+ 11708 1
+ 11595 11621
= 11717 11718
spec 11681 2699 11682
spec 11719 11589 11720
refl 11713
law 11722
subst 11716 11712 11591 11721 11723
+ 11709 1
+ 5 11717
= 11725 11726
spec 22 11705 1918
spec 11727 11589 11728
subst 11711 11713 11592 11724 11729
* 1 11698
* 5 11698
+ 11731 11732
* 5 11702
* 17 11702
+ 11734 11735
= 11736 1
+ 11706 11732
+ 11709 11735
= 11739 11725
= 11735 1
* 5 11697
+ 1839 11742
* 17 11701
+ 1842 11744
= 11745 1
+ 5 11742
+ 17 11744
= 11748 25
+ 11594 1
* 17 11750
+ 11596 70
= 11751 11752
spec 1871 11577 1872
spec 11753 364 11754
refl 11747
law 11756
subst 11749 11742 11588 11755 11757
+ 1 11744
= 11745 11759
refl 11743
law 11761
subst 11760 1839 5 1881 11762
subst 11746 11747 11589 11758 11763
spec 1888 11697 1889
subst 11741 11743 11589 11764 11765
refl 11738
law 11767
subst 11740 11732 11589 11766 11768
+ 1 11735
= 11736 11770
= 11734 1
* 1 11697
+ 52 11773
* 5 11701
+ 1839 11775
= 11776 1
+ 1 11773
+ 5 11775
= 11779 8
* 5 11750
+ 11595 59
= 11781 11782
spec 74 1 1772
spec 73 11577 11784
spec 11783 364 11785
refl 11778
law 11787
subst 11780 11773 11705 11786 11788
+ 1 11775
= 11776 11790
spec 53 1 1772
refl 11774
law 11793
subst 11791 52 1 11792 11794
subst 11777 11778 11706 11789 11795
* 5 216
+ 1839 59
= 11797 11798
spec 73 51 11784
spec 11799 11697 11800
subst 11772 11774 11706 11796 11801
refl 11733
law 11803
subst 11771 11731 11706 11802 11804
subst 11737 11738 11707 11769 11805
* 11700 1
+ 59 70
= 11807 11808
spec 79 5 9177
spec 11809 11698 11810
subst 11704 11733 11707 11806 11811
subst 11704 11707 11592 11730 11812
* 13 1138
* 11700 766
= 11815 11807
= 766 1
+ 11697 51
+ 11701 51
= 11819 1
+ 51 364
+ 11577 11821
+ 11594 216
+ 51 11750
= 11823 11824
+ 11633 8
+ 11633 1
+ 5 11827
= 11826 11828
all 11829
spec 34 11577 1772
spec 11830 51 11831
spec 11825 364 11832
+ 11577 3094
+ 512 51
+ 11594 11835
= 11836 11750
+ 1 512
= 3040 11838
spec 15 364 1772
spec 11839 51 11840
refl 11834
law 11842
subst 11837 3094 11821 11841 11843
+ 11701 1
+ 11594 3040
= 11845 11846
+ 11633 5
+ 11848 1
= 11849 11826
all 11850
spec 23 11577 1772
spec 11851 364 11852
spec 11847 51 11853
subst 11820 11834 11822 11844 11854
subst 11820 11822 11698 11833 11855
s 11697
= 1 11819
+ 11697 0
s 11859
+ 11701 0
s 11861
= 11862 193
add0 11697
law 11864
refl 11860
law 11866
subst 11863 11859 11697 11865 11867
addS 11697 0
law 11869
subst 11820 11860 11857 11868 11870
refl 11818
law 11872
subst 11858 11818 11857 11871 11873
= 766 193
= 765 1
* 3080 364
* 11821 512
= 11878 1
+ 364 11577
spec 11839 11577 11840
+ 1107 11577
+ 735 11594
+ 1 11594
= 11883 11884
spec 56 364 1772
refl 11882
law 11887
subst 11885 1107 364 11886 11888
* 11821 1
+ 55 5794
= 11890 11891
spec 1950 127 1951
spec 11892 364 11893
subst 11879 11882 11880 11889 11894
subst 11879 11880 11697 11881 11895
= 765 2784
= 563 1
= 1 3094
= 3094 1
+ 127 0
s 11901
= 2531 193
add0 127
law 11904
refl 11902
law 11906
subst 11903 11901 127 11905 11907
addS 127 0
law 11909
subst 11900 11902 561 11908 11910
refl 3092
law 11912
subst 11899 3092 561 11911 11913
subst 11898 3092 3080 3097 11914
refl 1137
law 11916
subst 11897 561 3080 11915 11917
subst 11876 11877 11697 11896 11918
refl 1138
law 11920
subst 11875 1137 11697 11919 11921
subst 11817 11857 11818 11874 11922
subst 11817 11818 11698 11856 11923
refl 11814
law 11925
subst 11816 1138 11698 11924 11926
= 11556 771
spec 1822 1 1823
refl 11552
law 11930
subst 11928 8 13 11929 11931
subst 11696 11814 11699 11927 11932
subst 11696 11699 11592 11813 11933
refl 11553
law 11935
subst 11695 11552 11592 11934 11936
subst 11587 11593 11585 11694 11937
subst 11586 11553 11585 11938 11936
+ 11582 11706
+ 4838 127
+ 11596 11941
+ 17 11942
+ 11943 11709
= 11944 1
+ 2699 11581
+ 11578 11946
+ 1 11947
+ 5 11948
+ 1268 11942
+ 11595 11950
+ 5 11951
+ 17 11952
= 11953 1
+ 5 11947
+ 1 11955
+ 17 11951
+ 5 11957
= 11958 8
= 11957 1
+ 5 11946
+ 11578 11961
+ 17 11950
+ 11595 11963
= 11964 11614
+ 17 11621
+ 1268 25
= 11966 11967
spec 1834 2699 1835
spec 11968 11581 11969
refl 11962
law 11971
subst 11965 11961 11583 11970 11972
+ 17 11614
+ 11595 25
= 11974 11975
spec 1834 11578 1835
spec 11976 11946 11977
subst 11960 11962 11584 11973 11978
refl 11956
law 11980
subst 11959 11955 11584 11979 11981
spec 1834 1 1835
spec 32 11947 11983
subst 11954 11956 11585 11982 11984
+ 11581 11706
+ 5 11986
+ 11942 11709
+ 17 11988
= 11989 25
= 11988 1
+ 2699 11580
+ 11578 11992
+ 1 11993
+ 11579 11994
+ 1268 11941
+ 11595 11996
+ 5 11997
+ 11596 11998
= 11999 1
+ 11579 11993
+ 1 12001
+ 11596 11997
+ 5 12003
= 12004 8
= 12003 1
+ 11579 11992
+ 11578 12007
+ 11596 11996
+ 11595 12009
= 12010 11614
+ 11596 11621
+ 11596 1
+ 1268 12013
= 12012 12014
+ 11634 1
+ 5 12016
= 11637 12017
all 12018
spec 34 11579 1772
spec 12019 2699 12020
spec 12015 11580 12021
refl 12008
law 12023
subst 12011 12007 11946 12022 12024
+ 11596 11614
+ 11595 12013
= 12026 12027
spec 12019 11578 12020
spec 12028 11992 12029
subst 12006 12008 11947 12025 12030
refl 12002
law 12032
subst 12005 12001 11947 12031 12033
+ 11596 8
+ 5 12013
= 12035 12036
spec 12019 1 12020
spec 12037 11993 12038
subst 12000 12002 11948 12034 12039
+ 11580 11706
+ 11579 12041
+ 11941 11709
+ 11596 12043
= 12044 12013
= 12043 1
+ 2699 112
+ 11578 12047
+ 1 12048
+ 4837 12049
+ 1268 127
+ 11595 12051
+ 5 12052
+ 4838 12053
= 12054 1
+ 4837 12048
+ 1 12056
+ 4838 12052
+ 5 12058
= 12059 8
= 12058 1
+ 4837 12047
+ 11578 12062
+ 4838 12051
+ 11595 12064
= 12065 11614
+ 4838 11621
+ 1268 11630
= 12067 12068
* 112 519
+ 12070 8
+ 12070 1
+ 5 12072
= 12071 12073
all 12074
spec 34 4837 1772
spec 12075 2699 12076
spec 12069 112 12077
refl 12063
law 12079
subst 12066 12062 11992 12078 12080
+ 4838 11614
+ 11595 11630
= 12082 12083
spec 12075 11578 12076
spec 12084 12047 12085
subst 12061 12063 11993 12081 12086
refl 12057
law 12088
subst 12060 12056 11993 12087 12089
+ 4838 8
+ 5 11630
= 12091 12092
spec 12075 1 12076
spec 12093 12048 12094
subst 12055 12057 11994 12090 12095
+ 112 11706
+ 4837 12097
+ 127 11709
+ 4838 12099
= 12100 11630
= 12099 1
+ 112 11705
+ 1 12103
+ 127 11708
+ 5 12105
= 12106 8
= 12105 1
+ 112 2699
+ 11578 12109
+ 127 1268
+ 11595 12111
= 12112 11614
= 128 8051
spec 15 112 1772
spec 12114 2699 12115
refl 12110
law 12117
subst 12113 12109 12047 12116 12118
+ 127 11614
+ 11595 128
= 12120 12121
+ 364 8
+ 5 3028
= 12123 12124
all 12125
spec 34 112 1772
spec 12126 11578 12127
spec 12122 2699 12128
subst 12108 12110 12048 12119 12129
refl 12104
law 12131
subst 12107 12103 12048 12130 12132
spec 12126 1 12127
spec 3087 11705 12134
subst 12102 12104 12049 12133 12135
refl 12098
law 12137
subst 12101 12097 12049 12136 12138
+ 11941 1
+ 4838 128
= 12140 12141
+ 12070 5
+ 12143 1
= 12144 12071
all 12145
spec 23 4837 1772
spec 12146 112 12147
spec 12142 11706 12148
subst 12046 12098 12050 12139 12149
subst 12046 12050 11994 12096 12150
refl 12042
law 12152
subst 12045 12041 11994 12151 12153
+ 11942 1
+ 11596 12140
= 12155 12156
spec 11639 11580 11640
spec 12157 11706 12158
subst 11991 12042 11995 12154 12159
subst 11991 11995 11948 12040 12160
refl 11987
law 12162
subst 11990 11986 11948 12161 12163
+ 11943 1
+ 17 12155
= 12165 12166
spec 11650 11581 11651
spec 12167 11706 12168
subst 11945 11987 11949 12164 12169
subst 11945 11949 11585 11985 12170
+ 11582 10397
+ 11943 11569
= 12173 12165
= 11569 1
* 11698 1
* 11702 5
= 12177 1
* 11697 1
+ 55 12179
* 11701 5
+ 1249 12181
= 12182 1
+ 1 12179
+ 5 12181
= 12185 8
= 12181 1
* 11577 1
+ 12188 5794
* 11594 5
+ 12190 7473
= 12191 1
+ 11578 5794
+ 11595 7473
= 12194 11614
* 512 1
= 12196 2784
spec 66 364 1772
spec 12197 1 12198
refl 12193
law 12200
subst 12195 5794 2699 12199 12201
+ 1 7473
= 12191 12203
= 12190 1
* 127 2699
* 364 1268
= 12207 1
* 2953 364
* 4837 1
* 5 5794
= 12210 12211
spec 85 127 2949
spec 12212 364 12213
* 2932 364
* 2964 512
= 12216 2784
= 5794 2699
spec 66 127 1772
spec 12218 1 12219
refl 12215
law 12221
subst 12217 2932 2953 12220 12222
= 1 12216
* 7473 1
* 512 59
= 12225 12226
all 12227
spec 86 127 1772
spec 12228 1 12229
spec 2967 364 12230
subst 12224 12215 12206 12231 12222
subst 12208 12215 12209 12223 12232
subst 12208 12209 11578 12214 12233
* 127 5794
* 364 7473
= 12236 5794
refl 12235
law 12238
subst 12237 5794 2699 12199 12239
* 11594 1
* 364 12196
= 12241 12242
spec 12228 364 12229
spec 12243 1 12244
subst 12205 12235 12206 12240 12245
subst 12205 12206 11578 12234 12246
refl 12189
law 12248
subst 12204 12188 11578 12247 12249
subst 12192 12193 11705 12202 12250
* 11701 1
+ 12241 12196
= 12252 12253
* 11848 1
* 11633 1
+ 12256 59
= 12255 12257
all 12258
spec 80 11577 1772
spec 12259 364 12260
spec 12254 1 12261
subst 12187 12189 11705 12251 12262
refl 12184
law 12264
subst 12186 12179 11705 12263 12265
+ 1 12181
= 12182 12267
refl 12180
law 12269
subst 12268 55 1 1935 12270
subst 12183 12184 11706 12266 12271
* 11702 1
+ 55 12252
= 12273 12274
spec 1950 11697 1951
spec 12275 1 12276
subst 12178 12180 11706 12272 12277
= 11569 64
subst 12279 1138 11698 11924 11572
subst 12175 12176 11706 12278 12280
refl 12172
law 12282
subst 12174 10397 11706 12281 12283
+ 1 11569
= 11575 12285
= 11566 1
= 11566 8051
= 11565 1
= 11565 70
refl 11559
law 12291
subst 12290 1138 11698 11924 12292
subst 12289 11732 11589 11766 12293
refl 11560
law 12295
subst 12288 11559 11589 12294 12296
subst 12287 11617 11582 11654 12297
+ 11560 10397
refl 12299
law 12300
subst 12286 11560 11582 12298 12301
subst 11576 12172 11940 12284 12302
subst 11576 11940 11585 12171 12303
subst 11576 11585 11553 11939 12304
subst 11568 10397 17 11574 12305
subst 11558 11560 512 11564 12306
mp 11554 11555 12307
intro 12308
mp 11551 1772 12309
intro 12310
gen 12311
mp 11545 1772 12312
intro 12313
dne 12314
mp 11542 1772 12315
intro 12316
gen 12317
mp 465 11537 12318
intro 12319
dne 12320
mp 479 11531 12321
intro 12322
intro 12323
intro 12324
gen 12325
gen 12326
gen 12327
gen 12328
gen 12329
mp 489 11524 12330
intro 12331
* 666 891
+ 112 12333
= 12334 1
* 5 112
* 1 12336
* 17 112
* 1 12338
* 112 112
* 17 12340
* 1 12341
+ 17 12338
+ 5 12343
+ 12342 12344
+ 12339 12345
+ 12337 12346
+ 64 12347
* 5 891
+ 12349 112
* 12350 561
+ 12351 17
= 1 12352
= 12352 1
+ 12342 12343
+ 12339 12355
+ 12337 12356
+ 64 12357
+ 12358 5
* 5 3492
* 112 127
* 5 12361
* 127 127
* 112 12363
* 5 12364
+ 112 12361
+ 12365 12366
+ 12362 12367
+ 12360 12368
+ 1812 12369
+ 12370 17
= 12371 1
+ 12357 5
+ 64 12373
+ 12369 17
+ 1812 12375
= 12376 1820
= 12375 1
+ 12356 5
+ 12337 12379
+ 12368 17
+ 12360 12381
+ 12360 1
= 12382 12383
= 12381 1
+ 12355 5
+ 12339 12386
+ 12367 17
+ 12362 12388
+ 12362 1
= 12389 12390
= 12388 1
+ 12343 5
+ 12342 12393
+ 12366 17
+ 12365 12395
+ 12365 1
= 12396 12397
= 12395 1
+ 5 12338
+ 17 12400
+ 112 25
+ 17 113
= 12402 12403
spec 3088 5 3089
spec 12404 12338 12405
+ 12338 5
+ 17 12407
+ 12361 17
+ 112 12409
= 12410 113
+ 12361 1
+ 1 12361
= 12412 12413
spec 15 12338 1772
spec 12414 5 12415
refl 12408
law 12417
subst 12411 12407 12400 12416 12418
+ 12366 1
+ 112 12412
= 12420 12421
spec 3107 12338 3108
spec 12422 5 12423
subst 12399 12408 12401 12419 12424
subst 12399 12401 12344 12406 12425
refl 12394
law 12427
subst 12398 12393 12344 12426 12428
+ 12367 1
+ 12365 12420
= 12430 12431
* 364 364
* 127 12433
* 17 12434
+ 12435 5
+ 12436 1
+ 12435 8
= 12437 12438
all 12439
spec 23 12342 1772
spec 12440 12343 12441
spec 12432 5 12442
subst 12392 12394 12345 12429 12443
refl 12387
law 12445
subst 12391 12386 12345 12444 12446
+ 12368 1
+ 12362 12430
= 12448 12449
* 17 11577
+ 12451 5
+ 12452 1
+ 12451 8
= 12453 12454
all 12455
spec 23 12339 1772
spec 12456 12355 12457
spec 12450 5 12458
subst 12385 12387 12346 12447 12459
refl 12380
law 12461
subst 12384 12379 12346 12460 12462
+ 12369 1
+ 12360 12448
= 12464 12465
* 17 1511
+ 12467 5
+ 12468 1
+ 12467 8
= 12469 12470
all 12471
spec 23 12337 1772
spec 12472 12356 12473
spec 12466 5 12474
subst 12378 12380 12347 12463 12475
refl 12374
law 12477
subst 12377 12373 12347 12476 12478
+ 12370 1
+ 1812 12464
= 12480 12481
+ 12407 1
+ 12338 8
= 12483 12484
all 12485
spec 23 64 1772
spec 12486 12357 12487
spec 12482 5 12488
subst 12372 12374 12348 12479 12489
= 12352 42
= 12351 1
+ 12339 17
+ 64 12493
* 12494 3022
+ 12362 112
+ 1812 12496
* 12497 3080
= 12498 1
+ 64 12337
+ 12500 12356
+ 1812 12360
+ 12502 1
+ 1812 12383
= 12503 12504
spec 12486 12337 12487
spec 12505 12356 12506
* 64 3022
* 12493 3022
+ 12508 12509
* 1812 3080
* 12496 3080
+ 12511 12512
= 12513 1
+ 12500 12509
+ 12502 12512
= 12516 12503
= 12512 1
+ 12339 12342
+ 12519 12343
+ 12362 12365
+ 12521 1
+ 12362 12397
= 12522 12523
spec 12456 12342 12457
spec 12524 12343 12525
* 12339 3022
* 17 3022
+ 12527 12528
* 12362 3080
* 112 3080
+ 12530 12531
= 12532 1
+ 12519 12528
+ 12521 12531
= 12535 12522
= 12531 1
+ 1842 12338
* 112 51
+ 12539 12361
= 12540 12413
spec 53 17 1772
refl 12538
law 12543
subst 12541 1842 17 12542 12544
* 112 216
+ 12539 238
= 12546 12547
* 127 8
+ 900 2932
= 12549 12550
all 12551
spec 74 17 1772
spec 12552 51 12553
spec 12548 112 12554
subst 12537 12538 12343 12545 12555
refl 12534
law 12557
subst 12536 12528 12343 12556 12558
+ 1 12531
= 12532 12560
= 12530 1
* 12339 51
* 12339 112
+ 12563 12564
* 12362 51
* 12362 127
+ 12566 12567
= 12568 1
+ 12339 12564
+ 12362 12567
= 12571 12390
= 12567 1
* 12338 112
* 1 12574
* 12361 127
* 5 12576
= 12577 59
* 12361 1
* 112 2932
= 12579 12580
all 2963
spec 86 17 1772
spec 12582 112 12583
spec 12581 112 12584
refl 12575
law 12586
subst 12578 12574 12341 12585 12587
* 12362 1
* 5 12579
= 12589 12590
spec 85 12338 2949
spec 12591 112 12592
subst 12573 12575 12342 12588 12593
refl 12570
law 12595
subst 12572 12564 12342 12594 12596
+ 1 12567
= 12568 12598
spec 53 12339 1772
refl 12565
law 12601
subst 12599 12563 12339 12600 12602
subst 12569 12570 12519 12597 12603
* 12362 216
+ 12566 12589
= 12605 12606
* 12451 8
* 12451 5
* 12451 1
+ 12609 12610
= 12608 12611
all 12612
spec 74 12339 1772
spec 12613 51 12614
spec 12607 112 12615
subst 12562 12565 12519 12604 12616
refl 12529
law 12618
subst 12561 12527 12519 12617 12619
subst 12533 12534 12520 12559 12620
* 12496 1
+ 12589 238
= 12622 12623
* 12452 1
+ 12610 59
= 12625 12626
all 12627
spec 80 12339 1772
spec 12628 17 12629
spec 12624 3022 12630
subst 12518 12529 12520 12621 12631
subst 12518 12520 12356 12526 12632
refl 12515
law 12634
subst 12517 12509 12356 12633 12635
+ 1 12512
= 12513 12637
= 12511 1
* 64 51
* 64 112
+ 12640 12641
* 1812 51
* 1812 127
+ 12643 12644
= 12645 1
+ 64 12641
+ 1812 12644
= 12648 1820
* 1812 1
* 5 70
= 12650 12651
spec 85 5 2949
spec 12652 112 12653
refl 12647
law 12655
subst 12649 12641 12337 12654 12656
+ 1 12644
= 12645 12658
spec 53 64 1772
refl 12642
law 12661
subst 12659 12640 64 12660 12662
subst 12646 12647 12500 12657 12663
* 1812 216
+ 12643 12650
= 12665 12666
* 12338 8
* 12338 5
* 12338 1
+ 12669 12670
= 12668 12671
all 12672
spec 74 64 1772
spec 12673 51 12674
spec 12667 112 12675
subst 12639 12642 12500 12664 12676
refl 12510
law 12678
subst 12638 12508 12500 12677 12679
subst 12514 12515 12501 12636 12680
* 12497 1
+ 12650 12622
= 12682 12683
* 12407 1
+ 12670 59
= 12685 12686
all 12687
spec 80 64 1772
spec 12688 12493 12689
spec 12684 3022 12690
subst 12499 12510 12501 12681 12691
subst 12499 12501 12358 12507 12692
* 12494 283
* 12497 561
= 12695 12682
= 561 1
spec 12114 51 12115
= 1 3092
= 3092 1
= 11902 193
add0 112
law 12702
refl 3059
law 12704
subst 12701 2657 112 12703 12705
addS 112 0
law 12707
subst 12700 3059 283 12706 12708
refl 3055
law 12710
subst 12699 3055 283 12709 12711
subst 12697 3055 3022 12698 12712
refl 12694
law 12714
subst 12696 283 3022 12713 12715
* 1 561
= 12351 12717
= 12350 1
+ 64 12339
+ 12720 17
+ 1812 12362
+ 12722 1
+ 1812 12390
= 12723 12724
spec 12486 12339 12487
spec 12725 17 12726
= 12350 3051
= 12349 1
* 1 12400
* 5 25
+ 1812 59
= 12731 12732
spec 73 5 11784
spec 12733 12338 12734
= 12349 59
= 891 1
= 891 42
spec 2954 17 2955
refl 445
law 12740
subst 12738 348 12338 12739 12741
subst 12737 12407 12400 12416 12742
refl 448
law 12744
subst 12736 445 12400 12743 12745
subst 12729 12730 12720 12735 12746
refl 449
law 12748
subst 12728 448 12720 12747 12749
subst 12719 12721 12494 12727 12750
refl 450
law 12752
subst 12718 449 12494 12751 12753
subst 12492 12694 12495 12716 12754
subst 12492 12495 12358 12693 12755
refl 451
law 12757
subst 12491 450 12358 12756 12758
subst 12354 12359 12348 12490 12759
subst 12353 451 12348 12760 12758
+ 12342 12400
+ 12339 12762
+ 12337 12763
+ 64 12764
+ 17 12765
+ 17 12361
+ 12365 12767
+ 12362 12768
+ 12360 12769
+ 1812 12770
+ 112 12771
= 12772 1
+ 17 12764
+ 64 12774
+ 112 12770
+ 1812 12776
= 12777 1820
= 12776 1
+ 17 12763
+ 12337 12780
+ 112 12769
+ 12360 12782
= 12783 12383
= 12782 1
+ 17 12762
+ 12339 12786
+ 112 12768
+ 12362 12788
= 12789 12390
= 12788 1
+ 12342 12401
+ 112 12767
+ 12365 12793
= 12794 12397
refl 12792
law 12796
subst 12795 12401 12344 12406 12797
+ 112 12397
+ 12365 113
= 12799 12800
spec 3088 12342 3089
spec 12801 12400 12802
subst 12791 12792 12345 12798 12803
refl 12787
law 12805
subst 12790 12786 12345 12804 12806
+ 112 12390
+ 12362 113
= 12808 12809
spec 3088 12339 3089
spec 12810 12762 12811
subst 12785 12787 12346 12807 12812
refl 12781
law 12814
subst 12784 12780 12346 12813 12815
+ 112 12383
+ 12360 113
= 12817 12818
spec 3088 12337 3089
spec 12819 12763 12820
subst 12779 12781 12347 12816 12821
refl 12775
law 12823
subst 12778 12774 12347 12822 12824
+ 112 1820
+ 1812 113
= 12826 12827
spec 3088 64 3089
spec 12828 12764 12829
subst 12773 12775 12348 12825 12830
= 12334 113
= 12333 1
+ 1 1418
+ 51 12834
* 12835 12400
+ 5 2945
+ 51 12837
* 12838 12767
= 12839 1
+ 12337 12519
+ 64 12841
+ 12400 12842
+ 12360 12521
+ 1812 12844
+ 12767 12845
= 12846 1
+ 12342 12338
+ 12339 12848
+ 12337 12849
+ 64 12850
+ 5 12851
+ 12365 12361
+ 12362 12853
+ 12360 12854
+ 1812 12855
+ 17 12856
= 12857 1
+ 5 12850
+ 64 12859
+ 17 12855
+ 1812 12861
= 12862 1820
= 12861 1
+ 5 12849
+ 12337 12865
+ 17 12854
+ 12360 12867
= 12868 12383
= 12867 1
+ 5 12848
+ 12339 12871
+ 17 12853
+ 12362 12873
= 12874 12390
+ 17 12397
+ 12365 25
= 12876 12877
spec 1834 12342 1835
spec 12878 12338 12879
refl 12872
law 12881
subst 12875 12871 12762 12880 12882
+ 17 12390
+ 12362 25
= 12884 12885
spec 1834 12339 1835
spec 12886 12848 12887
subst 12870 12872 12763 12883 12888
refl 12866
law 12890
subst 12869 12865 12763 12889 12891
+ 17 12383
+ 12360 25
= 12893 12894
spec 1834 12337 1835
spec 12895 12849 12896
subst 12864 12866 12764 12892 12897
refl 12860
law 12899
subst 12863 12859 12764 12898 12900
spec 1830 12850 1836
subst 12858 12860 12765 12901 12902
+ 12338 12842
+ 5 12904
+ 12361 12845
+ 17 12906
= 12907 25
= 12906 1
+ 12338 12841
+ 64 12910
+ 12361 12844
+ 1812 12912
= 12913 1820
= 12912 1
+ 12338 12519
+ 12337 12916
+ 12361 12521
+ 12360 12918
= 12919 12383
= 12918 1
+ 12338 12342
+ 12339 12922
+ 12361 12365
+ 12362 12924
= 12925 12390
spec 12414 12342 12415
refl 12923
law 12928
subst 12926 12922 12848 12927 12929
+ 12361 12390
+ 12362 12412
= 12931 12932
+ 11577 8
+ 11577 1
+ 5 12935
= 12934 12936
all 12937
spec 34 12338 1772
spec 12938 12339 12939
spec 12933 12342 12940
subst 12921 12923 12849 12930 12941
refl 12917
law 12943
subst 12920 12916 12849 12942 12944
+ 12361 12383
+ 12360 12412
= 12946 12947
spec 12938 12337 12939
spec 12948 12519 12949
subst 12915 12917 12850 12945 12950
refl 12911
law 12952
subst 12914 12910 12850 12951 12953
+ 12361 1820
+ 1812 12412
= 12955 12956
spec 12938 64 12939
spec 12957 12841 12958
subst 12909 12911 12851 12954 12959
refl 12905
law 12961
subst 12908 12904 12851 12960 12962
+ 12767 1
+ 17 12412
= 12964 12965
spec 11650 12338 11651
spec 12966 12842 12967
subst 12847 12905 12852 12963 12968
subst 12847 12852 12765 12903 12969
* 51 12400
* 12834 12400
+ 12971 12972
* 51 12767
* 12837 12767
+ 12974 12975
= 12976 1
+ 12400 12972
+ 12767 12975
= 12979 12964
= 12975 1
+ 12337 12342
+ 12720 12982
+ 12360 12365
+ 12722 12984
= 12985 1
+ 12339 12982
+ 64 12987
+ 12362 12984
+ 1812 12989
= 12990 1820
+ 12362 12383
+ 12360 12390
= 12992 12993
+ 12451 1
+ 5 12995
= 12454 12996
all 12997
spec 34 12339 1772
spec 12998 12337 12999
spec 12994 12342 13000
refl 12988
law 13002
subst 12991 12987 12841 13001 13003
spec 12725 12982 12726
subst 12986 12988 12842 13004 13005
* 1418 12400
+ 12730 13007
* 5 12767
* 2945 12767
+ 13009 13010
= 13011 1
+ 12720 13007
+ 12722 13010
= 13014 12723
= 13010 1
* 1418 5
* 1418 12338
+ 13017 13018
* 2945 17
* 2945 12361
+ 13020 13021
= 13022 1
+ 12337 13018
+ 12360 13021
= 13025 12383
= 13021 1
* 112 12338
* 1 13028
* 127 12361
* 5 13030
= 13031 59
= 13030 1
* 348 112
* 890 127
= 13035 2953
refl 13034
law 13037
subst 13036 348 12338 12739 13038
= 1 13035
* 890 1
* 127 238
= 13041 13042
spec 2968 17 2969
spec 13043 112 13044
subst 13040 13034 13028 13045 13038
subst 13033 13034 12574 13039 13046
subst 13033 12574 12341 12585 13047
refl 13029
law 13049
subst 13032 13028 12341 13048 13050
spec 2948 12338 2950
subst 13027 13029 12342 13051 13052
refl 13024
law 13054
subst 13026 13018 12342 13053 13055
+ 1 13021
= 13022 13057
= 13020 1
* 1 148
* 5 146
= 13061 59
spec 2954 5 2955
refl 13060
law 13064
subst 13062 148 12336 13063 13065
spec 2948 5 2950
subst 13059 13060 12337 13066 13067
refl 13019
law 13069
subst 13058 13017 12337 13068 13070
subst 13023 13024 12982 13056 13071
* 2945 25
+ 13020 2946
= 13073 13074
* 17 364
* 13076 8
* 13076 5
* 13076 1
+ 13078 13079
= 13077 13080
all 13081
spec 74 1418 1772
spec 13082 5 13083
spec 13075 12338 13084
subst 13016 13019 12982 13072 13085
refl 13013
law 13087
subst 13015 13007 12982 13086 13088
+ 1 13010
= 13011 13090
refl 13008
law 13092
subst 13091 12730 12720 12735 13093
subst 13012 13013 12983 13089 13094
* 12837 1
+ 59 2946
= 13096 13097
spec 79 1418 9177
spec 13098 12400 13099
subst 12981 13008 12983 13095 13100
subst 12981 12983 12842 13006 13101
refl 12978
law 13103
subst 12980 12972 12842 13102 13104
+ 1 12975
= 12976 13106
= 12974 1
* 51 12338
+ 1249 13109
* 51 12361
+ 3669 13111
= 13112 1
+ 5 13109
+ 17 13111
= 13115 25
spec 56 12338 1772
refl 13114
law 13118
subst 13116 13109 12338 13117 13119
+ 1 13111
= 13112 13121
spec 56 5 1772
refl 13110
law 13124
subst 13122 1249 5 13123 13125
subst 13113 13114 12400 13120 13126
* 51 25
+ 3669 55
= 13128 13129
* 51 8
+ 1249 55
= 13131 13132
all 13133
spec 74 51 1772
spec 13134 5 13135
spec 13130 12338 13136
subst 13108 13110 12400 13127 13137
refl 12973
law 13139
subst 13107 12971 12400 13138 13140
subst 12977 12978 12843 13105 13141
* 12838 1
+ 55 13096
= 13143 13144
spec 1950 12834 1951
spec 13145 12400 13146
subst 12840 12973 12843 13142 13147
subst 12840 12843 12765 12970 13148
* 12835 445
* 12838 891
= 13151 13143
refl 13150
law 13153
subst 13152 445 12400 12743 13154
* 1 891
= 12333 13156
= 666 1
+ 12834 51
+ 12837 51
= 13160 1
+ 51 1418
+ 1 13162
spec 1901 1418 1903
+ 1418 51
+ 1 13165
+ 2945 51
+ 5 13167
= 13168 8
+ 2945 1
+ 1 2945
= 13170 13171
spec 15 1418 1772
spec 13172 51 13173
refl 13166
law 13175
subst 13169 13165 13162 13174 13176
+ 12837 1
+ 5 13170
= 13178 13179
spec 22 1418 1918
spec 13180 51 13181
subst 13161 13166 13163 13177 13182
subst 13161 13163 12835 13164 13183
s 12834
= 1 13160
+ 12834 0
s 13187
+ 12837 0
s 13189
= 13190 193
add0 12834
law 13192
refl 13188
law 13194
subst 13191 13187 12834 13193 13195
addS 12834 0
law 13197
subst 13161 13188 13185 13196 13198
refl 13159
law 13200
subst 13186 13159 13185 13199 13201
= 666 193
= 568 1
* 3022 1
* 3080 5
= 13206 1
+ 55 238
+ 1249 900
= 13209 1
+ 1 238
+ 5 900
= 13212 8
refl 13211
law 13214
subst 13213 238 1418 2956 13215
+ 1 900
= 13209 13217
refl 13208
law 13219
subst 13218 55 1 1935 13220
subst 13210 13211 12834 13216 13221
* 3080 1
+ 55 2932
= 13223 13224
spec 1950 112 1951
spec 13225 1 13226
subst 13207 13208 12834 13222 13227
= 568 64
refl 288
law 13230
subst 13229 283 3022 12713 13231
subst 13204 13205 12834 13228 13232
refl 444
law 13234
subst 13203 288 12834 13233 13235
subst 13158 13185 13159 13202 13236
subst 13158 13159 12835 13184 13237
refl 446
law 13239
subst 13157 444 12835 13238 13240
subst 12833 13150 12836 13155 13241
subst 12833 12836 12765 13149 13242
refl 447
law 13244
subst 12832 446 12765 13243 13245
subst 12335 12766 12348 12831 13246
subst 12335 12348 451 12761 13247
gen 13248
gen 13249
gen 13250
gen 13251
mp 456 12332 13252
intro 13253
imp 423 11121
all 13255
imp 13256 89
all 13257
imp 13258 89
imp 204 13259
all 13260
spec 13260 1 1772
spec 92 1 1772
mp 92 13262 13263
intro 13264
imp 287 11121
all 13266
imp 13267 89
all 13268
imp 13269 89
imp 379 13270
imp 13260 13271
all 13272
= 7 0
imp 13274 89
all 13275
imp 13276 89
imp 13277 434
all 13278
imp 13279 89
all 13280
imp 13281 89
imp 97 13282
ind 13260
s 7945
* 13285 1
* 303 0
s 13287
= 13286 13288
imp 13289 89
all 13290
imp 13291 89
imp 13277 13292
all 13293
spec 13280 0 1772
spec 181 1 1772
imp 97 186
imp 1267 13297
= 665 17
imp 13299 89
all 13300
imp 13301 89
imp 108 3761
imp 13302 13303
all 13304
spec 125 193 1772
spec 13305 0 13306
spec 13298 1 13307
mp 13277 13308 1772
mp 97 13309 7374
mp 180 13296 13310
intro 13311
dne 13312
intro 13313
gen 13314
mp 13294 13295 13315
intro 13316
intro 13317
mp 13283 13284 13318
spec 10356 5 10357
mp 102 13320 10359
mp 379 13321 1772
mp 204 1772 13322
= 7 561
imp 13324 89
all 13325
imp 13326 89
* 766 17
s 13328
= 11131 13329
imp 13330 89
all 13331
imp 13332 89
imp 13327 13333
all 13334
imp 13335 89
all 13336
imp 13337 89
* 384 5
= 13339 11325
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
= 113 112
imp 13346 89
all 13347
imp 13348 89
* 514 5
= 13350 11336
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 925 13357
imp 5625 13358
imp 9922 13359
imp 7877 13360
imp 7936 9969
imp 229 13362
all 13363
* 685 5
s 11361
= 13365 13366
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 379 13373
imp 10050 13374
imp 13364 13375
imp 9965 13376
all 13377
= 216 519
imp 13379 89
all 13380
imp 13381 89
= 59 690
imp 13383 89
all 13384
imp 13385 89
imp 363 13386
imp 229 13387
all 13388
* 1461 5
* 1172 1
s 13391
= 13390 13392
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 379 13399
imp 375 13400
imp 13389 13401
imp 13382 13402
all 13403
all 13404
spec 400 112 1772
spec 13405 17 13406
spec 13378 17 13407
spec 13361 5 13408
mp 359 13409 1772
mp 371 13410 1772
spec 92 17 1772
mp 13349 13411 13412
mp 972 13413 1772
= 7 563
imp 13415 89
all 13416
imp 13417 89
* 5604 17
s 13419
= 11492 13420
imp 13421 89
all 13422
imp 13423 89
imp 13418 13424
all 13425
imp 13426 89
all 13427
imp 13428 89
= 7 1318
imp 13430 89
all 13431
imp 13432 89
* 10172 1
* 8181 17
s 13435
= 13434 13436
imp 13437 89
all 13438
imp 13439 89
imp 13433 13440
all 13441
imp 13442 89
all 13443
imp 13444 89
* 127 13420
+ 13446 17
* 5604 13447
s 13448
= 11492 13449
imp 13450 89
all 13451
imp 13452 89
imp 13418 13453
all 13454
* 17 11325
+ 13456 1
spec 13443 13457 1772
* 1461 1
= 13459 5
imp 13460 89
all 13461
imp 13462 89
s 11569
* 11180 13464
* 112 13464
+ 13466 5
* 766 13467
s 13468
= 1 13449
* 5604 1
s 13471
* 127 13472
+ 13473 1
* 5604 13474
s 13475
* 11466 13472
= 13476 13477
* 8181 1
s 13479
* 5 13480
+ 13481 1
* 8181 13482
s 13483
* 8181 5
s 13485
* 13486 13480
= 13484 13487
all 13488
spec 411 766 1772
spec 13489 112 13490
spec 13478 5 13491
refl 13469
law 13493
subst 13470 13469 13465 13492 13494
= 1 127
imp 13496 89
* 11466 13420
= 11492 13498
imp 13499 89
all 13500
imp 13501 89
* 8181 364
s 13503
= 13459 13504
imp 13505 89
all 13506
imp 13507 89
* 13504 5
= 13459 13509
imp 13510 89
all 13511
imp 13512 89
imp 13508 13513
= 11418 17
imp 13515 89
all 13516
imp 13517 89
= 11418 69
imp 13519 89
all 13520
imp 13521 89
imp 13518 13522
all 13523
* 193 512
s 13525
spec 249 13526 1772
spec 13524 11180 13527
spec 13514 13464 13528
= 13434 13504
imp 13530 89
all 13531
imp 13532 89
imp 7449 13533
spec 13534 1 1772
spec 209 127 11071
spec 252 1 1772
spec 251 127 13537
mp 13418 13538 1772
mp 5565 13536 13539
mp 13497 13540 1772
mp 899 13535 13541
mp 11496 13529 13542
mp 13502 1772 13543
intro 13544
* 8181 112
s 13546
* 13504 13547
= 13434 13548
imp 13549 89
all 13550
imp 13551 89
subst 2600 1 127 1772 2620
* 1318 690
s 13554
* 13555 1
= 13556 5
imp 13557 89
all 13558
imp 13559 89
* 13464 11180
= 1 13498
* 11466 1
* 1 11466
= 13563 13564
spec 66 11180 1772
spec 13565 13464 13566
refl 13465
law 13568
subst 13562 13465 13561 13567 13569
* 4464 1
= 13571 13420
imp 13572 89
all 13573
imp 13574 89
= 13556 13547
imp 13576 89
all 13577
imp 13578 89
* 13547 5
= 13556 13580
imp 13581 89
all 13582
imp 13583 89
imp 13579 13584
* 1643 723
s 13586
* 13587 1
= 13588 17
imp 13589 89
all 13590
imp 13591 89
= 13588 69
imp 13593 89
all 13594
imp 13595 89
imp 13592 13596
all 13597
spec 249 4435 1772
spec 13598 13464 13599
spec 13585 11180 13600
* 4435 17
= 13602 13464
spec 13573 17 1772
mp 13603 13604 1772
intro 13605
mp 13575 13601 13606
subst 13560 13561 13465 13570 13607
subst 13552 127 1 13553 13608
mp 13502 1772 13609
intro 13610
mp 13497 13545 13611
intro 13612
dne 13613
subst 13463 13465 13469 13495 13614
intro 13615
gen 13616
mp 13455 13458 13617
intro 13618
mp 13445 1772 13619
intro 13620
gen 13621
mp 13342 1772 13622
intro 13623
dne 13624
mp 13429 1772 13625
intro 13626
gen 13627
mp 13345 13414 13628
intro 13629
dne 13630
mp 13338 1772 13631
intro 13632
gen 13633
mp 13258 13323 13634
intro 13635
dne 13636
intro 13637
intro 13638
gen 13639
mp 13273 13319 13640
mp 13261 13265 13641
intro 13642
intro 13643
gen 13644
gen 13645
mp 443 13254 13646
intro 13647
s 148
* 17 13649
+ 13650 5
* 112 13651
s 13652
= 13653 1
* 17 17
* 5 13655
* 1 13656
+ 870 1812
+ 13657 13658
+ 51 13659
s 348
* 13661 13649
= 1 13662
= 13662 1
+ 51 1812
+ 51 870
* 13665 13666
+ 51 12338
+ 51 12336
* 13668 13669
= 13670 1
+ 13657 1812
+ 13666 13672
* 5 12341
+ 13674 12338
+ 13669 13675
= 13676 1
+ 870 13672
+ 51 13678
+ 12336 13675
+ 51 13680
= 13681 216
+ 13674 1
+ 12336 13683
+ 12336 1
+ 13674 13685
= 13684 13686
+ 3492 8
+ 3492 1
+ 5 13689
= 13688 13690
all 13691
spec 34 870 1772
spec 13692 13657 13693
spec 13687 1812 13694
refl 13679
law 13696
subst 13682 13678 13659 13695 13697
+ 13669 1
+ 51 13685
= 13699 13700
+ 1946 1
= 13702 1900
all 13703
spec 23 51 1772
spec 13704 870 13705
spec 13701 13672 13706
subst 13677 13679 13660 13698 13707
* 51 13666
* 1812 13666
+ 13709 13710
* 51 13669
* 12338 13669
+ 13712 13713
= 13714 1
+ 13666 13710
+ 13669 13713
= 13717 13699
= 13713 1
+ 1812 13657
+ 12338 1
+ 1 12338
= 13721 13722
spec 15 1812 1772
spec 13723 13657 13724
* 1812 870
+ 12643 13726
* 12338 51
* 12338 12336
+ 13728 13729
= 13730 1
+ 1812 13726
+ 12338 13729
= 13733 13721
= 13729 1
* 1 13655
* 5 13736
* 5 12340
* 17 13738
= 13739 1
* 64 13655
spec 12652 13655 12653
* 59 13655
* 69 12340
* 1 12340
= 13744 13745
refl 13743
law 13747
subst 13746 59 64 1858 13748
= 1 13744
spec 9166 1 9167
spec 84 13655 13751
subst 13750 13743 13737 13752 13748
subst 13740 13743 13741 13749 13753
subst 13740 13741 13657 13742 13754
* 17 870
* 5 13756
* 112 12336
* 17 13758
= 13759 70
= 13758 1
* 870 17
* 12336 1
* 5 238
= 13763 13764
spec 85 17 2949
spec 13765 17 13766
* 70 17
* 148 112
= 13769 1418
= 238 1418
spec 66 17 1772
spec 13771 1 13772
refl 13768
law 13774
subst 13770 70 870 13773 13775
= 1 13769
spec 12582 1 12583
spec 9165 17 13778
subst 13777 13768 13756 13779 13775
subst 13761 13768 13762 13776 13780
subst 13761 13762 13736 13767 13781
refl 13757
law 13783
subst 13760 13756 13736 13782 13784
* 17 238
= 12670 13786
spec 9166 17 9167
spec 13787 870 13788
subst 13735 13757 13737 13785 13789
subst 13735 13737 13657 13755 13790
refl 13732
law 13792
subst 13734 13726 13657 13791 13793
+ 1 13729
= 13730 13795
spec 53 1812 1772
refl 13727
law 13798
subst 13796 12643 1812 13797 13799
subst 13731 13732 13720 13794 13800
* 12338 216
+ 13728 12670
= 13802 13803
* 12361 8
* 12361 5
+ 13806 12579
= 13805 13807
all 13808
spec 74 1812 1772
spec 13809 51 13810
spec 13804 870 13811
subst 13719 13727 13720 13801 13812
subst 13719 13720 13672 13725 13813
refl 13716
law 13815
subst 13718 13710 13672 13814 13816
+ 1 13713
= 13714 13818
= 13712 1
* 51 51
* 51 870
+ 13821 13822
* 51 12336
+ 13821 13824
= 13825 1
+ 51 13822
+ 51 13824
= 13828 216
spec 56 870 1772
refl 13827
law 13831
subst 13829 13822 870 13830 13832
+ 1 13824
= 13825 13834
spec 56 51 1772
refl 13823
law 13837
subst 13835 13821 51 13836 13838
subst 13826 13827 13666 13833 13839
* 51 216
+ 13821 55
= 13841 13842
spec 13134 51 13135
spec 13843 870 13844
subst 13820 13823 13666 13840 13845
refl 13711
law 13847
subst 13819 13709 13666 13846 13848
subst 13715 13716 13673 13817 13849
* 13668 1
+ 55 12670
= 13851 13852
spec 1950 1812 1951
spec 13853 13666 13854
subst 13671 13711 13673 13850 13855
subst 13671 13673 13660 13708 13856
* 13665 402
* 13668 13649
= 13859 13851
= 13649 1
+ 870 51
+ 1 12336
= 13685 13863
spec 15 870 1772
spec 13864 51 13865
s 870
+ 12336 51
= 1 13868
= 13868 1
+ 870 0
s 13871
+ 12336 0
s 13873
= 13874 193
add0 870
law 13876
refl 13872
law 13878
subst 13875 13871 870 13877 13879
addS 870 0
law 13881
subst 13870 13872 13867 13880 13882
refl 13862
law 13884
subst 13869 13862 13867 13883 13885
= 13649 193
refl 402
law 13888
subst 13887 70 870 13773 13889
subst 13861 13867 13862 13886 13890
subst 13861 13862 13666 13866 13891
refl 13858
law 13893
subst 13860 402 13666 13892 13894
* 1 13649
= 13662 13896
= 13661 1
+ 1812 51
spec 13723 51 13724
s 1812
+ 12338 51
= 1 13902
= 13902 1
+ 1812 0
s 13905
+ 12338 0
s 13907
= 13908 193
add0 1812
law 13910
refl 13906
law 13912
subst 13909 13905 1812 13911 13913
addS 1812 0
law 13915
subst 13904 13906 13901 13914 13916
refl 13899
law 13918
subst 13903 13899 13901 13917 13919
= 13661 193
spec 13771 5 13772
refl 407
law 13923
subst 13921 69 1812 13922 13924
subst 13898 13901 13899 13920 13925
subst 13898 13899 13665 13900 13926
refl 408
law 13928
subst 13897 407 13665 13927 13929
subst 13664 13858 13667 13895 13930
subst 13664 13667 13660 13857 13931
subst 13663 408 13660 13932 13929
+ 13659 51
+ 12336 12338
+ 13674 13935
+ 13936 51
= 13937 1
+ 51 13658
+ 13657 13939
+ 13674 216
+ 51 13683
= 13941 13942
* 17 12364
+ 13944 8
+ 13944 1
+ 5 13946
= 13945 13947
all 13948
spec 34 13657 1772
spec 13949 51 13950
spec 13943 13658 13951
+ 13658 51
+ 13657 13953
+ 13935 51
+ 13674 13955
= 13956 13683
= 13955 1
+ 870 13665
+ 12336 216
= 13960 13700
spec 13692 51 13693
spec 13961 1812 13962
+ 870 13899
+ 12336 13902
= 13965 13685
refl 13964
law 13967
subst 13966 13899 13665 13900 13968
+ 13935 1
+ 12336 13721
= 13970 13971
+ 3492 5
+ 13973 1
= 13974 13688
all 13975
spec 23 870 1772
spec 13976 1812 13977
spec 13972 51 13978
subst 13958 13964 13959 13969 13979
subst 13958 13959 13939 13963 13980
refl 13954
law 13982
subst 13957 13953 13939 13981 13983
+ 13936 1
+ 13674 13970
= 13985 13986
+ 13944 5
+ 13988 1
= 13989 13945
all 13990
spec 23 13657 1772
spec 13991 13658 13992
spec 13987 51 13993
subst 13938 13954 13940 13984 13994
subst 13938 13940 13660 13952 13995
s 13659
= 1 13937
+ 13659 0
s 13999
+ 13936 0
s 14001
= 14002 193
add0 13659
law 14004
refl 14000
law 14006
subst 14003 13999 13659 14005 14007
addS 13659 0
law 14009
subst 13938 14000 13997 14008 14010
refl 13934
law 14012
subst 13998 13934 13997 14011 14013
= 13653 193
= 13652 1
* 1 1812
+ 14017 5
+ 1 14018
* 17 14019
* 5 12338
+ 14021 17
+ 5 14022
* 112 14023
= 14024 1
* 17 14018
+ 70 14026
* 112 14022
+ 148 14028
= 14029 1
+ 870 14026
+ 12336 14028
= 14032 13685
= 14028 1
* 17 14017
+ 14035 69
* 112 14021
+ 14037 348
= 14038 1
+ 13657 69
+ 13674 348
= 14041 13683
refl 14040
law 14043
subst 14042 69 1812 13922 14044
+ 1 348
= 14038 14046
= 14037 1
* 17 1812
* 1 14049
* 5 13028
= 14051 59
= 13028 1
* 1812 17
spec 13787 17 13788
* 69 17
= 13034 1418
refl 14056
law 14058
subst 14057 69 1812 13922 14059
= 1 13034
* 348 1
* 112 70
= 14062 14063
spec 12582 5 12583
spec 14064 17 14065
subst 14061 14056 14049 14066 14059
subst 14053 14056 14054 14060 14067
subst 14053 14054 13656 14055 14068
refl 14050
law 14070
subst 14052 14049 13656 14069 14071
* 870 1812
spec 13765 1812 13766
* 70 1812
* 148 12338
= 14076 12339
refl 14075
law 14078
subst 14077 70 870 13773 14079
= 1 14076
spec 9165 1812 13778
subst 14081 14075 14035 14082 14079
subst 14048 14075 14073 14080 14083
subst 14048 14073 14050 14074 14084
subst 14048 14050 13657 14072 14085
refl 14036
law 14087
subst 14047 14035 13657 14086 14088
subst 14039 14040 13672 14045 14089
+ 14021 1
* 112 14091
+ 14037 238
= 14092 14093
spec 12552 14017 12553
spec 14094 5 14095
subst 14034 14036 13672 14090 14096
refl 14031
law 14098
subst 14033 14026 13672 14097 14099
+ 1 14028
= 14029 14101
refl 14027
law 14103
subst 14102 70 870 13773 14104
subst 14030 14031 13678 14100 14105
spec 12552 1 12553
spec 1870 14018 14107
subst 14025 14027 13678 14106 14108
subst 14025 13678 13659 13695 14109
= 13652 238
= 13651 1
+ 14018 1
+ 14022 5
= 14114 1
+ 14017 13
+ 14021 8
+ 5 14091
= 14117 14118
* 17 12361
+ 14120 8
+ 14120 1
+ 5 14122
= 14121 14123
all 14124
spec 34 14017 1772
spec 14125 1 14126
spec 14119 5 14127
+ 14017 8
+ 14021 18
= 14130 14091
refl 14129
law 14132
subst 14131 8 13 11929 14133
+ 14022 1
+ 14021 25
= 14135 14136
+ 14120 5
+ 14138 1
= 14139 14121
all 14140
spec 23 14017 1772
spec 14141 5 14142
spec 14137 1 14143
subst 14115 14129 14116 14134 14144
subst 14115 14116 14019 14128 14145
= 13651 13
= 13650 1
* 5 13666
* 17 13669
= 14150 1
+ 5 14017
spec 1822 14017 1823
* 5 870
+ 1839 14154
* 17 12336
+ 1842 14156
= 14157 1
+ 5 14154
+ 17 14156
= 14160 25
= 14156 1
* 64 17
spec 12652 17 12653
* 59 17
* 69 112
= 14166 1418
refl 14165
law 14168
subst 14167 59 64 1858 14169
= 1 14166
spec 84 17 13751
subst 14171 14165 14154 14172 14169
subst 14162 14165 14163 14170 14173
subst 14162 14163 14017 14164 14174
refl 14159
law 14176
subst 14161 14154 14017 14175 14177
+ 1 14156
= 14157 14179
refl 14155
law 14181
subst 14180 1839 5 1881 14182
subst 14158 14159 14152 14178 14183
spec 1888 870 1889
subst 14151 14155 14152 14184 14185
subst 14151 14152 14018 14153 14186
= 13650 70
refl 403
law 14189
subst 14188 402 13666 13892 14190
subst 14148 14149 14018 14187 14191
refl 404
law 14193
subst 14147 403 14018 14192 14194
subst 14112 14113 14019 14146 14195
refl 405
law 14197
subst 14111 404 14019 14196 14198
subst 14016 14020 13659 14110 14199
refl 406
law 14201
subst 14015 405 13659 14200 14202
subst 13654 13997 13934 14014 14203
subst 13654 13934 13660 13996 14204
subst 13654 13660 408 13933 14205
gen 14206
gen 14207
gen 14208
mp 412 13648 14209
intro 14210
* 3776 5
* 4435 1
s 14213
= 14212 14214
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
= 58 364
imp 14222 89
all 14223
spec 9921 193 1772
spec 220 1 1772
mp 220 14225 14226
= 113 127
imp 14228 89
all 14229
imp 14230 89
imp 635 186
imp 7419 14232
spec 13305 17 13306
spec 14233 112 14234
+ 193 5
= 14236 17
spec 421 5 1772
+ 6 17
= 14239 1
+ 51 13
+ 168 5
= 1 14242
= 14242 1
+ 3020 5
= 14245 1
+ 51 18
= 14247 216
refl 1900
law 14249
subst 14248 8 13 11929 14250
+ 3020 1
+ 51 25
= 14252 14253
spec 13704 5 13705
spec 14254 1 14255
subst 14246 1900 14241 14251 14256
= 14242 13
= 168 1
spec 1822 51 1823
= 1 3050
= 3050 1
+ 5 0
s 14263
= 3058 193
add0 5
law 14266
refl 14264
law 14268
subst 14265 14263 5 14267 14269
addS 5 0
law 14271
subst 14262 14264 6 14270 14272
refl 1907
law 14274
subst 14261 1907 6 14273 14275
subst 14259 1907 1946 14260 14276
refl 7
law 14278
subst 14258 6 1946 14277 14279
subst 14244 13702 14241 14257 14280
subst 14243 7 14241 14281 14279
+ 216 5
spec 13704 1 13705
spec 13703 5 14284
= 14239 42
= 6 1
= 1 1907
= 1907 1
s 7216
= 14264 193
add0 1
law 14292
refl 14290
law 14294
subst 14291 7216 1 14293 14295
addS 1 0
law 14297
subst 14289 14290 193 14296 14298
refl 1905
law 14300
subst 14288 1905 193 14299 14301
subst 14287 1905 216 1911 14302
refl 14236
law 14304
subst 14286 193 216 14303 14305
subst 14240 14283 14241 14285 14306
subst 14240 14241 7 14282 14307
subst 14240 7 17 1772 14308
mp 14237 14238 14309
intro 14310
mp 423 14235 14311
mp 14231 14312 1772
mp 925 14227 14313
* 1123 5
s 13571
= 14315 14316
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
* 3776 1
* 3775 3775
* 3775 14325
s 14326
= 14324 14327
imp 14328 89
all 14329
= 216 3775
imp 14331 89
all 14332
imp 14333 89
spec 346 380 1772
= 216 568
imp 14336 89
all 14337
imp 14338 89
imp 229 14339
imp 7886 14340
spec 236 168 1772
spec 14341 364 14342
mp 7882 14343 11304
mp 9965 14344 1772
mp 14334 14335 14345
* 751 5
s 13556
= 14347 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
* 561 17
* 561 1122
* 14356 14357
+ 14358 5
* 1123 14359
= 14360 14316
imp 14361 89
all 14362
imp 14363 89
* 283 3775
* 2629 14365
+ 14366 1
spec 14353 14367 1772
* 3776 14367
* 4435 14366
s 14370
= 14369 14371
spec 14362 14366 1772
= 14360 1
* 3776 14366
+ 14375 14324
* 1123 14358
+ 14377 14315
= 14378 1
+ 14375 14327
* 1122 1122
* 1122 14381
s 14382
+ 14377 14383
= 14384 1
* 513 14366
s 14386
+ 14375 14387
* 4348 14358
s 14389
+ 14377 14390
= 14391 1
+ 3776 513
* 14393 14366
s 14394
+ 1123 4348
* 14396 14358
s 14397
* 1 14358
s 14399
= 14398 14400
= 1 4464
= 4464 1
+ 283 168
* 14404 512
s 14405
+ 561 283
* 14407 519
s 14408
= 14409 1
+ 3775 513
s 14411
= 1 14396
+ 1123 1
+ 1122 1
s 14415
= 14414 14416
spec 11 3775 1772
spec 14417 513 14418
refl 14393
law 14420
subst 14413 14393 14412 14419 14421
= 14409 193
* 14407 1
+ 571 288
= 14424 14425
+ 563 5
* 14427 1
+ 10559 59
= 14428 14429
all 14430
spec 80 283 1772
spec 14431 168 14432
spec 14426 512 14433
refl 14406
law 14435
subst 14423 14405 14411 14434 14436
subst 14410 14412 14393 14422 14437
s 2837
= 4464 14439
+ 283 17
s 14441
= 1 14407
addS 283 17
law 14444
refl 14404
law 14446
subst 14443 14404 14442 14445 14447
= 563 193
+ 561 112
= 1 14450
refl 14441
law 14452
subst 14451 14441 127 1772 14453
refl 561
law 14455
subst 14449 127 14441 14454 14456
subst 11898 14442 14404 14448 14457
refl 4435
law 14459
subst 14440 561 14404 14458 14460
subst 14403 14406 14393 14438 14461
subst 14402 4435 14393 14462 14460
refl 14395
law 14464
subst 14401 14393 4435 14463 14465
+ 14375 14386
s 14467
+ 14377 14389
s 14469
= 14470 193
= 1 14397
* 14396 1
* 1123 1
* 4348 1
+ 14474 14475
= 14473 14476
+ 751 5
* 14478 1
* 751 1
+ 14480 59
= 14479 14481
all 14482
spec 80 3776 1772
spec 14483 513 14484
spec 14477 14366 14485
refl 14394
law 14487
subst 14472 14394 14467 14486 14488
refl 14468
law 14490
subst 14471 14467 14394 14489 14491
addS 14375 14386
law 14493
subst 14392 14468 14395 14492 14494
subst 14392 14395 14371 14466 14495
+ 14377 193
= 14384 14497
= 1 14389
= 14389 1
* 168 2629
* 512 14365
* 14501 14502
* 519 14357
* 1 14504
= 14505 14382
* 283 14356
= 1 14507
= 14507 1
* 283 7957
* 283 17
* 561 14511
= 14512 571
refl 14510
law 14514
subst 14513 7957 512 1772 14515
+ 14021 12336
+ 1812 14517
+ 5 14518
= 1 14512
= 14512 1
+ 5 1812
* 3022 14522
* 3080 12343
= 14524 1
+ 14522 14517
+ 12343 1
+ 17 13721
= 14527 14528
spec 11650 1812 11651
spec 14529 14517 14530
* 51 14522
* 112 14522
+ 14532 14533
* 51 12343
* 127 12343
+ 14535 14536
= 14537 1
+ 14522 14533
+ 12343 14536
= 14540 14527
= 14536 1
+ 12336 14021
+ 1 3492
= 13689 14544
spec 15 12336 1772
spec 14545 14021 14546
* 112 1812
+ 148 14548
* 127 12338
+ 146 14550
= 14551 1
+ 12336 14548
+ 3492 14550
= 14554 13689
= 14550 1
* 5 348
* 17 890
= 14558 70
refl 14557
law 14560
subst 14559 348 12338 12739 14561
* 12336 17
* 3492 1
* 17 2932
= 14564 14565
spec 9166 112 9167
spec 14566 17 14567
* 148 17
* 146 112
= 14570 1418
refl 14569
law 14572
subst 14571 148 12336 13063 14573
= 1 14570
* 146 1
* 127 70
= 14576 14577
spec 2968 5 2969
spec 14578 17 14579
subst 14575 14569 14548 14580 14573
subst 14556 14569 14563 14574 14581
subst 14556 14563 14557 14568 14582
subst 14556 14557 14021 14562 14583
refl 14553
law 14585
subst 14555 14548 14021 14584 14586
+ 1 14550
= 14551 14588
refl 14549
law 14590
subst 14589 148 12336 13063 14591
subst 14552 14553 14543 14587 14592
* 127 25
+ 146 2932
= 14594 14595
* 364 8
+ 2964 5794
= 14597 14598
all 14599
spec 74 112 1772
spec 14600 5 14601
spec 14596 1812 14602
subst 14542 14549 14543 14593 14603
subst 14542 14543 14517 14547 14604
refl 14539
law 14606
subst 14541 14533 14517 14605 14607
+ 1 14536
= 14537 14609
= 14535 1
* 51 1812
+ 1249 14612
+ 3669 13109
= 14614 1
+ 5 14612
+ 17 13109
= 14617 25
spec 56 1812 1772
refl 14616
law 14620
subst 14618 14612 1812 14619 14621
+ 1 13109
= 14614 14623
refl 14613
law 14625
subst 14624 1249 5 13123 14626
subst 14615 14616 14522 14622 14627
spec 13130 1812 13136
subst 14611 14613 14522 14628 14629
refl 14534
law 14631
subst 14610 14532 14522 14630 14632
subst 14538 14539 14526 14608 14633
spec 13225 14522 13226
subst 14525 14534 14526 14634 14635
subst 14525 14526 14519 14531 14636
* 3022 7957
* 3080 14511
= 14639 13223
= 14511 1
* 3020 5
* 3022 17
= 14643 1
+ 1249 69
+ 3669 348
= 14646 1
+ 5 69
+ 17 348
= 14649 25
refl 14648
law 14651
subst 14650 69 1812 13922 14652
= 14646 14046
refl 14645
law 14655
subst 14654 1249 5 13123 14656
subst 14647 14648 14522 14653 14657
= 13205 13208
spec 1950 17 1951
spec 14659 5 14660
subst 14644 14645 14522 14658 14661
= 14511 870
refl 7957
law 14664
subst 14663 168 3020 3070 14665
subst 14641 14642 14522 14662 14666
refl 14638
law 14668
subst 14640 7957 14522 14667 14669
* 1 14511
= 14512 14671
subst 14672 283 3022 12713 14515
subst 14521 14638 14523 14670 14673
subst 14521 14523 14519 14637 14674
subst 14520 14510 14519 14675 14515
+ 5 12336
* 3020 14677
+ 17 3492
* 3022 14679
= 14680 1
+ 1812 14021
+ 14677 14682
+ 12338 14120
+ 14679 14684
= 14685 1
+ 12336 14682
+ 5 14687
+ 3492 14684
+ 17 14689
= 14690 25
= 14689 1
+ 1812 14543
+ 3492 14120
+ 12338 14694
= 14695 13721
refl 14693
law 14697
subst 14696 14543 14517 14547 14698
+ 3492 13721
+ 12338 13689
= 14700 14701
+ 1511 8
+ 1511 1
+ 5 14704
= 14703 14705
all 14706
spec 34 12336 1772
spec 14707 1812 14708
spec 14702 14021 14709
subst 14692 14693 14518 14699 14710
refl 14688
law 14712
subst 14691 14687 14518 14711 14713
+ 14679 1
+ 17 13689
= 14715 14716
spec 11650 12336 11651
spec 14717 14682 14718
subst 14686 14688 14519 14714 14719
* 51 14677
* 17 14677
+ 14721 14722
* 51 14679
* 112 14679
+ 14724 14725
= 14726 1
+ 14677 14722
+ 14679 14725
= 14729 14715
= 14725 1
+ 69 14156
* 112 3492
+ 348 14733
= 14734 1
+ 1812 14156
+ 12338 14733
= 14737 13721
= 14733 1
* 1812 112
spec 13787 112 13788
* 348 127
= 14742 2953
refl 14166
law 14744
subst 14743 69 1812 13922 14745
= 1 14742
spec 14064 112 14065
subst 14747 14166 14156 14748 14745
subst 14739 14166 14740 14746 14749
subst 14739 14740 14021 14741 14750
refl 14736
law 14752
subst 14738 14156 14021 14751 14753
+ 1 14733
= 14734 14755
refl 14732
law 14757
subst 14756 69 1812 13922 14758
subst 14735 14736 14682 14754 14759
* 112 25
+ 348 238
= 14761 14762
spec 12552 5 12553
spec 14763 12336 14764
subst 14731 14732 14682 14760 14765
refl 14728
law 14767
subst 14730 14722 14682 14766 14768
+ 1 14725
= 14726 14770
= 14724 1
+ 1249 13824
* 51 3492
+ 3669 14774
= 14775 1
+ 5 13824
+ 17 14774
= 14778 25
spec 56 12336 1772
refl 14777
law 14781
subst 14779 13824 12336 14780 14782
+ 1 14774
= 14775 14784
refl 14773
law 14786
subst 14785 1249 5 13123 14787
subst 14776 14777 14677 14783 14788
spec 13130 12336 13136
subst 14772 14773 14677 14789 14790
refl 14723
law 14792
subst 14771 14721 14677 14791 14793
subst 14727 14728 14683 14769 14794
spec 14659 14677 14660
subst 14681 14723 14683 14795 14796
subst 14681 14683 14519 14720 14797
* 3020 2629
* 3022 14356
= 14800 13205
= 14356 1
* 3022 5
* 3080 17
= 14804 1
+ 1249 148
+ 3669 146
= 14807 1
+ 5 148
+ 17 146
= 14810 25
refl 14809
law 14812
subst 14811 148 12336 13063 14813
+ 1 146
= 14807 14815
refl 14806
law 14817
subst 14816 1249 5 13123 14818
subst 14808 14809 14677 14814 14819
spec 13225 5 13226
subst 14805 14806 14677 14820 14821
= 14356 870
refl 2629
law 14824
subst 14823 283 3022 12713 14825
subst 14802 14803 14677 14822 14826
refl 14799
law 14828
subst 14801 2629 14677 14827 14829
* 1 14356
= 14507 14831
refl 14501
law 14833
subst 14832 168 3020 3070 14834
subst 14509 14799 14678 14830 14835
subst 14509 14678 14519 14798 14836
subst 14509 14519 14510 14676 14837
subst 14509 14510 3775 14516 14838
subst 14508 14501 3775 14839 14834
* 1122 1
= 14841 14382
= 1 14504
= 14504 1
* 512 283
* 14845 3775
* 519 561
* 14847 1122
* 1 1122
= 14848 14849
* 519 1
= 14851 2837
spec 66 512 1772
spec 14852 283 14853
refl 14846
law 14855
subst 14850 14845 3775 14854 14856
= 1 14848
* 14847 1
* 519 571
= 14859 14860
* 7516 1
* 690 59
= 14862 14863
all 14864
spec 86 512 1772
spec 14865 283 14866
spec 14861 3775 14867
subst 14858 14846 14502 14868 14856
subst 14844 14846 14325 14857 14869
refl 14502
law 14871
subst 14843 14502 14325 14870 14872
refl 14326
law 14874
subst 14842 14325 14502 14873 14875
subst 14506 3775 14501 14840 14876
* 14356 1
* 4348 14878
* 14507 14851
= 14879 14880
* 4394 59
* 568 6319
= 14882 14883
all 14884
* 5021 59
* 1391 70
= 14886 14887
all 14888
all 14889
spec 354 168 1772
spec 14890 512 14891
spec 14885 2629 14892
spec 14881 14365 14893
subst 14500 14503 14326 14877 14894
refl 14386
law 14896
subst 14499 14386 14326 14895 14897
refl 14380
law 14899
subst 14498 14326 14386 14898 14900
subst 14385 14388 14371 14496 14901
+ 14377 1
= 14378 14903
refl 14376
law 14905
subst 14904 14324 14327 1772 14906
subst 14379 14380 14371 14902 14907
+ 14358 1
* 1123 14909
+ 14377 14474
= 14910 14911
* 751 8
+ 14347 14480
= 14913 14914
all 14915
spec 74 3776 1772
spec 14916 14366 14917
spec 14912 1 14918
subst 14374 14376 14371 14908 14919
mp 14372 14373 14920
intro 14921
mp 14364 14368 14922
intro 14923
mp 14355 1772 14924
intro 14925
gen 14926
mp 14330 14346 14927
intro 14928
dne 14929
mp 14323 1772 14930
intro 14931
gen 14932
mp 14224 14314 14933
intro 14934
dne 14935
mp 14221 1772 14936
intro 14937
gen 14938
mp 378 1772 14939
intro 14940
dne 14941
intro 14942
intro 14943
intro 14944
intro 14945
gen 14946
gen 14947
gen 14948
gen 14949
mp 401 14211 14950
intro 14951
* 890 69
= 14953 1
* 112 83
* 112 69
* 127 14956
= 14957 1
* 112 12651
* 146 148
= 1 14960
spec 14578 70 14579
refl 350
law 14963
subst 14961 350 14959 14962 14964
= 14957 2932
= 14956 1
* 17 148
= 1 14968
= 14968 1
= 14968 70
refl 12651
law 14972
subst 14971 70 870 13773 14973
subst 14970 14154 14017 14175 14974
subst 14969 12651 14017 14975 14973
* 17 64
= 14548 1
* 1 69
= 14557 59
refl 14979
law 14981
subst 14980 69 1812 13922 14982
* 870 5
spec 13765 5 13766
* 70 5
= 14569 870
refl 14986
law 14988
subst 14987 70 870 13773 14989
= 1 14569
spec 9165 5 13778
subst 14991 14986 14977 14992 14989
subst 14978 14986 14984 14990 14993
subst 14978 14984 14979 14985 14994
subst 14978 14979 14017 14983 14995
= 14956 238
refl 83
law 14998
subst 14997 59 64 1858 14999
subst 14967 14977 14017 14996 15000
subst 14967 14017 12651 14976 15001
refl 14955
law 15003
subst 14966 83 12651 15002 15004
subst 14958 14959 350 14965 15005
spec 13043 59 13044
subst 14954 14955 350 15006 15007
gen 15008
gen 15009
gen 15010
gen 15011
mp 355 14952 15012
intro 15013
spec 337 1 1772
mp 229 15015 1772
* 17 13655
s 15017
= 7960 15018
imp 15019 89
all 15020
imp 15021 89
s 59
* 6 15023
= 15024 341
spec 15020 15023 1772
s 64
* 193 15027
* 1 1
* 1 15029
s 15030
= 15028 15031
subst 2934 5 193 1772 2936
* 6 5
s 15034
* 4022 15035
= 15036 1
+ 15029 15030
+ 15029 15038
+ 15029 15039
+ 1 15040
+ 1 15041
+ 1 15042
+ 51 15043
+ 51 15044
* 193 193
* 193 15046
s 15047
* 6 6
* 6 15049
s 15050
= 1 15051
= 15051 1
+ 15044 51
+ 339 340
+ 339 15055
+ 339 15056
+ 5 15057
+ 5 15058
+ 5 15059
+ 51 15060
+ 15061 51
= 15062 1
+ 15043 51
+ 51 15064
+ 15060 51
+ 51 15066
= 15067 216
= 15066 1
+ 51 15042
+ 1 15070
spec 1901 15042 1903
+ 15042 51
+ 1 15073
+ 15059 51
+ 5 15075
= 15076 8
= 15075 1
+ 51 15041
+ 1 15079
spec 1901 15041 1903
+ 15041 51
+ 1 15082
+ 15058 51
+ 5 15084
= 15085 8
= 15084 1
+ 51 15040
+ 1 15088
spec 1901 15040 1903
+ 15040 51
+ 1 15091
+ 15057 51
+ 5 15093
= 15094 8
= 15093 1
+ 51 15039
+ 15029 15097
+ 339 216
+ 339 1
+ 51 15100
= 15099 15101
+ 13655 8
+ 13655 1
+ 5 15104
= 15103 15105
all 15106
spec 34 15029 1772
spec 15107 51 15108
spec 15102 15039 15109
+ 15039 51
+ 15029 15111
+ 15056 51
+ 339 15113
= 15114 15100
= 15113 1
+ 51 15038
+ 15029 15117
spec 15102 15038 15109
+ 15038 51
+ 15029 15120
+ 15055 51
+ 339 15122
= 15123 15100
= 15122 1
+ 51 15030
+ 15029 15126
spec 15102 15030 15109
+ 15030 51
+ 15029 15129
+ 340 51
+ 339 15131
= 15132 15100
+ 340 1
+ 1 340
= 15134 15135
spec 15 15030 1772
spec 15136 51 15137
refl 15130
law 15139
subst 15133 15129 15126 15138 15140
+ 15055 1
+ 339 15134
= 15142 15143
+ 13655 5
+ 15145 1
= 15146 15103
all 15147
spec 23 15029 1772
spec 15148 15030 15149
spec 15144 51 15150
subst 15125 15130 15127 15141 15151
subst 15125 15127 15117 15128 15152
refl 15121
law 15154
subst 15124 15120 15117 15153 15155
+ 15056 1
+ 339 15142
= 15157 15158
spec 15148 15038 15149
spec 15159 51 15160
subst 15116 15121 15118 15156 15161
subst 15116 15118 15097 15119 15162
refl 15112
law 15164
subst 15115 15111 15097 15163 15165
+ 15057 1
+ 339 15157
= 15167 15168
spec 15148 15039 15149
spec 15169 51 15170
subst 15096 15112 15098 15166 15171
subst 15096 15098 15088 15110 15172
refl 15092
law 15174
subst 15095 15091 15088 15173 15175
+ 15058 1
+ 5 15167
= 15177 15178
spec 22 15040 1918
spec 15179 51 15180
subst 15087 15092 15089 15176 15181
subst 15087 15089 15079 15090 15182
refl 15083
law 15184
subst 15086 15082 15079 15183 15185
+ 15059 1
+ 5 15177
= 15187 15188
spec 22 15041 1918
spec 15189 51 15190
subst 15078 15083 15080 15186 15191
subst 15078 15080 15070 15081 15192
refl 15074
law 15194
subst 15077 15073 15070 15193 15195
+ 15060 1
+ 5 15187
= 15197 15198
spec 22 15042 1918
spec 15199 51 15200
subst 15069 15074 15071 15196 15201
subst 15069 15071 15044 15072 15202
refl 15065
law 15204
subst 15068 15064 15044 15203 15205
+ 15061 1
+ 51 15197
= 15207 15208
spec 13704 15043 13705
spec 15209 51 15210
subst 15063 15065 15045 15206 15211
s 15044
= 1 15062
+ 15044 0
s 15215
+ 15061 0
s 15217
= 15218 193
add0 15044
law 15220
refl 15216
law 15222
subst 15219 15215 15044 15221 15223
addS 15044 0
law 15225
subst 15063 15216 15213 15224 15226
refl 15054
law 15228
subst 15214 15054 15213 15227 15229
= 15051 193
= 15050 1
+ 1 15029
+ 1 15233
+ 51 15234
* 216 15235
+ 5 339
+ 5 15237
+ 51 15238
* 1946 15239
= 15240 1
+ 1 15039
+ 15235 15242
+ 5 15056
+ 15239 15244
= 15245 1
+ 15234 15242
+ 51 15247
+ 15238 15244
+ 51 15249
= 15250 216
= 15249 1
+ 15233 15242
+ 1 15253
+ 15237 15244
+ 5 15255
= 15256 8
= 15255 1
+ 15029 15242
+ 1 15259
+ 339 15244
+ 5 15261
= 15262 8
+ 339 8
+ 5 15100
= 15264 15265
spec 15107 1 15108
spec 15266 15039 15267
refl 15260
law 15269
subst 15263 15259 15041 15268 15270
+ 15237 1
= 15272 15265
spec 22 15029 1918
spec 15273 15242 15274
subst 15258 15260 15042 15271 15275
refl 15254
law 15277
subst 15257 15253 15042 15276 15278
+ 15238 1
+ 5 15272
= 15280 15281
spec 22 15233 1918
spec 15282 15242 15283
subst 15252 15254 15043 15279 15284
refl 15248
law 15286
subst 15251 15247 15043 15285 15287
+ 15239 1
+ 51 15280
= 15289 15290
spec 13704 15234 13705
spec 15291 15242 15292
subst 15246 15248 15044 15288 15293
* 51 15235
* 1 15235
+ 15295 15296
* 51 15239
* 5 15239
+ 15298 15299
= 15300 1
+ 15235 15296
+ 15239 15299
= 15303 15289
= 15299 1
* 1 15234
+ 52 15306
* 5 15238
+ 1839 15308
= 15309 1
+ 1 15306
+ 5 15308
= 15312 8
= 15308 1
* 1 15233
+ 15029 15315
* 5 15237
+ 339 15317
= 15318 15100
* 5 8
+ 339 59
= 15320 15321
spec 73 1 11784
spec 15322 15029 15323
refl 15316
law 15325
subst 15319 15315 15038 15324 15326
spec 15322 15233 15323
subst 15314 15316 15039 15327 15328
refl 15311
law 15330
subst 15313 15306 15039 15329 15331
+ 1 15308
= 15309 15333
refl 15307
law 15335
subst 15334 52 1 11792 15336
subst 15310 15311 15242 15332 15337
spec 11799 15234 11800
subst 15305 15307 15242 15338 15339
refl 15302
law 15341
subst 15304 15296 15242 15340 15342
+ 1 15299
= 15300 15344
= 15298 1
* 51 15234
+ 13821 15347
* 51 15238
+ 13821 15349
= 15350 1
+ 51 15347
+ 51 15349
= 15353 216
= 15349 1
* 51 15233
+ 55 15356
* 51 15237
+ 1249 15358
= 15359 1
+ 1 15356
+ 5 15358
= 15362 8
= 15358 1
* 51 15029
+ 55 15365
* 51 339
+ 1249 15367
= 15368 1
+ 1 15365
+ 5 15367
= 15371 8
spec 56 15029 1772
refl 15370
law 15374
subst 15372 15365 15029 15373 15375
+ 1 15367
= 15368 15377
refl 15366
law 15379
subst 15378 55 1 1935 15380
subst 15369 15370 15233 15376 15381
spec 13134 1 13135
spec 13133 15029 15383
subst 15364 15366 15233 15382 15384
refl 15361
law 15386
subst 15363 15356 15233 15385 15387
+ 1 15358
= 15359 15389
refl 15357
law 15391
subst 15390 55 1 1935 15392
subst 15360 15361 15234 15388 15393
spec 13133 15233 15383
subst 15355 15357 15234 15394 15395
refl 15352
law 15397
subst 15354 15347 15234 15396 15398
+ 1 15349
= 15350 15400
refl 15348
law 15402
subst 15401 13821 51 13836 15403
subst 15351 15352 15235 15399 15404
spec 13843 15234 13844
subst 15346 15348 15235 15405 15406
refl 15297
law 15408
subst 15345 15295 15235 15407 15409
subst 15301 15302 15243 15343 15410
spec 1950 1 1951
spec 1949 15235 15412
subst 15241 15297 15243 15411 15413
subst 15241 15243 15044 15294 15414
* 216 15046
* 1946 15049
= 15417 1947
= 15049 1
* 216 216
* 1946 1946
= 15421 1
+ 216 15233
spec 13703 15233 14284
* 1 216
+ 13841 15425
* 51 1946
* 5 1946
+ 15427 15428
= 15429 1
+ 216 15425
+ 1946 15428
= 15432 13702
= 15428 1
+ 52 15029
+ 1839 339
+ 1 339
= 15436 15437
refl 15435
law 15439
subst 15438 52 1 11792 15440
spec 11799 1 11800
subst 15434 15435 15233 15441 15442
refl 15431
law 15444
subst 15433 15425 15233 15443 15445
+ 1 15428
= 15429 15447
= 15427 1
+ 13821 1249
= 15450 1
+ 51 55
+ 51 1249
= 15453 216
refl 15452
law 15455
subst 15454 55 1 1935 15456
= 15450 1939
refl 13842
law 15459
subst 15458 13821 51 13836 15460
subst 15451 15452 216 15457 15461
spec 13843 1 13844
subst 15449 13842 216 15462 15463
refl 15426
law 15465
subst 15448 13841 216 15464 15466
subst 15430 15431 15423 15446 15467
spec 1949 216 15412
subst 15422 15426 15423 15468 15469
subst 15422 15423 15235 15424 15470
* 216 193
* 1946 6
= 15473 1947
refl 15472
law 15475
subst 15474 193 216 14303 15476
* 1 6
= 15049 15478
refl 15046
law 15480
subst 15479 193 216 14303 15481
subst 15419 15472 15420 15477 15482
subst 15419 15420 15235 15471 15483
refl 15416
law 15485
subst 15418 15046 15235 15484 15486
* 1 15049
= 15050 15488
refl 15047
law 15490
subst 15489 193 216 14303 15491
subst 15232 15416 15236 15487 15492
subst 15232 15236 15044 15415 15493
refl 15048
law 15495
subst 15231 15047 15044 15494 15496
subst 15053 15213 15054 15230 15497
subst 15053 15054 15045 15212 15498
subst 15052 15048 15045 15499 15496
+ 51 216
+ 51 15233
* 15501 15502
+ 51 1946
+ 51 15237
* 15504 15505
= 15506 1
+ 1 15242
+ 51 15508
+ 15502 15509
+ 5 15244
+ 51 15511
+ 15505 15512
= 15513 1
+ 15233 15509
+ 51 15515
+ 15237 15512
+ 51 15517
= 15518 216
= 15517 1
+ 15029 15509
+ 1 15521
+ 339 15512
+ 5 15523
= 15524 8
= 15523 1
+ 15029 15508
+ 51 15527
+ 339 15511
+ 51 15529
= 15530 216
= 15529 1
spec 15266 15242 15267
subst 15532 15260 15042 15271 15533
refl 15528
law 15535
subst 15531 15527 15042 15534 15536
spec 15102 15508 15109
subst 15526 15528 15070 15537 15538
refl 15522
law 15540
subst 15525 15521 15070 15539 15541
spec 15273 15509 15274
subst 15520 15522 15071 15542 15543
subst 15520 15071 15044 15072 15544
refl 15516
law 15546
subst 15519 15515 15044 15545 15547
+ 15505 1
+ 51 15272
= 15549 15550
spec 13704 15233 13705
spec 15551 15509 15552
subst 15514 15516 15045 15548 15553
* 51 15502
* 216 15502
+ 15555 15556
* 51 15505
* 1946 15505
+ 15558 15559
= 15560 1
+ 15502 15556
+ 15505 15559
= 15563 15549
= 15559 1
+ 1 15038
+ 15502 15566
+ 5 15055
+ 15505 15568
= 15569 1
+ 15233 15566
+ 51 15571
+ 15237 15568
+ 51 15573
= 15574 216
= 15573 1
+ 15029 15566
+ 1 15577
+ 339 15568
+ 5 15579
= 15580 8
spec 15266 15038 15267
refl 15578
law 15583
subst 15581 15577 15242 15582 15584
spec 15273 15566 15274
subst 15576 15578 15508 15585 15586
refl 15572
law 15588
subst 15575 15571 15508 15587 15589
spec 15551 15566 15552
subst 15570 15572 15509 15590 15591
* 1 15502
+ 15555 15593
* 5 15505
+ 15558 15595
= 15596 1
+ 15502 15593
+ 15505 15595
= 15599 15549
= 15595 1
+ 52 15315
+ 1839 15317
= 15603 1
+ 1 15315
+ 5 15317
= 15606 8
refl 15605
law 15608
subst 15607 15315 15038 15324 15609
+ 1 15317
= 15603 15611
refl 15602
law 15613
subst 15612 52 1 11792 15614
subst 15604 15605 15566 15610 15615
spec 11799 15233 11800
subst 15601 15602 15566 15616 15617
refl 15598
law 15619
subst 15600 15593 15566 15618 15620
+ 1 15595
= 15596 15622
= 15558 1
+ 13821 15356
+ 13821 15358
= 15626 1
+ 51 15356
+ 51 15358
= 15629 216
refl 15628
law 15631
subst 15630 15356 15233 15385 15632
= 15626 15389
refl 15625
law 15635
subst 15634 13821 51 13836 15636
subst 15627 15628 15502 15633 15637
spec 13843 15233 13844
subst 15624 15625 15502 15638 15639
refl 15594
law 15641
subst 15623 15555 15502 15640 15642
subst 15597 15598 15567 15621 15643
spec 1949 15502 15412
subst 15565 15594 15567 15644 15645
subst 15565 15567 15509 15592 15646
refl 15562
law 15648
subst 15564 15556 15509 15647 15649
+ 1 15559
= 15560 15651
refl 15557
law 15653
subst 15652 15555 15502 15640 15654
subst 15561 15562 15510 15650 15655
* 15504 1
+ 55 1947
= 15657 15658
spec 1950 216 1951
spec 15659 15502 15660
subst 15507 15557 15510 15656 15661
subst 15507 15510 15045 15554 15662
* 193 1
s 15664
* 15501 15665
* 15504 15035
= 15667 15657
= 15035 1
+ 15233 51
+ 15237 51
= 15671 1
+ 51 15029
+ 1 15673
spec 1901 15029 1903
+ 15029 51
+ 1 15676
+ 339 51
+ 5 15678
= 15679 8
= 15100 15437
spec 15 15029 1772
spec 15681 51 15682
refl 15677
law 15684
subst 15680 15676 15673 15683 15685
spec 15273 51 15274
subst 15672 15677 15674 15686 15687
subst 15672 15674 15502 15675 15688
s 15233
= 1 15671
+ 15233 0
s 15692
+ 15237 0
s 15694
= 15695 193
add0 15233
law 15697
refl 15693
law 15699
subst 15696 15692 15233 15698 15700
addS 15233 0
law 15702
subst 15672 15693 15690 15701 15703
refl 15670
law 15705
subst 15691 15670 15690 15704 15706
= 15035 193
= 15034 1
* 216 1
* 1946 5
= 15711 1
+ 55 15029
+ 1249 339
= 15714 15437
refl 15713
law 15716
subst 15715 55 1 1935 15717
spec 1949 1 15412
subst 15712 15713 15233 15718 15719
= 15034 64
refl 15664
law 15722
subst 15721 193 216 14303 15723
subst 15709 15710 15233 15720 15724
refl 15665
law 15726
subst 15708 15664 15233 15725 15727
subst 15669 15690 15670 15707 15728
subst 15669 15670 15502 15689 15729
refl 15666
law 15731
subst 15668 15665 15502 15730 15732
* 1 15035
= 15036 15734
s 193
= 4022 1
+ 216 51
+ 1946 51
= 15739 1
+ 51 1905
+ 51 1907
= 15742 216
refl 15741
law 15744
subst 15743 1905 216 1911 15745
spec 13703 51 14284
subst 15740 15741 15501 15746 15747
s 216
= 1 15739
+ 216 0
s 15751
+ 1946 0
s 15753
= 15754 193
add0 216
law 15756
refl 15752
law 15758
subst 15755 15751 216 15757 15759
addS 216 0
law 15761
subst 15740 15752 15749 15760 15762
refl 15738
law 15764
subst 15750 15738 15749 15763 15765
= 4022 193
refl 15736
law 15768
subst 15767 193 216 14303 15769
subst 15737 15749 15738 15766 15770
subst 15737 15738 15501 15748 15771
* 15736 15665
refl 15773
law 15774
subst 15735 15736 15501 15772 15775
subst 15037 15666 15503 15733 15776
subst 15037 15503 15045 15663 15777
subst 15037 15045 15048 15500 15778
subst 15032 193 5 15033 15779
mp 15025 15026 15780
intro 15781
mp 15022 1772 15782
intro 15783
gen 15784
mp 196 15016 15785
intro 15786
dne 15787
intro 15788
gen 15789
mp 347 15014 15790
intro 15791
spec 198 1 1772
spec 7356 1 7357
mp 229 15794 1772
subst 2600 1 0 1772 2620
mp 5734 15795 15796
intro 15797
mp 192 15793 15798
intro 15799
gen 15800
mp 338 15792 15801
intro 15802
imp 316 89
all 15804
= 10377 17
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 616 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
* 193 5
spec 300 15816 1772
spec 15815 17 15817
imp 624 89
all 15819
imp 15820 89
spec 15819 1 1772
imp 10384 624
* 381 1
+ 15824 5
= 15825 512
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
imp 3436 15830
imp 15831 89
imp 15832 3445
all 15833
= 309 519
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 307 15839
imp 15840 89
= 519 318
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 307 15846
imp 15847 89
imp 15841 15848
all 15849
all 15850
spec 329 112 1772
spec 15851 17 15852
spec 15834 5 15853
spec 15823 1 15854
mp 316 15855 1772
mp 325 15822 15856
intro 15857
mp 15821 1772 15858
intro 15859
gen 15860
mp 15805 15818 15861
intro 15862
dne 15863
gen 15864
gen 15865
gen 15866
mp 336 15803 15867
intro 15868
mp 315 1772 10507
intro 15870
dne 15871
mp 307 1772 15872
mp 313 1772 1772
intro 15874
intro 15875
mp 315 1772 15876
intro 15877
dne 15878
spec 464 1 1772
= 1 10520
subst 15881 309 127 1772 10528
subst 7479 309 318 10529 15882
mp 319 15880 15883
intro 15884
mp 466 1772 15885
intro 15886
gen 15887
mp 312 15879 15888
intro 15889
dne 15890
mp 322 15873 15891
intro 15892
intro 15893
gen 15894
gen 15895
gen 15896
gen 15897
mp 330 15869 15898
intro 15899
= 289 168
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
imp 287 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 299 15910
all 15911
= 7 168
imp 15913 89
all 15914
imp 15915 89
+ 7960 5
= 15917 0
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 15916 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
ind 299
+ 58 0
= 15929 0
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 220 15934
imp 15935 89
spec 15925 0 1772
mp 220 1772 14226
* 193 0
+ 15939 0
= 15940 0
spec 15931 0 1772
* 6 0
+ 15943 0
= 15944 1
mul0 193
law 15946
add0 15939
law 15948
subst 15945 15939 0 15947 15949
mp 15941 15942 15950
intro 15951
mp 15933 15938 15952
intro 15953
mp 15936 15937 15954
intro 15955
mp 15927 15928 15956
+ 571 5
= 15958 283
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
imp 13327 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
mp 293 1772 1772
intro 15969
intro 15970
mp 295 1772 15971
intro 15972
dne 15973
+ 10559 5
= 15975 561
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
imp 13418 15980
imp 15981 89
imp 15982 89
all 15983
imp 15984 89
= 6 283
imp 15986 89
= 3709 561
imp 15988 89
all 15989
imp 15990 89
+ 571 168
= 15992 283
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
imp 15991 15997
imp 15998 89
spec 15983 6 1772
imp 14259 89
= 3715 5
imp 16002 89
all 16003
imp 16004 89
imp 16001 16005
imp 3761 16006
spec 210 6 1772
spec 16007 283 16008
mp 9796 16009 1772
mp 15987 16010 1772
mp 15991 1772 16011
+ 288 6
= 16013 168
spec 15994 1 1772
+ 568 168
= 16016 1
s 289
s 10550
= 16019 193
refl 16018
law 16021
subst 16020 289 17 1772 16022
addS 288 5
law 16024
subst 16017 16018 168 16023 16025
mp 16014 16015 16026
intro 16027
mp 15996 16012 16028
intro 16029
mp 15999 16000 16030
intro 16031
mp 15985 1772 16032
intro 16033
+ 571 0
= 16035 283
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
imp 7886 16040
imp 16041 89
spec 15983 0 1772
spec 220 112 1772
mp 7886 1772 16044
* 283 193
+ 16046 0
= 16047 168
spec 16037 193 1772
+ 10974 0
= 16050 1
+ 288 283
= 10819 1
+ 64 1
+ 64 168
= 16054 16055
= 1 561
= 1 168
refl 6
law 16059
subst 16058 6 283 1772 16060
refl 283
law 16062
subst 16057 283 6 16061 16063
+ 58 6
refl 16065
law 16066
subst 16056 6 283 16064 16067
subst 16053 16013 168 16026 16068
mulS 283 1
law 16070
add0 16046
law 16072
subst 16051 16046 16052 16071 16073
subst 16051 16052 168 16069 16074
mp 16048 16049 16075
intro 16076
mp 16039 16045 16077
intro 16078
mp 16042 16043 16079
intro 16080
mp 15985 1772 16081
intro 16082
mp 15987 16034 16083
intro 16084
dne 16085
mp 15985 1772 16086
intro 16087
gen 16088
mp 292 15974 16089
intro 16090
dne 16091
intro 16092
mp 295 1772 10709
intro 16094
dne 16095
mp 287 16093 16096
mp 15968 1772 16097
intro 16098
gen 16099
mp 298 1772 16100
intro 16101
dne 16102
intro 16103
gen 16104
mp 15912 15957 16105
gen 16106
mp 301 15900 16107
intro 16108
= 8 283
imp 16110 89
all 16111
imp 16112 89
imp 16113 268
imp 229 16114
all 16115
imp 16116 272
imp 16117 89
imp 16118 89
imp 229 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 280 16124
all 16125
= 8 0
imp 16127 89
all 16128
imp 16129 89
imp 16130 268
imp 229 16131
all 16132
imp 16133 200
imp 16134 89
imp 16135 89
imp 229 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
ind 280
= 59 168
imp 16143 89
all 16144
imp 16145 89
imp 16130 16146
imp 229 16147
all 16148
imp 102 89
imp 16149 16150
imp 16151 89
imp 16152 89
imp 220 16153
imp 16154 89
spec 16139 193 1772
= 216 0
imp 16157 89
all 16158
imp 16159 89
spec 181 0 1772
spec 7367 1 7368
spec 7366 0 16162
mp 229 16163 1772
mp 16130 16164 1772
mp 16160 16161 16165
intro 16166
dne 16167
intro 16168
intro 16169
gen 16170
mp 16149 1772 16171
mp 102 16172 10359
intro 16173
mp 16152 15938 16174
intro 16175
mp 16155 16156 16176
intro 16177
mp 16141 16142 16178
= 8 561
imp 16180 89
all 16181
imp 16182 89
imp 16183 268
imp 229 16184
all 16185
imp 635 89
imp 16186 16187
imp 16188 89
imp 16189 89
imp 229 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
* 5 168
= 216 16196
imp 16197 89
all 16198
imp 16199 89
* 17 283
= 59 16201
imp 16202 89
all 16203
imp 16204 89
imp 16113 16205
imp 229 16206
all 16207
= 113 16196
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 16208 16213
imp 16214 89
imp 16215 89
imp 16200 16216
imp 16217 89
spec 16193 15478 1772
spec 236 1 1772
spec 235 6 16220
mp 229 16221 1772
spec 220 5 1772
mp 7362 16222 16223
mp 16200 1772 16224
imp 16058 89
= 70 112
imp 16227 89
all 16228
imp 16229 89
= 70 148
imp 16231 89
all 16232
imp 16233 89
imp 16230 16234
spec 249 1 1772
spec 248 5 16236
spec 16235 168 16237
imp 363 416
imp 229 16239
spec 16240 1 1772
mp 229 16241 1772
spec 251 17 13537
spec 209 168 11071
mp 16113 16244 1772
mp 16226 16245 1772
mp 287 16243 16246
mp 264 16242 16247
mp 268 16238 16248
mp 16205 1772 16249
intro 16250
= 64 16196
spec 16203 5 1772
= 870 16201
subst 2600 1 168 1772 2620
* 1 283
= 288 16256
spec 66 168 1772
spec 16257 5 16258
subst 16254 168 1 16255 16259
mp 16252 16253 16260
intro 16261
mp 16205 1772 16262
intro 16263
mp 16226 16251 16264
intro 16265
dne 16266
intro 16267
intro 16268
gen 16269
mp 16208 1772 16270
= 8 16196
imp 16272 89
all 16273
imp 16274 89
spec 9604 1 9605
spec 11227 15478 16276
mp 121 16277 1772
spec 259 1 1772
spec 258 6 16279
mp 7362 16280 16223
mp 16275 16278 16281
mp 16212 16271 16282
intro 16283
mp 16215 16225 16284
intro 16285
mp 16218 16219 16286
intro 16287
intro 16288
mp 121 1772 1772
intro 16290
intro 16291
mp 273 1772 16292
intro 16293
dne 16294
mp 121 16289 16295
intro 16296
mp 271 1772 1772
intro 16298
intro 16299
mp 273 1772 16300
intro 16301
dne 16302
mp 271 16297 16303
intro 16304
mp 274 1772 1772
intro 16306
intro 16307
mp 276 1772 16308
intro 16309
dne 16310
mp 274 16305 16311
intro 16312
mp 276 1772 9757
intro 16314
dne 16315
mp 229 16313 16316
intro 16317
mp 277 16318 1772
mp 16195 1772 16319
intro 16320
gen 16321
mp 279 1772 16322
intro 16323
dne 16324
intro 16325
gen 16326
mp 16126 16179 16327
gen 16328
mp 282 16109 16329
intro 16330
+ 1842 1
= 16332 69
imp 16333 89
all 16334
imp 16335 89
= 25 1842
imp 16337 89
all 16338
imp 16339 89
= 113 12539
imp 16341 89
all 16342
imp 16343 89
+ 12539 1
= 16345 5
imp 16346 89
all 16347
imp 16348 89
imp 16349 121
imp 16344 16350
spec 11228 1839 11229
spec 16351 59 16352
= 5 1839
spec 11078 1839 11079
= 1 1842
refl 1839
law 16357
subst 16356 1839 5 1881 16358
mp 16354 16355 16359
mp 16340 16353 16360
= 16345 148
imp 16362 89
all 16363
imp 16364 89
imp 229 16365
imp 13349 16366
= 147 900
imp 16368 89
all 16369
imp 16370 89
imp 108 16371
imp 5625 16372
all 16373
+ 5708 1
= 16375 148
imp 16376 89
all 16377
imp 16378 89
imp 108 16379
imp 7928 16380
all 16381
all 16382
spec 157 5 1772
spec 16383 5 16384
spec 16374 51 16385
spec 16367 1 16386
mp 9788 16387 9790
mp 229 16388 1772
mp 16336 16361 16389
intro 16390
gen 16391
gen 16392
mp 260 16331 16393
intro 16394
+ 3050 1
= 16396 1907
imp 16397 89
all 16398
imp 16399 89
= 3105 18
imp 16401 89
all 16402
imp 16403 89
imp 16404 11225
all 16405
spec 166 5 1772
spec 16406 1 16407
spec 164 51 16408
= 169 1907
imp 16410 89
all 16411
imp 16412 89
= 16396 168
imp 16414 89
all 16415
imp 16416 89
+ 3055 1
= 16418 283
imp 16419 89
all 16420
imp 16421 89
= 16418 5
imp 16423 89
all 16424
imp 16425 89
imp 3761 16426
imp 16422 16427
+ 3092 1
= 16429 17
imp 16430 89
all 16431
imp 16432 89
= 16429 5
imp 16434 89
all 16435
imp 16436 89
imp 108 16437
imp 16433 16438
all 16439
spec 125 1907 1772
spec 16440 6 16441
spec 16428 1905 16442
= 1907 6
imp 14262 16426
spec 110 1907 1772
spec 16445 6 16446
subst 16058 6 1946 14277 16060
subst 14262 1946 6 16448 14260
mp 16444 16447 16449
mp 16417 16443 16450
= 7 1907
imp 16452 89
all 16453
imp 16454 89
imp 186 3761
imp 7944 16456
spec 5201 193 5202
spec 16457 1905 16458
mp 173 16459 1772
= 193 1905
imp 14287 186
spec 110 193 1772
spec 16462 1905 16463
subst 14288 1905 216 1911 14301
subst 14287 216 1905 16465 14303
mp 16461 16464 16466
mp 16455 16460 16467
mp 16413 16451 16468
mp 16400 16409 16469
intro 16470
gen 16471
gen 16472
mp 253 16395 16473
intro 16474
= 2932 348
imp 16476 89
all 16477
imp 16478 89
* 112 64
= 16480 69
spec 16477 64 1772
* 127 1812
= 16483 1
* 238 5
* 900 17
= 16486 870
refl 16485
law 16488
subst 16487 238 17 1772 16489
= 1 16486
spec 2963 5 2970
subst 16491 16485 16480 16492 16489
subst 16484 16485 69 16490 16493
mp 16481 16482 16494
intro 16495
mp 16479 1772 16496
intro 16497
gen 16498
mp 241 1772 16499
intro 16500
dne 16501
intro 16502
gen 16503
gen 16504
gen 16505
mp 250 16475 16506
intro 16507
+ 13821 1
= 16509 69
imp 16510 89
all 16511
imp 16512 89
= 216 13821
imp 16514 89
all 16515
imp 16516 89
= 16509 5
imp 16518 89
all 16519
imp 16520 89
imp 16521 229
imp 16517 16522
spec 7367 13821 7368
spec 16523 59 16524
= 51 13821
imp 8294 229
spec 110 51 1772
spec 16527 13821 16528
= 1 13821
refl 13821
law 16531
subst 16530 13821 51 13836 16532
mp 16526 16529 16533
mp 16517 16525 16534
= 16509 148
imp 16536 89
all 16537
imp 16538 89
imp 229 16539
imp 493 16540
= 11284 900
imp 16542 89
all 16543
imp 16544 89
imp 108 16545
imp 359 16546
all 16547
spec 11299 5 11300
spec 16548 51 16549
spec 16541 1 16550
mp 225 16551 1772
mp 229 16552 1772
mp 16513 16535 16553
intro 16554
intro 16555
gen 16556
gen 16557
mp 237 16508 16558
intro 16559
gen 7375
mp 221 16560 16561
intro 16562
spec 5201 1 5202
spec 13304 5 16564
spec 4003 1 4004
mp 108 16566 1772
mp 187 16567 1772
mp 186 16565 16568
mp 204 16569 1772
mp 9833 9834 16570
intro 16571
dne 16572
intro 16573
intro 16574
gen 16575
gen 16576
mp 215 16563 16577
intro 16578
mp 192 15793 1772
= 562 112
imp 16581 89
all 16582
imp 16583 89
spec 16582 1 1772
+ 561 5
= 16586 1
= 1 133
refl 135
law 16589
subst 16588 135 17 1772 16590
subst 985 17 135 16591 4847
= 16586 128
+ 51 3051
+ 112 193
+ 127 6
= 1 16596
= 16596 1
+ 127 1946
= 16599 1
+ 51 3104
= 16601 216
spec 12114 1 12115
refl 3083
law 16604
subst 16602 113 3051 16603 16605
+ 127 216
+ 51 128
= 16607 16608
spec 12126 51 12127
spec 16609 1 16610
subst 16600 3083 16594 16606 16611
= 16596 128
refl 16595
law 16614
subst 16613 193 216 14303 16615
subst 16598 3082 16594 16612 16616
subst 16597 16595 16594 16617 16615
+ 3022 1
+ 3080 5
= 16620 1
+ 3080 1
= 16622 16608
spec 13704 112 13705
spec 16623 1 16624
subst 16621 3083 16594 16606 16625
= 16586 13
refl 665
law 16628
subst 16627 283 3022 12713 16629
subst 16587 16619 16594 16626 16630
subst 16587 16594 16595 16618 16631
subst 16593 193 5 15033 16632
subst 16587 135 17 16592 16633
mp 13299 16585 16634
intro 16635
mp 16584 1772 16636
intro 16637
gen 16638
mp 196 16580 16639
intro 16640
dne 16641
mp 13302 1772 16642
intro 16643
= 112 113
subst 16645 0 1 15796 2663
subst 5458 25 5 1772 16646
mp 37 1772 16647
intro 16648
dne 16649
mp 13302 1772 16650
intro 16651
mp 192 16644 16652
intro 16653
dne 16654
mp 13302 1772 16655
intro 16656
gen 16657
mp 107 1772 16658
intro 16659
dne 16660
intro 16661
intro 16662
gen 16663
gen 16664
mp 211 16579 16665
intro 16666
imp 186 89
= 8 168
imp 16669 89
all 16670
imp 16671 89
imp 16668 16672
all 16673
imp 206 16674
all 16675
imp 97 89
imp 16677 16130
all 16678
ind 206
mp 97 1772 7374
intro 16681
dne 16682
intro 16683
gen 16684
mp 16679 16680 16685
= 25 283
imp 16687 89
all 16688
imp 16689 89
spec 175 1 1772
spec 174 17 16691
imp 16187 363
spec 16693 1 1772
imp 635 7908
spec 175 17 1772
spec 16695 1 16696
mp 121 16697 1772
subst 5198 193 5 15033 16698
mp 13302 1772 16699
intro 16700
mp 272 16694 16701
mp 264 16692 16702
subst 16183 193 5 15033 16703
mp 16690 1772 16704
intro 16705
gen 16706
mp 196 16580 16707
intro 16708
dne 16709
mp 16672 1772 16710
intro 16711
spec 97 6 1772
subst 16113 0 1 15796 16713
mp 16672 1772 16714
intro 16715
mp 192 16712 16716
intro 16717
dne 16718
intro 16719
gen 16720
intro 16721
gen 16722
mp 16676 16686 16723
mp 207 16667 16724
intro 16725
= 193 0
imp 16727 89
= 6 193
imp 16729 89
all 16730
imp 16731 89
imp 16728 16732
imp 198 16733
all 16734
= 0 0
imp 16736 89
= 0 193
imp 16738 89
all 16739
imp 16740 89
imp 16737 16741
ind 198
mp 16736 1772 7603
intro 16744
dne 16745
intro 16746
mp 16742 16743 16747
= 193 193
spec 16730 1 1772
refl 193
law 16751
mp 16749 16750 16752
intro 16753
intro 16754
intro 16755
gen 16756
mp 16735 16748 16757
mp 199 16726 16758
intro 16759
mp 186 16565 1772
spec 110 1 1772
spec 109 5 16762
subst 2934 5 1 1772 2936
mp 2600 16763 16764
mp 204 16761 16765
mp 9833 9834 16766
intro 16767
intro 16768
gen 16769
gen 16770
mp 190 16760 16771
intro 16772
nz 1
law 16774
+ 5 193
= 16776 14263
+ 1 6
= 16778 7216
= 6 0
imp 16779 16780
+ 1 168
= 16782 13
= 168 5
imp 16783 16784
all 16785
spec 46 193 1772
spec 16786 0 16787
spec 16781 5 16788
+ 17 6
= 16790 1
= 1 2656
refl 14263
law 16793
subst 16792 14263 5 14267 16794
subst 14244 5 14263 16795 1772
+ 17 1946
= 16797 1
+ 17 216
= 16799 14253
spec 1834 51 1835
spec 16800 1 16801
subst 16798 1900 14241 14251 16802
= 16790 25
refl 16776
law 16805
subst 16804 193 216 14303 16806
subst 16791 1899 14241 16803 16807
subst 16791 14241 7 14282 16808
subst 16791 7 14263 16796 16809
mp 16777 16789 16810
mp 16727 16775 16811
mp 89 1772 16812
intro 16813
gen 16814
mp 179 1772 16815
intro 16816
dne 16817
intro 16818
gen 16819
mp 182 16773 16820
intro 16821
spec 7942 1 1772
+ 283 5
= 16824 193
= 1 135
refl 25
law 16827
subst 16826 25 5 1772 16828
subst 2934 5 25 16829 2936
= 16824 1
+ 51 42
s 25
s 135
= 1 16834
= 16834 1
+ 42 51
+ 1186 51
= 16838 1
+ 1 3020
spec 1901 17 1903
+ 1 3050
+ 5 3055
= 16843 8
refl 16842
law 16845
subst 16844 3050 3020 3054 16846
+ 1186 1
= 16848 1832
spec 22 17 1918
spec 16849 51 16850
subst 16839 16842 16840 16847 16851
subst 16839 16840 16832 16841 16852
s 42
= 1 16838
+ 42 0
s 16856
+ 1186 0
s 16858
= 16859 193
add0 42
law 16861
refl 16857
law 16863
subst 16860 16856 42 16862 16864
addS 42 0
law 16866
subst 16839 16857 16854 16865 16867
refl 16837
law 16869
subst 16855 16837 16854 16868 16870
= 16834 193
spec 3052 1 3053
refl 16833
law 16874
subst 16872 25 42 16873 16875
subst 16836 16854 16837 16871 16876
subst 16836 16837 16832 16853 16877
subst 16835 16833 16832 16878 16875
+ 3022 5
= 16880 1
+ 51 135
= 16882 216
refl 14253
law 16884
subst 16883 25 42 16873 16885
= 16619 3083
spec 13704 17 13705
spec 16887 1 16888
subst 16881 14253 16832 16886 16889
= 16824 13
refl 169
law 16892
subst 16891 168 3020 3070 16893
subst 16831 14252 16832 16890 16894
subst 16831 16832 16833 16879 16895
subst 16825 25 5 16830 16896
mp 170 16823 16897
intro 16898
mp 7944 1772 16899
intro 16900
gen 16901
mp 107 1772 16902
intro 16903
dne 16904
intro 16905
gen 16906
gen 16907
mp 176 16822 16908
intro 16909
spec 130 1 1772
+ 113 5
= 16912 18
= 3105 113
= 3104 112
imp 16914 16915
= 9299 8
= 9298 5
imp 16917 16918
all 16919
spec 40 113 1772
spec 16920 17 16921
spec 16916 5 16922
+ 3104 17
= 16924 1
+ 1 1186
+ 133 5
= 1 16927
= 16927 1
+ 3015 5
= 16930 1
+ 5 3051
spec 32 112 11983
+ 17 3104
= 16934 25
refl 1832
law 16936
subst 16935 113 3051 16603 16937
+ 3015 1
+ 17 128
= 16939 16940
spec 11650 112 11651
spec 16941 1 16942
subst 16931 1832 16932 16938 16943
subst 16931 16932 16926 16933 16944
= 16927 13
spec 12114 5 12115
refl 159
law 16948
subst 16946 135 1186 16947 16949
subst 16929 16848 16926 16945 16950
subst 16928 159 16926 16951 16949
+ 3051 5
+ 6103 17
= 16954 1
+ 1 135
+ 5 133
= 16957 8
refl 16956
law 16959
subst 16958 135 1186 16947 16960
+ 6103 1
= 16962 3086
spec 22 112 1918
spec 16963 5 16964
subst 16955 16956 16926 16961 16965
= 16924 42
refl 16912
law 16968
subst 16967 113 3051 16603 16969
subst 16925 16953 16926 16966 16970
subst 16925 16926 159 16952 16971
subst 16925 159 18 1772 16972
mp 16913 16923 16973
mp 114 16911 16974
intro 16975
mp 132 1772 16976
intro 16977
gen 16978
mp 162 1772 16979
intro 16980
dne 16981
intro 16982
gen 16983
gen 16984
gen 16985
mp 167 16910 16986
intro 16987
= 7743 146
imp 16989 89
all 16990
imp 16991 89
+ 2859 1
= 16993 1580
imp 16994 89
all 16995
imp 16996 89
+ 12336 2932
+ 1580 16998
= 16999 146
spec 16995 16998 1772
+ 3492 64
+ 2859 17002
= 17003 1418
= 1 11538
refl 475
law 17006
subst 17005 475 127 1772 17007
subst 8062 127 475 17008 8064
* 11538 5
+ 3492 17010
+ 2859 17011
* 11538 1
= 17012 17013
= 1 3104
refl 113
law 17016
subst 17015 113 17 1772 17017
subst 985 17 113 17018 4847
= 17012 1
+ 12336 1511
+ 2699 17021
+ 64 17022
* 475 113
* 11538 3104
= 1 17025
= 17025 1
+ 5 364
* 17028 3051
+ 17 512
* 17030 6103
= 17031 1
+ 64 12336
+ 2699 1511
+ 17033 17034
+ 1812 3492
+ 1268 3368
+ 17036 17037
= 17038 1
+ 12336 17034
+ 64 17040
+ 3492 17037
+ 1812 17042
= 17043 1820
+ 3492 11621
+ 1268 13689
= 17045 17046
spec 14707 2699 14708
spec 17047 1511 17048
refl 17041
law 17050
subst 17044 17040 17022 17049 17051
+ 17036 1
+ 1812 13689
= 17053 17054
spec 12486 12336 12487
spec 17055 17034 17056
subst 17039 17041 17023 17052 17057
* 5 3051
* 364 3051
+ 17059 17060
* 17 6103
* 512 6103
+ 17062 17063
= 17064 1
+ 17033 17060
+ 17036 17063
= 17067 17053
= 17063 1
+ 5794 1580
+ 7473 2859
= 17071 1
+ 2699 1580
+ 1268 2859
= 17074 11621
spec 12197 112 12198
refl 17073
law 17077
subst 17075 1580 1511 17076 17078
+ 1 2859
= 17071 17080
refl 17070
law 17082
subst 17081 5794 2699 12199 17083
subst 17072 17073 17034 17079 17084
* 512 8
+ 7473 12196
= 17086 17087
* 519 8
+ 1204 14851
= 17089 17090
all 17091
spec 74 364 1772
spec 17092 1 17093
spec 17088 112 17094
subst 17069 17070 17034 17085 17095
refl 17066
law 17097
subst 17068 17060 17034 17096 17098
+ 1 17063
= 17064 17100
= 17062 1
+ 59 12336
+ 69 3492
= 17104 14544
refl 17103
law 17106
subst 17105 59 64 1858 17107
spec 72 112 1873
subst 17102 17103 17033 17108 17109
refl 17061
law 17111
subst 17101 17059 17033 17110 17112
subst 17065 17066 17035 17099 17113
* 17030 1
+ 70 12196
= 17115 17116
spec 1997 364 1998
spec 17117 3051 17118
subst 17032 17061 17035 17114 17119
subst 17032 17035 17023 17058 17120
* 17028 113
* 17030 3104
= 17123 17115
refl 17122
law 17125
subst 17124 113 3051 16603 17126
* 1 3104
= 17025 17128
spec 11839 5 11840
refl 17024
law 17131
subst 17129 475 17028 17130 17132
subst 17027 17122 17029 17127 17133
subst 17027 17029 17023 17121 17134
subst 17026 17024 17023 17135 17132
+ 2699 12336
+ 64 17137
+ 1511 17138
+ 1268 3492
+ 1812 17140
+ 3368 17141
= 17142 1
+ 1511 17137
+ 64 17144
+ 3368 17140
+ 1812 17146
= 17147 1820
= 17146 1
+ 1511 12336
+ 2699 17150
+ 3368 3492
+ 1268 17152
= 17153 11621
+ 3368 1
+ 1 3368
= 17155 17156
spec 15 1511 1772
spec 17157 12336 17158
refl 17151
law 17160
subst 17154 17150 17021 17159 17161
+ 3368 11621
+ 1268 17155
= 17163 17164
+ 3402 8
+ 3402 1
+ 5 17167
= 17166 17168
all 17169
spec 34 1511 1772
spec 17170 2699 17171
spec 17165 12336 17172
subst 17149 17151 17022 17162 17173
refl 17145
law 17175
subst 17148 17144 17022 17174 17176
+ 3368 1820
+ 1812 17155
= 17178 17179
spec 17170 64 17171
spec 17180 17137 17181
subst 17143 17145 17023 17177 17182
* 475 1
+ 12336 17184
+ 1511 17185
+ 3368 17011
= 17187 17155
= 17011 1
+ 64 2699
+ 12336 17190
+ 1812 1268
+ 3492 17192
= 17193 1
+ 12336 2699
+ 64 17195
+ 3492 1268
+ 1812 17197
= 17198 1820
spec 14545 2699 14546
refl 17196
law 17201
subst 17199 17195 17137 17200 17202
+ 3492 1820
= 17204 17054
spec 14707 64 14708
spec 17205 2699 17206
subst 17194 17196 17138 17203 17207
= 17011 13689
= 17010 1
* 17028 1
* 17030 5
= 17212 1
+ 59 5794
+ 69 7473
= 17215 1
+ 64 5794
+ 1812 7473
= 17218 1820
refl 17217
law 17220
subst 17219 5794 2699 12199 17221
= 17215 12203
refl 17214
law 17224
subst 17223 59 64 1858 17225
subst 17216 17217 17190 17222 17226
spec 17117 1 17118
subst 17213 17214 17190 17227 17228
= 17010 64
refl 17184
law 17231
subst 17230 475 17028 17130 17232
subst 17210 17211 17190 17229 17233
refl 17185
law 17235
subst 17209 17184 17190 17234 17236
subst 17189 17191 17138 17208 17237
refl 17186
law 17239
subst 17188 17185 17138 17238 17240
+ 1 17011
= 17012 17242
+ 1580 17185
refl 17244
law 17245
subst 17243 1580 1511 17076 17246
subst 17020 17186 17139 17241 17247
subst 17020 17139 17023 17183 17248
subst 17020 17023 17024 17136 17249
subst 17014 113 17 17019 17250
subst 17004 475 127 17009 17251
mp 17000 17001 17252
intro 17253
mp 16997 1772 17254
intro 17255
gen 17256
mp 116 1772 17257
intro 17258
dne 17259
mp 16992 1772 17260
intro 17261
gen 17262
mp 131 1772 17263
intro 17264
dne 17265
intro 17266
intro 17267
gen 17268
gen 17269
gen 17270
gen 17271
mp 158 16988 17272
intro 17273
+ 3012 1
= 17275 133
imp 17276 89
all 17277
imp 17278 89
+ 1583 1
= 17280 3012
imp 17281 89
all 17282
imp 17283 89
+ 3012 8
= 17285 133
spec 17282 8 1772
+ 1583 18
= 17288 3051
+ 11538 1
= 17288 17290
= 17288 1
+ 5 3077
+ 1 17293
+ 475 113
+ 11538 3104
= 1 17296
= 17296 1
+ 17028 3051
+ 17030 6103
= 17300 1
+ 1 3077
+ 5 17302
spec 32 3077 11983
+ 364 3051
+ 5 17305
+ 512 6103
+ 17 17307
= 17308 25
= 17307 1
+ 1 3012
+ 5 1583
= 17312 8
spec 11839 112 11840
refl 17311
law 17315
subst 17313 3012 3077 17314 17316
+ 519 8
+ 5 5179
= 17318 17319
all 17320
spec 34 364 1772
spec 17321 1 17322
spec 3042 112 17323
subst 17310 17311 17302 17317 17324
refl 17306
law 17326
subst 17309 17305 17302 17325 17327
+ 17030 1
+ 17 3040
= 17329 17330
spec 11650 364 11651
spec 17331 3051 17332
subst 17301 17306 17303 17328 17333
subst 17301 17303 17294 17304 17334
+ 17028 113
+ 17030 3104
= 17337 17329
refl 17336
law 17339
subst 17338 113 3051 16603 17340
+ 1 3104
= 17296 17342
refl 17295
law 17344
subst 17343 475 17028 17130 17345
subst 17298 17336 17299 17341 17346
subst 17298 17299 17294 17335 17347
subst 17297 17295 17294 17348 17345
+ 3077 13
+ 127 512
+ 17351 11700
= 17352 1
+ 1 17028
+ 112 17354
+ 5 17030
+ 127 17356
= 17357 1
+ 112 17028
+ 1 17359
+ 127 17030
+ 5 17361
= 17362 8
+ 127 25
= 17364 16940
spec 12126 5 12127
spec 17365 364 17366
refl 17360
law 17368
subst 17363 17359 17293 17367 17369
spec 3087 17028 12134
subst 17358 17360 17294 17370 17371
+ 364 13
+ 112 17373
+ 512 11700
+ 127 17375
= 17376 128
= 17375 1
+ 1 475
+ 5 11538
= 17380 8
refl 17379
law 17382
subst 17381 475 17028 17130 17383
spec 3042 5 17323
subst 17378 17379 17354 17384 17385
refl 17374
law 17387
subst 17377 17373 17354 17386 17388
+ 17351 1
+ 127 3040
= 17390 17391
+ 475 1
= 17393 12123
all 17394
spec 23 112 1772
spec 17395 364 17396
spec 17392 13 17397
subst 17353 17374 17355 17389 17398
subst 17353 17355 17294 17372 17399
+ 3077 8
+ 17351 18
= 17402 17390
refl 17401
law 17404
subst 17403 8 13 11929 17405
+ 1 18
= 17288 17407
refl 17285
law 17409
subst 17408 3012 3077 17314 17410
subst 17292 17401 17350 17406 17411
subst 17292 17350 17294 17400 17412
subst 17292 17294 17295 17349 17413
subst 17291 113 17 17019 17414
subst 17289 475 127 17009 17415
mp 17286 17287 17416
intro 17417
mp 17284 1772 17418
intro 17419
gen 17420
mp 116 1772 17421
intro 17422
dne 17423
mp 17279 1772 17424
intro 17425
gen 17426
mp 131 1772 17427
intro 17428
dne 17429
intro 17430
intro 17431
gen 17432
gen 17433
gen 17434
gen 17435
mp 145 17274 17436
intro 17437
= 3085 17
spec 7926 8 1772
+ 364 18
= 17441 1
= 17441 13
= 1 9298
subst 17444 3104 112 1772 9424
refl 112
law 17446
subst 13496 112 3104 17445 17447
+ 1 6103
+ 9298 5
= 1 17450
= 17450 1
+ 9608 5
= 17453 1
+ 5 8051
spec 32 127 11983
+ 17 475
= 17457 25
spec 3030 1 3031
refl 3086
law 17460
subst 17458 128 8051 17459 17461
+ 9608 1
+ 17 3028
= 17463 17464
spec 11650 127 11651
spec 17465 1 17466
subst 17454 3086 17455 17462 17467
subst 17454 17455 17449 17456 17468
= 17450 13
spec 3030 5 3031
refl 3105
law 17472
subst 17470 3104 6103 17471 17473
subst 17452 16962 17449 17469 17474
subst 17451 3105 17449 17475 17473
+ 127 13
+ 364 11700
= 17478 1
+ 5 9298
= 17480 8
refl 17342
law 17482
subst 17481 3104 6103 17471 17483
spec 3043 1 3044
spec 12125 5 17485
subst 17479 17342 17449 17484 17486
= 17441 3028
refl 3085
law 17489
subst 17488 8 13 11929 17490
subst 17442 17477 17449 17487 17491
subst 17442 17449 3105 17476 17492
subst 17443 3104 112 17448 17493
subst 17442 113 17 17019 17494
mp 17439 17440 17495
intro 17496
mp 7928 1772 17497
intro 17498
gen 17499
mp 116 1772 17500
intro 17501
dne 17502
mp 11225 1772 17503
intro 17504
gen 17505
mp 116 1772 17506
intro 17507
dne 17508
intro 17509
intro 17510
gen 17511
gen 17512
gen 17513
mp 126 17438 17514
intro 17515
= 14263 1
spec 106 0 1772
= 2656 1
subst 17519 5 1 1772 14267
mp 17517 17518 17520
intro 17521
intro 17522
gen 17523
gen 17524
mp 111 17516 17525
intro 17526
= 1905 193
spec 100 51 1772
= 1 6
subst 17530 193 216 14303 16752
subst 14289 216 193 17531 1911
mp 17528 17529 17532
intro 17533
gen 17534
mp 103 17527 17535
intro 17536
spec 95 1 1772
spec 3 1 1772
mp 3 17538 17539
intro 17540
gen 17541
mp 98 17537 17542
intro 17543
= 7216 1
spec 90 0 1772
mp 17545 17546 14293
intro 17547
gen 17548
mp 93 17544 17549
intro 17550
* 69 193
* 5 193
* 17 17553
= 17552 17554
imp 84 17555
all 17556
* 59 0
* 1 0
* 5 17559
= 17558 17560
ind 84
* 69 0
= 17563 1
* 5 0
* 17 0
= 17566 70
= 1 17565
mul0 1
law 17569
refl 17559
law 17571
subst 17568 17559 0 17570 17572
refl 17565
law 17574
subst 17567 0 17559 17573 17575
= 1 17566
mul0 5
law 17578
subst 17577 17565 0 17579 17575
subst 5734 17565 17560 17576 17580
mul0 59
law 17582
subst 17564 0 17560 17581 17583
mp 17561 17562 17584
* 348 6
= 17586 1
+ 82 69
* 348 5
+ 17589 348
= 17590 1
+ 83 69
+ 14956 348
= 17593 1
+ 59 5
* 17 17595
+ 69 17
* 112 17597
= 17598 238
* 17 6
= 1 17600
mulS 5 1
law 17602
refl 17553
law 17604
subst 17601 17553 17595 17603 17605
refl 17596
law 17607
subst 17599 17595 17553 17606 17608
= 1 17598
* 112 957
+ 14956 238
= 17611 17612
spec 12552 59 12553
spec 17613 5 17614
subst 17610 17596 17592 17615 17608
subst 17594 17596 17554 17609 17616
= 17590 14046
refl 17588
law 17619
subst 17618 82 83 1772 17620
subst 17591 17592 17554 17617 17621
mulS 69 1
law 17623
subst 17587 17588 17554 17622 17624
intro 17625
gen 17626
mp 17557 17585 17627
gen 17628
gen 17629
mp 87 17551 17630
intro 17631
+ 112 17
* 17633 5
= 17634 1
* 1 18
* 5 17633
= 17637 1
+ 870 64
+ 12336 1812
= 17640 1
+ 70 64
+ 148 1812
= 17643 939
spec 66 1 1772
spec 65 5 17645
refl 17642
law 17647
subst 17644 64 59 17646 17648
+ 1 1812
= 17640 17650
spec 65 17 17645
refl 17639
law 17653
subst 17651 870 70 17652 17654
subst 17641 17642 77 17649 17655
* 5 113
+ 12336 59
= 17657 17658
spec 73 17 11784
spec 17659 5 17660
subst 17638 17639 77 17656 17661
* 17633 1
* 1 17633
= 17663 17664
spec 66 18 1772
spec 17665 1 17666
subst 17635 17636 77 17662 17667
gen 17668
gen 17669
gen 17670
mp 81 17632 17671
intro 17672
* 17 16776
* 17 193
+ 69 17675
= 17674 17676
imp 72 17677
all 17678
* 5 7216
+ 59 17565
= 17680 17681
ind 72
* 17 14263
= 17684 1
= 69 1
+ 59 0
+ 69 0
= 17688 957
refl 17687
law 17690
subst 17689 0 17565 17580 17691
= 1 17688
add0 59
law 17694
subst 17693 17687 59 17695 17691
subst 17686 17687 17681 17692 17696
= 17684 70
refl 17680
law 17699
subst 17698 7216 1 14293 17700
subst 17685 59 17681 17697 17701
mp 17682 17683 17702
* 112 16790
= 17704 1
* 17 9
s 18
* 112 17707
= 17708 1
+ 68 17
* 112 18
+ 17711 112
= 17712 1
+ 71 17
+ 348 148
+ 17715 112
= 17716 1
+ 70 17
+ 69 17718
+ 148 112
+ 348 17720
= 17721 926
* 112 6
= 1 17723
mulS 17 1
law 17725
refl 17675
law 17727
subst 17724 17675 17718 17726 17728
refl 17719
law 17730
subst 17722 17718 17675 17729 17731
+ 17715 1
+ 348 939
= 17733 17734
+ 7729 1
+ 890 8
= 17736 17737
all 17738
spec 23 69 1772
spec 17739 70 17740
spec 17735 17 17741
subst 17717 17719 17676 17732 17742
= 17712 3051
refl 17710
law 17745
subst 17744 68 71 1772 17746
subst 17713 17714 17676 17743 17747
mulS 17 8
law 17749
subst 17709 17710 17676 17748 17750
= 17704 238
addS 5 1
law 17753
refl 17674
law 17755
subst 17752 16776 9 17754 17756
subst 17705 17706 17676 17751 17757
intro 17758
gen 17759
mp 17679 17703 17760
gen 17761
gen 17762
mp 75 17673 17763
intro 17764
= 17553 15816
imp 65 17766
all 17767
= 17559 48
ind 65
= 17565 1
* 0 5
= 1 17772
spec 49 1 1772
refl 48
law 17775
subst 17773 48 0 17774 17776
subst 17771 0 48 17777 17570
mp 17769 17770 17778
= 17600 1
= 17597 1
* 6 17
= 1 17782
spec 62 1 1772
spec 61 5 17784
refl 15816
law 17786
subst 17783 15816 1796 17785 17787
= 17597 42
refl 17595
law 17790
subst 17789 59 64 1772 17791
subst 17781 1796 15816 17788 17792
subst 17780 17595 15816 17793 17603
intro 17794
gen 17795
mp 17768 17779 17796
gen 17797
mp 67 17765 17798
intro 17799
* 6 193
+ 17553 193
= 17801 17802
imp 61 17803
all 17804
+ 17559 0
= 15939 17806
ind 61
= 15943 1
+ 17565 0
= 1 17810
add0 17559
law 17812
refl 17806
law 17814
subst 17811 17806 17559 17813 17815
subst 5734 17559 17806 17816 17573
subst 17809 0 17806 17817 15947
mp 17807 17808 17818
* 168 6
= 17820 1
+ 7957 168
= 17822 1
+ 60 6
+ 69 5
+ 17825 168
= 17826 1
+ 60 5
s 17828
+ 17825 17
s 17830
= 17831 1
+ 17595 1
s 17833
+ 17597 5
s 17835
= 17836 1
+ 17595 193
+ 17597 6
= 17839 16778
refl 17838
law 17841
subst 17840 17595 17553 17606 17842
= 1 17839
addS 17595 1
law 17845
subst 17844 17838 17834 17846 17842
subst 17837 17838 17802 17843 17847
= 17831 193
+ 17825 1
+ 957 5
= 17850 17851
+ 445 1
+ 926 5
= 17853 17854
all 17855
spec 29 59 1772
spec 17856 1 17857
spec 17852 5 17858
refl 17829
law 17860
subst 17849 17828 17833 17859 17861
subst 17832 17834 17802 17848 17862
addS 60 5
law 17864
subst 17827 17829 17802 17863 17865
= 17822 16782
subst 17867 58 60 1772 16067
subst 17823 17824 17802 17866 17868
mulS 6 1
law 17870
subst 17821 16065 17802 17869 17871
intro 17872
gen 17873
mp 17805 17819 17874
gen 17875
mp 63 17800 17876
intro 17877
* 51 193
= 17879 193
imp 56 17880
all 17881
* 51 0
= 17883 0
ind 56
mul0 51
law 17886
mp 17884 17885 17887
* 51 6
= 17889 1
+ 55 51
+ 1249 51
= 17892 1
+ 55 0
s 17894
+ 1249 0
s 17896
= 17897 1
s 55
= 1250 193
refl 17899
law 17901
subst 17900 55 1 1772 17902
= 17897 193
add0 55
law 17905
refl 17895
law 17907
subst 17904 17894 55 17906 17908
subst 17898 17899 193 17903 17909
addS 55 0
law 17911
subst 17893 17895 193 17910 17912
mulS 51 1
law 17914
subst 17890 17891 193 17913 17915
intro 17916
gen 17917
mp 17882 17888 17918
mp 57 17878 17919
intro 17920
= 1839 1
+ 17559 1
+ 17565 5
= 17924 1
= 17924 13
refl 17923
law 17927
subst 17926 17559 0 17570 17928
subst 17925 2 1 17539 17929
mulS 1 0
law 17931
subst 17922 17923 1 17930 17932
gen 17933
mp 54 17921 17934
intro 17935
* 0 193
= 17937 0
imp 49 17938
all 17939
* 0 0
= 17941 0
ind 49
mul0 0
law 17944
mp 17942 17943 17945
* 0 6
= 17947 1
+ 48 0
+ 17772 0
= 17950 1
add0 48
law 17952
subst 17951 48 0 1772 17953
mulS 0 1
law 17955
subst 17948 17949 0 17954 17956
intro 17957
gen 17958
mp 17940 17946 17959
mp 50 17936 17960
intro 17961
= 113 25
imp 17963 4835
= 128 8
imp 17965 7500
all 17966
spec 40 17 1772
spec 17967 5 17968
spec 17964 1 17969
= 135 1
spec 14 5 1910
subst 6487 13 8 17972 1772
subst 17971 42 8 17973 16873
mp 36 17970 17974
intro 17975
gen 17976
gen 17977
gen 17978
mp 47 17962 17979
intro 17980
+ 17 193
= 17982 16776
imp 17983 37
imp 38 17984
all 17985
= 14263 7216
imp 17987 104
ind 38
subst 17519 7216 1 14293 1772
subst 907 14263 1 17990 16795
intro 17991
mp 17988 17989 17992
= 16833 9
inj 25 8
law 17995
+ 112 6
= 17997 1
subst 17998 16776 9 17754 1772
= 1 17997
addS 17 1
law 18001
refl 17982
law 18003
subst 18000 17982 16833 18002 18004
subst 16836 17982 9 17999 18005
mp 17994 17996 18006
mp 36 1772 18007
intro 18008
intro 18009
gen 18010
mp 17986 17993 18011
gen 18012
gen 18013
mp 41 17981 18014
intro 18015
+ 112 18
= 18017 1
+ 17633 5
= 18019 1
+ 11700 1
+ 17 112
+ 18022 1
= 18023 12403
spec 11650 17 11651
spec 18024 1 18025
= 18019 13
spec 3052 5 3053
refl 19
law 18029
subst 18027 18 11700 18028 18030
subst 18020 18021 31 18026 18031
= 1 18019
+ 17633 1
= 18034 12402
spec 3107 5 3108
spec 18035 1 18036
subst 18033 19 20 18037 18030
subst 18018 19 31 18032 18038
gen 18039
gen 18040
gen 18041
mp 35 18016 18042
intro 18043
+ 17 13
+ 135 17
= 1 18046
spec 3107 1 3108
spec 11649 5 18048
refl 26
law 18050
subst 18047 26 18045 18049 18051
= 18017 113
refl 20
law 18054
subst 18053 8 13 11929 18055
subst 18018 18045 26 18052 18056
subst 18020 20 26 18057 18037
gen 18058
gen 18059
gen 18060
mp 30 18044 18061
intro 18062
+ 18 193
+ 17 16776
= 18064 18065
imp 21 18066
all 18067
+ 8 0
+ 5 7216
= 18069 18070
ind 21
+ 18 0
= 18073 1
= 18 25
= 1 14263
refl 7216
law 18077
subst 18076 7216 1 14293 18078
refl 8
law 18080
subst 18075 1 7216 18079 18081
add0 8
law 18083
subst 18074 8 18070 18082 18084
mp 18071 18072 18085
+ 17633 6
= 18087 1
s 19
s 18019
= 18090 1
s 20
s 18017
= 18093 1
+ 17 9
+ 112 17707
= 18096 113
= 1 16790
subst 18098 16776 9 17754 16806
refl 18095
law 18100
subst 18097 9 16776 18099 18101
= 1 18096
addS 17 8
law 18104
subst 18103 18095 18092 18105 18101
subst 18094 18095 18065 18102 18106
= 18090 193
refl 18089
law 18109
subst 18108 19 20 1772 18110
subst 18091 18092 18065 18107 18111
addS 18 1
law 18113
subst 18088 18089 18065 18112 18114
intro 18115
gen 18116
mp 18068 18086 18117
gen 18118
gen 18119
mp 24 18063 18120
intro 18121
= 16776 14236
imp 14 18123
all 18124
= 7216 2
ind 14
+ 0 5
= 1 18128
refl 2
law 18130
subst 18129 2 1 17539 18131
subst 17517 1 2 18132 14293
mp 18126 18127 18133
= 17707 1
s 13
= 1 14239
spec 11 1 1772
spec 10 5 18138
subst 18137 14236 18136 18139 14305
= 17707 193
refl 9
law 18142
subst 18141 8 13 1772 18143
subst 18135 18136 14236 18140 18144
subst 16791 9 14236 18145 17754
intro 18146
gen 18147
mp 18125 18134 18148
gen 18149
mp 16 18122 18150
intro 18151
+ 6 193
s 16776
= 18153 18154
imp 10 18155
all 18156
+ 193 0
= 18158 14290
ind 10
+ 6 0
= 18161 1
subst 16729 1 7216 18079 16752
add0 193
law 18164
subst 18162 193 14290 18163 18165
mp 18159 18160 18166
+ 168 6
= 18168 1
s 7
s 14242
= 18171 1
s 9
s 17707
= 18174 193
refl 18173
law 18176
subst 18175 9 16776 18099 18177
= 18171 193
refl 18170
law 18180
subst 18179 7 9 1772 18181
subst 18172 18173 18154 18178 18182
addS 6 1
law 18184
subst 18169 18170 18154 18183 18185
intro 18186
gen 18187
mp 18157 18167 18188
gen 18189
mp 12 18152 18190
intro 18191
+ 0 193
= 18193 193
imp 3 18194
all 18195
+ 0 0
= 18197 0
ind 3
add0 0
law 18200
mp 18198 18199 18201
+ 0 6
= 18203 1
s 2
s 18128
= 18206 193
refl 18205
law 18208
subst 18207 2 1 1772 18209
addS 0 1
law 18211
subst 18204 18205 193 18210 18212
intro 18213
gen 18214
mp 18196 18202 18215
mp 4 18192 18216"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ ((n5 * n10) + (n12 * n6))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + ((n5 * n10) + (n12 * n6)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ ((n11 * n5) + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + ((n11 * n5) + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n7 = (n8 * n6)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = ((Nat.succ (Nat.succ 0)) * n0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((n1 = n0) → ((n2 = 0) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (((n1 = n0) → ((n2 = (Nat.succ 0)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (n11 + n9)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + n9))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ ((n5 * n11) + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + ((n5 * n11) + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n7 = (n5 * n6))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 + n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 + n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + n1)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = (n2 * n3)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + ((n0 * (Nat.succ (Nat.succ 0))) * n1)) = (n0 * (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n6)))) → (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ ((n5 * n10) + (n12 * n6))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + ((n5 * n10) + (n12 * n6)))))) ∧ ((∃ n13 : Nat, (((Nat.succ ((n11 * n5) + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + ((n11 * n5) + n12))))))))))))) → (n7 = (n8 * n6)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((n1 = n0) ∧ (n2 = 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))))) → ((n1 = n0) ∧ (n2 = (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (n11 + n9)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + n9))))) ∧ ((∃ n12 : Nat, (((Nat.succ ((n5 * n11) + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + ((n5 * n11) + n10))))))))))))) → (n7 = (n5 * n6))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 + n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 + n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + n1)) * n6))) + n4)))))))) → (n4 = (n2 * n3)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((n0 + ((n0 * (Nat.succ (Nat.succ 0))) * n1)) = (n0 * (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))))))))) :=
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
