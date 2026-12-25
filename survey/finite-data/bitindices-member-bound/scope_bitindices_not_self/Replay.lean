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
+ 83 2
* 83 33
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 40 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
v n5
* 83 100
s 101
= 84 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 82
= 26 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
* 5 33
s 116
= 25 117
imp 118 10
all 119
imp 120 10
* 2 117
+ 122 14
= 40 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 121 128
imp 129 10
* 5 100
s 131
= 32 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 6
= 26 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
= 3 33
imp 146 10
all 147
imp 148 10
v n10
* 1 150
s 151
= 25 152
imp 153 10
all 154
imp 155 10
v n11
* 2 152
+ 158 14
= 157 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 156 164
imp 165 10
* 1 40
s 167
= 32 168
imp 169 10
all 170
imp 171 10
v n9
* 2 168
+ 174 6
= 173 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 172 180
imp 181 10
= 33 82
= 14 82
imp 183 184
= 84 40
imp 186 10
all 187
imp 188 10
= 32 173
imp 190 10
all 191
imp 192 10
* 40 0
+ 194 2
= 195 6
imp 196 10
imp 193 197
imp 198 10
imp 199 10
all 200
imp 201 10
imp 189 202
imp 203 10
imp 185 204
imp 205 10
= 6 2
imp 183 207
= 25 40
imp 209 10
all 210
imp 211 10
* 40 2
+ 213 14
= 214 6
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
imp 189 221
imp 222 10
imp 208 223
imp 224 10
* 40 4
+ 14 226
s 227
+ 228 2
s 100
s 230
v n12
* 231 232
s 233
= 229 234
imp 235 10
all 236
imp 237 10
v n13
* 2 234
+ 240 227
= 239 241
imp 242 10
all 243
imp 244 10
imp 245 10
imp 238 246
imp 247 10
* 231 150
s 249
= 32 250
imp 251 10
all 252
imp 253 10
* 2 250
+ 255 6
= 157 256
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
imp 263 10
imp 248 264
imp 265 10
imp 266 10
imp 225 267
imp 268 10
imp 269 10
imp 206 270
imp 271 10
imp 272 10
all 273
imp 274 10
imp 275 10
all 276
imp 277 10
imp 182 278
imp 166 279
imp 149 280
all 281
all 282
all 283
imp 284 207
imp 145 285
imp 130 286
imp 115 287
imp 99 288
all 289
all 290
all 291
all 292
all 293
all 294
all 295
all 296
* 83 0
s 298
= 84 299
imp 300 10
all 301
imp 302 10
* 2 299
+ 304 82
= 4 305
imp 306 10
all 307
imp 308 10
imp 309 10
imp 303 310
imp 311 10
= 25 4
imp 313 10
all 314
imp 315 10
* 24 100
s 317
= 32 318
imp 319 10
all 320
imp 321 10
* 2 318
+ 323 6
= 26 324
imp 325 10
all 326
imp 327 10
imp 328 10
imp 322 329
imp 330 10
* 83 6
+ 83 332
s 333
+ 334 2
s 24
* 336 100
s 337
= 335 338
imp 339 10
all 340
imp 341 10
* 2 338
+ 343 333
= 26 344
imp 345 10
all 346
imp 347 10
imp 348 10
imp 342 349
imp 350 10
imp 331 351
imp 316 352
all 353
all 354
= 2 6
imp 355 356
imp 64 357
imp 312 358
all 359
all 360
all 361
all 362
* 82 82
+ 2 364
= 365 2
all 366
* 83 26
s 368
= 84 369
imp 370 10
all 371
imp 372 10
* 2 369
+ 374 82
= 33 375
imp 376 10
all 377
imp 378 10
imp 379 10
imp 373 380
imp 381 10
* 83 4
s 383
= 84 384
imp 385 10
all 386
imp 387 10
* 2 384
+ 389 82
= 100 390
imp 391 10
all 392
imp 393 10
imp 394 10
imp 388 395
imp 396 10
* 1 26
s 398
= 25 399
imp 400 10
all 401
imp 402 10
* 2 399
+ 404 14
= 33 405
imp 406 10
all 407
imp 408 10
imp 409 10
imp 403 410
imp 411 10
* 1 4
s 413
= 32 414
imp 415 10
all 416
imp 417 10
* 2 414
+ 419 6
= 100 420
imp 421 10
all 422
imp 423 10
imp 424 10
imp 418 425
imp 426 10
= 3 26
imp 428 10
all 429
imp 430 10
* 1 173
s 432
= 25 433
imp 434 10
all 435
imp 436 10
* 2 433
+ 438 14
= 150 439
imp 440 10
all 441
imp 442 10
imp 443 10
imp 437 444
imp 445 10
* 1 33
s 447
= 32 448
imp 449 10
all 450
imp 451 10
* 2 448
+ 453 6
= 40 454
imp 455 10
all 456
imp 457 10
imp 458 10
imp 452 459
imp 460 10
+ 6 0
s 462
+ 463 2
s 5
* 465 150
s 466
= 464 467
imp 468 10
all 469
imp 470 10
* 2 467
+ 472 462
= 157 473
imp 474 10
all 475
imp 476 10
imp 477 10
imp 471 478
imp 479 10
s 83
* 481 6
+ 482 14
s 483
+ 484 2
* 465 40
s 486
= 485 487
imp 488 10
all 489
imp 490 10
* 2 487
+ 492 483
= 173 493
imp 494 10
all 495
imp 496 10
imp 497 10
imp 491 498
imp 499 10
imp 500 10
imp 480 501
imp 502 10
imp 503 10
all 504
imp 505 10
imp 461 506
imp 446 507
imp 431 508
all 509
all 510
all 511
= 2 482
imp 512 513
imp 427 514
imp 412 515
imp 397 516
imp 382 517
all 518
all 519
all 520
all 521
all 522
all 523
all 524
= 84 14
imp 526 10
all 527
imp 528 10
= 32 399
imp 530 10
all 531
imp 532 10
+ 404 6
= 33 534
imp 535 10
all 536
imp 537 10
imp 538 10
imp 533 539
imp 540 10
* 100 14
+ 6 542
s 543
+ 544 2
s 1
* 546 173
s 547
= 545 548
imp 549 10
all 550
imp 551 10
* 2 548
+ 553 543
= 150 554
imp 555 10
all 556
imp 557 10
imp 558 10
imp 552 559
imp 560 10
imp 461 561
imp 446 562
imp 431 563
all 564
all 565
all 566
= 25 100
imp 568 10
all 569
imp 570 10
* 24 26
s 572
= 32 573
imp 574 10
all 575
imp 576 10
* 2 573
+ 578 6
= 33 579
imp 580 10
all 581
imp 582 10
imp 583 10
imp 577 584
imp 585 10
+ 6 2
= 587 0
imp 588 10
all 589
imp 590 10
imp 586 591
imp 571 592
all 593
all 594
imp 567 595
imp 541 596
imp 382 597
imp 529 598
all 599
all 600
all 601
all 602
all 603
all 604
all 605
+ 481 2
s 332
= 607 608
imp 609 10
all 610
imp 611 10
* 2 608
+ 613 83
= 14 614
imp 615 10
all 616
imp 617 10
imp 618 10
imp 612 619
imp 620 10
* 6 481
s 622
+ 623 2
* 336 0
s 625
= 624 626
imp 627 10
all 628
imp 629 10
* 2 626
+ 631 622
= 4 632
imp 633 10
all 634
imp 635 10
imp 636 10
imp 630 637
imp 638 10
imp 64 639
imp 30 640
all 641
all 642
imp 23 10
imp 643 644
imp 645 10
imp 646 10
imp 621 647
imp 648 10
imp 649 10
all 650
imp 651 10
imp 652 10
all 653
imp 654 10
= 25 6
imp 656 10
all 657
imp 658 10
imp 655 659
all 660
all 661
imp 662 10
imp 606 663
imp 664 10
imp 665 10
imp 525 666
imp 667 10
imp 668 10
imp 367 669
imp 670 10
imp 671 10
imp 363 672
imp 673 10
imp 674 10
imp 297 675
imp 676 10
imp 677 10
imp 81 678
imp 679 10"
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
= 665 364
imp 717 89
all 718
imp 719 89
* 127 112
+ 721 17
= 722 364
imp 723 89
imp 720 724
imp 725 89
= 7 364
imp 727 89
all 728
imp 729 89
* 127 5
+ 731 1
= 732 364
imp 733 89
imp 730 734
imp 735 89
= 112 5
= 17 1
imp 738 89
imp 737 739
imp 740 89
imp 736 741
imp 726 742
all 743
all 744
all 745
all 746
all 747
all 748
= 17 0
= 5 0
imp 750 751
= 7 127
imp 753 89
all 754
imp 755 89
+ 348 1
= 757 127
imp 758 89
imp 756 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 493 764
imp 765 89
imp 752 766
imp 767 89
= 1 112
imp 750 769
+ 238 5
= 771 127
imp 772 89
all 773
imp 774 89
imp 775 89
imp 423 776
imp 777 89
imp 493 778
imp 779 89
imp 770 780
imp 781 89
+ 69 1
= 783 112
imp 784 89
imp 423 785
imp 786 89
imp 782 787
imp 768 788
imp 493 789
all 790
all 791
all 792
all 793
imp 782 784
imp 768 795
all 796
all 797
all 798
all 799
* 51 519
s 801
= 216 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 0
= 690 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
* 51 364
s 816
= 216 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 0
= 512 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
* 561 519
s 831
= 169 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 17
= 690 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
* 561 364
s 846
= 7 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 5
= 512 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 665 519
imp 861 89
all 862
imp 863 89
v n10
* 283 865
s 866
= 169 867
imp 868 89
all 869
imp 870 89
v n11
* 1 867
+ 873 17
= 872 874
imp 875 89
all 876
imp 877 89
imp 878 89
imp 871 879
imp 880 89
* 283 690
s 882
= 7 883
imp 884 89
all 885
imp 886 89
v n9
* 1 883
+ 889 5
= 888 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 887 895
imp 896 89
= 519 0
imp 898 750
= 216 690
imp 900 89
all 901
imp 902 89
= 7 888
imp 904 89
all 905
imp 906 89
* 690 112
+ 908 1
= 909 5
imp 910 89
imp 907 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 903 916
imp 917 89
imp 899 918
imp 919 89
imp 898 104
= 169 690
imp 922 89
all 923
imp 924 89
* 690 1
+ 926 17
= 927 5
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 903 934
imp 935 89
imp 921 936
imp 937 89
* 690 127
+ 17 939
s 940
+ 941 1
s 563
v n12
* 943 944
s 945
= 942 946
imp 947 89
all 948
imp 949 89
v n13
* 1 946
+ 952 940
= 951 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 950 958
imp 959 89
* 943 865
s 961
= 7 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 5
= 872 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 960 976
imp 977 89
imp 978 89
imp 938 979
imp 980 89
imp 981 89
imp 920 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 897 990
imp 881 991
imp 864 992
all 993
all 994
all 995
imp 996 104
imp 860 997
imp 845 998
imp 830 999
imp 815 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
* 51 112
s 1010
= 216 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 0
= 127 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
= 169 127
imp 1025 89
all 1026
imp 1027 89
= 7 381
imp 1029 89
all 1030
imp 1031 89
* 1 381
+ 1033 5
= 512 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 51 5
+ 51 1042
s 1043
+ 1044 1
s 168
* 1046 364
s 1047
= 1045 1048
imp 1049 89
all 1050
imp 1051 89
* 1 1048
+ 1053 1043
= 512 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1052 1059
imp 1060 89
imp 1041 1061
imp 1028 1062
all 1063
all 1064
= 1 5
imp 1065 1066
imp 325 1067
imp 1024 1068
all 1069
all 1070
all 1071
all 1072
* 0 0
+ 1 1074
= 1075 1
all 1076
* 51 512
s 1078
= 216 1079
imp 1080 89
all 1081
imp 1082 89
* 1 1079
+ 1084 0
= 519 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1083 1090
imp 1091 89
* 51 127
s 1093
= 216 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 0
= 364 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
* 283 512
s 1108
= 169 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 17
= 519 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
= 665 512
imp 1123 89
all 1124
imp 1125 89
* 283 888
s 1127
= 169 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 17
= 865 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
* 283 519
s 1142
= 7 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 5
= 690 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
+ 5 112
s 1157
+ 1158 1
s 561
* 1160 865
s 1161
= 1159 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 1157
= 872 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
s 51
* 1176 5
+ 1177 17
s 1178
+ 1179 1
* 1160 690
s 1181
= 1180 1182
imp 1183 89
all 1184
imp 1185 89
* 1 1182
+ 1187 1178
= 888 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1186 1193
imp 1194 89
imp 1195 89
imp 1175 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1156 1201
imp 1141 1202
imp 1126 1203
all 1204
all 1205
all 1206
= 1 1177
imp 1207 1208
imp 624 1209
imp 1122 1210
imp 1107 1211
imp 1092 1212
all 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
= 7 1109
imp 1221 89
all 1222
imp 1223 89
+ 1114 5
= 519 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1224 1230
imp 1231 89
* 364 17
+ 5 1233
s 1234
+ 1235 1
s 283
* 1237 888
s 1238
= 1236 1239
imp 1240 89
all 1241
imp 1242 89
* 1 1239
+ 1244 1234
= 865 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
imp 1156 1252
imp 1141 1253
imp 1126 1254
all 1255
all 1256
all 1257
imp 528 264
imp 511 1259
all 1260
all 1261
imp 1258 1262
imp 1232 1263
imp 1092 1264
imp 225 1265
all 1266
all 1267
all 1268
all 1269
all 1270
all 1271
all 1272
= 562 112
imp 1274 89
all 1275
imp 1276 89
s 133
+ 1278 1
= 1279 135
imp 1280 89
all 1281
imp 1282 89
imp 108 1283
imp 1277 1284
all 1285
all 1286
all 1287
all 1288
+ 1176 1
s 1042
= 1290 1291
imp 1292 89
all 1293
imp 1294 89
* 1 1291
+ 1296 51
= 17 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1295 1302
imp 1303 89
s 512
= 169 1305
imp 1306 89
all 1307
imp 1308 89
* 5 519
s 1310
+ 1311 1
* 1046 112
s 1313
= 1312 1314
imp 1315 89
all 1316
imp 1317 89
* 1 1314
+ 1319 1310
= 127 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1318 1325
imp 1326 89
imp 325 1327
imp 1309 1328
all 1329
all 1330
* 1160 5
s 1332
= 665 1333
imp 1334 89
all 1335
imp 1336 89
* 1 1333
+ 1338 112
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
imp 1346 89
imp 1331 1347
imp 1348 89
imp 1349 89
imp 1304 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
= 169 519
imp 1359 89
all 1360
imp 1361 89
* 5 690
s 1363
+ 1364 1
= 1365 1314
imp 1366 89
all 1367
imp 1368 89
+ 1319 1363
= 127 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1369 1375
imp 1376 89
imp 325 1377
imp 1362 1378
all 1379
all 1380
* 563 5
s 1382
= 665 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 112
= 17 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
imp 1396 89
imp 1381 1397
imp 1398 89
imp 1399 89
imp 1304 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
* 1 112
= 5 1409
imp 1410 89
imp 1408 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1358 1416
all 1417
all 1418
all 1419
= 169 0
imp 1421 89
all 1422
imp 1423 89
* 5 512
s 1425
+ 1426 1
= 1427 1314
imp 1428 89
all 1429
imp 1430 89
+ 1319 1425
= 127 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 325 1439
imp 1424 1440
all 1441
all 1442
= 665 1291
imp 1444 89
all 1445
imp 1446 89
+ 1296 112
= 17 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1447 1453
imp 1454 89
imp 1455 89
imp 1443 1456
imp 1457 89
imp 1458 89
imp 1304 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
= 1 51
imp 1467 1468
all 1469
all 1470
= 562 1383
imp 1472 89
all 1473
imp 1474 89
+ 1388 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1381 1484
imp 1485 89
imp 1486 89
imp 1304 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1408 104
imp 1495 1496
all 1497
all 1498
all 1499
all 1500
* 168 690
s 1502
= 7 1503
imp 1504 89
all 1505
imp 1506 89
* 1 1503
+ 1508 5
= 888 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1507 1514
imp 1515 89
imp 1516 528
imp 511 1517
all 1518
all 1519
= 169 112
imp 1521 89
all 1522
imp 1523 89
= 364 643
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 641 1529
imp 1530 89
imp 1531 528
imp 1524 1532
imp 1520 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
all 1540
imp 683 1328
all 1542
all 1543
imp 679 89
imp 1544 1545
imp 1546 89
imp 1547 89
imp 1304 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
* 112 364
s 1557
+ 1558 1
= 1559 1333
imp 1560 89
all 1561
imp 1562 89
+ 1338 1557
= 17 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1563 1569
imp 1570 89
imp 1571 89
imp 1331 1572
imp 1573 89
imp 1574 89
imp 1304 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1556 1583
all 1584
all 1585
all 1586
* 5 364
s 1588
+ 1589 1
= 1590 1314
imp 1591 89
all 1592
imp 1593 89
+ 1319 1588
= 127 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 325 1602
imp 1424 1603
all 1604
all 1605
imp 1304 89
imp 1606 1607
imp 1608 89
imp 1609 89
imp 1304 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
all 1618
= 169 51
imp 1620 89
all 1621
imp 1622 89
imp 1623 1603
all 1624
all 1625
s 1177
= 665 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 112
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
imp 1640 89
imp 1626 1641
imp 1642 89
imp 1643 89
imp 1304 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
all 1652
imp 1468 89
= 757 5
imp 1655 89
all 1656
imp 1657 89
imp 1556 1658
all 1659
all 1660
imp 1654 1661
all 1662
* 5 1176
s 1664
+ 1665 1
= 1666 1314
imp 1667 89
all 1668
imp 1669 89
+ 1319 1664
= 127 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1670 1676
imp 1677 89
imp 325 1678
imp 683 1679
all 1680
all 1681
imp 1682 1545
imp 1683 89
imp 1684 89
imp 1304 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 186
all 1694
all 1695
imp 1696 89
imp 1273 1697
imp 1698 89
imp 1699 89
imp 1220 1700
imp 1701 89
imp 1702 89
imp 1077 1703
imp 1704 89
imp 1705 89
imp 1073 1706
imp 1707 89
imp 1708 89
imp 1009 1709
imp 1710 89
hyp
mp 716 1712 1712
mp 1009 1712 1712
mp 1073 1712 1712
mp 1077 1712 1712
mp 1220 1712 1712
mp 1273 1712 1712
mp 1696 1718 1712
intro 1719
mp 1699 1717 1720
intro 1721
mp 1702 1716 1722
intro 1723
mp 1705 1715 1724
intro 1725
mp 1708 1714 1726
intro 1727
mp 1711 1713 1728
intro 1729
intro 1730
imp 751 89
* 1176 17
+ 1733 1
= 1734 5
imp 1735 89
all 1736
imp 1737 89
= 169 1733
imp 1739 89
all 1740
imp 1741 89
* 1176 112
= 665 1743
imp 1744 89
all 1745
imp 1746 89
+ 1743 1
= 1748 5
imp 1749 89
all 1750
imp 1751 89
= 665 5
imp 1753 89
all 1754
imp 1755 89
imp 1752 1756
imp 1747 1757
= 562 17
imp 1759 89
all 1760
imp 1761 89
= 562 5
imp 1763 89
all 1764
imp 1765 89
imp 108 1766
imp 1762 1767
all 1768
spec 125 6 1712
spec 1769 1177 1770
spec 1758 1 1771
+ 0 17
s 1773
+ 1774 1
= 1775 1733
imp 1776 89
all 1777
imp 1778 89
= 169 1774
imp 1780 89
all 1781
imp 1782 89
+ 0 112
s 1784
= 665 1785
imp 1786 89
all 1787
imp 1788 89
+ 1785 1
= 1790 5
imp 1791 89
all 1792
imp 1793 89
imp 1794 1756
imp 1789 1795
+ 0 5
s 1797
spec 1769 1798 1770
spec 1796 1177 1799
= 6 1798
= 168 1
imp 1802 1756
spec 110 6 1712
spec 1803 1798 1804
+ 51 5
= 1 1774
= 1774 1
+ 5 51
= 25 42
spec 15 5 1712
spec 1810 51 1811
+ 17 51
= 1 1813
= 1813 1
+ 5 0
s 1816
+ 17 0
s 1818
= 1819 193
add0 5
law 1821
refl 1817
law 1823
subst 1820 1816 5 1822 1824
addS 5 0
law 1826
subst 1815 1817 6 1825 1827
refl 1809
law 1829
subst 1814 1809 6 1828 1830
= 1774 193
spec 3 5 1712
refl 1798
law 1834
subst 1832 1797 5 1833 1835
subst 1808 6 1809 1831 1836
subst 1808 1809 1806 1812 1837
subst 1807 1798 1806 1838 1835
subst 1802 1809 1806 1812 1831
subst 1802 1806 1798 1839 1840
mp 1801 1805 1841
mp 1783 1800 1842
+ 17 17
+ 1844 1
= 1845 1733
imp 1846 89
all 1847
imp 1848 89
= 1775 1844
imp 1850 89
all 1851
imp 1852 89
+ 112 112
= 1790 1854
imp 1855 89
all 1856
imp 1857 89
+ 1854 1
= 1859 5
imp 1860 89
all 1861
imp 1862 89
imp 1863 1794
imp 1858 1864
+ 0 127
s 1866
+ 1867 1
= 1868 17
imp 1869 89
all 1870
imp 1871 89
= 1868 5
imp 1873 89
all 1874
imp 1875 89
imp 108 1876
imp 1872 1877
all 1878
+ 5 5
spec 125 1798 1712
spec 1879 1880 1881
spec 1865 1177 1882
= 25 17
imp 1884 89
all 1885
imp 1886 89
= 1790 135
imp 1888 89
all 1889
imp 1890 89
imp 121 1891
imp 493 1892
+ 127 5
= 1775 1894
imp 1895 89
all 1896
imp 1897 89
imp 108 1898
imp 359 1899
all 1900
= 1775 135
imp 1902 89
all 1903
imp 1904 89
imp 108 1905
imp 493 1906
all 1907
all 1908
spec 1288 0 1712
spec 1909 5 1910
spec 1901 5 1911
spec 1893 5 1912
= 0 5
imp 1914 89
= 2 17
imp 1916 89
all 1917
imp 1918 89
= 0 1
imp 1920 89
imp 1921 229
imp 97 1922
spec 210 0 1712
spec 1923 5 1924
spec 97 5 1712
mp 1919 1925 1926
refl 0
law 1928
subst 191 0 5 1712 1929
mp 751 1712 1930
intro 1931
mp 1915 1927 1932
mp 225 1913 1933
spec 92 5 1712
mp 1887 1934 1935
mp 1853 1883 1936
= 1880 1177
= 1844 1
imp 1939 1863
spec 110 1880 1712
spec 1940 1177 1941
= 1 1733
= 1733 1
+ 51 51
* 1945 5
* 1945 17
= 1947 1
+ 1042 1042
* 51 17
+ 1950 1950
= 1951 1
+ 5 1042
+ 17 1950
= 1954 25
spec 56 5 1712
refl 1953
law 1957
subst 1955 1042 5 1956 1958
+ 1 1950
= 1951 1960
refl 1949
law 1962
subst 1961 1042 5 1956 1963
subst 1952 1953 1880 1959 1964
* 1945 1
+ 55 55
= 1966 1967
* 1806 1
+ 55 59
= 1969 1970
all 1971
spec 80 51 1712
spec 1972 51 1973
spec 1968 5 1974
subst 1948 1949 1880 1965 1975
* 1 17
= 1733 1977
= 1 1945
= 1945 1
+ 51 0
s 1981
= 1982 193
add0 51
law 1984
refl 1982
law 1986
subst 1983 1981 51 1985 1987
addS 51 0
law 1989
subst 1980 1982 1176 1988 1990
refl 1945
law 1992
subst 1979 1945 1176 1991 1993
refl 1177
law 1995
subst 1978 1176 1945 1994 1996
subst 1944 1946 1880 1976 1997
subst 1943 1177 1880 1998 1996
mp 1938 1942 1999
mp 1849 1937 2000
mp 1779 1843 2001
mp 1742 1772 2002
imp 1362 1679
all 2004
all 2005
imp 2006 1397
imp 2007 89
imp 2008 89
imp 1304 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 1752
imp 1693 1738
all 2019
= 1176 51
imp 2021 89
spec 1662 1176 1712
= 51 1176
= 1290 1176
imp 2025 89
all 2026
imp 2027 89
= 1290 5
imp 2029 89
all 2030
imp 2031 89
= 51 1
imp 2033 89
imp 2032 2034
spec 189 51 1712
spec 2035 1176 2036
spec 92 1176 1712
mp 2028 2037 2038
= 1 1176
refl 1176
law 2041
subst 2040 1176 51 1712 2042
mp 2024 2039 2043
intro 2044
mp 2022 2023 2045
spec 2020 5 2046
spec 2018 1 2047
mp 1693 2048 1712
mp 1738 2003 2049
mp 186 1712 2050
intro 2051
= 1 17
refl 5
law 2054
subst 2053 5 0 1712 2055
imp 1424 1679
all 2057
all 2058
imp 2059 1456
imp 2060 89
imp 2061 89
imp 1304 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 1468
spec 1470 1176 1712
spec 2071 1 2072
imp 511 1679
all 2074
all 2075
* 283 5
s 2077
= 562 2078
imp 2079 89
all 2080
imp 2081 89
* 1 2078
+ 2083 127
= 17 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2082 2089
imp 2090 89
imp 2091 89
imp 2076 2092
imp 2093 89
imp 2094 89
imp 1304 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
subst 2103 5 0 1712 1712
mp 2070 2073 2104
refl 1
law 2106
subst 1066 1 51 2105 2107
spec 220 0 1712
subst 229 51 1 2108 2109
subst 379 0 5 2056 2110
mp 186 1712 2111
intro 2112
mp 1732 2052 2113
intro 2114
dne 2115
intro 2116
gen 2117
gen 2118
mp 1696 1731 2119
intro 2120
* 112 168
+ 2122 1
= 2123 5
imp 2124 89
all 2125
imp 2126 89
imp 1358 2127
all 2128
imp 1660 2129
all 2130
* 17 0
+ 2132 1
= 2133 5
imp 2134 89
all 2135
imp 2136 89
imp 1467 2137
all 2138
ind 1660
= 2133 0
imp 2141 89
all 2142
imp 2143 89
* 112 0
+ 2145 1
= 2146 0
imp 2147 89
all 2148
imp 2149 89
= 2146 5
imp 2151 89
all 2152
imp 2153 89
imp 97 2154
imp 2150 2155
* 127 0
+ 2157 1
= 2158 17
imp 2159 89
all 2160
imp 2161 89
= 2158 5
imp 2163 89
all 2164
imp 2165 89
imp 108 2166
imp 2162 2167
all 2168
* 5 0
spec 125 2170 1712
spec 2169 0 2171
spec 2156 1 2172
= 2170 0
= 2132 1
imp 2175 2154
spec 110 2170 1712
spec 2176 0 2177
mul0 5
law 2179
mp 2174 2178 2180
mp 2144 2173 2181
imp 108 97
imp 1919 2183
all 2184
spec 125 0 1712
spec 2185 1 2186
spec 2184 1 2187
spec 97 1 1712
mp 97 2188 2189
= 1 1
spec 110 1 1712
spec 109 1 2192
mp 2191 2193 2107
mp 92 2190 2194
mp 97 2182 2195
intro 2196
gen 2197
mp 2139 2140 2198
imp 750 89
s 519
= 169 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 1378
all 2206
all 2207
* 943 5
s 2209
= 665 2210
imp 2211 89
all 2212
imp 2213 89
* 1 2210
+ 2215 112
= 17 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2214 2221
imp 2222 89
imp 2223 89
imp 2208 2224
imp 2225 89
imp 2226 89
imp 1304 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
* 5 888
s 2236
+ 2237 1
= 2238 1314
imp 2239 89
all 2240
imp 2241 89
+ 1319 2236
= 127 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2242 2248
imp 2249 89
imp 325 2250
imp 925 2251
all 2252
all 2253
* 1305 5
s 2255
= 665 2256
imp 2257 89
all 2258
imp 2259 89
* 1 2256
+ 2261 112
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2260 2267
imp 2268 89
imp 2269 89
imp 2254 2270
imp 2271 89
imp 2272 89
imp 1304 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
* 1 127
= 5 2282
imp 2283 89
imp 2281 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2235 2289
imp 1309 2251
all 2291
all 2292
imp 2293 1347
imp 2294 89
imp 2295 89
imp 1304 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
* 5 865
s 2305
+ 2306 1
= 2307 1314
imp 2308 89
all 2309
imp 2310 89
+ 1319 2305
= 127 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
imp 325 2319
imp 1362 2320
all 2321
all 2322
imp 2323 1397
imp 2324 89
imp 2325 89
imp 1304 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
* 1 364
= 5 2335
imp 2336 89
imp 2334 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2304 2342
all 2343
spec 1419 17 1712
spec 2344 5 2345
spec 2290 1 2346
mp 1358 2347 1712
* 127 283
+ 2349 1
= 2350 17
imp 2351 89
all 2352
imp 2353 89
+ 721 127
+ 2355 1
= 2356 17
imp 2357 89
all 2358
imp 2359 89
= 2350 2355
imp 2361 89
all 2362
imp 2363 89
* 364 561
+ 2365 1
* 364 127
+ 2367 364
= 2366 2368
imp 2369 89
all 2370
imp 2371 89
+ 2368 1
= 2373 5
imp 2374 89
all 2375
imp 2376 89
= 2366 5
imp 2378 89
all 2379
imp 2380 89
imp 2377 2381
imp 2372 2382
* 512 563
+ 2384 1
= 2385 17
imp 2386 89
all 2387
imp 2388 89
= 2385 5
imp 2390 89
all 2391
imp 2392 89
imp 108 2393
imp 2389 2394
all 2395
+ 348 112
spec 125 2122 1712
spec 2396 2397 2398
spec 2383 5 2399
= 2122 2397
= 2349 1
imp 2402 2381
spec 110 2122 1712
spec 2403 2397 2404
* 17 112
+ 2406 112
= 1 2355
+ 1 127
= 2355 2409
* 127 1
= 2411 2282
spec 66 112 1712
spec 2412 17 2413
refl 2397
law 2415
subst 2410 348 2406 2414 2416
subst 2408 2397 2407 2417 2416
+ 51 17
* 112 2419
+ 51 112
* 127 2421
= 2422 1
+ 112 2406
= 128 2409
spec 15 112 1712
spec 2425 2406 2426
* 112 51
+ 2428 348
* 127 51
+ 2430 721
= 2431 1
+ 112 348
+ 127 721
= 2434 128
refl 2433
law 2436
subst 2435 348 2406 2414 2437
+ 1 721
= 2431 2439
spec 53 112 1712
refl 2429
law 2442
subst 2440 2428 112 2441 2443
subst 2432 2433 2424 2438 2444
* 127 216
+ 2430 2411
= 2446 2447
* 364 8
* 364 5
* 364 1
+ 2450 2451
= 2449 2452
all 2453
spec 74 112 1712
spec 2454 51 2455
spec 2448 17 2456
subst 2423 2429 2424 2445 2457
subst 2423 2424 2407 2427 2458
= 2349 2411
= 283 1
+ 1 112
= 113 2462
spec 15 17 1712
spec 2463 51 2464
+ 112 51
= 1 2466
= 2466 1
+ 112 0
s 2469
= 2470 193
add0 17
law 2472
refl 1819
law 2474
subst 2471 1818 17 2473 2475
addS 17 0
law 2477
subst 2468 1819 168 2476 2478
refl 1813
law 2480
subst 2467 1813 168 2479 2481
subst 2461 1813 2419 2465 2482
refl 2122
law 2484
subst 2460 168 2419 2483 2485
subst 2402 2420 2407 2459 2486
subst 2402 2407 2397 2418 2487
mp 2401 2405 2488
mp 2364 2400 2489
* 5 127
+ 2491 1
= 2492 17
imp 2493 89
all 2494
imp 2495 89
= 2356 2491
imp 2497 89
all 2498
imp 2499 89
* 17 364
= 2373 2501
imp 2502 89
all 2503
imp 2504 89
+ 2501 1
= 2506 5
imp 2507 89
all 2508
imp 2509 89
imp 2510 2377
imp 2505 2511
* 512 364
+ 2513 512
+ 2514 1
= 2515 17
imp 2516 89
all 2517
imp 2518 89
= 2515 5
imp 2520 89
all 2521
imp 2522 89
imp 108 2523
imp 2519 2524
all 2525
spec 125 2397 1712
spec 2526 1409 2527
spec 2512 5 2528
+ 1880 1
= 2530 2491
imp 2531 89
all 2532
imp 2533 89
= 2356 1880
imp 2535 89
all 2536
imp 2537 89
= 2373 1844
imp 2539 89
all 2540
imp 2541 89
= 1845 5
imp 2543 89
all 2544
imp 2545 89
imp 2546 2377
imp 2542 2547
+ 1 1
spec 2526 2549 2527
spec 2548 1409 2550
+ 721 1
= 2552 5
imp 2553 89
all 2554
imp 2555 89
+ 2367 1
= 2557 17
imp 2558 89
all 2559
imp 2560 89
+ 364 1
= 2562 5
imp 2563 89
all 2564
imp 2565 89
= 2373 18
imp 2567 89
all 2568
imp 2569 89
imp 2566 2570
imp 2561 2571
+ 2513 1
= 2573 112
imp 2574 89
all 2575
imp 2576 89
+ 2513 17
+ 2578 1
= 2579 135
imp 2580 89
all 2581
imp 2582 89
imp 108 2583
imp 2577 2584
all 2585
* 519 512
+ 2587 1
= 2588 112
imp 2589 89
all 2590
imp 2591 89
+ 2587 17
+ 2593 1
= 2594 135
imp 2595 89
all 2596
imp 2597 89
imp 108 2598
imp 2592 2599
all 2600
all 2601
spec 144 348 1712
spec 2602 1 2603
spec 2586 112 2604
spec 2572 1 2605
= 2557 5
imp 2607 89
all 2608
imp 2609 89
imp 2281 2610
spec 2611 1 1712
mp 1408 2612 1712
mp 2556 2606 2613
= 128 721
imp 2615 89
all 2616
imp 2617 89
= 2562 2367
imp 2619 89
all 2620
imp 2621 89
imp 2610 2566
imp 2622 2623
+ 512 1
= 2625 17
imp 2626 89
all 2627
imp 2628 89
= 2625 5
imp 2630 89
all 2631
imp 2632 89
imp 108 2633
imp 2629 2634
all 2635
spec 125 112 1712
spec 2636 348 2637
spec 2624 1 2638
+ 2430 1
= 2640 721
imp 2641 89
all 2642
imp 2643 89
= 128 2430
imp 2645 89
all 2646
imp 2647 89
* 364 51
= 2562 2649
imp 2650 89
all 2651
imp 2652 89
+ 2649 1
= 2654 5
imp 2655 89
all 2656
imp 2657 89
imp 2658 2566
imp 2653 2659
spec 2636 2428 2637
spec 2660 348 2661
= 112 2428
= 127 1
imp 2664 2566
spec 110 112 1712
spec 2665 2428 2666
= 1 2430
refl 2428
law 2669
subst 2668 2428 112 2441 2670
mp 2663 2667 2671
mp 2648 2662 2672
= 2552 721
imp 2674 89
all 2675
imp 2676 89
= 2654 2367
imp 2678 89
all 2679
imp 2680 89
imp 2610 2658
imp 2681 2682
* 512 51
+ 2684 1
= 2685 17
imp 2686 89
all 2687
imp 2688 89
= 2685 5
imp 2690 89
all 2691
imp 2692 89
imp 108 2693
imp 2689 2694
all 2695
spec 125 2428 1712
spec 2696 348 2697
spec 2683 348 2698
= 128 127
imp 2700 89
all 2701
imp 2702 89
= 2562 364
imp 2704 89
all 2705
imp 2706 89
= 2654 2450
imp 2708 89
all 2709
imp 2710 89
imp 229 2711
imp 2707 2712
= 2625 512
imp 2714 89
all 2715
imp 2716 89
* 512 17
+ 2718 1
* 512 5
= 2719 2720
imp 2721 89
all 2722
imp 2723 89
imp 108 2724
imp 2717 2725
all 2726
+ 519 1
= 2728 112
imp 2729 89
all 2730
imp 2731 89
* 519 17
+ 2733 1
= 2734 148
imp 2735 89
all 2736
imp 2737 89
imp 108 2738
imp 2732 2739
all 2740
all 2741
spec 157 112 1712
spec 2742 112 2743
spec 2727 51 2744
spec 2713 17 2745
spec 92 112 1712
mp 2703 2746 2747
= 0 17
imp 2749 89
= 2 112
imp 2751 89
all 2752
imp 2753 89
spec 1923 17 1924
spec 97 17 1712
mp 2754 2755 2756
subst 191 0 17 1712 1929
mp 750 1712 2758
intro 2759
mp 2750 2757 2760
mp 493 2748 2761
mp 2644 2699 2762
= 348 348
= 721 1
imp 2765 2610
spec 110 348 1712
spec 2766 348 2767
refl 348
law 2769
mp 2764 2768 2770
mp 2677 2763 2771
mp 2644 2673 2772
mp 2618 2639 2773
mp 2556 2774 2613
mp 635 2614 2775
mp 2538 2551 2776
+ 1664 1
= 2778 2491
imp 2779 89
all 2780
imp 2781 89
= 2530 1664
imp 2783 89
all 2784
imp 2785 89
* 17 1176
= 1845 2787
imp 2788 89
all 2789
imp 2790 89
+ 2787 1
= 2792 5
imp 2793 89
all 2794
imp 2795 89
imp 2796 2546
imp 2791 2797
= 1859 17
imp 2799 89
all 2800
imp 2801 89
imp 108 1863
imp 2802 2803
all 2804
* 1 1176
spec 125 2549 1712
spec 2805 2806 2807
spec 2798 1409 2808
= 2549 2806
= 1880 1
imp 2811 2546
spec 110 2549 1712
spec 2812 2806 2813
= 1 1664
= 1664 1
* 1 1945
* 5 1945
= 2818 1
+ 52 52
* 5 51
+ 2821 2821
= 2822 1
+ 1 52
+ 5 2821
= 2825 8
spec 53 1 1712
refl 2824
law 2828
subst 2826 52 1 2827 2829
+ 1 2821
= 2822 2831
refl 2820
law 2833
subst 2832 52 1 2827 2834
subst 2823 2824 2549 2830 2835
* 5 216
+ 2821 59
= 2837 2838
spec 74 1 1712
spec 73 51 2840
spec 2839 51 2841
subst 2819 2820 2549 2836 2842
= 1664 59
refl 2806
law 2845
subst 2844 1176 1945 1994 2846
subst 2816 2817 2549 2843 2847
subst 2815 2806 2549 2848 2846
mp 2810 2814 2849
mp 2786 2809 2850
= 2492 2491
imp 2852 89
all 2853
imp 2854 89
= 2792 2501
imp 2856 89
all 2857
imp 2858 89
imp 2510 2796
imp 2859 2860
* 112 1176
+ 2862 1
= 2863 17
imp 2864 89
all 2865
imp 2866 89
= 2863 5
imp 2868 89
all 2869
imp 2870 89
imp 108 2871
imp 2867 2872
all 2873
spec 125 2806 1712
spec 2874 1409 2875
spec 2861 1409 2876
= 1290 127
imp 2878 89
all 2879
imp 2880 89
= 2792 69
imp 2882 89
all 2883
imp 2884 89
imp 2032 2885
imp 1887 2886
= 113 112
imp 2888 89
all 2889
imp 2890 89
= 757 148
imp 2892 89
all 2893
imp 2894 89
imp 108 2895
imp 2891 2896
all 2897
spec 157 1 1712
spec 156 1 2899
spec 2898 1176 2900
spec 2887 112 2901
spec 92 1 1712
mp 92 2902 2903
= 51 112
imp 2905 89
imp 2034 2032
imp 229 2907
spec 210 51 1712
spec 2908 112 2909
= 0 112
imp 2911 89
= 2 127
imp 2913 89
all 2914
imp 2915 89
spec 1923 112 1924
spec 97 112 1712
mp 2916 2917 2918
= 112 0
subst 191 0 112 1712 1929
mp 2920 1712 2921
intro 2922
mp 2912 2919 2923
mp 359 2910 2924
= 112 51
refl 51
law 2927
subst 1468 51 112 1712 2928
mp 2926 1712 2929
intro 2930
mp 2906 2925 2931
mp 2881 2904 2932
mp 2782 2877 2933
= 1409 1409
= 2491 1
imp 2936 2510
spec 110 1409 1712
spec 2937 1409 2938
refl 1409
law 2940
mp 2935 2939 2941
mp 2855 2934 2942
mp 2782 2851 2943
mp 2534 2777 2944
mp 2500 2529 2945
= 1409 5
spec 2937 5 2938
subst 2053 5 1409 1712 2055
mp 2947 2948 2949
mp 2496 2946 2950
mp 2360 2490 2951
intro 2952
mp 1410 1712 1712
intro 2954
intro 2955
mp 1412 1712 2956
intro 2957
dne 2958
mp 1410 2953 2959
intro 2960
mp 1408 1712 1712
intro 2962
intro 2963
mp 1412 1712 2964
intro 2965
dne 2966
mp 1408 2961 2967
intro 2968
mp 1413 2969 1712
mp 2354 1712 2970
intro 2971
gen 2972
mp 1415 2348 2973
intro 2974
dne 2975
mp 2127 1712 2976
intro 2977
* 127 6
+ 2979 1
= 2980 17
imp 2981 89
all 2982
imp 2983 89
* 17 51
= 2985 1
= 2428 1
= 2640 5
imp 2988 89
all 2989
imp 2990 89
imp 2987 2991
spec 110 2985 1712
spec 2992 1 2993
imp 1623 1328
all 2995
all 2996
+ 563 1
= 2998 1627
imp 2999 89
all 3000
imp 3001 89
+ 1632 364
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
imp 3010 89
imp 2997 3011
imp 3012 89
imp 3013 89
imp 1304 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 2997 1641
imp 3023 89
imp 3024 89
imp 1304 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 1623 1378
all 3034
all 3035
= 562 1627
imp 3037 89
all 3038
imp 3039 89
+ 1632 127
= 17 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3040 3046
imp 3047 89
imp 3048 89
imp 3036 3049
imp 3050 89
imp 3051 89
imp 1304 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3036 1641
imp 3061 89
imp 3062 89
imp 1304 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 104
imp 3060 3072
imp 1623 2251
all 3074
all 3075
imp 3076 3049
imp 3077 89
imp 3078 89
imp 1304 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3076 1641
imp 3088 89
imp 3089 89
imp 1304 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 104
imp 3087 3099
all 3100
imp 2323 1484
imp 3102 89
imp 3103 89
imp 1304 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 2334 104
imp 3112 3113
all 3114
all 3115
spec 1500 17 1712
spec 3116 51 3117
spec 3101 1 3118
spec 3073 17 3119
imp 511 1378
all 3121
all 3122
imp 3123 2092
imp 3124 89
imp 3125 89
imp 1304 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
= 193 51
subst 3135 0 5 2056 2928
subst 3134 6 51 3136 1712
mp 3033 3120 3137
spec 1652 17 1712
mp 3022 3138 3139
subst 1066 1 17 3140 2107
spec 53 17 1712
subst 2987 17 1 3141 3142
mp 2986 2994 3143
subst 2984 0 5 2056 3144
mp 2127 1712 3145
intro 3146
mp 1732 2978 3147
intro 3148
dne 3149
mp 2127 1712 3150
intro 3151
* 5 283
+ 3153 1
= 3154 17
imp 3155 89
all 3156
imp 3157 89
refl 17
law 3159
subst 769 17 0 1712 3160
* 0 168
+ 3162 1
= 3163 0
imp 3164 89
all 3165
imp 3166 89
* 0 283
+ 3168 1
= 3169 0
imp 3170 89
all 3171
imp 3172 89
= 3169 5
imp 3174 89
all 3175
imp 3176 89
imp 97 3177
imp 3173 3178
* 0 561
+ 3180 1
= 3181 17
imp 3182 89
all 3183
imp 3184 89
= 3181 5
imp 3186 89
all 3187
imp 3188 89
imp 108 3189
imp 3185 3190
all 3191
* 0 6
spec 125 3193 1712
spec 3192 0 3194
spec 3179 1 3195
= 3193 0
= 3162 1
imp 3198 3177
spec 110 3193 1712
spec 3199 0 3200
* 0 1806
spec 49 1806 1712
= 3162 48
refl 3193
law 3205
subst 3204 6 1806 1840 3206
subst 3198 3202 0 3203 3207
mp 3197 3201 3208
mp 3167 3196 3209
mp 97 3210 2195
subst 3158 0 17 3161 3211
mp 2127 1712 3212
intro 3213
mp 2200 3152 3214
intro 3215
dne 3216
intro 3217
gen 3218
intro 3219
gen 3220
mp 2131 2199 3221
intro 3222
gen 3223
mp 1663 2121 3224
intro 3225
imp 1623 1440
all 3227
all 3228
imp 3229 1641
imp 3230 89
imp 3231 89
imp 1304 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
spec 56 1 1712
* 112 127
s 3242
+ 3243 1
= 3244 1627
imp 3245 89
all 3246
imp 3247 89
+ 1632 3242
= 17 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3248 3254
imp 3255 89
imp 3256 89
imp 3229 3257
imp 3258 89
imp 3259 89
imp 1304 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 1467 3268
spec 1586 1 1712
spec 1585 0 3270
spec 3269 51 3271
spec 1618 1 1712
mp 1618 3272 3273
subst 3240 55 1 3241 3274
gen 3275
mp 1653 3226 3276
intro 3277
= 51 1297
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 1295 3283
imp 3284 89
= 51 318
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 307 3290
imp 3291 89
s 2491
+ 3293 1
= 3294 1314
imp 3295 89
all 3296
imp 3297 89
+ 1319 2491
= 51 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
imp 3292 3306
imp 1424 3307
all 3308
all 3309
imp 3285 89
imp 3310 3311
imp 3312 89
imp 3313 89
imp 3285 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
spec 1616 51 1712
* 51 51
s 3321
= 1290 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 51
= 51 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
* 168 51
s 3336
= 7 3337
imp 3338 89
all 3339
imp 3340 89
* 1 3337
+ 3342 5
= 51 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
* 5 112
s 3351
+ 3352 1
* 1046 51
s 3354
= 3353 3355
imp 3356 89
all 3357
imp 3358 89
* 1 3355
+ 3360 3351
= 51 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3359 3366
imp 3367 89
imp 3350 3368
imp 1424 3369
all 3370
all 3371
imp 3335 89
imp 3372 3373
imp 3374 89
imp 3375 89
imp 3335 3376
imp 3377 89
spec 3317 51 1712
+ 1176 0
= 3380 3322
spec 3324 0 1712
= 3380 1
= 1 3322
= 3322 1
= 3322 193
spec 56 51 1712
refl 3322
law 3388
subst 3386 3321 51 3387 3389
subst 3385 1176 1945 1994 3390
subst 3384 3322 1945 3391 3389
+ 1945 0
add0 1945
law 3394
+ 1 0
= 3380 3396
refl 3380
law 3398
subst 3397 1176 1945 1994 3399
subst 3383 3393 1945 3395 3400
subst 3383 1945 3322 3392 3401
mp 3381 3382 3402
intro 3403
mp 3326 1712 3404
* 0 3322
+ 3406 51
= 51 3407
spec 3330 0 1712
= 1 3407
= 3407 1
+ 0 51
spec 3 51 1712
+ 1 51
= 3407 3414
= 3406 1
* 0 1945
spec 49 1945 1712
= 3406 48
refl 3406
law 3420
subst 3419 3322 1945 3391 3421
subst 3416 3417 0 3418 3422
refl 3407
law 3424
subst 3415 3406 0 3423 3425
subst 3411 3412 51 3413 3426
subst 3410 3407 51 3427 3425
mp 3408 3409 3428
intro 3429
mp 3332 3405 3430
intro 3431
mp 3335 1712 3432
= 169 17
imp 3434 89
all 3435
imp 3436 89
spec 181 5 1712
= 665 0
imp 3439 89
all 3440
imp 3441 89
imp 97 1756
imp 3442 3443
spec 1769 0 1770
spec 3444 5 3445
mp 1424 3446 1712
mp 1919 3447 1926
mp 3437 3438 3448
intro 3449
dne 3450
intro 3451
intro 3452
gen 3453
gen 3454
mp 3372 1712 3455
mp 3335 3456 3432
intro 3457
mp 3375 3433 3458
intro 3459
mp 3378 3379 3460
intro 3461
mp 3319 3320 3462
intro 3463
gen 3464
mp 1619 3278 3465
intro 3466
* 127 512
s 3468
+ 3469 1
= 3470 2210
imp 3471 89
all 3472
imp 3473 89
+ 2215 3468
= 17 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3474 3480
imp 3481 89
imp 3482 89
imp 2208 3483
imp 3484 89
imp 3485 89
imp 1304 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
s 690
= 169 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 2251
all 3500
all 3501
* 364 519
s 3503
+ 3504 1
s 1305
* 3506 5
s 3507
= 3505 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 3503
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
imp 3521 89
imp 3502 3522
imp 3523 89
imp 3524 89
imp 1304 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 1041 325
imp 3499 3534
all 3535
all 3536
imp 3537 89
imp 3521 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
s 2201
* 3546 5
s 3547
= 665 3548
imp 3549 89
all 3550
imp 3551 89
* 1 3548
+ 3553 112
= 17 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3552 3559
imp 3560 89
s 888
= 169 3562
imp 3563 89
all 3564
imp 3565 89
imp 528 325
imp 3566 3567
all 3568
all 3569
imp 3570 89
imp 3561 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
* 17 127
= 888 692
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 689 3585
imp 3586 89
imp 3587 325
imp 683 3588
all 3589
all 3590
imp 3591 89
imp 679 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
all 3600
all 3601
spec 715 5 1712
spec 3602 1 3603
spec 713 283 3604
spec 3579 3580 3605
imp 3566 2320
all 3607
all 3608
* 512 690
s 3610
+ 3611 1
= 3612 3548
imp 3613 89
all 3614
imp 3615 89
+ 3553 3610
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3616 3622
imp 3623 89
imp 3624 89
imp 3609 3625
imp 3626 89
imp 3627 89
imp 1304 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
s 865
= 169 3637
imp 3638 89
all 3639
imp 3640 89
* 5 872
s 3642
+ 3643 1
= 3644 1314
imp 3645 89
all 3646
imp 3647 89
+ 1319 3642
= 127 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3648 3654
imp 3655 89
imp 325 3656
imp 3641 3657
all 3658
all 3659
* 519 888
s 3661
+ 3662 1
s 3495
* 3664 5
s 3665
= 3663 3666
imp 3667 89
all 3668
imp 3669 89
* 1 3666
+ 3671 3661
= 17 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3670 3677
imp 3678 89
imp 3679 89
imp 3660 3680
imp 3681 89
imp 3682 89
imp 1304 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
= 112 1297
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 1295 3696
imp 3697 89
= 364 318
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 307 3703
imp 3704 89
= 364 2312
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 2311 3710
imp 3711 89
imp 3705 3712
imp 3566 3713
all 3714
all 3715
= 112 3617
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3616 3721
imp 3722 89
imp 3723 89
imp 3716 3724
imp 3725 89
imp 3726 89
imp 3698 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
spec 3689 5 1712
spec 3730 1 1712
= 1290 1011
imp 3735 89
all 3736
imp 3737 89
+ 1016 51
= 127 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3738 3744
imp 3745 89
= 216 1305
imp 3747 89
all 3748
imp 3749 89
= 216 2201
imp 3751 89
all 3752
imp 3753 89
= 7 1094
imp 3755 89
all 3756
imp 3757 89
+ 1099 5
= 364 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
s 1950
= 7 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 5
= 112 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
imp 3766 3780
imp 3754 3781
spec 3536 0 1712
spec 3782 51 3783
spec 220 364 1712
mp 3750 3784 3785
mp 3746 3786 1712
mp 1304 1712 3787
= 5 519
imp 3789 89
= 2238 1048
imp 3791 89
all 3792
imp 3793 89
+ 1053 2236
= 512 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3794 3800
imp 3801 89
+ 1046 1
= 3803 3495
imp 3804 89
all 3805
imp 3806 89
+ 1237 1
= 3808 3562
imp 3809 89
all 3810
imp 3811 89
* 1237 512
s 3813
= 7 3814
imp 3815 89
all 3816
imp 3817 89
* 1 3814
+ 3819 5
= 519 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3818 3825
imp 3826 89
* 1237 127
s 3828
= 7 3829
imp 3830 89
all 3831
imp 3832 89
* 1 3829
+ 3834 5
= 364 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3833 3840
imp 3841 89
imp 3827 3842
imp 3812 3843
* 1 690
imp 699 1041
imp 3641 3846
all 3847
spec 3848 6 1712
spec 3844 3845 3849
= 3808 6
imp 3851 89
all 3852
imp 3853 89
imp 1756 3854
spec 175 6 1712
spec 3855 519 3856
mp 925 3857 1712
mp 3807 3850 3858
= 665 888
imp 3860 89
all 3861
imp 3862 89
= 2307 3814
imp 3864 89
all 3865
imp 3866 89
+ 3819 2305
= 519 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3867 3873
imp 3874 89
imp 1232 3875
imp 3863 3876
= 169 865
imp 3878 89
all 3879
imp 3880 89
* 1046 519
s 3882
= 3644 3883
imp 3884 89
all 3885
imp 3886 89
* 1 3883
+ 3888 3642
= 690 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3887 3894
imp 3895 89
imp 699 3896
imp 3881 3897
all 3898
spec 3899 5 1712
spec 3877 1 3900
mp 925 3901 1712
all 3848
s 872
= 169 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 1517
all 3909
all 3910
= 665 3562
imp 3912 89
all 3913
imp 3914 89
imp 624 1232
imp 3915 3916
imp 3911 3917
s 944
= 169 3919
imp 3920 89
all 3921
imp 3922 89
* 168 888
s 3924
= 7 3925
imp 3926 89
all 3927
imp 3928 89
* 1 3925
+ 3930 5
= 865 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3929 3936
imp 3937 89
imp 3938 699
imp 3923 3939
all 3940
all 3941
imp 1041 699
imp 3641 3943
imp 3942 3944
all 3945
* 168 865
s 3947
= 7 3948
imp 3949 89
all 3950
imp 3951 89
* 1 3948
+ 3953 5
= 872 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3952 3959
imp 3960 89
imp 3961 1516
imp 511 3962
all 3963
all 3964
imp 528 1516
imp 1524 3966
imp 3965 3967
all 3968
all 3969
* 168 872
s 3971
= 7 3972
imp 3973 89
all 3974
imp 3975 89
* 1 3972
+ 3977 5
= 944 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3976 3983
imp 3984 89
= 865 521
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 518 3990
imp 3991 89
imp 3985 3992
imp 511 3993
all 3994
all 3995
= 690 643
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 641 4001
imp 4002 89
imp 4003 3938
imp 1524 4004
imp 3996 4005
all 4006
all 4007
all 4008
* 168 944
s 4010
= 7 4011
imp 4012 89
all 4013
imp 4014 89
* 1 4011
+ 4016 5
= 951 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
imp 4024 528
imp 511 4025
all 4026
all 4027
imp 1531 3961
imp 1524 4029
imp 4028 4030
all 4031
all 4032
all 4033
all 4034
v n14
= 4036 1509
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 1507 4041
imp 4042 89
imp 4043 528
imp 511 4044
all 4045
all 4046
= 944 521
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 518 4052
imp 4053 89
imp 1531 4054
imp 1524 4055
imp 4047 4056
all 4057
all 4058
all 4059
all 4060
all 4061
spec 1540 364 1712
spec 4062 127 4063
spec 4035 112 4064
spec 4009 17 4065
spec 3970 2201 4066
spec 3946 5 4067
spec 3918 1 4068
mp 3903 4069 1712
mp 3499 4070 1712
mp 325 4071 1712
mp 1041 3902 4072
mp 3802 3859 4073
intro 4074
= 25 690
imp 4076 89
all 4077
imp 4078 89
imp 739 1756
imp 121 4080
spec 210 5 1712
spec 4081 519 4082
= 665 6
imp 4084 89
all 4085
imp 4086 89
imp 4087 121
spec 252 5 1712
spec 4088 519 4089
mp 3499 4090 1712
mp 4079 4083 4091
mp 3790 4092 1712
mp 925 4075 4093
mp 2250 1712 4094
intro 4095
* 17 865
s 4097
+ 4098 1
s 6
* 4100 127
s 4101
= 4099 4102
imp 4103 89
all 4104
imp 4105 89
* 1 4102
+ 4107 4097
= 364 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 4106 4113
imp 4114 89
subst 2053 5 519 1712 2055
s 3562
* 4117 127
s 4118
= 2307 4119
imp 4120 89
all 4121
imp 4122 89
* 1 4119
+ 4124 2305
= 364 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4123 4130
imp 4131 89
* 3495 112
s 4133
= 7 4134
imp 4135 89
all 4136
imp 4137 89
* 1 4134
+ 4139 5
= 127 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4138 4145
imp 4146 89
+ 2201 1
= 4148 4134
imp 4149 89
all 4150
imp 4151 89
+ 4139 519
= 127 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4152 4158
imp 4159 89
+ 3495 1
* 3562 127
s 4162
= 4161 4163
imp 4164 89
all 4165
imp 4166 89
* 1 4163
+ 4168 690
= 364 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4167 4174
imp 4175 89
= 7 4163
imp 4177 89
all 4178
imp 4179 89
+ 4168 5
= 364 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4180 4186
imp 4187 89
= 519 1
imp 4188 4189
imp 4176 4190
* 3637 364
s 4192
= 169 4193
imp 4194 89
all 4195
imp 4196 89
* 1 4193
+ 4198 17
= 512 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4197 4204
imp 4205 89
= 7 4193
imp 4207 89
all 4208
imp 4209 89
+ 4198 5
= 512 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 4210 4216
imp 4217 89
imp 4218 104
imp 4206 4219
all 4220
imp 1232 104
imp 1122 4222
all 4223
all 4224
= 690 462
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 460 4230
imp 4231 89
= 690 617
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 616 4237
imp 4238 89
imp 4239 104
imp 4232 4240
all 4241
all 4242
all 4243
spec 630 112 1712
spec 4244 17 4245
spec 4225 519 4246
spec 4221 512 4247
spec 4191 1 4248
* 3495 364
s 4250
= 4148 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 519
= 512 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
= 4161 3495
imp 4265 89
all 4266
imp 4267 89
+ 3562 1
= 4269 3562
imp 4270 89
all 4271
imp 4272 89
* 3562 512
s 4274
= 7 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 5
= 519 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
imp 4288 4188
imp 4273 4289
spec 3848 519 1712
spec 4290 512 4291
spec 92 2201 1712
mp 4268 4292 4293
mp 4264 4294 1712
mp 4160 4249 4295
= 169 425
imp 4297 89
all 4298
imp 4299 89
* 1 425
+ 4301 17
= 364 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
subst 4309 5 519 1712 1712
mp 4147 4296 4310
subst 4132 512 1 4311 1712
subst 4115 519 5 4116 4312
mp 2250 1712 4313
intro 4314
mp 3790 4096 4315
intro 4316
dne 4317
intro 4318
intro 4319
gen 4320
gen 4321
mp 3502 1712 4322
mp 3521 4323 1712
intro 4324
mp 3524 3788 4325
intro 4326
mp 3527 3734 4327
intro 4328
mp 3732 3733 4329
intro 4330
intro 4331
mp 3537 1712 1712
intro 4333
intro 4334
mp 3539 1712 4335
intro 4336
dne 4337
mp 3537 4332 4338
intro 4339
mp 3521 1712 1712
intro 4341
intro 4342
mp 3539 1712 4343
intro 4344
dne 4345
mp 3521 4340 4346
intro 4347
mp 3540 4348 1712
mp 3691 1712 4349
intro 4350
gen 4351
mp 3542 1712 4352
intro 4353
dne 4354
mp 3636 1712 4355
intro 4356
gen 4357
mp 3545 3606 4358
intro 4359
dne 4360
intro 4361
mp 679 1712 1712
intro 4363
intro 4364
mp 1546 1712 4365
intro 4366
dne 4367
mp 679 4362 4368
intro 4369
mp 1544 1712 1712
intro 4371
intro 4372
mp 1546 1712 4373
intro 4374
dne 4375
mp 1544 4370 4376
intro 4377
mp 1547 1712 1712
intro 4379
intro 4380
mp 1549 1712 4381
intro 4382
dne 4383
mp 1547 4378 4384
intro 4385
mp 1304 1712 1712
intro 4387
intro 4388
mp 1549 1712 4389
intro 4390
dne 4391
mp 1304 4386 4392
intro 4393
mp 1550 4394 1712
mp 3533 1712 4395
intro 4396
gen 4397
mp 1552 1712 4398
intro 4399
dne 4400
mp 3494 1712 4401
intro 4402
gen 4403
mp 1555 1712 4404
intro 4405
dne 4406
intro 4407
gen 4408
gen 4409
gen 4410
mp 1587 3467 4411
intro 4412
imp 1156 89
all 4414
imp 1516 89
all 4416
imp 4417 89
= 865 318
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 307 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
all 4428
spec 335 512 1712
spec 4429 364 4430
spec 4418 5 4431
= 169 1143
imp 4433 89
all 4434
imp 4435 89
+ 1148 17
= 690 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4436 4442
imp 4443 89
* 561 690
s 4445
= 7 4446
imp 4447 89
all 4448
imp 4449 89
* 1 4446
+ 4451 5
= 888 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4450 4457
imp 4458 89
= 169 384
imp 4460 89
all 4461
imp 4462 89
* 1 384
+ 4464 17
= 512 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
= 7 384
imp 4473 89
all 4474
imp 4475 89
+ 4464 5
= 512 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4476 4482
imp 4483 89
* 561 512
s 4485
= 169 4486
imp 4487 89
all 4488
imp 4489 89
* 1 4486
+ 4491 17
= 519 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4490 4497
imp 4498 89
= 7 4486
imp 4500 89
all 4501
imp 4502 89
+ 4491 5
= 519 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 4503 4509
imp 4510 89
imp 4511 104
imp 4499 4512
* 563 519
s 4514
= 169 4515
imp 4516 89
all 4517
imp 4518 89
* 1 4515
+ 4520 17
= 690 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4519 4526
imp 4527 89
= 7 4515
imp 4529 89
all 4530
imp 4531 89
+ 4520 5
= 690 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4532 4538
imp 4539 89
imp 4540 104
imp 4528 4541
all 4542
= 169 883
imp 4544 89
all 4545
imp 4546 89
+ 889 17
= 888 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4547 4553
imp 4554 89
imp 897 104
imp 4555 4556
all 4557
all 4558
= 865 462
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 460 4564
imp 4565 89
= 865 617
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 616 4571
imp 4572 89
imp 4573 104
imp 4566 4574
all 4575
all 4576
all 4577
spec 630 364 1712
spec 4578 127 4579
spec 4559 17 4580
spec 4543 1 4581
spec 4513 5 4582
= 665 127
imp 4584 89
all 4585
imp 4586 89
= 562 364
imp 4588 89
all 4589
imp 4590 89
imp 4459 4511
imp 4591 4592
imp 683 3939
all 4594
spec 4595 17 1712
spec 4593 1 4596
mp 4587 4597 1712
mp 1156 4598 1712
mp 4484 4583 4599
mp 4472 4600 1712
subst 4459 1 5 4601 1712
mp 4444 1712 4602
intro 4603
gen 4604
mp 4415 4432 4605
intro 4606
dne 4607
intro 4608
intro 4609
intro 4610
gen 4611
gen 4612
gen 4613
gen 4614
gen 4615
gen 4616
gen 4617
mp 1541 4413 4618
intro 4619
= 562 2210
imp 4621 89
all 4622
imp 4623 89
+ 2215 127
= 17 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4624 4630
imp 4631 89
imp 4632 89
imp 2208 4633
imp 4634 89
imp 4635 89
imp 1304 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 2235 104
imp 4644 4645
all 4646
all 4647
imp 1499 4648
all 4649
imp 1424 1328
all 4651
all 4652
= 562 1291
imp 4654 89
all 4655
imp 4656 89
+ 1296 127
= 17 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4657 4663
imp 4664 89
imp 4665 89
imp 4653 4666
imp 4667 89
imp 4668 89
imp 1304 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4653 1456
imp 4678 89
imp 4679 89
imp 1304 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 104
imp 4677 4689
all 4690
all 4691
ind 1499
imp 1424 1378
all 4694
all 4695
imp 4696 1456
imp 4697 89
imp 4698 89
imp 1304 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 1468
spec 1470 17 1712
spec 4708 1 4709
mp 4688 4710 1712
subst 1066 1 51 4711 2107
spec 4708 5 4709
mp 4677 4713 1712
subst 738 51 1 4712 4714
intro 4715
intro 4716
gen 4717
gen 4718
mp 4692 4693 4719
= 17 2282
imp 4721 89
imp 2281 4722
imp 4723 89
imp 4724 89
all 4725
= 665 3508
imp 4727 89
all 4728
imp 4729 89
+ 3513 112
= 17 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4730 4736
imp 4737 89
imp 4738 89
imp 3502 4739
imp 4740 89
imp 4741 89
imp 1304 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
= 169 888
imp 4751 89
all 4752
imp 4753 89
imp 4754 2320
all 4755
all 4756
* 2201 5
s 4758
= 665 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 112
= 17 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
imp 4772 89
imp 4757 4773
imp 4774 89
imp 4775 89
imp 1304 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 2337
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4750 4789
imp 1309 2320
all 4791
all 4792
imp 4793 1347
imp 4794 89
imp 4795 89
imp 1304 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 1362 3657
all 4805
all 4806
imp 4807 1397
imp 4808 89
imp 4809 89
imp 1304 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
* 1 512
= 5 4819
imp 4820 89
imp 4818 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4804 4826
all 4827
spec 1419 112 1712
spec 4828 17 4829
spec 4790 5 4830
mp 4644 4831 1712
= 17 2335
imp 4833 89
imp 4784 4834
imp 4835 89
imp 4836 89
all 4837
= 562 3508
imp 4839 89
all 4840
imp 4841 89
+ 3513 127
= 17 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4842 4848
imp 4849 89
imp 4850 89
imp 3502 4851
imp 4852 89
imp 4853 89
imp 1304 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 3561 89
imp 3609 4863
imp 4864 89
imp 4865 89
imp 1304 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 3881 3657
all 4875
all 4876
* 3495 5
s 4878
= 665 4879
imp 4880 89
all 4881
imp 4882 89
* 1 4879
+ 4884 112
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4883 4890
imp 4891 89
imp 4892 89
imp 4877 4893
imp 4894 89
imp 4895 89
imp 1304 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 4821
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4874 4909
imp 1309 3657
all 4911
all 4912
imp 4913 1347
imp 4914 89
imp 4915 89
imp 1304 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
* 5 944
s 4925
+ 4926 1
= 4927 1314
imp 4928 89
all 4929
imp 4930 89
+ 1319 4925
= 127 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4931 4937
imp 4938 89
imp 325 4939
imp 1362 4940
all 4941
all 4942
imp 4943 1397
imp 4944 89
imp 4945 89
imp 1304 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
* 1 519
= 5 4955
imp 4956 89
imp 4954 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4924 4962
all 4963
spec 1419 127 1712
spec 4964 112 4965
spec 4910 5 4966
mp 4862 4967 1712
= 112 17
* 17 512
= 4970 1
mp 4833 1712 1712
intro 4972
intro 4973
mp 4835 1712 4974
intro 4975
dne 4976
subst 769 17 2335 4977 3160
= 4970 4819
= 562 4759
imp 4980 89
all 4981
imp 4982 89
+ 4764 127
= 17 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 89
imp 4757 4992
imp 4993 89
imp 4994 89
imp 1304 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
= 2998 4879
imp 5004 89
all 5005
imp 5006 89
+ 4884 364
= 17 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5007 5013
imp 5014 89
imp 5015 89
imp 4877 5016
imp 5017 89
imp 5018 89
imp 1304 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 4904 738
imp 5027 5028
= 169 872
imp 5030 89
all 5031
imp 5032 89
imp 5033 4940
all 5034
all 5035
* 3562 5
s 5037
= 562 5038
imp 5039 89
all 5040
imp 5041 89
* 1 5038
+ 5043 127
= 17 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
imp 5051 89
imp 5036 5052
imp 5053 89
imp 5054 89
imp 1304 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
= 665 5038
imp 5064 89
all 5065
imp 5066 89
+ 5043 112
= 17 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5067 5073
imp 5074 89
imp 5075 89
imp 5036 5076
imp 5077 89
imp 5078 89
imp 1304 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 104
imp 5063 5088
all 5089
spec 5090 5 1712
spec 5029 1 5091
= 112 1588
imp 5093 89
imp 5003 5094
mp 5003 1712 1712
intro 5096
intro 5097
mp 5095 1712 5098
intro 5099
dne 5100
mp 5003 5092 5101
mp 4784 1712 1712
intro 5103
intro 5104
mp 4835 1712 5105
intro 5106
dne 5107
mp 4784 5102 5108
refl 1588
law 5110
subst 4979 5 1 5109 5111
subst 4971 2335 17 4978 5112
mp 5093 1712 1712
intro 5114
intro 5115
mp 5095 1712 5116
intro 5117
dne 5118
subst 2664 1588 17 5113 5119
mp 4969 1712 5120
intro 5121
gen 5122
mp 4838 4968 5123
intro 5124
dne 5125
mp 37 1712 5126
intro 5127
gen 5128
mp 4726 4832 5129
intro 5130
dne 5131
intro 5132
intro 5133
gen 5134
gen 5135
intro 5136
gen 5137
mp 4650 4720 5138
gen 5139
mp 1501 4620 5140
intro 5141
= 5 51
= 17 51
= 562 3767
imp 5145 89
all 5146
imp 5147 89
+ 3772 127
= 112 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5148 5154
imp 5155 89
= 112 1
imp 3780 5157
imp 5156 5158
= 169 1011
imp 5160 89
all 5161
imp 5162 89
+ 1016 17
= 127 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5163 5169
imp 5170 89
= 7 1011
imp 5172 89
all 5173
imp 5174 89
+ 1016 5
= 127 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5175 5181
imp 5182 89
imp 5183 104
imp 5171 5184
all 5185
= 512 462
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 460 5191
imp 5192 89
= 512 617
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 616 5198
imp 5199 89
imp 5200 104
imp 5193 5201
all 5202
all 5203
all 5204
spec 630 5 1712
spec 5205 1 5206
spec 628 0 5207
spec 5186 17 5208
spec 5159 51 5209
mp 1455 5210 1712
mp 1304 5211 1712
intro 5212
mp 1455 1712 1712
intro 5214
intro 5215
mp 1457 1712 5216
intro 5217
dne 5218
mp 1455 5213 5219
intro 5220
mp 1443 1712 1712
intro 5222
intro 5223
mp 1457 1712 5224
intro 5225
dne 5226
mp 1443 5221 5227
intro 5228
mp 1458 1712 1712
intro 5230
intro 5231
mp 1460 1712 5232
intro 5233
dne 5234
mp 1458 5229 5235
intro 5236
mp 1460 1712 4389
intro 5238
dne 5239
mp 1304 5237 5240
intro 5241
mp 1461 5242 1712
mp 5144 1712 5243
intro 5244
gen 5245
mp 1463 1712 5246
intro 5247
dne 5248
mp 5143 1712 5249
intro 5250
gen 5251
mp 1466 1712 5252
intro 5253
dne 5254
intro 5255
gen 5256
gen 5257
mp 1471 5142 5258
intro 5259
imp 4726 89
= 112 2335
imp 5262 89
imp 4784 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
* 563 17
s 5269
= 7 5270
imp 5271 89
all 5272
imp 5273 89
* 1 5270
+ 5275 5
= 112 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 5274 5281
imp 5282 89
imp 5283 89
all 5284
imp 3705 89
all 5286
imp 5287 89
all 5288
spec 335 5 1712
spec 5289 1 5290
spec 333 112 5291
= 127 4819
imp 5293 89
imp 4904 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
spec 5297 1 1712
= 127 1297
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 1295 5305
imp 5306 89
= 512 318
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 307 5312
imp 5313 89
= 512 2243
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 2242 5319
imp 5320 89
imp 5314 5321
imp 925 5322
all 5323
all 5324
= 169 2256
imp 5326 89
all 5327
imp 5328 89
+ 2261 17
= 127 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5329 5335
imp 5336 89
imp 5337 89
imp 5325 5338
imp 5339 89
imp 5340 89
imp 5307 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
spec 4782 17 1712
= 1290 3767
imp 5348 89
all 5349
imp 5350 89
+ 3772 51
= 112 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
* 1046 127
s 5360
= 1365 5361
imp 5362 89
all 5363
imp 5364 89
* 1 5361
+ 5366 1363
= 364 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
imp 1531 5374
imp 1362 5375
all 5376
all 5377
imp 5378 5284
imp 5379 89
imp 5380 89
imp 5359 5381
imp 5382 89
spec 5344 5 1712
mp 5359 1712 1712
= 665 3495
imp 5386 89
all 5387
imp 5388 89
* 1237 364
s 5390
= 2238 5391
imp 5392 89
all 5393
imp 5394 89
* 1 5391
+ 5396 2236
= 512 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5395 5402
imp 5403 89
imp 4484 5404
imp 5389 5405
* 1046 512
s 5407
= 2307 5408
imp 5409 89
all 5410
imp 5411 89
* 1 5408
+ 5413 2305
= 519 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
imp 528 5421
imp 3566 5422
all 5423
spec 5424 5 1712
spec 5406 1 5425
= 2728 2201
imp 5427 89
all 5428
imp 5429 89
= 665 690
imp 5431 89
all 5432
imp 5433 89
+ 690 1
= 5435 5
imp 5436 89
all 5437
imp 5438 89
imp 5439 1756
imp 5434 5440
spec 1769 512 1770
spec 5441 1305 5442
mp 1362 5443 1712
spec 102 512 1712
mp 5430 5444 5445
mp 2205 5426 5446
mp 1531 5447 1712
intro 5448
intro 5449
gen 5450
gen 5451
mp 5378 1712 5452
mp 5283 5453 1712
intro 5454
mp 5380 5385 5455
intro 5456
mp 5383 5384 5457
intro 5458
mp 5346 5347 5459
intro 5460
mp 4784 1712 5461
* 943 17
s 5463
= 1427 5464
imp 5465 89
all 5466
imp 5467 89
* 1 5464
+ 5469 1425
= 112 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5468 5475
imp 5476 89
= 562 5464
imp 5478 89
all 5479
imp 5480 89
+ 5469 127
= 112 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5481 5487
imp 5488 89
* 3506 112
s 5490
= 2998 5491
imp 5492 89
all 5493
imp 5494 89
* 1 5491
+ 5496 364
= 127 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
= 7 5491
imp 5505 89
all 5506
imp 5507 89
+ 5496 5
= 127 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5508 5514
imp 5515 89
imp 5516 2664
imp 5504 5517
* 3546 127
s 5519
= 169 5520
imp 5521 89
all 5522
imp 5523 89
* 1 5520
+ 5525 17
= 364 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 5524 5531
imp 5532 89
= 7 5520
imp 5534 89
all 5535
imp 5536 89
+ 5525 5
= 364 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5537 5543
imp 5544 89
imp 5545 104
imp 5533 5546
all 5547
imp 4484 104
imp 4472 5549
all 5550
all 5551
= 519 462
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 460 5557
imp 5558 89
= 519 617
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 616 5564
imp 5565 89
imp 5566 104
imp 5559 5567
all 5568
all 5569
all 5570
spec 630 17 1712
spec 5571 5 5572
spec 5552 561 5573
spec 5548 112 5574
spec 5518 2335 5575
mp 5489 5576 1712
= 2998 563
imp 5578 89
all 5579
imp 5580 89
+ 1305 1
= 5582 1305
imp 5583 89
all 5584
imp 5585 89
* 1305 112
s 5587
= 7 5588
imp 5589 89
all 5590
imp 5591 89
* 1 5588
+ 5593 5
= 127 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5592 5599
imp 5600 89
= 1312 5491
imp 5602 89
all 5603
imp 5604 89
+ 5496 1310
= 127 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5605 5611
imp 5612 89
imp 5601 5613
imp 5586 5614
imp 2205 5375
all 5616
spec 5617 127 1712
spec 5615 1 5618
spec 92 561 1712
mp 5581 5619 5620
mp 5283 5621 1712
mp 5477 5577 5622
mp 5262 5462 5623
intro 5624
mp 5265 5300 5625
intro 5626
mp 5299 1712 5627
intro 5628
gen 5629
mp 5285 5292 5630
intro 5631
dne 5632
intro 5633
mp 1346 1712 1712
intro 5635
intro 5636
mp 1348 1712 5637
intro 5638
dne 5639
mp 1346 5634 5640
intro 5641
mp 1331 1712 1712
intro 5643
intro 5644
mp 1348 1712 5645
intro 5646
dne 5647
mp 1331 5642 5648
intro 5649
mp 1349 1712 1712
intro 5651
intro 5652
mp 1351 1712 5653
intro 5654
dne 5655
mp 1349 5650 5656
intro 5657
mp 1351 1712 4389
intro 5659
dne 5660
mp 1304 5658 5661
intro 5662
mp 1352 5663 1712
mp 5268 1712 5664
intro 5665
gen 5666
mp 1354 1712 5667
intro 5668
dne 5669
mp 5261 1712 5670
intro 5671
gen 5672
mp 1357 1712 5673
intro 5674
dne 5675
intro 5676
gen 5677
gen 5678
gen 5679
mp 1420 5260 5680
intro 5681
+ 561 17
+ 5683 1
= 5684 135
imp 5685 89
all 5686
imp 5687 89
= 1279 5683
imp 5689 89
all 5690
imp 5691 89
+ 364 112
s 5693
+ 5694 1
+ 563 112
= 5695 5696
imp 5697 89
all 5698
imp 5699 89
+ 5696 1
= 5701 5
imp 5702 89
all 5703
imp 5704 89
= 5695 5
imp 5706 89
all 5707
imp 5708 89
imp 5705 5709
imp 5700 5710
+ 512 127
s 5712
+ 5713 1
= 5714 17
imp 5715 89
all 5716
imp 5717 89
= 5714 5
imp 5719 89
all 5720
imp 5721 89
imp 108 5722
imp 5718 5723
all 5724
+ 283 5
s 135
spec 125 5727 1712
spec 5725 5726 5728
spec 5711 25 5729
= 5727 5726
= 1278 1
imp 5732 5709
spec 110 5727 1712
spec 5733 5726 5734
= 1 5683
s 128
= 562 5737
spec 11 112 1712
spec 5738 5 5739
refl 5726
law 5741
subst 5736 5726 5727 5740 5742
mp 5731 5735 5743
mp 5692 5730 5744
= 2998 127
imp 5746 89
all 5747
imp 5748 89
= 5701 1894
imp 5750 89
all 5751
imp 5752 89
imp 121 5753
imp 5749 5754
= 5582 364
imp 5756 89
all 5757
imp 5758 89
+ 1305 17
+ 5760 1
= 5761 475
imp 5762 89
all 5763
imp 5764 89
imp 108 5765
imp 5759 5766
all 5767
= 4148 112
imp 5769 89
all 5770
imp 5771 89
+ 2201 17
+ 5773 1
= 5774 135
imp 5775 89
all 5776
imp 5777 89
imp 108 5778
imp 5772 5779
all 5780
all 5781
spec 144 283 1712
spec 5782 17 5783
spec 5768 5 5784
spec 5755 1 5785
mp 1277 5786 1712
mp 108 5787 1712
mp 5688 5745 5788
intro 5789
intro 5790
gen 5791
gen 5792
gen 5793
gen 5794
mp 1289 5682 5795
intro 5796
imp 1516 264
imp 1028 5798
all 5799
all 5800
imp 1516 5801
all 5802
imp 363 5803
all 5804
= 7 832
imp 5806 89
all 5807
imp 5808 89
+ 837 5
= 690 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5809 5815
imp 5816 89
imp 699 264
imp 683 5818
all 5819
all 5820
imp 5817 5821
spec 5804 17 1712
spec 92 17 1712
mp 2891 5823 5824
spec 5822 1 5825
mp 1232 5826 1712
intro 5827
* 1046 690
s 5829
= 7 5830
imp 5831 89
all 5832
imp 5833 89
* 1 5830
+ 5835 5
= 888 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5834 5841
imp 5842 89
= 169 561
imp 5844 89
all 5845
imp 5846 89
imp 5847 5798
all 5848
all 5849
imp 5843 5850
all 5851
imp 756 5852
imp 5804 5853
all 5854
= 7 802
imp 5856 89
all 5857
imp 5858 89
+ 807 5
= 690 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5859 5865
imp 5866 89
imp 1424 5818
all 5868
all 5869
imp 5867 5870
all 5871
imp 2754 5872
ind 5804
intro 3455
gen 5875
intro 5876
mp 5873 5874 5877
* 563 872
s 5879
= 7 5880
imp 5881 89
all 5882
imp 5883 89
* 1 5880
+ 5885 5
= 944 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5884 5891
imp 5892 89
imp 5893 89
all 5894
imp 4024 89
all 5896
imp 5897 89
= 4036 318
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 307 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
all 5908
spec 335 865 1712
spec 5909 888 5910
spec 5898 112 5911
= 25 127
imp 5913 89
all 5914
imp 5915 89
* 1305 865
s 5917
= 7 5918
imp 5919 89
all 5920
imp 5921 89
* 1 5918
+ 5923 5
= 872 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5922 5929
imp 5930 89
imp 5931 89
all 5932
imp 3985 89
all 5934
imp 5935 89
= 951 318
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 307 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
all 5946
spec 335 888 1712
spec 5947 690 5948
spec 5936 127 5949
= 113 364
imp 5951 89
all 5952
imp 5953 89
= 112 364
imp 5955 89
* 519 5
+ 1 5957
* 3506 944
s 5959
= 2998 5960
imp 5961 89
all 5962
imp 5963 89
* 1 5960
+ 5965 364
= 951 5966
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5964 5971
imp 5972 89
* 690 17
+ 5 5974
s 5975
+ 5976 1
= 5977 5960
imp 5978 89
all 5979
imp 5980 89
+ 5965 5975
= 951 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
* 888 112
+ 17 5990
s 5991
+ 5992 1
* 3546 951
s 5994
= 5993 5995
imp 5996 89
all 5997
imp 5998 89
* 1 5995
+ 6000 5991
= 4036 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 5999 6006
imp 6007 89
= 7 5995
imp 6009 89
all 6010
imp 6011 89
+ 6000 5
= 4036 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6012 6018
imp 6019 89
= 5975 1
imp 6020 6021
imp 6008 6022
* 3664 4036
s 6024
= 169 6025
imp 6026 89
all 6027
imp 6028 89
v n15
* 1 6025
+ 6031 17
= 6030 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6029 6037
imp 6038 89
= 7 6025
imp 6040 89
all 6041
imp 6042 89
+ 6031 5
= 6030 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6043 6049
imp 6050 89
imp 6051 104
imp 6039 6052
all 6053
* 283 6030
s 6055
= 169 6056
imp 6057 89
all 6058
imp 6059 89
v n16
* 1 6056
+ 6062 17
= 6061 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6060 6068
imp 6069 89
= 7 6056
imp 6071 89
all 6072
imp 6073 89
+ 6062 5
= 6061 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6074 6080
imp 6081 89
imp 6082 104
imp 6070 6083
all 6084
all 6085
v n17
= 6087 462
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 460 6092
imp 6093 89
= 6087 617
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 616 6099
imp 6100 89
imp 6101 104
imp 6094 6102
all 6103
all 6104
all 6105
spec 630 944 1712
spec 6106 872 6107
spec 6086 563 6108
spec 6054 5958 6109
spec 6023 127 6110
* 1305 944
s 6112
= 169 6113
imp 6114 89
all 6115
imp 6116 89
* 1 6113
+ 6118 17
= 951 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6117 6124
imp 6125 89
= 5582 888
imp 6127 89
all 6128
imp 6129 89
= 4148 865
imp 6131 89
all 6132
imp 6133 89
* 2201 951
s 6135
= 665 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 112
= 4036 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
* 2201 872
s 6150
= 7 6151
imp 6152 89
all 6153
imp 6154 89
* 1 6151
+ 6156 5
= 944 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6155 6162
imp 6163 89
+ 5 5990
s 6165
+ 6166 1
= 6167 5995
imp 6168 89
all 6169
imp 6170 89
+ 6000 6165
= 4036 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6171 6177
imp 6178 89
imp 6164 6179
imp 6149 6180
imp 6134 6181
= 4161 872
imp 6183 89
all 6184
imp 6185 89
* 3495 4036
s 6187
= 169 6188
imp 6189 89
all 6190
imp 6191 89
* 1 6188
+ 6193 17
= 6030 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6192 6199
imp 6200 89
* 3495 944
s 6202
= 7 6203
imp 6204 89
all 6205
imp 6206 89
* 1 6203
+ 6208 5
= 951 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6207 6214
imp 6215 89
* 865 17
+ 5 6217
s 6218
+ 6219 1
= 6220 6025
imp 6221 89
all 6222
imp 6223 89
+ 6031 6218
= 6030 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6224 6230
imp 6231 89
imp 6216 6232
imp 6201 6233
imp 6186 6234
all 6235
= 665 944
imp 6237 89
all 6238
imp 6239 89
* 283 951
s 6241
= 7 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 5
= 4036 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
* 872 17
+ 5 6256
s 6257
+ 6258 1
* 1237 6030
s 6260
= 6259 6261
imp 6262 89
all 6263
imp 6264 89
* 1 6261
+ 6266 6257
= 6061 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6265 6272
imp 6273 89
imp 6255 6274
imp 6070 6275
imp 6240 6276
all 6277
all 6278
spec 6279 364 1712
spec 6236 5 6280
spec 6182 1 6281
mp 6130 6282 1712
mp 6126 6283 1712
mp 5931 6284 1712
mp 5989 6111 6285
mp 5973 6286 1712
= 25 5975
imp 6288 89
all 6289
imp 6290 89
imp 121 635
imp 132 6292
= 2562 17
imp 6294 89
all 6295
imp 6296 89
imp 108 2566
imp 6297 6298
all 6299
spec 125 17 1712
spec 6300 5 6301
spec 6293 5958 6302
* 561 865
s 6304
= 665 6305
imp 6306 89
all 6307
imp 6308 89
* 1 6305
+ 6310 112
= 872 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6309 6316
imp 6317 89
= 562 512
imp 6319 89
all 6320
imp 6321 89
= 2998 519
imp 6323 89
all 6324
imp 6325 89
imp 5893 264
imp 6326 6327
imp 4024 363
imp 925 6329
all 6330
= 7 6136
imp 6332 89
all 6333
imp 6334 89
+ 6141 5
= 4036 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6335 6341
imp 6342 89
* 168 951
s 6344
= 7 6345
imp 6346 89
all 6347
imp 6348 89
* 1 6345
+ 6350 5
= 4036 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6349 6356
imp 6357 89
imp 6358 264
imp 4754 6359
all 6360
all 6361
imp 6343 6362
= 2625 888
imp 6364 89
all 6365
imp 6366 89
= 2625 1305
imp 6368 89
all 6369
imp 6370 89
= 4148 5
imp 6372 89
all 6373
imp 6374 89
= 2728 5
imp 6376 89
all 6377
imp 6378 89
imp 6375 6379
imp 5430 6380
= 5435 17
imp 6382 89
all 6383
imp 6384 89
imp 108 5439
imp 6385 6386
all 6387
spec 125 364 1712
spec 6388 563 6389
spec 6381 690 6390
spec 102 364 1712
mp 6371 6391 6392
mp 6130 6393 1712
mp 6367 1712 6394
spec 6363 5 6395
mp 6126 6396 1712
spec 6331 112 6397
spec 6328 17 6398
= 128 512
imp 6400 89
all 6401
imp 6402 89
imp 2664 89
= 2998 5
imp 6405 89
all 6406
imp 6407 89
imp 6404 6408
imp 2566 6409
spec 210 112 1712
spec 6410 364 6411
= 562 1305
imp 6413 89
all 6414
imp 6415 89
= 2998 6
imp 6417 89
all 6418
imp 6419 89
imp 6420 2566
spec 252 112 1712
spec 6421 364 6422
mp 6416 6423 1712
mp 6403 6412 6424
mp 5956 6425 1712
mp 6322 6399 6426
mp 6318 6427 1712
mp 117 6303 6428
+ 1950 1
= 6430 5975
imp 6431 89
all 6432
imp 6433 89
= 25 1950
imp 6435 89
all 6436
imp 6437 89
= 113 1010
imp 6439 89
all 6440
imp 6441 89
+ 1010 1
= 6443 5
imp 6444 89
all 6445
imp 6446 89
imp 6447 121
imp 6442 6448
= 128 17
imp 6450 89
all 6451
imp 6452 89
imp 108 635
imp 6453 6454
all 6455
spec 125 5 1712
spec 6456 1042 6457
spec 6449 5958 6458
= 5 1042
imp 738 121
spec 110 5 1712
spec 6461 1042 6462
= 1 1950
refl 1042
law 6465
subst 6464 1042 5 1956 6466
mp 6460 6463 6467
mp 6438 6459 6468
+ 5975 1
= 6470 5975
imp 6471 89
all 6472
imp 6473 89
= 6443 5991
imp 6475 89
all 6476
imp 6477 89
+ 5991 1
= 6479 5
imp 6480 89
all 6481
imp 6482 89
imp 6483 6447
imp 6478 6484
+ 1093 1
= 6486 17
imp 6487 89
all 6488
imp 6489 89
= 6486 5
imp 6491 89
all 6492
imp 6493 89
imp 108 6494
imp 6490 6495
all 6496
spec 125 1042 1712
spec 6497 5958 6498
spec 6485 5958 6499
+ 5974 1
= 6501 5975
imp 6502 89
all 6503
imp 6504 89
= 6430 5974
imp 6506 89
all 6507
imp 6508 89
= 6443 5990
imp 6510 89
all 6511
imp 6512 89
+ 5990 1
= 6514 5
imp 6515 89
all 6516
imp 6517 89
imp 6518 6447
imp 6513 6519
spec 6497 5957 6498
spec 6520 5958 6521
= 216 888
imp 6523 89
all 6524
imp 6525 89
* 888 5
= 6443 6527
imp 6528 89
all 6529
imp 6530 89
imp 121 6531
imp 6526 6532
= 216 865
imp 6534 89
all 6535
imp 6536 89
* 865 5
= 6430 6538
imp 6539 89
all 6540
imp 6541 89
imp 108 6542
imp 6537 6543
all 6544
= 6430 148
imp 6546 89
all 6547
imp 6548 89
imp 108 6549
imp 493 6550
all 6551
all 6552
spec 157 51 1712
spec 6553 519 6554
spec 6545 5 6555
spec 6533 5 6556
mp 903 6557 1712
mp 1887 6558 1935
mp 6509 6522 6559
+ 5957 1
= 6561 5958
spec 6503 1 1712
+ 5974 5
= 6564 1
+ 1 1310
= 1 5975
= 5975 8
= 926 3845
spec 66 519 1712
spec 6569 5 6570
refl 5958
law 6572
subst 6568 5957 1310 6571 6573
subst 6567 5958 6566 6574 6573
+ 1310 1
* 17 690
+ 6577 1
+ 1 6577
= 6578 6579
spec 15 1310 1712
spec 6580 1 6581
= 6564 13
refl 6561
law 6584
subst 6583 5957 1310 6571 6585
subst 6565 6576 6566 6582 6586
subst 6565 6566 5958 6575 6587
mp 6562 6563 6588
intro 6589
mp 6505 6560 6590
mp 6434 6500 6591
= 5958 5958
imp 6021 6483
spec 110 5958 1712
spec 6594 5958 6595
mp 6593 6596 6573
mp 6474 6592 6597
mp 6434 6469 6598
mp 6291 6429 6599
subst 635 5958 127 6287 6600
mp 5954 1712 6601
intro 6602
= 8 512
imp 6604 89
all 6605
imp 6606 89
= 665 5918
imp 6608 89
all 6609
imp 6610 89
+ 5923 112
= 872 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6611 6617
imp 6618 89
= 562 6151
imp 6620 89
all 6621
imp 6622 89
+ 6156 127
= 944 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6623 6629
imp 6630 89
imp 6164 5157
imp 6631 6632
= 169 6203
imp 6634 89
all 6635
imp 6636 89
+ 6208 17
= 951 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6637 6643
imp 6644 89
imp 6216 104
imp 6645 6646
all 6647
= 169 6242
imp 6649 89
all 6650
imp 6651 89
+ 6247 17
= 4036 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6652 6658
imp 6659 89
imp 6255 104
imp 6660 6661
all 6662
all 6663
= 6030 462
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 460 6669
imp 6670 89
= 6030 617
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 616 6676
imp 6677 89
imp 6678 104
imp 6671 6679
all 6680
all 6681
all 6682
spec 630 865 1712
spec 6683 888 6684
spec 6664 364 6685
spec 6648 17 6686
spec 6633 1 6687
* 6 872
s 6689
= 562 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 127
= 944 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
subst 6703 112 364 1712 1712
mp 6619 6688 6704
mp 5931 6705 1712
subst 769 17 1 6706 3160
= 8 5975
imp 6708 89
spec 6709 5957 1712
mp 6593 6710 6573
intro 6711
subst 108 5958 127 6287 6712
subst 6607 1 17 6707 6713
mp 5954 1712 6714
intro 6715
mp 5956 6603 6716
intro 6717
dne 6718
mp 5954 1712 6719
intro 6720
gen 6721
mp 5933 5950 6722
intro 6723
dne 6724
mp 5916 1712 6725
intro 6726
gen 6727
mp 5895 5912 6728
intro 6729
dne 6730
intro 6731
intro 6732
gen 6733
gen 6734
intro 6735
gen 6736
intro 6737
intro 6738
gen 6739
mp 5855 5878 6740
mp 5805 5828 6741
intro 6742
intro 6743
intro 6744
intro 6745
gen 6746
gen 6747
gen 6748
gen 6749
gen 6750
gen 6751
gen 6752
mp 1273 5797 6753
intro 6754
imp 1156 1208
imp 1141 6756
all 6757
all 6758
imp 363 6759
all 6760
= 665 832
imp 6762 89
all 6763
imp 6764 89
+ 837 112
= 690 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6765 6771
imp 6772 89
imp 860 1943
imp 6773 6774
* 563 690
s 6776
= 169 6777
imp 6778 89
all 6779
imp 6780 89
* 1 6777
+ 6782 17
= 888 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6781 6788
imp 6789 89
* 563 512
s 6791
= 7 6792
imp 6793 89
all 6794
imp 6795 89
* 1 6792
+ 6797 5
= 519 6798
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 6796 6803
imp 6804 89
imp 6805 1208
imp 6790 6806
all 6807
spec 6760 17 1712
mp 2891 6809 5824
spec 6808 5 6810
spec 6775 1 6811
mp 1122 6812 1712
mp 624 6813 1712
intro 6814
= 169 1239
imp 6816 89
all 6817
imp 6818 89
+ 1244 17
= 865 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6819 6825
imp 6826 89
* 1237 519
s 6828
= 7 6829
imp 6830 89
all 6831
imp 6832 89
* 1 6829
+ 6834 5
= 690 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6833 6840
imp 6841 89
imp 6842 1208
imp 6827 6843
all 6844
all 6845
imp 756 6846
imp 6760 6847
all 6848
* 51 690
s 6850
= 169 6851
imp 6852 89
all 6853
imp 6854 89
* 1 6851
+ 6856 17
= 888 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6855 6862
imp 6863 89
= 7 1079
imp 6865 89
all 6866
imp 6867 89
+ 1084 5
= 519 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 6868 6874
imp 6875 89
imp 6876 1208
imp 6864 6877
all 6878
all 6879
imp 2754 6880
ind 6760
imp 5867 1920
imp 815 6883
= 7 6851
imp 6885 89
all 6886
imp 6887 89
+ 6856 5
= 888 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6888 6894
imp 6895 89
imp 6896 104
imp 6864 6897
all 6898
= 7 1128
imp 6900 89
all 6901
imp 6902 89
+ 1133 5
= 865 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6903 6909
imp 6910 89
imp 6911 104
imp 1141 6912
all 6913
all 6914
= 872 462
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 460 6920
imp 6921 89
= 872 617
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 616 6927
imp 6928 89
imp 6929 104
imp 6922 6930
all 6931
all 6932
all 6933
spec 630 512 1712
spec 6934 364 6935
spec 6915 0 6936
spec 6899 0 6937
spec 6884 1 6938
mp 1092 6939 1712
mp 6876 6940 1712
* 1176 1
= 0 6942
= 216 6851
imp 6944 89
all 6945
imp 6946 89
+ 6856 0
= 888 6948
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 6947 6953
imp 6954 89
* 51 888
s 6956
= 216 6957
imp 6958 89
all 6959
imp 6960 89
* 1 6957
+ 6962 0
= 865 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6961 6968
imp 6969 89
= 7 6957
imp 6971 89
all 6972
imp 6973 89
+ 6962 5
= 865 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6974 6980
imp 6981 89
imp 6982 1920
imp 6970 6983
* 51 865
s 6985
= 169 6986
imp 6987 89
all 6988
imp 6989 89
* 1 6986
+ 6991 17
= 872 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6990 6997
imp 6998 89
= 7 6986
imp 7000 89
all 7001
imp 7002 89
+ 6991 5
= 872 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7003 7009
imp 7010 89
imp 7011 104
imp 6999 7012
all 7013
* 283 872
s 7015
= 169 7016
imp 7017 89
all 7018
imp 7019 89
* 1 7016
+ 7021 17
= 944 7022
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7020 7027
imp 7028 89
= 7 7016
imp 7030 89
all 7031
imp 7032 89
+ 7021 5
= 944 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7033 7039
imp 7040 89
imp 7041 104
imp 7029 7042
all 7043
all 7044
= 951 462
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 460 7050
imp 7051 89
= 951 617
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 616 7057
imp 7058 89
imp 7059 104
imp 7052 7060
all 7061
all 7062
all 7063
spec 630 690 1712
spec 7064 519 7065
spec 7045 0 7066
spec 7014 0 7067
spec 6984 5 7068
mp 6955 7069 1712
mp 6864 7070 1712
* 1176 0
= 1 7072
= 7072 1
* 1945 0
mul0 1945
law 7076
* 1 0
= 7072 7078
refl 7072
law 7080
subst 7079 1176 1945 1994 7081
subst 7074 7075 0 7077 7082
subst 7073 7072 0 7083 7081
subst 6943 0 5 7071 7084
subst 1943 0 1 6941 7085
intro 7086
intro 7087
gen 7088
gen 7089
intro 7090
mp 6881 6882 7091
= 7 6305
imp 7093 89
all 7094
imp 7095 89
+ 6310 5
= 872 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7096 7102
imp 7103 89
imp 7104 89
all 7105
spec 5936 17 5949
= 5 1733
* 563 888
s 7109
= 7 7110
imp 7111 89
all 7112
imp 7113 89
* 1 7110
+ 7115 5
= 865 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7114 7121
imp 7122 89
imp 7123 89
all 7124
imp 3961 89
all 7126
imp 7127 89
= 944 318
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 307 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
all 7138
spec 335 690 1712
spec 7139 519 7140
spec 7128 112 7141
= 17 1743
= 1159 5960
imp 7144 89
all 7145
imp 7146 89
+ 5965 1157
= 951 7148
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7147 7153
imp 7154 89
* 3506 865
s 7156
= 1180 7157
imp 7158 89
all 7159
imp 7160 89
* 1 7157
+ 7162 1178
= 872 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7161 7168
imp 7169 89
imp 7170 89
imp 7155 7171
imp 7172 89
imp 7173 89
all 7174
= 169 5880
imp 7176 89
all 7177
imp 7178 89
+ 5885 17
= 944 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7179 7185
imp 7186 89
= 2998 690
imp 7188 89
all 7189
imp 7190 89
= 665 6113
imp 7192 89
all 7193
imp 7194 89
+ 6118 112
= 951 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7195 7201
imp 7202 89
+ 5 127
s 7204
+ 7205 1
= 7206 5995
imp 7207 89
all 7208
imp 7209 89
+ 6000 7204
= 4036 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7210 7216
imp 7217 89
* 3546 872
s 7219
= 1180 7220
imp 7221 89
all 7222
imp 7223 89
* 1 7220
+ 7225 1178
= 944 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7224 7231
imp 7232 89
imp 7233 89
imp 7218 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 5931 7239
imp 7203 7240
imp 6130 7241
= 169 6136
imp 7243 89
all 7244
imp 7245 89
+ 6141 17
= 4036 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7246 7252
imp 7253 89
= 1159 6025
imp 7255 89
all 7256
imp 7257 89
+ 6031 1157
= 6030 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7258 7264
imp 7265 89
* 3664 944
s 7267
= 1180 7268
imp 7269 89
all 7270
imp 7271 89
* 1 7268
+ 7273 1178
= 951 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
imp 7281 89
imp 7266 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 6164 7287
imp 7254 7288
imp 6134 7289
all 7290
= 665 872
imp 7292 89
all 7293
imp 7294 89
* 283 4036
s 7296
= 169 7297
imp 7298 89
all 7299
imp 7300 89
* 1 7297
+ 7302 17
= 6030 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 7301 7308
imp 7309 89
* 283 944
s 7311
= 7 7312
imp 7313 89
all 7314
imp 7315 89
* 1 7312
+ 7317 5
= 951 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7316 7323
imp 7324 89
* 1160 6030
s 7326
= 1159 7327
imp 7328 89
all 7329
imp 7330 89
* 1 7327
+ 7332 1157
= 6061 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7331 7338
imp 7339 89
* 1160 951
s 7341
= 1180 7342
imp 7343 89
all 7344
imp 7345 89
* 1 7342
+ 7347 1178
= 4036 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7346 7353
imp 7354 89
imp 7355 89
imp 7340 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7325 7361
imp 7310 7362
imp 7295 7363
all 7364
all 7365
spec 7366 127 1712
spec 7291 5 7367
spec 7242 1 7368
mp 7191 7369 1712
mp 7187 7370 1712
mp 7123 7371 1712
* 1176 127
= 112 7373
* 1176 364
= 1 7375
+ 6942 5
= 562 7157
imp 7378 89
all 7379
imp 7380 89
+ 7162 127
= 872 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7381 7387
imp 7388 89
+ 1733 112
s 7390
+ 7391 1
= 7392 7220
imp 7393 89
all 7394
imp 7395 89
+ 7225 7390
= 944 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7396 7402
imp 7403 89
= 7 7220
imp 7405 89
all 7406
imp 7407 89
+ 7225 5
= 944 7409
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 7408 7414
imp 7415 89
= 1178 1
imp 7416 7417
imp 7404 7418
= 169 7268
imp 7420 89
all 7421
imp 7422 89
+ 7273 17
= 951 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7423 7429
imp 7430 89
= 7 7268
imp 7432 89
all 7433
imp 7434 89
+ 7273 5
= 951 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7435 7441
imp 7442 89
imp 7443 104
imp 7431 7444
all 7445
spec 6664 563 6685
spec 7446 7377 7447
spec 7419 112 7448
mp 7170 7449 1712
mp 7389 7450 1712
= 1178 6942
+ 17 127
s 7453
+ 7454 1
= 7455 5995
imp 7456 89
all 7457
imp 7458 89
+ 6000 7453
= 4036 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7459 7465
imp 7466 89
= 1157 1
imp 6020 7468
imp 7467 7469
spec 6054 42 6109
spec 7470 127 7471
mp 7155 7472 1712
mp 5973 7473 1712
+ 1177 1
* 1176 1157
= 7475 7476
= 169 5918
imp 7478 89
all 7479
imp 7480 89
+ 5923 17
= 872 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7481 7487
imp 7488 89
= 562 6136
imp 7490 89
all 7491
imp 7492 89
+ 6141 127
= 4036 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7493 7499
imp 7500 89
= 1 1743
imp 6164 7502
imp 7501 7503
imp 6216 1208
imp 6201 7505
all 7506
spec 7507 17 6395
spec 7504 5 7508
mp 7203 7509 1712
mp 7489 7510 1712
subst 2053 5 1733 7511 2055
+ 1177 1743
= 7513 1
+ 1 1844
+ 1 7515
* 1176 42
= 1 7476
= 7476 1
* 1945 42
* 1945 1157
= 7521 1
+ 42 42
+ 1157 1157
= 7524 1
+ 17 42
+ 1 7526
+ 112 1157
+ 5 7528
= 7529 8
+ 112 8
+ 5 113
= 7531 7532
+ 127 8
+ 5 128
= 7534 7535
all 7536
spec 34 17 1712
spec 7537 1 7538
spec 7533 17 7539
refl 7527
law 7541
subst 7530 7526 7515 7540 7542
+ 1157 1
= 7544 7532
spec 23 1 1712
spec 22 17 7546
spec 7545 42 7547
subst 7525 7527 7516 7543 7548
* 51 42
+ 7550 7550
* 51 1157
+ 7552 7552
= 7553 1
+ 42 7550
+ 1157 7552
= 7556 7544
= 7552 1
+ 55 1950
+ 1042 1010
= 7560 1
+ 5 1010
= 7562 8
spec 56 17 1712
refl 1960
law 7565
subst 7563 1950 17 7564 7566
+ 1 1010
= 7560 7568
refl 7559
law 7570
subst 7569 55 1 3241 7571
subst 7561 1960 42 7567 7572
* 51 8
+ 1042 55
= 7574 7575
all 7576
spec 74 51 1712
spec 7577 1 7578
spec 7576 17 7579
subst 7558 7559 42 7573 7580
refl 7555
law 7582
subst 7557 7550 42 7581 7583
+ 1 7552
= 7553 7585
refl 7551
law 7587
subst 7586 7550 42 7581 7588
subst 7554 7555 7523 7584 7589
spec 1968 42 1974
subst 7522 7551 7523 7590 7591
subst 7522 7523 7516 7549 7592
* 1 1157
= 7476 7594
refl 7517
law 7596
subst 7595 1176 1945 1994 7597
subst 7519 7520 7516 7593 7598
subst 7518 7517 7516 7599 7597
+ 2549 1844
+ 5 8
= 2530 7602
spec 22 1 7546
spec 7603 1844 7604
+ 2549 1733
+ 1880 1743
= 7607 2530
= 1743 1
* 1945 112
= 7610 1
+ 1010 1010
= 7612 1
+ 112 1010
= 7614 113
refl 1954
law 7616
subst 7615 1950 17 7564 7617
= 7612 7568
refl 1951
law 7620
subst 7619 1950 17 7564 7621
subst 7613 1954 1844 7618 7622
spec 1968 17 1974
subst 7611 1951 1844 7623 7624
= 1743 1409
refl 1733
law 7627
subst 7626 1176 1945 1994 7628
subst 7609 1947 1844 7625 7629
refl 7606
law 7631
subst 7608 1733 1844 7630 7632
+ 1 1743
= 7513 7634
= 1177 1
= 1946 1
= 1949 1
+ 1 55
= 1953 8
refl 7639
law 7641
subst 7640 55 1 3241 7642
+ 1 1042
= 1949 7644
refl 1967
law 7646
subst 7645 55 1 3241 7647
subst 7638 7639 2549 7643 7648
spec 1968 1 1974
subst 7637 1967 2549 7649 7650
= 1177 64
refl 6942
law 7653
subst 7652 1176 1945 1994 7654
subst 7636 1966 2549 7651 7655
+ 6942 1733
refl 7657
law 7658
subst 7635 6942 2549 7656 7659
subst 7514 7606 7601 7633 7660
subst 7514 7601 7516 7605 7661
subst 7514 7516 7517 7600 7662
subst 7477 1733 5 7512 7663
subst 7452 42 127 7474 7664
subst 7376 7377 112 7451 7665
intro 7666
mp 7170 1712 1712
intro 7668
intro 7669
mp 7172 1712 7670
intro 7671
dne 7672
mp 7170 7667 7673
intro 7674
mp 7155 1712 1712
intro 7676
intro 7677
mp 7172 1712 7678
intro 7679
dne 7680
mp 7155 7675 7681
intro 7682
mp 7173 7683 1712
mp 7374 1712 7684
intro 7685
gen 7686
mp 7175 7372 7687
intro 7688
dne 7689
mp 7143 1712 7690
intro 7691
gen 7692
mp 7125 7142 7693
intro 7694
dne 7695
mp 7108 1712 7696
intro 7697
gen 7698
mp 7106 7107 7699
intro 7700
dne 7701
intro 7702
intro 7703
gen 7704
gen 7705
intro 7706
intro 7707
gen 7708
mp 6849 7092 7709
mp 6761 6815 7710
intro 7711
intro 7712
intro 7713
intro 7714
intro 7715
gen 7716
gen 7717
gen 7718
gen 7719
gen 7720
gen 7721
gen 7722
mp 1220 6755 7723
intro 7724
+ 5 1074
= 7726 1
add0 1
law 7728
= 7726 8
mul0 0
law 7731
refl 1075
law 7733
subst 7730 1074 0 7732 7734
subst 7727 3396 1 7729 7735
gen 7736
mp 1077 7725 7737
intro 7738
= 7 425
imp 7740 89
all 7741
imp 7742 89
+ 4301 5
= 364 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 7743 7749
imp 7750 89
imp 264 7751
all 7752
= 169 303
imp 7754 89
all 7755
imp 7756 89
+ 317 17
= 127 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7757 7763
imp 7764 89
= 169 847
imp 7766 89
all 7767
imp 7768 89
+ 852 17
= 512 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7769 7775
imp 7776 89
imp 860 104
imp 7777 7778
all 7779
spec 4225 5 4246
spec 7780 1 7781
spec 626 5 7782
mp 325 7783 1712
spec 7752 5 1712
mp 1887 7785 1935
mp 7765 7784 7786
intro 7787
+ 4100 1
= 7789 4102
imp 7790 89
all 7791
imp 7792 89
+ 4107 6
= 364 7794
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 7793 7799
imp 7800 89
imp 423 7801
imp 7752 7802
all 7803
imp 1919 1024
ind 7752
intro 1712
mp 7805 7806 7807
= 7 1048
imp 7809 89
all 7810
imp 7811 89
+ 1053 5
= 512 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7812 7818
imp 7819 89
+ 51 55
= 1043 1
= 1 6
= 6 1
spec 15 1 1712
spec 14 51 7825
= 1 1809
= 1809 1
s 3396
= 1817 193
refl 7829
law 7831
subst 7830 3396 1 7729 7832
addS 1 0
law 7834
subst 7828 7829 193 7833 7835
refl 3414
law 7837
subst 7827 3414 193 7836 7838
subst 7824 3414 216 7826 7839
refl 193
law 7841
subst 7823 193 216 7840 7842
= 1043 216
refl 7821
law 7845
subst 7844 55 1 3241 7846
subst 7822 216 193 7843 7847
= 1045 5408
imp 7849 89
all 7850
imp 7851 89
+ 5413 1043
= 519 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7852 7858
imp 7859 89
imp 528 7860
imp 511 7861
all 7862
spec 7863 1 1712
spec 1063 1 7864
mp 423 7865 1712
= 25 168
imp 7867 89
all 7868
imp 7869 89
imp 186 108
imp 7870 7871
spec 125 1 1712
spec 124 193 7873
spec 7872 17 7874
spec 102 1 1712
mp 102 7875 7876
mp 423 7877 1712
mp 264 1712 7878
mp 7751 7866 7879
subst 7820 7821 193 7848 7880
intro 7881
intro 7882
gen 7883
mp 7804 7808 7884
mp 7753 7788 7885
intro 7886
intro 7887
intro 7888
gen 7889
gen 7890
gen 7891
gen 7892
mp 1073 7739 7893
intro 7894
= 8 364
imp 7896 89
all 7897
imp 7898 89
imp 881 4556
all 7900
all 7901
imp 7899 7902
all 7903
= 665 6777
imp 7905 89
all 7906
imp 7907 89
+ 6782 112
= 888 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7908 7914
imp 7915 89
imp 6805 738
imp 7916 7917
* 1305 888
s 7919
= 169 7920
imp 7921 89
all 7922
imp 7923 89
* 1 7920
+ 7925 17
= 865 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7924 7931
imp 7932 89
* 1305 519
s 7934
= 7 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 5
= 690 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
imp 7948 104
imp 7933 7949
all 7950
spec 7903 112 1712
mp 2703 7952 2747
spec 7951 5 7953
spec 7918 1 7954
mp 845 7955 1712
mp 860 7956 1712
intro 7957
* 1237 865
s 7959
= 169 7960
imp 7961 89
all 7962
imp 7963 89
* 1 7960
+ 7965 17
= 872 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7964 7971
imp 7972 89
* 1237 690
s 7974
= 7 7975
imp 7976 89
all 7977
imp 7978 89
* 1 7975
+ 7980 5
= 888 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7979 7986
imp 7987 89
imp 7988 104
imp 7973 7989
all 7990
all 7991
imp 730 7992
imp 7903 7993
all 7994
= 169 6957
imp 7996 89
all 7997
imp 7998 89
+ 6962 17
= 865 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7999 8005
imp 8006 89
imp 5867 104
imp 8007 8008
all 8009
all 8010
imp 2916 8011
ind 7903
imp 6982 104
imp 8007 8014
all 8015
= 7 867
imp 8017 89
all 8018
imp 8019 89
+ 873 5
= 872 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8020 8026
imp 8027 89
imp 8028 104
imp 881 8029
all 8030
all 8031
= 944 462
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 460 8037
imp 8038 89
= 944 617
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 616 8044
imp 8045 89
imp 8046 104
imp 8039 8047
all 8048
all 8049
all 8050
spec 630 519 1712
spec 8051 512 8052
spec 8032 0 8053
spec 8016 1 8054
spec 6898 0 8055
mp 5867 8056 1712
mp 815 8057 1712
subst 1066 1 0 8058 2107
= 665 6986
imp 8060 89
all 8061
imp 8062 89
+ 6991 112
= 872 8064
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 8063 8069
imp 8070 89
imp 7011 738
imp 8071 8072
* 51 872
s 8074
= 169 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 17
= 944 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
= 7 8075
imp 8089 89
all 8090
imp 8091 89
+ 8080 5
= 944 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 8092 8098
imp 8099 89
imp 8100 104
imp 8088 8101
all 8102
= 169 7312
imp 8104 89
all 8105
imp 8106 89
+ 7317 17
= 951 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8107 8113
imp 8114 89
imp 7325 104
imp 8115 8116
all 8117
all 8118
= 4036 462
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 460 8124
imp 8125 89
= 4036 617
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 616 8131
imp 8132 89
imp 8133 104
imp 8126 8134
all 8135
all 8136
all 8137
spec 630 888 1712
spec 8138 690 8139
spec 8119 0 8140
spec 8103 5 8141
spec 8073 0 8142
mp 8007 8143 1712
mp 6970 8144 1712
subst 738 0 1 8059 8145
intro 8146
intro 8147
gen 8148
gen 8149
intro 8150
mp 8012 8013 8151
* 561 872
s 8153
= 7 8154
imp 8155 89
all 8156
imp 8157 89
* 1 8154
+ 8159 5
= 944 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8158 8165
imp 8166 89
imp 8167 89
all 8168
spec 5898 17 5911
* 563 865
s 8171
= 7 8172
imp 8173 89
all 8174
imp 8175 89
* 1 8172
+ 8177 5
= 872 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8176 8183
imp 8184 89
imp 8185 89
all 8186
spec 5936 112 5949
= 888 0
imp 8189 750
= 7 872
imp 8191 89
all 8192
imp 8193 89
* 865 112
+ 8195 1
= 8196 5
imp 8197 89
imp 8194 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 6537 8203
imp 8204 89
imp 8190 8205
imp 8206 89
imp 8189 104
* 865 1
+ 8209 17
= 8210 5
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 3881 8215
imp 8216 89
imp 6537 8217
imp 8218 89
imp 8208 8219
imp 8220 89
* 865 127
+ 17 8222
s 8223
+ 8224 1
* 3546 4036
s 8226
= 8225 8227
imp 8228 89
all 8229
imp 8230 89
* 1 8227
+ 8232 8223
= 6030 8233
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 8231 8238
imp 8239 89
* 3546 944
s 8241
= 7 8242
imp 8243 89
all 8244
imp 8245 89
* 1 8242
+ 8247 5
= 951 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8246 8253
imp 8254 89
imp 8255 89
imp 8240 8256
imp 8257 89
imp 8258 89
imp 8221 8259
imp 8260 89
imp 8261 89
imp 8207 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
* 563 944
s 8270
= 169 8271
imp 8272 89
all 8273
imp 8274 89
* 1 8271
+ 8276 17
= 951 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8275 8282
imp 8283 89
= 2998 888
imp 8285 89
all 8286
imp 8287 89
= 5582 865
imp 8289 89
all 8290
imp 8291 89
* 1305 951
s 8293
= 665 8294
imp 8295 89
all 8296
imp 8297 89
* 1 8294
+ 8299 112
= 4036 8300
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
imp 8298 8305
imp 8306 89
* 1305 872
s 8308
= 7 8309
imp 8310 89
all 8311
imp 8312 89
* 1 8309
+ 8314 5
= 944 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8313 8320
imp 8321 89
= 865 0
imp 8323 750
= 216 872
imp 8325 89
all 8326
imp 8327 89
= 7 944
imp 8329 89
all 8330
imp 8331 89
* 872 112
+ 8333 1
= 8334 5
imp 8335 89
imp 8332 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8328 8341
imp 8342 89
imp 8324 8343
imp 8344 89
imp 8323 104
* 872 1
+ 8347 17
= 8348 5
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 5033 8353
imp 8354 89
imp 8328 8355
imp 8356 89
imp 8346 8357
imp 8358 89
* 872 364
+ 17 8360
s 8361
+ 8362 1
* 3664 6030
s 8364
= 8363 8365
imp 8366 89
all 8367
imp 8368 89
* 1 8365
+ 8370 8361
= 6061 8371
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 8369 8376
imp 8377 89
* 3664 951
s 8379
= 7 8380
imp 8381 89
all 8382
imp 8383 89
* 1 8380
+ 8385 5
= 4036 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 8384 8391
imp 8392 89
imp 8393 89
imp 8378 8394
imp 8395 89
imp 8396 89
imp 8359 8397
imp 8398 89
imp 8399 89
imp 8345 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8322 8408
imp 8307 8409
imp 8292 8410
= 4148 872
imp 8412 89
all 8413
imp 8414 89
* 2201 4036
s 8416
= 169 8417
imp 8418 89
all 8419
imp 8420 89
* 1 8417
+ 8422 17
= 6030 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8421 8428
imp 8429 89
* 2201 944
s 8431
= 7 8432
imp 8433 89
all 8434
imp 8435 89
* 1 8432
+ 8437 5
= 951 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8436 8443
imp 8444 89
= 872 0
imp 8446 750
= 216 944
imp 8448 89
all 8449
imp 8450 89
= 7 951
imp 8452 89
all 8453
imp 8454 89
* 944 112
+ 8456 1
= 8457 5
imp 8458 89
imp 8455 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8451 8464
imp 8465 89
imp 8447 8466
imp 8467 89
imp 8446 104
= 169 944
imp 8470 89
all 8471
imp 8472 89
* 944 1
+ 8474 17
= 8475 5
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8473 8480
imp 8481 89
imp 8451 8482
imp 8483 89
imp 8469 8484
imp 8485 89
* 944 127
+ 17 8487
s 8488
+ 8489 1
* 4117 6061
s 8491
= 8490 8492
imp 8493 89
all 8494
imp 8495 89
* 1 8492
+ 8497 8488
= 6087 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8496 8503
imp 8504 89
* 4117 4036
s 8506
= 7 8507
imp 8508 89
all 8509
imp 8510 89
* 1 8507
+ 8512 5
= 6030 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 8511 8518
imp 8519 89
imp 8520 89
imp 8505 8521
imp 8522 89
imp 8523 89
imp 8486 8524
imp 8525 89
imp 8526 89
imp 8468 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8445 8535
imp 8430 8536
imp 8415 8537
all 8538
= 944 0
imp 8540 750
= 216 951
imp 8542 89
all 8543
imp 8544 89
= 7 4036
imp 8546 89
all 8547
imp 8548 89
* 951 112
+ 8550 1
= 8551 5
imp 8552 89
imp 8549 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8545 8558
imp 8559 89
imp 8541 8560
imp 8561 89
imp 8540 104
= 169 951
imp 8564 89
all 8565
imp 8566 89
* 951 1
+ 8568 17
= 8569 5
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 8567 8574
imp 8575 89
imp 8545 8576
imp 8577 89
imp 8563 8578
imp 8579 89
* 951 127
+ 17 8581
s 8582
+ 8583 1
* 943 6087
s 8585
= 8584 8586
imp 8587 89
all 8588
imp 8589 89
v n18
* 1 8586
+ 8592 8582
= 8591 8593
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 8590 8598
imp 8599 89
* 943 6030
s 8601
= 7 8602
imp 8603 89
all 8604
imp 8605 89
* 1 8602
+ 8607 5
= 6061 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
imp 8606 8613
imp 8614 89
imp 8615 89
imp 8600 8616
imp 8617 89
imp 8618 89
imp 8580 8619
imp 8620 89
imp 8621 89
imp 8562 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 6255 8630
imp 6070 8631
imp 6240 8632
all 8633
all 8634
spec 8635 127 1712
spec 8539 5 8636
spec 8411 1 8637
mp 8288 8638 1712
mp 8284 8639 1712
mp 8185 8640 1712
= 127 112
= 364 127
= 512 1
= 8223 1
* 888 17
+ 5 8646
+ 17 8195
= 8648 1
+ 8646 5
+ 8195 17
= 8651 1
= 2998 8242
imp 8653 89
all 8654
imp 8655 89
+ 8247 364
= 951 8657
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 8656 8662
imp 8663 89
= 169 8380
imp 8665 89
all 8666
imp 8667 89
+ 8385 17
= 4036 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 8668 8674
imp 8675 89
imp 8393 104
imp 8676 8677
= 169 8507
imp 8679 89
all 8680
imp 8681 89
+ 8512 17
= 6030 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 8682 8688
imp 8689 89
imp 8520 104
imp 8690 8691
all 8692
spec 6086 1305 6108
spec 8693 1 8694
spec 8678 127 8695
mp 8255 8696 1712
mp 8664 8697 1712
imp 8323 2920
* 872 127
+ 8700 1
= 8701 17
imp 8702 89
imp 8332 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8328 8708
imp 8709 89
imp 8699 8710
imp 8711 89
imp 8323 1066
+ 8347 5
= 8714 17
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 8194 8719
imp 8720 89
imp 8328 8721
imp 8722 89
imp 8713 8723
imp 8724 89
imp 8725 8197
imp 8712 8726
imp 8446 751
* 944 17
+ 8729 1
= 8730 112
imp 8731 89
imp 8455 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8451 8737
imp 8738 89
imp 8728 8739
imp 8740 89
imp 8446 2053
+ 8474 5
= 8743 112
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 8332 8748
imp 8749 89
imp 8451 8750
imp 8751 89
imp 8742 8752
imp 8753 89
* 872 5
+ 8755 1
= 8756 17
imp 8754 8757
imp 8741 8758
all 8759
spec 799 1 1712
spec 798 888 8761
spec 8760 17 8762
spec 8727 5 8763
mp 8207 8764 1712
mp 8221 8765 1712
subst 8652 1 127 8698 8766
* 17 888
+ 5 8768
= 1 8651
+ 8768 5
* 112 865
+ 8772 1
+ 1 8772
= 8773 8774
spec 15 8768 1712
spec 8775 5 8776
= 8651 42
* 1 865
= 8209 8779
spec 66 888 1712
spec 8780 17 8781
refl 8650
law 8783
subst 8778 8646 8768 8782 8784
subst 8652 8771 8769 8777 8785
subst 8770 8650 8769 8786 8784
= 8648 25
refl 8647
law 8789
subst 8788 8646 8768 8782 8790
subst 8649 8769 8650 8787 8791
subst 8649 8650 127 8767 8792
+ 17 8209
= 8794 8648
= 1 127
= 665 8432
imp 8797 89
all 8798
imp 8799 89
+ 8437 112
= 951 8801
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 8800 8806
imp 8807 89
= 562 8417
imp 8809 89
all 8810
imp 8811 89
+ 8422 127
= 6030 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8812 8818
imp 8819 89
* 3495 6030
s 8821
= 2998 8822
imp 8823 89
all 8824
imp 8825 89
* 1 8822
+ 8827 364
= 6061 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 8826 8833
imp 8834 89
* 3495 951
s 8836
= 7 8837
imp 8838 89
all 8839
imp 8840 89
* 1 8837
+ 8842 5
= 4036 8843
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 8841 8848
imp 8849 89
imp 8850 2664
imp 8835 8851
* 3562 6061
s 8853
= 169 8854
imp 8855 89
all 8856
imp 8857 89
* 1 8854
+ 8859 17
= 6087 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8858 8865
imp 8866 89
* 3562 4036
s 8868
= 7 8869
imp 8870 89
all 8871
imp 8872 89
* 1 8869
+ 8874 5
= 6030 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8873 8880
imp 8881 89
imp 8882 104
imp 8867 8883
all 8884
= 2728 872
imp 8886 89
all 8887
imp 8888 89
= 5435 3495
imp 8890 89
all 8891
imp 8892 89
= 4161 5
imp 8894 89
all 8895
imp 8896 89
imp 8897 5439
imp 8893 8898
+ 888 1
= 8900 17
imp 8901 89
all 8902
imp 8903 89
= 8900 5
imp 8905 89
all 8906
imp 8907 89
imp 108 8908
imp 8904 8909
all 8910
spec 125 512 1712
spec 8911 1305 8912
spec 8899 865 8913
mp 5430 8914 5445
mp 8415 8915 1712
mp 8889 1712 8916
spec 8885 112 8917
spec 8852 17 8918
mp 8820 8919 1712
mp 8808 8920 1712
refl 112
law 8922
subst 8796 112 17 8921 8923
subst 8795 17 112 8924 8790
subst 8645 8647 127 8793 8925
= 5582 8227
imp 8927 89
all 8928
imp 8929 89
+ 8232 512
= 6030 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8930 8936
imp 8937 89
= 4148 8365
imp 8939 89
all 8940
imp 8941 89
+ 8370 519
= 6061 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8942 8948
imp 8949 89
= 7 8365
imp 8951 89
all 8952
imp 8953 89
+ 8370 5
= 6061 8955
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
imp 8954 8960
imp 8961 89
imp 8962 8644
imp 8950 8963
= 169 8492
imp 8965 89
all 8966
imp 8967 89
+ 8497 17
= 6087 8969
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 8968 8974
imp 8975 89
= 7 8492
imp 8977 89
all 8978
imp 8979 89
+ 8497 5
= 6087 8981
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 8980 8986
imp 8987 89
imp 8988 104
imp 8976 8989
all 8990
* 283 6087
s 8992
= 169 8993
imp 8994 89
all 8995
imp 8996 89
* 1 8993
+ 8998 17
= 8591 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8997 9004
imp 9005 89
= 7 8993
imp 9007 89
all 9008
imp 9009 89
+ 8998 5
= 8591 9011
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 9010 9016
imp 9017 89
imp 9018 104
imp 9006 9019
all 9020
all 9021
v n19
= 9023 462
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 460 9028
imp 9029 89
= 9023 617
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 616 9035
imp 9036 89
imp 9037 104
imp 9030 9038
all 9039
all 9040
all 9041
spec 630 4036 1712
spec 9042 951 9043
spec 9022 1305 9044
spec 8991 364 9045
spec 8964 6165 9046
mp 8938 9047 1712
mp 8240 9048 1712
subst 8644 6165 127 8926 9049
intro 9050
mp 8255 1712 1712
intro 9052
intro 9053
mp 8257 1712 9054
intro 9055
dne 9056
mp 8255 9051 9057
intro 9058
mp 8240 1712 1712
intro 9060
intro 9061
mp 8257 1712 9062
intro 9063
dne 9064
mp 8240 9059 9065
intro 9066
mp 8258 1712 1712
intro 9068
intro 9069
mp 8260 1712 9070
intro 9071
dne 9072
mp 8258 9067 9073
intro 9074
mp 8221 1712 1712
intro 9076
intro 9077
mp 8260 1712 9078
intro 9079
dne 9080
mp 8221 9075 9081
intro 9082
mp 8261 1712 1712
intro 9084
intro 9085
mp 8263 1712 9086
intro 9087
dne 9088
mp 8261 9083 9089
intro 9090
mp 8207 1712 1712
intro 9092
intro 9093
mp 8263 1712 9094
intro 9095
dne 9096
mp 8207 9091 9097
intro 9098
mp 8264 9099 1712
mp 8643 1712 9100
intro 9101
gen 9102
mp 8266 1712 9103
intro 9104
dne 9105
mp 8642 1712 9106
intro 9107
gen 9108
mp 8269 8641 9109
intro 9110
dne 9111
mp 4969 1712 9112
intro 9113
gen 9114
mp 8187 8188 9115
intro 9116
dne 9117
mp 37 1712 9118
intro 9119
gen 9120
mp 8169 8170 9121
intro 9122
dne 9123
intro 9124
intro 9125
gen 9126
gen 9127
intro 9128
intro 9129
gen 9130
mp 7995 8152 9131
mp 7904 7958 9132
intro 9133
intro 9134
intro 9135
intro 9136
intro 9137
gen 9138
gen 9139
gen 9140
gen 9141
gen 9142
gen 9143
gen 9144
gen 9145
mp 1009 7895 9146
intro 9147
imp 2920 750
= 2552 364
imp 9150 89
imp 730 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 359 9156
imp 9157 89
imp 9149 9158
imp 9159 89
imp 2920 8796
+ 2411 5
= 9162 364
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 756 9167
imp 9168 89
imp 359 9169
imp 9170 89
imp 9161 9171
imp 9172 89
imp 9173 761
imp 9160 9174
imp 359 9175
= 216 364
imp 9177 89
all 9178
imp 9179 89
= 127 0
imp 9181 751
= 7 512
imp 9183 89
all 9184
imp 9185 89
+ 1233 1
= 9187 512
imp 9188 89
imp 9186 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9180 9194
imp 9195 89
imp 9182 9196
imp 9197 89
= 1 364
imp 9181 9199
+ 2451 5
= 9201 512
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 730 9206
imp 9207 89
imp 9180 9208
imp 9209 89
imp 9200 9210
imp 9211 89
imp 9212 736
imp 9198 9213
imp 9180 9214
all 9215
= 757 519
imp 9217 89
imp 756 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 493 9223
imp 9224 89
imp 752 9225
imp 9226 89
= 1 512
imp 750 9228
= 771 519
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 423 9234
imp 9235 89
imp 493 9236
imp 9237 89
imp 9229 9238
imp 9239 89
= 783 512
imp 9241 89
imp 423 9242
imp 9243 89
imp 9240 9244
imp 9227 9245
imp 493 9246
all 9247
all 9248
spec 793 112 1712
spec 9249 17 9250
spec 9216 5 9251
spec 9176 1 9252
mp 493 9253 2761
mp 768 9254 1712
mp 782 9255 1712
mp 784 1712 1712
intro 9257
intro 9258
mp 786 9256 9259
intro 9260
dne 9261
mp 784 1712 9262
intro 9263
= 445 1
mp 770 1712 1712
intro 9266
intro 9267
mp 781 1712 9268
intro 9269
dne 9270
mp 750 9271 1712
spec 3 1 1712
= 445 13
= 348 1
* 0 5
spec 49 5 1712
= 348 1977
refl 69
law 9279
subst 9278 17 0 1712 9280
subst 9275 9276 0 9277 9281
refl 783
law 9283
subst 9274 69 0 9282 9284
subst 9265 2 1 9273 9285
subst 9265 1 112 9272 9286
mp 784 1712 9287
intro 9288
mp 2200 9264 9289
intro 9290
dne 9291
intro 9292
intro 9293
gen 9294
gen 9295
gen 9296
gen 9297
mp 800 9148 9298
intro 9299
mp 765 1712 1712
intro 9301
intro 9302
mp 767 1712 9303
intro 9304
dne 9305
mp 493 9306 1712
= 445 127
imp 9308 89
imp 1028 9309
imp 9310 89
+ 2411 17
= 9312 364
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 1028 9317
imp 9318 89
imp 720 9314
imp 9320 89
= 2557 512
imp 9322 89
imp 9186 9323
imp 9324 89
= 5 17
imp 9326 89
imp 5157 9327
+ 721 5
= 9329 364
imp 9330 89
imp 511 9331
imp 9332 89
+ 2367 17
= 9334 512
imp 9335 89
imp 1126 9336
imp 9337 89
+ 2450 1
= 9339 512
imp 9340 89
imp 9186 9341
imp 9342 89
= 127 5
imp 9344 739
imp 9345 89
imp 9343 9346
imp 9338 9347
= 562 519
imp 9349 89
all 9350
imp 9351 89
+ 2513 112
= 9353 519
imp 9354 89
imp 9352 9355
imp 9356 89
= 7 519
imp 9358 89
all 9359
imp 9360 89
+ 2720 1
= 9362 519
imp 9363 89
imp 9361 9364
imp 9365 89
= 364 5
imp 5157 89
imp 9367 9368
imp 9369 89
imp 9366 9370
imp 9357 9371
all 9372
= 2593 690
imp 9374 89
imp 5434 9375
imp 9376 89
= 7 690
imp 9378 89
all 9379
imp 9380 89
= 6561 690
imp 9382 89
imp 9381 9383
imp 9384 89
= 512 5
imp 9386 739
imp 9387 89
imp 9385 9388
imp 9377 9389
all 9390
all 9391
+ 908 17
= 9393 888
imp 9394 89
imp 3863 9395
imp 9396 89
* 690 5
+ 9398 1
= 9399 888
imp 9400 89
imp 907 9401
imp 9402 89
imp 9403 741
imp 9397 9404
all 9405
all 9406
all 9407
= 722 865
imp 9409 89
imp 720 9410
imp 9411 89
= 732 865
imp 9413 89
imp 730 9414
imp 9415 89
imp 9416 741
imp 9412 9417
all 9418
all 9419
all 9420
all 9421
spec 748 364 1712
spec 9422 127 9423
spec 9408 112 9424
spec 9392 5 9425
spec 9373 1 9426
spec 9348 17 9427
mp 9333 9428 1712
mp 9321 9429 1712
mp 9326 1712 1712
intro 9431
intro 9432
mp 9328 9430 9433
intro 9434
dne 9435
subst 9325 5 17 9436 1712
intro 9437
mp 720 1712 1712
mp 9313 9439 1712
intro 9440
mp 9321 9438 9441
mp 726 1712 9442
intro 9443
gen 9444
mp 9315 1712 9445
intro 9446
dne 9447
intro 9448
mp 9316 1712 1712
intro 9450
intro 9451
mp 9318 1712 9452
intro 9453
dne 9454
mp 9316 9449 9455
intro 9456
mp 1028 1712 1712
intro 9458
intro 9459
mp 9318 1712 9460
intro 9461
dne 9462
mp 1028 9457 9463
intro 9464
= 5 127
imp 2920 9466
imp 359 9319
imp 9468 89
imp 9467 9469
mp 9468 1712 1712
intro 9471
intro 9472
mp 9470 1712 9473
intro 9474
dne 9475
mp 359 9476 1712
mp 9319 9465 9477
intro 9478
mp 758 1712 1712
intro 9480
intro 9481
mp 760 1712 9482
intro 9483
dne 9484
mp 758 9479 9485
intro 9486
mp 756 1712 1712
intro 9488
intro 9489
mp 760 1712 9490
intro 9491
dne 9492
mp 756 9487 9493
intro 9494
mp 761 9495 1712
mp 9311 1712 9496
intro 9497
gen 9498
mp 763 9307 9499
intro 9500
dne 9501
intro 9502
intro 9503
intro 9504
gen 9505
gen 9506
gen 9507
gen 9508
mp 794 9300 9509
intro 9510
= 364 193
imp 9512 89
all 9513
spec 337 127 1712
= 216 283
imp 9516 89
all 9517
imp 9518 89
= 216 561
imp 9520 89
all 9521
imp 9522 89
imp 1766 229
imp 9523 9524
imp 108 229
imp 225 9526
all 9527
spec 125 51 1712
spec 9528 168 9529
spec 9525 127 9530
imp 97 220
spec 175 0 1712
spec 9532 17 9533
mp 2754 9534 2756
mp 9519 9531 9535
intro 9439
intro 9537
mp 725 1712 9538
intro 9539
dne 9540
mp 720 9536 9541
mp 9180 9515 9542
= 127 17
imp 737 89
imp 9544 9545
imp 9546 89
= 562 6
imp 9548 89
all 9549
imp 9550 89
* 193 127
+ 9552 112
= 9553 512
imp 9554 89
imp 9551 9555
imp 9556 89
* 193 17
+ 9558 5
= 9559 512
imp 9560 89
imp 173 9561
imp 9562 89
= 2562 112
imp 9564 89
all 9565
imp 9566 89
= 364 1
imp 6607 9568
imp 2633 9569
spec 214 127 1712
spec 9570 17 9571
= 665 168
imp 9573 89
all 9574
imp 9575 89
* 6 112
+ 9577 17
= 9578 519
+ 58 127
= 9580 519
imp 9581 363
imp 9579 9582
imp 9576 9583
= 562 283
imp 9585 89
all 9586
imp 9587 89
* 168 5
+ 9589 112
= 9590 690
* 168 1
+ 9592 364
= 9593 690
imp 9594 204
imp 9591 9595
imp 9588 9596
all 9597
= 2998 561
imp 9599 89
all 9600
imp 9601 89
+ 2077 127
= 9603 888
= 587 888
imp 9605 204
imp 9604 9606
imp 9602 9607
all 9608
all 9609
= 569 865
= 572 865
imp 9612 204
imp 9611 9613
imp 567 9614
all 9615
all 9616
all 9617
= 569 872
= 572 872
imp 9620 204
imp 9619 9621
imp 567 9622
all 9623
all 9624
all 9625
all 9626
spec 581 512 1712
spec 9627 1 9628
spec 9618 5 9629
spec 9610 112 9630
spec 9598 17 9631
spec 9584 127 9632
mp 173 9633 1712
mp 9560 9634 1712
mp 9554 9635 1712
mp 9567 9572 9636
= 2998 168
imp 9638 89
all 9639
imp 9640 89
* 6 364
+ 9642 127
= 9643 519
+ 58 17
= 9645 519
imp 9646 6607
imp 9644 9647
imp 9641 9648
= 5582 283
imp 9650 89
all 9651
imp 9652 89
+ 9589 364
= 9654 690
+ 9592 112
= 9656 690
imp 9657 204
imp 9655 9658
imp 9653 9659
all 9660
= 4148 561
imp 9662 89
all 9663
imp 9664 89
+ 2077 512
= 9666 888
imp 9667 9606
imp 9665 9668
all 9669
all 9670
spec 9618 112 9629
spec 9671 5 9672
spec 9661 127 9673
spec 9649 17 9674
mp 9551 9675 1712
mp 9554 9676 1712
mp 9560 9677 1712
mp 5954 9637 9678
mp 9544 1712 9679
+ 9552 5
= 9553 9681
= 2409 42
imp 9683 9544
+ 1 364
= 9685 13
imp 9686 9367
all 9687
spec 46 112 1712
spec 9688 5 9689
spec 9684 9552 9690
= 9643 1
= 9578 9645
refl 127
law 9694
subst 9199 127 17 9679 9695
refl 9559
law 9697
subst 9693 17 127 9696 9698
= 1 9578
subst 9700 9559 512 1712 9698
subst 4189 9559 9681 9699 9701
subst 9692 512 9681 9702 1712
mp 9682 9691 9703
mp 737 9680 9704
intro 9705
intro 9706
mp 9560 1712 1712
intro 9708
intro 9709
mp 9562 1712 9710
intro 9711
dne 9712
mp 9560 9707 9713
intro 9714
mp 173 1712 1712
intro 9716
intro 9717
mp 9562 1712 9718
intro 9719
dne 9720
mp 173 9715 9721
intro 9722
+ 1409 17
= 9724 519
imp 9725 89
imp 1756 9726
imp 9727 89
subst 9728 364 193 1712 1712
mp 9563 9723 9729
intro 9730
mp 9554 1712 1712
intro 9732
intro 9733
mp 9556 1712 9734
intro 9735
dne 9736
mp 9554 9731 9737
intro 9738
mp 9551 1712 1712
intro 9740
intro 9741
mp 9556 1712 9742
intro 9743
dne 9744
mp 9551 9739 9745
intro 9746
+ 2335 127
= 9748 519
imp 9749 89
imp 6408 9750
imp 9751 89
subst 9752 364 193 1712 1712
mp 9557 9747 9753
mp 9547 1712 9754
intro 9755
gen 9756
mp 9514 9543 9757
intro 9758
dne 9759
intro 9760
intro 9761
gen 9762
gen 9763
gen 9764
gen 9765
gen 9766
gen 9767
mp 749 9511 9768
intro 9769
imp 363 268
imp 229 9771
all 9772
+ 364 17
+ 9774 1
= 9775 5
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 9773 9780
imp 9781 89
imp 9782 89
imp 229 9783
imp 9784 89
imp 9785 89
all 9786
+ 512 112
+ 9788 1
= 9789 5
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 271 9794
imp 9795 89
imp 9796 89
imp 229 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
spec 281 113 1712
spec 9802 5 9803
imp 1516 325
imp 1362 9805
all 9806
all 9807
imp 9808 89
imp 1483 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 699 650
imp 683 9818
all 9819
all 9820
imp 9821 89
all 9822
imp 7899 268
imp 229 9824
all 9825
imp 1516 650
imp 1362 9827
all 9828
all 9829
imp 9830 89
all 9831
imp 9832 89
imp 2633 9833
imp 9826 9834
imp 229 9835
imp 3938 650
imp 511 9837
all 9838
all 9839
imp 9840 89
all 9841
imp 9842 89
imp 6379 9843
imp 271 9844
imp 229 9845
all 9846
= 872 521
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 518 9852
imp 9853 89
imp 9854 650
imp 511 9855
all 9856
all 9857
imp 9858 89
all 9859
imp 9860 89
imp 5439 9861
imp 271 9862
imp 229 9863
all 9864
all 9865
spec 663 127 1712
spec 9866 112 9867
spec 9847 17 9868
spec 9836 1 9869
mp 229 9870 1712
mp 9773 9871 1712
= 2562 9774
imp 9873 89
all 9874
imp 9875 89
= 2625 9788
imp 9877 89
all 9878
imp 9879 89
imp 9793 2633
imp 9880 9881
= 2728 17
imp 9883 89
all 9884
imp 9885 89
imp 108 6379
imp 9886 9887
all 9888
spec 125 127 1712
spec 9889 1894 9890
spec 9882 1 9891
= 1894 1894
spec 9874 5 1712
refl 1894
law 9895
mp 9893 9894 9896
intro 9897
mp 9876 9892 9898
mp 9779 9899 1712
mp 2566 9872 9900
= 2998 2256
imp 9902 89
all 9903
imp 9904 89
+ 2261 364
= 17 9906
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
imp 9905 9911
imp 9912 89
imp 3938 325
imp 925 9914
all 9915
all 9916
imp 9917 89
imp 9913 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
* 563 112
s 9927
= 562 9928
imp 9929 89
all 9930
imp 9931 89
* 1 9928
+ 9933 127
= 5 9934
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 9932 9939
imp 9940 89
= 127 1034
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 1032 9946
imp 9947 89
= 112 1034
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
imp 1032 9953
imp 9954 89
imp 9948 9955
imp 1362 9956
all 9957
all 9958
imp 9959 89
imp 9941 9960
imp 9961 89
imp 9962 89
all 9963
imp 7899 416
imp 229 9965
all 9966
imp 6607 497
imp 229 9968
all 9969
* 1305 127
s 9971
= 169 9972
imp 9973 89
all 9974
imp 9975 89
* 1 9972
+ 9977 17
= 5 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
imp 9976 9983
imp 9984 89
= 364 521
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 518 9990
imp 9991 89
imp 9992 535
imp 925 9993
all 9994
all 9995
imp 9996 89
imp 9985 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 264 10002
imp 9970 10003
imp 493 10004
imp 264 368
imp 229 10006
all 10007
= 5 4465
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 4463 10013
imp 10014 89
= 512 692
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 689 10020
imp 10021 89
= 112 692
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 689 10027
imp 10028 89
imp 10022 10029
imp 511 10030
all 10031
all 10032
imp 10033 89
imp 10015 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 363 10039
imp 10008 10040
imp 359 10041
all 10042
spec 551 1 1712
spec 550 5 10044
spec 10043 112 10045
spec 10005 17 10046
mp 225 10047 1712
mp 9967 10048 1712
= 9789 17
imp 10050 89
all 10051
imp 10052 89
= 113 9788
imp 10054 89
all 10055
imp 10056 89
+ 519 127
= 128 10058
imp 10059 89
all 10060
imp 10061 89
+ 10058 1
= 10063 5
imp 10064 89
all 10065
imp 10066 89
imp 10067 635
imp 10062 10068
spec 6300 9774 6301
spec 10069 5 10070
+ 17 364
= 10072 9774
spec 10055 364 1712
spec 2463 364 2464
mp 10073 10074 10075
intro 10076
mp 10057 10071 10077
mp 10053 10078 1712
mp 117 10049 10079
= 5582 4759
imp 10081 89
all 10082
imp 10083 89
+ 4764 512
= 17 10085
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
imp 10084 10090
imp 10091 89
imp 3961 325
imp 4754 10093
all 10094
all 10095
imp 10096 89
imp 10092 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
spec 10103 1 1712
imp 1516 9955
imp 1362 10107
all 10108
all 10109
imp 10110 89
imp 9941 10111
imp 10112 89
spec 9921 17 1712
mp 9941 1712 1712
= 364 1225
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 1224 10120
imp 10121 89
= 127 1225
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
imp 1224 10127
imp 10128 89
imp 10122 10129
imp 5434 10130
= 364 692
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 689 10136
imp 10137 89
imp 10022 10138
imp 4754 10139
all 10140
spec 10141 5 1712
spec 10131 1 10142
mp 1362 10143 1712
imp 6911 10122
imp 5434 10145
imp 3961 10022
imp 4754 10147
all 10148
spec 10149 5 1712
spec 10146 1 10150
mp 1362 10151 1712
mp 1516 10152 1712
mp 9948 10144 10153
intro 10154
intro 10155
gen 10156
gen 10157
mp 10110 10115 10158
intro 10159
mp 10113 10114 10160
intro 10161
mp 9923 10106 10162
intro 10163
intro 10164
mp 9959 1712 1712
intro 10166
intro 10167
mp 9961 1712 10168
intro 10169
dne 10170
mp 9959 10165 10171
intro 10172
intro 10115
intro 10174
mp 9961 1712 10175
intro 10176
dne 10177
mp 9941 10173 10178
intro 10179
mp 9962 10180 1712
mp 10105 1712 10181
intro 10182
gen 10183
mp 9964 10080 10184
intro 10185
dne 10186
mp 9926 1712 10187
intro 10188
gen 10189
mp 9823 9901 10190
intro 10191
dne 10192
intro 10193
mp 9779 1712 1712
intro 10195
intro 10196
mp 9781 1712 10197
intro 10198
dne 10199
mp 9779 10194 10200
intro 10201
mp 9773 1712 1712
intro 10203
intro 10204
mp 9781 1712 10205
intro 10206
dne 10207
mp 9773 10202 10208
intro 10209
mp 9782 1712 1712
intro 10211
intro 10212
mp 9784 1712 10213
intro 10214
dne 10215
mp 9782 10210 10216
intro 10217
mp 229 1712 1712
intro 10219
intro 10220
mp 9784 1712 10221
intro 10222
dne 10223
mp 229 10218 10224
intro 10225
mp 9785 10226 1712
mp 9817 1712 10227
intro 10228
gen 10229
mp 9787 9804 10230
intro 10231
dne 10232
gen 10233
gen 10234
gen 10235
gen 10236
mp 716 9770 10237
intro 10238
imp 699 9955
imp 1028 10240
all 10241
all 10242
imp 10243 89
all 10244
imp 10245 89
imp 264 10246
all 10247
spec 10247 5 1712
mp 1887 10249 1935
intro 10250
imp 5847 10240
all 10252
all 10253
imp 10254 89
all 10255
imp 10256 89
imp 423 10257
imp 10247 10258
all 10259
imp 1424 651
all 10261
all 10262
imp 10263 89
all 10264
imp 10265 89
imp 1919 10266
ind 10247
= 0 318
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
imp 307 10273
imp 10274 89
imp 1041 10275
imp 1424 10276
all 10277
all 10278
spec 10264 0 1712
mp 10279 10280 3455
intro 10281
intro 10282
mp 10267 10268 10283
mp 264 1712 1712
= 169 563
imp 10286 89
all 10287
imp 10288 89
imp 1516 535
imp 10289 10290
all 10291
all 10292
imp 10293 89
all 10294
imp 10295 89
imp 1232 89
all 10297
imp 699 89
all 10299
imp 10300 89
= 888 318
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 307 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
all 10311
spec 335 364 1712
spec 10312 127 10313
spec 10301 5 10314
imp 3938 10029
imp 1309 10316
all 10317
all 10318
imp 10319 89
all 10320
imp 10321 89
= 5 7770
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 7769 10327
imp 10328 89
imp 10138 10029
imp 683 10330
all 10331
all 10332
imp 10333 89
imp 10329 10334
imp 10335 89
imp 10336 89
all 10337
= 59 512
imp 10339 89
all 10340
imp 10341 89
imp 7899 10342
imp 229 10343
all 10344
= 169 6792
imp 10346 89
all 10347
imp 10348 89
+ 6797 17
= 5 10350
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
imp 10349 10355
imp 10356 89
= 512 1509
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 1507 10362
imp 10363 89
= 112 1509
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 1507 10369
imp 10370 89
imp 10364 10371
imp 1362 10372
all 10373
all 10374
imp 10375 89
imp 10357 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 7899 10381
imp 10345 10382
imp 9180 10383
= 216 512
imp 10385 89
all 10386
imp 10387 89
= 59 519
imp 10389 89
all 10390
imp 10391 89
imp 264 10392
imp 229 10393
all 10394
= 5 4437
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 4436 10400
imp 10401 89
= 519 3931
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 3929 10407
imp 10408 89
= 112 3931
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 3929 10414
imp 10415 89
imp 10409 10416
imp 511 10417
all 10418
all 10419
imp 10420 89
imp 10402 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 6607 10426
imp 10395 10427
imp 10388 10428
all 10429
= 690 521
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 518 10435
imp 10436 89
imp 10437 535
imp 511 10438
all 10439
all 10440
imp 10441 89
imp 507 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 264 10447
imp 500 10448
imp 493 10449
all 10450
all 10451
spec 551 5 1712
spec 10452 112 10453
spec 10430 17 10454
spec 10384 1 10455
mp 359 10456 1712
= 8 519
imp 10458 89
all 10459
imp 10460 89
imp 10461 10342
imp 229 10462
spec 10463 1 1712
mp 229 10464 1712
= 25 364
imp 10466 89
all 10467
imp 10468 89
imp 2566 108
imp 10469 10470
spec 124 112 7873
spec 10471 364 10472
mp 363 10473 1712
mp 6403 10474 1712
mp 6607 10465 10475
intro 10476
intro 10477
gen 10478
mp 371 10457 10479
= 2728 127
imp 10481 89
all 10482
imp 10483 89
imp 5439 108
imp 4079 10485
spec 124 512 7873
spec 10486 112 10487
= 8 690
imp 10489 89
all 10490
imp 10491 89
imp 5817 10492
= 8 888
imp 10494 89
all 10495
imp 10496 89
imp 1516 10497
all 10498
= 8 865
imp 10500 89
all 10501
imp 10502 89
imp 4425 10503
all 10504
all 10505
spec 556 512 1712
spec 10506 364 10507
spec 10499 17 10508
spec 10493 1 10509
mp 1232 10510 1712
mp 10461 10488 10511
mp 10484 10512 1712
mp 363 10480 10513
imp 3961 10371
imp 2205 10515
all 10516
all 10517
imp 10518 89
all 10519
imp 10520 89
spec 10519 1 1712
= 5 364
imp 10523 89
= 512 890
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 887 10529
imp 10530 89
= 127 890
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 887 10536
imp 10537 89
imp 10531 10538
imp 864 10539
= 364 3931
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 3929 10545
imp 10546 89
imp 10409 10547
imp 925 10548
all 10549
spec 10550 5 1712
spec 10540 1 10551
mp 683 10552 1712
imp 8028 10531
imp 864 10554
imp 3985 10409
imp 925 10556
all 10557
spec 10558 5 1712
spec 10555 1 10559
mp 683 10560 1712
mp 3938 10561 1712
mp 10138 10553 10562
intro 10563
= 25 512
imp 10565 89
all 10566
imp 10567 89
spec 4081 364 4082
spec 4088 364 4089
mp 1309 10570 1712
mp 10568 10569 10571
mp 10524 10572 1712
mp 683 10564 10573
mp 10029 1712 10574
intro 10575
* 6 690
s 10577
= 169 10578
imp 10579 89
all 10580
imp 10581 89
* 1 10578
+ 10583 17
= 127 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 10582 10589
imp 10590 89
subst 2053 5 364 1712 2055
= 7 7920
imp 10593 89
all 10594
imp 10595 89
+ 7925 5
= 865 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 10596 10602
imp 10603 89
* 2201 690
s 10605
= 7 10606
imp 10607 89
all 10608
imp 10609 89
* 1 10606
+ 10611 5
= 127 10612
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 10610 10617
imp 10618 89
= 562 7920
imp 10620 89
all 10621
imp 10622 89
+ 7925 127
= 865 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10623 10629
imp 10630 89
* 2201 865
s 10632
= 2998 10633
imp 10634 89
all 10635
imp 10636 89
* 1 10633
+ 10638 364
= 872 10639
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 10637 10644
imp 10645 89
= 7 10633
imp 10647 89
all 10648
imp 10649 89
+ 10638 5
= 872 10651
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 10650 10656
imp 10657 89
imp 10658 2664
imp 10646 10659
* 3495 872
s 10661
= 169 10662
imp 10663 89
all 10664
imp 10665 89
* 1 10662
+ 10667 17
= 944 10668
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
imp 10666 10673
imp 10674 89
= 7 10662
imp 10676 89
all 10677
imp 10678 89
+ 10667 5
= 944 10680
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 10679 10685
imp 10686 89
imp 10687 104
imp 10675 10688
all 10689
spec 8119 364 8140
spec 10690 112 10691
spec 10660 1 10692
mp 10631 10693 1712
mp 10604 10694 1712
subst 10619 112 1 10695 1712
intro 10696
* 6 865
s 10698
= 169 10699
imp 10700 89
all 10701
imp 10702 89
* 1 10699
+ 10704 17
= 872 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10703 10710
imp 10711 89
refl 364
law 10713
subst 9228 364 5 10592 10714
subst 10712 5 364 10715 1712
mp 10604 10697 10716
subst 10591 364 5 10592 10717
mp 10029 1712 10718
intro 10719
mp 10524 10576 10720
intro 10721
dne 10722
intro 10723
intro 10724
gen 10725
gen 10726
mp 10319 10522 10727
intro 10728
intro 10729
mp 10333 1712 1712
intro 10731
intro 10732
mp 10335 1712 10733
intro 10734
dne 10735
mp 10333 10730 10736
intro 10737
mp 10329 1712 1712
intro 10739
intro 10740
mp 10335 1712 10741
intro 10742
dne 10743
mp 10329 10738 10744
intro 10745
mp 10336 10746 1712
mp 10521 1712 10747
intro 10748
gen 10749
mp 10338 10514 10750
intro 10751
dne 10752
mp 10322 1712 10753
intro 10754
gen 10755
mp 10298 10315 10756
intro 10757
dne 10758
mp 10296 1712 10759
intro 10760
gen 10761
mp 10245 10285 10762
intro 10763
dne 10764
intro 10765
mp 264 10766 7878
intro 10767
intro 10768
gen 10769
mp 10260 10284 10770
mp 10248 10251 10771
intro 10772
intro 10773
intro 10774
gen 10775
gen 10776
gen 10777
gen 10778
mp 664 10239 10779
intro 10780
+ 470 5
= 10782 364
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
imp 616 10787
imp 10788 89
+ 470 17
= 10790 364
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 460 10795
imp 10796 89
= 665 847
imp 10798 89
all 10799
imp 10800 89
* 847 1
+ 10802 112
= 10803 512
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10801 10808
imp 10809 89
+ 10802 5
= 10811 512
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 851 10816
imp 10817 89
imp 10818 738
imp 10810 10819
* 6792 1
+ 10821 17
= 10822 519
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
imp 10349 10827
imp 10828 89
+ 10821 5
= 10830 519
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 6796 10835
imp 10836 89
imp 10837 104
imp 10829 10838
all 10839
= 587 690
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 586 10845
imp 10846 89
= 289 690
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 287 10852
imp 10853 89
imp 10854 104
imp 10847 10855
all 10856
all 10857
spec 606 127 1712
spec 10858 302 10859
spec 10840 5 10860
spec 10820 1 10861
imp 860 10818
* 514 1
+ 10864 5
= 10865 519
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 518 10870
imp 10871 89
imp 528 10872
all 10873
= 690 318
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 307 10879
imp 10880 89
= 309 690
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 307 10886
imp 10887 89
imp 10881 10888
all 10889
all 10890
spec 611 127 1712
spec 10891 112 10892
spec 10874 17 10893
spec 10863 5 10894
mp 469 10895 1712
mp 10797 10862 10896
spec 10863 1 10894
mp 624 10898 1712
mp 10789 10897 10899
intro 10900
intro 10901
gen 10902
gen 10903
gen 10904
gen 10905
gen 10906
mp 631 10781 10907
intro 10908
mp 307 1712 1712
intro 10910
intro 10911
mp 324 1712 10912
intro 10913
dne 10914
mp 307 1712 10915
mp 322 1712 1712
intro 10917
intro 10918
mp 324 1712 10919
intro 10920
dne 10921
spec 10792 1 1712
* 428 5
+ 10924 17
= 10925 1
subst 9199 127 318 1712 9695
= 10925 42
= 470 461
spec 66 303 1712
spec 10929 1 10930
refl 309
law 10932
subst 10928 308 317 10931 10933
subst 10926 318 127 10927 10934
mp 310 10923 10935
intro 10936
mp 10794 1712 10937
intro 10938
gen 10939
mp 321 10922 10940
intro 10941
dne 10942
mp 313 10916 10943
intro 10944
intro 10945
gen 10946
gen 10947
gen 10948
gen 10949
mp 612 10909 10950
intro 10951
imp 573 89
all 10953
+ 568 17
= 569 10955
= 2409 2462
imp 10957 8642
spec 9688 17 9689
spec 10958 568 10959
+ 5269 127
= 10961 1
* 563 1
+ 10963 112
+ 5269 112
= 10964 10965
imp 264 738
imp 121 10967
spec 214 5 1712
spec 10968 1 10969
= 665 563
imp 10971 89
all 10972
imp 10973 89
+ 1382 112
= 10975 512
+ 10963 127
= 10977 512
imp 10978 204
imp 10976 10979
imp 6416 10980
= 2998 2201
imp 10982 89
all 10983
imp 10984 89
+ 2255 127
= 10986 519
* 1305 1
+ 10988 364
= 10989 519
imp 10990 204
imp 10987 10991
imp 10985 10992
all 10993
= 5582 3495
imp 10995 89
all 10996
imp 10997 89
+ 4758 364
= 10999 690
* 2201 1
+ 11001 17
= 11002 690
imp 11003 204
imp 11000 11004
imp 10998 11005
all 11006
all 11007
= 562 3562
imp 11009 89
all 11010
imp 11011 89
+ 4878 112
= 11013 888
* 3495 1
+ 11015 17
= 11016 888
imp 11017 204
imp 11014 11018
imp 11012 11019
all 11020
all 11021
all 11022
all 9618
spec 581 364 1712
spec 11024 127 11025
spec 11023 17 11026
spec 11008 112 11027
spec 10994 1 11028
spec 10981 5 11029
mp 10974 11030 1712
mp 573 11031 1712
mp 570 11032 1712
mp 108 10970 11033
= 2998 1305
imp 11035 89
all 11036
imp 11037 89
= 10961 512
= 10964 512
imp 11040 264
imp 11039 11041
imp 11038 11042
= 5582 2201
imp 11044 89
all 11045
imp 11046 89
+ 2255 364
= 11048 519
+ 10988 127
= 11050 519
imp 11051 204
imp 11049 11052
imp 11047 11053
all 11054
= 4148 3495
imp 11056 89
all 11057
imp 11058 89
+ 4758 512
= 11060 690
imp 11061 11004
imp 11059 11062
all 11063
all 11064
spec 11023 112 11026
spec 11065 17 11066
spec 11055 5 11067
spec 11043 1 11068
mp 567 11069 1712
mp 570 11070 1712
mp 573 11071 1712
mp 204 11034 11072
subst 2053 5 1 11073 2055
subst 1066 1 5 11074 2107
refl 10955
law 11076
subst 10966 5 1 11075 11077
= 1 10975
refl 572
law 11080
subst 11079 572 364 1712 11081
subst 8644 572 10955 11078 11082
subst 10962 364 10955 11083 1712
mp 10956 10960 11084
mp 4969 1712 11085
intro 11086
gen 11087
mp 10954 1712 11088
intro 11089
dne 11090
mp 37 1712 11091
intro 11092
gen 11093
mp 590 1712 11094
intro 11095
dne 11096
intro 11097
mp 598 1712 1712
intro 11099
intro 11100
mp 600 1712 11101
intro 11102
dne 11103
mp 598 11098 11104
intro 11105
mp 287 1712 1712
intro 11107
intro 11108
mp 600 1712 11109
intro 11110
dne 11111
mp 287 11106 11112
intro 11113
mp 601 11114 1712
intro 11115
mp 591 1712 1712
intro 11117
intro 11118
mp 593 1712 11119
intro 11120
dne 11121
mp 591 11116 11122
intro 11123
mp 586 1712 1712
intro 11125
intro 11126
mp 593 1712 11127
intro 11128
dne 11129
mp 586 11124 11130
intro 11131
mp 594 11132 1712
intro 11133
intro 11134
gen 11135
gen 11136
gen 11137
gen 11138
mp 607 10952 11139
intro 11140
s 10961
+ 11142 1
= 11143 10961
imp 11144 89
all 11145
imp 11146 89
spec 181 569 1712
+ 10975 1
= 11149 10961
imp 11150 89
all 11151
imp 11152 89
= 11143 10975
imp 11154 89
all 11155
imp 11156 89
+ 5587 364
s 11158
+ 11159 1
* 1305 17
+ 11161 127
= 11160 11162
imp 11163 89
all 11164
imp 11165 89
+ 11162 1
= 11167 5
imp 11168 89
all 11169
imp 11170 89
= 11160 5
imp 11172 89
all 11173
imp 11174 89
imp 11171 11175
imp 11166 11176
* 2201 127
+ 11178 512
s 11179
+ 11180 1
= 11181 17
imp 11182 89
all 11183
imp 11184 89
= 11181 5
imp 11186 89
all 11187
imp 11188 89
imp 108 11189
imp 11185 11190
all 11191
s 569
spec 125 11193 1712
spec 11192 572 11194
spec 11177 569 11195
+ 5269 563
+ 11197 1
= 11198 10975
imp 11199 89
all 11200
imp 11201 89
= 11143 11197
imp 11203 89
all 11204
imp 11205 89
+ 5587 1305
= 11160 11207
imp 11208 89
all 11209
imp 11210 89
+ 11207 1
= 11212 5
imp 11213 89
all 11214
imp 11215 89
imp 11216 11175
imp 11211 11217
+ 568 561
spec 11192 11219 11194
spec 11218 572 11220
+ 5269 561
+ 11222 1
= 11223 11197
imp 11224 89
all 11225
imp 11226 89
= 11143 11222
imp 11228 89
all 11229
imp 11230 89
+ 5587 563
= 11160 11232
imp 11233 89
all 11234
imp 11235 89
+ 11232 1
= 11237 5
imp 11238 89
all 11239
imp 11240 89
imp 11241 11175
imp 11236 11242
+ 568 283
spec 11192 11244 11194
spec 11243 11219 11245
= 11193 11244
= 11142 1
imp 11248 11175
spec 110 11193 1712
spec 11249 11244 11250
= 1 11222
addS 568 112
law 11253
refl 11244
law 11255
subst 11252 11244 11193 11254 11256
mp 11247 11251 11257
mp 11231 11246 11258
+ 5269 1
= 11260 5269
imp 11261 89
all 11262
imp 11263 89
+ 5587 1
= 11265 5587
imp 11266 89
all 11267
imp 11268 89
+ 5587 5
= 11237 11270
imp 11271 89
all 11272
imp 11273 89
imp 6408 11274
imp 11269 11275
+ 11178 1
= 11277 11178
imp 11278 89
all 11279
imp 11280 89
+ 11178 17
+ 11282 1
+ 11178 5
= 11283 11284
imp 11285 89
all 11286
imp 11287 89
imp 108 11288
imp 11281 11289
all 11290
+ 4250 1
= 11292 112
imp 11293 89
all 11294
imp 11295 89
+ 4250 17
+ 11297 1
= 11298 135
imp 11299 89
all 11300
imp 11301 89
imp 108 11302
imp 11296 11303
all 11304
all 11305
spec 144 568 1712
spec 11306 568 11307
spec 11291 283 11308
spec 11276 561 11309
spec 92 568 1712
mp 11264 11310 11311
mp 567 11312 1712
mp 11227 11259 11313
mp 11206 11221 11314
+ 1382 1
= 11316 10975
imp 11317 89
all 11318
imp 11319 89
= 11198 1382
imp 11321 89
all 11322
imp 11323 89
= 11212 11161
imp 11325 89
all 11326
imp 11327 89
+ 11161 1
= 11329 5
imp 11330 89
all 11331
imp 11332 89
imp 11333 11216
imp 11328 11334
+ 11178 2201
+ 11336 1
= 11337 17
imp 11338 89
all 11339
imp 11340 89
= 11337 5
imp 11342 89
all 11343
imp 11344 89
imp 108 11345
imp 11341 11346
all 11347
spec 125 11219 1712
spec 11348 571 11349
spec 11335 572 11350
* 563 168
+ 11352 1
= 11353 1382
imp 11354 89
all 11355
imp 11356 89
= 11198 11352
imp 11358 89
all 11359
imp 11360 89
* 1305 283
= 11212 11362
imp 11363 89
all 11364
imp 11365 89
+ 11362 1
= 11367 5
imp 11368 89
all 11369
imp 11370 89
imp 11371 11216
imp 11366 11372
* 561 6
spec 11348 11374 11349
spec 11373 571 11375
= 11219 11374
= 11197 1
imp 11378 11216
spec 110 11219 1712
spec 11379 11374 11380
= 1 11352
mulS 561 5
law 11383
refl 11374
law 11385
subst 11382 11374 11219 11384 11386
mp 11377 11381 11387
mp 11361 11376 11388
= 11367 2255
imp 11390 89
all 11391
imp 11392 89
imp 1756 11393
imp 5586 11394
= 4148 2201
imp 11396 89
all 11397
imp 11398 89
* 2201 17
+ 11400 1
= 11401 4758
imp 11402 89
all 11403
imp 11404 89
imp 108 11405
imp 11399 11406
all 11407
= 4161 112
imp 11409 89
all 11410
imp 11411 89
* 3495 17
+ 11413 1
= 11414 148
imp 11415 89
all 11416
imp 11417 89
imp 108 11418
imp 11412 11419
all 11420
all 11421
spec 157 561 1712
spec 11422 561 11423
spec 11408 6 11424
spec 11395 1 11425
mp 5581 11426 5620
mp 186 11427 1712
mp 11357 11389 11428
mp 11324 11351 11429
= 572 572
spec 11318 17 1712
mp 11431 11432 11081
intro 11433
mp 11320 11430 11434
mp 11202 11315 11435
mp 11157 11196 11436
= 572 569
= 10975 1
imp 11439 11171
spec 110 572 1712
spec 11440 569 11441
= 1 10961
refl 569
law 11444
subst 11443 569 364 1712 11445
subst 11439 364 569 11446 1712
mp 11438 11442 11447
mp 11153 11437 11448
mp 11147 11148 11449
intro 11450
imp 204 89
spec 559 1 1712
spec 558 5 11453
mp 11452 11454 1712
mp 186 11451 11455
intro 11456
dne 11457
intro 11458
intro 11459
intro 11460
gen 11461
gen 11462
gen 11463
gen 11464
gen 11465
gen 11466
mp 582 11141 11467
intro 11468
imp 1066 89
spec 210 1 1712
spec 209 5 11471
imp 272 264
spec 206 5 1712
spec 11473 1 11474
mp 200 11475 1712
mp 204 11472 11476
spec 6461 1 6462
subst 1066 1 5 1712 2107
mp 104 11478 11479
mp 108 1712 11480
intro 11481
mp 11470 11477 11482
intro 11483
gen 11484
gen 11485
mp 560 11469 11486
intro 11487
+ 5 317
= 11489 127
spec 10467 317 1712
* 5 428
+ 17 11492
= 11493 1
spec 1810 317 1811
subst 11494 318 127 10927 11495
mp 11490 11491 11496
intro 11497
mp 10469 1712 11498
intro 11499
gen 11500
mp 321 10922 11501
intro 11502
dne 11503
intro 11504
gen 11505
gen 11506
gen 11507
gen 11508
mp 557 11488 11509
intro 11510
s 9642
* 11512 1
* 847 17
s 11514
= 11513 11515
imp 11516 89
all 11517
imp 11518 89
imp 756 11519
all 11520
imp 11521 89
all 11522
imp 204 368
imp 229 11524
all 11525
* 6 512
s 11527
* 11528 1
* 1109 17
s 11530
= 11529 11531
imp 11532 89
all 11533
imp 11534 89
imp 423 11535
all 11536
imp 11537 89
all 11538
imp 11539 89
imp 11526 11540
imp 359 11541
spec 442 17 1712
spec 11542 5 11543
mp 493 11544 1712
mp 500 11545 1712
+ 852 112
= 5 11547
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 10801 11552
imp 11553 89
imp 699 10029
imp 683 11555
all 11556
all 11557
imp 11558 89
imp 11554 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
s 10924
* 427 364
+ 11566 17
* 11565 11567
+ 364 11568
= 11569 462
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 460 11574
imp 11575 89
* 6792 112
s 11577
* 6791 519
+ 11579 127
* 11578 11580
+ 519 11581
= 11582 521
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 518 11587
imp 11588 89
imp 528 11589
imp 511 11590
all 11591
all 11592
imp 11593 89
imp 11576 11594
imp 11595 89
s 308
* 302 127
+ 11598 5
* 11597 11599
+ 127 11600
spec 11562 11601 1712
= 25 427
imp 11603 89
all 11604
imp 11605 89
imp 121 4087
spec 175 5 1712
spec 11607 302 11608
= 128 427
imp 11610 89
all 11611
imp 11612 89
imp 2566 121
imp 5954 11614
spec 6456 112 6457
spec 11615 302 11616
mp 5916 11617 1712
= 6486 427
imp 11619 89
all 11620
imp 11621 89
= 128 1093
imp 11623 89
all 11624
imp 11625 89
= 2562 816
imp 11627 89
all 11628
imp 11629 89
+ 816 1
= 11631 5
imp 11632 89
all 11633
imp 11634 89
imp 11635 2566
imp 11630 11636
spec 2636 1010 2637
spec 11637 302 11638
= 112 1010
spec 2665 1010 2666
= 1 1093
spec 56 112 1712
refl 1010
law 11644
subst 11642 1010 112 11643 11645
mp 11640 11641 11646
mp 11626 11639 11647
= 11631 568
imp 11649 89
all 11650
imp 11651 89
imp 2566 11652
imp 9523 11653
= 216 563
imp 11655 89
all 11656
imp 11657 89
= 6430 1382
imp 11659 89
all 11660
imp 11661 89
imp 108 11662
imp 11658 11663
all 11664
spec 6553 168 6554
spec 11665 112 11666
spec 11654 112 11667
spec 220 17 1712
mp 9519 11668 11669
mp 2703 11670 2747
mp 11622 11648 11671
mp 11613 11618 11672
mp 11606 11609 11673
mp 460 1712 11674
* 1 11599
+ 11676 127
* 11677 303
+ 11678 5
= 11601 11679
spec 11571 11677 1712
s 470
* 11682 11567
+ 364 11683
* 1 11567
+ 11685 364
* 11686 428
+ 11687 17
= 11684 11688
s 10802
* 846 512
+ 11691 5
* 11690 11692
+ 512 11693
* 1 11692
+ 11695 512
* 11696 847
+ 11697 5
= 11694 11698
all 11699
s 10821
* 6791 17
+ 11702 5
* 11701 11703
+ 17 11704
* 1 11703
+ 11706 17
* 11707 6792
+ 11708 5
= 11705 11709
all 11710
all 11711
spec 455 302 1712
spec 11712 127 11713
spec 11700 5 11714
spec 11689 1 11715
mp 11680 11681 11716
intro 11717
mp 11573 11675 11718
intro 11719
mp 11576 1712 11720
= 10864 11581
imp 11722 89
all 11723
imp 11724 89
* 1143 1
= 11726 5
imp 11727 89
all 11728
imp 11729 89
+ 690 5
= 11731 4437
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
imp 4436 11736
imp 11737 89
imp 11730 11738
imp 4444 11739
+ 11691 112
* 11515 11741
= 169 4446
imp 11743 89
all 11744
imp 11745 89
+ 4451 17
= 888 11747
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 11746 11752
imp 11753 89
* 4446 1
= 11755 5
imp 11756 89
all 11757
imp 11758 89
+ 888 5
= 11760 11747
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
imp 11746 11765
imp 11766 89
imp 11759 11767
imp 11754 11768
all 11769
* 1128 1
= 11771 5
imp 11772 89
all 11773
imp 11774 89
+ 865 5
= 11776 1134
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 1132 11781
imp 11782 89
imp 11775 11783
imp 1141 11784
all 11785
all 11786
+ 872 5
= 11788 462
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
imp 460 11793
imp 11794 89
imp 474 11795
imp 6922 11796
all 11797
all 11798
all 11799
spec 488 512 1712
spec 11800 364 11801
spec 11787 5 11802
spec 11770 1 11803
spec 11740 11742 11804
mp 528 11805 1712
= 10864 11578
imp 11807 89
all 11808
imp 11809 89
* 7935 127
s 11811
= 11726 11812
imp 11813 89
all 11814
imp 11815 89
* 11812 5
= 11726 11817
imp 11818 89
all 11819
imp 11820 89
imp 11816 11821
= 11755 17
imp 11823 89
all 11824
imp 11825 89
= 11755 69
imp 11827 89
all 11828
imp 11829 89
imp 11826 11830
all 11831
spec 249 11512 1712
spec 11832 11515 11833
spec 11822 11741 11834
* 6 519
s 11836
* 11837 1
= 11838 11812
imp 11839 89
all 11840
imp 11841 89
imp 9186 11842
spec 11843 5 1712
mp 511 11844 1712
mp 11810 11835 11845
mp 11725 11806 11846
intro 11847
intro 11848
gen 11849
gen 11850
mp 11593 11721 11851
intro 11852
mp 11596 11602 11853
intro 11854
mp 11564 1712 11855
intro 11856
gen 11857
mp 11523 11546 11858
intro 11859
dne 11860
intro 11861
intro 11862
intro 11863
gen 11864
gen 11865
gen 11866
gen 11867
mp 552 11511 11868
intro 11869
mp 460 1712 1712
intro 11871
intro 11872
mp 468 1712 11873
intro 11874
dne 11875
mp 460 1712 11876
mp 466 1712 1712
intro 11878
intro 11879
mp 468 1712 11880
intro 11881
dne 11882
+ 512 17
= 11884 11547
imp 11885 89
all 11886
imp 11887 89
= 10802 17
imp 11889 89
all 11890
+ 519 112
+ 6797 127
= 11892 11893
imp 11894 89
all 11895
imp 11896 89
* 8 847
+ 11898 112
= 11884 11899
spec 11895 8 1712
* 18 6792
+ 11902 127
= 2462 11903
* 5 847
+ 11905 112
= 1 519
refl 512
law 11908
subst 11907 512 11906 1712 11909
* 17 6792
+ 11911 127
+ 11912 1
= 11913 11903
* 6792 5
= 1 11915
refl 10802
law 11917
subst 11916 10802 17 1712 11918
subst 769 17 10802 11919 3160
+ 11912 11915
= 11921 1
* 127 364
* 1 11923
* 5 11923
+ 1588 112
+ 11925 11926
+ 5 11927
+ 2335 11928
+ 11924 11929
+ 1 11930
= 1 11903
= 11903 1
+ 11925 1588
+ 5 11934
+ 2335 11935
+ 11924 11936
+ 1 11937
+ 11938 112
* 364 512
* 5 11940
* 17 11940
+ 11942 4970
+ 17 11943
+ 1425 11944
+ 11941 11945
+ 5 11946
+ 11947 127
= 11948 1
+ 11937 112
+ 1 11950
+ 11946 127
+ 5 11952
= 11953 8
= 11952 1
+ 11936 112
+ 11924 11956
+ 11945 127
+ 11941 11958
+ 11941 1
= 11959 11960
= 11958 1
+ 11935 112
+ 2335 11963
+ 11944 127
+ 1425 11965
+ 1425 1
= 11966 11967
= 11965 1
+ 11934 112
+ 5 11970
+ 11943 127
+ 17 11972
= 11973 25
+ 11943 1
+ 4970 1
+ 11942 11976
= 11975 11977
* 512 519
* 112 11979
+ 11980 5
+ 11981 1
+ 11980 8
= 11982 11983
all 11984
spec 23 11925 1712
spec 11985 1588 11986
spec 11978 112 11987
refl 11971
law 11989
subst 11974 11970 11927 11988 11990
+ 11944 1
+ 17 11975
= 11992 11993
= 159 7531
all 11995
spec 23 5 1712
spec 11996 11934 11997
spec 11994 112 11998
subst 11969 11971 11928 11991 11999
refl 11964
law 12001
subst 11968 11963 11928 12000 12002
+ 11945 1
+ 1425 11992
= 12004 12005
* 17 519
+ 12007 5
+ 12008 1
+ 12007 8
= 12009 12010
all 12011
spec 23 2335 1712
spec 12012 11935 12013
spec 12006 112 12014
subst 11962 11964 11929 12003 12015
refl 11957
law 12017
subst 11961 11956 11929 12016 12018
+ 11946 1
+ 11941 12004
= 12020 12021
* 17 11979
+ 12023 5
+ 12024 1
+ 12023 8
= 12025 12026
all 12027
spec 23 11924 1712
spec 12028 11936 12029
spec 12022 112 12030
subst 11955 11957 11930 12019 12031
refl 11951
law 12033
subst 11954 11950 11930 12032 12034
+ 11947 1
+ 5 12020
= 12036 12037
spec 22 11937 7546
spec 12038 112 12039
subst 11949 11951 11931 12035 12040
= 11903 2409
= 11902 1
+ 11923 364
+ 51 12044
* 13 12045
+ 5 17
+ 11940 512
+ 51 12048
* 12047 12049
= 12050 1
+ 11924 2335
+ 1 12052
+ 12053 11935
+ 11941 1425
+ 5 12055
+ 12056 11944
= 12057 1
+ 12052 11935
+ 1 12059
+ 12055 11944
+ 5 12061
= 12062 8
+ 12055 1
+ 11941 11967
= 12064 12065
spec 12028 2335 12029
spec 12066 11935 12067
refl 12060
law 12069
subst 12063 12059 11937 12068 12070
+ 12056 1
+ 5 12064
= 12072 12073
spec 22 12052 7546
spec 12074 11935 12075
subst 12058 12060 11938 12071 12076
* 1 12045
* 5 12045
+ 12078 12079
* 5 12049
* 17 12049
+ 12081 12082
= 12083 1
+ 12053 12079
+ 12056 12082
= 12086 12072
= 12082 1
* 5 12044
+ 2821 12089
* 17 12048
+ 2985 12091
= 12092 1
+ 5 12089
+ 17 12091
= 12095 25
+ 11940 1
* 17 12097
+ 11942 70
= 12098 12099
* 112 8
+ 148 238
= 12101 12102
all 12103
spec 74 5 1712
spec 12104 11923 12105
spec 12100 364 12106
refl 12094
law 12108
subst 12096 12089 11934 12107 12109
+ 1 12091
= 12092 12111
spec 53 5 1712
refl 12090
law 12114
subst 12112 2821 5 12113 12115
subst 12093 12094 11935 12110 12116
* 17 216
+ 2985 70
= 12118 12119
spec 12104 51 12105
spec 12120 12044 12121
subst 12088 12090 11935 12117 12122
refl 12085
law 12124
subst 12087 12079 11935 12123 12125
+ 1 12082
= 12083 12127
= 12081 1
* 1 12044
+ 52 12130
* 5 12048
+ 2821 12132
= 12133 1
+ 1 12130
+ 5 12132
= 12136 8
* 5 12097
+ 11941 59
= 12138 12139
spec 73 11923 2840
spec 12140 364 12141
refl 12135
law 12143
subst 12137 12130 12052 12142 12144
+ 1 12132
= 12133 12146
refl 12131
law 12148
subst 12147 52 1 2827 12149
subst 12134 12135 12053 12145 12150
spec 2839 12044 2841
subst 12129 12131 12053 12151 12152
refl 12080
law 12154
subst 12128 12078 12053 12153 12155
subst 12084 12085 12054 12126 12156
* 12047 1
+ 59 70
= 12158 12159
spec 80 1 1712
spec 79 5 12161
spec 12160 12045 12162
subst 12051 12080 12054 12157 12163
subst 12051 12054 11938 12077 12164
* 13 847
* 12047 6792
= 12167 12158
= 6792 1
+ 12044 51
+ 12048 51
= 12171 1
+ 51 364
+ 11923 12173
+ 11940 216
+ 51 12097
= 12175 12176
+ 11979 8
+ 11979 1
+ 5 12179
= 12178 12180
all 12181
spec 34 11923 1712
spec 12182 51 12183
spec 12177 364 12184
+ 364 51
+ 11923 12186
+ 512 51
+ 11940 12188
= 12189 12097
+ 1 512
= 2625 12191
spec 15 364 1712
spec 12192 51 12193
refl 12187
law 12195
subst 12190 12186 12173 12194 12196
+ 12048 1
+ 11940 2625
= 12198 12199
+ 11979 5
+ 12201 1
= 12202 12178
all 12203
spec 23 11923 1712
spec 12204 364 12205
spec 12200 51 12206
subst 12172 12187 12174 12197 12207
subst 12172 12174 12045 12185 12208
s 12044
= 1 12171
+ 12044 0
s 12212
+ 12048 0
s 12214
= 12215 193
add0 12044
law 12217
refl 12213
law 12219
subst 12216 12212 12044 12218 12220
addS 12044 0
law 12222
subst 12172 12213 12210 12221 12223
refl 12170
law 12225
subst 12211 12170 12210 12224 12226
= 6792 193
= 6791 1
+ 51 127
* 12230 364
* 12173 512
= 12232 1
+ 364 11923
spec 12192 11923 12193
+ 816 11923
+ 1078 11940
+ 1 11940
= 12237 12238
spec 56 364 1712
refl 12236
law 12241
subst 12239 816 364 12240 12242
* 12173 1
+ 55 2451
= 12244 12245
spec 1972 127 1973
spec 12246 364 12247
subst 12233 12236 12234 12243 12248
subst 12233 12234 12044 12235 12249
= 6791 4819
= 563 1
+ 127 51
= 2562 9685
spec 15 127 1712
spec 12254 51 12255
= 1 12186
= 12186 1
+ 127 0
s 12259
+ 364 0
s 12261
= 12262 193
add0 127
law 12264
refl 12260
law 12266
subst 12263 12259 127 12265 12267
addS 127 0
law 12269
subst 12258 12260 561 12268 12270
refl 12253
law 12272
subst 12257 12253 561 12271 12273
subst 12252 12253 12230 12256 12274
refl 846
law 12276
subst 12251 561 12230 12275 12277
subst 12229 12231 12044 12250 12278
refl 847
law 12280
subst 12228 846 12044 12279 12281
subst 12169 12210 12170 12227 12282
subst 12169 12170 12045 12209 12283
refl 12166
law 12285
subst 12168 847 12045 12284 12286
= 11902 6797
spec 1810 1 1811
refl 11898
law 12290
subst 12288 8 13 12289 12291
subst 12043 12166 12046 12287 12292
subst 12043 12046 11938 12165 12293
refl 11899
law 12295
subst 12042 11898 11938 12294 12296
subst 11933 11939 11931 12041 12297
subst 11932 11899 11931 12298 12296
+ 11928 12053
+ 4970 127
+ 11942 12301
+ 17 12302
+ 12303 12056
= 12304 1
+ 2335 11927
+ 11924 12306
+ 1 12307
+ 5 12308
+ 1425 12302
+ 11941 12310
+ 5 12311
+ 17 12312
= 12313 1
+ 5 12307
+ 1 12315
+ 17 12311
+ 5 12317
= 12318 8
= 12317 1
+ 5 12306
+ 11924 12321
+ 17 12310
+ 11941 12323
= 12324 11960
+ 17 11967
+ 1425 25
= 12326 12327
all 7533
spec 34 5 1712
spec 12329 2335 12330
spec 12328 11927 12331
refl 12322
law 12333
subst 12325 12321 11929 12332 12334
+ 17 11960
+ 11941 25
= 12336 12337
spec 12329 11924 12330
spec 12338 12306 12339
subst 12320 12322 11930 12335 12340
refl 12316
law 12342
subst 12319 12315 11930 12341 12343
spec 12329 1 12330
spec 32 12307 12345
subst 12314 12316 11931 12344 12346
+ 11927 12053
+ 5 12348
+ 12302 12056
+ 17 12350
= 12351 25
= 12350 1
+ 2335 11926
+ 11924 12354
+ 1 12355
+ 11925 12356
+ 1425 12301
+ 11941 12358
+ 5 12359
+ 11942 12360
= 12361 1
+ 11925 12355
+ 1 12363
+ 11942 12359
+ 5 12365
= 12366 8
= 12365 1
+ 11925 12354
+ 11924 12369
+ 11942 12358
+ 11941 12371
= 12372 11960
+ 11942 11967
+ 11942 1
+ 1425 12375
= 12374 12376
+ 11980 1
+ 5 12378
= 11983 12379
all 12380
spec 34 11925 1712
spec 12381 2335 12382
spec 12377 11926 12383
refl 12370
law 12385
subst 12373 12369 12306 12384 12386
+ 11942 11960
+ 11941 12375
= 12388 12389
spec 12381 11924 12382
spec 12390 12354 12391
subst 12368 12370 12307 12387 12392
refl 12364
law 12394
subst 12367 12363 12307 12393 12395
+ 11942 8
+ 5 12375
= 12397 12398
spec 12381 1 12382
spec 12399 12355 12400
subst 12362 12364 12308 12396 12401
+ 11926 12053
+ 11925 12403
+ 12301 12056
+ 11942 12405
= 12406 12375
= 12405 1
+ 2335 112
+ 11924 12409
+ 1 12410
+ 1588 12411
+ 1425 127
+ 11941 12413
+ 5 12414
+ 4970 12415
= 12416 1
+ 1588 12410
+ 1 12418
+ 4970 12414
+ 5 12420
= 12421 8
= 12420 1
+ 1588 12409
+ 11924 12424
+ 4970 12413
+ 11941 12426
= 12427 11960
+ 4970 11967
+ 1425 11976
= 12429 12430
* 112 519
+ 12432 8
+ 12432 1
+ 5 12434
= 12433 12435
all 12436
spec 34 1588 1712
spec 12437 2335 12438
spec 12431 112 12439
refl 12425
law 12441
subst 12428 12424 12354 12440 12442
+ 4970 11960
+ 11941 11976
= 12444 12445
spec 12437 11924 12438
spec 12446 12409 12447
subst 12423 12425 12355 12443 12448
refl 12419
law 12450
subst 12422 12418 12355 12449 12451
+ 4970 8
+ 5 11976
= 12453 12454
spec 12437 1 12438
spec 12455 12410 12456
subst 12417 12419 12356 12452 12457
+ 112 12053
+ 1588 12459
+ 127 12056
+ 4970 12461
= 12462 11976
= 12461 1
+ 112 12052
+ 1 12465
+ 127 12055
+ 5 12467
= 12468 8
= 12467 1
+ 112 2335
+ 11924 12471
+ 127 1425
+ 11941 12473
= 12474 11960
spec 2425 2335 2426
refl 12472
law 12477
subst 12475 12471 12409 12476 12478
+ 127 11960
+ 11941 128
= 12480 12481
+ 364 8
+ 5 2562
= 12483 12484
all 12485
spec 34 112 1712
spec 12486 11924 12487
spec 12482 2335 12488
subst 12470 12472 12410 12479 12489
refl 12466
law 12491
subst 12469 12465 12410 12490 12492
spec 12486 1 12487
spec 7536 12052 12494
subst 12464 12466 12411 12493 12495
refl 12460
law 12497
subst 12463 12459 12411 12496 12498
+ 12301 1
+ 4970 128
= 12500 12501
+ 12432 5
+ 12503 1
= 12504 12433
all 12505
spec 23 1588 1712
spec 12506 112 12507
spec 12502 12053 12508
subst 12408 12460 12412 12499 12509
subst 12408 12412 12356 12458 12510
refl 12404
law 12512
subst 12407 12403 12356 12511 12513
+ 12302 1
+ 11942 12500
= 12515 12516
spec 11985 11926 11986
spec 12517 12053 12518
subst 12353 12404 12357 12514 12519
subst 12353 12357 12308 12402 12520
refl 12349
law 12522
subst 12352 12348 12308 12521 12523
+ 12303 1
+ 17 12515
= 12525 12526
spec 11996 11927 11997
spec 12527 12053 12528
subst 12305 12349 12309 12524 12529
subst 12305 12309 11931 12347 12530
+ 11928 10802
+ 12303 11915
= 12533 12525
= 11915 1
* 12045 1
* 12049 5
= 12537 1
* 12044 1
+ 55 12539
* 12048 5
+ 1042 12541
= 12542 1
+ 1 12539
+ 5 12541
= 12545 8
= 12541 1
* 11923 1
+ 12548 2451
* 11940 5
+ 12550 2720
= 12551 1
+ 11924 2451
+ 11941 2720
= 12554 11960
* 512 1
= 12556 4819
spec 66 364 1712
spec 12557 1 12558
refl 12553
law 12560
subst 12555 2451 2335 12559 12561
+ 1 2720
= 12551 12563
= 12550 1
* 127 2335
* 364 1425
= 12567 1
* 2282 364
* 1588 1
* 5 2451
= 12570 12571
spec 86 1 1712
spec 85 127 12573
spec 12572 364 12574
* 2411 364
* 2450 512
= 12577 4819
= 2451 2335
spec 66 127 1712
spec 12579 1 12580
refl 12576
law 12582
subst 12578 2411 2282 12581 12583
= 1 12577
* 2450 1
* 364 59
= 12586 12587
* 2720 1
* 512 59
= 12589 12590
all 12591
spec 86 127 1712
spec 12592 1 12593
spec 12588 364 12594
subst 12585 12576 12566 12595 12583
subst 12568 12576 12569 12584 12596
subst 12568 12569 11924 12575 12597
* 127 2451
* 364 2720
= 12600 2451
refl 12599
law 12602
subst 12601 2451 2335 12559 12603
* 11940 1
* 364 12556
= 12605 12606
spec 12592 364 12593
spec 12607 1 12608
subst 12565 12599 12566 12604 12609
subst 12565 12566 11924 12598 12610
refl 12549
law 12612
subst 12564 12548 11924 12611 12613
subst 12552 12553 12052 12562 12614
* 12048 1
+ 12605 12556
= 12616 12617
* 12201 1
* 11979 1
+ 12620 59
= 12619 12621
all 12622
spec 80 11923 1712
spec 12623 364 12624
spec 12618 1 12625
subst 12547 12549 12052 12615 12626
refl 12544
law 12628
subst 12546 12539 12052 12627 12629
+ 1 12541
= 12542 12631
refl 12540
law 12633
subst 12632 55 1 3241 12634
subst 12543 12544 12053 12630 12635
* 12049 1
+ 55 12616
= 12637 12638
spec 1972 12044 1973
spec 12639 1 12640
subst 12538 12540 12053 12636 12641
= 11915 64
subst 12643 847 12045 12284 11918
subst 12535 12536 12053 12642 12644
refl 12532
law 12646
subst 12534 10802 12053 12645 12647
+ 1 11915
= 11921 12649
= 11912 1
= 11912 2409
= 11911 1
= 11911 70
refl 11905
law 12655
subst 12654 847 12045 12284 12656
subst 12653 12079 11935 12123 12657
refl 11906
law 12659
subst 12652 11905 11935 12658 12660
subst 12651 11963 11928 12000 12661
+ 11906 10802
refl 12663
law 12664
subst 12650 11906 11928 12662 12665
subst 11922 12532 12300 12648 12666
subst 11922 12300 11931 12531 12667
subst 11922 11931 11899 12299 12668
subst 11914 10802 17 11920 12669
subst 11904 11906 512 11910 12670
mp 11900 11901 12671
intro 12672
mp 11897 1712 12673
intro 12674
gen 12675
mp 11891 1712 12676
intro 12677
dne 12678
mp 11888 1712 12679
intro 12680
gen 12681
mp 465 11883 12682
intro 12683
dne 12684
mp 479 11877 12685
intro 12686
intro 12687
intro 12688
gen 12689
gen 12690
gen 12691
gen 12692
gen 12693
mp 489 11870 12694
intro 12695
* 666 722
+ 112 12697
= 12698 1
* 1 3351
* 1 2406
* 112 112
* 17 12702
* 1 12703
+ 17 2406
+ 5 12705
+ 12704 12706
+ 12701 12707
+ 12700 12708
+ 64 12709
* 5 722
+ 12711 112
* 12712 561
+ 12713 17
= 1 12714
= 12714 1
+ 12704 12705
+ 12701 12717
+ 12700 12718
+ 64 12719
+ 12720 5
* 5 17
* 5 3580
* 5 3242
* 127 127
* 112 12725
* 5 12726
+ 112 3242
+ 12727 12728
+ 12724 12729
+ 12723 12730
+ 12722 12731
+ 12732 17
= 12733 1
+ 12719 5
+ 64 12735
+ 12731 17
+ 12722 12737
+ 12722 1
= 12738 12739
= 12737 1
+ 12718 5
+ 12700 12742
+ 12730 17
+ 12723 12744
+ 12723 1
= 12745 12746
= 12744 1
+ 12717 5
+ 12701 12749
+ 12729 17
+ 12724 12751
+ 12724 1
= 12752 12753
= 12751 1
+ 12705 5
+ 12704 12756
+ 12728 17
+ 12727 12758
+ 12727 1
= 12759 12760
= 12758 1
+ 5 2406
+ 17 12763
+ 112 25
+ 17 113
= 12765 12766
spec 7537 5 7538
spec 12767 2406 12768
+ 2406 5
+ 17 12770
+ 3242 17
+ 112 12772
= 12773 113
+ 3242 1
+ 1 3242
= 12775 12776
spec 15 2406 1712
spec 12777 5 12778
refl 12771
law 12780
subst 12774 12770 12763 12779 12781
+ 12728 1
+ 112 12775
= 12783 12784
+ 1894 1
= 12786 7534
all 12787
spec 23 17 1712
spec 12788 2406 12789
spec 12785 5 12790
subst 12762 12771 12764 12782 12791
subst 12762 12764 12706 12769 12792
refl 12757
law 12794
subst 12761 12756 12706 12793 12795
+ 12729 1
+ 12727 12783
= 12797 12798
* 364 364
* 127 12800
* 17 12801
+ 12802 5
+ 12803 1
+ 12802 8
= 12804 12805
all 12806
spec 23 12704 1712
spec 12807 12705 12808
spec 12799 5 12809
subst 12755 12757 12707 12796 12810
refl 12750
law 12812
subst 12754 12749 12707 12811 12813
+ 12730 1
+ 12724 12797
= 12815 12816
* 17 11923
+ 12818 5
+ 12819 1
+ 12818 8
= 12820 12821
all 12822
spec 23 12701 1712
spec 12823 12717 12824
spec 12817 5 12825
subst 12748 12750 12708 12814 12826
refl 12743
law 12828
subst 12747 12742 12708 12827 12829
+ 12731 1
+ 12723 12815
= 12831 12832
* 17 1557
+ 12834 5
+ 12835 1
+ 12834 8
= 12836 12837
all 12838
spec 23 12700 1712
spec 12839 12718 12840
spec 12833 5 12841
subst 12741 12743 12709 12830 12842
refl 12736
law 12844
subst 12740 12735 12709 12843 12845
+ 12732 1
+ 12722 12831
= 12847 12848
+ 12770 1
+ 2406 8
= 12850 12851
all 12852
spec 23 64 1712
spec 12853 12719 12854
spec 12849 5 12855
subst 12734 12736 12710 12846 12856
= 12714 42
= 12713 1
+ 12701 17
+ 64 12860
* 12861 2421
+ 12724 112
+ 12722 12863
* 12864 12230
= 12865 1
+ 64 12700
+ 12867 12718
+ 12722 12723
+ 12869 1
+ 12722 12746
= 12870 12871
spec 12853 12700 12854
spec 12872 12718 12873
* 64 2421
* 12860 2421
+ 12875 12876
* 12722 12230
* 12863 12230
+ 12878 12879
= 12880 1
+ 12867 12876
+ 12869 12879
= 12883 12870
= 12879 1
+ 12701 12704
+ 12886 12705
+ 12724 12727
+ 12888 1
+ 12724 12760
= 12889 12890
spec 12823 12704 12824
spec 12891 12705 12892
* 12701 2421
* 17 2421
+ 12894 12895
* 12724 12230
* 112 12230
+ 12897 12898
= 12899 1
+ 12886 12895
+ 12888 12898
= 12902 12889
= 12898 1
+ 2985 2406
+ 2428 3242
= 12906 12776
refl 12905
law 12908
subst 12907 2985 17 3142 12909
* 112 216
+ 2428 238
= 12911 12912
* 127 8
+ 731 2411
= 12914 12915
all 12916
spec 74 17 1712
spec 12917 51 12918
spec 12913 112 12919
subst 12904 12905 12705 12910 12920
refl 12901
law 12922
subst 12903 12895 12705 12921 12923
+ 1 12898
= 12899 12925
= 12897 1
* 12701 51
* 12701 112
+ 12928 12929
* 12724 51
* 12724 127
+ 12931 12932
= 12933 1
+ 12701 12929
+ 12724 12932
= 12936 12753
= 12932 1
* 2406 112
* 1 12939
* 3242 127
* 5 12941
= 12942 59
* 3242 1
* 112 2411
= 12944 12945
* 731 1
* 127 59
= 12947 12948
all 12949
spec 86 17 1712
spec 12950 112 12951
spec 12946 112 12952
refl 12940
law 12954
subst 12943 12939 12703 12953 12955
* 12724 1
* 5 12944
= 12957 12958
spec 85 2406 12573
spec 12959 112 12960
subst 12938 12940 12704 12956 12961
refl 12935
law 12963
subst 12937 12929 12704 12962 12964
+ 1 12932
= 12933 12966
spec 53 12701 1712
refl 12930
law 12969
subst 12967 12928 12701 12968 12970
subst 12934 12935 12886 12965 12971
* 12724 216
+ 12931 12957
= 12973 12974
* 12818 8
* 12818 5
* 12818 1
+ 12977 12978
= 12976 12979
all 12980
spec 74 12701 1712
spec 12981 51 12982
spec 12975 112 12983
subst 12927 12930 12886 12972 12984
refl 12896
law 12986
subst 12926 12894 12886 12985 12987
subst 12900 12901 12887 12924 12988
* 12863 1
+ 12957 238
= 12990 12991
* 12819 1
+ 12978 59
= 12993 12994
all 12995
spec 80 12701 1712
spec 12996 17 12997
spec 12992 2421 12998
subst 12885 12896 12887 12989 12999
subst 12885 12887 12718 12893 13000
refl 12882
law 13002
subst 12884 12876 12718 13001 13003
+ 1 12879
= 12880 13005
= 12878 1
* 64 51
* 64 112
+ 13008 13009
* 12722 51
* 12722 127
+ 13011 13012
= 13013 1
+ 64 13009
+ 12722 13012
= 13016 12739
* 12722 1
* 5 70
= 13018 13019
spec 85 5 12573
spec 13020 112 13021
refl 13015
law 13023
subst 13017 13009 12700 13022 13024
+ 1 13012
= 13013 13026
spec 53 64 1712
refl 13010
law 13029
subst 13027 13008 64 13028 13030
subst 13014 13015 12867 13025 13031
* 12722 216
+ 13011 13018
= 13033 13034
* 2406 8
* 2406 5
* 2406 1
+ 13037 13038
= 13036 13039
all 13040
spec 74 64 1712
spec 13041 51 13042
spec 13035 112 13043
subst 13007 13010 12867 13032 13044
refl 12877
law 13046
subst 13006 12875 12867 13045 13047
subst 12881 12882 12868 13004 13048
* 12864 1
+ 13018 12990
= 13050 13051
* 12770 1
+ 13038 59
= 13053 13054
all 13055
spec 80 64 1712
spec 13056 12860 13057
spec 13052 2421 13058
subst 12866 12877 12868 13049 13059
subst 12866 12868 12720 12874 13060
* 12861 283
* 12864 561
= 13063 13050
= 561 1
spec 2425 51 2426
= 1 12253
= 12253 1
= 12260 193
add0 112
law 13070
refl 2470
law 13072
subst 13069 2469 112 13071 13073
addS 112 0
law 13075
subst 13068 2470 283 13074 13076
refl 2466
law 13078
subst 13067 2466 283 13077 13079
subst 13065 2466 2421 13066 13080
refl 13062
law 13082
subst 13064 283 2421 13081 13083
* 1 561
= 12713 13085
= 12712 1
+ 64 12701
+ 13088 17
+ 12722 12724
+ 13090 1
+ 12722 12753
= 13091 13092
spec 12853 12701 12854
spec 13093 17 13094
= 12712 2462
= 12711 1
* 1 12763
* 5 25
+ 12722 59
= 13099 13100
spec 73 5 2840
spec 13101 2406 13102
= 12711 59
= 722 1
= 722 42
refl 445
law 13107
subst 13106 348 2406 2414 13108
subst 13105 12770 12763 12779 13109
refl 448
law 13111
subst 13104 445 12763 13110 13112
subst 13097 13098 13088 13103 13113
refl 449
law 13115
subst 13096 448 13088 13114 13116
subst 13087 13089 12861 13095 13117
refl 450
law 13119
subst 13086 449 12861 13118 13120
subst 12859 13062 12862 13084 13121
subst 12859 12862 12720 13061 13122
refl 451
law 13124
subst 12858 450 12720 13123 13125
subst 12716 12721 12710 12857 13126
subst 12715 451 12710 13127 13125
+ 12704 12763
+ 12701 13129
+ 12700 13130
+ 64 13131
+ 17 13132
+ 17 3242
+ 12727 13134
+ 12724 13135
+ 12723 13136
+ 12722 13137
+ 112 13138
= 13139 1
+ 17 13131
+ 64 13141
+ 112 13137
+ 12722 13143
= 13144 12739
= 13143 1
+ 17 13130
+ 12700 13147
+ 112 13136
+ 12723 13149
= 13150 12746
= 13149 1
+ 17 13129
+ 12701 13153
+ 112 13135
+ 12724 13155
= 13156 12753
= 13155 1
+ 12704 12764
+ 112 13134
+ 12727 13160
= 13161 12760
refl 13159
law 13163
subst 13162 12764 12706 12769 13164
+ 112 12760
+ 12727 113
= 13166 13167
spec 7537 12704 7538
spec 13168 12763 13169
subst 13158 13159 12707 13165 13170
refl 13154
law 13172
subst 13157 13153 12707 13171 13173
+ 112 12753
+ 12724 113
= 13175 13176
spec 7537 12701 7538
spec 13177 13129 13178
subst 13152 13154 12708 13174 13179
refl 13148
law 13181
subst 13151 13147 12708 13180 13182
+ 112 12746
+ 12723 113
= 13184 13185
spec 7537 12700 7538
spec 13186 13130 13187
subst 13146 13148 12709 13183 13188
refl 13142
law 13190
subst 13145 13141 12709 13189 13191
+ 112 12739
+ 12722 113
= 13193 13194
spec 7537 64 7538
spec 13195 13131 13196
subst 13140 13142 12710 13192 13197
= 12698 113
= 12697 1
+ 1 1409
+ 51 13201
* 13202 12763
+ 5 2491
+ 51 13204
* 13205 13134
= 13206 1
+ 12700 12886
+ 64 13208
+ 12763 13209
+ 12723 12888
+ 12722 13211
+ 13134 13212
= 13213 1
+ 12704 2406
+ 12701 13215
+ 12700 13216
+ 64 13217
+ 5 13218
+ 12727 3242
+ 12724 13220
+ 12723 13221
+ 12722 13222
+ 17 13223
= 13224 1
+ 5 13217
+ 64 13226
+ 17 13222
+ 12722 13228
= 13229 12739
= 13228 1
+ 5 13216
+ 12700 13232
+ 17 13221
+ 12723 13234
= 13235 12746
= 13234 1
+ 5 13215
+ 12701 13238
+ 17 13220
+ 12724 13240
= 13241 12753
+ 17 12760
+ 12727 25
= 13243 13244
spec 12329 12704 12330
spec 13245 2406 13246
refl 13239
law 13248
subst 13242 13238 13129 13247 13249
+ 17 12753
+ 12724 25
= 13251 13252
spec 12329 12701 12330
spec 13253 13215 13254
subst 13237 13239 13130 13250 13255
refl 13233
law 13257
subst 13236 13232 13130 13256 13258
+ 17 12746
+ 12723 25
= 13260 13261
spec 12329 12700 12330
spec 13262 13216 13263
subst 13231 13233 13131 13259 13264
refl 13227
law 13266
subst 13230 13226 13131 13265 13267
+ 17 12739
+ 12722 25
= 13269 13270
spec 12329 64 12330
spec 13271 13217 13272
subst 13225 13227 13132 13268 13273
+ 2406 13209
+ 5 13275
+ 3242 13212
+ 17 13277
= 13278 25
= 13277 1
+ 2406 13208
+ 64 13281
+ 3242 13211
+ 12722 13283
= 13284 12739
= 13283 1
+ 2406 12886
+ 12700 13287
+ 3242 12888
+ 12723 13289
= 13290 12746
= 13289 1
+ 2406 12704
+ 12701 13293
+ 3242 12727
+ 12724 13295
= 13296 12753
spec 12777 12704 12778
refl 13294
law 13299
subst 13297 13293 13215 13298 13300
+ 3242 12753
+ 12724 12775
= 13302 13303
+ 11923 8
+ 11923 1
+ 5 13306
= 13305 13307
all 13308
spec 34 2406 1712
spec 13309 12701 13310
spec 13304 12704 13311
subst 13292 13294 13216 13301 13312
refl 13288
law 13314
subst 13291 13287 13216 13313 13315
+ 3242 12746
+ 12723 12775
= 13317 13318
spec 13309 12700 13310
spec 13319 12886 13320
subst 13286 13288 13217 13316 13321
refl 13282
law 13323
subst 13285 13281 13217 13322 13324
+ 3242 12739
+ 12722 12775
= 13326 13327
spec 13309 64 13310
spec 13328 13208 13329
subst 13280 13282 13218 13325 13330
refl 13276
law 13332
subst 13279 13275 13218 13331 13333
+ 13134 1
+ 17 12775
= 13335 13336
spec 11996 2406 11997
spec 13337 13209 13338
subst 13214 13276 13219 13334 13339
subst 13214 13219 13132 13274 13340
* 51 12763
* 13201 12763
+ 13342 13343
* 51 13134
* 13204 13134
+ 13345 13346
= 13347 1
+ 12763 13343
+ 13134 13346
= 13350 13335
= 13346 1
+ 12700 12704
+ 13088 13353
+ 12723 12727
+ 13090 13355
= 13356 1
+ 12701 13353
+ 64 13358
+ 12724 13355
+ 12722 13360
= 13361 12739
+ 12724 12746
+ 12723 12753
= 13363 13364
+ 12818 1
+ 5 13366
= 12821 13367
all 13368
spec 34 12701 1712
spec 13369 12700 13370
spec 13365 12704 13371
refl 13359
law 13373
subst 13362 13358 13208 13372 13374
spec 13093 13353 13094
subst 13357 13359 13209 13375 13376
* 1409 12763
+ 13098 13378
* 5 13134
* 2491 13134
+ 13380 13381
= 13382 1
+ 13088 13378
+ 13090 13381
= 13385 13091
= 13381 1
* 1409 5
* 1409 2406
+ 13388 13389
* 2491 17
* 2491 3242
+ 13391 13392
= 13393 1
+ 12700 13389
+ 12723 13392
= 13396 12746
= 13392 1
* 112 2406
* 1 13399
* 127 3242
* 5 13401
= 13402 59
= 13401 1
* 348 112
* 721 127
= 13406 2282
refl 13405
law 13408
subst 13407 348 2406 2414 13409
= 1 13406
* 721 1
* 127 238
= 13412 13413
all 12588
spec 86 112 1712
spec 13415 17 13416
spec 13414 112 13417
subst 13411 13405 13399 13418 13409
subst 13404 13405 12939 13410 13419
subst 13404 12939 12703 12953 13420
refl 13400
law 13422
subst 13403 13399 12703 13421 13423
* 2491 1
* 5 2411
= 13425 13426
spec 85 112 12573
spec 13427 2406 13428
subst 13398 13400 12704 13424 13429
refl 13395
law 13431
subst 13397 13389 12704 13430 13432
+ 1 13392
= 13393 13434
= 13391 1
* 1 148
* 5 146
= 13438 59
spec 2412 5 2413
refl 13437
law 13441
subst 13439 148 3351 13440 13442
spec 13427 5 13428
subst 13436 13437 12700 13443 13444
refl 13390
law 13446
subst 13435 13388 12700 13445 13447
subst 13394 13395 13353 13433 13448
* 2491 25
+ 13391 13425
= 13450 13451
* 2501 8
* 2501 5
* 2501 1
+ 13454 13455
= 13453 13456
all 13457
spec 74 1409 1712
spec 13458 5 13459
spec 13452 2406 13460
subst 13387 13390 13353 13449 13461
refl 13384
law 13463
subst 13386 13378 13353 13462 13464
+ 1 13381
= 13382 13466
refl 13379
law 13468
subst 13467 13098 13088 13103 13469
subst 13383 13384 13354 13465 13470
* 13204 1
+ 59 13425
= 13472 13473
spec 79 1409 12161
spec 13474 12763 13475
subst 13352 13379 13354 13471 13476
subst 13352 13354 13209 13377 13477
refl 13349
law 13479
subst 13351 13343 13209 13478 13480
+ 1 13346
= 13347 13482
= 13345 1
* 51 2406
+ 1042 13485
* 51 3242
+ 1950 13487
= 13488 1
+ 5 13485
+ 17 13487
= 13491 25
spec 56 2406 1712
refl 13490
law 13494
subst 13492 13485 2406 13493 13495
+ 1 13487
= 13488 13497
refl 13486
law 13499
subst 13498 1042 5 1956 13500
subst 13489 13490 12763 13496 13501
* 51 25
+ 1950 55
= 13503 13504
spec 7577 5 7578
spec 13505 2406 13506
subst 13484 13486 12763 13502 13507
refl 13344
law 13509
subst 13483 13342 12763 13508 13510
subst 13348 13349 13210 13481 13511
* 13205 1
+ 55 13472
= 13513 13514
spec 1972 13201 1973
spec 13515 12763 13516
subst 13207 13344 13210 13512 13517
subst 13207 13210 13132 13341 13518
* 13202 445
* 13205 722
= 13521 13513
refl 13520
law 13523
subst 13522 445 12763 13110 13524
* 1 722
= 12697 13526
= 666 1
+ 13201 51
+ 13204 51
= 13530 1
+ 51 1409
+ 1 13532
+ 5 216
+ 51 8
= 13534 13535
spec 34 1 1712
spec 33 51 13537
spec 13536 1409 13538
+ 1409 51
+ 1 13540
+ 2491 51
+ 5 13542
= 13543 8
+ 1 2491
= 2492 13545
spec 15 1409 1712
spec 13546 51 13547
refl 13541
law 13549
subst 13544 13540 13532 13548 13550
+ 13204 1
+ 5 2492
= 13552 13553
spec 22 1409 7546
spec 13554 51 13555
subst 13531 13541 13533 13551 13556
subst 13531 13533 13202 13539 13557
s 13201
= 1 13530
+ 13201 0
s 13561
+ 13204 0
s 13563
= 13564 193
add0 13201
law 13566
refl 13562
law 13568
subst 13565 13561 13201 13567 13569
addS 13201 0
law 13571
subst 13531 13562 13559 13570 13572
refl 13529
law 13574
subst 13560 13529 13559 13573 13575
= 666 193
= 568 1
* 2421 1
* 12230 5
= 13580 1
+ 55 238
+ 1042 731
= 13583 1
+ 1 238
+ 5 731
= 13586 8
spec 2412 1 2413
refl 13585
law 13589
subst 13587 238 1409 13588 13590
+ 1 731
= 13583 13592
refl 13582
law 13594
subst 13593 55 1 3241 13595
subst 13584 13585 13201 13591 13596
* 12230 1
+ 55 2411
= 13598 13599
spec 1972 112 1973
spec 13600 1 13601
subst 13581 13582 13201 13597 13602
= 568 64
refl 288
law 13605
subst 13604 283 2421 13081 13606
subst 13578 13579 13201 13603 13607
refl 444
law 13609
subst 13577 288 13201 13608 13610
subst 13528 13559 13529 13576 13611
subst 13528 13529 13202 13558 13612
refl 446
law 13614
subst 13527 444 13202 13613 13615
subst 13200 13520 13203 13525 13616
subst 13200 13203 13132 13519 13617
refl 447
law 13619
subst 13199 446 13132 13618 13620
subst 12699 13133 12710 13198 13621
subst 12699 12710 451 13128 13622
gen 13623
gen 13624
gen 13625
gen 13626
mp 456 12696 13627
intro 13628
imp 423 11519
all 13630
imp 13631 89
all 13632
imp 13633 89
imp 204 13634
all 13635
spec 13635 1 1712
mp 92 13637 2903
intro 13638
imp 287 11519
all 13640
imp 13641 89
all 13642
imp 13643 89
imp 379 13644
imp 13635 13645
all 13646
= 7 0
imp 13648 89
all 13649
imp 13650 89
imp 13651 434
all 13652
imp 13653 89
all 13654
imp 13655 89
imp 97 13656
ind 13635
s 9577
* 13659 1
* 303 0
s 13661
= 13660 13662
imp 13663 89
all 13664
imp 13665 89
imp 13651 13666
all 13667
spec 13654 0 1712
spec 181 1 1712
imp 97 186
imp 1424 13671
= 665 17
imp 13673 89
all 13674
imp 13675 89
imp 108 1756
imp 13676 13677
all 13678
spec 125 193 1712
spec 13679 0 13680
spec 13672 1 13681
mp 13651 13682 1712
mp 97 13683 2189
mp 180 13670 13684
intro 13685
dne 13686
intro 13687
gen 13688
mp 13668 13669 13689
intro 13690
intro 13691
mp 13657 13658 13692
spec 7872 5 7874
mp 102 13694 7876
mp 379 13695 1712
mp 204 1712 13696
= 7 561
imp 13698 89
all 13699
imp 13700 89
* 6792 17
s 13702
= 11529 13703
imp 13704 89
all 13705
imp 13706 89
imp 13701 13707
all 13708
imp 13709 89
all 13710
imp 13711 89
* 384 5
= 13713 11690
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
all 13718
* 514 5
= 13720 11701
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 756 13727
imp 2703 13728
imp 10345 13729
imp 9180 13730
imp 6607 10392
imp 229 13732
all 13733
* 685 5
s 11726
= 13735 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 379 13743
imp 10469 13744
imp 13734 13745
imp 10388 13746
all 13747
= 216 519
imp 13749 89
all 13750
imp 13751 89
= 59 690
imp 13753 89
all 13754
imp 13755 89
imp 363 13756
imp 229 13757
all 13758
* 1503 5
* 883 1
s 13761
= 13760 13762
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 379 13769
imp 375 13770
imp 13759 13771
imp 13752 13772
all 13773
all 13774
spec 400 112 1712
spec 13775 17 13776
spec 13748 17 13777
spec 13731 5 13778
mp 359 13779 1712
mp 371 13780 1712
mp 2891 13781 5824
mp 1524 13782 1712
= 7 563
imp 13784 89
all 13785
imp 13786 89
* 7935 17
s 13788
= 11838 13789
imp 13790 89
all 13791
imp 13792 89
imp 13787 13793
all 13794
imp 13795 89
all 13796
imp 13797 89
= 7 1305
imp 13799 89
all 13800
imp 13801 89
* 10578 1
* 10606 17
s 13804
= 13803 13805
imp 13806 89
all 13807
imp 13808 89
imp 13802 13809
all 13810
imp 13811 89
all 13812
imp 13813 89
* 127 13789
+ 13815 17
* 7935 13816
s 13817
= 11838 13818
imp 13819 89
all 13820
imp 13821 89
imp 13787 13822
all 13823
* 17 11690
+ 13825 1
spec 13812 13826 1712
* 1503 1
= 13828 5
imp 13829 89
all 13830
imp 13831 89
s 11915
* 11578 13833
* 112 13833
+ 13835 5
* 6792 13836
s 13837
= 1 13818
* 7935 1
s 13840
* 127 13841
+ 13842 1
* 7935 13843
s 13844
* 11812 13841
= 13845 13846
* 10606 1
s 13848
* 5 13849
+ 13850 1
* 10606 13851
s 13852
* 10606 5
s 13854
* 13855 13849
= 13853 13856
all 13857
spec 411 6792 1712
spec 13858 112 13859
spec 13847 5 13860
refl 13838
law 13862
subst 13839 13838 13834 13861 13863
imp 8796 89
* 11812 13789
= 11838 13866
imp 13867 89
all 13868
imp 13869 89
* 10606 364
s 13871
= 13828 13872
imp 13873 89
all 13874
imp 13875 89
* 13872 5
= 13828 13877
imp 13878 89
all 13879
imp 13880 89
imp 13876 13881
= 11771 17
imp 13883 89
all 13884
imp 13885 89
= 11771 69
imp 13887 89
all 13888
imp 13889 89
imp 13886 13890
all 13891
* 193 512
s 13893
spec 249 13894 1712
spec 13892 11578 13895
spec 13882 13833 13896
= 13803 13872
imp 13898 89
all 13899
imp 13900 89
imp 9186 13901
spec 13902 1 1712
spec 209 127 11471
spec 252 1 1712
spec 251 127 13905
mp 13787 13906 1712
mp 7899 13904 13907
mp 13865 13908 1712
mp 730 13903 13909
mp 11842 13897 13910
mp 13870 1712 13911
intro 13912
* 10606 112
s 13914
* 13872 13915
= 13803 13916
imp 13917 89
all 13918
imp 13919 89
subst 1066 1 127 1712 2107
* 1305 690
s 13922
* 13923 1
= 13924 5
imp 13925 89
all 13926
imp 13927 89
* 13833 11578
= 1 13866
* 11812 1
* 1 11812
= 13931 13932
spec 66 11578 1712
spec 13933 13833 13934
refl 13834
law 13936
subst 13930 13834 13929 13935 13937
* 4515 1
= 13939 13789
imp 13940 89
all 13941
imp 13942 89
= 13924 13915
imp 13944 89
all 13945
imp 13946 89
* 13915 5
= 13924 13948
imp 13949 89
all 13950
imp 13951 89
imp 13947 13952
* 2201 888
s 13954
* 13955 1
= 13956 17
imp 13957 89
all 13958
imp 13959 89
= 13956 69
imp 13961 89
all 13962
imp 13963 89
imp 13960 13964
all 13965
spec 249 4486 1712
spec 13966 13833 13967
spec 13953 11578 13968
* 4486 17
= 13970 13833
spec 13941 17 1712
mp 13971 13972 1712
intro 13973
mp 13943 13969 13974
subst 13928 13929 13834 13938 13975
subst 13920 127 1 13921 13976
mp 13870 1712 13977
intro 13978
mp 13865 13913 13979
intro 13980
dne 13981
subst 13832 13834 13838 13864 13982
intro 13983
gen 13984
mp 13824 13827 13985
intro 13986
mp 13814 1712 13987
intro 13988
gen 13989
mp 13716 1712 13990
intro 13991
dne 13992
mp 13798 1712 13993
intro 13994
gen 13995
mp 13719 13783 13996
intro 13997
dne 13998
mp 13712 1712 13999
intro 14000
gen 14001
mp 13633 13697 14002
intro 14003
dne 14004
intro 14005
intro 14006
gen 14007
mp 13647 13693 14008
mp 13636 13639 14009
intro 14010
intro 14011
gen 14012
gen 14013
mp 443 13629 14014
intro 14015
s 148
* 17 14017
+ 14018 5
* 112 14019
s 14020
= 14021 1
* 17 17
* 5 14023
* 1 14024
+ 1977 12722
+ 14025 14026
+ 51 14027
s 348
* 14029 14017
= 1 14030
= 14030 1
+ 51 12722
+ 51 1977
* 14033 14034
+ 51 2406
+ 51 3351
* 14036 14037
= 14038 1
+ 14025 12722
+ 14034 14040
* 5 12703
+ 14042 2406
+ 14037 14043
= 14044 1
+ 1977 14040
+ 51 14046
+ 3351 14043
+ 51 14048
= 14049 216
+ 14042 1
+ 3351 14051
+ 3351 1
+ 14042 14053
= 14052 14054
+ 3580 8
+ 3580 1
+ 5 14057
= 14056 14058
all 14059
spec 34 1977 1712
spec 14060 14025 14061
spec 14055 12722 14062
refl 14047
law 14064
subst 14050 14046 14027 14063 14065
+ 14037 1
+ 51 14053
= 14067 14068
+ 1806 1
= 14070 13535
all 14071
spec 23 51 1712
spec 14072 1977 14073
spec 14069 14040 14074
subst 14045 14047 14028 14066 14075
* 51 14034
* 12722 14034
+ 14077 14078
* 51 14037
* 2406 14037
+ 14080 14081
= 14082 1
+ 14034 14078
+ 14037 14081
= 14085 14067
= 14081 1
+ 12722 14025
+ 2406 1
+ 1 2406
= 14089 14090
spec 15 12722 1712
spec 14091 14025 14092
* 12722 1977
+ 13011 14094
* 2406 51
* 2406 3351
+ 14096 14097
= 14098 1
+ 12722 14094
+ 2406 14097
= 14101 14089
= 14097 1
* 1 14023
* 5 14104
* 5 12702
* 17 14106
= 14107 1
* 64 14023
spec 13020 14023 13021
* 59 14023
* 69 12702
* 1 12702
= 14112 14113
= 70 1977
spec 66 5 1712
spec 14115 1 14116
refl 14111
law 14118
subst 14114 59 64 14117 14119
= 1 14112
* 148 1
* 112 59
= 14122 14123
all 14124
spec 86 5 1712
spec 14125 1 14126
spec 84 14023 14127
subst 14121 14111 14105 14128 14119
subst 14108 14111 14109 14120 14129
subst 14108 14109 14025 14110 14130
* 17 1977
* 5 14132
* 112 3351
* 17 14134
= 14135 70
= 14134 1
* 1977 17
* 3351 1
* 5 238
= 14139 14140
spec 85 17 12573
spec 14141 17 14142
* 70 17
* 148 112
= 14145 1409
= 238 1409
spec 66 17 1712
spec 14147 1 14148
refl 14144
law 14150
subst 14146 70 1977 14149 14151
= 1 14145
spec 12950 1 12951
spec 14124 17 14154
subst 14153 14144 14132 14155 14151
subst 14137 14144 14138 14152 14156
subst 14137 14138 14104 14143 14157
refl 14133
law 14159
subst 14136 14132 14104 14158 14160
* 17 238
= 13038 14162
spec 14125 17 14126
spec 14163 1977 14164
subst 14103 14133 14105 14161 14165
subst 14103 14105 14025 14131 14166
refl 14100
law 14168
subst 14102 14094 14025 14167 14169
+ 1 14097
= 14098 14171
spec 53 12722 1712
refl 14095
law 14174
subst 14172 13011 12722 14173 14175
subst 14099 14100 14088 14170 14176
* 2406 216
+ 14096 13038
= 14178 14179
* 3242 8
* 3242 5
+ 14182 12944
= 14181 14183
all 14184
spec 74 12722 1712
spec 14185 51 14186
spec 14180 1977 14187
subst 14087 14095 14088 14177 14188
subst 14087 14088 14040 14093 14189
refl 14084
law 14191
subst 14086 14078 14040 14190 14192
+ 1 14081
= 14082 14194
= 14080 1
* 51 1977
+ 3321 14197
* 51 3351
+ 3321 14199
= 14200 1
+ 51 14197
+ 51 14199
= 14203 216
spec 56 1977 1712
refl 14202
law 14206
subst 14204 14197 1977 14205 14207
+ 1 14199
= 14200 14209
refl 14198
law 14211
subst 14210 3321 51 3387 14212
subst 14201 14202 14034 14208 14213
* 51 216
+ 3321 55
= 14215 14216
spec 7577 51 7578
spec 14217 1977 14218
subst 14196 14198 14034 14214 14219
refl 14079
law 14221
subst 14195 14077 14034 14220 14222
subst 14083 14084 14041 14193 14223
* 14036 1
+ 55 13038
= 14225 14226
spec 1972 12722 1973
spec 14227 14034 14228
subst 14039 14079 14041 14224 14229
subst 14039 14041 14028 14076 14230
* 14033 402
* 14036 14017
= 14233 14225
= 14017 1
+ 1977 51
+ 1 3351
= 14053 14237
spec 15 1977 1712
spec 14238 51 14239
s 1977
+ 3351 51
= 1 14242
= 14242 1
+ 1977 0
s 14245
+ 3351 0
s 14247
= 14248 193
add0 1977
law 14250
refl 14246
law 14252
subst 14249 14245 1977 14251 14253
addS 1977 0
law 14255
subst 14244 14246 14241 14254 14256
refl 14236
law 14258
subst 14243 14236 14241 14257 14259
= 14017 193
refl 402
law 14262
subst 14261 70 1977 14149 14263
subst 14235 14241 14236 14260 14264
subst 14235 14236 14034 14240 14265
refl 14232
law 14267
subst 14234 402 14034 14266 14268
* 1 14017
= 14030 14270
= 14029 1
+ 12722 51
spec 14091 51 14092
s 12722
+ 2406 51
= 1 14276
= 14276 1
+ 12722 0
s 14279
+ 2406 0
s 14281
= 14282 193
add0 12722
law 14284
refl 14280
law 14286
subst 14283 14279 12722 14285 14287
addS 12722 0
law 14289
subst 14278 14280 14275 14288 14290
refl 14273
law 14292
subst 14277 14273 14275 14291 14293
= 14029 193
spec 14147 5 14148
refl 407
law 14297
subst 14295 69 12722 14296 14298
subst 14272 14275 14273 14294 14299
subst 14272 14273 14033 14274 14300
refl 408
law 14302
subst 14271 407 14033 14301 14303
subst 14032 14232 14035 14269 14304
subst 14032 14035 14028 14231 14305
subst 14031 408 14028 14306 14303
+ 14027 51
+ 3351 2406
+ 14042 14309
+ 14310 51
= 14311 1
+ 51 14026
+ 14025 14313
+ 14042 216
+ 51 14051
= 14315 14316
* 17 12726
+ 14318 8
+ 14318 1
+ 5 14320
= 14319 14321
all 14322
spec 34 14025 1712
spec 14323 51 14324
spec 14317 14026 14325
+ 14026 51
+ 14025 14327
+ 14309 51
+ 14042 14329
= 14330 14051
= 14329 1
+ 1977 14033
+ 3351 216
= 14334 14068
spec 14060 51 14061
spec 14335 12722 14336
+ 1977 14273
+ 3351 14276
= 14339 14053
refl 14338
law 14341
subst 14340 14273 14033 14274 14342
+ 14309 1
+ 3351 14089
= 14344 14345
+ 3580 5
+ 14347 1
= 14348 14056
all 14349
spec 23 1977 1712
spec 14350 12722 14351
spec 14346 51 14352
subst 14332 14338 14333 14343 14353
subst 14332 14333 14313 14337 14354
refl 14328
law 14356
subst 14331 14327 14313 14355 14357
+ 14310 1
+ 14042 14344
= 14359 14360
+ 14318 5
+ 14362 1
= 14363 14319
all 14364
spec 23 14025 1712
spec 14365 14026 14366
spec 14361 51 14367
subst 14312 14328 14314 14358 14368
subst 14312 14314 14028 14326 14369
s 14027
= 1 14311
+ 14027 0
s 14373
+ 14310 0
s 14375
= 14376 193
add0 14027
law 14378
refl 14374
law 14380
subst 14377 14373 14027 14379 14381
addS 14027 0
law 14383
subst 14312 14374 14371 14382 14384
refl 14308
law 14386
subst 14372 14308 14371 14385 14387
= 14021 193
= 14020 1
* 1 12722
+ 14391 5
+ 1 14392
* 17 14393
* 5 2406
+ 14395 17
+ 5 14396
* 112 14397
= 14398 1
* 17 14392
+ 70 14400
* 112 14396
+ 148 14402
= 14403 1
+ 1977 14400
+ 3351 14402
= 14406 14053
= 14402 1
* 17 14391
+ 14409 69
* 112 14395
+ 14411 348
= 14412 1
+ 14025 69
+ 14042 348
= 14415 14051
refl 14414
law 14417
subst 14416 69 12722 14296 14418
+ 1 348
= 14412 14420
= 14411 1
* 17 12722
* 1 14423
* 5 13399
= 14425 59
= 13399 1
* 12722 17
spec 14163 17 14164
* 69 17
= 13405 1409
refl 14430
law 14432
subst 14431 69 12722 14296 14433
= 1 13405
* 348 1
* 112 70
= 14436 14437
spec 12950 5 12951
spec 14438 17 14439
subst 14435 14430 14423 14440 14433
subst 14427 14430 14428 14434 14441
subst 14427 14428 14024 14429 14442
refl 14424
law 14444
subst 14426 14423 14024 14443 14445
* 1977 12722
spec 14141 12722 14142
* 70 12722
* 148 2406
= 14450 12701
refl 14449
law 14452
subst 14451 70 1977 14149 14453
= 1 14450
spec 14124 12722 14154
subst 14455 14449 14409 14456 14453
subst 14422 14449 14447 14454 14457
subst 14422 14447 14424 14448 14458
subst 14422 14424 14025 14446 14459
refl 14410
law 14461
subst 14421 14409 14025 14460 14462
subst 14413 14414 14040 14419 14463
+ 14395 1
* 112 14465
+ 14411 238
= 14466 14467
spec 12917 14391 12918
spec 14468 5 14469
subst 14408 14410 14040 14464 14470
refl 14405
law 14472
subst 14407 14400 14040 14471 14473
+ 1 14402
= 14403 14475
refl 14401
law 14477
subst 14476 70 1977 14149 14478
subst 14404 14405 14046 14474 14479
spec 12917 1 12918
spec 12103 14392 14481
subst 14399 14401 14046 14480 14482
subst 14399 14046 14027 14063 14483
= 14020 238
= 14019 1
+ 14392 1
+ 14396 5
= 14488 1
+ 14391 13
+ 14395 8
+ 5 14465
= 14491 14492
* 17 3242
+ 14494 8
+ 14494 1
+ 5 14496
= 14495 14497
all 14498
spec 34 14391 1712
spec 14499 1 14500
spec 14493 5 14501
+ 14391 8
+ 14395 18
= 14504 14465
refl 14503
law 14506
subst 14505 8 13 12289 14507
+ 14396 1
+ 14395 25
= 14509 14510
+ 14494 5
+ 14512 1
= 14513 14495
all 14514
spec 23 14391 1712
spec 14515 5 14516
spec 14511 1 14517
subst 14489 14503 14490 14508 14518
subst 14489 14490 14393 14502 14519
= 14019 13
= 14018 1
* 5 14034
* 17 14037
= 14524 1
+ 5 14391
spec 1810 14391 1811
* 5 1977
+ 2821 14528
* 17 3351
+ 2985 14530
= 14531 1
+ 5 14528
+ 17 14530
= 14534 25
= 14530 1
* 64 17
spec 13020 17 13021
* 59 17
* 69 112
= 14540 1409
refl 14539
law 14542
subst 14541 59 64 14117 14543
= 1 14540
spec 84 17 14127
subst 14545 14539 14528 14546 14543
subst 14536 14539 14537 14544 14547
subst 14536 14537 14391 14538 14548
refl 14533
law 14550
subst 14535 14528 14391 14549 14551
+ 1 14530
= 14531 14553
refl 14529
law 14555
subst 14554 2821 5 12113 14556
subst 14532 14533 14526 14552 14557
spec 12120 1977 12121
subst 14525 14529 14526 14558 14559
subst 14525 14526 14392 14527 14560
= 14018 70
refl 403
law 14563
subst 14562 402 14034 14266 14564
subst 14522 14523 14392 14561 14565
refl 404
law 14567
subst 14521 403 14392 14566 14568
subst 14486 14487 14393 14520 14569
refl 405
law 14571
subst 14485 404 14393 14570 14572
subst 14390 14394 14027 14484 14573
refl 406
law 14575
subst 14389 405 14027 14574 14576
subst 14022 14371 14308 14388 14577
subst 14022 14308 14028 14370 14578
subst 14022 14028 408 14307 14579
gen 14580
gen 14581
gen 14582
mp 412 14016 14583
intro 14584
* 1109 5
* 4486 1
s 14587
= 14586 14588
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
= 58 364
imp 14596 89
all 14597
spec 10344 193 1712
spec 220 1 1712
mp 220 14599 14600
= 113 127
imp 14602 89
all 14603
imp 14604 89
imp 635 186
imp 1028 14606
spec 13679 17 13680
spec 14607 112 14608
+ 193 5
= 14610 17
spec 421 5 1712
+ 6 17
= 14613 1
+ 51 13
+ 168 5
= 1 14616
= 14616 1
+ 2419 5
= 14619 1
+ 51 18
= 14621 216
refl 13535
law 14623
subst 14622 8 13 12289 14624
+ 2419 1
+ 51 25
= 14626 14627
spec 14072 5 14073
spec 14628 1 14629
subst 14620 13535 14615 14625 14630
= 14616 13
refl 7
law 14633
subst 14632 6 1806 1840 14634
subst 14618 14070 14615 14631 14635
subst 14617 7 14615 14636 14634
+ 216 5
spec 14072 1 14073
spec 14071 5 14639
= 14613 42
refl 14610
law 14642
subst 14641 193 216 7840 14643
subst 14614 14638 14615 14640 14644
subst 14614 14615 7 14637 14645
subst 14614 7 17 1712 14646
mp 14611 14612 14647
intro 14648
mp 423 14609 14649
mp 14605 14650 1712
mp 756 14601 14651
* 832 5
s 13939
= 14653 14654
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
* 1109 1
* 1108 1108
* 1108 14663
s 14664
= 14662 14665
imp 14666 89
all 14667
= 216 1108
imp 14669 89
all 14670
imp 14671 89
spec 346 380 1712
= 216 568
imp 14674 89
all 14675
imp 14676 89
imp 229 14677
imp 9523 14678
spec 236 168 1712
spec 14679 364 14680
mp 9519 14681 11669
mp 10388 14682 1712
mp 14672 14673 14683
* 6777 5
s 13924
= 14685 14686
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
* 561 17
* 561 831
* 14694 14695
+ 14696 5
* 832 14697
= 14698 14654
imp 14699 89
all 14700
imp 14701 89
* 283 1108
* 2077 14703
+ 14704 1
spec 14691 14705 1712
* 1109 14705
* 4486 14704
s 14708
= 14707 14709
spec 14700 14704 1712
= 14698 1
* 1109 14704
+ 14713 14662
* 832 14696
+ 14715 14653
= 14716 1
+ 14713 14665
* 831 831
* 831 14719
s 14720
+ 14715 14721
= 14722 1
* 513 14704
s 14724
+ 14713 14725
* 1142 14696
s 14727
+ 14715 14728
= 14729 1
+ 1109 513
* 14731 14704
s 14732
+ 832 1142
* 14734 14696
s 14735
* 1 14696
s 14737
= 14736 14738
= 1 4515
= 4515 1
+ 283 168
* 14742 512
s 14743
+ 561 283
* 14745 519
s 14746
= 14747 1
+ 1108 513
s 14749
= 1 14734
+ 832 1
+ 831 1
s 14753
= 14752 14754
spec 11 1108 1712
spec 14755 513 14756
refl 14731
law 14758
subst 14751 14731 14750 14757 14759
= 14747 193
* 14745 1
+ 571 288
= 14762 14763
+ 563 5
* 14765 1
+ 10963 59
= 14766 14767
all 14768
spec 80 283 1712
spec 14769 168 14770
spec 14764 512 14771
refl 14744
law 14773
subst 14761 14743 14749 14772 14774
subst 14748 14750 14731 14760 14775
s 4955
= 4515 14777
+ 283 17
s 14779
= 1 14745
addS 283 17
law 14782
refl 14742
law 14784
subst 14781 14742 14780 14783 14785
= 563 193
+ 561 112
= 1 14788
refl 14779
law 14790
subst 14789 14779 127 1712 14791
refl 561
law 14793
subst 14787 127 14779 14792 14794
subst 12252 14780 14742 14786 14795
refl 4486
law 14797
subst 14778 561 14742 14796 14798
subst 14741 14744 14731 14776 14799
subst 14740 4486 14731 14800 14798
refl 14733
law 14802
subst 14739 14731 4486 14801 14803
+ 14713 14724
s 14805
+ 14715 14727
s 14807
= 14808 193
= 1 14735
* 14734 1
* 832 1
* 1142 1
+ 14812 14813
= 14811 14814
+ 6777 5
* 14816 1
* 6777 1
+ 14818 59
= 14817 14819
all 14820
spec 80 1109 1712
spec 14821 513 14822
spec 14815 14704 14823
refl 14732
law 14825
subst 14810 14732 14805 14824 14826
refl 14806
law 14828
subst 14809 14805 14732 14827 14829
addS 14713 14724
law 14831
subst 14730 14806 14733 14830 14832
subst 14730 14733 14709 14804 14833
+ 14715 193
= 14722 14835
= 1 14727
= 14727 1
* 168 2077
* 512 14703
* 14839 14840
* 519 14695
* 1 14842
= 14843 14720
* 283 14694
= 1 14845
= 14845 1
* 283 9589
* 283 17
* 561 14849
= 14850 571
refl 14848
law 14852
subst 14851 9589 512 1712 14853
+ 14395 3351
+ 12722 14855
+ 5 14856
= 1 14850
= 14850 1
+ 5 12722
* 2421 14860
* 12230 12705
= 14862 1
+ 14860 14855
+ 12705 1
+ 17 14089
= 14865 14866
spec 11996 12722 11997
spec 14867 14855 14868
* 51 14860
* 112 14860
+ 14870 14871
* 51 12705
* 127 12705
+ 14873 14874
= 14875 1
+ 14860 14871
+ 12705 14874
= 14878 14865
= 14874 1
+ 3351 14395
+ 1 3580
= 14057 14882
spec 15 3351 1712
spec 14883 14395 14884
* 112 12722
+ 148 14886
* 127 2406
+ 146 14888
= 14889 1
+ 3351 14886
+ 3580 14888
= 14892 14057
= 14888 1
* 5 348
* 17 721
= 14896 70
refl 14895
law 14898
subst 14897 348 2406 2414 14899
* 3351 17
* 3580 1
* 17 2411
= 14902 14903
spec 14125 112 14126
spec 14904 17 14905
* 148 17
* 146 112
= 14908 1409
refl 14907
law 14910
subst 14909 148 3351 13440 14911
= 1 14908
* 146 1
* 127 70
= 14914 14915
spec 13415 5 13416
spec 14916 17 14917
subst 14913 14907 14886 14918 14911
subst 14894 14907 14901 14912 14919
subst 14894 14901 14895 14906 14920
subst 14894 14895 14395 14900 14921
refl 14891
law 14923
subst 14893 14886 14395 14922 14924
+ 1 14888
= 14889 14926
refl 14887
law 14928
subst 14927 148 3351 13440 14929
subst 14890 14891 14881 14925 14930
* 127 25
+ 146 2411
= 14932 14933
spec 2454 5 2455
spec 14934 12722 14935
subst 14880 14887 14881 14931 14936
subst 14880 14881 14855 14885 14937
refl 14877
law 14939
subst 14879 14871 14855 14938 14940
+ 1 14874
= 14875 14942
= 14873 1
* 51 12722
+ 1042 14945
+ 1950 13485
= 14947 1
+ 5 14945
+ 17 13485
= 14950 25
spec 56 12722 1712
refl 14949
law 14953
subst 14951 14945 12722 14952 14954
+ 1 13485
= 14947 14956
refl 14946
law 14958
subst 14957 1042 5 1956 14959
subst 14948 14949 14860 14955 14960
spec 13505 12722 13506
subst 14944 14946 14860 14961 14962
refl 14872
law 14964
subst 14943 14870 14860 14963 14965
subst 14876 14877 14864 14941 14966
spec 13600 14860 13601
subst 14863 14872 14864 14967 14968
subst 14863 14864 14857 14869 14969
* 2421 9589
* 12230 14849
= 14972 13598
= 14849 1
* 2419 5
* 2421 17
= 14976 1
+ 1042 69
+ 1950 348
= 14979 1
+ 5 69
+ 17 348
= 14982 25
refl 14981
law 14984
subst 14983 69 12722 14296 14985
= 14979 14420
refl 14978
law 14988
subst 14987 1042 5 1956 14989
subst 14980 14981 14860 14986 14990
= 13579 13582
spec 1972 17 1973
spec 14992 5 14993
subst 14977 14978 14860 14991 14994
= 14849 1977
refl 9589
law 14997
subst 14996 168 2419 2483 14998
subst 14974 14975 14860 14995 14999
refl 14971
law 15001
subst 14973 9589 14860 15000 15002
* 1 14849
= 14850 15004
subst 15005 283 2421 13081 14853
subst 14859 14971 14861 15003 15006
subst 14859 14861 14857 14970 15007
subst 14858 14848 14857 15008 14853
+ 5 3351
* 2419 15010
+ 17 3580
* 2421 15012
= 15013 1
+ 12722 14395
+ 15010 15015
+ 2406 14494
+ 15012 15017
= 15018 1
+ 3351 15015
+ 5 15020
+ 3580 15017
+ 17 15022
= 15023 25
= 15022 1
+ 12722 14881
+ 3580 14494
+ 2406 15027
= 15028 14089
refl 15026
law 15030
subst 15029 14881 14855 14885 15031
+ 3580 14089
+ 2406 14057
= 15033 15034
+ 1557 8
+ 1557 1
+ 5 15037
= 15036 15038
all 15039
spec 34 3351 1712
spec 15040 12722 15041
spec 15035 14395 15042
subst 15025 15026 14856 15032 15043
refl 15021
law 15045
subst 15024 15020 14856 15044 15046
+ 15012 1
+ 17 14057
= 15048 15049
spec 11996 3351 11997
spec 15050 15015 15051
subst 15019 15021 14857 15047 15052
* 51 15010
* 17 15010
+ 15054 15055
* 51 15012
* 112 15012
+ 15057 15058
= 15059 1
+ 15010 15055
+ 15012 15058
= 15062 15048
= 15058 1
+ 69 14530
* 112 3580
+ 348 15066
= 15067 1
+ 12722 14530
+ 2406 15066
= 15070 14089
= 15066 1
* 12722 112
spec 14163 112 14164
* 348 127
= 15075 2282
refl 14540
law 15077
subst 15076 69 12722 14296 15078
= 1 15075
spec 14438 112 14439
subst 15080 14540 14530 15081 15078
subst 15072 14540 15073 15079 15082
subst 15072 15073 14395 15074 15083
refl 15069
law 15085
subst 15071 14530 14395 15084 15086
+ 1 15066
= 15067 15088
refl 15065
law 15090
subst 15089 69 12722 14296 15091
subst 15068 15069 15015 15087 15092
* 112 25
+ 348 238
= 15094 15095
spec 12917 5 12918
spec 15096 3351 15097
subst 15064 15065 15015 15093 15098
refl 15061
law 15100
subst 15063 15055 15015 15099 15101
+ 1 15058
= 15059 15103
= 15057 1
+ 1042 14199
* 51 3580
+ 1950 15107
= 15108 1
+ 5 14199
+ 17 15107
= 15111 25
spec 56 3351 1712
refl 15110
law 15114
subst 15112 14199 3351 15113 15115
+ 1 15107
= 15108 15117
refl 15106
law 15119
subst 15118 1042 5 1956 15120
subst 15109 15110 15010 15116 15121
spec 13505 3351 13506
subst 15105 15106 15010 15122 15123
refl 15056
law 15125
subst 15104 15054 15010 15124 15126
subst 15060 15061 15016 15102 15127
spec 14992 15010 14993
subst 15014 15056 15016 15128 15129
subst 15014 15016 14857 15053 15130
* 2419 2077
* 2421 14694
= 15133 13579
= 14694 1
* 2421 5
* 12230 17
= 15137 1
+ 1042 148
+ 1950 146
= 15140 1
+ 5 148
+ 17 146
= 15143 25
refl 15142
law 15145
subst 15144 148 3351 13440 15146
+ 1 146
= 15140 15148
refl 15139
law 15150
subst 15149 1042 5 1956 15151
subst 15141 15142 15010 15147 15152
spec 13600 5 13601
subst 15138 15139 15010 15153 15154
= 14694 1977
refl 2077
law 15157
subst 15156 283 2421 13081 15158
subst 15135 15136 15010 15155 15159
refl 15132
law 15161
subst 15134 2077 15010 15160 15162
* 1 14694
= 14845 15164
refl 14839
law 15166
subst 15165 168 2419 2483 15167
subst 14847 15132 15011 15163 15168
subst 14847 15011 14857 15131 15169
subst 14847 14857 14848 15009 15170
subst 14847 14848 1108 14854 15171
subst 14846 14839 1108 15172 15167
* 831 1
= 15174 14720
= 1 14842
= 14842 1
* 512 283
* 15178 1108
* 519 561
* 15180 831
* 1 831
= 15181 15182
* 519 1
= 15184 4955
spec 66 512 1712
spec 15185 283 15186
refl 15179
law 15188
subst 15183 15178 1108 15187 15189
= 1 15181
* 15180 1
* 519 571
= 15192 15193
* 9398 1
* 690 59
= 15195 15196
all 15197
spec 86 512 1712
spec 15198 283 15199
spec 15194 1108 15200
subst 15191 15179 14840 15201 15189
subst 15177 15179 14663 15190 15202
refl 14840
law 15204
subst 15176 14840 14663 15203 15205
refl 14664
law 15207
subst 15175 14663 14840 15206 15208
subst 14844 1108 14839 15173 15209
* 14694 1
* 1142 15211
* 14845 15184
= 15212 15213
* 4445 59
* 568 926
= 15215 15216
all 15217
* 5269 59
* 1382 70
= 15219 15220
all 15221
all 15222
spec 354 168 1712
spec 15223 512 15224
spec 15218 2077 15225
spec 15214 14703 15226
subst 14838 14841 14664 15210 15227
refl 14724
law 15229
subst 14837 14724 14664 15228 15230
refl 14718
law 15232
subst 14836 14664 14724 15231 15233
subst 14723 14726 14709 14834 15234
+ 14715 1
= 14716 15236
refl 14714
law 15238
subst 15237 14662 14665 1712 15239
subst 14717 14718 14709 15235 15240
+ 14696 1
* 832 15242
+ 14715 14812
= 15243 15244
* 6777 8
+ 14685 14818
= 15246 15247
all 15248
spec 74 1109 1712
spec 15249 14704 15250
spec 15245 1 15251
subst 14712 14714 14709 15241 15252
mp 14710 14711 15253
intro 15254
mp 14702 14706 15255
intro 15256
mp 14693 1712 15257
intro 15258
gen 15259
mp 14668 14684 15260
intro 15261
dne 15262
mp 14661 1712 15263
intro 15264
gen 15265
mp 14598 14652 15266
intro 15267
dne 15268
mp 14595 1712 15269
intro 15270
gen 15271
mp 378 1712 15272
intro 15273
dne 15274
intro 15275
intro 15276
intro 15277
intro 15278
gen 15279
gen 15280
gen 15281
gen 15282
mp 401 14585 15283
intro 15284
* 721 69
= 15286 1
* 112 83
* 112 69
* 127 15289
= 15290 1
* 112 13019
* 146 148
= 1 15293
spec 14916 70 14917
refl 350
law 15296
subst 15294 350 15292 15295 15297
= 15290 2411
= 15289 1
* 17 148
= 1 15301
= 15301 1
= 15301 70
refl 13019
law 15305
subst 15304 70 1977 14149 15306
subst 15303 14528 14391 14549 15307
subst 15302 13019 14391 15308 15306
* 17 64
= 14886 1
* 1 69
= 14895 59
refl 15312
law 15314
subst 15313 69 12722 14296 15315
* 1977 5
spec 14141 5 14142
* 70 5
= 14907 1977
refl 15319
law 15321
subst 15320 70 1977 14149 15322
= 1 14907
spec 14124 5 14154
subst 15324 15319 15310 15325 15322
subst 15311 15319 15317 15323 15326
subst 15311 15317 15312 15318 15327
subst 15311 15312 14391 15316 15328
= 15289 238
refl 83
law 15331
subst 15330 59 64 14117 15332
subst 15300 15310 14391 15329 15333
subst 15300 14391 13019 15309 15334
refl 15288
law 15336
subst 15299 83 13019 15335 15337
subst 15291 15292 350 15298 15338
spec 13414 59 13417
subst 15287 15288 350 15339 15340
gen 15341
gen 15342
gen 15343
gen 15344
mp 355 15285 15345
intro 15346
spec 337 1 1712
mp 229 15348 1712
* 17 14023
s 15350
= 9592 15351
imp 15352 89
all 15353
imp 15354 89
s 59
* 6 15356
= 15357 341
spec 15353 15356 1712
s 64
* 193 15360
* 1 1
* 1 15362
s 15363
= 15361 15364
subst 2053 5 193 1712 2055
* 6 5
s 15367
* 4100 15368
= 15369 1
+ 15362 15363
+ 15362 15371
+ 15362 15372
+ 1 15373
+ 1 15374
+ 1 15375
+ 51 15376
+ 51 15377
* 193 193
* 193 15379
s 15380
* 6 6
* 6 15382
s 15383
= 1 15384
= 15384 1
+ 15377 51
+ 339 340
+ 339 15388
+ 339 15389
+ 5 15390
+ 5 15391
+ 5 15392
+ 51 15393
+ 15394 51
= 15395 1
+ 15376 51
+ 51 15397
+ 15393 51
+ 51 15399
= 15400 216
= 15399 1
+ 51 15375
+ 1 15403
spec 13536 15375 13538
+ 15375 51
+ 1 15406
+ 15392 51
+ 5 15408
= 15409 8
= 15408 1
+ 51 15374
+ 1 15412
spec 13536 15374 13538
+ 15374 51
+ 1 15415
+ 15391 51
+ 5 15417
= 15418 8
= 15417 1
+ 51 15373
+ 1 15421
spec 13536 15373 13538
+ 15373 51
+ 1 15424
+ 15390 51
+ 5 15426
= 15427 8
= 15426 1
+ 51 15372
+ 15362 15430
+ 339 216
+ 339 1
+ 51 15433
= 15432 15434
+ 14023 8
+ 14023 1
+ 5 15437
= 15436 15438
all 15439
spec 34 15362 1712
spec 15440 51 15441
spec 15435 15372 15442
+ 15372 51
+ 15362 15444
+ 15389 51
+ 339 15446
= 15447 15433
= 15446 1
+ 51 15371
+ 15362 15450
spec 15435 15371 15442
+ 15371 51
+ 15362 15453
+ 15388 51
+ 339 15455
= 15456 15433
= 15455 1
+ 51 15363
+ 15362 15459
spec 15435 15363 15442
+ 15363 51
+ 15362 15462
+ 340 51
+ 339 15464
= 15465 15433
+ 340 1
+ 1 340
= 15467 15468
spec 15 15363 1712
spec 15469 51 15470
refl 15463
law 15472
subst 15466 15462 15459 15471 15473
+ 15388 1
+ 339 15467
= 15475 15476
+ 14023 5
+ 15478 1
= 15479 15436
all 15480
spec 23 15362 1712
spec 15481 15363 15482
spec 15477 51 15483
subst 15458 15463 15460 15474 15484
subst 15458 15460 15450 15461 15485
refl 15454
law 15487
subst 15457 15453 15450 15486 15488
+ 15389 1
+ 339 15475
= 15490 15491
spec 15481 15371 15482
spec 15492 51 15493
subst 15449 15454 15451 15489 15494
subst 15449 15451 15430 15452 15495
refl 15445
law 15497
subst 15448 15444 15430 15496 15498
+ 15390 1
+ 339 15490
= 15500 15501
spec 15481 15372 15482
spec 15502 51 15503
subst 15429 15445 15431 15499 15504
subst 15429 15431 15421 15443 15505
refl 15425
law 15507
subst 15428 15424 15421 15506 15508
+ 15391 1
+ 5 15500
= 15510 15511
spec 22 15373 7546
spec 15512 51 15513
subst 15420 15425 15422 15509 15514
subst 15420 15422 15412 15423 15515
refl 15416
law 15517
subst 15419 15415 15412 15516 15518
+ 15392 1
+ 5 15510
= 15520 15521
spec 22 15374 7546
spec 15522 51 15523
subst 15411 15416 15413 15519 15524
subst 15411 15413 15403 15414 15525
refl 15407
law 15527
subst 15410 15406 15403 15526 15528
+ 15393 1
+ 5 15520
= 15530 15531
spec 22 15375 7546
spec 15532 51 15533
subst 15402 15407 15404 15529 15534
subst 15402 15404 15377 15405 15535
refl 15398
law 15537
subst 15401 15397 15377 15536 15538
+ 15394 1
+ 51 15530
= 15540 15541
spec 14072 15376 14073
spec 15542 51 15543
subst 15396 15398 15378 15539 15544
s 15377
= 1 15395
+ 15377 0
s 15548
+ 15394 0
s 15550
= 15551 193
add0 15377
law 15553
refl 15549
law 15555
subst 15552 15548 15377 15554 15556
addS 15377 0
law 15558
subst 15396 15549 15546 15557 15559
refl 15387
law 15561
subst 15547 15387 15546 15560 15562
= 15384 193
= 15383 1
+ 1 15362
+ 1 15566
+ 51 15567
* 216 15568
+ 5 339
+ 5 15570
+ 51 15571
* 1806 15572
= 15573 1
+ 1 15372
+ 15568 15575
+ 5 15389
+ 15572 15577
= 15578 1
+ 15567 15575
+ 51 15580
+ 15571 15577
+ 51 15582
= 15583 216
= 15582 1
+ 15566 15575
+ 1 15586
+ 15570 15577
+ 5 15588
= 15589 8
= 15588 1
+ 15362 15575
+ 1 15592
+ 339 15577
+ 5 15594
= 15595 8
+ 339 8
+ 5 15433
= 15597 15598
spec 15440 1 15441
spec 15599 15372 15600
refl 15593
law 15602
subst 15596 15592 15374 15601 15603
+ 15570 1
= 15605 15598
spec 22 15362 7546
spec 15606 15575 15607
subst 15591 15593 15375 15604 15608
refl 15587
law 15610
subst 15590 15586 15375 15609 15611
+ 15571 1
+ 5 15605
= 15613 15614
spec 22 15566 7546
spec 15615 15575 15616
subst 15585 15587 15376 15612 15617
refl 15581
law 15619
subst 15584 15580 15376 15618 15620
+ 15572 1
+ 51 15613
= 15622 15623
spec 14072 15567 14073
spec 15624 15575 15625
subst 15579 15581 15377 15621 15626
* 51 15568
* 1 15568
+ 15628 15629
* 51 15572
* 5 15572
+ 15631 15632
= 15633 1
+ 15568 15629
+ 15572 15632
= 15636 15622
= 15632 1
* 1 15567
+ 52 15639
* 5 15571
+ 2821 15641
= 15642 1
+ 1 15639
+ 5 15641
= 15645 8
= 15641 1
* 1 15566
+ 15362 15648
* 5 15570
+ 339 15650
= 15651 15433
* 5 8
+ 339 59
= 15653 15654
spec 73 1 2840
spec 15655 15362 15656
refl 15649
law 15658
subst 15652 15648 15371 15657 15659
spec 15655 15566 15656
subst 15647 15649 15372 15660 15661
refl 15644
law 15663
subst 15646 15639 15372 15662 15664
+ 1 15641
= 15642 15666
refl 15640
law 15668
subst 15667 52 1 2827 15669
subst 15643 15644 15575 15665 15670
spec 2839 15567 2841
subst 15638 15640 15575 15671 15672
refl 15635
law 15674
subst 15637 15629 15575 15673 15675
+ 1 15632
= 15633 15677
= 15631 1
* 51 15567
+ 3321 15680
* 51 15571
+ 3321 15682
= 15683 1
+ 51 15680
+ 51 15682
= 15686 216
= 15682 1
* 51 15566
+ 55 15689
* 51 15570
+ 1042 15691
= 15692 1
+ 1 15689
+ 5 15691
= 15695 8
= 15691 1
* 51 15362
+ 55 15698
* 51 339
+ 1042 15700
= 15701 1
+ 1 15698
+ 5 15700
= 15704 8
spec 56 15362 1712
refl 15703
law 15707
subst 15705 15698 15362 15706 15708
+ 1 15700
= 15701 15710
refl 15699
law 15712
subst 15711 55 1 3241 15713
subst 15702 15703 15566 15709 15714
spec 7576 15362 7579
subst 15697 15699 15566 15715 15716
refl 15694
law 15718
subst 15696 15689 15566 15717 15719
+ 1 15691
= 15692 15721
refl 15690
law 15723
subst 15722 55 1 3241 15724
subst 15693 15694 15567 15720 15725
spec 7576 15566 7579
subst 15688 15690 15567 15726 15727
refl 15685
law 15729
subst 15687 15680 15567 15728 15730
+ 1 15682
= 15683 15732
refl 15681
law 15734
subst 15733 3321 51 3387 15735
subst 15684 15685 15568 15731 15736
spec 14217 15567 14218
subst 15679 15681 15568 15737 15738
refl 15630
law 15740
subst 15678 15628 15568 15739 15741
subst 15634 15635 15576 15676 15742
spec 1972 1 1973
spec 1971 15568 15744
subst 15574 15630 15576 15743 15745
subst 15574 15576 15377 15627 15746
* 216 15379
* 1806 15382
= 15749 1969
= 15382 1
* 216 216
* 1806 1806
= 15753 1
+ 216 15566
spec 14071 15566 14639
* 1 216
+ 14215 15757
* 51 1806
* 5 1806
+ 15759 15760
= 15761 1
+ 216 15757
+ 1806 15760
= 15764 14070
= 15760 1
+ 52 15362
+ 2821 339
+ 1 339
= 15768 15769
refl 15767
law 15771
subst 15770 52 1 2827 15772
spec 2839 1 2841
subst 15766 15767 15566 15773 15774
refl 15763
law 15776
subst 15765 15757 15566 15775 15777
+ 1 15760
= 15761 15779
= 15759 1
+ 3321 1042
= 15782 1
= 15782 7644
refl 14216
law 15785
subst 15784 3321 51 3387 15786
subst 15783 7821 216 7847 15787
spec 14217 1 14218
subst 15781 14216 216 15788 15789
refl 15758
law 15791
subst 15780 14215 216 15790 15792
subst 15762 15763 15755 15778 15793
spec 1971 216 15744
subst 15754 15758 15755 15794 15795
subst 15754 15755 15568 15756 15796
* 216 193
* 1806 6
= 15799 1969
refl 15798
law 15801
subst 15800 193 216 7840 15802
* 1 6
= 15382 15804
refl 15379
law 15806
subst 15805 193 216 7840 15807
subst 15751 15798 15752 15803 15808
subst 15751 15752 15568 15797 15809
refl 15748
law 15811
subst 15750 15379 15568 15810 15812
* 1 15382
= 15383 15814
refl 15380
law 15816
subst 15815 193 216 7840 15817
subst 15565 15748 15569 15813 15818
subst 15565 15569 15377 15747 15819
refl 15381
law 15821
subst 15564 15380 15377 15820 15822
subst 15386 15546 15387 15563 15823
subst 15386 15387 15378 15545 15824
subst 15385 15381 15378 15825 15822
+ 51 216
+ 51 15566
* 15827 15828
+ 51 1806
+ 51 15570
* 15830 15831
= 15832 1
+ 1 15575
+ 51 15834
+ 15828 15835
+ 5 15577
+ 51 15837
+ 15831 15838
= 15839 1
+ 15566 15835
+ 51 15841
+ 15570 15838
+ 51 15843
= 15844 216
= 15843 1
+ 15362 15835
+ 1 15847
+ 339 15838
+ 5 15849
= 15850 8
= 15849 1
+ 15362 15834
+ 51 15853
+ 339 15837
+ 51 15855
= 15856 216
= 15855 1
spec 15599 15575 15600
subst 15858 15593 15375 15604 15859
refl 15854
law 15861
subst 15857 15853 15375 15860 15862
spec 15435 15834 15442
subst 15852 15854 15403 15863 15864
refl 15848
law 15866
subst 15851 15847 15403 15865 15867
spec 15606 15835 15607
subst 15846 15848 15404 15868 15869
subst 15846 15404 15377 15405 15870
refl 15842
law 15872
subst 15845 15841 15377 15871 15873
+ 15831 1
+ 51 15605
= 15875 15876
spec 14072 15566 14073
spec 15877 15835 15878
subst 15840 15842 15378 15874 15879
* 51 15828
* 216 15828
+ 15881 15882
* 51 15831
* 1806 15831
+ 15884 15885
= 15886 1
+ 15828 15882
+ 15831 15885
= 15889 15875
= 15885 1
+ 1 15371
+ 15828 15892
+ 5 15388
+ 15831 15894
= 15895 1
+ 15566 15892
+ 51 15897
+ 15570 15894
+ 51 15899
= 15900 216
= 15899 1
+ 15362 15892
+ 1 15903
+ 339 15894
+ 5 15905
= 15906 8
spec 15599 15371 15600
refl 15904
law 15909
subst 15907 15903 15575 15908 15910
spec 15606 15892 15607
subst 15902 15904 15834 15911 15912
refl 15898
law 15914
subst 15901 15897 15834 15913 15915
spec 15877 15892 15878
subst 15896 15898 15835 15916 15917
* 1 15828
+ 15881 15919
* 5 15831
+ 15884 15921
= 15922 1
+ 15828 15919
+ 15831 15921
= 15925 15875
= 15921 1
+ 52 15648
+ 2821 15650
= 15929 1
+ 1 15648
+ 5 15650
= 15932 8
refl 15931
law 15934
subst 15933 15648 15371 15657 15935
+ 1 15650
= 15929 15937
refl 15928
law 15939
subst 15938 52 1 2827 15940
subst 15930 15931 15892 15936 15941
spec 2839 15566 2841
subst 15927 15928 15892 15942 15943
refl 15924
law 15945
subst 15926 15919 15892 15944 15946
+ 1 15921
= 15922 15948
= 15884 1
+ 3321 15689
+ 3321 15691
= 15952 1
+ 51 15689
+ 51 15691
= 15955 216
refl 15954
law 15957
subst 15956 15689 15566 15717 15958
= 15952 15721
refl 15951
law 15961
subst 15960 3321 51 3387 15962
subst 15953 15954 15828 15959 15963
spec 14217 15566 14218
subst 15950 15951 15828 15964 15965
refl 15920
law 15967
subst 15949 15881 15828 15966 15968
subst 15923 15924 15893 15947 15969
spec 1971 15828 15744
subst 15891 15920 15893 15970 15971
subst 15891 15893 15835 15918 15972
refl 15888
law 15974
subst 15890 15882 15835 15973 15975
+ 1 15885
= 15886 15977
refl 15883
law 15979
subst 15978 15881 15828 15966 15980
subst 15887 15888 15836 15976 15981
* 15830 1
+ 55 1969
= 15983 15984
spec 1972 216 1973
spec 15985 15828 15986
subst 15833 15883 15836 15982 15987
subst 15833 15836 15378 15880 15988
* 193 1
s 15990
* 15827 15991
* 15830 15368
= 15993 15983
= 15368 1
+ 15566 51
+ 15570 51
= 15997 1
+ 51 15362
+ 1 15999
spec 13536 15362 13538
+ 15362 51
+ 1 16002
+ 339 51
+ 5 16004
= 16005 8
= 15433 15769
spec 15 15362 1712
spec 16007 51 16008
refl 16003
law 16010
subst 16006 16002 15999 16009 16011
spec 15606 51 15607
subst 15998 16003 16000 16012 16013
subst 15998 16000 15828 16001 16014
s 15566
= 1 15997
+ 15566 0
s 16018
+ 15570 0
s 16020
= 16021 193
add0 15566
law 16023
refl 16019
law 16025
subst 16022 16018 15566 16024 16026
addS 15566 0
law 16028
subst 15998 16019 16016 16027 16029
refl 15996
law 16031
subst 16017 15996 16016 16030 16032
= 15368 193
= 15367 1
* 216 1
* 1806 5
= 16037 1
+ 55 15362
+ 1042 339
= 16040 15769
refl 16039
law 16042
subst 16041 55 1 3241 16043
spec 1971 1 15744
subst 16038 16039 15566 16044 16045
= 15367 64
refl 15990
law 16048
subst 16047 193 216 7840 16049
subst 16035 16036 15566 16046 16050
refl 15991
law 16052
subst 16034 15990 15566 16051 16053
subst 15995 16016 15996 16033 16054
subst 15995 15996 15828 16015 16055
refl 15992
law 16057
subst 15994 15991 15828 16056 16058
* 1 15368
= 15369 16060
s 193
= 4100 1
+ 216 51
+ 1806 51
= 16065 1
+ 51 3414
+ 51 1809
= 16068 216
refl 16067
law 16070
subst 16069 3414 216 7826 16071
spec 14071 51 14639
subst 16066 16067 15827 16072 16073
s 216
= 1 16065
+ 216 0
s 16077
+ 1806 0
s 16079
= 16080 193
add0 216
law 16082
refl 16078
law 16084
subst 16081 16077 216 16083 16085
addS 216 0
law 16087
subst 16066 16078 16075 16086 16088
refl 16064
law 16090
subst 16076 16064 16075 16089 16091
= 4100 193
refl 16062
law 16094
subst 16093 193 216 7840 16095
subst 16063 16075 16064 16092 16096
subst 16063 16064 15827 16074 16097
* 16062 15991
refl 16099
law 16100
subst 16061 16062 15827 16098 16101
subst 15370 15992 15829 16059 16102
subst 15370 15829 15378 15989 16103
subst 15370 15378 15381 15826 16104
subst 15365 193 5 15366 16105
mp 15358 15359 16106
intro 16107
mp 15355 1712 16108
intro 16109
gen 16110
mp 196 15349 16111
intro 16112
dne 16113
intro 16114
gen 16115
mp 347 15347 16116
intro 16117
spec 198 1 1712
imp 229 1921
spec 189 0 1712
spec 16120 1 16121
mp 229 16122 1712
subst 1066 1 0 1712 2107
mp 1920 16123 16124
intro 16125
mp 192 16119 16126
intro 16127
gen 16128
mp 338 16118 16129
intro 16130
imp 316 89
all 16132
= 10782 17
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
imp 616 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
* 193 5
spec 300 16144 1712
spec 16143 17 16145
imp 624 89
all 16147
imp 16148 89
spec 16147 1 1712
imp 10789 624
* 381 1
+ 16152 5
= 16153 512
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 1032 16158
imp 16159 89
imp 16160 1041
all 16161
= 309 519
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 307 16167
imp 16168 89
= 519 318
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 307 16174
imp 16175 89
imp 16169 16176
all 16177
all 16178
spec 329 112 1712
spec 16179 17 16180
spec 16162 5 16181
spec 16151 1 16182
mp 316 16183 1712
mp 325 16150 16184
intro 16185
mp 16149 1712 16186
intro 16187
gen 16188
mp 16133 16146 16189
intro 16190
dne 16191
gen 16192
gen 16193
gen 16194
mp 336 16131 16195
intro 16196
mp 315 1712 10912
intro 16198
dne 16199
mp 307 1712 16200
mp 313 1712 1712
intro 16202
intro 16203
mp 315 1712 16204
intro 16205
dne 16206
spec 464 1 1712
= 1 10925
subst 16209 309 127 1712 10933
subst 9568 309 318 10934 16210
mp 319 16208 16211
intro 16212
mp 466 1712 16213
intro 16214
gen 16215
mp 312 16207 16216
intro 16217
dne 16218
mp 322 16201 16219
intro 16220
intro 16221
gen 16222
gen 16223
gen 16224
gen 16225
mp 330 16197 16226
intro 16227
= 289 168
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
imp 287 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 299 16238
all 16239
= 7 168
imp 16241 89
all 16242
imp 16243 89
+ 9592 5
= 16245 0
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
imp 16244 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
ind 299
+ 58 0
= 16257 0
imp 16258 89
all 16259
imp 16260 89
imp 16261 89
imp 220 16262
imp 16263 89
spec 16253 0 1712
mp 220 1712 14600
* 193 0
+ 16267 0
= 16268 0
spec 16259 0 1712
* 6 0
+ 16271 0
= 16272 1
mul0 193
law 16274
add0 16267
law 16276
subst 16273 16267 0 16275 16277
mp 16269 16270 16278
intro 16279
mp 16261 16266 16280
intro 16281
mp 16264 16265 16282
intro 16283
mp 16255 16256 16284
+ 571 5
= 16286 283
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 13701 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
mp 293 1712 1712
intro 16297
intro 16298
mp 295 1712 16299
intro 16300
dne 16301
+ 10963 5
= 16303 561
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
imp 13787 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
= 6 283
imp 16314 89
= 3803 561
imp 16316 89
all 16317
imp 16318 89
+ 571 168
= 16320 283
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
imp 16319 16325
imp 16326 89
spec 16311 6 1712
imp 1802 89
= 3808 5
imp 16330 89
all 16331
imp 16332 89
imp 16329 16333
imp 1756 16334
spec 210 6 1712
spec 16335 283 16336
mp 5847 16337 1712
mp 16315 16338 1712
mp 16319 1712 16339
+ 288 6
= 16341 168
spec 16322 1 1712
+ 568 168
= 16344 1
s 289
s 10955
= 16347 193
refl 16346
law 16349
subst 16348 289 17 1712 16350
addS 288 5
law 16352
subst 16345 16346 168 16351 16353
mp 16342 16343 16354
intro 16355
mp 16324 16340 16356
intro 16357
mp 16327 16328 16358
intro 16359
mp 16313 1712 16360
intro 16361
+ 571 0
= 16363 283
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 9523 16368
imp 16369 89
spec 16311 0 1712
spec 220 112 1712
mp 9523 1712 16372
* 283 193
+ 16374 0
= 16375 168
spec 16365 193 1712
+ 11374 0
= 16378 1
+ 288 283
= 11219 1
+ 64 1
+ 64 168
= 16382 16383
= 1 561
= 1 168
refl 6
law 16387
subst 16386 6 283 1712 16388
refl 283
law 16390
subst 16385 283 6 16389 16391
+ 58 6
refl 16393
law 16394
subst 16384 6 283 16392 16395
subst 16381 16341 168 16354 16396
mulS 283 1
law 16398
add0 16374
law 16400
subst 16379 16374 16380 16399 16401
subst 16379 16380 168 16397 16402
mp 16376 16377 16403
intro 16404
mp 16367 16373 16405
intro 16406
mp 16370 16371 16407
intro 16408
mp 16313 1712 16409
intro 16410
mp 16315 16362 16411
intro 16412
dne 16413
mp 16313 1712 16414
intro 16415
gen 16416
mp 292 16302 16417
intro 16418
dne 16419
intro 16420
mp 295 1712 11109
intro 16422
dne 16423
mp 287 16421 16424
mp 16296 1712 16425
intro 16426
gen 16427
mp 298 1712 16428
intro 16429
dne 16430
intro 16431
gen 16432
mp 16240 16285 16433
gen 16434
mp 301 16228 16435
intro 16436
= 8 283
imp 16438 89
all 16439
imp 16440 89
imp 16441 268
imp 229 16442
all 16443
imp 16444 272
imp 16445 89
imp 16446 89
imp 229 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 280 16452
all 16453
= 8 0
imp 16455 89
all 16456
imp 16457 89
imp 16458 268
imp 229 16459
all 16460
imp 16461 200
imp 16462 89
imp 16463 89
imp 229 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
ind 280
= 59 168
imp 16471 89
all 16472
imp 16473 89
imp 16458 16474
imp 229 16475
all 16476
imp 102 89
imp 16477 16478
imp 16479 89
imp 16480 89
imp 220 16481
imp 16482 89
spec 16467 193 1712
= 216 0
imp 16485 89
all 16486
imp 16487 89
spec 181 0 1712
spec 9528 1 9529
spec 9527 0 16490
mp 229 16491 1712
mp 16458 16492 1712
mp 16488 16489 16493
intro 16494
dne 16495
intro 16496
intro 16497
gen 16498
mp 16477 1712 16499
mp 102 16500 7876
intro 16501
mp 16480 16266 16502
intro 16503
mp 16483 16484 16504
intro 16505
mp 16469 16470 16506
= 8 561
imp 16508 89
all 16509
imp 16510 89
imp 16511 268
imp 229 16512
all 16513
imp 635 89
imp 16514 16515
imp 16516 89
imp 16517 89
imp 229 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
* 5 168
= 216 16524
imp 16525 89
all 16526
imp 16527 89
* 17 283
= 59 16529
imp 16530 89
all 16531
imp 16532 89
imp 16441 16533
imp 229 16534
all 16535
= 113 16524
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 16536 16541
imp 16542 89
imp 16543 89
imp 16528 16544
imp 16545 89
spec 16521 15804 1712
= 216 168
imp 16548 89
all 16549
imp 16550 89
spec 236 1 1712
spec 235 6 16552
mp 229 16553 1712
spec 220 5 1712
mp 16551 16554 16555
mp 16528 1712 16556
imp 16386 89
= 70 112
imp 16559 89
all 16560
imp 16561 89
= 70 148
imp 16563 89
all 16564
imp 16565 89
imp 16562 16566
spec 249 1 1712
spec 248 5 16568
spec 16567 168 16569
imp 363 416
imp 229 16571
spec 16572 1 1712
mp 229 16573 1712
spec 251 17 13905
spec 209 168 11471
mp 16441 16576 1712
mp 16558 16577 1712
mp 287 16575 16578
mp 264 16574 16579
mp 268 16570 16580
mp 16533 1712 16581
intro 16582
= 64 16524
spec 16531 5 1712
= 1977 16529
subst 1066 1 168 1712 2107
* 1 283
= 288 16588
spec 66 168 1712
spec 16589 5 16590
subst 16586 168 1 16587 16591
mp 16584 16585 16592
intro 16593
mp 16533 1712 16594
intro 16595
mp 16558 16583 16596
intro 16597
dne 16598
intro 16599
intro 16600
gen 16601
mp 16536 1712 16602
= 8 16524
imp 16604 89
all 16605
imp 16606 89
spec 6300 1 6301
spec 6455 15804 16608
mp 121 16609 1712
spec 259 1 1712
spec 258 6 16611
mp 16551 16612 16555
mp 16607 16610 16613
mp 16540 16603 16614
intro 16615
mp 16543 16557 16616
intro 16617
mp 16546 16547 16618
intro 16619
intro 16620
mp 121 1712 1712
intro 16622
intro 16623
mp 273 1712 16624
intro 16625
dne 16626
mp 121 16621 16627
intro 16628
mp 271 1712 1712
intro 16630
intro 16631
mp 273 1712 16632
intro 16633
dne 16634
mp 271 16629 16635
intro 16636
mp 274 1712 1712
intro 16638
intro 16639
mp 276 1712 16640
intro 16641
dne 16642
mp 274 16637 16643
intro 16644
mp 276 1712 10221
intro 16646
dne 16647
mp 229 16645 16648
intro 16649
mp 277 16650 1712
mp 16523 1712 16651
intro 16652
gen 16653
mp 279 1712 16654
intro 16655
dne 16656
intro 16657
gen 16658
mp 16454 16507 16659
gen 16660
mp 282 16437 16661
intro 16662
+ 2985 1
= 16664 69
imp 16665 89
all 16666
imp 16667 89
= 25 2985
imp 16669 89
all 16670
imp 16671 89
= 113 2428
imp 16673 89
all 16674
imp 16675 89
+ 2428 1
= 16677 5
imp 16678 89
all 16679
imp 16680 89
imp 16681 121
imp 16676 16682
spec 6456 2821 6457
spec 16683 59 16684
= 5 2821
spec 6461 2821 6462
= 1 2985
refl 2821
law 16689
subst 16688 2821 5 12113 16690
mp 16686 16687 16691
mp 16672 16685 16692
= 16677 148
imp 16694 89
all 16695
imp 16696 89
imp 229 16697
imp 2891 16698
= 147 731
imp 16700 89
all 16701
imp 16702 89
imp 108 16703
imp 2703 16704
all 16705
= 9187 148
imp 16707 89
all 16708
imp 16709 89
imp 108 16710
imp 9567 16711
all 16712
all 16713
spec 157 5 1712
spec 16714 5 16715
spec 16706 51 16716
spec 16699 1 16717
mp 1887 16718 1935
mp 229 16719 1712
mp 16668 16693 16720
intro 16721
gen 16722
gen 16723
mp 260 16663 16724
intro 16725
+ 1813 1
= 16727 1809
imp 16728 89
all 16729
imp 16730 89
= 12786 18
imp 16732 89
all 16733
imp 16734 89
imp 16735 6453
all 16736
spec 166 5 1712
spec 16737 1 16738
spec 164 51 16739
= 169 1809
imp 16741 89
all 16742
imp 16743 89
= 16727 168
imp 16745 89
all 16746
imp 16747 89
+ 2466 1
= 16749 283
imp 16750 89
all 16751
imp 16752 89
= 16749 5
imp 16754 89
all 16755
imp 16756 89
imp 1756 16757
imp 16753 16758
+ 12253 1
= 16760 17
imp 16761 89
all 16762
imp 16763 89
= 16760 5
imp 16765 89
all 16766
imp 16767 89
imp 108 16768
imp 16764 16769
all 16770
spec 125 1809 1712
spec 16771 6 16772
spec 16759 3414 16773
= 1809 6
imp 1815 16757
spec 110 1809 1712
spec 16776 6 16777
subst 16386 6 1806 1840 16388
subst 1815 1806 6 16779 1812
mp 16775 16778 16780
mp 16748 16774 16781
= 7 1809
imp 16783 89
all 16784
imp 16785 89
imp 186 1756
imp 9576 16787
spec 1769 193 1770
spec 16788 3414 16789
mp 173 16790 1712
= 193 3414
imp 7824 186
spec 110 193 1712
spec 16793 3414 16794
subst 7827 3414 216 7826 7838
subst 7824 216 3414 16796 7840
mp 16792 16795 16797
mp 16786 16791 16798
mp 16744 16782 16799
mp 16731 16740 16800
intro 16801
gen 16802
gen 16803
mp 253 16726 16804
intro 16805
= 2411 348
imp 16807 89
all 16808
imp 16809 89
* 112 64
= 16811 69
spec 16808 64 1712
* 127 12722
= 16814 1
* 238 5
* 731 17
= 16817 1977
refl 16816
law 16819
subst 16818 238 17 1712 16820
= 1 16817
spec 13415 1 13416
spec 12949 5 16823
subst 16822 16816 16811 16824 16820
subst 16815 16816 69 16821 16825
mp 16812 16813 16826
intro 16827
mp 16810 1712 16828
intro 16829
gen 16830
mp 241 1712 16831
intro 16832
dne 16833
intro 16834
gen 16835
gen 16836
gen 16837
mp 250 16806 16838
intro 16839
+ 3321 1
= 16841 69
imp 16842 89
all 16843
imp 16844 89
= 216 3321
imp 16846 89
all 16847
imp 16848 89
= 16841 5
imp 16850 89
all 16851
imp 16852 89
imp 16853 229
imp 16849 16854
spec 9528 3321 9529
spec 16855 59 16856
= 51 3321
imp 2033 229
spec 110 51 1712
spec 16859 3321 16860
= 1 3321
refl 3321
law 16863
subst 16862 3321 51 3387 16864
mp 16858 16861 16865
mp 16849 16857 16866
= 16841 148
imp 16868 89
all 16869
imp 16870 89
imp 229 16871
imp 493 16872
= 6430 731
imp 16874 89
all 16875
imp 16876 89
imp 108 16877
imp 359 16878
all 16879
spec 6553 5 6554
spec 16880 51 16881
spec 16873 1 16882
mp 225 16883 1712
mp 229 16884 1712
mp 16845 16867 16885
intro 16886
intro 16887
gen 16888
gen 16889
mp 237 16840 16890
intro 16891
spec 9532 1 9533
mp 97 16893 2189
gen 16894
mp 221 16892 16895
intro 16896
spec 1769 1 1770
spec 13678 5 16898
spec 4081 1 4082
mp 108 16900 1712
mp 187 16901 1712
mp 186 16899 16902
mp 204 16903 1712
mp 3437 3438 16904
intro 16905
dne 16906
intro 16907
intro 16908
gen 16909
gen 16910
mp 215 16897 16911
intro 16912
mp 192 16119 1712
spec 1275 1 1712
+ 561 5
= 16916 1
= 1 133
refl 135
law 16919
subst 16918 135 17 1712 16920
subst 769 17 135 16921 3160
= 16916 128
+ 51 2462
+ 112 193
+ 127 6
= 1 16926
= 16926 1
+ 112 216
+ 127 1806
= 16930 1
+ 51 113
+ 51 1894
= 16933 216
spec 2425 1 2426
refl 16932
law 16936
subst 16934 113 2462 16935 16937
+ 127 216
+ 51 128
= 16939 16940
spec 12486 51 12487
spec 16941 1 16942
subst 16931 16932 16924 16938 16943
= 16926 128
refl 16925
law 16946
subst 16945 193 216 7840 16947
subst 16928 16929 16924 16944 16948
subst 16927 16925 16924 16949 16947
+ 2421 1
+ 12230 5
= 16952 1
+ 12230 1
= 16954 16940
spec 14072 112 14073
spec 16955 1 16956
subst 16953 16932 16924 16938 16957
= 16916 13
refl 665
law 16960
subst 16959 283 2421 13081 16961
subst 16917 16951 16924 16958 16962
subst 16917 16924 16925 16950 16963
subst 16923 193 5 15366 16964
subst 16917 135 17 16922 16965
mp 13673 16915 16966
intro 16967
mp 1277 1712 16968
intro 16969
gen 16970
mp 196 16914 16971
intro 16972
dne 16973
mp 13676 1712 16974
intro 16975
= 112 113
= 1 2469
refl 1818
law 16979
subst 16978 1818 17 2473 16980
subst 16977 0 1 16124 16981
subst 5157 25 5 1712 16982
mp 37 1712 16983
intro 16984
dne 16985
mp 13676 1712 16986
intro 16987
mp 192 16976 16988
intro 16989
dne 16990
mp 13676 1712 16991
intro 16992
gen 16993
mp 107 1712 16994
intro 16995
dne 16996
intro 16997
intro 16998
gen 16999
gen 17000
mp 211 16913 17001
intro 17002
imp 186 89
= 8 168
imp 17005 89
all 17006
imp 17007 89
imp 17004 17008
all 17009
imp 206 17010
all 17011
imp 97 89
imp 17013 16458
all 17014
ind 206
mp 97 1712 2189
intro 17017
dne 17018
intro 17019
gen 17020
mp 17015 17016 17021
= 25 283
imp 17023 89
all 17024
imp 17025 89
spec 175 1 1712
spec 174 17 17027
imp 16515 363
spec 17029 1 1712
imp 635 9551
spec 175 17 1712
spec 17031 1 17032
mp 121 17033 1712
subst 1766 193 5 15366 17034
mp 13676 1712 17035
intro 17036
mp 272 17030 17037
mp 264 17028 17038
subst 16511 193 5 15366 17039
mp 17026 1712 17040
intro 17041
gen 17042
mp 196 16914 17043
intro 17044
dne 17045
mp 17008 1712 17046
intro 17047
spec 97 6 1712
subst 16441 0 1 16124 17049
mp 17008 1712 17050
intro 17051
mp 192 17048 17052
intro 17053
dne 17054
intro 17055
gen 17056
intro 17057
gen 17058
mp 17012 17022 17059
mp 207 17003 17060
intro 17061
= 193 0
imp 17063 89
= 6 193
imp 17065 89
all 17066
imp 17067 89
imp 17064 17068
imp 198 17069
all 17070
= 0 0
imp 17072 89
= 0 193
imp 17074 89
all 17075
imp 17076 89
imp 17073 17077
ind 198
mp 17072 1712 1929
intro 17080
dne 17081
intro 17082
mp 17078 17079 17083
= 193 193
spec 17066 1 1712
mp 17085 17086 7842
intro 17087
intro 17088
intro 17089
gen 17090
mp 17071 17084 17091
mp 199 17062 17092
intro 17093
mp 186 16899 1712
spec 109 5 2192
subst 2053 5 1 1712 2055
mp 1066 17096 17097
mp 204 17095 17098
mp 3437 3438 17099
intro 17100
intro 17101
gen 17102
gen 17103
mp 190 17094 17104
intro 17105
nz 1
law 17107
+ 5 193
= 17109 1816
+ 1 6
= 17111 3396
= 6 0
imp 17112 17113
+ 1 168
= 17115 13
= 168 5
imp 17116 17117
all 17118
spec 46 193 1712
spec 17119 0 17120
spec 17114 5 17121
+ 17 6
= 17123 1
= 1 1818
refl 1816
law 17126
subst 17125 1816 5 1822 17127
subst 14618 5 1816 17128 1712
+ 17 1806
= 17130 1
+ 17 216
= 17132 14627
spec 12329 51 12330
spec 17133 1 17134
subst 17131 13535 14615 14625 17135
= 17123 25
refl 17109
law 17138
subst 17137 193 216 7840 17139
subst 17124 13534 14615 17136 17140
subst 17124 14615 7 14637 17141
subst 17124 7 1816 17129 17142
mp 17110 17122 17143
mp 17063 17108 17144
mp 89 1712 17145
intro 17146
gen 17147
mp 179 1712 17148
intro 17149
dne 17150
intro 17151
gen 17152
mp 182 17106 17153
intro 17154
spec 9574 1 1712
= 5726 193
= 1 135
refl 25
law 17159
subst 17158 25 5 1712 17160
subst 2053 5 25 17161 2055
= 5726 1
+ 51 42
s 25
= 1 5727
= 5727 1
+ 42 51
+ 1157 51
= 17169 1
+ 1 2419
spec 13536 17 13538
+ 1 1813
+ 5 2466
= 17174 8
refl 17173
law 17176
subst 17175 1813 2419 2465 17177
spec 7545 51 7547
subst 17170 17173 17171 17178 17179
subst 17170 17171 17164 17172 17180
s 42
= 1 17169
+ 42 0
s 17184
+ 1157 0
s 17186
= 17187 193
add0 42
law 17189
refl 17185
law 17191
subst 17188 17184 42 17190 17192
addS 42 0
law 17194
subst 17170 17185 17182 17193 17195
refl 17168
law 17197
subst 17183 17168 17182 17196 17198
= 5727 193
spec 2463 1 2464
refl 17165
law 17202
subst 17200 25 42 17201 17203
subst 17167 17182 17168 17199 17204
subst 17167 17168 17164 17181 17205
subst 17166 17165 17164 17206 17203
+ 2421 5
= 17208 1
+ 51 135
= 17210 216
refl 14627
law 17212
subst 17211 25 42 17201 17213
= 16951 16932
spec 14072 17 14073
spec 17215 1 17216
subst 17209 14627 17164 17214 17217
= 5726 13
refl 169
law 17220
subst 17219 168 2419 2483 17221
subst 17163 14626 17164 17218 17222
subst 17163 17164 17165 17207 17223
subst 17157 25 5 17162 17224
mp 170 17156 17225
intro 17226
mp 9576 1712 17227
intro 17228
gen 17229
mp 107 1712 17230
intro 17231
dne 17232
intro 17233
gen 17234
gen 17235
mp 176 17155 17236
intro 17237
spec 130 1 1712
+ 113 5
= 17240 18
= 12786 113
= 1894 112
imp 17242 17243
= 9775 8
= 9774 5
imp 17245 17246
all 17247
spec 40 113 1712
spec 17248 17 17249
spec 17244 5 17250
+ 1894 17
= 17252 1
+ 1 1157
+ 133 5
= 1 17255
= 17255 1
+ 7453 5
= 17258 1
+ 5 2462
spec 32 112 12345
+ 17 1894
= 17262 25
refl 7532
law 17264
subst 17263 113 2462 16935 17265
+ 7453 1
+ 17 128
= 17267 17268
spec 11996 112 11997
spec 17269 1 17270
subst 17259 7532 17260 17266 17271
subst 17259 17260 17254 17261 17272
= 17255 13
spec 2425 5 2426
refl 159
law 17276
subst 17274 135 1157 17275 17277
subst 17257 7544 17254 17273 17278
subst 17256 159 17254 17279 17277
+ 2462 5
+ 7204 17
= 17282 1
+ 1 135
+ 5 133
= 17285 8
refl 17284
law 17287
subst 17286 135 1157 17275 17288
+ 7204 1
= 17290 7535
spec 22 112 7546
spec 17291 5 17292
subst 17283 17284 17254 17289 17293
= 17252 42
refl 17240
law 17296
subst 17295 113 2462 16935 17297
subst 17253 17281 17254 17294 17298
subst 17253 17254 159 17280 17299
subst 17253 159 18 1712 17300
mp 17241 17251 17301
mp 114 17239 17302
intro 17303
mp 132 1712 17304
intro 17305
gen 17306
mp 162 1712 17307
intro 17308
dne 17309
intro 17310
gen 17311
gen 17312
gen 17313
mp 167 17238 17314
intro 17315
* 364 112
+ 17317 1
= 17318 146
imp 17319 89
all 17320
imp 17321 89
* 512 127
+ 17323 1
= 17324 17317
imp 17325 89
all 17326
imp 17327 89
+ 3351 2411
+ 17317 17329
= 17330 146
spec 17326 17329 1712
+ 3580 64
+ 17323 17333
= 17334 1409
= 1 11884
refl 475
law 17337
subst 17336 475 127 1712 17338
subst 9199 127 475 17339 9695
* 11884 5
+ 3580 17341
+ 17323 17342
* 11884 1
= 17343 17344
= 1 1894
refl 113
law 17347
subst 17346 113 17 1712 17348
subst 769 17 113 17349 3160
= 17343 1
+ 3351 1557
+ 2335 17352
+ 64 17353
* 475 113
* 11884 1894
= 1 17356
= 17356 1
+ 5 364
* 17359 2462
+ 17 512
* 17361 7204
= 17362 1
+ 64 3351
+ 2335 1557
+ 17364 17365
+ 12722 3580
+ 1425 3468
+ 17367 17368
= 17369 1
+ 3351 17365
+ 64 17371
+ 3580 17368
+ 12722 17373
= 17374 12739
+ 3580 11967
+ 1425 14057
= 17376 17377
spec 15040 2335 15041
spec 17378 1557 17379
refl 17372
law 17381
subst 17375 17371 17353 17380 17382
+ 17367 1
+ 12722 14057
= 17384 17385
spec 12853 3351 12854
spec 17386 17365 17387
subst 17370 17372 17354 17383 17388
* 5 2462
* 364 2462
+ 17390 17391
* 17 7204
* 512 7204
+ 17393 17394
= 17395 1
+ 17364 17391
+ 17367 17394
= 17398 17384
= 17394 1
+ 2451 17317
+ 2720 17323
= 17402 1
+ 2335 17317
+ 1425 17323
= 17405 11967
spec 12557 112 12558
refl 17404
law 17408
subst 17406 17317 1557 17407 17409
+ 1 17323
= 17402 17411
refl 17401
law 17413
subst 17412 2451 2335 12559 17414
subst 17403 17404 17365 17410 17415
* 512 8
+ 2720 12556
= 17417 17418
* 519 8
+ 5957 15184
= 17420 17421
all 17422
spec 74 364 1712
spec 17423 1 17424
spec 17419 112 17425
subst 17400 17401 17365 17416 17426
refl 17397
law 17428
subst 17399 17391 17365 17427 17429
+ 1 17394
= 17395 17431
= 17393 1
+ 59 3351
+ 69 3580
= 17435 14882
refl 17434
law 17437
subst 17436 59 64 14117 17438
spec 12104 1 12105
spec 72 112 17440
subst 17433 17434 17364 17439 17441
refl 17392
law 17443
subst 17432 17390 17364 17442 17444
subst 17396 17397 17366 17430 17445
* 17361 1
+ 70 12556
= 17447 17448
* 135 1
+ 238 59
= 17450 17451
all 17452
spec 80 5 1712
spec 17453 364 17454
spec 17449 2462 17455
subst 17363 17392 17366 17446 17456
subst 17363 17366 17354 17389 17457
* 17359 113
* 17361 1894
= 17460 17447
refl 17459
law 17462
subst 17461 113 2462 16935 17463
* 1 1894
= 17356 17465
spec 12192 5 12193
refl 17355
law 17468
subst 17466 475 17359 17467 17469
subst 17358 17459 17360 17464 17470
subst 17358 17360 17354 17458 17471
subst 17357 17355 17354 17472 17469
+ 2335 3351
+ 64 17474
+ 1557 17475
+ 1425 3580
+ 12722 17477
+ 3468 17478
= 17479 1
+ 1557 17474
+ 64 17481
+ 3468 17477
+ 12722 17483
= 17484 12739
= 17483 1
+ 1557 3351
+ 2335 17487
+ 3468 3580
+ 1425 17489
= 17490 11967
+ 3468 1
+ 1 3468
= 17492 17493
spec 15 1557 1712
spec 17494 3351 17495
refl 17488
law 17497
subst 17491 17487 17352 17496 17498
+ 3468 11967
+ 1425 17492
= 17500 17501
+ 3503 8
+ 3503 1
+ 5 17504
= 17503 17505
all 17506
spec 34 1557 1712
spec 17507 2335 17508
spec 17502 3351 17509
subst 17486 17488 17353 17499 17510
refl 17482
law 17512
subst 17485 17481 17353 17511 17513
+ 3468 12739
+ 12722 17492
= 17515 17516
spec 17507 64 17508
spec 17517 17474 17518
subst 17480 17482 17354 17514 17519
* 475 1
+ 3351 17521
+ 1557 17522
+ 3468 17342
= 17524 17492
= 17342 1
+ 64 2335
+ 3351 17527
+ 12722 1425
+ 3580 17529
= 17530 1
+ 3351 2335
+ 64 17532
+ 3580 1425
+ 12722 17534
= 17535 12739
spec 14883 2335 14884
refl 17533
law 17538
subst 17536 17532 17474 17537 17539
+ 3580 12739
= 17541 17385
spec 15040 64 15041
spec 17542 2335 17543
subst 17531 17533 17475 17540 17544
= 17342 14057
= 17341 1
* 17359 1
* 17361 5
= 17549 1
+ 59 2451
+ 69 2720
= 17552 1
+ 64 2451
+ 12722 2720
= 17555 12739
refl 17554
law 17557
subst 17556 2451 2335 12559 17558
= 17552 12563
refl 17551
law 17561
subst 17560 59 64 14117 17562
subst 17553 17554 17527 17559 17563
spec 17449 1 17455
subst 17550 17551 17527 17564 17565
= 17341 64
refl 17521
law 17568
subst 17567 475 17359 17467 17569
subst 17547 17548 17527 17566 17570
refl 17522
law 17572
subst 17546 17521 17527 17571 17573
subst 17526 17528 17475 17545 17574
refl 17523
law 17576
subst 17525 17522 17475 17575 17577
+ 1 17342
= 17343 17579
+ 17317 17522
refl 17581
law 17582
subst 17580 17317 1557 17407 17583
subst 17351 17523 17476 17578 17584
subst 17351 17476 17354 17520 17585
subst 17351 17354 17355 17473 17586
subst 17345 113 17 17350 17587
subst 17335 475 127 17340 17588
mp 17331 17332 17589
intro 17590
mp 17328 1712 17591
intro 17592
gen 17593
mp 116 1712 17594
intro 17595
dne 17596
mp 17322 1712 17597
intro 17598
gen 17599
mp 131 1712 17600
intro 17601
dne 17602
intro 17603
intro 17604
gen 17605
gen 17606
gen 17607
gen 17608
mp 158 17316 17609
intro 17610
+ 5693 1
= 17612 133
imp 17613 89
all 17614
imp 17615 89
+ 5712 1
= 17617 5693
imp 17618 89
all 17619
imp 17620 89
+ 5693 8
= 17622 133
spec 17619 8 1712
+ 5712 18
= 17625 2462
+ 11884 1
= 17625 17627
= 17625 1
+ 112 364
+ 5 17630
+ 1 17631
+ 475 113
+ 11884 1894
= 1 17634
= 17634 1
+ 17359 2462
+ 17361 7204
= 17638 1
+ 1 17630
+ 5 17640
spec 32 17630 12345
+ 364 2462
+ 5 17643
+ 512 7204
+ 17 17645
= 17646 25
= 17645 1
+ 1 5693
+ 5 5712
= 17650 8
spec 12192 112 12193
refl 17649
law 17653
subst 17651 5693 17630 17652 17654
+ 512 8
+ 5 2625
= 17656 17657
+ 519 8
+ 5 2728
= 17659 17660
all 17661
spec 34 364 1712
spec 17662 1 17663
spec 17658 112 17664
subst 17648 17649 17640 17655 17665
refl 17644
law 17667
subst 17647 17643 17640 17666 17668
+ 17361 1
+ 17 2625
= 17670 17671
spec 11996 364 11997
spec 17672 2462 17673
subst 17639 17644 17641 17669 17674
subst 17639 17641 17632 17642 17675
+ 17359 113
+ 17361 1894
= 17678 17670
refl 17677
law 17680
subst 17679 113 2462 16935 17681
+ 1 1894
= 17634 17683
refl 17633
law 17685
subst 17684 475 17359 17467 17686
subst 17636 17677 17637 17682 17687
subst 17636 17637 17632 17676 17688
subst 17635 17633 17632 17689 17686
+ 17630 13
+ 127 512
+ 17692 12047
= 17693 1
+ 1 17359
+ 112 17695
+ 5 17361
+ 127 17697
= 17698 1
+ 112 17359
+ 1 17700
+ 127 17361
+ 5 17702
= 17703 8
+ 127 25
= 17705 17268
spec 12486 5 12487
spec 17706 364 17707
refl 17701
law 17709
subst 17704 17700 17631 17708 17710
spec 7536 17359 12494
subst 17699 17701 17632 17711 17712
+ 364 13
+ 112 17714
+ 512 12047
+ 127 17716
= 17717 128
= 17716 1
+ 1 475
+ 5 11884
= 17721 8
refl 17720
law 17723
subst 17722 475 17359 17467 17724
spec 17658 5 17664
subst 17719 17720 17695 17725 17726
refl 17715
law 17728
subst 17718 17714 17695 17727 17729
+ 17692 1
+ 127 2625
= 17731 17732
+ 475 1
= 17734 12483
all 17735
spec 23 112 1712
spec 17736 364 17737
spec 17733 13 17738
subst 17694 17715 17696 17730 17739
subst 17694 17696 17632 17713 17740
+ 17630 8
+ 17692 18
= 17743 17731
refl 17742
law 17745
subst 17744 8 13 12289 17746
+ 1 18
= 17625 17748
refl 17622
law 17750
subst 17749 5693 17630 17652 17751
subst 17629 17742 17691 17747 17752
subst 17629 17691 17632 17741 17753
subst 17629 17632 17633 17690 17754
subst 17628 113 17 17350 17755
subst 17626 475 127 17340 17756
mp 17623 17624 17757
intro 17758
mp 17621 1712 17759
intro 17760
gen 17761
mp 116 1712 17762
intro 17763
dne 17764
mp 17616 1712 17765
intro 17766
gen 17767
mp 131 1712 17768
intro 17769
dne 17770
intro 17771
intro 17772
gen 17773
gen 17774
gen 17775
gen 17776
mp 145 17611 17777
intro 17778
= 7534 17
spec 9565 8 1712
+ 364 18
= 17782 1
= 17782 13
= 1 9774
subst 17785 1894 112 1712 9896
subst 8796 112 1894 17786 8923
+ 1 7204
+ 9774 5
= 1 17789
= 17789 1
+ 10072 5
= 17792 1
+ 5 2409
spec 32 127 12345
+ 17 475
= 17796 25
spec 12254 1 12255
refl 7535
law 17799
subst 17797 128 2409 17798 17800
+ 10072 1
+ 17 2562
= 17802 17803
spec 11996 127 11997
spec 17804 1 17805
subst 17793 7535 17794 17801 17806
subst 17793 17794 17788 17795 17807
= 17789 13
spec 12254 5 12255
refl 12786
law 17811
subst 17809 1894 7204 17810 17812
subst 17791 17290 17788 17808 17813
subst 17790 12786 17788 17814 17812
+ 127 13
+ 364 12047
= 17817 1
+ 5 9774
= 17819 8
refl 17683
law 17821
subst 17820 1894 7204 17810 17822
all 17658
spec 34 127 1712
spec 17824 1 17825
spec 12485 5 17826
subst 17818 17683 17788 17823 17827
= 17782 2562
refl 7534
law 17830
subst 17829 8 13 12289 17831
subst 17783 17816 17788 17828 17832
subst 17783 17788 12786 17815 17833
subst 17784 1894 112 17787 17834
subst 17783 113 17 17350 17835
mp 17780 17781 17836
intro 17837
mp 9567 1712 17838
intro 17839
gen 17840
mp 116 1712 17841
intro 17842
dne 17843
mp 6453 1712 17844
intro 17845
gen 17846
mp 116 1712 17847
intro 17848
dne 17849
intro 17850
intro 17851
gen 17852
gen 17853
gen 17854
mp 126 17779 17855
intro 17856
= 1816 1
spec 106 0 1712
= 1818 1
subst 17860 5 1 1712 1822
mp 17858 17859 17861
intro 17862
intro 17863
gen 17864
gen 17865
mp 111 17857 17866
intro 17867
= 3414 193
spec 100 51 1712
subst 7828 216 193 7843 7826
mp 17869 17870 17871
intro 17872
gen 17873
mp 103 17868 17874
intro 17875
spec 95 1 1712
mp 3 17877 9273
intro 17878
gen 17879
mp 98 17876 17880
intro 17881
= 3396 1
spec 90 0 1712
mp 17883 17884 7729
intro 17885
gen 17886
mp 93 17882 17887
intro 17888
* 69 193
* 5 193
* 17 17891
= 17890 17892
imp 84 17893
all 17894
* 59 0
* 5 7078
= 17896 17897
ind 84
* 69 0
= 17900 1
= 2132 70
= 1 2170
mul0 1
law 17904
refl 7078
law 17906
subst 17903 7078 0 17905 17907
refl 2170
law 17909
subst 17902 0 7078 17908 17910
= 1 2132
subst 17912 2170 0 2180 17910
subst 1920 2170 17897 17911 17913
mul0 59
law 17915
subst 17901 0 17897 17914 17916
mp 17898 17899 17917
* 348 6
= 17919 1
+ 82 69
* 348 5
+ 17922 348
= 17923 1
+ 83 69
+ 15289 348
= 17926 1
+ 59 5
* 17 17928
+ 69 17
* 112 17930
= 17931 238
* 17 6
= 1 17933
mulS 5 1
law 17935
refl 17891
law 17937
subst 17934 17891 17928 17936 17938
refl 17929
law 17940
subst 17932 17928 17891 17939 17941
= 1 17931
* 112 783
+ 15289 238
= 17944 17945
spec 12917 59 12918
spec 17946 5 17947
subst 17943 17929 17925 17948 17941
subst 17927 17929 17892 17942 17949
= 17923 14420
refl 17921
law 17952
subst 17951 82 83 1712 17953
subst 17924 17925 17892 17950 17954
mulS 69 1
law 17956
subst 17920 17921 17892 17955 17957
intro 17958
gen 17959
mp 17895 17918 17960
gen 17961
gen 17962
mp 87 17889 17963
intro 17964
+ 112 17
* 17966 5
= 17967 1
* 1 18
* 5 17966
= 17970 1
+ 1977 64
+ 3351 12722
= 17973 1
+ 70 64
+ 148 12722
+ 148 1
= 17976 17977
spec 66 1 1712
spec 65 5 17979
refl 17975
law 17981
subst 17978 64 59 17980 17982
+ 1 12722
= 17973 17984
spec 65 17 17979
refl 17972
law 17987
subst 17985 1977 70 17986 17988
subst 17974 17975 77 17983 17989
* 5 113
+ 3351 59
= 17991 17992
spec 73 17 2840
spec 17993 5 17994
subst 17971 17972 77 17990 17995
* 17966 1
* 1 17966
= 17997 17998
spec 66 18 1712
spec 17999 1 18000
subst 17968 17969 77 17996 18001
gen 18002
gen 18003
gen 18004
mp 81 17965 18005
intro 18006
* 17 17109
* 17 193
+ 69 18009
= 18008 18010
imp 72 18011
all 18012
* 5 3396
+ 59 2170
= 18014 18015
ind 72
* 17 1816
= 18018 1
= 69 1
+ 59 0
+ 69 0
= 18022 783
refl 18021
law 18024
subst 18023 0 2170 17913 18025
= 1 18022
add0 59
law 18028
subst 18027 18021 59 18029 18025
subst 18020 18021 18015 18026 18030
= 18018 70
refl 18014
law 18033
subst 18032 3396 1 7729 18034
subst 18019 59 18015 18031 18035
mp 18016 18017 18036
* 112 17123
= 18038 1
* 17 9
s 18
* 112 18041
= 18042 1
+ 68 17
* 112 18
+ 18045 112
= 18046 1
+ 71 17
+ 348 148
+ 18049 112
= 18050 1
+ 70 17
+ 69 18052
+ 148 112
+ 348 18054
= 18055 757
* 112 6
= 1 18057
mulS 17 1
law 18059
refl 18009
law 18061
subst 18058 18009 18052 18060 18062
refl 18053
law 18064
subst 18056 18052 18009 18063 18065
+ 18049 1
+ 348 17977
= 18067 18068
+ 9329 1
+ 721 8
= 18070 18071
all 18072
spec 23 69 1712
spec 18073 70 18074
spec 18069 17 18075
subst 18051 18053 18010 18066 18076
= 18046 2462
refl 18044
law 18079
subst 18078 68 71 1712 18080
subst 18047 18048 18010 18077 18081
mulS 17 8
law 18083
subst 18043 18044 18010 18082 18084
= 18038 238
addS 5 1
law 18087
refl 18008
law 18089
subst 18086 17109 9 18088 18090
subst 18039 18040 18010 18085 18091
intro 18092
gen 18093
mp 18013 18037 18094
gen 18095
gen 18096
mp 75 18007 18097
intro 18098
= 17891 16144
imp 65 18100
all 18101
= 7078 48
ind 65
= 2170 1
= 1 9276
spec 49 1 1712
refl 48
law 18108
subst 18106 48 0 18107 18109
subst 18105 0 48 18110 17905
mp 18103 18104 18111
= 17933 1
= 17930 1
+ 64 5
* 6 17
= 1 18116
spec 62 1 1712
spec 61 5 18118
refl 16144
law 18120
subst 18117 16144 18115 18119 18121
= 17930 42
refl 17928
law 18124
subst 18123 59 64 1712 18125
subst 18114 18115 16144 18122 18126
subst 18113 17928 16144 18127 17936
intro 18128
gen 18129
mp 18102 18112 18130
gen 18131
mp 67 18099 18132
intro 18133
* 6 193
+ 17891 193
= 18135 18136
imp 61 18137
all 18138
+ 7078 0
= 16267 18140
ind 61
= 16271 1
+ 2170 0
= 1 18144
add0 7078
law 18146
refl 18140
law 18148
subst 18145 18140 7078 18147 18149
subst 1920 7078 18140 18150 17908
subst 18143 0 18140 18151 16275
mp 18141 18142 18152
* 168 6
= 18154 1
+ 9589 168
= 18156 1
+ 60 6
+ 69 5
+ 18159 168
= 18160 1
+ 60 5
s 18162
+ 18159 17
s 18164
= 18165 1
+ 17928 1
s 18167
+ 17930 5
s 18169
= 18170 1
+ 17928 193
+ 17930 6
= 18173 17111
refl 18172
law 18175
subst 18174 17928 17891 17939 18176
= 1 18173
addS 17928 1
law 18179
subst 18178 18172 18168 18180 18176
subst 18171 18172 18136 18177 18181
= 18165 193
+ 18159 1
+ 783 5
= 18184 18185
+ 445 1
+ 757 5
= 18187 18188
all 18189
spec 29 59 1712
spec 18190 1 18191
spec 18186 5 18192
refl 18163
law 18194
subst 18183 18162 18167 18193 18195
subst 18166 18168 18136 18182 18196
addS 60 5
law 18198
subst 18161 18163 18136 18197 18199
= 18156 17115
subst 18201 58 60 1712 16395
subst 18157 18158 18136 18200 18202
mulS 6 1
law 18204
subst 18155 16393 18136 18203 18205
intro 18206
gen 18207
mp 18139 18153 18208
gen 18209
mp 63 18134 18210
intro 18211
* 51 193
= 18213 193
imp 56 18214
all 18215
* 51 0
= 18217 0
ind 56
mul0 51
law 18220
mp 18218 18219 18221
* 51 6
= 18223 1
+ 55 51
+ 1042 51
= 18226 1
+ 55 0
s 18228
+ 1042 0
s 18230
= 18231 1
s 55
= 1291 193
refl 18233
law 18235
subst 18234 55 1 1712 18236
= 18231 193
add0 55
law 18239
refl 18229
law 18241
subst 18238 18228 55 18240 18242
subst 18232 18233 193 18237 18243
addS 55 0
law 18245
subst 18227 18229 193 18244 18246
mulS 51 1
law 18248
subst 18224 18225 193 18247 18249
intro 18250
gen 18251
mp 18216 18222 18252
mp 57 18212 18253
intro 18254
= 2821 1
+ 7078 1
+ 2170 5
= 18258 1
= 18258 13
refl 18257
law 18261
subst 18260 7078 0 17905 18262
subst 18259 2 1 9273 18263
mulS 1 0
law 18265
subst 18256 18257 1 18264 18266
gen 18267
mp 54 18255 18268
intro 18269
* 0 193
= 18271 0
imp 49 18272
all 18273
= 1074 0
ind 49
mp 18275 18276 7732
= 3193 1
+ 48 0
+ 9276 0
= 18280 1
add0 48
law 18282
subst 18281 48 0 1712 18283
mulS 0 1
law 18285
subst 18278 18279 0 18284 18286
intro 18287
gen 18288
mp 18274 18277 18289
mp 50 18270 18290
intro 18291
= 113 25
imp 18293 4969
= 128 8
imp 18295 9344
all 18296
spec 40 17 1712
spec 18297 5 18298
spec 18294 1 18299
= 135 1
spec 14 5 7825
subst 7468 13 8 18302 1712
subst 18301 42 8 18303 17201
mp 36 18300 18304
intro 18305
gen 18306
gen 18307
gen 18308
mp 47 18292 18309
intro 18310
+ 17 193
= 18312 17109
imp 18313 37
imp 38 18314
all 18315
= 1816 3396
imp 18317 104
ind 38
subst 17860 3396 1 7729 1712
subst 738 1816 1 18320 17128
intro 18321
mp 18318 18319 18322
= 17165 9
inj 25 8
law 18325
+ 112 6
= 18327 1
subst 18328 17109 9 18088 1712
= 1 18327
addS 17 1
law 18331
refl 18312
law 18333
subst 18330 18312 17165 18332 18334
subst 17167 18312 9 18329 18335
mp 18324 18326 18336
mp 36 1712 18337
intro 18338
intro 18339
gen 18340
mp 18316 18323 18341
gen 18342
gen 18343
mp 41 18311 18344
intro 18345
+ 112 18
= 18347 1
+ 17966 5
= 18349 1
+ 12047 1
+ 17 112
+ 18352 1
= 18353 12766
spec 11996 17 11997
spec 18354 1 18355
= 18349 13
spec 2463 5 2464
refl 19
law 18359
subst 18357 18 12047 18358 18360
subst 18350 18351 31 18356 18361
= 1 18349
+ 17966 1
= 18364 12765
spec 12788 5 12789
spec 18365 1 18366
subst 18363 19 20 18367 18360
subst 18348 19 31 18362 18368
gen 18369
gen 18370
gen 18371
mp 35 18346 18372
intro 18373
+ 17 13
+ 135 17
= 1 18376
spec 12788 1 12789
spec 11995 5 18378
refl 26
law 18380
subst 18377 26 18375 18379 18381
= 18347 113
refl 20
law 18384
subst 18383 8 13 12289 18385
subst 18348 18375 26 18382 18386
subst 18350 20 26 18387 18367
gen 18388
gen 18389
gen 18390
mp 30 18374 18391
intro 18392
+ 18 193
+ 17 17109
= 18394 18395
imp 21 18396
all 18397
+ 8 0
+ 5 3396
= 18399 18400
ind 21
+ 18 0
= 18403 1
= 18 25
= 1 1816
refl 3396
law 18407
subst 18406 3396 1 7729 18408
refl 8
law 18410
subst 18405 1 3396 18409 18411
add0 8
law 18413
subst 18404 8 18400 18412 18414
mp 18401 18402 18415
+ 17966 6
= 18417 1
s 19
s 18349
= 18420 1
s 20
s 18347
= 18423 1
+ 17 9
+ 112 18041
= 18426 113
= 1 17123
subst 18428 17109 9 18088 17139
refl 18425
law 18430
subst 18427 9 17109 18429 18431
= 1 18426
addS 17 8
law 18434
subst 18433 18425 18422 18435 18431
subst 18424 18425 18395 18432 18436
= 18420 193
refl 18419
law 18439
subst 18438 19 20 1712 18440
subst 18421 18422 18395 18437 18441
addS 18 1
law 18443
subst 18418 18419 18395 18442 18444
intro 18445
gen 18446
mp 18398 18416 18447
gen 18448
gen 18449
mp 24 18393 18450
intro 18451
= 17109 14610
imp 14 18453
all 18454
= 3396 2
ind 14
= 1 1797
refl 2
law 18459
subst 18458 2 1 9273 18460
subst 17858 1 2 18461 7729
mp 18456 18457 18462
= 18041 1
s 13
= 1 14613
spec 11 1 1712
spec 10 5 18467
subst 18466 14610 18465 18468 14643
= 18041 193
refl 9
law 18471
subst 18470 8 13 1712 18472
subst 18464 18465 14610 18469 18473
subst 17124 9 14610 18474 18088
intro 18475
gen 18476
mp 18455 18463 18477
gen 18478
mp 16 18452 18479
intro 18480
+ 6 193
s 17109
= 18482 18483
imp 10 18484
all 18485
+ 193 0
= 18487 7829
ind 10
+ 6 0
= 18490 1
subst 17065 1 3396 18409 7842
add0 193
law 18493
subst 18491 193 7829 18492 18494
mp 18488 18489 18495
+ 168 6
= 18497 1
s 7
s 14616
= 18500 1
s 9
s 18041
= 18503 193
refl 18502
law 18505
subst 18504 9 17109 18429 18506
= 18500 193
refl 18499
law 18509
subst 18508 7 9 1712 18510
subst 18501 18502 18483 18507 18511
addS 6 1
law 18513
subst 18498 18499 18483 18512 18514
intro 18515
gen 18516
mp 18486 18496 18517
gen 18518
mp 12 18481 18519
intro 18520
+ 0 193
= 18522 193
imp 3 18523
all 18524
+ 0 0
= 18526 0
ind 3
add0 0
law 18529
mp 18527 18528 18530
+ 0 6
= 18532 1
s 2
= 1798 193
refl 18534
law 18536
subst 18535 2 1 1712 18537
addS 0 1
law 18539
subst 18533 18534 193 18538 18540
intro 18541
gen 18542
mp 18525 18531 18543
mp 4 18521 18544"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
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
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((n5 = 0) → (n10 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((((n5 * n10) + n13) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((n5 = 0) → (n11 = n12)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n11) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = n7)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))) → False)) → False) → False)) → False))))) → (n3 = n2)))))))) → ((((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (n10 + n8)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 + n8))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n10) + n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (((Nat.succ (Nat.succ 0)) * n10) + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = ((Nat.succ (Nat.succ 0)) * n5)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 + (n5 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 + (n5 * n8)))) → False)) → False) → False)) → False))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((n8 + n9) = n6) → False)) → False)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (∃ n12 : Nat, ((((n5 = 0) → (n10 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) ∧ (((n5 * n10) + n13) = n12))))) ∧ ((((n5 = 0) → (n11 = n12)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n11) = n12))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12))))))))))))))) → (n6 = n7)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))))))))) → (n3 = n2)))))))) ∧ ((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (n10 + n8)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 + n8))))) ∧ ((∃ n11 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n10) + n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (((Nat.succ (Nat.succ 0)) * n10) + n9))))))))))))) → (n6 = ((Nat.succ (Nat.succ 0)) * n5)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 + (n5 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 + (n5 * n8)))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, ((n8 + n9) = n6))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))))))))) :=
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
