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
imp 525 10
imp 367 526
imp 527 10
imp 528 10
imp 363 529
imp 530 10
imp 531 10
imp 297 532
imp 533 10
imp 534 10
imp 81 535
imp 536 10"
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
imp 1220 89
imp 1077 1221
imp 1222 89
imp 1223 89
imp 1073 1224
imp 1225 89
imp 1226 89
imp 1009 1227
imp 1228 89
hyp
mp 716 1230 1230
mp 1009 1230 1230
mp 1073 1230 1230
mp 1077 1230 1230
mp 1220 1234 1230
intro 1235
mp 1223 1233 1236
intro 1237
mp 1226 1232 1238
intro 1239
mp 1229 1231 1240
intro 1241
intro 1242
imp 1156 1208
imp 1141 1244
all 1245
all 1246
imp 363 1247
all 1248
= 665 832
imp 1250 89
all 1251
imp 1252 89
+ 837 112
= 690 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1253 1259
imp 1260 89
* 1176 17
= 1 1262
imp 860 1263
imp 1261 1264
* 563 690
s 1266
= 169 1267
imp 1268 89
all 1269
imp 1270 89
* 1 1267
+ 1272 17
= 888 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1271 1278
imp 1279 89
* 563 512
s 1281
= 7 1282
imp 1283 89
all 1284
imp 1285 89
* 1 1282
+ 1287 5
= 519 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1286 1293
imp 1294 89
imp 1295 1208
imp 1280 1296
all 1297
= 113 112
imp 1299 89
all 1300
imp 1301 89
spec 1248 17 1230
spec 92 17 1230
mp 1302 1303 1304
spec 1298 5 1305
spec 1265 1 1306
mp 1122 1307 1230
mp 624 1308 1230
intro 1309
s 283
* 1311 888
s 1312
= 169 1313
imp 1314 89
all 1315
imp 1316 89
* 1 1313
+ 1318 17
= 865 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1317 1324
imp 1325 89
* 1311 519
s 1327
= 7 1328
imp 1329 89
all 1330
imp 1331 89
* 1 1328
+ 1333 5
= 690 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1332 1339
imp 1340 89
imp 1341 1208
imp 1326 1342
all 1343
all 1344
imp 756 1345
imp 1248 1346
all 1347
= 2 112
imp 1349 89
all 1350
imp 1351 89
* 51 690
s 1353
= 169 1354
imp 1355 89
all 1356
imp 1357 89
* 1 1354
+ 1359 17
= 888 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1358 1365
imp 1366 89
= 7 1079
imp 1368 89
all 1369
imp 1370 89
+ 1084 5
= 519 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1371 1377
imp 1378 89
imp 1379 1208
imp 1367 1380
all 1381
all 1382
imp 1352 1383
ind 1248
= 7 802
imp 1386 89
all 1387
imp 1388 89
+ 807 5
= 690 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1389 1395
imp 1396 89
= 0 1
imp 1397 1398
imp 815 1399
= 7 1354
imp 1401 89
all 1402
imp 1403 89
+ 1359 5
= 888 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1404 1410
imp 1411 89
imp 1412 104
imp 1367 1413
all 1414
= 7 1128
imp 1416 89
all 1417
imp 1418 89
+ 1133 5
= 865 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1419 1425
imp 1426 89
imp 1427 104
imp 1141 1428
all 1429
all 1430
= 872 462
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 460 1436
imp 1437 89
= 872 617
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 616 1443
imp 1444 89
imp 1445 104
imp 1438 1446
all 1447
all 1448
all 1449
spec 630 512 1230
spec 1450 364 1451
spec 1431 0 1452
spec 1415 0 1453
spec 1400 1 1454
mp 1092 1455 1230
mp 1379 1456 1230
* 1176 1
= 0 1458
= 216 1354
imp 1460 89
all 1461
imp 1462 89
+ 1359 0
= 888 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1463 1469
imp 1470 89
* 51 888
s 1472
= 216 1473
imp 1474 89
all 1475
imp 1476 89
* 1 1473
+ 1478 0
= 865 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1477 1484
imp 1485 89
= 7 1473
imp 1487 89
all 1488
imp 1489 89
+ 1478 5
= 865 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1490 1496
imp 1497 89
imp 1498 1398
imp 1486 1499
* 51 865
s 1501
= 169 1502
imp 1503 89
all 1504
imp 1505 89
* 1 1502
+ 1507 17
= 872 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1506 1513
imp 1514 89
= 7 1502
imp 1516 89
all 1517
imp 1518 89
+ 1507 5
= 872 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1519 1525
imp 1526 89
imp 1527 104
imp 1515 1528
all 1529
* 283 872
s 1531
= 169 1532
imp 1533 89
all 1534
imp 1535 89
* 1 1532
+ 1537 17
= 944 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
= 7 1532
imp 1546 89
all 1547
imp 1548 89
+ 1537 5
= 944 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 1557 104
imp 1545 1558
all 1559
all 1560
= 951 462
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 460 1566
imp 1567 89
= 951 617
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 616 1573
imp 1574 89
imp 1575 104
imp 1568 1576
all 1577
all 1578
all 1579
spec 630 690 1230
spec 1580 519 1581
spec 1561 0 1582
spec 1530 0 1583
spec 1500 5 1584
mp 1471 1585 1230
mp 1367 1586 1230
* 1176 0
= 1 1588
= 1588 1
+ 51 51
* 1591 0
mul0 1591
law 1593
* 1 0
= 1588 1595
= 1 1591
= 1591 1
+ 51 0
s 1599
= 1600 193
add0 51
law 1602
refl 1600
law 1604
subst 1601 1599 51 1603 1605
addS 51 0
law 1607
subst 1598 1600 1176 1606 1608
refl 1591
law 1610
subst 1597 1591 1176 1609 1611
refl 1588
law 1613
subst 1596 1176 1591 1612 1614
subst 1590 1592 0 1594 1615
subst 1589 1588 0 1616 1614
subst 1459 0 5 1587 1617
subst 1263 0 1 1457 1618
intro 1619
intro 1620
gen 1621
gen 1622
intro 1623
mp 1384 1385 1624
* 561 865
s 1626
= 7 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 5
= 872 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
imp 1640 89
all 1641
* 168 872
s 1643
= 7 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 5
= 944 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
= 951 318
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 307 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
all 1670
spec 335 888 1230
spec 1671 690 1672
spec 1660 17 1673
= 5 1262
* 563 888
s 1676
= 7 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 5
= 865 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
imp 1690 89
all 1691
* 168 865
s 1693
= 7 1694
imp 1695 89
all 1696
imp 1697 89
* 1 1694
+ 1699 5
= 872 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1698 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
= 944 318
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 307 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
all 1720
spec 335 690 1230
spec 1721 519 1722
spec 1710 112 1723
* 1176 112
= 17 1725
s 512
s 1727
* 1728 944
s 1729
= 1159 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 1157
= 951 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
* 1728 865
s 1744
= 1180 1745
imp 1746 89
all 1747
imp 1748 89
* 1 1745
+ 1750 1178
= 872 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1749 1756
imp 1757 89
imp 1758 89
imp 1743 1759
imp 1760 89
imp 1761 89
all 1762
* 563 872
s 1764
= 169 1765
imp 1766 89
all 1767
imp 1768 89
* 1 1765
+ 1770 17
= 944 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1769 1776
imp 1777 89
+ 563 1
= 1779 690
imp 1780 89
all 1781
imp 1782 89
+ 1727 1
= 1784 888
imp 1785 89
all 1786
imp 1787 89
* 1727 944
s 1789
= 665 1790
imp 1791 89
all 1792
imp 1793 89
* 1 1790
+ 1795 112
= 951 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1794 1801
imp 1802 89
* 1727 865
s 1804
= 7 1805
imp 1806 89
all 1807
imp 1808 89
* 1 1805
+ 1810 5
= 872 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
+ 5 127
s 1819
+ 1820 1
s 519
s 1822
* 1823 951
s 1824
= 1821 1825
imp 1826 89
all 1827
imp 1828 89
v n14
* 1 1825
+ 1831 1819
= 1830 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1829 1837
imp 1838 89
* 1823 872
s 1840
= 1180 1841
imp 1842 89
all 1843
imp 1844 89
* 1 1841
+ 1846 1178
= 944 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1845 1852
imp 1853 89
imp 1854 89
imp 1839 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1818 1860
imp 1803 1861
imp 1788 1862
+ 1822 1
= 1864 865
imp 1865 89
all 1866
imp 1867 89
* 1822 951
s 1869
= 169 1870
imp 1871 89
all 1872
imp 1873 89
* 1 1870
+ 1875 17
= 1830 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1874 1881
imp 1882 89
* 1822 872
s 1884
= 7 1885
imp 1886 89
all 1887
imp 1888 89
* 1 1885
+ 1890 5
= 944 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1889 1896
imp 1897 89
s 690
s 1899
* 1900 1830
s 1901
= 1159 1902
imp 1903 89
all 1904
imp 1905 89
v n15
* 1 1902
+ 1908 1157
= 1907 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1906 1914
imp 1915 89
* 1900 944
s 1917
= 1180 1918
imp 1919 89
all 1920
imp 1921 89
* 1 1918
+ 1923 1178
= 951 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1922 1929
imp 1930 89
imp 1931 89
imp 1916 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1898 1937
imp 1883 1938
imp 1868 1939
all 1940
= 665 872
imp 1942 89
all 1943
imp 1944 89
* 283 1830
s 1946
= 169 1947
imp 1948 89
all 1949
imp 1950 89
* 1 1947
+ 1952 17
= 1907 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1951 1958
imp 1959 89
* 283 944
s 1961
= 7 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 5
= 951 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
* 1160 1907
s 1976
= 1159 1977
imp 1978 89
all 1979
imp 1980 89
v n16
* 1 1977
+ 1983 1157
= 1982 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1981 1989
imp 1990 89
* 1160 951
s 1992
= 1180 1993
imp 1994 89
all 1995
imp 1996 89
* 1 1993
+ 1998 1178
= 1830 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1997 2004
imp 2005 89
imp 2006 89
imp 1991 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 1975 2012
imp 1960 2013
imp 1945 2014
all 2015
all 2016
spec 2017 127 1230
spec 1941 5 2018
spec 1863 1 2019
mp 1783 2020 1230
mp 1778 2021 1230
mp 1690 2022 1230
* 1176 127
= 112 2024
* 1176 364
= 1 2026
+ 1458 5
= 562 1745
imp 2029 89
all 2030
imp 2031 89
+ 1750 127
= 872 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2032 2038
imp 2039 89
+ 1262 112
s 2041
+ 2042 1
= 2043 1841
imp 2044 89
all 2045
imp 2046 89
+ 1846 2041
= 944 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2047 2053
imp 2054 89
= 7 1841
imp 2056 89
all 2057
imp 2058 89
+ 1846 5
= 944 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2059 2065
imp 2066 89
= 1178 1
imp 2067 2068
imp 2055 2069
= 169 1918
imp 2071 89
all 2072
imp 2073 89
+ 1923 17
= 951 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
= 7 1918
imp 2083 89
all 2084
imp 2085 89
+ 1923 5
= 951 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2086 2092
imp 2093 89
imp 2094 104
imp 2082 2095
all 2096
* 283 951
s 2098
= 169 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 17
= 1830 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
= 7 2099
imp 2113 89
all 2114
imp 2115 89
+ 2104 5
= 1830 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2116 2122
imp 2123 89
imp 2124 104
imp 2112 2125
all 2126
all 2127
= 1907 462
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 460 2133
imp 2134 89
= 1907 617
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 616 2140
imp 2141 89
imp 2142 104
imp 2135 2143
all 2144
all 2145
all 2146
spec 630 865 1230
spec 2147 888 2148
spec 2128 563 2149
spec 2097 2028 2150
spec 2070 112 2151
mp 1758 2152 1230
mp 2040 2153 1230
= 1178 1458
= 1779 1730
imp 2156 89
all 2157
imp 2158 89
+ 1735 364
= 951 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2159 2165
imp 2166 89
+ 17 127
s 2168
+ 2169 1
= 2170 1825
imp 2171 89
all 2172
imp 2173 89
+ 1831 2168
= 1830 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2174 2180
imp 2181 89
= 7 1825
imp 2183 89
all 2184
imp 2185 89
+ 1831 5
= 1830 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2186 2192
imp 2193 89
= 1157 1
imp 2194 2195
imp 2182 2196
= 169 1902
imp 2198 89
all 2199
imp 2200 89
+ 1908 17
= 1907 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2201 2207
imp 2208 89
= 7 1902
imp 2210 89
all 2211
imp 2212 89
+ 1908 5
= 1907 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2213 2219
imp 2220 89
imp 2221 104
imp 2209 2222
all 2223
* 283 1907
s 2225
= 169 2226
imp 2227 89
all 2228
imp 2229 89
* 1 2226
+ 2231 17
= 1982 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2230 2237
imp 2238 89
= 7 2226
imp 2240 89
all 2241
imp 2242 89
+ 2231 5
= 1982 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
imp 2251 104
imp 2239 2252
all 2253
all 2254
v n17
= 2256 462
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 460 2261
imp 2262 89
= 2256 617
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 616 2268
imp 2269 89
imp 2270 104
imp 2263 2271
all 2272
all 2273
all 2274
spec 630 944 1230
spec 2275 872 2276
spec 2255 563 2277
spec 2224 42 2278
spec 2197 127 2279
mp 1743 2280 1230
mp 2167 2281 1230
+ 1177 1
* 1176 1157
= 2283 2284
= 1 17
= 169 1805
imp 2287 89
all 2288
imp 2289 89
+ 1810 17
= 872 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
= 562 1870
imp 2299 89
all 2300
imp 2301 89
+ 1875 127
= 1830 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2302 2308
imp 2309 89
= 1 1725
imp 1898 2311
imp 2310 2312
* 1899 1830
s 2314
= 169 2315
imp 2316 89
all 2317
imp 2318 89
* 1 2315
+ 2320 17
= 1907 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2319 2326
imp 2327 89
* 1899 944
s 2329
= 7 2330
imp 2331 89
all 2332
imp 2333 89
* 1 2330
+ 2335 5
= 951 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2334 2341
imp 2342 89
imp 2343 1208
imp 2328 2344
all 2345
+ 512 1
= 2347 888
imp 2348 89
all 2349
imp 2350 89
= 2347 1727
imp 2352 89
all 2353
imp 2354 89
+ 519 1
= 2356 1822
imp 2357 89
all 2358
imp 2359 89
= 1864 5
imp 2361 89
all 2362
imp 2363 89
= 2356 5
imp 2365 89
all 2366
imp 2367 89
imp 2364 2368
imp 2360 2369
+ 690 1
= 2371 17
imp 2372 89
all 2373
imp 2374 89
= 2371 5
imp 2376 89
all 2377
imp 2378 89
imp 108 2379
imp 2375 2380
all 2381
spec 125 364 1230
spec 2382 563 2383
spec 2370 690 2384
spec 102 364 1230
mp 2355 2385 2386
mp 1788 2387 1230
mp 2351 1230 2388
spec 2346 17 2389
spec 2313 5 2390
mp 1803 2391 1230
mp 2298 2392 1230
refl 5
law 2394
subst 2286 5 1262 2393 2395
+ 1177 1725
= 2397 1
+ 17 17
+ 1 2399
+ 1 2400
* 1176 42
= 1 2284
= 2284 1
* 1591 42
* 1591 1157
= 2406 1
+ 42 42
+ 1157 1157
= 2409 1
+ 17 42
+ 1 2411
+ 112 1157
+ 5 2413
= 2414 8
+ 112 8
+ 5 113
= 2416 2417
+ 127 8
+ 5 128
= 2419 2420
all 2421
spec 34 17 1230
spec 2422 1 2423
spec 2418 17 2424
refl 2412
law 2426
subst 2415 2411 2400 2425 2427
+ 1157 1
= 2429 2417
spec 23 1 1230
spec 22 17 2431
spec 2430 42 2432
subst 2410 2412 2401 2428 2433
* 51 42
+ 2435 2435
* 51 1157
+ 2437 2437
= 2438 1
+ 42 2435
+ 1157 2437
= 2441 2429
= 2437 1
* 51 17
+ 55 2444
+ 1042 1010
= 2446 1
+ 1 2444
+ 5 1010
= 2449 8
spec 56 17 1230
refl 2448
law 2452
subst 2450 2444 17 2451 2453
+ 1 1010
= 2446 2455
spec 56 1 1230
refl 2445
law 2458
subst 2456 55 1 2457 2459
subst 2447 2448 42 2454 2460
* 51 8
+ 1042 55
= 2462 2463
all 2464
spec 74 51 1230
spec 2465 1 2466
spec 2464 17 2467
subst 2443 2445 42 2461 2468
refl 2440
law 2470
subst 2442 2435 42 2469 2471
+ 1 2437
= 2438 2473
refl 2436
law 2475
subst 2474 2435 42 2469 2476
subst 2439 2440 2408 2472 2477
* 1591 1
+ 55 55
= 2479 2480
+ 51 5
* 2482 1
+ 55 59
= 2483 2484
all 2485
spec 80 51 1230
spec 2486 51 2487
spec 2481 42 2488
subst 2407 2436 2408 2478 2489
subst 2407 2408 2401 2434 2490
* 1 1157
= 2284 2492
refl 2402
law 2494
subst 2493 1176 1591 1612 2495
subst 2404 2405 2401 2491 2496
subst 2403 2402 2401 2497 2495
+ 1 1
+ 2499 2399
+ 5 5
+ 2501 1
+ 5 8
= 2502 2503
spec 22 1 2431
spec 2504 2399 2505
+ 2499 1262
+ 2501 1725
= 2508 2502
= 1725 1
* 1591 17
* 1591 112
= 2512 1
+ 2444 2444
+ 1010 1010
= 2515 1
+ 17 2444
+ 112 1010
= 2518 113
refl 2517
law 2520
subst 2519 2444 17 2451 2521
= 2515 2455
refl 2514
law 2524
subst 2523 2444 17 2451 2525
subst 2516 2517 2399 2522 2526
spec 2481 17 2488
subst 2513 2514 2399 2527 2528
* 1 112
= 1725 2530
refl 1262
law 2532
subst 2531 1176 1591 1612 2533
subst 2510 2511 2399 2529 2534
refl 2507
law 2536
subst 2509 1262 2399 2535 2537
+ 1 1725
= 2397 2539
= 1177 1
* 1591 5
= 2542 1
+ 1042 1042
= 2544 1
+ 1 55
+ 5 1042
= 2547 8
refl 2546
law 2549
subst 2548 55 1 2457 2550
+ 1 1042
= 2544 2552
refl 2480
law 2554
subst 2553 55 1 2457 2555
subst 2545 2546 2499 2551 2556
spec 2481 1 2488
subst 2543 2480 2499 2557 2558
= 1177 64
refl 1458
law 2561
subst 2560 1176 1591 1612 2562
subst 2541 2479 2499 2559 2563
+ 1458 1262
refl 2565
law 2566
subst 2540 1458 2499 2564 2567
subst 2398 2507 2500 2538 2568
subst 2398 2500 2401 2506 2569
subst 2398 2401 2402 2498 2570
subst 2285 1262 5 2396 2571
subst 2155 42 127 2282 2572
subst 2027 2028 112 2154 2573
intro 2574
mp 1758 1230 1230
intro 2576
intro 2577
mp 1760 1230 2578
intro 2579
dne 2580
mp 1758 2575 2581
intro 2582
mp 1743 1230 1230
intro 2584
intro 2585
mp 1760 1230 2586
intro 2587
dne 2588
mp 1743 2583 2589
intro 2590
mp 1761 2591 1230
mp 2025 1230 2592
intro 2593
gen 2594
mp 1763 2023 2595
intro 2596
dne 2597
mp 1726 1230 2598
intro 2599
gen 2600
mp 1692 1724 2601
intro 2602
dne 2603
mp 1675 1230 2604
intro 2605
gen 2606
mp 1642 1674 2607
intro 2608
dne 2609
intro 2610
intro 2611
gen 2612
gen 2613
intro 2614
intro 2615
gen 2616
mp 1348 1625 2617
mp 1249 1310 2618
intro 2619
intro 2620
intro 2621
intro 2622
intro 2623
gen 2624
gen 2625
gen 2626
gen 2627
gen 2628
gen 2629
gen 2630
mp 1220 1243 2631
intro 2632
+ 5 1074
= 2634 1
+ 1 0
add0 1
law 2637
= 2634 8
mul0 0
law 2640
refl 1075
law 2642
subst 2639 1074 0 2641 2643
subst 2635 2636 1 2638 2644
gen 2645
mp 1077 2633 2646
intro 2647
= 7 425
imp 2649 89
all 2650
imp 2651 89
* 1 425
+ 2653 5
= 364 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2652 2659
imp 2660 89
imp 264 2661
all 2662
= 169 303
imp 2664 89
all 2665
imp 2666 89
+ 317 17
= 127 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2667 2673
imp 2674 89
= 169 847
imp 2676 89
all 2677
imp 2678 89
+ 852 17
= 512 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2679 2685
imp 2686 89
imp 860 104
imp 2687 2688
all 2689
= 7 1109
imp 2691 89
all 2692
imp 2693 89
+ 1114 5
= 519 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2694 2700
imp 2701 89
imp 2702 104
imp 1122 2703
all 2704
all 2705
= 690 462
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 460 2711
imp 2712 89
= 690 617
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 616 2718
imp 2719 89
imp 2720 104
imp 2713 2721
all 2722
all 2723
all 2724
spec 630 112 1230
spec 2725 17 2726
spec 2706 5 2727
spec 2690 1 2728
spec 626 5 2729
mp 325 2730 1230
= 25 17
imp 2732 89
all 2733
imp 2734 89
spec 2662 5 1230
spec 92 5 1230
mp 2735 2736 2737
mp 2675 2731 2738
intro 2739
s 6
+ 2741 1
* 2741 127
s 2743
= 2742 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 6
= 364 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
imp 423 2757
imp 2662 2758
all 2759
= 2 17
imp 2761 89
all 2762
imp 2763 89
imp 2764 1024
ind 2662
intro 1230
mp 2765 2766 2767
= 7 1048
imp 2769 89
all 2770
imp 2771 89
+ 1053 5
= 512 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2772 2778
imp 2779 89
+ 51 55
= 1043 1
= 1 6
= 6 1
+ 1 51
spec 15 1 1230
spec 14 51 2786
+ 5 51
= 1 2788
= 2788 1
s 2636
+ 5 0
s 2792
= 2793 193
refl 2791
law 2795
subst 2794 2636 1 2638 2796
addS 1 0
law 2798
subst 2790 2791 193 2797 2799
refl 2785
law 2801
subst 2789 2785 193 2800 2802
subst 2784 2785 216 2787 2803
refl 193
law 2805
subst 2783 193 216 2804 2806
= 1043 216
refl 2781
law 2809
subst 2808 55 1 2457 2810
subst 2782 216 193 2807 2811
* 1046 512
s 2813
= 1045 2814
imp 2815 89
all 2816
imp 2817 89
* 1 2814
+ 2819 1043
= 519 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2818 2825
imp 2826 89
imp 528 2827
imp 511 2828
all 2829
spec 2830 1 1230
spec 1063 1 2831
mp 423 2832 1230
= 25 168
imp 2834 89
all 2835
imp 2836 89
imp 186 108
imp 2837 2838
spec 125 1 1230
spec 124 193 2840
spec 2839 17 2841
spec 102 1 1230
mp 102 2842 2843
mp 423 2844 1230
mp 264 1230 2845
mp 2661 2833 2846
subst 2780 2781 193 2812 2847
intro 2848
intro 2849
gen 2850
mp 2760 2768 2851
mp 2663 2740 2852
intro 2853
intro 2854
intro 2855
gen 2856
gen 2857
gen 2858
gen 2859
mp 1073 2648 2860
intro 2861
= 8 364
imp 2863 89
all 2864
imp 2865 89
imp 897 104
imp 881 2867
all 2868
all 2869
imp 2866 2870
all 2871
= 665 1267
imp 2873 89
all 2874
imp 2875 89
+ 1272 112
= 888 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 1295 738
imp 2884 2885
* 1727 888
s 2887
= 169 2888
imp 2889 89
all 2890
imp 2891 89
* 1 2888
+ 2893 17
= 865 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2892 2899
imp 2900 89
* 1727 519
s 2902
= 7 2903
imp 2904 89
all 2905
imp 2906 89
* 1 2903
+ 2908 5
= 690 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2907 2914
imp 2915 89
imp 2916 104
imp 2901 2917
all 2918
= 128 127
imp 2920 89
all 2921
imp 2922 89
spec 2871 112 1230
spec 92 112 1230
mp 2923 2924 2925
spec 2919 5 2926
spec 2886 1 2927
mp 845 2928 1230
mp 860 2929 1230
intro 2930
* 1311 865
s 2932
= 169 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 17
= 872 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
* 1311 690
s 2947
= 7 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 5
= 888 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
imp 2961 104
imp 2946 2962
all 2963
all 2964
imp 730 2965
imp 2871 2966
all 2967
= 2 127
imp 2969 89
all 2970
imp 2971 89
= 169 1473
imp 2973 89
all 2974
imp 2975 89
+ 1478 17
= 865 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2976 2982
imp 2983 89
imp 1397 104
imp 2984 2985
all 2986
all 2987
imp 2972 2988
ind 2871
imp 1498 104
imp 2984 2991
all 2992
= 7 867
imp 2994 89
all 2995
imp 2996 89
+ 873 5
= 872 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
imp 3005 104
imp 881 3006
all 3007
all 3008
= 944 462
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 460 3014
imp 3015 89
= 944 617
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 616 3021
imp 3022 89
imp 3023 104
imp 3016 3024
all 3025
all 3026
all 3027
spec 630 519 1230
spec 3028 512 3029
spec 3009 0 3030
spec 2993 1 3031
spec 1414 0 3032
mp 1397 3033 1230
mp 815 3034 1230
refl 1
law 3036
subst 1066 1 0 3035 3037
= 665 1502
imp 3039 89
all 3040
imp 3041 89
+ 1507 112
= 872 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 1527 738
imp 3050 3051
* 51 872
s 3053
= 169 3054
imp 3055 89
all 3056
imp 3057 89
* 1 3054
+ 3059 17
= 944 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3058 3065
imp 3066 89
= 7 3054
imp 3068 89
all 3069
imp 3070 89
+ 3059 5
= 944 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3071 3077
imp 3078 89
imp 3079 104
imp 3067 3080
all 3081
= 169 1962
imp 3083 89
all 3084
imp 3085 89
+ 1967 17
= 951 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 1975 104
imp 3094 3095
all 3096
all 3097
= 1830 462
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 460 3103
imp 3104 89
= 1830 617
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 616 3110
imp 3111 89
imp 3112 104
imp 3105 3113
all 3114
all 3115
all 3116
spec 630 888 1230
spec 3117 690 3118
spec 3098 0 3119
spec 3082 5 3120
spec 3052 0 3121
mp 2984 3122 1230
mp 1486 3123 1230
subst 738 0 1 3038 3124
intro 3125
intro 3126
gen 3127
gen 3128
intro 3129
mp 2989 2990 3130
* 561 872
s 3132
= 7 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 5
= 944 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
imp 3146 89
all 3147
* 168 944
s 3149
= 7 3150
imp 3151 89
all 3152
imp 3153 89
* 1 3150
+ 3155 5
= 951 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3154 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
= 1830 318
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 307 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
all 3176
spec 335 865 1230
spec 3177 888 3178
spec 3166 17 3179
* 563 865
s 3181
= 7 3182
imp 3183 89
all 3184
imp 3185 89
* 1 3182
+ 3187 5
= 872 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3186 3193
imp 3194 89
imp 3195 89
all 3196
spec 1660 112 1673
= 112 17
= 888 0
imp 3200 750
= 216 865
imp 3202 89
all 3203
imp 3204 89
= 7 872
imp 3206 89
all 3207
imp 3208 89
* 865 112
+ 3210 1
= 3211 5
imp 3212 89
imp 3209 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3205 3218
imp 3219 89
imp 3201 3220
imp 3221 89
imp 3200 104
= 169 865
imp 3224 89
all 3225
imp 3226 89
* 865 1
+ 3228 17
= 3229 5
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
imp 3205 3236
imp 3237 89
imp 3223 3238
imp 3239 89
* 865 127
+ 17 3241
s 3242
+ 3243 1
* 1823 1830
s 3245
= 3244 3246
imp 3247 89
all 3248
imp 3249 89
* 1 3246
+ 3251 3242
= 1907 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3250 3257
imp 3258 89
* 1823 944
s 3260
= 7 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 5
= 951 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 89
imp 3259 3275
imp 3276 89
imp 3277 89
imp 3240 3278
imp 3279 89
imp 3280 89
imp 3222 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
* 563 944
s 3289
= 169 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 17
= 951 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
= 1779 888
imp 3304 89
all 3305
imp 3306 89
= 1784 865
imp 3308 89
all 3309
imp 3310 89
* 1727 951
s 3312
= 665 3313
imp 3314 89
all 3315
imp 3316 89
* 1 3313
+ 3318 112
= 1830 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3317 3324
imp 3325 89
* 1727 872
s 3327
= 7 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 5
= 944 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
= 865 0
imp 3342 750
= 216 872
imp 3344 89
all 3345
imp 3346 89
= 7 944
imp 3348 89
all 3349
imp 3350 89
* 872 112
+ 3352 1
= 3353 5
imp 3354 89
imp 3351 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3347 3360
imp 3361 89
imp 3343 3362
imp 3363 89
imp 3342 104
= 169 872
imp 3366 89
all 3367
imp 3368 89
* 872 1
+ 3370 17
= 3371 5
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3369 3376
imp 3377 89
imp 3347 3378
imp 3379 89
imp 3365 3380
imp 3381 89
* 872 364
+ 17 3383
s 3384
+ 3385 1
* 1900 1907
s 3387
= 3386 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 3384
= 1982 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
* 1900 951
s 3402
= 7 3403
imp 3404 89
all 3405
imp 3406 89
* 1 3403
+ 3408 5
= 1830 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3407 3414
imp 3415 89
imp 3416 89
imp 3401 3417
imp 3418 89
imp 3419 89
imp 3382 3420
imp 3421 89
imp 3422 89
imp 3364 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3341 3431
imp 3326 3432
imp 3311 3433
= 1864 872
imp 3435 89
all 3436
imp 3437 89
* 1822 1830
s 3439
= 169 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 17
= 1907 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
* 1822 944
s 3454
= 7 3455
imp 3456 89
all 3457
imp 3458 89
* 1 3455
+ 3460 5
= 951 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3459 3466
imp 3467 89
= 872 0
imp 3469 750
= 216 944
imp 3471 89
all 3472
imp 3473 89
= 7 951
imp 3475 89
all 3476
imp 3477 89
* 944 112
+ 3479 1
= 3480 5
imp 3481 89
imp 3478 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3474 3487
imp 3488 89
imp 3470 3489
imp 3490 89
imp 3469 104
= 169 944
imp 3493 89
all 3494
imp 3495 89
* 944 1
+ 3497 17
= 3498 5
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
imp 3474 3505
imp 3506 89
imp 3492 3507
imp 3508 89
* 944 127
+ 17 3510
s 3511
+ 3512 1
s 888
s 3514
* 3515 1982
s 3516
= 3513 3517
imp 3518 89
all 3519
imp 3520 89
* 1 3517
+ 3522 3511
= 2256 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3521 3528
imp 3529 89
* 3515 1830
s 3531
= 7 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 5
= 1907 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
imp 3545 89
imp 3530 3546
imp 3547 89
imp 3548 89
imp 3509 3549
imp 3550 89
imp 3551 89
imp 3491 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3468 3560
imp 3453 3561
imp 3438 3562
all 3563
= 665 944
imp 3565 89
all 3566
imp 3567 89
= 944 0
imp 3569 750
= 216 951
imp 3571 89
all 3572
imp 3573 89
= 7 1830
imp 3575 89
all 3576
imp 3577 89
* 951 112
+ 3579 1
= 3580 5
imp 3581 89
imp 3578 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3574 3587
imp 3588 89
imp 3570 3589
imp 3590 89
imp 3569 104
= 169 951
imp 3593 89
all 3594
imp 3595 89
* 951 1
+ 3597 17
= 3598 5
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
imp 3574 3605
imp 3606 89
imp 3592 3607
imp 3608 89
* 951 127
+ 17 3610
s 3611
+ 3612 1
* 943 2256
s 3614
= 3613 3615
imp 3616 89
all 3617
imp 3618 89
v n18
* 1 3615
+ 3621 3611
= 3620 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3619 3627
imp 3628 89
* 943 1907
s 3630
= 7 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 5
= 1982 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
imp 3644 89
imp 3629 3645
imp 3646 89
imp 3647 89
imp 3609 3648
imp 3649 89
imp 3650 89
imp 3591 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 2124 3659
imp 2239 3660
imp 3568 3661
all 3662
all 3663
spec 3664 127 1230
spec 3564 5 3665
spec 3434 1 3666
mp 3307 3667 1230
mp 3303 3668 1230
mp 3195 3669 1230
= 127 112
= 364 127
= 512 1
* 888 112
+ 5 3674
= 3242 1
* 888 17
+ 5 3677
+ 17 3210
= 3679 1
+ 3677 5
+ 3210 17
= 3682 1
= 1779 3261
imp 3684 89
all 3685
imp 3686 89
+ 3266 364
= 951 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3687 3693
imp 3694 89
= 169 3403
imp 3696 89
all 3697
imp 3698 89
+ 3408 17
= 1830 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3699 3705
imp 3706 89
imp 3416 104
imp 3707 3708
= 169 3532
imp 3710 89
all 3711
imp 3712 89
+ 3537 17
= 1907 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
imp 3545 104
imp 3721 3722
all 3723
spec 2255 1727 2277
spec 3724 1 3725
spec 3709 127 3726
mp 3274 3727 1230
mp 3695 3728 1230
= 112 0
imp 3342 3730
* 872 127
+ 3732 1
= 3733 17
imp 3734 89
imp 3351 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3347 3740
imp 3741 89
imp 3731 3742
imp 3743 89
imp 3342 1066
+ 3370 5
= 3746 17
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3209 3751
imp 3752 89
imp 3347 3753
imp 3754 89
imp 3745 3755
imp 3756 89
imp 3757 3212
imp 3744 3758
imp 3469 751
* 944 17
+ 3761 1
= 3762 112
imp 3763 89
imp 3478 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3474 3769
imp 3770 89
imp 3760 3771
imp 3772 89
imp 3469 2286
+ 3497 5
= 3775 112
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3351 3780
imp 3781 89
imp 3474 3782
imp 3783 89
imp 3774 3784
imp 3785 89
* 872 5
+ 3787 1
= 3788 17
imp 3786 3789
imp 3773 3790
all 3791
spec 799 1 1230
spec 798 888 3793
spec 3792 17 3794
spec 3759 5 3795
mp 3222 3796 1230
mp 3240 3797 1230
subst 3683 1 127 3729 3798
* 17 888
+ 5 3800
= 1 3682
+ 3800 5
* 112 865
+ 3804 1
+ 1 3804
= 3805 3806
spec 15 3800 1230
spec 3807 5 3808
= 3682 42
* 1 865
= 3228 3811
spec 66 888 1230
spec 3812 17 3813
refl 3681
law 3815
subst 3810 3677 3800 3814 3816
subst 3683 3803 3801 3809 3817
subst 3802 3681 3801 3818 3816
= 3679 25
refl 3678
law 3821
subst 3820 3677 3800 3814 3822
subst 3680 3801 3681 3819 3823
subst 3680 3681 127 3799 3824
+ 17 3228
= 3826 3679
= 1 127
= 665 3455
imp 3829 89
all 3830
imp 3831 89
+ 3460 112
= 951 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3832 3838
imp 3839 89
= 562 3440
imp 3841 89
all 3842
imp 3843 89
+ 3445 127
= 1907 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3844 3850
imp 3851 89
* 1899 1907
s 3853
= 1779 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 364
= 1982 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
* 1899 951
s 3868
= 7 3869
imp 3870 89
all 3871
imp 3872 89
* 1 3869
+ 3874 5
= 1830 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3873 3880
imp 3881 89
= 127 1
imp 3882 3883
imp 3867 3884
* 3514 1982
s 3886
= 169 3887
imp 3888 89
all 3889
imp 3890 89
* 1 3887
+ 3892 17
= 2256 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 3891 3898
imp 3899 89
* 3514 1830
s 3901
= 7 3902
imp 3903 89
all 3904
imp 3905 89
* 1 3902
+ 3907 5
= 1907 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3906 3913
imp 3914 89
imp 3915 104
imp 3900 3916
all 3917
= 2356 872
imp 3919 89
all 3920
imp 3921 89
= 2371 1899
imp 3923 89
all 3924
imp 3925 89
+ 1899 1
= 3927 5
imp 3928 89
all 3929
imp 3930 89
imp 3931 2379
imp 3926 3932
+ 888 1
= 3934 17
imp 3935 89
all 3936
imp 3937 89
= 3934 5
imp 3939 89
all 3940
imp 3941 89
imp 108 3942
imp 3938 3943
all 3944
spec 125 512 1230
spec 3945 1727 3946
spec 3933 865 3947
spec 102 512 1230
mp 2360 3948 3949
mp 3438 3950 1230
mp 3922 1230 3951
spec 3918 112 3952
spec 3885 17 3953
mp 3852 3954 1230
mp 3840 3955 1230
refl 112
law 3957
subst 3828 112 17 3956 3958
subst 3827 17 112 3959 3822
subst 3676 3678 127 3825 3960
= 1784 3246
imp 3962 89
all 3963
imp 3964 89
+ 3251 512
= 1907 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3965 3971
imp 3972 89
= 1864 3388
imp 3974 89
all 3975
imp 3976 89
+ 3393 519
= 1982 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3977 3983
imp 3984 89
= 7 3388
imp 3986 89
all 3987
imp 3988 89
+ 3393 5
= 1982 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3989 3995
imp 3996 89
imp 3997 3673
imp 3985 3998
= 169 3517
imp 4000 89
all 4001
imp 4002 89
+ 3522 17
= 2256 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4003 4009
imp 4010 89
= 7 3517
imp 4012 89
all 4013
imp 4014 89
+ 3522 5
= 2256 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4015 4021
imp 4022 89
imp 4023 104
imp 4011 4024
all 4025
* 283 2256
s 4027
= 169 4028
imp 4029 89
all 4030
imp 4031 89
* 1 4028
+ 4033 17
= 3620 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4032 4039
imp 4040 89
= 7 4028
imp 4042 89
all 4043
imp 4044 89
+ 4033 5
= 3620 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
imp 4053 104
imp 4041 4054
all 4055
all 4056
v n19
= 4058 462
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 460 4063
imp 4064 89
= 4058 617
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 616 4070
imp 4071 89
imp 4072 104
imp 4065 4073
all 4074
all 4075
all 4076
spec 630 1830 1230
spec 4077 951 4078
spec 4057 1727 4079
spec 4026 364 4080
spec 3999 3675 4081
mp 3973 4082 1230
mp 3259 4083 1230
subst 3673 3675 127 3961 4084
intro 4085
mp 3274 1230 1230
intro 4087
intro 4088
mp 3276 1230 4089
intro 4090
dne 4091
mp 3274 4086 4092
intro 4093
mp 3259 1230 1230
intro 4095
intro 4096
mp 3276 1230 4097
intro 4098
dne 4099
mp 3259 4094 4100
intro 4101
mp 3277 1230 1230
intro 4103
intro 4104
mp 3279 1230 4105
intro 4106
dne 4107
mp 3277 4102 4108
intro 4109
mp 3240 1230 1230
intro 4111
intro 4112
mp 3279 1230 4113
intro 4114
dne 4115
mp 3240 4110 4116
intro 4117
mp 3280 1230 1230
intro 4119
intro 4120
mp 3282 1230 4121
intro 4122
dne 4123
mp 3280 4118 4124
intro 4125
mp 3222 1230 1230
intro 4127
intro 4128
mp 3282 1230 4129
intro 4130
dne 4131
mp 3222 4126 4132
intro 4133
mp 3283 4134 1230
mp 3672 1230 4135
intro 4136
gen 4137
mp 3285 1230 4138
intro 4139
dne 4140
mp 3671 1230 4141
intro 4142
gen 4143
mp 3288 3670 4144
intro 4145
dne 4146
mp 3199 1230 4147
intro 4148
gen 4149
mp 3197 3198 4150
intro 4151
dne 4152
mp 37 1230 4153
intro 4154
gen 4155
mp 3148 3180 4156
intro 4157
dne 4158
intro 4159
intro 4160
gen 4161
gen 4162
intro 4163
intro 4164
gen 4165
mp 2968 3131 4166
mp 2872 2931 4167
intro 4168
intro 4169
intro 4170
intro 4171
intro 4172
gen 4173
gen 4174
gen 4175
gen 4176
gen 4177
gen 4178
gen 4179
gen 4180
mp 1009 2862 4181
intro 4182
imp 750 89
imp 3730 750
+ 721 1
= 4186 364
imp 4187 89
imp 730 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 359 4193
imp 4194 89
imp 4185 4195
imp 4196 89
imp 3730 3828
* 127 1
+ 4199 5
= 4200 364
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 756 4205
imp 4206 89
imp 359 4207
imp 4208 89
imp 4198 4209
imp 4210 89
imp 4211 761
imp 4197 4212
imp 359 4213
= 216 364
imp 4215 89
all 4216
imp 4217 89
= 127 0
imp 4219 751
= 7 512
imp 4221 89
all 4222
imp 4223 89
* 364 17
+ 4225 1
= 4226 512
imp 4227 89
imp 4224 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4218 4233
imp 4234 89
imp 4220 4235
imp 4236 89
= 1 364
imp 4219 4238
* 364 1
+ 4240 5
= 4241 512
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 730 4246
imp 4247 89
imp 4218 4248
imp 4249 89
imp 4239 4250
imp 4251 89
imp 4252 736
imp 4237 4253
imp 4218 4254
all 4255
= 757 519
imp 4257 89
imp 756 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 493 4263
imp 4264 89
imp 752 4265
imp 4266 89
= 1 512
imp 750 4268
= 771 519
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 423 4274
imp 4275 89
imp 493 4276
imp 4277 89
imp 4269 4278
imp 4279 89
= 783 512
imp 4281 89
imp 423 4282
imp 4283 89
imp 4280 4284
imp 4267 4285
imp 493 4286
all 4287
all 4288
spec 793 112 1230
spec 4289 17 4290
spec 4256 5 4291
spec 4214 1 4292
= 0 17
imp 4294 89
imp 1398 89
imp 4296 229
imp 97 4297
spec 210 0 1230
spec 4298 17 4299
spec 97 17 1230
mp 1352 4300 4301
refl 0
law 4303
subst 191 0 17 1230 4304
mp 750 1230 4305
intro 4306
mp 4295 4302 4307
mp 493 4293 4308
mp 768 4309 1230
mp 782 4310 1230
mp 784 1230 1230
intro 4312
intro 4313
mp 786 4311 4314
intro 4315
dne 4316
mp 784 1230 4317
intro 4318
= 445 1
mp 770 1230 1230
intro 4321
intro 4322
mp 781 1230 4323
intro 4324
dne 4325
mp 750 4326 1230
spec 3 1 1230
= 445 13
= 348 1
* 0 5
spec 49 5 1230
* 1 17
= 348 4333
refl 69
law 4335
subst 4334 17 0 1230 4336
subst 4330 4331 0 4332 4337
refl 783
law 4339
subst 4329 69 0 4338 4340
subst 4320 2 1 4328 4341
subst 4320 1 112 4327 4342
mp 784 1230 4343
intro 4344
mp 4184 4319 4345
intro 4346
dne 4347
intro 4348
intro 4349
gen 4350
gen 4351
gen 4352
gen 4353
mp 800 4183 4354
intro 4355
mp 765 1230 1230
intro 4357
intro 4358
mp 767 1230 4359
intro 4360
dne 4361
mp 493 4362 1230
= 445 127
imp 4364 89
imp 1028 4365
imp 4366 89
+ 4199 17
= 4368 364
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 1028 4373
imp 4374 89
imp 720 4370
imp 4376 89
* 364 127
+ 4378 1
= 4379 512
imp 4380 89
imp 4224 4381
imp 4382 89
= 112 1
= 5 17
imp 4385 89
imp 4384 4386
+ 721 5
= 4388 364
imp 4389 89
imp 511 4390
imp 4391 89
+ 4378 17
= 4393 512
imp 4394 89
imp 1126 4395
imp 4396 89
* 364 5
+ 4398 1
= 4399 512
imp 4400 89
imp 4224 4401
imp 4402 89
= 127 5
imp 4404 739
imp 4405 89
imp 4403 4406
imp 4397 4407
= 562 519
imp 4409 89
all 4410
imp 4411 89
* 512 364
+ 4413 112
= 4414 519
imp 4415 89
imp 4412 4416
imp 4417 89
= 7 519
imp 4419 89
all 4420
imp 4421 89
* 512 5
+ 4423 1
= 4424 519
imp 4425 89
imp 4422 4426
imp 4427 89
= 364 5
imp 4384 89
imp 4429 4430
imp 4431 89
imp 4428 4432
imp 4418 4433
all 4434
= 665 690
imp 4436 89
all 4437
imp 4438 89
* 519 512
+ 4440 17
= 4441 690
imp 4442 89
imp 4439 4443
imp 4444 89
= 7 690
imp 4446 89
all 4447
imp 4448 89
* 519 5
+ 4450 1
= 4451 690
imp 4452 89
imp 4449 4453
imp 4454 89
= 512 5
imp 4456 739
imp 4457 89
imp 4455 4458
imp 4445 4459
all 4460
all 4461
= 665 888
imp 4463 89
all 4464
imp 4465 89
+ 908 17
= 4467 888
imp 4468 89
imp 4466 4469
imp 4470 89
* 690 5
+ 4472 1
= 4473 888
imp 4474 89
imp 907 4475
imp 4476 89
imp 4477 741
imp 4471 4478
all 4479
all 4480
all 4481
= 722 865
imp 4483 89
imp 720 4484
imp 4485 89
= 732 865
imp 4487 89
imp 730 4488
imp 4489 89
imp 4490 741
imp 4486 4491
all 4492
all 4493
all 4494
all 4495
spec 748 364 1230
spec 4496 127 4497
spec 4482 112 4498
spec 4462 5 4499
spec 4435 1 4500
spec 4408 17 4501
mp 4392 4502 1230
mp 4377 4503 1230
mp 4385 1230 1230
intro 4505
intro 4506
mp 4387 4504 4507
intro 4508
dne 4509
subst 4383 5 17 4510 1230
intro 4511
mp 720 1230 1230
mp 4369 4513 1230
intro 4514
mp 4377 4512 4515
mp 726 1230 4516
intro 4517
gen 4518
mp 4371 1230 4519
intro 4520
dne 4521
intro 4522
mp 4372 1230 1230
intro 4524
intro 4525
mp 4374 1230 4526
intro 4527
dne 4528
mp 4372 4523 4529
intro 4530
mp 1028 1230 1230
intro 4532
intro 4533
mp 4374 1230 4534
intro 4535
dne 4536
mp 1028 4531 4537
intro 4538
= 5 127
imp 3730 4540
imp 359 4375
imp 4542 89
imp 4541 4543
mp 4542 1230 1230
intro 4545
intro 4546
mp 4544 1230 4547
intro 4548
dne 4549
mp 359 4550 1230
mp 4375 4539 4551
intro 4552
mp 758 1230 1230
intro 4554
intro 4555
mp 760 1230 4556
intro 4557
dne 4558
mp 758 4553 4559
intro 4560
mp 756 1230 1230
intro 4562
intro 4563
mp 760 1230 4564
intro 4565
dne 4566
mp 756 4561 4567
intro 4568
mp 761 4569 1230
mp 4367 1230 4570
intro 4571
gen 4572
mp 763 4363 4573
intro 4574
dne 4575
intro 4576
intro 4577
intro 4578
gen 4579
gen 4580
gen 4581
gen 4582
mp 794 4356 4583
intro 4584
= 364 193
imp 4586 89
all 4587
spec 337 127 1230
= 216 283
imp 4590 89
all 4591
imp 4592 89
= 216 561
imp 4594 89
all 4595
imp 4596 89
= 562 5
imp 4598 89
all 4599
imp 4600 89
imp 4601 229
imp 4597 4602
imp 108 229
imp 225 4604
all 4605
spec 125 51 1230
spec 4606 168 4607
spec 4603 127 4608
imp 97 220
spec 175 0 1230
spec 4610 17 4611
mp 1352 4612 4301
mp 4593 4609 4613
intro 4513
intro 4615
mp 725 1230 4616
intro 4617
dne 4618
mp 720 4614 4619
mp 4218 4589 4620
= 127 17
imp 737 89
imp 4622 4623
imp 4624 89
= 562 6
imp 4626 89
all 4627
imp 4628 89
* 193 127
+ 4630 112
= 4631 512
imp 4632 89
imp 4629 4633
imp 4634 89
* 193 17
+ 4636 5
= 4637 512
imp 4638 89
imp 173 4639
imp 4640 89
= 113 364
imp 4642 89
all 4643
imp 4644 89
+ 364 1
= 4646 112
imp 4647 89
all 4648
imp 4649 89
= 2347 5
imp 4651 89
all 4652
imp 4653 89
= 8 512
imp 4655 89
all 4656
imp 4657 89
= 364 1
imp 4658 4659
imp 4654 4660
spec 214 127 1230
spec 4661 17 4662
= 665 168
imp 4664 89
all 4665
imp 4666 89
* 6 112
+ 4668 17
= 4669 519
+ 58 127
= 4671 519
imp 4672 363
imp 4670 4673
imp 4667 4674
= 562 283
imp 4676 89
all 4677
imp 4678 89
* 168 5
+ 4680 112
= 4681 690
* 168 1
+ 4683 364
= 4684 690
imp 4685 204
imp 4682 4686
imp 4679 4687
all 4688
= 1779 561
imp 4690 89
all 4691
imp 4692 89
* 283 5
+ 4694 127
= 4695 888
= 587 888
imp 4697 204
imp 4696 4698
imp 4693 4699
all 4700
all 4701
= 569 865
= 572 865
imp 4704 204
imp 4703 4705
imp 567 4706
all 4707
all 4708
all 4709
= 569 872
= 572 872
imp 4712 204
imp 4711 4713
imp 567 4714
all 4715
all 4716
all 4717
all 4718
spec 581 512 1230
spec 4719 1 4720
spec 4710 5 4721
spec 4702 112 4722
spec 4689 17 4723
spec 4675 127 4724
mp 173 4725 1230
mp 4638 4726 1230
mp 4632 4727 1230
mp 4650 4663 4728
= 1779 168
imp 4730 89
all 4731
imp 4732 89
* 6 364
+ 4734 127
= 4735 519
+ 58 17
= 4737 519
imp 4738 4658
imp 4736 4739
imp 4733 4740
= 1784 283
imp 4742 89
all 4743
imp 4744 89
+ 4680 364
= 4746 690
+ 4683 112
= 4748 690
imp 4749 204
imp 4747 4750
imp 4745 4751
all 4752
= 1864 561
imp 4754 89
all 4755
imp 4756 89
+ 4694 512
= 4758 888
imp 4759 4698
imp 4757 4760
all 4761
all 4762
spec 4710 112 4721
spec 4763 5 4764
spec 4753 127 4765
spec 4741 17 4766
mp 4629 4767 1230
mp 4632 4768 1230
mp 4638 4769 1230
mp 4645 4729 4770
mp 4622 1230 4771
+ 4630 5
= 4631 4773
+ 1 127
= 4775 42
imp 4776 4622
+ 1 364
= 4778 13
imp 4779 4429
all 4780
spec 46 112 1230
spec 4781 5 4782
spec 4777 4630 4783
= 4735 1
= 519 1
= 4669 4737
refl 127
law 4788
subst 4238 127 17 4771 4789
refl 4637
law 4791
subst 4787 17 127 4790 4792
= 1 4669
subst 4794 4637 512 1230 4792
subst 4786 4637 4773 4793 4795
subst 4785 512 4773 4796 1230
mp 4774 4784 4797
mp 737 4772 4798
intro 4799
intro 4800
mp 4638 1230 1230
intro 4802
intro 4803
mp 4640 1230 4804
intro 4805
dne 4806
mp 4638 4801 4807
intro 4808
mp 173 1230 1230
intro 4810
intro 4811
mp 4640 1230 4812
intro 4813
dne 4814
mp 173 4809 4815
intro 4816
= 665 5
imp 4818 89
all 4819
imp 4820 89
+ 2530 17
= 4822 519
imp 4823 89
imp 4821 4824
imp 4825 89
subst 4826 364 193 1230 1230
mp 4641 4817 4827
intro 4828
mp 4632 1230 1230
intro 4830
intro 4831
mp 4634 1230 4832
intro 4833
dne 4834
mp 4632 4829 4835
intro 4836
mp 4629 1230 1230
intro 4838
intro 4839
mp 4634 1230 4840
intro 4841
dne 4842
mp 4629 4837 4843
intro 4844
= 1779 5
imp 4846 89
all 4847
imp 4848 89
* 1 364
+ 4850 127
= 4851 519
imp 4852 89
imp 4849 4853
imp 4854 89
subst 4855 364 193 1230 1230
mp 4635 4845 4856
mp 4625 1230 4857
intro 4858
gen 4859
mp 4588 4621 4860
intro 4861
dne 4862
intro 4863
intro 4864
gen 4865
gen 4866
gen 4867
gen 4868
gen 4869
gen 4870
mp 749 4585 4871
intro 4872
imp 363 268
imp 229 4874
all 4875
+ 364 17
+ 4877 1
= 4878 5
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4876 4883
imp 4884 89
imp 4885 89
imp 229 4886
imp 4887 89
imp 4888 89
all 4889
+ 512 112
+ 4891 1
= 4892 5
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 271 4897
imp 4898 89
imp 4899 89
imp 229 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
spec 281 113 1230
spec 4905 5 4906
* 563 5
s 4908
= 562 4909
imp 4910 89
all 4911
imp 4912 89
* 1 4909
+ 4914 127
= 17 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 4913 4920
imp 4921 89
= 169 519
imp 4923 89
all 4924
imp 4925 89
* 168 690
s 4927
= 7 4928
imp 4929 89
all 4930
imp 4931 89
* 1 4928
+ 4933 5
= 888 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4932 4939
imp 4940 89
imp 4941 325
imp 4926 4942
all 4943
all 4944
imp 4945 89
imp 4922 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 699 650
imp 683 4955
all 4956
all 4957
imp 4958 89
all 4959
= 4646 5
imp 4961 89
all 4962
imp 4963 89
imp 2866 268
imp 229 4965
all 4966
imp 4941 650
imp 4926 4968
all 4969
all 4970
imp 4971 89
all 4972
imp 4973 89
imp 4654 4974
imp 4967 4975
imp 229 4976
* 168 888
s 4978
= 7 4979
imp 4980 89
all 4981
imp 4982 89
* 1 4979
+ 4984 5
= 865 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4983 4990
imp 4991 89
imp 4992 650
imp 511 4993
all 4994
all 4995
imp 4996 89
all 4997
imp 4998 89
imp 2368 4999
imp 271 5000
imp 229 5001
all 5002
= 872 521
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 518 5008
imp 5009 89
imp 5010 650
imp 511 5011
all 5012
all 5013
imp 5014 89
all 5015
imp 5016 89
imp 2379 5017
imp 271 5018
imp 229 5019
all 5020
all 5021
spec 663 127 1230
spec 5022 112 5023
spec 5003 17 5024
spec 4977 1 5025
mp 229 5026 1230
mp 4876 5027 1230
= 4646 4877
imp 5029 89
all 5030
imp 5031 89
= 2347 4891
imp 5033 89
all 5034
imp 5035 89
imp 4896 4654
imp 5036 5037
= 2356 17
imp 5039 89
all 5040
imp 5041 89
imp 108 2368
imp 5042 5043
all 5044
+ 127 5
spec 125 127 1230
spec 5045 5046 5047
spec 5038 1 5048
= 5046 5046
spec 5030 5 1230
refl 5046
law 5052
mp 5050 5051 5053
intro 5054
mp 5032 5049 5055
mp 4882 5056 1230
mp 4964 5028 5057
* 1727 5
s 5059
= 1779 5060
imp 5061 89
all 5062
imp 5063 89
* 1 5060
+ 5065 364
= 17 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 5064 5071
imp 5072 89
imp 4992 325
imp 925 5074
all 5075
all 5076
imp 5077 89
imp 5073 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
* 563 112
s 5087
= 562 5088
imp 5089 89
all 5090
imp 5091 89
* 1 5088
+ 5093 127
= 5 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5092 5099
imp 5100 89
= 127 1034
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 1032 5106
imp 5107 89
= 112 1034
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 1032 5113
imp 5114 89
imp 5108 5115
imp 4926 5116
all 5117
all 5118
imp 5119 89
imp 5101 5120
imp 5121 89
imp 5122 89
all 5123
imp 2866 416
imp 229 5125
all 5126
imp 4658 497
imp 229 5128
all 5129
* 1727 127
s 5131
= 169 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 17
= 5 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
= 364 521
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 518 5150
imp 5151 89
imp 5152 535
imp 925 5153
all 5154
all 5155
imp 5156 89
imp 5145 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 264 5162
imp 5130 5163
imp 493 5164
imp 264 368
imp 229 5166
all 5167
= 169 384
imp 5169 89
all 5170
imp 5171 89
* 1 384
+ 5173 17
= 5 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5172 5179
imp 5180 89
= 512 692
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 689 5186
imp 5187 89
= 112 692
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 689 5193
imp 5194 89
imp 5188 5195
imp 511 5196
all 5197
all 5198
imp 5199 89
imp 5181 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 363 5205
imp 5168 5206
imp 359 5207
all 5208
spec 551 1 1230
spec 550 5 5210
spec 5209 112 5211
spec 5165 17 5212
mp 225 5213 1230
mp 5127 5214 1230
= 4892 17
imp 5216 89
all 5217
imp 5218 89
= 113 4891
imp 5220 89
all 5221
imp 5222 89
+ 519 127
= 128 5224
imp 5225 89
all 5226
imp 5227 89
+ 5224 1
= 5229 5
imp 5230 89
all 5231
imp 5232 89
imp 5233 635
imp 5228 5234
= 4646 17
imp 5236 89
all 5237
imp 5238 89
imp 108 4964
imp 5239 5240
all 5241
spec 125 17 1230
spec 5242 4877 5243
spec 5235 5 5244
+ 17 364
= 5246 4877
spec 5221 364 1230
+ 1 112
= 113 5249
spec 15 17 1230
spec 5250 364 5251
mp 5247 5248 5252
intro 5253
mp 5223 5245 5254
mp 5219 5255 1230
mp 117 5215 5256
* 1822 5
s 5258
= 1784 5259
imp 5260 89
all 5261
imp 5262 89
* 1 5259
+ 5264 512
= 17 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5263 5270
imp 5271 89
= 169 888
imp 5273 89
all 5274
imp 5275 89
imp 1707 325
imp 5276 5277
all 5278
all 5279
imp 5280 89
imp 5272 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
spec 5287 1 1230
imp 4941 5115
imp 4926 5291
all 5292
all 5293
imp 5294 89
imp 5101 5295
imp 5296 89
spec 5081 17 1230
mp 5101 1230 1230
= 364 2695
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 2694 5304
imp 5305 89
= 127 2695
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 2694 5311
imp 5312 89
imp 5306 5313
imp 4439 5314
= 364 692
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 689 5320
imp 5321 89
imp 5188 5322
imp 5276 5323
all 5324
spec 5325 5 1230
spec 5315 1 5326
mp 4926 5327 1230
imp 1427 5306
imp 4439 5329
imp 1707 5188
imp 5276 5331
all 5332
spec 5333 5 1230
spec 5330 1 5334
mp 4926 5335 1230
mp 4941 5336 1230
mp 5108 5328 5337
intro 5338
intro 5339
gen 5340
gen 5341
mp 5294 5299 5342
intro 5343
mp 5297 5298 5344
intro 5345
mp 5083 5290 5346
intro 5347
intro 5348
mp 5119 1230 1230
intro 5350
intro 5351
mp 5121 1230 5352
intro 5353
dne 5354
mp 5119 5349 5355
intro 5356
intro 5299
intro 5358
mp 5121 1230 5359
intro 5360
dne 5361
mp 5101 5357 5362
intro 5363
mp 5122 5364 1230
mp 5289 1230 5365
intro 5366
gen 5367
mp 5124 5257 5368
intro 5369
dne 5370
mp 5086 1230 5371
intro 5372
gen 5373
mp 4960 5058 5374
intro 5375
dne 5376
intro 5377
mp 4882 1230 1230
intro 5379
intro 5380
mp 4884 1230 5381
intro 5382
dne 5383
mp 4882 5378 5384
intro 5385
mp 4876 1230 1230
intro 5387
intro 5388
mp 4884 1230 5389
intro 5390
dne 5391
mp 4876 5386 5392
intro 5393
mp 4885 1230 1230
intro 5395
intro 5396
mp 4887 1230 5397
intro 5398
dne 5399
mp 4885 5394 5400
intro 5401
mp 229 1230 1230
intro 5403
intro 5404
mp 4887 1230 5405
intro 5406
dne 5407
mp 229 5402 5408
intro 5409
mp 4888 5410 1230
mp 4954 1230 5411
intro 5412
gen 5413
mp 4890 4907 5414
intro 5415
dne 5416
gen 5417
gen 5418
gen 5419
gen 5420
mp 716 4873 5421
intro 5422
imp 699 5115
imp 1028 5424
all 5425
all 5426
imp 5427 89
all 5428
imp 5429 89
imp 264 5430
all 5431
spec 5431 5 1230
mp 2735 5433 2737
intro 5434
= 169 561
imp 5436 89
all 5437
imp 5438 89
imp 5439 5424
all 5440
all 5441
imp 5442 89
all 5443
imp 5444 89
imp 423 5445
imp 5431 5446
all 5447
= 169 0
imp 5449 89
all 5450
imp 5451 89
imp 5452 651
all 5453
all 5454
imp 5455 89
all 5456
imp 5457 89
imp 2764 5458
ind 5431
= 0 318
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 307 5465
imp 5466 89
imp 1041 5467
imp 5452 5468
all 5469
all 5470
spec 5456 0 1230
= 169 17
imp 5473 89
all 5474
imp 5475 89
spec 181 5 1230
= 665 0
imp 5478 89
all 5479
imp 5480 89
imp 97 4821
imp 5481 5482
= 562 17
imp 5484 89
all 5485
imp 5486 89
imp 108 4601
imp 5487 5488
all 5489
spec 125 6 1230
spec 5490 0 5491
spec 5483 5 5492
mp 5452 5493 1230
spec 97 5 1230
mp 2764 5494 5495
mp 5476 5477 5496
intro 5497
dne 5498
intro 5499
intro 5500
gen 5501
gen 5502
mp 5471 5472 5503
intro 5504
intro 5505
mp 5459 5460 5506
mp 264 1230 1230
= 169 563
imp 5509 89
all 5510
imp 5511 89
imp 4941 535
imp 5512 5513
all 5514
all 5515
imp 5516 89
all 5517
imp 5518 89
imp 2702 89
all 5520
imp 699 89
all 5522
imp 5523 89
= 888 318
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 307 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
all 5534
spec 335 364 1230
spec 5535 127 5536
spec 5524 5 5537
= 169 1727
imp 5539 89
all 5540
imp 5541 89
imp 4992 5195
imp 5542 5543
all 5544
all 5545
imp 5546 89
all 5547
imp 5548 89
= 5 2680
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 2679 5554
imp 5555 89
imp 5322 5195
imp 683 5557
all 5558
all 5559
imp 5560 89
imp 5556 5561
imp 5562 89
imp 5563 89
all 5564
= 59 512
imp 5566 89
all 5567
imp 5568 89
imp 2866 5569
imp 229 5570
all 5571
= 169 1282
imp 5573 89
all 5574
imp 5575 89
+ 1287 17
= 5 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
= 512 4934
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 4932 5589
imp 5590 89
= 112 4934
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 4932 5596
imp 5597 89
imp 5591 5598
imp 4926 5599
all 5600
all 5601
imp 5602 89
imp 5584 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 2866 5608
imp 5572 5609
imp 4218 5610
= 216 512
imp 5612 89
all 5613
imp 5614 89
= 59 519
imp 5616 89
all 5617
imp 5618 89
imp 264 5619
imp 229 5620
all 5621
= 169 1143
imp 5623 89
all 5624
imp 5625 89
+ 1148 17
= 5 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5626 5632
imp 5633 89
= 519 4985
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 4983 5639
imp 5640 89
= 112 4985
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 4983 5646
imp 5647 89
imp 5641 5648
imp 511 5649
all 5650
all 5651
imp 5652 89
imp 5634 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 4658 5658
imp 5622 5659
imp 5615 5660
all 5661
= 690 521
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 518 5667
imp 5668 89
imp 5669 535
imp 511 5670
all 5671
all 5672
imp 5673 89
imp 507 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 264 5679
imp 500 5680
imp 493 5681
all 5682
all 5683
spec 551 5 1230
spec 5684 112 5685
spec 5662 17 5686
spec 5611 1 5687
mp 359 5688 1230
= 8 519
imp 5690 89
all 5691
imp 5692 89
imp 5693 5569
imp 229 5694
spec 5695 1 1230
mp 229 5696 1230
= 128 512
imp 5698 89
all 5699
imp 5700 89
= 25 364
imp 5702 89
all 5703
imp 5704 89
imp 4964 108
imp 5705 5706
spec 124 112 2840
spec 5707 364 5708
mp 363 5709 1230
mp 5701 5710 1230
mp 4658 5697 5711
intro 5712
intro 5713
gen 5714
mp 371 5689 5715
= 2356 127
imp 5717 89
all 5718
imp 5719 89
= 25 690
imp 5721 89
all 5722
imp 5723 89
imp 2379 108
imp 5724 5725
spec 124 512 2840
spec 5726 112 5727
= 7 832
imp 5729 89
all 5730
imp 5731 89
+ 837 5
= 690 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5732 5738
imp 5739 89
= 8 690
imp 5741 89
all 5742
imp 5743 89
imp 5740 5744
= 8 888
imp 5746 89
all 5747
imp 5748 89
imp 4941 5749
all 5750
= 865 318
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 307 5756
imp 5757 89
= 8 865
imp 5759 89
all 5760
imp 5761 89
imp 5758 5762
all 5763
all 5764
spec 556 512 1230
spec 5765 364 5766
spec 5751 17 5767
spec 5745 1 5768
mp 2702 5769 1230
mp 5693 5728 5770
mp 5720 5771 1230
mp 363 5716 5772
= 169 1822
imp 5774 89
all 5775
imp 5776 89
imp 1707 5598
imp 5777 5778
all 5779
all 5780
imp 5781 89
all 5782
imp 5783 89
spec 5782 1 1230
= 5 364
imp 5786 89
= 512 890
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 887 5792
imp 5793 89
= 127 890
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 887 5799
imp 5800 89
imp 5794 5801
imp 864 5802
= 364 4985
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 4983 5808
imp 5809 89
imp 5641 5810
imp 925 5811
all 5812
spec 5813 5 1230
spec 5803 1 5814
mp 683 5815 1230
imp 3005 5794
imp 864 5817
imp 1657 5641
imp 925 5819
all 5820
spec 5821 5 1230
spec 5818 1 5822
mp 683 5823 1230
mp 4992 5824 1230
mp 5322 5816 5825
intro 5826
= 25 512
imp 5828 89
all 5829
imp 5830 89
imp 739 4821
imp 121 5832
spec 210 5 1230
spec 5833 364 5834
= 665 6
imp 5836 89
all 5837
imp 5838 89
imp 5839 121
spec 252 5 1230
spec 5840 364 5841
mp 5542 5842 1230
mp 5831 5835 5843
mp 5787 5844 1230
mp 683 5827 5845
mp 5195 1230 5846
intro 5847
* 6 690
s 5849
= 169 5850
imp 5851 89
all 5852
imp 5853 89
* 1 5850
+ 5855 17
= 127 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5854 5861
imp 5862 89
subst 2286 5 364 1230 2395
= 7 2888
imp 5865 89
all 5866
imp 5867 89
+ 2893 5
= 865 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
* 1822 690
s 5877
= 7 5878
imp 5879 89
all 5880
imp 5881 89
* 1 5878
+ 5883 5
= 127 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5882 5889
imp 5890 89
= 562 2888
imp 5892 89
all 5893
imp 5894 89
+ 2893 127
= 865 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5895 5901
imp 5902 89
* 1822 865
s 5904
= 1779 5905
imp 5906 89
all 5907
imp 5908 89
* 1 5905
+ 5910 364
= 872 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5909 5916
imp 5917 89
= 7 5905
imp 5919 89
all 5920
imp 5921 89
+ 5910 5
= 872 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5922 5928
imp 5929 89
imp 5930 3883
imp 5918 5931
* 1899 872
s 5933
= 169 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 17
= 944 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
= 7 5934
imp 5948 89
all 5949
imp 5950 89
+ 5939 5
= 944 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5951 5957
imp 5958 89
imp 5959 104
imp 5947 5960
all 5961
spec 3098 364 3119
spec 5962 112 5963
spec 5932 1 5964
mp 5903 5965 1230
mp 5876 5966 1230
subst 5891 112 1 5967 1230
intro 5968
* 6 865
s 5970
= 169 5971
imp 5972 89
all 5973
imp 5974 89
* 1 5971
+ 5976 17
= 872 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5975 5982
imp 5983 89
refl 364
law 5985
subst 4268 364 5 5864 5986
subst 5984 5 364 5987 1230
mp 5876 5969 5988
subst 5863 364 5 5864 5989
mp 5195 1230 5990
intro 5991
mp 5787 5848 5992
intro 5993
dne 5994
intro 5995
intro 5996
gen 5997
gen 5998
mp 5546 5785 5999
intro 6000
intro 6001
mp 5560 1230 1230
intro 6003
intro 6004
mp 5562 1230 6005
intro 6006
dne 6007
mp 5560 6002 6008
intro 6009
mp 5556 1230 1230
intro 6011
intro 6012
mp 5562 1230 6013
intro 6014
dne 6015
mp 5556 6010 6016
intro 6017
mp 5563 6018 1230
mp 5784 1230 6019
intro 6020
gen 6021
mp 5565 5773 6022
intro 6023
dne 6024
mp 5549 1230 6025
intro 6026
gen 6027
mp 5521 5538 6028
intro 6029
dne 6030
mp 5519 1230 6031
intro 6032
gen 6033
mp 5429 5508 6034
intro 6035
dne 6036
intro 6037
mp 264 6038 2845
intro 6039
intro 6040
gen 6041
mp 5448 5507 6042
mp 5432 5435 6043
intro 6044
intro 6045
intro 6046
gen 6047
gen 6048
gen 6049
gen 6050
mp 664 5423 6051
intro 6052
+ 470 5
= 6054 364
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 616 6059
imp 6060 89
+ 470 17
= 6062 364
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 460 6067
imp 6068 89
= 665 847
imp 6070 89
all 6071
imp 6072 89
* 847 1
+ 6074 112
= 6075 512
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6073 6080
imp 6081 89
+ 6074 5
= 6083 512
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 851 6088
imp 6089 89
imp 6090 738
imp 6082 6091
* 1282 1
+ 6093 17
= 6094 519
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 5576 6099
imp 6100 89
+ 6093 5
= 6102 519
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 1286 6107
imp 6108 89
imp 6109 104
imp 6101 6110
all 6111
= 587 690
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 586 6117
imp 6118 89
= 289 690
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 287 6124
imp 6125 89
imp 6126 104
imp 6119 6127
all 6128
all 6129
spec 606 127 1230
spec 6130 302 6131
spec 6112 5 6132
spec 6092 1 6133
imp 860 6090
* 514 1
+ 6136 5
= 6137 519
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 518 6142
imp 6143 89
imp 528 6144
all 6145
= 690 318
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 307 6151
imp 6152 89
= 309 690
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 307 6158
imp 6159 89
imp 6153 6160
all 6161
all 6162
spec 611 127 1230
spec 6163 112 6164
spec 6146 17 6165
spec 6135 5 6166
mp 469 6167 1230
mp 6069 6134 6168
spec 6135 1 6166
mp 624 6170 1230
mp 6061 6169 6171
intro 6172
intro 6173
gen 6174
gen 6175
gen 6176
gen 6177
gen 6178
mp 631 6053 6179
intro 6180
mp 307 1230 1230
intro 6182
intro 6183
mp 324 1230 6184
intro 6185
dne 6186
mp 307 1230 6187
mp 322 1230 1230
intro 6189
intro 6190
mp 324 1230 6191
intro 6192
dne 6193
spec 6064 1 1230
* 428 5
+ 6196 17
= 6197 1
subst 4238 127 318 1230 4789
= 6197 42
= 470 461
spec 66 303 1230
spec 6201 1 6202
refl 309
law 6204
subst 6200 308 317 6203 6205
subst 6198 318 127 6199 6206
mp 310 6195 6207
intro 6208
mp 6066 1230 6209
intro 6210
gen 6211
mp 321 6194 6212
intro 6213
dne 6214
mp 313 6188 6215
intro 6216
intro 6217
gen 6218
gen 6219
gen 6220
gen 6221
mp 612 6181 6222
intro 6223
imp 573 89
all 6225
+ 568 17
= 569 6227
= 4775 5249
imp 6229 3671
spec 4781 17 4782
spec 6230 568 6231
* 563 17
+ 6233 127
= 6234 1
* 563 1
+ 6236 112
+ 6233 112
= 6237 6238
imp 264 738
imp 121 6240
spec 214 5 1230
spec 6241 1 6242
= 665 563
imp 6244 89
all 6245
imp 6246 89
= 562 1727
imp 6248 89
all 6249
imp 6250 89
+ 4908 112
= 6252 512
+ 6236 127
= 6254 512
imp 6255 204
imp 6253 6256
imp 6251 6257
= 1779 1822
imp 6259 89
all 6260
imp 6261 89
+ 5059 127
= 6263 519
* 1727 1
+ 6265 364
= 6266 519
imp 6267 204
imp 6264 6268
imp 6262 6269
all 6270
= 1784 1899
imp 6272 89
all 6273
imp 6274 89
+ 5258 364
= 6276 690
* 1822 1
+ 6278 17
= 6279 690
imp 6280 204
imp 6277 6281
imp 6275 6282
all 6283
all 6284
= 562 3514
imp 6286 89
all 6287
imp 6288 89
* 1899 5
+ 6290 112
= 6291 888
* 1899 1
+ 6293 17
= 6294 888
imp 6295 204
imp 6292 6296
imp 6289 6297
all 6298
all 6299
all 6300
all 4710
spec 581 364 1230
spec 6302 127 6303
spec 6301 17 6304
spec 6285 112 6305
spec 6271 1 6306
spec 6258 5 6307
mp 6247 6308 1230
mp 573 6309 1230
mp 570 6310 1230
mp 108 6243 6311
= 1779 1727
imp 6313 89
all 6314
imp 6315 89
= 6234 512
= 6237 512
imp 6318 264
imp 6317 6319
imp 6316 6320
= 1784 1822
imp 6322 89
all 6323
imp 6324 89
+ 5059 364
= 6326 519
+ 6265 127
= 6328 519
imp 6329 204
imp 6327 6330
imp 6325 6331
all 6332
= 1864 1899
imp 6334 89
all 6335
imp 6336 89
+ 5258 512
= 6338 690
imp 6339 6281
imp 6337 6340
all 6341
all 6342
spec 6301 112 6304
spec 6343 17 6344
spec 6333 5 6345
spec 6321 1 6346
mp 567 6347 1230
mp 570 6348 1230
mp 573 6349 1230
mp 204 6312 6350
subst 2286 5 1 6351 2395
subst 1066 1 5 6352 3037
refl 6227
law 6354
subst 6239 5 1 6353 6355
= 1 6252
refl 572
law 6358
subst 6357 572 364 1230 6359
subst 3673 572 6227 6356 6360
subst 6235 364 6227 6361 1230
mp 6228 6232 6362
mp 3199 1230 6363
intro 6364
gen 6365
mp 6226 1230 6366
intro 6367
dne 6368
mp 37 1230 6369
intro 6370
gen 6371
mp 590 1230 6372
intro 6373
dne 6374
intro 6375
mp 598 1230 1230
intro 6377
intro 6378
mp 600 1230 6379
intro 6380
dne 6381
mp 598 6376 6382
intro 6383
mp 287 1230 1230
intro 6385
intro 6386
mp 600 1230 6387
intro 6388
dne 6389
mp 287 6384 6390
intro 6391
mp 601 6392 1230
intro 6393
mp 591 1230 1230
intro 6395
intro 6396
mp 593 1230 6397
intro 6398
dne 6399
mp 591 6394 6400
intro 6401
mp 586 1230 1230
intro 6403
intro 6404
mp 593 1230 6405
intro 6406
dne 6407
mp 586 6402 6408
intro 6409
mp 594 6410 1230
intro 6411
intro 6412
gen 6413
gen 6414
gen 6415
gen 6416
mp 607 6224 6417
intro 6418
s 6234
+ 6420 1
= 6421 6234
imp 6422 89
all 6423
imp 6424 89
spec 181 569 1230
+ 6252 1
= 6427 6234
imp 6428 89
all 6429
imp 6430 89
= 6421 6252
imp 6432 89
all 6433
imp 6434 89
* 1727 112
+ 6436 364
s 6437
+ 6438 1
* 1727 17
+ 6440 127
= 6439 6441
imp 6442 89
all 6443
imp 6444 89
+ 6441 1
= 6446 5
imp 6447 89
all 6448
imp 6449 89
= 6439 5
imp 6451 89
all 6452
imp 6453 89
imp 6450 6454
imp 6445 6455
* 1822 127
+ 6457 512
s 6458
+ 6459 1
= 6460 17
imp 6461 89
all 6462
imp 6463 89
= 6460 5
imp 6465 89
all 6466
imp 6467 89
imp 108 6468
imp 6464 6469
all 6470
s 569
spec 125 6472 1230
spec 6471 572 6473
spec 6456 569 6474
+ 6233 563
+ 6476 1
= 6477 6252
imp 6478 89
all 6479
imp 6480 89
= 6421 6476
imp 6482 89
all 6483
imp 6484 89
+ 6436 1727
= 6439 6486
imp 6487 89
all 6488
imp 6489 89
+ 6486 1
= 6491 5
imp 6492 89
all 6493
imp 6494 89
imp 6495 6454
imp 6490 6496
+ 568 561
spec 6471 6498 6473
spec 6497 572 6499
+ 6233 561
+ 6501 1
= 6502 6476
imp 6503 89
all 6504
imp 6505 89
= 6421 6501
imp 6507 89
all 6508
imp 6509 89
+ 6436 563
= 6439 6511
imp 6512 89
all 6513
imp 6514 89
+ 6511 1
= 6516 5
imp 6517 89
all 6518
imp 6519 89
imp 6520 6454
imp 6515 6521
+ 568 283
spec 6471 6523 6473
spec 6522 6498 6524
= 6472 6523
= 6420 1
imp 6527 6454
spec 110 6472 1230
spec 6528 6523 6529
= 1 6501
addS 568 112
law 6532
refl 6523
law 6534
subst 6531 6523 6472 6533 6535
mp 6526 6530 6536
mp 6510 6525 6537
+ 6233 1
= 6539 6233
imp 6540 89
all 6541
imp 6542 89
+ 6436 1
= 6544 6436
imp 6545 89
all 6546
imp 6547 89
+ 6436 5
= 6516 6549
imp 6550 89
all 6551
imp 6552 89
imp 4849 6553
imp 6548 6554
+ 6457 1
= 6556 6457
imp 6557 89
all 6558
imp 6559 89
+ 6457 17
+ 6561 1
+ 6457 5
= 6562 6563
imp 6564 89
all 6565
imp 6566 89
imp 108 6567
imp 6560 6568
all 6569
* 1899 364
+ 6571 1
= 6572 112
imp 6573 89
all 6574
imp 6575 89
+ 6571 17
+ 6577 1
= 6578 135
imp 6579 89
all 6580
imp 6581 89
imp 108 6582
imp 6576 6583
all 6584
all 6585
spec 144 568 1230
spec 6586 568 6587
spec 6570 283 6588
spec 6555 561 6589
spec 92 568 1230
mp 6543 6590 6591
mp 567 6592 1230
mp 6506 6538 6593
mp 6485 6500 6594
+ 4908 1
= 6596 6252
imp 6597 89
all 6598
imp 6599 89
= 6477 4908
imp 6601 89
all 6602
imp 6603 89
= 6491 6440
imp 6605 89
all 6606
imp 6607 89
+ 6440 1
= 6609 5
imp 6610 89
all 6611
imp 6612 89
imp 6613 6495
imp 6608 6614
+ 6457 1822
+ 6616 1
= 6617 17
imp 6618 89
all 6619
imp 6620 89
= 6617 5
imp 6622 89
all 6623
imp 6624 89
imp 108 6625
imp 6621 6626
all 6627
spec 125 6498 1230
spec 6628 571 6629
spec 6615 572 6630
* 563 168
+ 6632 1
= 6633 4908
imp 6634 89
all 6635
imp 6636 89
= 6477 6632
imp 6638 89
all 6639
imp 6640 89
* 1727 283
= 6491 6642
imp 6643 89
all 6644
imp 6645 89
+ 6642 1
= 6647 5
imp 6648 89
all 6649
imp 6650 89
imp 6651 6495
imp 6646 6652
* 561 6
spec 6628 6654 6629
spec 6653 571 6655
= 6498 6654
= 6476 1
imp 6658 6495
spec 110 6498 1230
spec 6659 6654 6660
= 1 6632
mulS 561 5
law 6663
refl 6654
law 6665
subst 6662 6654 6498 6664 6666
mp 6657 6661 6667
mp 6641 6656 6668
= 1779 563
imp 6670 89
all 6671
imp 6672 89
= 1784 1727
imp 6674 89
all 6675
imp 6676 89
= 6647 5059
imp 6678 89
all 6679
imp 6680 89
imp 4821 6681
imp 6677 6682
= 1864 1822
imp 6684 89
all 6685
imp 6686 89
* 1822 17
+ 6688 1
= 6689 5258
imp 6690 89
all 6691
imp 6692 89
imp 108 6693
imp 6687 6694
all 6695
= 3927 112
imp 6697 89
all 6698
imp 6699 89
* 1899 17
+ 6701 1
= 6702 148
imp 6703 89
all 6704
imp 6705 89
imp 108 6706
imp 6700 6707
all 6708
all 6709
spec 157 561 1230
spec 6710 561 6711
spec 6696 6 6712
spec 6683 1 6713
spec 92 561 1230
mp 6673 6714 6715
mp 186 6716 1230
mp 6637 6669 6717
mp 6604 6631 6718
= 572 572
spec 6598 17 1230
mp 6720 6721 6359
intro 6722
mp 6600 6719 6723
mp 6481 6595 6724
mp 6435 6475 6725
= 572 569
= 6252 1
imp 6728 6450
spec 110 572 1230
spec 6729 569 6730
= 1 6234
refl 569
law 6733
subst 6732 569 364 1230 6734
subst 6728 364 569 6735 1230
mp 6727 6731 6736
mp 6431 6726 6737
mp 6425 6426 6738
intro 6739
imp 204 89
spec 559 1 1230
spec 558 5 6742
mp 6741 6743 1230
mp 186 6740 6744
intro 6745
dne 6746
intro 6747
intro 6748
intro 6749
gen 6750
gen 6751
gen 6752
gen 6753
gen 6754
gen 6755
mp 582 6419 6756
intro 6757
imp 1066 89
spec 210 1 1230
spec 209 5 6760
imp 272 264
spec 206 5 1230
spec 6762 1 6763
mp 200 6764 1230
mp 204 6761 6765
imp 738 121
spec 110 5 1230
spec 6767 1 6768
subst 1066 1 5 1230 3037
mp 104 6769 6770
mp 108 1230 6771
intro 6772
mp 6759 6766 6773
intro 6774
gen 6775
gen 6776
mp 560 6758 6777
intro 6778
+ 5 317
= 6780 127
spec 5703 317 1230
* 5 428
+ 17 6783
= 6784 1
= 25 42
spec 15 5 1230
spec 6786 317 6787
subst 6785 318 127 6199 6788
mp 6781 6782 6789
intro 6790
mp 5705 1230 6791
intro 6792
gen 6793
mp 321 6194 6794
intro 6795
dne 6796
intro 6797
gen 6798
gen 6799
gen 6800
gen 6801
mp 557 6779 6802
intro 6803
s 4734
* 6805 1
* 847 17
s 6807
= 6806 6808
imp 6809 89
all 6810
imp 6811 89
imp 756 6812
all 6813
imp 6814 89
all 6815
imp 204 368
imp 229 6817
all 6818
* 6 512
s 6820
* 6821 1
* 1109 17
s 6823
= 6822 6824
imp 6825 89
all 6826
imp 6827 89
imp 423 6828
all 6829
imp 6830 89
all 6831
imp 6832 89
imp 6819 6833
imp 359 6834
spec 442 17 1230
spec 6835 5 6836
mp 493 6837 1230
mp 500 6838 1230
+ 852 112
= 5 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6073 6845
imp 6846 89
imp 699 5195
imp 683 6848
all 6849
all 6850
imp 6851 89
imp 6847 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
s 6196
* 427 364
+ 6859 17
* 6858 6860
+ 364 6861
= 6862 462
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 460 6867
imp 6868 89
* 1282 112
s 6870
* 1281 519
+ 6872 127
* 6871 6873
+ 519 6874
= 6875 521
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 518 6880
imp 6881 89
imp 528 6882
imp 511 6883
all 6884
all 6885
imp 6886 89
imp 6869 6887
imp 6888 89
s 308
* 302 127
+ 6891 5
* 6890 6892
+ 127 6893
spec 6855 6894 1230
= 25 427
imp 6896 89
all 6897
imp 6898 89
imp 121 5839
spec 175 5 1230
spec 6900 302 6901
= 128 427
imp 6903 89
all 6904
imp 6905 89
= 25 127
imp 6907 89
all 6908
imp 6909 89
imp 4964 121
imp 4645 6911
= 128 17
imp 6913 89
all 6914
imp 6915 89
imp 108 635
imp 6916 6917
all 6918
spec 125 5 1230
spec 6919 112 6920
spec 6912 302 6921
mp 6910 6922 1230
+ 1093 1
= 6924 427
imp 6925 89
all 6926
imp 6927 89
= 128 1093
imp 6929 89
all 6930
imp 6931 89
= 4646 816
imp 6933 89
all 6934
imp 6935 89
+ 816 1
= 6937 5
imp 6938 89
all 6939
imp 6940 89
imp 6941 4964
imp 6936 6942
= 2347 17
imp 6944 89
all 6945
imp 6946 89
imp 108 4654
imp 6947 6948
all 6949
spec 125 112 1230
spec 6950 1010 6951
spec 6943 302 6952
= 112 1010
imp 3883 4964
spec 110 112 1230
spec 6955 1010 6956
= 1 1093
spec 56 112 1230
refl 1010
law 6960
subst 6958 1010 112 6959 6961
mp 6954 6957 6962
mp 6932 6953 6963
= 6937 568
imp 6965 89
all 6966
imp 6967 89
imp 4964 6968
imp 4597 6969
= 216 563
imp 6971 89
all 6972
imp 6973 89
+ 2444 1
= 6975 4908
imp 6976 89
all 6977
imp 6978 89
imp 108 6979
imp 6974 6980
all 6981
= 6975 148
imp 6983 89
all 6984
imp 6985 89
imp 108 6986
imp 493 6987
all 6988
all 6989
spec 157 51 1230
spec 6990 168 6991
spec 6982 112 6992
spec 6970 112 6993
spec 220 17 1230
mp 4593 6994 6995
mp 2923 6996 2925
mp 6928 6964 6997
mp 6906 6923 6998
mp 6899 6902 6999
mp 460 1230 7000
* 1 6892
+ 7002 127
* 7003 303
+ 7004 5
= 6894 7005
spec 6864 7003 1230
s 470
* 7008 6860
+ 364 7009
* 1 6860
+ 7011 364
* 7012 428
+ 7013 17
= 7010 7014
s 6074
* 846 512
+ 7017 5
* 7016 7018
+ 512 7019
* 1 7018
+ 7021 512
* 7022 847
+ 7023 5
= 7020 7024
all 7025
s 6093
* 1281 17
+ 7028 5
* 7027 7029
+ 17 7030
* 1 7029
+ 7032 17
* 7033 1282
+ 7034 5
= 7031 7035
all 7036
all 7037
spec 455 302 1230
spec 7038 127 7039
spec 7026 5 7040
spec 7015 1 7041
mp 7006 7007 7042
intro 7043
mp 6866 7001 7044
intro 7045
mp 6869 1230 7046
= 6136 6874
imp 7048 89
all 7049
imp 7050 89
= 690 5627
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 5626 7056
imp 7057 89
* 1143 1
= 7059 5
imp 7060 89
all 7061
imp 7062 89
+ 690 5
= 7064 5627
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 5626 7069
imp 7070 89
imp 7063 7071
imp 7058 7072
+ 7017 112
* 6808 7074
* 561 690
s 7076
= 169 7077
imp 7078 89
all 7079
imp 7080 89
* 1 7077
+ 7082 17
= 888 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7081 7088
imp 7089 89
* 7077 1
= 7091 5
imp 7092 89
all 7093
imp 7094 89
+ 888 5
= 7096 7083
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7081 7101
imp 7102 89
imp 7095 7103
imp 7090 7104
all 7105
* 1128 1
= 7107 5
imp 7108 89
all 7109
imp 7110 89
+ 865 5
= 7112 1134
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 1132 7117
imp 7118 89
imp 7111 7119
imp 1141 7120
all 7121
all 7122
+ 872 5
= 7124 462
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 460 7129
imp 7130 89
imp 474 7131
imp 1438 7132
all 7133
all 7134
all 7135
spec 488 512 1230
spec 7136 364 7137
spec 7123 5 7138
spec 7106 1 7139
spec 7073 7075 7140
mp 528 7141 1230
= 6136 6871
imp 7143 89
all 7144
imp 7145 89
* 2903 127
s 7147
= 7059 7148
imp 7149 89
all 7150
imp 7151 89
* 7148 5
= 7059 7153
imp 7154 89
all 7155
imp 7156 89
imp 7152 7157
= 7091 17
imp 7159 89
all 7160
imp 7161 89
= 7091 69
imp 7163 89
all 7164
imp 7165 89
imp 7162 7166
all 7167
spec 249 6805 1230
spec 7168 6808 7169
spec 7158 7074 7170
* 6 519
s 7172
* 7173 1
= 7174 7148
imp 7175 89
all 7176
imp 7177 89
imp 4224 7178
spec 7179 5 1230
mp 511 7180 1230
mp 7146 7171 7181
mp 7051 7142 7182
intro 7183
intro 7184
gen 7185
gen 7186
mp 6886 7047 7187
intro 7188
mp 6889 6895 7189
intro 7190
mp 6857 1230 7191
intro 7192
gen 7193
mp 6816 6839 7194
intro 7195
dne 7196
intro 7197
intro 7198
intro 7199
gen 7200
gen 7201
gen 7202
gen 7203
mp 552 6804 7204
intro 7205
mp 460 1230 1230
intro 7207
intro 7208
mp 468 1230 7209
intro 7210
dne 7211
mp 460 1230 7212
mp 466 1230 1230
intro 7214
intro 7215
mp 468 1230 7216
intro 7217
dne 7218
+ 512 17
= 7220 6840
imp 7221 89
all 7222
imp 7223 89
= 6074 17
imp 7225 89
all 7226
+ 519 112
+ 1287 127
= 7228 7229
imp 7230 89
all 7231
imp 7232 89
* 8 847
+ 7234 112
= 7220 7235
spec 7231 8 1230
* 18 1282
+ 7238 127
= 5249 7239
* 5 847
+ 7241 112
= 1 519
refl 512
law 7244
subst 7243 512 7242 1230 7245
* 17 1282
+ 7247 127
+ 7248 1
= 7249 7239
* 1282 5
= 1 7251
refl 6074
law 7253
subst 7252 6074 17 1230 7254
refl 17
law 7256
subst 769 17 6074 7255 7257
+ 7248 7251
= 7259 1
* 127 364
* 1 7261
* 5 7261
* 5 364
+ 7264 112
+ 7263 7265
+ 5 7266
+ 4850 7267
+ 7262 7268
+ 1 7269
= 1 7239
= 7239 1
+ 7263 7264
+ 5 7273
+ 4850 7274
+ 7262 7275
+ 1 7276
+ 7277 112
* 364 512
* 5 7279
* 5 512
* 17 7279
* 17 512
+ 7282 7283
+ 17 7284
+ 7281 7285
+ 7280 7286
+ 5 7287
+ 7288 127
= 7289 1
+ 7276 112
+ 1 7291
+ 7287 127
+ 5 7293
= 7294 8
= 7293 1
+ 7275 112
+ 7262 7297
+ 7286 127
+ 7280 7299
+ 7280 1
= 7300 7301
= 7299 1
+ 7274 112
+ 4850 7304
+ 7285 127
+ 7281 7306
+ 7281 1
= 7307 7308
= 7306 1
+ 7273 112
+ 5 7311
+ 7284 127
+ 17 7313
= 7314 25
+ 7284 1
+ 7283 1
+ 7282 7317
= 7316 7318
* 512 519
* 112 7320
+ 7321 5
+ 7322 1
+ 7321 8
= 7323 7324
all 7325
spec 23 7263 1230
spec 7326 7264 7327
spec 7319 112 7328
refl 7312
law 7330
subst 7315 7311 7266 7329 7331
+ 7285 1
+ 17 7316
= 7333 7334
= 159 2416
all 7336
spec 23 5 1230
spec 7337 7273 7338
spec 7335 112 7339
subst 7310 7312 7267 7332 7340
refl 7305
law 7342
subst 7309 7304 7267 7341 7343
+ 7286 1
+ 7281 7333
= 7345 7346
* 17 519
+ 7348 5
+ 7349 1
+ 7348 8
= 7350 7351
all 7352
spec 23 4850 1230
spec 7353 7274 7354
spec 7347 112 7355
subst 7303 7305 7268 7344 7356
refl 7298
law 7358
subst 7302 7297 7268 7357 7359
+ 7287 1
+ 7280 7345
= 7361 7362
* 17 7320
+ 7364 5
+ 7365 1
+ 7364 8
= 7366 7367
all 7368
spec 23 7262 1230
spec 7369 7275 7370
spec 7363 112 7371
subst 7296 7298 7269 7360 7372
refl 7292
law 7374
subst 7295 7291 7269 7373 7375
+ 7288 1
+ 5 7361
= 7377 7378
spec 22 7276 2431
spec 7379 112 7380
subst 7290 7292 7270 7376 7381
= 7239 4775
= 7238 1
+ 7261 364
+ 51 7385
* 13 7386
+ 5 17
+ 7279 512
+ 51 7389
* 7388 7390
= 7391 1
+ 7262 4850
+ 1 7393
+ 7394 7274
+ 7280 7281
+ 5 7396
+ 7397 7285
= 7398 1
+ 7393 7274
+ 1 7400
+ 7396 7285
+ 5 7402
= 7403 8
+ 7396 1
+ 7280 7308
= 7405 7406
spec 7369 4850 7370
spec 7407 7274 7408
refl 7401
law 7410
subst 7404 7400 7276 7409 7411
+ 7397 1
+ 5 7405
= 7413 7414
spec 22 7393 2431
spec 7415 7274 7416
subst 7399 7401 7277 7412 7417
* 1 7386
* 5 7386
+ 7419 7420
* 5 7390
* 17 7390
+ 7422 7423
= 7424 1
+ 7394 7420
+ 7397 7423
= 7427 7413
= 7423 1
* 5 51
* 5 7385
+ 7430 7431
* 17 51
* 17 7389
+ 7433 7434
= 7435 1
+ 5 7431
+ 17 7434
= 7438 25
+ 7279 1
* 17 7440
+ 7282 70
= 7441 7442
* 112 8
+ 148 238
= 7444 7445
all 7446
spec 74 5 1230
spec 7447 7261 7448
spec 7443 364 7449
refl 7437
law 7451
subst 7439 7431 7273 7450 7452
+ 1 7434
= 7435 7454
spec 53 5 1230
refl 7432
law 7457
subst 7455 7430 5 7456 7458
subst 7436 7437 7274 7453 7459
* 17 216
+ 7433 70
= 7461 7462
spec 7447 51 7448
spec 7463 7385 7464
subst 7429 7432 7274 7460 7465
refl 7426
law 7467
subst 7428 7420 7274 7466 7468
+ 1 7423
= 7424 7470
= 7422 1
* 1 7385
+ 52 7473
* 5 7389
+ 7430 7475
= 7476 1
+ 1 7473
+ 5 7475
= 7479 8
* 5 7440
+ 7280 59
= 7481 7482
spec 74 1 1230
spec 73 7261 7484
spec 7483 364 7485
refl 7478
law 7487
subst 7480 7473 7393 7486 7488
+ 1 7475
= 7476 7490
spec 53 1 1230
refl 7474
law 7493
subst 7491 52 1 7492 7494
subst 7477 7478 7394 7489 7495
* 5 216
+ 7430 59
= 7497 7498
spec 73 51 7484
spec 7499 7385 7500
subst 7472 7474 7394 7496 7501
refl 7421
law 7503
subst 7471 7419 7394 7502 7504
subst 7425 7426 7395 7469 7505
* 7388 1
+ 59 70
= 7507 7508
spec 80 1 1230
spec 79 5 7510
spec 7509 7386 7511
subst 7392 7421 7395 7506 7512
subst 7392 7395 7277 7418 7513
* 13 847
* 7388 1282
= 7516 7507
= 1282 1
+ 7385 51
+ 7389 51
= 7520 1
+ 51 364
+ 7261 7522
+ 7279 216
+ 51 7440
= 7524 7525
+ 7320 8
+ 7320 1
+ 5 7528
= 7527 7529
all 7530
spec 34 7261 1230
spec 7531 51 7532
spec 7526 364 7533
+ 364 51
+ 7261 7535
+ 512 51
+ 7279 7537
= 7538 7440
+ 1 512
= 2347 7540
spec 15 364 1230
spec 7541 51 7542
refl 7536
law 7544
subst 7539 7535 7522 7543 7545
+ 7389 1
+ 7279 2347
= 7547 7548
+ 7320 5
+ 7550 1
= 7551 7527
all 7552
spec 23 7261 1230
spec 7553 364 7554
spec 7549 51 7555
subst 7521 7536 7523 7546 7556
subst 7521 7523 7386 7534 7557
s 7385
= 1 7520
+ 7385 0
s 7561
+ 7389 0
s 7563
= 7564 193
add0 7385
law 7566
refl 7562
law 7568
subst 7565 7561 7385 7567 7569
addS 7385 0
law 7571
subst 7521 7562 7559 7570 7572
refl 7519
law 7574
subst 7560 7519 7559 7573 7575
= 1282 193
= 1281 1
+ 51 127
* 7579 364
* 7522 512
= 7581 1
+ 364 7261
spec 7541 7261 7542
+ 816 7261
+ 1078 7279
+ 1 7279
= 7586 7587
spec 56 364 1230
refl 7585
law 7590
subst 7588 816 364 7589 7591
* 7522 1
+ 55 4240
= 7593 7594
spec 2486 127 2487
spec 7595 364 7596
subst 7582 7585 7583 7592 7597
subst 7582 7583 7385 7584 7598
* 1 512
= 1281 7600
= 563 1
+ 127 51
= 4646 4778
spec 15 127 1230
spec 7604 51 7605
= 1 7535
= 7535 1
+ 127 0
s 7609
+ 364 0
s 7611
= 7612 193
add0 127
law 7614
refl 7610
law 7616
subst 7613 7609 127 7615 7617
addS 127 0
law 7619
subst 7608 7610 561 7618 7620
refl 7603
law 7622
subst 7607 7603 561 7621 7623
subst 7602 7603 7579 7606 7624
refl 846
law 7626
subst 7601 561 7579 7625 7627
subst 7578 7580 7385 7599 7628
refl 847
law 7630
subst 7577 846 7385 7629 7631
subst 7518 7559 7519 7576 7632
subst 7518 7519 7386 7558 7633
refl 7515
law 7635
subst 7517 847 7386 7634 7636
= 7238 1287
spec 6786 1 6787
refl 7234
law 7640
subst 7638 8 13 7639 7641
subst 7384 7515 7387 7637 7642
subst 7384 7387 7277 7514 7643
refl 7235
law 7645
subst 7383 7234 7277 7644 7646
subst 7272 7278 7270 7382 7647
subst 7271 7235 7270 7648 7646
+ 7267 7394
+ 7283 127
+ 7282 7651
+ 17 7652
+ 7653 7397
= 7654 1
+ 4850 7266
+ 7262 7656
+ 1 7657
+ 5 7658
+ 7281 7652
+ 7280 7660
+ 5 7661
+ 17 7662
= 7663 1
+ 5 7657
+ 1 7665
+ 17 7661
+ 5 7667
= 7668 8
= 7667 1
+ 5 7656
+ 7262 7671
+ 17 7660
+ 7280 7673
= 7674 7301
+ 17 7308
+ 7281 25
= 7676 7677
all 2418
spec 34 5 1230
spec 7679 4850 7680
spec 7678 7266 7681
refl 7672
law 7683
subst 7675 7671 7268 7682 7684
+ 17 7301
+ 7280 25
= 7686 7687
spec 7679 7262 7680
spec 7688 7656 7689
subst 7670 7672 7269 7685 7690
refl 7666
law 7692
subst 7669 7665 7269 7691 7693
spec 7679 1 7680
spec 32 7657 7695
subst 7664 7666 7270 7694 7696
+ 7266 7394
+ 5 7698
+ 7652 7397
+ 17 7700
= 7701 25
= 7700 1
+ 4850 7265
+ 7262 7704
+ 1 7705
+ 7263 7706
+ 7281 7651
+ 7280 7708
+ 5 7709
+ 7282 7710
= 7711 1
+ 7263 7705
+ 1 7713
+ 7282 7709
+ 5 7715
= 7716 8
= 7715 1
+ 7263 7704
+ 7262 7719
+ 7282 7708
+ 7280 7721
= 7722 7301
+ 7282 7308
+ 7282 1
+ 7281 7725
= 7724 7726
+ 7321 1
+ 5 7728
= 7324 7729
all 7730
spec 34 7263 1230
spec 7731 4850 7732
spec 7727 7265 7733
refl 7720
law 7735
subst 7723 7719 7656 7734 7736
+ 7282 7301
+ 7280 7725
= 7738 7739
spec 7731 7262 7732
spec 7740 7704 7741
subst 7718 7720 7657 7737 7742
refl 7714
law 7744
subst 7717 7713 7657 7743 7745
+ 7282 8
+ 5 7725
= 7747 7748
spec 7731 1 7732
spec 7749 7705 7750
subst 7712 7714 7658 7746 7751
+ 7265 7394
+ 7263 7753
+ 7651 7397
+ 7282 7755
= 7756 7725
= 7755 1
+ 4850 112
+ 7262 7759
+ 1 7760
+ 7264 7761
+ 7281 127
+ 7280 7763
+ 5 7764
+ 7283 7765
= 7766 1
+ 7264 7760
+ 1 7768
+ 7283 7764
+ 5 7770
= 7771 8
= 7770 1
+ 7264 7759
+ 7262 7774
+ 7283 7763
+ 7280 7776
= 7777 7301
+ 7283 7308
+ 7281 7317
= 7779 7780
* 112 519
+ 7782 8
+ 7782 1
+ 5 7784
= 7783 7785
all 7786
spec 34 7264 1230
spec 7787 4850 7788
spec 7781 112 7789
refl 7775
law 7791
subst 7778 7774 7704 7790 7792
+ 7283 7301
+ 7280 7317
= 7794 7795
spec 7787 7262 7788
spec 7796 7759 7797
subst 7773 7775 7705 7793 7798
refl 7769
law 7800
subst 7772 7768 7705 7799 7801
+ 7283 8
+ 5 7317
= 7803 7804
spec 7787 1 7788
spec 7805 7760 7806
subst 7767 7769 7706 7802 7807
+ 112 7394
+ 7264 7809
+ 127 7397
+ 7283 7811
= 7812 7317
= 7811 1
+ 112 7393
+ 1 7815
+ 127 7396
+ 5 7817
= 7818 8
= 7817 1
+ 112 4850
+ 7262 7821
+ 127 7281
+ 7280 7823
= 7824 7301
= 128 4775
spec 15 112 1230
spec 7826 4850 7827
refl 7822
law 7829
subst 7825 7821 7759 7828 7830
+ 127 7301
+ 7280 128
= 7832 7833
+ 364 8
+ 5 4646
= 7835 7836
all 7837
spec 34 112 1230
spec 7838 7262 7839
spec 7834 4850 7840
subst 7820 7822 7760 7831 7841
refl 7816
law 7843
subst 7819 7815 7760 7842 7844
spec 7838 1 7839
spec 2421 7393 7846
subst 7814 7816 7761 7845 7847
refl 7810
law 7849
subst 7813 7809 7761 7848 7850
+ 7651 1
+ 7283 128
= 7852 7853
+ 7782 5
+ 7855 1
= 7856 7783
all 7857
spec 23 7264 1230
spec 7858 112 7859
spec 7854 7394 7860
subst 7758 7810 7762 7851 7861
subst 7758 7762 7706 7808 7862
refl 7754
law 7864
subst 7757 7753 7706 7863 7865
+ 7652 1
+ 7282 7852
= 7867 7868
spec 7326 7265 7327
spec 7869 7394 7870
subst 7703 7754 7707 7866 7871
subst 7703 7707 7658 7752 7872
refl 7699
law 7874
subst 7702 7698 7658 7873 7875
+ 7653 1
+ 17 7867
= 7877 7878
spec 7337 7266 7338
spec 7879 7394 7880
subst 7655 7699 7659 7876 7881
subst 7655 7659 7270 7697 7882
+ 7267 6074
+ 7653 7251
= 7885 7877
= 7251 1
* 7386 1
* 7390 5
= 7889 1
* 7385 1
+ 55 7891
* 7389 5
+ 1042 7893
= 7894 1
+ 1 7891
+ 5 7893
= 7897 8
= 7893 1
* 7261 1
+ 7900 4240
* 7279 5
+ 7902 4423
= 7903 1
+ 7262 4240
+ 7280 4423
= 7906 7301
* 512 1
= 7908 7600
spec 66 364 1230
spec 7909 1 7910
refl 7905
law 7912
subst 7907 4240 4850 7911 7913
+ 1 4423
= 7903 7915
= 7902 1
* 127 4850
* 364 7281
= 7919 1
* 1 127
* 7921 364
* 7264 1
* 5 4240
= 7923 7924
spec 86 1 1230
spec 85 127 7926
spec 7925 364 7927
* 4199 364
* 4398 512
= 7930 7600
= 4240 4850
spec 66 127 1230
spec 7932 1 7933
refl 7929
law 7935
subst 7931 4199 7921 7934 7936
= 1 7930
* 4398 1
* 364 59
= 7939 7940
* 4423 1
* 512 59
= 7942 7943
all 7944
spec 86 127 1230
spec 7945 1 7946
spec 7941 364 7947
subst 7938 7929 7918 7948 7936
subst 7920 7929 7922 7937 7949
subst 7920 7922 7262 7928 7950
* 127 4240
* 364 4423
= 7953 4240
refl 7952
law 7955
subst 7954 4240 4850 7911 7956
* 7279 1
* 364 7908
= 7958 7959
spec 7945 364 7946
spec 7960 1 7961
subst 7917 7952 7918 7957 7962
subst 7917 7918 7262 7951 7963
refl 7901
law 7965
subst 7916 7900 7262 7964 7966
subst 7904 7905 7393 7914 7967
* 7389 1
+ 7958 7908
= 7969 7970
* 7550 1
* 7320 1
+ 7973 59
= 7972 7974
all 7975
spec 80 7261 1230
spec 7976 364 7977
spec 7971 1 7978
subst 7899 7901 7393 7968 7979
refl 7896
law 7981
subst 7898 7891 7393 7980 7982
+ 1 7893
= 7894 7984
refl 7892
law 7986
subst 7985 55 1 2457 7987
subst 7895 7896 7394 7983 7988
* 7390 1
+ 55 7969
= 7990 7991
spec 2486 7385 2487
spec 7992 1 7993
subst 7890 7892 7394 7989 7994
= 7251 64
subst 7996 847 7386 7634 7254
subst 7887 7888 7394 7995 7997
refl 7884
law 7999
subst 7886 6074 7394 7998 8000
+ 1 7251
= 7259 8002
= 7248 1
= 7248 4775
= 7247 1
= 7247 70
refl 7241
law 8008
subst 8007 847 7386 7634 8009
subst 8006 7420 7274 7466 8010
refl 7242
law 8012
subst 8005 7241 7274 8011 8013
subst 8004 7304 7267 7341 8014
+ 7242 6074
refl 8016
law 8017
subst 8003 7242 7267 8015 8018
subst 7260 7884 7650 8001 8019
subst 7260 7650 7270 7883 8020
subst 7260 7270 7235 7649 8021
subst 7250 6074 17 7258 8022
subst 7240 7242 512 7246 8023
mp 7236 7237 8024
intro 8025
mp 7233 1230 8026
intro 8027
gen 8028
mp 7227 1230 8029
intro 8030
dne 8031
mp 7224 1230 8032
intro 8033
gen 8034
mp 465 7219 8035
intro 8036
dne 8037
mp 479 7213 8038
intro 8039
intro 8040
intro 8041
gen 8042
gen 8043
gen 8044
gen 8045
gen 8046
mp 489 7206 8047
intro 8048
* 666 722
+ 112 8050
= 8051 1
* 5 112
* 1 8053
* 17 112
* 1 8055
* 112 112
* 17 8057
* 1 8058
+ 17 8055
+ 5 8060
+ 8059 8061
+ 8056 8062
+ 8054 8063
+ 64 8064
* 5 722
+ 8066 112
* 8067 561
+ 8068 17
= 1 8069
= 8069 1
+ 8059 8060
+ 8056 8072
+ 8054 8073
+ 64 8074
+ 8075 5
* 5 17
* 17 127
* 5 8078
* 112 127
* 5 8080
* 127 127
* 112 8082
* 5 8083
+ 112 8080
+ 8084 8085
+ 8081 8086
+ 8079 8087
+ 8077 8088
+ 8089 17
= 8090 1
+ 8074 5
+ 64 8092
+ 8088 17
+ 8077 8094
+ 8077 1
= 8095 8096
= 8094 1
+ 8073 5
+ 8054 8099
+ 8087 17
+ 8079 8101
+ 8079 1
= 8102 8103
= 8101 1
+ 8072 5
+ 8056 8106
+ 8086 17
+ 8081 8108
+ 8081 1
= 8109 8110
= 8108 1
+ 8060 5
+ 8059 8113
+ 8085 17
+ 8084 8115
+ 8084 1
= 8116 8117
= 8115 1
+ 5 8055
+ 17 8120
+ 112 25
+ 17 113
= 8122 8123
spec 2422 5 2423
spec 8124 8055 8125
+ 8055 5
+ 17 8127
+ 8080 17
+ 112 8129
= 8130 113
+ 8080 1
+ 1 8080
= 8132 8133
spec 15 8055 1230
spec 8134 5 8135
refl 8128
law 8137
subst 8131 8127 8120 8136 8138
+ 8085 1
+ 112 8132
= 8140 8141
+ 5046 1
= 8143 2419
all 8144
spec 23 17 1230
spec 8145 8055 8146
spec 8142 5 8147
subst 8119 8128 8121 8139 8148
subst 8119 8121 8061 8126 8149
refl 8114
law 8151
subst 8118 8113 8061 8150 8152
+ 8086 1
+ 8084 8140
= 8154 8155
* 364 364
* 127 8157
* 17 8158
+ 8159 5
+ 8160 1
+ 8159 8
= 8161 8162
all 8163
spec 23 8059 1230
spec 8164 8060 8165
spec 8156 5 8166
subst 8112 8114 8062 8153 8167
refl 8107
law 8169
subst 8111 8106 8062 8168 8170
+ 8087 1
+ 8081 8154
= 8172 8173
* 17 7261
+ 8175 5
+ 8176 1
+ 8175 8
= 8177 8178
all 8179
spec 23 8056 1230
spec 8180 8072 8181
spec 8174 5 8182
subst 8105 8107 8063 8171 8183
refl 8100
law 8185
subst 8104 8099 8063 8184 8186
+ 8088 1
+ 8079 8172
= 8188 8189
* 112 364
* 17 8191
+ 8192 5
+ 8193 1
+ 8192 8
= 8194 8195
all 8196
spec 23 8054 1230
spec 8197 8073 8198
spec 8190 5 8199
subst 8098 8100 8064 8187 8200
refl 8093
law 8202
subst 8097 8092 8064 8201 8203
+ 8089 1
+ 8077 8188
= 8205 8206
+ 8127 1
+ 8055 8
= 8208 8209
all 8210
spec 23 64 1230
spec 8211 8074 8212
spec 8207 5 8213
subst 8091 8093 8065 8204 8214
= 8069 42
= 8068 1
+ 8056 17
+ 64 8218
+ 51 112
* 8219 8220
+ 8081 112
+ 8077 8222
* 8223 7579
= 8224 1
+ 64 8054
+ 8226 8073
+ 8077 8079
+ 8228 1
+ 8077 8103
= 8229 8230
spec 8211 8054 8212
spec 8231 8073 8232
* 64 8220
* 8218 8220
+ 8234 8235
* 8077 7579
* 8222 7579
+ 8237 8238
= 8239 1
+ 8226 8235
+ 8228 8238
= 8242 8229
= 8238 1
+ 8056 8059
+ 8245 8060
+ 8081 8084
+ 8247 1
+ 8081 8117
= 8248 8249
spec 8180 8059 8181
spec 8250 8060 8251
* 8056 8220
* 17 8220
+ 8253 8254
* 8081 7579
* 112 7579
+ 8256 8257
= 8258 1
+ 8245 8254
+ 8247 8257
= 8261 8248
= 8257 1
+ 7433 8055
* 112 51
+ 8265 8080
= 8266 8133
spec 53 17 1230
refl 8264
law 8269
subst 8267 7433 17 8268 8270
* 112 216
+ 8265 238
= 8272 8273
* 127 8
+ 731 4199
= 8275 8276
all 8277
spec 74 17 1230
spec 8278 51 8279
spec 8274 112 8280
subst 8263 8264 8060 8271 8281
refl 8260
law 8283
subst 8262 8254 8060 8282 8284
+ 1 8257
= 8258 8286
= 8256 1
* 8056 51
* 8056 112
+ 8289 8290
* 8081 51
* 8081 127
+ 8292 8293
= 8294 1
+ 8056 8290
+ 8081 8293
= 8297 8110
= 8293 1
* 8055 112
* 1 8300
* 8080 127
* 5 8302
= 8303 59
* 8080 1
* 112 4199
= 8305 8306
* 731 1
* 127 59
= 8308 8309
all 8310
spec 86 17 1230
spec 8311 112 8312
spec 8307 112 8313
refl 8301
law 8315
subst 8304 8300 8058 8314 8316
* 8081 1
* 5 8305
= 8318 8319
spec 85 8055 7926
spec 8320 112 8321
subst 8299 8301 8059 8317 8322
refl 8296
law 8324
subst 8298 8290 8059 8323 8325
+ 1 8293
= 8294 8327
spec 53 8056 1230
refl 8291
law 8330
subst 8328 8289 8056 8329 8331
subst 8295 8296 8245 8326 8332
* 8081 216
+ 8292 8318
= 8334 8335
* 8175 8
* 8175 5
* 8175 1
+ 8338 8339
= 8337 8340
all 8341
spec 74 8056 1230
spec 8342 51 8343
spec 8336 112 8344
subst 8288 8291 8245 8333 8345
refl 8255
law 8347
subst 8287 8253 8245 8346 8348
subst 8259 8260 8246 8285 8349
* 8222 1
+ 8318 238
= 8351 8352
* 8176 1
+ 8339 59
= 8354 8355
all 8356
spec 80 8056 1230
spec 8357 17 8358
spec 8353 8220 8359
subst 8244 8255 8246 8350 8360
subst 8244 8246 8073 8252 8361
refl 8241
law 8363
subst 8243 8235 8073 8362 8364
+ 1 8238
= 8239 8366
= 8237 1
* 64 51
* 64 112
+ 8369 8370
* 8077 51
* 8077 127
+ 8372 8373
= 8374 1
+ 64 8370
+ 8077 8373
= 8377 8096
* 8077 1
* 5 70
= 8379 8380
spec 85 5 7926
spec 8381 112 8382
refl 8376
law 8384
subst 8378 8370 8054 8383 8385
+ 1 8373
= 8374 8387
spec 53 64 1230
refl 8371
law 8390
subst 8388 8369 64 8389 8391
subst 8375 8376 8226 8386 8392
* 8077 216
+ 8372 8379
= 8394 8395
* 8055 8
* 8055 5
* 8055 1
+ 8398 8399
= 8397 8400
all 8401
spec 74 64 1230
spec 8402 51 8403
spec 8396 112 8404
subst 8368 8371 8226 8393 8405
refl 8236
law 8407
subst 8367 8234 8226 8406 8408
subst 8240 8241 8227 8365 8409
* 8223 1
+ 8379 8351
= 8411 8412
* 8127 1
+ 8399 59
= 8414 8415
all 8416
spec 80 64 1230
spec 8417 8218 8418
spec 8413 8220 8419
subst 8225 8236 8227 8410 8420
subst 8225 8227 8075 8233 8421
* 8219 283
* 8223 561
= 8424 8411
= 561 1
+ 112 51
spec 7826 51 7827
= 1 7603
= 7603 1
+ 112 0
s 8431
= 7610 193
add0 112
law 8434
refl 8432
law 8436
subst 8433 8431 112 8435 8437
addS 112 0
law 8439
subst 8430 8432 283 8438 8440
refl 8427
law 8442
subst 8429 8427 283 8441 8443
subst 8426 8427 8220 8428 8444
refl 8423
law 8446
subst 8425 283 8220 8445 8447
* 1 561
= 8068 8449
= 8067 1
+ 64 8056
+ 8452 17
+ 8077 8081
+ 8454 1
+ 8077 8110
= 8455 8456
spec 8211 8056 8212
spec 8457 17 8458
= 8067 5249
= 8066 1
* 1 8120
* 5 25
+ 8077 59
= 8463 8464
spec 73 5 7484
spec 8465 8055 8466
= 8066 59
= 722 1
= 722 42
= 4199 7921
spec 66 112 1230
spec 8471 17 8472
refl 445
law 8474
subst 8470 348 8055 8473 8475
subst 8469 8127 8120 8136 8476
refl 448
law 8478
subst 8468 445 8120 8477 8479
subst 8461 8462 8452 8467 8480
refl 449
law 8482
subst 8460 448 8452 8481 8483
subst 8451 8453 8219 8459 8484
refl 450
law 8486
subst 8450 449 8219 8485 8487
subst 8217 8423 8221 8448 8488
subst 8217 8221 8075 8422 8489
refl 451
law 8491
subst 8216 450 8075 8490 8492
subst 8071 8076 8065 8215 8493
subst 8070 451 8065 8494 8492
+ 8059 8120
+ 8056 8496
+ 8054 8497
+ 64 8498
+ 17 8499
+ 17 8080
+ 8084 8501
+ 8081 8502
+ 8079 8503
+ 8077 8504
+ 112 8505
= 8506 1
+ 17 8498
+ 64 8508
+ 112 8504
+ 8077 8510
= 8511 8096
= 8510 1
+ 17 8497
+ 8054 8514
+ 112 8503
+ 8079 8516
= 8517 8103
= 8516 1
+ 17 8496
+ 8056 8520
+ 112 8502
+ 8081 8522
= 8523 8110
= 8522 1
+ 8059 8121
+ 112 8501
+ 8084 8527
= 8528 8117
refl 8526
law 8530
subst 8529 8121 8061 8126 8531
+ 112 8117
+ 8084 113
= 8533 8534
spec 2422 8059 2423
spec 8535 8120 8536
subst 8525 8526 8062 8532 8537
refl 8521
law 8539
subst 8524 8520 8062 8538 8540
+ 112 8110
+ 8081 113
= 8542 8543
spec 2422 8056 2423
spec 8544 8496 8545
subst 8519 8521 8063 8541 8546
refl 8515
law 8548
subst 8518 8514 8063 8547 8549
+ 112 8103
+ 8079 113
= 8551 8552
spec 2422 8054 2423
spec 8553 8497 8554
subst 8513 8515 8064 8550 8555
refl 8509
law 8557
subst 8512 8508 8064 8556 8558
+ 112 8096
+ 8077 113
= 8560 8561
spec 2422 64 2423
spec 8562 8498 8563
subst 8507 8509 8065 8559 8564
= 8051 113
= 8050 1
+ 1 2530
+ 51 8568
* 8569 8120
* 5 127
+ 5 8571
+ 51 8572
* 8573 8501
= 8574 1
+ 8054 8245
+ 64 8576
+ 8120 8577
+ 8079 8247
+ 8077 8579
+ 8501 8580
= 8581 1
+ 8059 8055
+ 8056 8583
+ 8054 8584
+ 64 8585
+ 5 8586
+ 8084 8080
+ 8081 8588
+ 8079 8589
+ 8077 8590
+ 17 8591
= 8592 1
+ 5 8585
+ 64 8594
+ 17 8590
+ 8077 8596
= 8597 8096
= 8596 1
+ 5 8584
+ 8054 8600
+ 17 8589
+ 8079 8602
= 8603 8103
= 8602 1
+ 5 8583
+ 8056 8606
+ 17 8588
+ 8081 8608
= 8609 8110
+ 17 8117
+ 8084 25
= 8611 8612
spec 7679 8059 7680
spec 8613 8055 8614
refl 8607
law 8616
subst 8610 8606 8496 8615 8617
+ 17 8110
+ 8081 25
= 8619 8620
spec 7679 8056 7680
spec 8621 8583 8622
subst 8605 8607 8497 8618 8623
refl 8601
law 8625
subst 8604 8600 8497 8624 8626
+ 17 8103
+ 8079 25
= 8628 8629
spec 7679 8054 7680
spec 8630 8584 8631
subst 8599 8601 8498 8627 8632
refl 8595
law 8634
subst 8598 8594 8498 8633 8635
+ 17 8096
+ 8077 25
= 8637 8638
spec 7679 64 7680
spec 8639 8585 8640
subst 8593 8595 8499 8636 8641
+ 8055 8577
+ 5 8643
+ 8080 8580
+ 17 8645
= 8646 25
= 8645 1
+ 8055 8576
+ 64 8649
+ 8080 8579
+ 8077 8651
= 8652 8096
= 8651 1
+ 8055 8245
+ 8054 8655
+ 8080 8247
+ 8079 8657
= 8658 8103
= 8657 1
+ 8055 8059
+ 8056 8661
+ 8080 8084
+ 8081 8663
= 8664 8110
spec 8134 8059 8135
refl 8662
law 8667
subst 8665 8661 8583 8666 8668
+ 8080 8110
+ 8081 8132
= 8670 8671
+ 7261 8
+ 7261 1
+ 5 8674
= 8673 8675
all 8676
spec 34 8055 1230
spec 8677 8056 8678
spec 8672 8059 8679
subst 8660 8662 8584 8669 8680
refl 8656
law 8682
subst 8659 8655 8584 8681 8683
+ 8080 8103
+ 8079 8132
= 8685 8686
spec 8677 8054 8678
spec 8687 8245 8688
subst 8654 8656 8585 8684 8689
refl 8650
law 8691
subst 8653 8649 8585 8690 8692
+ 8080 8096
+ 8077 8132
= 8694 8695
spec 8677 64 8678
spec 8696 8576 8697
subst 8648 8650 8586 8693 8698
refl 8644
law 8700
subst 8647 8643 8586 8699 8701
+ 8501 1
+ 17 8132
= 8703 8704
spec 7337 8055 7338
spec 8705 8577 8706
subst 8582 8644 8587 8702 8707
subst 8582 8587 8499 8642 8708
* 51 8120
* 8568 8120
+ 8710 8711
* 51 8501
* 8572 8501
+ 8713 8714
= 8715 1
+ 8120 8711
+ 8501 8714
= 8718 8703
= 8714 1
+ 8054 8059
+ 8452 8721
+ 8079 8084
+ 8454 8723
= 8724 1
+ 8056 8721
+ 64 8726
+ 8081 8723
+ 8077 8728
= 8729 8096
+ 8081 8103
+ 8079 8110
= 8731 8732
+ 8175 1
+ 5 8734
= 8178 8735
all 8736
spec 34 8056 1230
spec 8737 8054 8738
spec 8733 8059 8739
refl 8727
law 8741
subst 8730 8726 8576 8740 8742
spec 8457 8721 8458
subst 8725 8727 8577 8743 8744
* 2530 8120
+ 8462 8746
* 5 8501
* 8571 8501
+ 8748 8749
= 8750 1
+ 8452 8746
+ 8454 8749
= 8753 8455
= 8749 1
* 2530 5
* 2530 8055
+ 8756 8757
* 8571 17
* 8571 8080
+ 8759 8760
= 8761 1
+ 8054 8757
+ 8079 8760
= 8764 8103
= 8760 1
* 112 8055
* 1 8767
* 127 8080
* 5 8769
= 8770 59
= 8769 1
* 348 112
* 721 127
= 8774 7921
refl 8773
law 8776
subst 8775 348 8055 8473 8777
= 1 8774
* 721 1
* 127 238
= 8780 8781
all 7941
spec 86 112 1230
spec 8783 17 8784
spec 8782 112 8785
subst 8779 8773 8767 8786 8777
subst 8772 8773 8300 8778 8787
subst 8772 8300 8058 8314 8788
refl 8768
law 8790
subst 8771 8767 8058 8789 8791
* 8571 1
* 5 4199
= 8793 8794
spec 85 112 7926
spec 8795 8055 8796
subst 8766 8768 8059 8792 8797
refl 8763
law 8799
subst 8765 8757 8059 8798 8800
+ 1 8760
= 8761 8802
= 8759 1
* 1 148
* 5 146
= 8806 59
spec 8471 5 8472
refl 8805
law 8809
subst 8807 148 8053 8808 8810
spec 8795 5 8796
subst 8804 8805 8054 8811 8812
refl 8758
law 8814
subst 8803 8756 8054 8813 8815
subst 8762 8763 8721 8801 8816
* 8571 25
+ 8759 8793
= 8818 8819
* 17 364
* 8821 8
* 8821 5
* 8821 1
+ 8823 8824
= 8822 8825
all 8826
spec 74 2530 1230
spec 8827 5 8828
spec 8820 8055 8829
subst 8755 8758 8721 8817 8830
refl 8752
law 8832
subst 8754 8746 8721 8831 8833
+ 1 8749
= 8750 8835
refl 8747
law 8837
subst 8836 8462 8452 8467 8838
subst 8751 8752 8722 8834 8839
* 8572 1
+ 59 8793
= 8841 8842
spec 79 2530 7510
spec 8843 8120 8844
subst 8720 8747 8722 8840 8845
subst 8720 8722 8577 8745 8846
refl 8717
law 8848
subst 8719 8711 8577 8847 8849
+ 1 8714
= 8715 8851
= 8713 1
* 51 8055
+ 1042 8854
* 51 8080
+ 2444 8856
= 8857 1
+ 5 8854
+ 17 8856
= 8860 25
spec 56 8055 1230
refl 8859
law 8863
subst 8861 8854 8055 8862 8864
+ 1 8856
= 8857 8866
spec 56 5 1230
refl 8855
law 8869
subst 8867 1042 5 8868 8870
subst 8858 8859 8120 8865 8871
* 51 25
+ 2444 55
= 8873 8874
spec 2465 5 2466
spec 8875 8055 8876
subst 8853 8855 8120 8872 8877
refl 8712
law 8879
subst 8852 8710 8120 8878 8880
subst 8716 8717 8578 8850 8881
* 8573 1
+ 55 8841
= 8883 8884
spec 2486 8568 2487
spec 8885 8120 8886
subst 8575 8712 8578 8882 8887
subst 8575 8578 8499 8709 8888
* 8569 445
* 8573 722
= 8891 8883
refl 8890
law 8893
subst 8892 445 8120 8477 8894
* 1 722
= 8050 8896
= 666 1
+ 8568 51
+ 8572 51
= 8900 1
+ 51 2530
+ 1 8902
+ 5 216
+ 51 8
= 8904 8905
spec 34 1 1230
spec 33 51 8907
spec 8906 2530 8908
+ 2530 51
+ 1 8910
+ 8571 51
+ 5 8912
= 8913 8
+ 8571 1
+ 1 8571
= 8915 8916
spec 15 2530 1230
spec 8917 51 8918
refl 8911
law 8920
subst 8914 8910 8902 8919 8921
+ 8572 1
+ 5 8915
= 8923 8924
spec 22 2530 2431
spec 8925 51 8926
subst 8901 8911 8903 8922 8927
subst 8901 8903 8569 8909 8928
s 8568
= 1 8900
+ 8568 0
s 8932
+ 8572 0
s 8934
= 8935 193
add0 8568
law 8937
refl 8933
law 8939
subst 8936 8932 8568 8938 8940
addS 8568 0
law 8942
subst 8901 8933 8930 8941 8943
refl 8899
law 8945
subst 8931 8899 8930 8944 8946
= 666 193
= 568 1
* 8220 1
* 7579 5
= 8951 1
+ 55 238
+ 1042 731
= 8954 1
+ 1 238
+ 5 731
= 8957 8
spec 8471 1 8472
refl 8956
law 8960
subst 8958 238 2530 8959 8961
+ 1 731
= 8954 8963
refl 8953
law 8965
subst 8964 55 1 2457 8966
subst 8955 8956 8568 8962 8967
* 7579 1
+ 55 4199
= 8969 8970
spec 2486 112 2487
spec 8971 1 8972
subst 8952 8953 8568 8968 8973
= 568 64
refl 288
law 8976
subst 8975 283 8220 8445 8977
subst 8949 8950 8568 8974 8978
refl 444
law 8980
subst 8948 288 8568 8979 8981
subst 8898 8930 8899 8947 8982
subst 8898 8899 8569 8929 8983
refl 446
law 8985
subst 8897 444 8569 8984 8986
subst 8567 8890 8570 8895 8987
subst 8567 8570 8499 8889 8988
refl 447
law 8990
subst 8566 446 8499 8989 8991
subst 8052 8500 8065 8565 8992
subst 8052 8065 451 8495 8993
gen 8994
gen 8995
gen 8996
gen 8997
mp 456 8049 8998
intro 8999
imp 423 6812
all 9001
imp 9002 89
all 9003
imp 9004 89
imp 204 9005
all 9006
spec 9006 1 1230
spec 92 1 1230
mp 92 9008 9009
intro 9010
imp 287 6812
all 9012
imp 9013 89
all 9014
imp 9015 89
imp 379 9016
imp 9006 9017
all 9018
= 7 0
imp 9020 89
all 9021
imp 9022 89
imp 9023 434
all 9024
imp 9025 89
all 9026
imp 9027 89
imp 97 9028
ind 9006
s 4668
* 9031 1
* 303 0
s 9033
= 9032 9034
imp 9035 89
all 9036
imp 9037 89
imp 9023 9038
all 9039
spec 9026 0 1230
spec 181 1 1230
imp 97 186
imp 5452 9043
= 665 17
imp 9045 89
all 9046
imp 9047 89
imp 108 4821
imp 9048 9049
all 9050
spec 125 193 1230
spec 9051 0 9052
spec 9044 1 9053
mp 9023 9054 1230
spec 97 1 1230
mp 97 9055 9056
mp 180 9042 9057
intro 9058
dne 9059
intro 9060
gen 9061
mp 9040 9041 9062
intro 9063
intro 9064
mp 9029 9030 9065
spec 2839 5 2841
mp 102 9067 2843
mp 379 9068 1230
mp 204 1230 9069
= 7 561
imp 9071 89
all 9072
imp 9073 89
* 1282 17
s 9075
= 6822 9076
imp 9077 89
all 9078
imp 9079 89
imp 9074 9080
all 9081
imp 9082 89
all 9083
imp 9084 89
* 384 5
= 9086 7016
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
= 169 112
imp 9093 89
all 9094
imp 9095 89
* 514 5
= 9097 7027
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 756 9104
imp 2923 9105
imp 5572 9106
imp 4218 9107
imp 4658 5619
imp 229 9109
all 9110
* 685 5
s 7059
= 9112 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 379 9120
imp 5705 9121
imp 9111 9122
imp 5615 9123
all 9124
= 216 519
imp 9126 89
all 9127
imp 9128 89
= 59 690
imp 9130 89
all 9131
imp 9132 89
imp 363 9133
imp 229 9134
all 9135
* 4928 5
* 883 1
s 9138
= 9137 9139
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 379 9146
imp 375 9147
imp 9136 9148
imp 9129 9149
all 9150
all 9151
spec 400 112 1230
spec 9152 17 9153
spec 9125 17 9154
spec 9108 5 9155
mp 359 9156 1230
mp 371 9157 1230
mp 1302 9158 1304
mp 9096 9159 1230
= 7 563
imp 9161 89
all 9162
imp 9163 89
* 2903 17
s 9165
= 7174 9166
imp 9167 89
all 9168
imp 9169 89
imp 9164 9170
all 9171
imp 9172 89
all 9173
imp 9174 89
= 7 1727
imp 9176 89
all 9177
imp 9178 89
* 5850 1
* 5878 17
s 9181
= 9180 9182
imp 9183 89
all 9184
imp 9185 89
imp 9179 9186
all 9187
imp 9188 89
all 9189
imp 9190 89
* 127 9166
+ 9192 17
* 2903 9193
s 9194
= 7174 9195
imp 9196 89
all 9197
imp 9198 89
imp 9164 9199
all 9200
* 17 7016
+ 9202 1
spec 9189 9203 1230
* 4928 1
= 9205 5
imp 9206 89
all 9207
imp 9208 89
s 7251
* 6871 9210
* 112 9210
+ 9212 5
* 1282 9213
s 9214
= 1 9195
* 2903 1
s 9217
* 127 9218
+ 9219 1
* 2903 9220
s 9221
* 7148 9218
= 9222 9223
* 5878 1
s 9225
* 5 9226
+ 9227 1
* 5878 9228
s 9229
* 5878 5
s 9231
* 9232 9226
= 9230 9233
all 9234
spec 411 1282 1230
spec 9235 112 9236
spec 9224 5 9237
refl 9215
law 9239
subst 9216 9215 9211 9238 9240
imp 3828 89
* 7148 9166
= 7174 9243
imp 9244 89
all 9245
imp 9246 89
* 5878 364
s 9248
= 9205 9249
imp 9250 89
all 9251
imp 9252 89
* 9249 5
= 9205 9254
imp 9255 89
all 9256
imp 9257 89
imp 9253 9258
= 7107 17
imp 9260 89
all 9261
imp 9262 89
= 7107 69
imp 9264 89
all 9265
imp 9266 89
imp 9263 9267
all 9268
* 193 512
s 9270
spec 249 9271 1230
spec 9269 6871 9272
spec 9259 9210 9273
= 9180 9249
imp 9275 89
all 9276
imp 9277 89
imp 4224 9278
spec 9279 1 1230
spec 209 127 6760
spec 252 1 1230
spec 251 127 9282
mp 9164 9283 1230
mp 2866 9281 9284
mp 9242 9285 1230
mp 730 9280 9286
mp 7178 9274 9287
mp 9247 1230 9288
intro 9289
* 5878 112
s 9291
* 9249 9292
= 9180 9293
imp 9294 89
all 9295
imp 9296 89
subst 1066 1 127 1230 3037
* 1727 690
s 9299
* 9300 1
= 9301 5
imp 9302 89
all 9303
imp 9304 89
* 9210 6871
= 1 9243
* 7148 1
* 1 7148
= 9308 9309
spec 66 6871 1230
spec 9310 9210 9311
refl 9211
law 9313
subst 9307 9211 9306 9312 9314
* 563 519
s 9316
* 9317 1
= 9318 9166
imp 9319 89
all 9320
imp 9321 89
= 9301 9292
imp 9323 89
all 9324
imp 9325 89
* 9292 5
= 9301 9327
imp 9328 89
all 9329
imp 9330 89
imp 9326 9331
* 1822 888
s 9333
* 9334 1
= 9335 17
imp 9336 89
all 9337
imp 9338 89
= 9335 69
imp 9340 89
all 9341
imp 9342 89
imp 9339 9343
all 9344
* 561 512
s 9346
spec 249 9347 1230
spec 9345 9210 9348
spec 9332 6871 9349
* 9347 17
= 9351 9210
spec 9320 17 1230
mp 9352 9353 1230
intro 9354
mp 9322 9350 9355
subst 9305 9306 9211 9315 9356
subst 9297 127 1 9298 9357
mp 9247 1230 9358
intro 9359
mp 9242 9290 9360
intro 9361
dne 9362
subst 9209 9211 9215 9241 9363
intro 9364
gen 9365
mp 9201 9204 9366
intro 9367
mp 9191 1230 9368
intro 9369
gen 9370
mp 9089 1230 9371
intro 9372
dne 9373
mp 9175 1230 9374
intro 9375
gen 9376
mp 9092 9160 9377
intro 9378
dne 9379
mp 9085 1230 9380
intro 9381
gen 9382
mp 9004 9070 9383
intro 9384
dne 9385
intro 9386
intro 9387
gen 9388
mp 9019 9066 9389
mp 9007 9011 9390
intro 9391
intro 9392
gen 9393
gen 9394
mp 443 9000 9395
intro 9396
s 148
* 17 9398
+ 9399 5
* 112 9400
s 9401
= 9402 1
* 17 17
* 5 9404
* 1 9405
+ 4333 8077
+ 9406 9407
+ 51 9408
s 348
* 9410 9398
= 1 9411
= 9411 1
+ 51 8077
+ 51 4333
* 9414 9415
+ 51 8055
+ 51 8053
* 9417 9418
= 9419 1
+ 9406 8077
+ 9415 9421
* 5 8058
+ 9423 8055
+ 9418 9424
= 9425 1
+ 4333 9421
+ 51 9427
+ 8053 9424
+ 51 9429
= 9430 216
+ 9423 1
+ 8053 9432
+ 8053 1
+ 9423 9434
= 9433 9435
+ 8078 8
+ 8078 1
+ 5 9438
= 9437 9439
all 9440
spec 34 4333 1230
spec 9441 9406 9442
spec 9436 8077 9443
refl 9428
law 9445
subst 9431 9427 9408 9444 9446
+ 9418 1
+ 51 9434
= 9448 9449
+ 2482 1
= 9451 8905
all 9452
spec 23 51 1230
spec 9453 4333 9454
spec 9450 9421 9455
subst 9426 9428 9409 9447 9456
* 51 9415
* 8077 9415
+ 9458 9459
* 51 9418
* 8055 9418
+ 9461 9462
= 9463 1
+ 9415 9459
+ 9418 9462
= 9466 9448
= 9462 1
+ 8077 9406
+ 8055 1
+ 1 8055
= 9470 9471
spec 15 8077 1230
spec 9472 9406 9473
* 8077 4333
+ 8372 9475
* 8055 51
* 8055 8053
+ 9477 9478
= 9479 1
+ 8077 9475
+ 8055 9478
= 9482 9470
= 9478 1
* 1 9404
* 5 9485
* 5 8057
* 17 9487
= 9488 1
* 64 9404
spec 8381 9404 8382
* 59 9404
* 69 8057
* 1 8057
= 9493 9494
= 70 4333
spec 66 5 1230
spec 9496 1 9497
refl 9492
law 9499
subst 9495 59 64 9498 9500
= 1 9493
* 148 1
* 112 59
= 9503 9504
all 9505
spec 86 5 1230
spec 9506 1 9507
spec 84 9404 9508
subst 9502 9492 9486 9509 9500
subst 9489 9492 9490 9501 9510
subst 9489 9490 9406 9491 9511
* 17 4333
* 5 9513
* 112 8053
* 17 9515
= 9516 70
= 9515 1
* 4333 17
* 8053 1
* 5 238
= 9520 9521
spec 85 17 7926
spec 9522 17 9523
* 70 17
* 148 112
= 9526 2530
= 238 2530
spec 66 17 1230
spec 9528 1 9529
refl 9525
law 9531
subst 9527 70 4333 9530 9532
= 1 9526
spec 8311 1 8312
spec 9505 17 9535
subst 9534 9525 9513 9536 9532
subst 9518 9525 9519 9533 9537
subst 9518 9519 9485 9524 9538
refl 9514
law 9540
subst 9517 9513 9485 9539 9541
* 17 238
= 8399 9543
spec 9506 17 9507
spec 9544 4333 9545
subst 9484 9514 9486 9542 9546
subst 9484 9486 9406 9512 9547
refl 9481
law 9549
subst 9483 9475 9406 9548 9550
+ 1 9478
= 9479 9552
spec 53 8077 1230
refl 9476
law 9555
subst 9553 8372 8077 9554 9556
subst 9480 9481 9469 9551 9557
* 8055 216
+ 9477 8399
= 9559 9560
* 8080 8
* 8080 5
+ 9563 8305
= 9562 9564
all 9565
spec 74 8077 1230
spec 9566 51 9567
spec 9561 4333 9568
subst 9468 9476 9469 9558 9569
subst 9468 9469 9421 9474 9570
refl 9465
law 9572
subst 9467 9459 9421 9571 9573
+ 1 9462
= 9463 9575
= 9461 1
* 51 51
* 51 4333
+ 9578 9579
* 51 8053
+ 9578 9581
= 9582 1
+ 51 9579
+ 51 9581
= 9585 216
spec 56 4333 1230
refl 9584
law 9588
subst 9586 9579 4333 9587 9589
+ 1 9581
= 9582 9591
spec 56 51 1230
refl 9580
law 9594
subst 9592 9578 51 9593 9595
subst 9583 9584 9415 9590 9596
* 51 216
+ 9578 55
= 9598 9599
spec 2465 51 2466
spec 9600 4333 9601
subst 9577 9580 9415 9597 9602
refl 9460
law 9604
subst 9576 9458 9415 9603 9605
subst 9464 9465 9422 9574 9606
* 9417 1
+ 55 8399
= 9608 9609
spec 2486 8077 2487
spec 9610 9415 9611
subst 9420 9460 9422 9607 9612
subst 9420 9422 9409 9457 9613
* 9414 402
* 9417 9398
= 9616 9608
= 9398 1
+ 4333 51
+ 1 8053
= 9434 9620
spec 15 4333 1230
spec 9621 51 9622
s 4333
+ 8053 51
= 1 9625
= 9625 1
+ 4333 0
s 9628
+ 8053 0
s 9630
= 9631 193
add0 4333
law 9633
refl 9629
law 9635
subst 9632 9628 4333 9634 9636
addS 4333 0
law 9638
subst 9627 9629 9624 9637 9639
refl 9619
law 9641
subst 9626 9619 9624 9640 9642
= 9398 193
refl 402
law 9645
subst 9644 70 4333 9530 9646
subst 9618 9624 9619 9643 9647
subst 9618 9619 9415 9623 9648
refl 9615
law 9650
subst 9617 402 9415 9649 9651
* 1 9398
= 9411 9653
= 9410 1
+ 8077 51
spec 9472 51 9473
s 8077
+ 8055 51
= 1 9659
= 9659 1
+ 8077 0
s 9662
+ 8055 0
s 9664
= 9665 193
add0 8077
law 9667
refl 9663
law 9669
subst 9666 9662 8077 9668 9670
addS 8077 0
law 9672
subst 9661 9663 9658 9671 9673
refl 9656
law 9675
subst 9660 9656 9658 9674 9676
= 9410 193
spec 9528 5 9529
refl 407
law 9680
subst 9678 69 8077 9679 9681
subst 9655 9658 9656 9677 9682
subst 9655 9656 9414 9657 9683
refl 408
law 9685
subst 9654 407 9414 9684 9686
subst 9413 9615 9416 9652 9687
subst 9413 9416 9409 9614 9688
subst 9412 408 9409 9689 9686
+ 9408 51
+ 8053 8055
+ 9423 9692
+ 9693 51
= 9694 1
+ 51 9407
+ 9406 9696
+ 9423 216
+ 51 9432
= 9698 9699
* 17 8083
+ 9701 8
+ 9701 1
+ 5 9703
= 9702 9704
all 9705
spec 34 9406 1230
spec 9706 51 9707
spec 9700 9407 9708
+ 9407 51
+ 9406 9710
+ 9692 51
+ 9423 9712
= 9713 9432
= 9712 1
+ 4333 9414
+ 8053 216
= 9717 9449
spec 9441 51 9442
spec 9718 8077 9719
+ 4333 9656
+ 8053 9659
= 9722 9434
refl 9721
law 9724
subst 9723 9656 9414 9657 9725
+ 9692 1
+ 8053 9470
= 9727 9728
+ 8078 5
+ 9730 1
= 9731 9437
all 9732
spec 23 4333 1230
spec 9733 8077 9734
spec 9729 51 9735
subst 9715 9721 9716 9726 9736
subst 9715 9716 9696 9720 9737
refl 9711
law 9739
subst 9714 9710 9696 9738 9740
+ 9693 1
+ 9423 9727
= 9742 9743
+ 9701 5
+ 9745 1
= 9746 9702
all 9747
spec 23 9406 1230
spec 9748 9407 9749
spec 9744 51 9750
subst 9695 9711 9697 9741 9751
subst 9695 9697 9409 9709 9752
s 9408
= 1 9694
+ 9408 0
s 9756
+ 9693 0
s 9758
= 9759 193
add0 9408
law 9761
refl 9757
law 9763
subst 9760 9756 9408 9762 9764
addS 9408 0
law 9766
subst 9695 9757 9754 9765 9767
refl 9691
law 9769
subst 9755 9691 9754 9768 9770
= 9402 193
= 9401 1
* 1 8077
+ 9774 5
+ 1 9775
* 17 9776
* 5 8055
+ 9778 17
+ 5 9779
* 112 9780
= 9781 1
* 17 9775
+ 70 9783
* 112 9779
+ 148 9785
= 9786 1
+ 4333 9783
+ 8053 9785
= 9789 9434
= 9785 1
* 17 9774
+ 9792 69
* 112 9778
+ 9794 348
= 9795 1
+ 9406 69
+ 9423 348
= 9798 9432
refl 9797
law 9800
subst 9799 69 8077 9679 9801
+ 1 348
= 9795 9803
= 9794 1
* 17 8077
* 1 9806
* 5 8767
= 9808 59
= 8767 1
* 8077 17
spec 9544 17 9545
* 69 17
= 8773 2530
refl 9813
law 9815
subst 9814 69 8077 9679 9816
= 1 8773
* 348 1
* 112 70
= 9819 9820
spec 8311 5 8312
spec 9821 17 9822
subst 9818 9813 9806 9823 9816
subst 9810 9813 9811 9817 9824
subst 9810 9811 9405 9812 9825
refl 9807
law 9827
subst 9809 9806 9405 9826 9828
* 4333 8077
spec 9522 8077 9523
* 70 8077
* 148 8055
= 9833 8056
refl 9832
law 9835
subst 9834 70 4333 9530 9836
= 1 9833
spec 9505 8077 9535
subst 9838 9832 9792 9839 9836
subst 9805 9832 9830 9837 9840
subst 9805 9830 9807 9831 9841
subst 9805 9807 9406 9829 9842
refl 9793
law 9844
subst 9804 9792 9406 9843 9845
subst 9796 9797 9421 9802 9846
+ 9778 1
* 112 9848
+ 9794 238
= 9849 9850
spec 8278 9774 8279
spec 9851 5 9852
subst 9791 9793 9421 9847 9853
refl 9788
law 9855
subst 9790 9783 9421 9854 9856
+ 1 9785
= 9786 9858
refl 9784
law 9860
subst 9859 70 4333 9530 9861
subst 9787 9788 9427 9857 9862
spec 8278 1 8279
spec 7446 9775 9864
subst 9782 9784 9427 9863 9865
subst 9782 9427 9408 9444 9866
= 9401 238
= 9400 1
+ 9775 1
+ 9779 5
= 9871 1
+ 9774 13
+ 9778 8
+ 5 9848
= 9874 9875
* 17 8080
+ 9877 8
+ 9877 1
+ 5 9879
= 9878 9880
all 9881
spec 34 9774 1230
spec 9882 1 9883
spec 9876 5 9884
+ 9774 8
+ 9778 18
= 9887 9848
refl 9886
law 9889
subst 9888 8 13 7639 9890
+ 9779 1
+ 9778 25
= 9892 9893
+ 9877 5
+ 9895 1
= 9896 9878
all 9897
spec 23 9774 1230
spec 9898 5 9899
spec 9894 1 9900
subst 9872 9886 9873 9891 9901
subst 9872 9873 9776 9885 9902
= 9400 13
= 9399 1
* 5 9415
* 17 9418
= 9907 1
+ 5 9774
spec 6786 9774 6787
* 5 4333
+ 7430 9911
* 17 8053
+ 7433 9913
= 9914 1
+ 5 9911
+ 17 9913
= 9917 25
= 9913 1
* 64 17
spec 8381 17 8382
* 59 17
* 69 112
= 9923 2530
refl 9922
law 9925
subst 9924 59 64 9498 9926
= 1 9923
spec 84 17 9508
subst 9928 9922 9911 9929 9926
subst 9919 9922 9920 9927 9930
subst 9919 9920 9774 9921 9931
refl 9916
law 9933
subst 9918 9911 9774 9932 9934
+ 1 9913
= 9914 9936
refl 9912
law 9938
subst 9937 7430 5 7456 9939
subst 9915 9916 9909 9935 9940
spec 7463 4333 7464
subst 9908 9912 9909 9941 9942
subst 9908 9909 9775 9910 9943
= 9399 70
refl 403
law 9946
subst 9945 402 9415 9649 9947
subst 9905 9906 9775 9944 9948
refl 404
law 9950
subst 9904 403 9775 9949 9951
subst 9869 9870 9776 9903 9952
refl 405
law 9954
subst 9868 404 9776 9953 9955
subst 9773 9777 9408 9867 9956
refl 406
law 9958
subst 9772 405 9408 9957 9959
subst 9403 9754 9691 9771 9960
subst 9403 9691 9409 9753 9961
subst 9403 9409 408 9690 9962
gen 9963
gen 9964
gen 9965
mp 412 9397 9966
intro 9967
* 1109 5
* 9347 1
s 9970
= 9969 9971
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
= 58 364
imp 9979 89
all 9980
spec 5571 193 1230
spec 220 1 1230
mp 220 9982 9983
= 113 127
imp 9985 89
all 9986
imp 9987 89
imp 635 186
imp 1028 9989
spec 9051 17 9052
spec 9990 112 9991
+ 193 5
= 9993 17
spec 421 5 1230
+ 6 17
= 9996 1
+ 51 13
+ 168 5
= 1 9999
= 9999 1
+ 51 17
+ 10002 5
= 10003 1
+ 51 18
= 10005 216
refl 8905
law 10007
subst 10006 8 13 7639 10008
+ 10002 1
+ 51 25
= 10010 10011
spec 9453 5 9454
spec 10012 1 10013
subst 10004 8905 9998 10009 10014
= 9999 13
= 168 1
spec 6786 51 6787
+ 17 51
= 1 10019
= 10019 1
+ 17 0
s 10022
= 10023 193
add0 5
law 10025
refl 2793
law 10027
subst 10024 2792 5 10026 10028
addS 5 0
law 10030
subst 10021 2793 6 10029 10031
refl 2788
law 10033
subst 10020 2788 6 10032 10034
subst 10017 2788 2482 10018 10035
refl 7
law 10037
subst 10016 6 2482 10036 10038
subst 10001 9451 9998 10015 10039
subst 10000 7 9998 10040 10038
+ 216 5
spec 9453 1 9454
spec 9452 5 10043
= 9996 42
refl 9993
law 10046
subst 10045 193 216 2804 10047
subst 9997 10042 9998 10044 10048
subst 9997 9998 7 10041 10049
subst 9997 7 17 1230 10050
mp 9994 9995 10051
intro 10052
mp 423 9992 10053
mp 9988 10054 1230
mp 756 9984 10055
* 832 5
s 9318
= 10057 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
* 1109 1
* 1108 1108
* 1108 10067
s 10068
= 10066 10069
imp 10070 89
all 10071
= 216 1108
imp 10073 89
all 10074
imp 10075 89
spec 346 380 1230
= 216 568
imp 10078 89
all 10079
imp 10080 89
imp 229 10081
imp 4597 10082
spec 236 168 1230
spec 10083 364 10084
mp 4593 10085 6995
mp 5615 10086 1230
mp 10076 10077 10087
* 1267 5
s 9301
= 10089 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
* 561 17
* 561 831
* 10098 10099
+ 10100 5
* 832 10101
= 10102 10058
imp 10103 89
all 10104
imp 10105 89
* 283 1108
* 4694 10107
+ 10108 1
spec 10095 10109 1230
* 1109 10109
* 9347 10108
s 10112
= 10111 10113
spec 10104 10108 1230
= 10102 1
* 1109 10108
+ 10117 10066
* 832 10100
+ 10119 10057
= 10120 1
+ 10117 10069
* 831 831
* 831 10123
s 10124
+ 10119 10125
= 10126 1
* 513 10108
s 10128
+ 10117 10129
* 1142 10100
s 10131
+ 10119 10132
= 10133 1
+ 1109 513
* 10135 10108
s 10136
+ 832 1142
* 10138 10100
s 10139
* 1 10100
s 10141
= 10140 10142
= 1 9317
= 9317 1
+ 283 168
* 10146 512
s 10147
+ 561 283
* 10149 519
s 10150
= 10151 1
+ 1108 513
s 10153
= 1 10138
+ 832 1
+ 831 1
s 10157
= 10156 10158
spec 11 1108 1230
spec 10159 513 10160
refl 10135
law 10162
subst 10155 10135 10154 10161 10163
= 10151 193
* 10149 1
+ 571 288
= 10166 10167
+ 563 5
* 10169 1
+ 6236 59
= 10170 10171
all 10172
spec 80 283 1230
spec 10173 168 10174
spec 10168 512 10175
refl 10148
law 10177
subst 10165 10147 10153 10176 10178
subst 10152 10154 10135 10164 10179
* 1 519
s 10181
= 9317 10182
+ 283 17
s 10184
= 1 10149
addS 283 17
law 10187
refl 10146
law 10189
subst 10186 10146 10185 10188 10190
= 563 193
+ 561 112
= 1 10193
refl 10184
law 10195
subst 10194 10184 127 1230 10196
refl 561
law 10198
subst 10192 127 10184 10197 10199
subst 7602 10185 10146 10191 10200
refl 9347
law 10202
subst 10183 561 10146 10201 10203
subst 10145 10148 10135 10180 10204
subst 10144 9347 10135 10205 10203
refl 10137
law 10207
subst 10143 10135 9347 10206 10208
+ 10117 10128
s 10210
+ 10119 10131
s 10212
= 10213 193
= 1 10139
* 10138 1
* 832 1
* 1142 1
+ 10217 10218
= 10216 10219
+ 1267 5
* 10221 1
* 1267 1
+ 10223 59
= 10222 10224
all 10225
spec 80 1109 1230
spec 10226 513 10227
spec 10220 10108 10228
refl 10136
law 10230
subst 10215 10136 10210 10229 10231
refl 10211
law 10233
subst 10214 10210 10136 10232 10234
addS 10117 10128
law 10236
subst 10134 10211 10137 10235 10237
subst 10134 10137 10113 10209 10238
+ 10119 193
= 10126 10240
= 1 10131
= 10131 1
* 168 4694
* 512 10107
* 10244 10245
* 519 10099
* 1 10247
= 10248 10124
* 283 10098
= 1 10250
= 10250 1
* 283 4680
* 283 17
* 561 10254
= 10255 571
refl 10253
law 10257
subst 10256 4680 512 1230 10258
+ 9778 8053
+ 8077 10260
+ 5 10261
= 1 10255
= 10255 1
+ 5 8077
* 8220 10265
* 7579 8060
= 10267 1
+ 10265 10260
+ 8060 1
+ 17 9470
= 10270 10271
spec 7337 8077 7338
spec 10272 10260 10273
* 51 10265
* 112 10265
+ 10275 10276
* 51 8060
* 127 8060
+ 10278 10279
= 10280 1
+ 10265 10276
+ 8060 10279
= 10283 10270
= 10279 1
+ 8053 9778
+ 1 8078
= 9438 10287
spec 15 8053 1230
spec 10288 9778 10289
* 112 8077
+ 148 10291
* 127 8055
+ 146 10293
= 10294 1
+ 8053 10291
+ 8078 10293
= 10297 9438
= 10293 1
* 5 348
* 17 721
= 10301 70
refl 10300
law 10303
subst 10302 348 8055 8473 10304
* 8053 17
* 8078 1
* 17 4199
= 10307 10308
spec 9506 112 9507
spec 10309 17 10310
* 148 17
* 146 112
= 10313 2530
refl 10312
law 10315
subst 10314 148 8053 8808 10316
= 1 10313
* 146 1
* 127 70
= 10319 10320
spec 8783 5 8784
spec 10321 17 10322
subst 10318 10312 10291 10323 10316
subst 10299 10312 10306 10317 10324
subst 10299 10306 10300 10311 10325
subst 10299 10300 9778 10305 10326
refl 10296
law 10328
subst 10298 10291 9778 10327 10329
+ 1 10293
= 10294 10331
refl 10292
law 10333
subst 10332 148 8053 8808 10334
subst 10295 10296 10286 10330 10335
* 127 25
+ 146 4199
= 10337 10338
* 364 8
+ 4398 4240
= 10340 10341
all 10342
spec 74 112 1230
spec 10343 5 10344
spec 10339 8077 10345
subst 10285 10292 10286 10336 10346
subst 10285 10286 10260 10290 10347
refl 10282
law 10349
subst 10284 10276 10260 10348 10350
+ 1 10279
= 10280 10352
= 10278 1
* 51 8077
+ 1042 10355
+ 2444 8854
= 10357 1
+ 5 10355
+ 17 8854
= 10360 25
spec 56 8077 1230
refl 10359
law 10363
subst 10361 10355 8077 10362 10364
+ 1 8854
= 10357 10366
refl 10356
law 10368
subst 10367 1042 5 8868 10369
subst 10358 10359 10265 10365 10370
spec 8875 8077 8876
subst 10354 10356 10265 10371 10372
refl 10277
law 10374
subst 10353 10275 10265 10373 10375
subst 10281 10282 10269 10351 10376
spec 8971 10265 8972
subst 10268 10277 10269 10377 10378
subst 10268 10269 10262 10274 10379
* 8220 4680
* 7579 10254
= 10382 8969
= 10254 1
* 10002 5
* 8220 17
= 10386 1
+ 1042 69
+ 2444 348
= 10389 1
+ 5 69
+ 17 348
= 10392 25
refl 10391
law 10394
subst 10393 69 8077 9679 10395
= 10389 9803
refl 10388
law 10398
subst 10397 1042 5 8868 10399
subst 10390 10391 10265 10396 10400
= 8950 8953
spec 2486 17 2487
spec 10402 5 10403
subst 10387 10388 10265 10401 10404
= 10254 4333
= 283 1
spec 5250 51 5251
= 1 8427
= 8427 1
= 8432 193
add0 17
law 10412
refl 10023
law 10414
subst 10411 10022 17 10413 10415
addS 17 0
law 10417
subst 10410 10023 168 10416 10418
refl 10019
law 10420
subst 10409 10019 168 10419 10421
subst 10407 10019 10002 10408 10422
refl 4680
law 10424
subst 10406 168 10002 10423 10425
subst 10384 10385 10265 10405 10426
refl 10381
law 10428
subst 10383 4680 10265 10427 10429
* 1 10254
= 10255 10431
subst 10432 283 8220 8445 10258
subst 10264 10381 10266 10430 10433
subst 10264 10266 10262 10380 10434
subst 10263 10253 10262 10435 10258
+ 5 8053
* 10002 10437
+ 17 8078
* 8220 10439
= 10440 1
+ 8077 9778
+ 10437 10442
+ 8055 9877
+ 10439 10444
= 10445 1
+ 8053 10442
+ 5 10447
+ 8078 10444
+ 17 10449
= 10450 25
= 10449 1
+ 8077 10286
+ 8078 9877
+ 8055 10454
= 10455 9470
refl 10453
law 10457
subst 10456 10286 10260 10290 10458
+ 8078 9470
+ 8055 9438
= 10460 10461
+ 8191 8
+ 8191 1
+ 5 10464
= 10463 10465
all 10466
spec 34 8053 1230
spec 10467 8077 10468
spec 10462 9778 10469
subst 10452 10453 10261 10459 10470
refl 10448
law 10472
subst 10451 10447 10261 10471 10473
+ 10439 1
+ 17 9438
= 10475 10476
spec 7337 8053 7338
spec 10477 10442 10478
subst 10446 10448 10262 10474 10479
* 51 10437
* 17 10437
+ 10481 10482
* 51 10439
* 112 10439
+ 10484 10485
= 10486 1
+ 10437 10482
+ 10439 10485
= 10489 10475
= 10485 1
+ 69 9913
* 112 8078
+ 348 10493
= 10494 1
+ 8077 9913
+ 8055 10493
= 10497 9470
= 10493 1
* 8077 112
spec 9544 112 9545
* 348 127
= 10502 7921
refl 9923
law 10504
subst 10503 69 8077 9679 10505
= 1 10502
spec 9821 112 9822
subst 10507 9923 9913 10508 10505
subst 10499 9923 10500 10506 10509
subst 10499 10500 9778 10501 10510
refl 10496
law 10512
subst 10498 9913 9778 10511 10513
+ 1 10493
= 10494 10515
refl 10492
law 10517
subst 10516 69 8077 9679 10518
subst 10495 10496 10442 10514 10519
* 112 25
+ 348 238
= 10521 10522
spec 8278 5 8279
spec 10523 8053 10524
subst 10491 10492 10442 10520 10525
refl 10488
law 10527
subst 10490 10482 10442 10526 10528
+ 1 10485
= 10486 10530
= 10484 1
+ 1042 9581
* 51 8078
+ 2444 10534
= 10535 1
+ 5 9581
+ 17 10534
= 10538 25
spec 56 8053 1230
refl 10537
law 10541
subst 10539 9581 8053 10540 10542
+ 1 10534
= 10535 10544
refl 10533
law 10546
subst 10545 1042 5 8868 10547
subst 10536 10537 10437 10543 10548
spec 8875 8053 8876
subst 10532 10533 10437 10549 10550
refl 10483
law 10552
subst 10531 10481 10437 10551 10553
subst 10487 10488 10443 10529 10554
spec 10402 10437 10403
subst 10441 10483 10443 10555 10556
subst 10441 10443 10262 10480 10557
* 10002 4694
* 8220 10098
= 10560 8950
= 10098 1
* 8220 5
* 7579 17
= 10564 1
+ 1042 148
+ 2444 146
= 10567 1
+ 5 148
+ 17 146
= 10570 25
refl 10569
law 10572
subst 10571 148 8053 8808 10573
+ 1 146
= 10567 10575
refl 10566
law 10577
subst 10576 1042 5 8868 10578
subst 10568 10569 10437 10574 10579
spec 8971 5 8972
subst 10565 10566 10437 10580 10581
= 10098 4333
refl 4694
law 10584
subst 10583 283 8220 8445 10585
subst 10562 10563 10437 10582 10586
refl 10559
law 10588
subst 10561 4694 10437 10587 10589
* 1 10098
= 10250 10591
refl 10244
law 10593
subst 10592 168 10002 10423 10594
subst 10252 10559 10438 10590 10595
subst 10252 10438 10262 10558 10596
subst 10252 10262 10253 10436 10597
subst 10252 10253 1108 10259 10598
subst 10251 10244 1108 10599 10594
* 831 1
= 10601 10124
= 1 10247
= 10247 1
* 512 283
* 10605 1108
* 519 561
* 10607 831
* 1 831
= 10608 10609
* 519 1
= 10611 10181
spec 66 512 1230
spec 10612 283 10613
refl 10606
law 10615
subst 10610 10605 1108 10614 10616
= 1 10608
* 10607 1
* 519 571
= 10619 10620
* 4472 1
* 690 59
= 10622 10623
all 10624
spec 86 512 1230
spec 10625 283 10626
spec 10621 1108 10627
subst 10618 10606 10245 10628 10616
subst 10604 10606 10067 10617 10629
refl 10245
law 10631
subst 10603 10245 10067 10630 10632
refl 10068
law 10634
subst 10602 10067 10245 10633 10635
subst 10249 1108 10244 10600 10636
* 10098 1
* 1142 10638
* 10250 10611
= 10639 10640
* 7076 59
* 568 926
= 10642 10643
all 10644
* 6233 59
* 4908 70
= 10646 10647
all 10648
all 10649
spec 354 168 1230
spec 10650 512 10651
spec 10645 4694 10652
spec 10641 10107 10653
subst 10243 10246 10068 10637 10654
refl 10128
law 10656
subst 10242 10128 10068 10655 10657
refl 10122
law 10659
subst 10241 10068 10128 10658 10660
subst 10127 10130 10113 10239 10661
+ 10119 1
= 10120 10663
refl 10118
law 10665
subst 10664 10066 10069 1230 10666
subst 10121 10122 10113 10662 10667
+ 10100 1
* 832 10669
+ 10119 10217
= 10670 10671
* 1267 8
+ 10089 10223
= 10673 10674
all 10675
spec 74 1109 1230
spec 10676 10108 10677
spec 10672 1 10678
subst 10116 10118 10113 10668 10679
mp 10114 10115 10680
intro 10681
mp 10106 10110 10682
intro 10683
mp 10097 1230 10684
intro 10685
gen 10686
mp 10072 10088 10687
intro 10688
dne 10689
mp 10065 1230 10690
intro 10691
gen 10692
mp 9981 10056 10693
intro 10694
dne 10695
mp 9978 1230 10696
intro 10697
gen 10698
mp 378 1230 10699
intro 10700
dne 10701
intro 10702
intro 10703
intro 10704
intro 10705
gen 10706
gen 10707
gen 10708
gen 10709
mp 401 9968 10710
intro 10711
* 721 69
= 10713 1
* 112 83
* 112 69
* 127 10716
= 10717 1
* 112 8380
* 146 148
= 1 10720
spec 10321 70 10322
refl 350
law 10723
subst 10721 350 10719 10722 10724
= 10717 4199
= 10716 1
* 17 148
= 1 10728
= 10728 1
= 10728 70
refl 8380
law 10732
subst 10731 70 4333 9530 10733
subst 10730 9911 9774 9932 10734
subst 10729 8380 9774 10735 10733
* 17 64
= 10291 1
* 1 69
= 10300 59
refl 10739
law 10741
subst 10740 69 8077 9679 10742
* 4333 5
spec 9522 5 9523
* 70 5
= 10312 4333
refl 10746
law 10748
subst 10747 70 4333 9530 10749
= 1 10312
spec 9505 5 9535
subst 10751 10746 10737 10752 10749
subst 10738 10746 10744 10750 10753
subst 10738 10744 10739 10745 10754
subst 10738 10739 9774 10743 10755
= 10716 238
refl 83
law 10758
subst 10757 59 64 9498 10759
subst 10727 10737 9774 10756 10760
subst 10727 9774 8380 10736 10761
refl 10715
law 10763
subst 10726 83 8380 10762 10764
subst 10718 10719 350 10725 10765
spec 8782 59 8785
subst 10714 10715 350 10766 10767
gen 10768
gen 10769
gen 10770
gen 10771
mp 355 10712 10772
intro 10773
spec 337 1 1230
mp 229 10775 1230
* 17 9404
s 10777
= 4683 10778
imp 10779 89
all 10780
imp 10781 89
s 59
* 6 10783
= 10784 341
spec 10780 10783 1230
s 64
* 193 10787
* 1 1
* 1 10789
s 10790
= 10788 10791
subst 2286 5 193 1230 2395
* 6 5
s 10794
* 2741 10795
= 10796 1
+ 10789 10790
+ 10789 10798
+ 10789 10799
+ 1 10800
+ 1 10801
+ 1 10802
+ 51 10803
+ 51 10804
* 193 193
* 193 10806
s 10807
* 6 6
* 6 10809
s 10810
= 1 10811
= 10811 1
+ 10804 51
+ 339 340
+ 339 10815
+ 339 10816
+ 5 10817
+ 5 10818
+ 5 10819
+ 51 10820
+ 10821 51
= 10822 1
+ 10803 51
+ 51 10824
+ 10820 51
+ 51 10826
= 10827 216
= 10826 1
+ 51 10802
+ 1 10830
spec 8906 10802 8908
+ 10802 51
+ 1 10833
+ 10819 51
+ 5 10835
= 10836 8
= 10835 1
+ 51 10801
+ 1 10839
spec 8906 10801 8908
+ 10801 51
+ 1 10842
+ 10818 51
+ 5 10844
= 10845 8
= 10844 1
+ 51 10800
+ 1 10848
spec 8906 10800 8908
+ 10800 51
+ 1 10851
+ 10817 51
+ 5 10853
= 10854 8
= 10853 1
+ 51 10799
+ 10789 10857
+ 339 216
+ 339 1
+ 51 10860
= 10859 10861
+ 9404 8
+ 9404 1
+ 5 10864
= 10863 10865
all 10866
spec 34 10789 1230
spec 10867 51 10868
spec 10862 10799 10869
+ 10799 51
+ 10789 10871
+ 10816 51
+ 339 10873
= 10874 10860
= 10873 1
+ 51 10798
+ 10789 10877
spec 10862 10798 10869
+ 10798 51
+ 10789 10880
+ 10815 51
+ 339 10882
= 10883 10860
= 10882 1
+ 51 10790
+ 10789 10886
spec 10862 10790 10869
+ 10790 51
+ 10789 10889
+ 340 51
+ 339 10891
= 10892 10860
+ 340 1
+ 1 340
= 10894 10895
spec 15 10790 1230
spec 10896 51 10897
refl 10890
law 10899
subst 10893 10889 10886 10898 10900
+ 10815 1
+ 339 10894
= 10902 10903
+ 9404 5
+ 10905 1
= 10906 10863
all 10907
spec 23 10789 1230
spec 10908 10790 10909
spec 10904 51 10910
subst 10885 10890 10887 10901 10911
subst 10885 10887 10877 10888 10912
refl 10881
law 10914
subst 10884 10880 10877 10913 10915
+ 10816 1
+ 339 10902
= 10917 10918
spec 10908 10798 10909
spec 10919 51 10920
subst 10876 10881 10878 10916 10921
subst 10876 10878 10857 10879 10922
refl 10872
law 10924
subst 10875 10871 10857 10923 10925
+ 10817 1
+ 339 10917
= 10927 10928
spec 10908 10799 10909
spec 10929 51 10930
subst 10856 10872 10858 10926 10931
subst 10856 10858 10848 10870 10932
refl 10852
law 10934
subst 10855 10851 10848 10933 10935
+ 10818 1
+ 5 10927
= 10937 10938
spec 22 10800 2431
spec 10939 51 10940
subst 10847 10852 10849 10936 10941
subst 10847 10849 10839 10850 10942
refl 10843
law 10944
subst 10846 10842 10839 10943 10945
+ 10819 1
+ 5 10937
= 10947 10948
spec 22 10801 2431
spec 10949 51 10950
subst 10838 10843 10840 10946 10951
subst 10838 10840 10830 10841 10952
refl 10834
law 10954
subst 10837 10833 10830 10953 10955
+ 10820 1
+ 5 10947
= 10957 10958
spec 22 10802 2431
spec 10959 51 10960
subst 10829 10834 10831 10956 10961
subst 10829 10831 10804 10832 10962
refl 10825
law 10964
subst 10828 10824 10804 10963 10965
+ 10821 1
+ 51 10957
= 10967 10968
spec 9453 10803 9454
spec 10969 51 10970
subst 10823 10825 10805 10966 10971
s 10804
= 1 10822
+ 10804 0
s 10975
+ 10821 0
s 10977
= 10978 193
add0 10804
law 10980
refl 10976
law 10982
subst 10979 10975 10804 10981 10983
addS 10804 0
law 10985
subst 10823 10976 10973 10984 10986
refl 10814
law 10988
subst 10974 10814 10973 10987 10989
= 10811 193
= 10810 1
+ 1 10789
+ 1 10993
+ 51 10994
* 216 10995
+ 5 339
+ 5 10997
+ 51 10998
* 2482 10999
= 11000 1
+ 1 10799
+ 10995 11002
+ 5 10816
+ 10999 11004
= 11005 1
+ 10994 11002
+ 51 11007
+ 10998 11004
+ 51 11009
= 11010 216
= 11009 1
+ 10993 11002
+ 1 11013
+ 10997 11004
+ 5 11015
= 11016 8
= 11015 1
+ 10789 11002
+ 1 11019
+ 339 11004
+ 5 11021
= 11022 8
+ 339 8
+ 5 10860
= 11024 11025
spec 10867 1 10868
spec 11026 10799 11027
refl 11020
law 11029
subst 11023 11019 10801 11028 11030
+ 10997 1
= 11032 11025
spec 22 10789 2431
spec 11033 11002 11034
subst 11018 11020 10802 11031 11035
refl 11014
law 11037
subst 11017 11013 10802 11036 11038
+ 10998 1
+ 5 11032
= 11040 11041
spec 22 10993 2431
spec 11042 11002 11043
subst 11012 11014 10803 11039 11044
refl 11008
law 11046
subst 11011 11007 10803 11045 11047
+ 10999 1
+ 51 11040
= 11049 11050
spec 9453 10994 9454
spec 11051 11002 11052
subst 11006 11008 10804 11048 11053
* 51 10995
* 1 10995
+ 11055 11056
* 51 10999
* 5 10999
+ 11058 11059
= 11060 1
+ 10995 11056
+ 10999 11059
= 11063 11049
= 11059 1
* 1 10994
+ 52 11066
* 5 10998
+ 7430 11068
= 11069 1
+ 1 11066
+ 5 11068
= 11072 8
= 11068 1
* 1 10993
+ 10789 11075
* 5 10997
+ 339 11077
= 11078 10860
* 5 8
+ 339 59
= 11080 11081
spec 73 1 7484
spec 11082 10789 11083
refl 11076
law 11085
subst 11079 11075 10798 11084 11086
spec 11082 10993 11083
subst 11074 11076 10799 11087 11088
refl 11071
law 11090
subst 11073 11066 10799 11089 11091
+ 1 11068
= 11069 11093
refl 11067
law 11095
subst 11094 52 1 7492 11096
subst 11070 11071 11002 11092 11097
spec 7499 10994 7500
subst 11065 11067 11002 11098 11099
refl 11062
law 11101
subst 11064 11056 11002 11100 11102
+ 1 11059
= 11060 11104
= 11058 1
* 51 10994
+ 9578 11107
* 51 10998
+ 9578 11109
= 11110 1
+ 51 11107
+ 51 11109
= 11113 216
= 11109 1
* 51 10993
+ 55 11116
* 51 10997
+ 1042 11118
= 11119 1
+ 1 11116
+ 5 11118
= 11122 8
= 11118 1
* 51 10789
+ 55 11125
* 51 339
+ 1042 11127
= 11128 1
+ 1 11125
+ 5 11127
= 11131 8
spec 56 10789 1230
refl 11130
law 11134
subst 11132 11125 10789 11133 11135
+ 1 11127
= 11128 11137
refl 11126
law 11139
subst 11138 55 1 2457 11140
subst 11129 11130 10993 11136 11141
spec 2464 10789 2467
subst 11124 11126 10993 11142 11143
refl 11121
law 11145
subst 11123 11116 10993 11144 11146
+ 1 11118
= 11119 11148
refl 11117
law 11150
subst 11149 55 1 2457 11151
subst 11120 11121 10994 11147 11152
spec 2464 10993 2467
subst 11115 11117 10994 11153 11154
refl 11112
law 11156
subst 11114 11107 10994 11155 11157
+ 1 11109
= 11110 11159
refl 11108
law 11161
subst 11160 9578 51 9593 11162
subst 11111 11112 10995 11158 11163
spec 9600 10994 9601
subst 11106 11108 10995 11164 11165
refl 11057
law 11167
subst 11105 11055 10995 11166 11168
subst 11061 11062 11003 11103 11169
spec 2486 1 2487
spec 2485 10995 11171
subst 11001 11057 11003 11170 11172
subst 11001 11003 10804 11054 11173
* 216 10806
* 2482 10809
= 11176 2483
= 10809 1
* 216 216
* 2482 2482
= 11180 1
+ 216 10993
spec 9452 10993 10043
* 1 216
+ 9598 11184
* 51 2482
* 5 2482
+ 11186 11187
= 11188 1
+ 216 11184
+ 2482 11187
= 11191 9451
= 11187 1
+ 52 10789
+ 7430 339
+ 1 339
= 11195 11196
refl 11194
law 11198
subst 11197 52 1 7492 11199
spec 7499 1 7500
subst 11193 11194 10993 11200 11201
refl 11190
law 11203
subst 11192 11184 10993 11202 11204
+ 1 11187
= 11188 11206
= 11186 1
+ 9578 1042
= 11209 1
= 11209 2552
refl 9599
law 11212
subst 11211 9578 51 9593 11213
subst 11210 2781 216 2811 11214
spec 9600 1 9601
subst 11208 9599 216 11215 11216
refl 11185
law 11218
subst 11207 9598 216 11217 11219
subst 11189 11190 11182 11205 11220
spec 2485 216 11171
subst 11181 11185 11182 11221 11222
subst 11181 11182 10995 11183 11223
* 216 193
* 2482 6
= 11226 2483
refl 11225
law 11228
subst 11227 193 216 2804 11229
* 1 6
= 10809 11231
refl 10806
law 11233
subst 11232 193 216 2804 11234
subst 11178 11225 11179 11230 11235
subst 11178 11179 10995 11224 11236
refl 11175
law 11238
subst 11177 10806 10995 11237 11239
* 1 10809
= 10810 11241
refl 10807
law 11243
subst 11242 193 216 2804 11244
subst 10992 11175 10996 11240 11245
subst 10992 10996 10804 11174 11246
refl 10808
law 11248
subst 10991 10807 10804 11247 11249
subst 10813 10973 10814 10990 11250
subst 10813 10814 10805 10972 11251
subst 10812 10808 10805 11252 11249
+ 51 216
+ 51 10993
* 11254 11255
+ 51 2482
+ 51 10997
* 11257 11258
= 11259 1
+ 1 11002
+ 51 11261
+ 11255 11262
+ 5 11004
+ 51 11264
+ 11258 11265
= 11266 1
+ 10993 11262
+ 51 11268
+ 10997 11265
+ 51 11270
= 11271 216
= 11270 1
+ 10789 11262
+ 1 11274
+ 339 11265
+ 5 11276
= 11277 8
= 11276 1
+ 10789 11261
+ 51 11280
+ 339 11264
+ 51 11282
= 11283 216
= 11282 1
spec 11026 11002 11027
subst 11285 11020 10802 11031 11286
refl 11281
law 11288
subst 11284 11280 10802 11287 11289
spec 10862 11261 10869
subst 11279 11281 10830 11290 11291
refl 11275
law 11293
subst 11278 11274 10830 11292 11294
spec 11033 11262 11034
subst 11273 11275 10831 11295 11296
subst 11273 10831 10804 10832 11297
refl 11269
law 11299
subst 11272 11268 10804 11298 11300
+ 11258 1
+ 51 11032
= 11302 11303
spec 9453 10993 9454
spec 11304 11262 11305
subst 11267 11269 10805 11301 11306
* 51 11255
* 216 11255
+ 11308 11309
* 51 11258
* 2482 11258
+ 11311 11312
= 11313 1
+ 11255 11309
+ 11258 11312
= 11316 11302
= 11312 1
+ 1 10798
+ 11255 11319
+ 5 10815
+ 11258 11321
= 11322 1
+ 10993 11319
+ 51 11324
+ 10997 11321
+ 51 11326
= 11327 216
= 11326 1
+ 10789 11319
+ 1 11330
+ 339 11321
+ 5 11332
= 11333 8
spec 11026 10798 11027
refl 11331
law 11336
subst 11334 11330 11002 11335 11337
spec 11033 11319 11034
subst 11329 11331 11261 11338 11339
refl 11325
law 11341
subst 11328 11324 11261 11340 11342
spec 11304 11319 11305
subst 11323 11325 11262 11343 11344
* 1 11255
+ 11308 11346
* 5 11258
+ 11311 11348
= 11349 1
+ 11255 11346
+ 11258 11348
= 11352 11302
= 11348 1
+ 52 11075
+ 7430 11077
= 11356 1
+ 1 11075
+ 5 11077
= 11359 8
refl 11358
law 11361
subst 11360 11075 10798 11084 11362
+ 1 11077
= 11356 11364
refl 11355
law 11366
subst 11365 52 1 7492 11367
subst 11357 11358 11319 11363 11368
spec 7499 10993 7500
subst 11354 11355 11319 11369 11370
refl 11351
law 11372
subst 11353 11346 11319 11371 11373
+ 1 11348
= 11349 11375
= 11311 1
+ 9578 11116
+ 9578 11118
= 11379 1
+ 51 11116
+ 51 11118
= 11382 216
refl 11381
law 11384
subst 11383 11116 10993 11144 11385
= 11379 11148
refl 11378
law 11388
subst 11387 9578 51 9593 11389
subst 11380 11381 11255 11386 11390
spec 9600 10993 9601
subst 11377 11378 11255 11391 11392
refl 11347
law 11394
subst 11376 11308 11255 11393 11395
subst 11350 11351 11320 11374 11396
spec 2485 11255 11171
subst 11318 11347 11320 11397 11398
subst 11318 11320 11262 11345 11399
refl 11315
law 11401
subst 11317 11309 11262 11400 11402
+ 1 11312
= 11313 11404
refl 11310
law 11406
subst 11405 11308 11255 11393 11407
subst 11314 11315 11263 11403 11408
* 11257 1
+ 55 2483
= 11410 11411
spec 2486 216 2487
spec 11412 11255 11413
subst 11260 11310 11263 11409 11414
subst 11260 11263 10805 11307 11415
* 193 1
s 11417
* 11254 11418
* 11257 10795
= 11420 11410
= 10795 1
+ 10993 51
+ 10997 51
= 11424 1
+ 51 10789
+ 1 11426
spec 8906 10789 8908
+ 10789 51
+ 1 11429
+ 339 51
+ 5 11431
= 11432 8
= 10860 11196
spec 15 10789 1230
spec 11434 51 11435
refl 11430
law 11437
subst 11433 11429 11426 11436 11438
spec 11033 51 11034
subst 11425 11430 11427 11439 11440
subst 11425 11427 11255 11428 11441
s 10993
= 1 11424
+ 10993 0
s 11445
+ 10997 0
s 11447
= 11448 193
add0 10993
law 11450
refl 11446
law 11452
subst 11449 11445 10993 11451 11453
addS 10993 0
law 11455
subst 11425 11446 11443 11454 11456
refl 11423
law 11458
subst 11444 11423 11443 11457 11459
= 10795 193
= 10794 1
* 216 1
* 2482 5
= 11464 1
+ 55 10789
+ 1042 339
= 11467 11196
refl 11466
law 11469
subst 11468 55 1 2457 11470
spec 2485 1 11171
subst 11465 11466 10993 11471 11472
= 10794 64
refl 11417
law 11475
subst 11474 193 216 2804 11476
subst 11462 11463 10993 11473 11477
refl 11418
law 11479
subst 11461 11417 10993 11478 11480
subst 11422 11443 11423 11460 11481
subst 11422 11423 11255 11442 11482
refl 11419
law 11484
subst 11421 11418 11255 11483 11485
* 1 10795
= 10796 11487
s 193
= 2741 1
+ 216 51
+ 2482 51
= 11492 1
+ 51 2785
+ 51 2788
= 11495 216
refl 11494
law 11497
subst 11496 2785 216 2787 11498
spec 9452 51 10043
subst 11493 11494 11254 11499 11500
s 216
= 1 11492
+ 216 0
s 11504
+ 2482 0
s 11506
= 11507 193
add0 216
law 11509
refl 11505
law 11511
subst 11508 11504 216 11510 11512
addS 216 0
law 11514
subst 11493 11505 11502 11513 11515
refl 11491
law 11517
subst 11503 11491 11502 11516 11518
= 2741 193
refl 11489
law 11521
subst 11520 193 216 2804 11522
subst 11490 11502 11491 11519 11523
subst 11490 11491 11254 11501 11524
* 11489 11418
refl 11526
law 11527
subst 11488 11489 11254 11525 11528
subst 10797 11419 11256 11486 11529
subst 10797 11256 10805 11416 11530
subst 10797 10805 10808 11253 11531
subst 10792 193 5 10793 11532
mp 10785 10786 11533
intro 11534
mp 10782 1230 11535
intro 11536
gen 11537
mp 196 10776 11538
intro 11539
dne 11540
intro 11541
gen 11542
mp 347 10774 11543
intro 11544
spec 198 1 1230
imp 229 4296
spec 189 0 1230
spec 11547 1 11548
mp 229 11549 1230
subst 1066 1 0 1230 3037
mp 1398 11550 11551
intro 11552
mp 192 11546 11553
intro 11554
gen 11555
mp 338 11545 11556
intro 11557
imp 316 89
all 11559
= 6054 17
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 616 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
* 193 5
spec 300 11571 1230
spec 11570 17 11572
imp 624 89
all 11574
imp 11575 89
spec 11574 1 1230
imp 6061 624
* 381 1
+ 11579 5
= 11580 512
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 1032 11585
imp 11586 89
imp 11587 1041
all 11588
= 309 519
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 307 11594
imp 11595 89
= 519 318
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 307 11601
imp 11602 89
imp 11596 11603
all 11604
all 11605
spec 329 112 1230
spec 11606 17 11607
spec 11589 5 11608
spec 11578 1 11609
mp 316 11610 1230
mp 325 11577 11611
intro 11612
mp 11576 1230 11613
intro 11614
gen 11615
mp 11560 11573 11616
intro 11617
dne 11618
gen 11619
gen 11620
gen 11621
mp 336 11558 11622
intro 11623
mp 315 1230 6184
intro 11625
dne 11626
mp 307 1230 11627
mp 313 1230 1230
intro 11629
intro 11630
mp 315 1230 11631
intro 11632
dne 11633
spec 464 1 1230
= 1 6197
subst 11636 309 127 1230 6205
subst 4659 309 318 6206 11637
mp 319 11635 11638
intro 11639
mp 466 1230 11640
intro 11641
gen 11642
mp 312 11634 11643
intro 11644
dne 11645
mp 322 11628 11646
intro 11647
intro 11648
gen 11649
gen 11650
gen 11651
gen 11652
mp 330 11624 11653
intro 11654
= 289 168
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 287 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 299 11665
all 11666
= 7 168
imp 11668 89
all 11669
imp 11670 89
+ 4683 5
= 11672 0
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 11671 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
ind 299
+ 58 0
= 11684 0
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 220 11689
imp 11690 89
spec 11680 0 1230
mp 220 1230 9983
* 193 0
+ 11694 0
= 11695 0
spec 11686 0 1230
* 6 0
+ 11698 0
= 11699 1
mul0 193
law 11701
add0 11694
law 11703
subst 11700 11694 0 11702 11704
mp 11696 11697 11705
intro 11706
mp 11688 11693 11707
intro 11708
mp 11691 11692 11709
intro 11710
mp 11682 11683 11711
+ 571 5
= 11713 283
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 9074 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
mp 293 1230 1230
intro 11724
intro 11725
mp 295 1230 11726
intro 11727
dne 11728
+ 6236 5
= 11730 561
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
imp 9164 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
= 6 283
imp 11741 89
+ 1046 1
= 11743 561
imp 11744 89
all 11745
imp 11746 89
+ 571 168
= 11748 283
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 11747 11753
imp 11754 89
spec 11738 6 1230
imp 10017 89
+ 1311 1
= 11758 5
imp 11759 89
all 11760
imp 11761 89
imp 11757 11762
imp 4821 11763
spec 210 6 1230
spec 11764 283 11765
mp 5439 11766 1230
mp 11742 11767 1230
mp 11747 1230 11768
+ 288 6
= 11770 168
spec 11750 1 1230
+ 568 168
= 11773 1
s 289
s 6227
= 11776 193
refl 11775
law 11778
subst 11777 289 17 1230 11779
addS 288 5
law 11781
subst 11774 11775 168 11780 11782
mp 11771 11772 11783
intro 11784
mp 11752 11769 11785
intro 11786
mp 11755 11756 11787
intro 11788
mp 11740 1230 11789
intro 11790
+ 571 0
= 11792 283
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
imp 4597 11797
imp 11798 89
spec 11738 0 1230
spec 220 112 1230
mp 4597 1230 11801
* 283 193
+ 11803 0
= 11804 168
spec 11794 193 1230
+ 6654 0
= 11807 1
+ 288 283
= 6498 1
+ 64 1
+ 64 168
= 11811 11812
= 1 561
= 1 168
refl 6
law 11816
subst 11815 6 283 1230 11817
refl 283
law 11819
subst 11814 283 6 11818 11820
+ 58 6
refl 11822
law 11823
subst 11813 6 283 11821 11824
subst 11810 11770 168 11783 11825
mulS 283 1
law 11827
add0 11803
law 11829
subst 11808 11803 11809 11828 11830
subst 11808 11809 168 11826 11831
mp 11805 11806 11832
intro 11833
mp 11796 11802 11834
intro 11835
mp 11799 11800 11836
intro 11837
mp 11740 1230 11838
intro 11839
mp 11742 11791 11840
intro 11841
dne 11842
mp 11740 1230 11843
intro 11844
gen 11845
mp 292 11729 11846
intro 11847
dne 11848
intro 11849
mp 295 1230 6387
intro 11851
dne 11852
mp 287 11850 11853
mp 11723 1230 11854
intro 11855
gen 11856
mp 298 1230 11857
intro 11858
dne 11859
intro 11860
gen 11861
mp 11667 11712 11862
gen 11863
mp 301 11655 11864
intro 11865
= 8 283
imp 11867 89
all 11868
imp 11869 89
imp 11870 268
imp 229 11871
all 11872
imp 11873 272
imp 11874 89
imp 11875 89
imp 229 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 280 11881
all 11882
= 8 0
imp 11884 89
all 11885
imp 11886 89
imp 11887 268
imp 229 11888
all 11889
imp 11890 200
imp 11891 89
imp 11892 89
imp 229 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
ind 280
= 59 168
imp 11900 89
all 11901
imp 11902 89
imp 11887 11903
imp 229 11904
all 11905
imp 102 89
imp 11906 11907
imp 11908 89
imp 11909 89
imp 220 11910
imp 11911 89
spec 11896 193 1230
= 216 0
imp 11914 89
all 11915
imp 11916 89
spec 181 0 1230
spec 4606 1 4607
spec 4605 0 11919
mp 229 11920 1230
mp 11887 11921 1230
mp 11917 11918 11922
intro 11923
dne 11924
intro 11925
intro 11926
gen 11927
mp 11906 1230 11928
mp 102 11929 2843
intro 11930
mp 11909 11693 11931
intro 11932
mp 11912 11913 11933
intro 11934
mp 11898 11899 11935
= 8 561
imp 11937 89
all 11938
imp 11939 89
imp 11940 268
imp 229 11941
all 11942
imp 635 89
imp 11943 11944
imp 11945 89
imp 11946 89
imp 229 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
* 5 168
= 216 11953
imp 11954 89
all 11955
imp 11956 89
* 17 283
= 59 11958
imp 11959 89
all 11960
imp 11961 89
imp 11870 11962
imp 229 11963
all 11964
= 113 11953
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11965 11970
imp 11971 89
imp 11972 89
imp 11957 11973
imp 11974 89
spec 11950 11231 1230
= 216 168
imp 11977 89
all 11978
imp 11979 89
spec 236 1 1230
spec 235 6 11981
mp 229 11982 1230
spec 220 5 1230
mp 11980 11983 11984
mp 11957 1230 11985
imp 11815 89
= 70 112
imp 11988 89
all 11989
imp 11990 89
= 70 148
imp 11992 89
all 11993
imp 11994 89
imp 11991 11995
spec 249 1 1230
spec 248 5 11997
spec 11996 168 11998
imp 363 416
imp 229 12000
spec 12001 1 1230
mp 229 12002 1230
spec 251 17 9282
spec 209 168 6760
mp 11870 12005 1230
mp 11987 12006 1230
mp 287 12004 12007
mp 264 12003 12008
mp 268 11999 12009
mp 11962 1230 12010
intro 12011
= 64 11953
spec 11960 5 1230
= 4333 11958
subst 1066 1 168 1230 3037
* 1 283
= 288 12017
spec 66 168 1230
spec 12018 5 12019
subst 12015 168 1 12016 12020
mp 12013 12014 12021
intro 12022
mp 11962 1230 12023
intro 12024
mp 11987 12012 12025
intro 12026
dne 12027
intro 12028
intro 12029
gen 12030
mp 11965 1230 12031
= 8 11953
imp 12033 89
all 12034
imp 12035 89
spec 5242 1 5243
spec 6918 11231 12037
mp 121 12038 1230
spec 259 1 1230
spec 258 6 12040
mp 11980 12041 11984
mp 12036 12039 12042
mp 11969 12032 12043
intro 12044
mp 11972 11986 12045
intro 12046
mp 11975 11976 12047
intro 12048
intro 12049
mp 121 1230 1230
intro 12051
intro 12052
mp 273 1230 12053
intro 12054
dne 12055
mp 121 12050 12056
intro 12057
mp 271 1230 1230
intro 12059
intro 12060
mp 273 1230 12061
intro 12062
dne 12063
mp 271 12058 12064
intro 12065
mp 274 1230 1230
intro 12067
intro 12068
mp 276 1230 12069
intro 12070
dne 12071
mp 274 12066 12072
intro 12073
mp 276 1230 5405
intro 12075
dne 12076
mp 229 12074 12077
intro 12078
mp 277 12079 1230
mp 11952 1230 12080
intro 12081
gen 12082
mp 279 1230 12083
intro 12084
dne 12085
intro 12086
gen 12087
mp 11883 11936 12088
gen 12089
mp 282 11866 12090
intro 12091
+ 7433 1
= 12093 69
imp 12094 89
all 12095
imp 12096 89
= 25 7433
imp 12098 89
all 12099
imp 12100 89
= 113 8265
imp 12102 89
all 12103
imp 12104 89
+ 8265 1
= 12106 5
imp 12107 89
all 12108
imp 12109 89
imp 12110 121
imp 12105 12111
spec 6919 7430 6920
spec 12112 59 12113
= 5 7430
spec 6767 7430 6768
= 1 7433
refl 7430
law 12118
subst 12117 7430 5 7456 12119
mp 12115 12116 12120
mp 12101 12114 12121
= 12106 148
imp 12123 89
all 12124
imp 12125 89
imp 229 12126
imp 1302 12127
= 147 731
imp 12129 89
all 12130
imp 12131 89
imp 108 12132
imp 2923 12133
all 12134
= 4226 148
imp 12136 89
all 12137
imp 12138 89
imp 108 12139
imp 4650 12140
all 12141
all 12142
spec 157 5 1230
spec 12143 5 12144
spec 12135 51 12145
spec 12128 1 12146
mp 2735 12147 2737
mp 229 12148 1230
mp 12097 12122 12149
intro 12150
gen 12151
gen 12152
mp 260 12092 12153
intro 12154
+ 10019 1
= 12156 2788
imp 12157 89
all 12158
imp 12159 89
= 8143 18
imp 12161 89
all 12162
imp 12163 89
imp 12164 6916
all 12165
spec 166 5 1230
spec 12166 1 12167
spec 164 51 12168
= 169 2788
imp 12170 89
all 12171
imp 12172 89
= 12156 168
imp 12174 89
all 12175
imp 12176 89
+ 8427 1
= 12178 283
imp 12179 89
all 12180
imp 12181 89
= 12178 5
imp 12183 89
all 12184
imp 12185 89
imp 4821 12186
imp 12182 12187
+ 7603 1
= 12189 17
imp 12190 89
all 12191
imp 12192 89
= 12189 5
imp 12194 89
all 12195
imp 12196 89
imp 108 12197
imp 12193 12198
all 12199
spec 125 2788 1230
spec 12200 6 12201
spec 12188 2785 12202
= 2788 6
imp 10021 12186
spec 110 2788 1230
spec 12205 6 12206
subst 11815 6 2482 10036 11817
subst 10021 2482 6 12208 10018
mp 12204 12207 12209
mp 12177 12203 12210
= 7 2788
imp 12212 89
all 12213
imp 12214 89
imp 186 4821
imp 4667 12216
spec 5490 193 5491
spec 12217 2785 12218
mp 173 12219 1230
= 193 2785
imp 2784 186
spec 110 193 1230
spec 12222 2785 12223
subst 2789 2785 216 2787 2802
subst 2784 216 2785 12225 2804
mp 12221 12224 12226
mp 12215 12220 12227
mp 12173 12211 12228
mp 12160 12169 12229
intro 12230
gen 12231
gen 12232
mp 253 12155 12233
intro 12234
= 4199 348
imp 12236 89
all 12237
imp 12238 89
* 112 64
= 12240 69
spec 12237 64 1230
* 127 8077
= 12243 1
* 238 5
* 731 17
= 12246 4333
refl 12245
law 12248
subst 12247 238 17 1230 12249
= 1 12246
spec 8783 1 8784
spec 8310 5 12252
subst 12251 12245 12240 12253 12249
subst 12244 12245 69 12250 12254
mp 12241 12242 12255
intro 12256
mp 12239 1230 12257
intro 12258
gen 12259
mp 241 1230 12260
intro 12261
dne 12262
intro 12263
gen 12264
gen 12265
gen 12266
mp 250 12235 12267
intro 12268
+ 9578 1
= 12270 69
imp 12271 89
all 12272
imp 12273 89
= 216 9578
imp 12275 89
all 12276
imp 12277 89
= 12270 5
imp 12279 89
all 12280
imp 12281 89
imp 12282 229
imp 12278 12283
spec 4606 9578 4607
spec 12284 59 12285
= 51 9578
= 51 1
imp 12288 229
spec 110 51 1230
spec 12289 9578 12290
= 1 9578
refl 9578
law 12293
subst 12292 9578 51 9593 12294
mp 12287 12291 12295
mp 12278 12286 12296
= 12270 148
imp 12298 89
all 12299
imp 12300 89
imp 229 12301
imp 493 12302
= 6975 731
imp 12304 89
all 12305
imp 12306 89
imp 108 12307
imp 359 12308
all 12309
spec 6990 5 6991
spec 12310 51 12311
spec 12303 1 12312
mp 225 12313 1230
mp 229 12314 1230
mp 12274 12297 12315
intro 12316
intro 12317
gen 12318
gen 12319
mp 237 12269 12320
intro 12321
spec 4610 1 4611
mp 97 12323 9056
gen 12324
mp 221 12322 12325
intro 12326
spec 5490 1 5491
spec 9050 5 12328
spec 5833 1 5834
mp 108 12330 1230
mp 187 12331 1230
mp 186 12329 12332
mp 204 12333 1230
mp 5476 5477 12334
intro 12335
dne 12336
intro 12337
intro 12338
gen 12339
gen 12340
mp 215 12327 12341
intro 12342
mp 192 11546 1230
= 562 112
imp 12345 89
all 12346
imp 12347 89
spec 12346 1 1230
+ 561 5
= 12350 1
= 1 133
refl 135
law 12353
subst 12352 135 17 1230 12354
subst 769 17 135 12355 7257
= 12350 128
+ 51 5249
+ 112 193
+ 127 6
= 1 12360
= 12360 1
+ 112 216
+ 127 2482
= 12364 1
+ 51 113
+ 51 5046
= 12367 216
spec 7826 1 7827
refl 12366
law 12370
subst 12368 113 5249 12369 12371
+ 127 216
+ 51 128
= 12373 12374
spec 7838 51 7839
spec 12375 1 12376
subst 12365 12366 12358 12372 12377
= 12360 128
refl 12359
law 12380
subst 12379 193 216 2804 12381
subst 12362 12363 12358 12378 12382
subst 12361 12359 12358 12383 12381
+ 8220 1
+ 7579 5
= 12386 1
+ 7579 1
= 12388 12374
spec 9453 112 9454
spec 12389 1 12390
subst 12387 12366 12358 12372 12391
= 12350 13
refl 665
law 12394
subst 12393 283 8220 8445 12395
subst 12351 12385 12358 12392 12396
subst 12351 12358 12359 12384 12397
subst 12357 193 5 10793 12398
subst 12351 135 17 12356 12399
mp 9045 12349 12400
intro 12401
mp 12348 1230 12402
intro 12403
gen 12404
mp 196 12344 12405
intro 12406
dne 12407
mp 9048 1230 12408
intro 12409
= 112 113
= 1 8431
refl 10022
law 12413
subst 12412 10022 17 10413 12414
subst 12411 0 1 11551 12415
subst 4384 25 5 1230 12416
mp 37 1230 12417
intro 12418
dne 12419
mp 9048 1230 12420
intro 12421
mp 192 12410 12422
intro 12423
dne 12424
mp 9048 1230 12425
intro 12426
gen 12427
mp 107 1230 12428
intro 12429
dne 12430
intro 12431
intro 12432
gen 12433
gen 12434
mp 211 12343 12435
intro 12436
imp 186 89
= 8 168
imp 12439 89
all 12440
imp 12441 89
imp 12438 12442
all 12443
imp 206 12444
all 12445
imp 97 89
imp 12447 11887
all 12448
ind 206
mp 97 1230 9056
intro 12451
dne 12452
intro 12453
gen 12454
mp 12449 12450 12455
= 25 283
imp 12457 89
all 12458
imp 12459 89
spec 175 1 1230
spec 174 17 12461
imp 11944 363
spec 12463 1 1230
imp 635 4629
spec 175 17 1230
spec 12465 1 12466
mp 121 12467 1230
subst 4601 193 5 10793 12468
mp 9048 1230 12469
intro 12470
mp 272 12464 12471
mp 264 12462 12472
subst 11940 193 5 10793 12473
mp 12460 1230 12474
intro 12475
gen 12476
mp 196 12344 12477
intro 12478
dne 12479
mp 12442 1230 12480
intro 12481
spec 97 6 1230
subst 11870 0 1 11551 12483
mp 12442 1230 12484
intro 12485
mp 192 12482 12486
intro 12487
dne 12488
intro 12489
gen 12490
intro 12491
gen 12492
mp 12446 12456 12493
mp 207 12437 12494
intro 12495
= 193 0
imp 12497 89
= 6 193
imp 12499 89
all 12500
imp 12501 89
imp 12498 12502
imp 198 12503
all 12504
= 0 0
imp 12506 89
= 0 193
imp 12508 89
all 12509
imp 12510 89
imp 12507 12511
ind 198
mp 12506 1230 4304
intro 12514
dne 12515
intro 12516
mp 12512 12513 12517
= 193 193
spec 12500 1 1230
mp 12519 12520 2806
intro 12521
intro 12522
intro 12523
gen 12524
mp 12505 12518 12525
mp 199 12496 12526
intro 12527
mp 186 12329 1230
spec 110 1 1230
spec 109 5 12530
subst 2286 5 1 1230 2395
mp 1066 12531 12532
mp 204 12529 12533
mp 5476 5477 12534
intro 12535
intro 12536
gen 12537
gen 12538
mp 190 12528 12539
intro 12540
nz 1
law 12542
+ 5 193
= 12544 2792
+ 1 6
= 12546 2636
= 6 0
imp 12547 12548
+ 1 168
= 12550 13
= 168 5
imp 12551 12552
all 12553
spec 46 193 1230
spec 12554 0 12555
spec 12549 5 12556
+ 17 6
= 12558 1
= 1 10022
refl 2792
law 12561
subst 12560 2792 5 10026 12562
subst 10001 5 2792 12563 1230
+ 17 2482
= 12565 1
+ 17 216
= 12567 10011
spec 7679 51 7680
spec 12568 1 12569
subst 12566 8905 9998 10009 12570
= 12558 25
refl 12544
law 12573
subst 12572 193 216 2804 12574
subst 12559 8904 9998 12571 12575
subst 12559 9998 7 10041 12576
subst 12559 7 2792 12564 12577
mp 12545 12557 12578
mp 12497 12543 12579
mp 89 1230 12580
intro 12581
gen 12582
mp 179 1230 12583
intro 12584
dne 12585
intro 12586
gen 12587
mp 182 12541 12588
intro 12589
spec 4665 1 1230
+ 283 5
= 12592 193
= 1 135
refl 25
law 12595
subst 12594 25 5 1230 12596
subst 2286 5 25 12597 2395
= 12592 1
+ 51 42
s 25
s 135
= 1 12602
= 12602 1
+ 42 51
+ 1157 51
= 12606 1
+ 1 10002
spec 8906 17 8908
+ 1 10019
+ 5 8427
= 12611 8
refl 12610
law 12613
subst 12612 10019 10002 10408 12614
spec 2430 51 2432
subst 12607 12610 12608 12615 12616
subst 12607 12608 12600 12609 12617
s 42
= 1 12606
+ 42 0
s 12621
+ 1157 0
s 12623
= 12624 193
add0 42
law 12626
refl 12622
law 12628
subst 12625 12621 42 12627 12629
addS 42 0
law 12631
subst 12607 12622 12619 12630 12632
refl 12605
law 12634
subst 12620 12605 12619 12633 12635
= 12602 193
spec 5250 1 5251
refl 12601
law 12639
subst 12637 25 42 12638 12640
subst 12604 12619 12605 12636 12641
subst 12604 12605 12600 12618 12642
subst 12603 12601 12600 12643 12640
+ 8220 5
= 12645 1
+ 51 135
= 12647 216
refl 10011
law 12649
subst 12648 25 42 12638 12650
= 12385 12366
spec 9453 17 9454
spec 12652 1 12653
subst 12646 10011 12600 12651 12654
= 12592 13
refl 169
law 12657
subst 12656 168 10002 10423 12658
subst 12599 10010 12600 12655 12659
subst 12599 12600 12601 12644 12660
subst 12593 25 5 12598 12661
mp 170 12591 12662
intro 12663
mp 4667 1230 12664
intro 12665
gen 12666
mp 107 1230 12667
intro 12668
dne 12669
intro 12670
gen 12671
gen 12672
mp 176 12590 12673
intro 12674
spec 130 1 1230
+ 113 5
= 12677 18
= 8143 113
= 5046 112
imp 12679 12680
= 4878 8
= 4877 5
imp 12682 12683
all 12684
spec 40 113 1230
spec 12685 17 12686
spec 12681 5 12687
+ 5046 17
= 12689 1
+ 1 1157
+ 133 5
= 1 12692
= 12692 1
+ 2168 5
= 12695 1
+ 5 5249
spec 32 112 7695
+ 17 5046
= 12699 25
refl 2417
law 12701
subst 12700 113 5249 12369 12702
+ 2168 1
+ 17 128
= 12704 12705
spec 7337 112 7338
spec 12706 1 12707
subst 12696 2417 12697 12703 12708
subst 12696 12697 12691 12698 12709
= 12692 13
spec 7826 5 7827
refl 159
law 12713
subst 12711 135 1157 12712 12714
subst 12694 2429 12691 12710 12715
subst 12693 159 12691 12716 12714
+ 5249 5
+ 1819 17
= 12719 1
+ 1 135
+ 5 133
= 12722 8
refl 12721
law 12724
subst 12723 135 1157 12712 12725
+ 1819 1
= 12727 2420
spec 22 112 2431
spec 12728 5 12729
subst 12720 12721 12691 12726 12730
= 12689 42
refl 12677
law 12733
subst 12732 113 5249 12369 12734
subst 12690 12718 12691 12731 12735
subst 12690 12691 159 12717 12736
subst 12690 159 18 1230 12737
mp 12678 12688 12738
mp 114 12676 12739
intro 12740
mp 132 1230 12741
intro 12742
gen 12743
mp 162 1230 12744
intro 12745
dne 12746
intro 12747
gen 12748
gen 12749
gen 12750
mp 167 12675 12751
intro 12752
* 364 112
+ 12754 1
= 12755 146
imp 12756 89
all 12757
imp 12758 89
* 512 127
+ 12760 1
= 12761 12754
imp 12762 89
all 12763
imp 12764 89
+ 8053 4199
+ 12754 12766
= 12767 146
spec 12763 12766 1230
+ 8078 64
+ 12760 12770
= 12771 2530
= 1 7220
refl 475
law 12774
subst 12773 475 127 1230 12775
subst 4238 127 475 12776 4789
* 7220 5
+ 8078 12778
+ 12760 12779
* 7220 1
= 12780 12781
= 1 5046
refl 113
law 12784
subst 12783 113 17 1230 12785
subst 769 17 113 12786 7257
= 12780 1
+ 8053 8191
+ 4850 12789
+ 64 12790
* 475 113
* 7220 5046
= 1 12793
= 12793 1
+ 5 364
* 12796 5249
+ 17 512
* 12798 1819
= 12799 1
+ 64 8053
+ 4850 8191
+ 12801 12802
+ 8077 8078
* 127 512
+ 7281 12805
+ 12804 12806
= 12807 1
+ 8053 12802
+ 64 12809
+ 8078 12806
+ 8077 12811
= 12812 8096
+ 8078 7308
+ 7281 9438
= 12814 12815
spec 10467 4850 10468
spec 12816 8191 12817
refl 12810
law 12819
subst 12813 12809 12790 12818 12820
+ 12804 1
+ 8077 9438
= 12822 12823
spec 8211 8053 8212
spec 12824 12802 12825
subst 12808 12810 12791 12821 12826
* 5 5249
* 364 5249
+ 12828 12829
* 17 1819
* 512 1819
+ 12831 12832
= 12833 1
+ 12801 12829
+ 12804 12832
= 12836 12822
= 12832 1
+ 4240 12754
+ 4423 12760
= 12840 1
+ 4850 12754
+ 7281 12760
= 12843 7308
spec 7909 112 7910
refl 12842
law 12846
subst 12844 12754 8191 12845 12847
+ 1 12760
= 12840 12849
refl 12839
law 12851
subst 12850 4240 4850 7911 12852
subst 12841 12842 12802 12848 12853
* 512 8
+ 4423 7908
= 12855 12856
* 519 8
+ 4450 10611
= 12858 12859
all 12860
spec 74 364 1230
spec 12861 1 12862
spec 12857 112 12863
subst 12838 12839 12802 12854 12864
refl 12835
law 12866
subst 12837 12829 12802 12865 12867
+ 1 12832
= 12833 12869
= 12831 1
+ 59 8053
+ 69 8078
= 12873 10287
refl 12872
law 12875
subst 12874 59 64 9498 12876
spec 7447 1 7448
spec 72 112 12878
subst 12871 12872 12801 12877 12879
refl 12830
law 12881
subst 12870 12828 12801 12880 12882
subst 12834 12835 12803 12868 12883
* 12798 1
+ 70 7908
= 12885 12886
* 135 1
+ 238 59
= 12888 12889
all 12890
spec 80 5 1230
spec 12891 364 12892
spec 12887 5249 12893
subst 12800 12830 12803 12884 12894
subst 12800 12803 12791 12827 12895
* 12796 113
* 12798 5046
= 12898 12885
refl 12897
law 12900
subst 12899 113 5249 12369 12901
* 1 5046
= 12793 12903
spec 7541 5 7542
refl 12792
law 12906
subst 12904 475 12796 12905 12907
subst 12795 12897 12797 12902 12908
subst 12795 12797 12791 12896 12909
subst 12794 12792 12791 12910 12907
+ 4850 8053
+ 64 12912
+ 8191 12913
+ 7281 8078
+ 8077 12915
+ 12805 12916
= 12917 1
+ 8191 12912
+ 64 12919
+ 12805 12915
+ 8077 12921
= 12922 8096
= 12921 1
+ 8191 8053
+ 4850 12925
+ 12805 8078
+ 7281 12927
= 12928 7308
+ 12805 1
+ 1 12805
= 12930 12931
spec 15 8191 1230
spec 12932 8053 12933
refl 12926
law 12935
subst 12929 12925 12789 12934 12936
+ 12805 7308
+ 7281 12930
= 12938 12939
* 364 519
+ 12941 8
+ 12941 1
+ 5 12943
= 12942 12944
all 12945
spec 34 8191 1230
spec 12946 4850 12947
spec 12940 8053 12948
subst 12924 12926 12790 12937 12949
refl 12920
law 12951
subst 12923 12919 12790 12950 12952
+ 12805 8096
+ 8077 12930
= 12954 12955
spec 12946 64 12947
spec 12956 12912 12957
subst 12918 12920 12791 12953 12958
* 475 1
+ 8053 12960
+ 8191 12961
+ 12805 12779
= 12963 12930
= 12779 1
+ 64 4850
+ 8053 12966
+ 8077 7281
+ 8078 12968
= 12969 1
+ 8053 4850
+ 64 12971
+ 8078 7281
+ 8077 12973
= 12974 8096
spec 10288 4850 10289
refl 12972
law 12977
subst 12975 12971 12912 12976 12978
+ 8078 8096
= 12980 12823
spec 10467 64 10468
spec 12981 4850 12982
subst 12970 12972 12913 12979 12983
= 12779 9438
= 12778 1
* 12796 1
* 12798 5
= 12988 1
+ 59 4240
+ 69 4423
= 12991 1
+ 64 4240
+ 8077 4423
= 12994 8096
refl 12993
law 12996
subst 12995 4240 4850 7911 12997
= 12991 7915
refl 12990
law 13000
subst 12999 59 64 9498 13001
subst 12992 12993 12966 12998 13002
spec 12887 1 12893
subst 12989 12990 12966 13003 13004
= 12778 64
refl 12960
law 13007
subst 13006 475 12796 12905 13008
subst 12986 12987 12966 13005 13009
refl 12961
law 13011
subst 12985 12960 12966 13010 13012
subst 12965 12967 12913 12984 13013
refl 12962
law 13015
subst 12964 12961 12913 13014 13016
+ 1 12779
= 12780 13018
+ 12754 12961
refl 13020
law 13021
subst 13019 12754 8191 12845 13022
subst 12788 12962 12914 13017 13023
subst 12788 12914 12791 12959 13024
subst 12788 12791 12792 12911 13025
subst 12782 113 17 12787 13026
subst 12772 475 127 12777 13027
mp 12768 12769 13028
intro 13029
mp 12765 1230 13030
intro 13031
gen 13032
mp 116 1230 13033
intro 13034
dne 13035
mp 12759 1230 13036
intro 13037
gen 13038
mp 131 1230 13039
intro 13040
dne 13041
intro 13042
intro 13043
gen 13044
gen 13045
gen 13046
gen 13047
mp 158 12753 13048
intro 13049
+ 364 112
+ 13051 1
= 13052 133
imp 13053 89
all 13054
imp 13055 89
+ 512 127
+ 13057 1
= 13058 13051
imp 13059 89
all 13060
imp 13061 89
+ 13051 8
= 13063 133
spec 13060 8 1230
+ 13057 18
= 13066 5249
+ 7220 1
= 13066 13068
= 13066 1
+ 112 364
+ 5 13071
+ 1 13072
+ 475 113
+ 7220 5046
= 1 13075
= 13075 1
+ 12796 5249
+ 12798 1819
= 13079 1
+ 1 13071
+ 5 13081
spec 32 13071 7695
+ 364 5249
+ 5 13084
+ 512 1819
+ 17 13086
= 13087 25
= 13086 1
+ 1 13051
+ 5 13057
= 13091 8
spec 7541 112 7542
refl 13090
law 13094
subst 13092 13051 13071 13093 13095
+ 512 8
+ 5 2347
= 13097 13098
+ 519 8
+ 5 2356
= 13100 13101
all 13102
spec 34 364 1230
spec 13103 1 13104
spec 13099 112 13105
subst 13089 13090 13081 13096 13106
refl 13085
law 13108
subst 13088 13084 13081 13107 13109
+ 12798 1
+ 17 2347
= 13111 13112
spec 7337 364 7338
spec 13113 5249 13114
subst 13080 13085 13082 13110 13115
subst 13080 13082 13073 13083 13116
+ 12796 113
+ 12798 5046
= 13119 13111
refl 13118
law 13121
subst 13120 113 5249 12369 13122
+ 1 5046
= 13075 13124
refl 13074
law 13126
subst 13125 475 12796 12905 13127
subst 13077 13118 13078 13123 13128
subst 13077 13078 13073 13117 13129
subst 13076 13074 13073 13130 13127
+ 13071 13
+ 127 512
+ 13133 7388
= 13134 1
+ 1 12796
+ 112 13136
+ 5 12798
+ 127 13138
= 13139 1
+ 112 12796
+ 1 13141
+ 127 12798
+ 5 13143
= 13144 8
+ 127 25
= 13146 12705
spec 7838 5 7839
spec 13147 364 13148
refl 13142
law 13150
subst 13145 13141 13072 13149 13151
spec 2421 12796 7846
subst 13140 13142 13073 13152 13153
+ 364 13
+ 112 13155
+ 512 7388
+ 127 13157
= 13158 128
= 13157 1
+ 1 475
+ 5 7220
= 13162 8
refl 13161
law 13164
subst 13163 475 12796 12905 13165
spec 13099 5 13105
subst 13160 13161 13136 13166 13167
refl 13156
law 13169
subst 13159 13155 13136 13168 13170
+ 13133 1
+ 127 2347
= 13172 13173
+ 475 1
= 13175 7835
all 13176
spec 23 112 1230
spec 13177 364 13178
spec 13174 13 13179
subst 13135 13156 13137 13171 13180
subst 13135 13137 13073 13154 13181
+ 13071 8
+ 13133 18
= 13184 13172
refl 13183
law 13186
subst 13185 8 13 7639 13187
+ 1 18
= 13066 13189
refl 13063
law 13191
subst 13190 13051 13071 13093 13192
subst 13070 13183 13132 13188 13193
subst 13070 13132 13073 13182 13194
subst 13070 13073 13074 13131 13195
subst 13069 113 17 12787 13196
subst 13067 475 127 12777 13197
mp 13064 13065 13198
intro 13199
mp 13062 1230 13200
intro 13201
gen 13202
mp 116 1230 13203
intro 13204
dne 13205
mp 13056 1230 13206
intro 13207
gen 13208
mp 131 1230 13209
intro 13210
dne 13211
intro 13212
intro 13213
gen 13214
gen 13215
gen 13216
gen 13217
mp 145 13050 13218
intro 13219
= 2419 17
spec 4648 8 1230
+ 364 18
= 13223 1
= 13223 13
= 1 4877
subst 13226 5046 112 1230 5053
subst 3828 112 5046 13227 3958
+ 1 1819
+ 4877 5
= 1 13230
= 13230 1
+ 5246 5
= 13233 1
+ 5 4775
spec 32 127 7695
+ 17 475
= 13237 25
spec 7604 1 7605
refl 2420
law 13240
subst 13238 128 4775 13239 13241
+ 5246 1
+ 17 4646
= 13243 13244
spec 7337 127 7338
spec 13245 1 13246
subst 13234 2420 13235 13242 13247
subst 13234 13235 13229 13236 13248
= 13230 13
spec 7604 5 7605
refl 8143
law 13252
subst 13250 5046 1819 13251 13253
subst 13232 12727 13229 13249 13254
subst 13231 8143 13229 13255 13253
+ 127 13
+ 364 7388
= 13258 1
+ 5 4877
= 13260 8
refl 13124
law 13262
subst 13261 5046 1819 13251 13263
all 13099
spec 34 127 1230
spec 13265 1 13266
spec 7837 5 13267
subst 13259 13124 13229 13264 13268
= 13223 4646
refl 2419
law 13271
subst 13270 8 13 7639 13272
subst 13224 13257 13229 13269 13273
subst 13224 13229 8143 13256 13274
subst 13225 5046 112 13228 13275
subst 13224 113 17 12787 13276
mp 13221 13222 13277
intro 13278
mp 4650 1230 13279
intro 13280
gen 13281
mp 116 1230 13282
intro 13283
dne 13284
mp 6916 1230 13285
intro 13286
gen 13287
mp 116 1230 13288
intro 13289
dne 13290
intro 13291
intro 13292
gen 13293
gen 13294
gen 13295
mp 126 13220 13296
intro 13297
= 2792 1
spec 106 0 1230
= 10022 1
subst 13301 5 1 1230 10026
mp 13299 13300 13302
intro 13303
intro 13304
gen 13305
gen 13306
mp 111 13298 13307
intro 13308
= 2785 193
spec 100 51 1230
subst 2790 216 193 2807 2787
mp 13310 13311 13312
intro 13313
gen 13314
mp 103 13309 13315
intro 13316
spec 95 1 1230
mp 3 13318 4328
intro 13319
gen 13320
mp 98 13317 13321
intro 13322
= 2636 1
spec 90 0 1230
mp 13324 13325 2638
intro 13326
gen 13327
mp 93 13323 13328
intro 13329
* 69 193
* 5 193
* 17 13332
= 13331 13333
imp 84 13334
all 13335
* 59 0
* 5 1595
= 13337 13338
ind 84
* 69 0
= 13341 1
* 5 0
* 17 0
= 13344 70
= 1 13343
mul0 1
law 13347
refl 1595
law 13349
subst 13346 1595 0 13348 13350
refl 13343
law 13352
subst 13345 0 1595 13351 13353
= 1 13344
mul0 5
law 13356
subst 13355 13343 0 13357 13353
subst 1398 13343 13338 13354 13358
mul0 59
law 13360
subst 13342 0 13338 13359 13361
mp 13339 13340 13362
* 348 6
= 13364 1
+ 82 69
* 348 5
+ 13367 348
= 13368 1
+ 83 69
+ 10716 348
= 13371 1
+ 59 5
* 17 13373
+ 69 17
* 112 13375
= 13376 238
* 17 6
= 1 13378
mulS 5 1
law 13380
refl 13332
law 13382
subst 13379 13332 13373 13381 13383
refl 13374
law 13385
subst 13377 13373 13332 13384 13386
= 1 13376
* 112 783
+ 10716 238
= 13389 13390
spec 8278 59 8279
spec 13391 5 13392
subst 13388 13374 13370 13393 13386
subst 13372 13374 13333 13387 13394
= 13368 9803
refl 13366
law 13397
subst 13396 82 83 1230 13398
subst 13369 13370 13333 13395 13399
mulS 69 1
law 13401
subst 13365 13366 13333 13400 13402
intro 13403
gen 13404
mp 13336 13363 13405
gen 13406
gen 13407
mp 87 13330 13408
intro 13409
+ 112 17
* 13411 5
= 13412 1
* 1 18
* 5 13411
= 13415 1
+ 4333 64
+ 8053 8077
= 13418 1
+ 70 64
+ 148 8077
+ 148 1
= 13421 13422
spec 66 1 1230
spec 65 5 13424
refl 13420
law 13426
subst 13423 64 59 13425 13427
+ 1 8077
= 13418 13429
spec 65 17 13424
refl 13417
law 13432
subst 13430 4333 70 13431 13433
subst 13419 13420 77 13428 13434
* 5 113
+ 8053 59
= 13436 13437
spec 73 17 7484
spec 13438 5 13439
subst 13416 13417 77 13435 13440
* 13411 1
* 1 13411
= 13442 13443
spec 66 18 1230
spec 13444 1 13445
subst 13413 13414 77 13441 13446
gen 13447
gen 13448
gen 13449
mp 81 13410 13450
intro 13451
* 17 12544
* 17 193
+ 69 13454
= 13453 13455
imp 72 13456
all 13457
* 5 2636
+ 59 13343
= 13459 13460
ind 72
* 17 2792
= 13463 1
= 69 1
+ 59 0
+ 69 0
= 13467 783
refl 13466
law 13469
subst 13468 0 13343 13358 13470
= 1 13467
add0 59
law 13473
subst 13472 13466 59 13474 13470
subst 13465 13466 13460 13471 13475
= 13463 70
refl 13459
law 13478
subst 13477 2636 1 2638 13479
subst 13464 59 13460 13476 13480
mp 13461 13462 13481
* 112 12558
= 13483 1
* 17 9
s 18
* 112 13486
= 13487 1
+ 68 17
* 112 18
+ 13490 112
= 13491 1
+ 71 17
+ 348 148
+ 13494 112
= 13495 1
+ 70 17
+ 69 13497
+ 148 112
+ 348 13499
= 13500 757
* 112 6
= 1 13502
mulS 17 1
law 13504
refl 13454
law 13506
subst 13503 13454 13497 13505 13507
refl 13498
law 13509
subst 13501 13497 13454 13508 13510
+ 13494 1
+ 348 13422
= 13512 13513
+ 4388 1
+ 721 8
= 13515 13516
all 13517
spec 23 69 1230
spec 13518 70 13519
spec 13514 17 13520
subst 13496 13498 13455 13511 13521
= 13491 5249
refl 13489
law 13524
subst 13523 68 71 1230 13525
subst 13492 13493 13455 13522 13526
mulS 17 8
law 13528
subst 13488 13489 13455 13527 13529
= 13483 238
addS 5 1
law 13532
refl 13453
law 13534
subst 13531 12544 9 13533 13535
subst 13484 13485 13455 13530 13536
intro 13537
gen 13538
mp 13458 13482 13539
gen 13540
gen 13541
mp 75 13452 13542
intro 13543
= 13332 11571
imp 65 13545
all 13546
= 1595 48
ind 65
= 13343 1
= 1 4331
spec 49 1 1230
refl 48
law 13553
subst 13551 48 0 13552 13554
subst 13550 0 48 13555 13348
mp 13548 13549 13556
= 13378 1
= 13375 1
+ 64 5
* 6 17
= 1 13561
spec 62 1 1230
spec 61 5 13563
refl 11571
law 13565
subst 13562 11571 13560 13564 13566
= 13375 42
refl 13373
law 13569
subst 13568 59 64 1230 13570
subst 13559 13560 11571 13567 13571
subst 13558 13373 11571 13572 13381
intro 13573
gen 13574
mp 13547 13557 13575
gen 13576
mp 67 13544 13577
intro 13578
* 6 193
+ 13332 193
= 13580 13581
imp 61 13582
all 13583
+ 1595 0
= 11694 13585
ind 61
= 11698 1
+ 13343 0
= 1 13589
add0 1595
law 13591
refl 13585
law 13593
subst 13590 13585 1595 13592 13594
subst 1398 1595 13585 13595 13351
subst 13588 0 13585 13596 11702
mp 13586 13587 13597
* 168 6
= 13599 1
+ 4680 168
= 13601 1
+ 60 6
+ 69 5
+ 13604 168
= 13605 1
+ 60 5
s 13607
+ 13604 17
s 13609
= 13610 1
+ 13373 1
s 13612
+ 13375 5
s 13614
= 13615 1
+ 13373 193
+ 13375 6
= 13618 12546
refl 13617
law 13620
subst 13619 13373 13332 13384 13621
= 1 13618
addS 13373 1
law 13624
subst 13623 13617 13613 13625 13621
subst 13616 13617 13581 13622 13626
= 13610 193
+ 13604 1
+ 783 5
= 13629 13630
+ 445 1
+ 757 5
= 13632 13633
all 13634
spec 29 59 1230
spec 13635 1 13636
spec 13631 5 13637
refl 13608
law 13639
subst 13628 13607 13612 13638 13640
subst 13611 13613 13581 13627 13641
addS 60 5
law 13643
subst 13606 13608 13581 13642 13644
= 13601 12550
subst 13646 58 60 1230 11824
subst 13602 13603 13581 13645 13647
mulS 6 1
law 13649
subst 13600 11822 13581 13648 13650
intro 13651
gen 13652
mp 13584 13598 13653
gen 13654
mp 63 13579 13655
intro 13656
* 51 193
= 13658 193
imp 56 13659
all 13660
* 51 0
= 13662 0
ind 56
mul0 51
law 13665
mp 13663 13664 13666
* 51 6
= 13668 1
+ 55 51
+ 1042 51
= 13671 1
+ 55 0
s 13673
+ 1042 0
s 13675
= 13676 1
s 55
s 1042
= 13679 193
refl 13678
law 13681
subst 13680 55 1 1230 13682
= 13676 193
add0 55
law 13685
refl 13674
law 13687
subst 13684 13673 55 13686 13688
subst 13677 13678 193 13683 13689
addS 55 0
law 13691
subst 13672 13674 193 13690 13692
mulS 51 1
law 13694
subst 13669 13670 193 13693 13695
intro 13696
gen 13697
mp 13661 13667 13698
mp 57 13657 13699
intro 13700
= 7430 1
+ 1595 1
+ 13343 5
= 13704 1
= 13704 13
refl 13703
law 13707
subst 13706 1595 0 13348 13708
subst 13705 2 1 4328 13709
mulS 1 0
law 13711
subst 13702 13703 1 13710 13712
gen 13713
mp 54 13701 13714
intro 13715
* 0 193
= 13717 0
imp 49 13718
all 13719
= 1074 0
ind 49
mp 13721 13722 2641
* 0 6
= 13724 1
+ 48 0
+ 4331 0
= 13727 1
add0 48
law 13729
subst 13728 48 0 1230 13730
mulS 0 1
law 13732
subst 13725 13726 0 13731 13733
intro 13734
gen 13735
mp 13720 13723 13736
mp 50 13716 13737
intro 13738
= 113 25
imp 13740 3199
= 128 8
imp 13742 4404
all 13743
spec 40 17 1230
spec 13744 5 13745
spec 13741 1 13746
= 135 1
spec 14 5 2786
subst 2195 13 8 13749 1230
subst 13748 42 8 13750 12638
mp 36 13747 13751
intro 13752
gen 13753
gen 13754
gen 13755
mp 47 13739 13756
intro 13757
+ 17 193
= 13759 12544
imp 13760 37
imp 38 13761
all 13762
= 2792 2636
imp 13764 104
ind 38
subst 13301 2636 1 2638 1230
subst 738 2792 1 13767 12563
intro 13768
mp 13765 13766 13769
= 12601 9
inj 25 8
law 13772
+ 112 6
= 13774 1
subst 13775 12544 9 13533 1230
= 1 13774
addS 17 1
law 13778
refl 13759
law 13780
subst 13777 13759 12601 13779 13781
subst 12604 13759 9 13776 13782
mp 13771 13773 13783
mp 36 1230 13784
intro 13785
intro 13786
gen 13787
mp 13763 13770 13788
gen 13789
gen 13790
mp 41 13758 13791
intro 13792
+ 112 18
= 13794 1
+ 13411 5
= 13796 1
+ 7388 1
+ 17 112
+ 13799 1
= 13800 8123
spec 7337 17 7338
spec 13801 1 13802
= 13796 13
spec 5250 5 5251
refl 19
law 13806
subst 13804 18 7388 13805 13807
subst 13797 13798 31 13803 13808
= 1 13796
+ 13411 1
= 13811 8122
spec 8145 5 8146
spec 13812 1 13813
subst 13810 19 20 13814 13807
subst 13795 19 31 13809 13815
gen 13816
gen 13817
gen 13818
mp 35 13793 13819
intro 13820
+ 17 13
+ 135 17
= 1 13823
spec 8145 1 8146
spec 7336 5 13825
refl 26
law 13827
subst 13824 26 13822 13826 13828
= 13794 113
refl 20
law 13831
subst 13830 8 13 7639 13832
subst 13795 13822 26 13829 13833
subst 13797 20 26 13834 13814
gen 13835
gen 13836
gen 13837
mp 30 13821 13838
intro 13839
+ 18 193
+ 17 12544
= 13841 13842
imp 21 13843
all 13844
+ 8 0
+ 5 2636
= 13846 13847
ind 21
+ 18 0
= 13850 1
= 18 25
= 1 2792
refl 2636
law 13854
subst 13853 2636 1 2638 13855
refl 8
law 13857
subst 13852 1 2636 13856 13858
add0 8
law 13860
subst 13851 8 13847 13859 13861
mp 13848 13849 13862
+ 13411 6
= 13864 1
s 19
s 13796
= 13867 1
s 20
s 13794
= 13870 1
+ 17 9
+ 112 13486
= 13873 113
= 1 12558
subst 13875 12544 9 13533 12574
refl 13872
law 13877
subst 13874 9 12544 13876 13878
= 1 13873
addS 17 8
law 13881
subst 13880 13872 13869 13882 13878
subst 13871 13872 13842 13879 13883
= 13867 193
refl 13866
law 13886
subst 13885 19 20 1230 13887
subst 13868 13869 13842 13884 13888
addS 18 1
law 13890
subst 13865 13866 13842 13889 13891
intro 13892
gen 13893
mp 13845 13863 13894
gen 13895
gen 13896
mp 24 13840 13897
intro 13898
= 12544 9993
imp 14 13900
all 13901
= 2636 2
ind 14
+ 0 5
= 1 13905
refl 2
law 13907
subst 13906 2 1 4328 13908
subst 13299 1 2 13909 2638
mp 13903 13904 13910
= 13486 1
s 13
= 1 9996
spec 11 1 1230
spec 10 5 13915
subst 13914 9993 13913 13916 10047
= 13486 193
refl 9
law 13919
subst 13918 8 13 1230 13920
subst 13912 13913 9993 13917 13921
subst 12559 9 9993 13922 13533
intro 13923
gen 13924
mp 13902 13911 13925
gen 13926
mp 16 13899 13927
intro 13928
+ 6 193
s 12544
= 13930 13931
imp 10 13932
all 13933
+ 193 0
= 13935 2791
ind 10
+ 6 0
= 13938 1
subst 12499 1 2636 13856 2806
add0 193
law 13941
subst 13939 193 2791 13940 13942
mp 13936 13937 13943
+ 168 6
= 13945 1
s 7
s 9999
= 13948 1
s 9
s 13486
= 13951 193
refl 13950
law 13953
subst 13952 9 12544 13876 13954
= 13948 193
refl 13947
law 13957
subst 13956 7 9 1230 13958
subst 13949 13950 13931 13955 13959
addS 6 1
law 13961
subst 13946 13947 13931 13960 13962
intro 13963
gen 13964
mp 13934 13944 13965
gen 13966
mp 12 13929 13967
intro 13968
+ 0 193
= 13970 193
imp 3 13971
all 13972
+ 0 0
= 13974 0
ind 3
add0 0
law 13977
mp 13975 13976 13978
+ 0 6
= 13980 1
s 2
s 13905
= 13983 193
refl 13982
law 13985
subst 13984 2 1 1230 13986
addS 0 1
law 13988
subst 13981 13982 193 13987 13989
intro 13990
gen 13991
mp 13973 13979 13992
mp 4 13969 13993"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((n5 = 0) → (n10 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((((n5 * n10) + n13) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((n5 = 0) → (n11 = n12)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n11) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = n7)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))) → False)) → False) → False)) → False))))) → (n3 = n2)))))))) → ((((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (n10 + n8)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 + n8))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n10) + n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (((Nat.succ (Nat.succ 0)) * n10) + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = ((Nat.succ (Nat.succ 0)) * n5)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (∃ n12 : Nat, ((((n5 = 0) → (n10 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) ∧ (((n5 * n10) + n13) = n12))))) ∧ ((((n5 = 0) → (n11 = n12)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n11) = n12))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12))))))))))))))) → (n6 = n7)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))))))))) → (n3 = n2)))))))) ∧ ((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (n10 + n8)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 + n8))))) ∧ ((∃ n11 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n10) + n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (((Nat.succ (Nat.succ 0)) * n10) + n9))))))))))))) → (n6 = ((Nat.succ (Nat.succ 0)) * n5)))))))))))))))))) :=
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
