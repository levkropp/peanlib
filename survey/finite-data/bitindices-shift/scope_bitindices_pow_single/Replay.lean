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
imp 340 10
imp 305 341
imp 342 10
imp 343 10
imp 254 344
imp 345 10
imp 346 10
imp 81 347
imp 348 10"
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
imp 1091 89
imp 1056 1092
imp 1093 89
imp 1094 89
imp 885 1095
imp 1096 89
hyp
mp 716 1098 1098
mp 885 1098 1098
mp 1056 1098 1098
mp 1091 1101 1098
intro 1102
mp 1094 1100 1103
intro 1104
mp 1097 1099 1105
intro 1106
intro 1107
imp 1010 919
+ 1022 1
= 1110 1057
imp 1111 89
imp 1019 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1015 1117
imp 1118 89
imp 1109 1119
imp 1120 89
* 733 127
+ 1122 51
= 1110 1123
imp 1124 89
imp 1019 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1015 1130
imp 1131 89
imp 1109 1132
imp 1133 89
imp 1010 191
* 733 5
+ 1136 1
= 1137 1123
imp 1138 89
imp 1019 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1015 1144
imp 1145 89
imp 1135 1146
imp 1147 89
imp 1148 907
imp 1134 1149
* 733 364
+ 1151 51
= 1021 1152
imp 1153 89
imp 1019 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1015 1159
imp 1160 89
imp 1011 1161
imp 1162 89
= 1137 1152
imp 1164 89
imp 1019 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1015 1170
imp 1171 89
imp 1135 1172
imp 1173 89
imp 1174 104
imp 1163 1175
all 1176
* 733 512
+ 1178 51
= 926 1179
imp 1180 89
imp 925 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 493 1186
imp 1187 89
imp 921 1188
imp 1189 89
= 939 1179
imp 1191 89
imp 925 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 493 1197
imp 1198 89
imp 938 1199
imp 1200 89
imp 1201 104
imp 1190 1202
all 1203
all 1204
spec 955 1069 1098
spec 1205 733 1206
spec 1177 5 1207
spec 1150 17 1208
mp 1068 1209 1098
= 734 733
imp 1211 89
all 1212
imp 1213 89
= 1069 1069
imp 1215 89
imp 1214 1216
imp 1217 89
= 112 0
imp 1010 1219
+ 1122 1
= 1221 1123
imp 1222 89
imp 1019 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1015 1228
imp 1229 89
imp 1220 1230
imp 1231 89
imp 1114 1232
imp 1141 1163
all 1234
= 957 1152
imp 1236 89
imp 423 1237
imp 1238 89
imp 1239 1190
all 1240
all 1241
spec 965 1069 1098
spec 1242 733 1243
spec 1235 17 1244
spec 1233 51 1245
spec 92 733 1098
mp 1214 1098 1247
refl 1069
law 1249
mp 1215 1248 1250
intro 1251
mp 1218 1246 1252
mp 1121 1210 1253
mp 1049 1098 1254
= 51 1069
imp 1010 1256
+ 1036 51
= 1258 1057
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1214 1263
imp 1264 89
imp 1015 1265
imp 1266 89
imp 1257 1267
imp 1268 89
= 5 1057
imp 1010 1270
= 169 733
imp 1272 89
all 1273
imp 1274 89
+ 1036 17
= 1276 1123
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1275 1281
imp 1282 89
imp 1015 1283
imp 1284 89
imp 1271 1285
imp 1286 89
= 1 1057
imp 1010 1288
= 1037 1123
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1019 1294
imp 1295 89
imp 1015 1296
imp 1297 89
imp 1289 1298
imp 1299 89
imp 1300 104
imp 1287 1301
= 5 1123
imp 1010 1303
= 1276 1152
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1275 1309
imp 1310 89
imp 1015 1311
imp 1312 89
imp 1304 1313
imp 1314 89
= 1 1123
imp 1010 1316
= 1037 1152
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1019 1322
imp 1323 89
imp 1015 1324
imp 1325 89
imp 1317 1326
imp 1327 89
imp 1328 104
imp 1315 1329
all 1330
= 5 1152
imp 919 1332
= 973 1179
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 972 1338
imp 1339 89
imp 493 1340
imp 1341 89
imp 1333 1342
imp 1343 89
= 1 1152
imp 919 1345
= 987 1179
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 423 1351
imp 1352 89
imp 493 1353
imp 1354 89
imp 1346 1355
imp 1356 89
imp 1357 104
imp 1344 1358
all 1359
all 1360
spec 1003 1069 1098
spec 1361 733 1362
spec 1331 1 1363
spec 1302 51 1364
mp 1082 1365 1098
imp 1114 1300
imp 1141 1328
all 1368
imp 1239 1357
all 1370
all 1371
spec 1008 1069 1098
spec 1372 733 1373
spec 1369 17 1374
spec 1367 51 1375
mp 1218 1376 1252
mp 1269 1366 1377
mp 1083 1255 1378
intro 1379
intro 1380
intro 1381
gen 1382
gen 1383
gen 1384
mp 1091 1108 1385
intro 1386
= 1110 1022
imp 1388 89
imp 1019 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1015 1394
imp 1395 89
imp 1109 1396
imp 1397 89
= 1110 1122
imp 1399 89
imp 1019 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1015 1405
imp 1406 89
imp 1109 1407
imp 1408 89
= 1137 1122
imp 1410 89
imp 1019 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1015 1416
imp 1417 89
imp 1135 1418
imp 1419 89
imp 1420 907
imp 1409 1421
= 1021 1151
imp 1423 89
imp 1019 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1015 1429
imp 1430 89
imp 1011 1431
imp 1432 89
= 1137 1151
imp 1434 89
imp 1019 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1015 1440
imp 1441 89
imp 1135 1442
imp 1443 89
imp 1444 104
imp 1433 1445
all 1446
= 926 1178
imp 1448 89
imp 925 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 493 1454
imp 1455 89
imp 921 1456
imp 1457 89
= 939 1178
imp 1459 89
imp 925 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 493 1465
imp 1466 89
imp 938 1467
imp 1468 89
imp 1469 104
imp 1458 1470
all 1471
all 1472
spec 955 1020 1098
spec 1473 733 1474
spec 1447 5 1475
spec 1422 17 1476
mp 1033 1477 1098
+ 1020 0
= 1479 1020
imp 1480 89
imp 1015 1481
imp 1482 89
= 1221 1122
imp 1484 89
imp 1019 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1015 1490
imp 1491 89
imp 1220 1492
imp 1493 89
imp 1391 1494
imp 1413 1433
all 1496
= 957 1151
imp 1498 89
imp 423 1499
imp 1500 89
imp 1501 1458
all 1502
all 1503
spec 965 1020 1098
spec 1504 733 1505
spec 1497 17 1506
spec 1495 0 1507
spec 220 51 1098
mp 1015 1098 1509
+ 1022 0
= 1511 1
+ 17 17
= 1 1022
= 1022 1
+ 51 51
* 1516 17
* 1516 112
= 1518 1
* 51 17
+ 1520 1520
* 51 112
+ 1522 1522
= 1523 1
+ 17 1520
+ 112 1522
= 1526 113
spec 56 17 1098
refl 1525
law 1529
subst 1527 1520 17 1528 1530
+ 1 1522
= 1523 1532
refl 1521
law 1534
subst 1533 1520 17 1528 1535
subst 1524 1525 1513 1531 1536
* 1516 1
+ 55 55
= 1538 1539
+ 51 5
* 1541 1
+ 55 59
= 1542 1543
all 1544
spec 80 51 1098
spec 1545 51 1546
spec 1540 17 1547
subst 1519 1521 1513 1537 1548
* 1 112
= 1022 1550
= 1 1516
= 1516 1
+ 51 0
s 1554
= 1555 193
add0 51
law 1557
refl 1555
law 1559
subst 1556 1554 51 1558 1560
addS 51 0
law 1562
subst 1553 1555 733 1561 1563
refl 1516
law 1565
subst 1552 1516 733 1564 1566
refl 1020
law 1568
subst 1551 733 1516 1567 1569
subst 1515 1517 1513 1549 1570
subst 1514 1020 1513 1571 1569
+ 1513 0
add0 1513
law 1574
+ 1 0
= 1511 1576
refl 1479
law 1578
subst 1577 1020 1513 1571 1579
subst 1512 1573 1513 1575 1580
subst 1512 1513 1020 1572 1581
mp 1480 1510 1582
intro 1583
mp 1483 1508 1584
mp 1398 1478 1585
mp 1049 1098 1586
= 0 1020
imp 1010 1588
+ 1036 0
= 1590 1022
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1015 1595
imp 1596 89
imp 1015 1597
imp 1598 89
imp 1589 1599
imp 1600 89
= 5 1022
imp 1010 1602
= 1276 1122
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1275 1608
imp 1609 89
imp 1015 1610
imp 1611 89
imp 1603 1612
imp 1613 89
imp 1010 1514
= 1037 1122
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1019 1620
imp 1621 89
imp 1015 1622
imp 1623 89
imp 1615 1624
imp 1625 89
imp 1626 104
imp 1614 1627
= 5 1122
imp 1010 1629
= 1276 1151
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1275 1635
imp 1636 89
imp 1015 1637
imp 1638 89
imp 1630 1639
imp 1640 89
= 1 1122
imp 1010 1642
= 1037 1151
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1019 1648
imp 1649 89
imp 1015 1650
imp 1651 89
imp 1643 1652
imp 1653 89
imp 1654 104
imp 1641 1655
all 1656
= 5 1151
imp 919 1658
= 973 1178
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 972 1664
imp 1665 89
imp 493 1666
imp 1667 89
imp 1659 1668
imp 1669 89
= 1 1151
imp 919 1671
= 987 1178
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 423 1677
imp 1678 89
imp 493 1679
imp 1680 89
imp 1672 1681
imp 1682 89
imp 1683 104
imp 1670 1684
all 1685
all 1686
spec 1003 1020 1098
spec 1687 733 1688
spec 1657 1 1689
spec 1628 0 1690
mp 1048 1691 1098
imp 1391 1626
imp 1413 1654
all 1694
imp 1501 1683
all 1696
all 1697
spec 1008 1020 1098
spec 1698 733 1699
spec 1695 17 1700
spec 1693 0 1701
mp 1483 1702 1584
mp 1601 1692 1703
mp 191 1587 1704
intro 1705
intro 1706
intro 1707
gen 1708
gen 1709
gen 1710
mp 1056 1387 1711
intro 1712
= 0 17
= 0 1
imp 1715 89
imp 229 1716
spec 189 0 1098
spec 1717 17 1718
= 216 168
imp 1720 89
all 1721
imp 1722 89
imp 186 229
imp 1723 1724
imp 108 229
imp 225 1726
all 1727
spec 125 51 1098
spec 1728 193 1729
spec 1725 17 1730
imp 97 220
spec 175 0 1098
spec 1732 1 1733
spec 97 1 1098
mp 97 1734 1735
mp 220 1731 1736
mp 423 1098 1098
intro 1738
intro 1739
mp 960 1098 1740
intro 1741
dne 1742
mp 423 1737 1743
mp 493 1719 1744
refl 17
law 1746
subst 985 17 0 1098 1747
mp 1714 1745 1748
intro 1749
dne 1750
intro 1751
mp 986 1098 1752
mp 423 1098 1743
spec 989 5 1098
mp 958 1098 1098
intro 1756
intro 1757
mp 960 1098 1758
intro 1759
dne 1760
mp 958 1755 1761
intro 1762
mp 991 1754 1763
intro 1764
intro 1765
mp 995 1753 1766
intro 1767
intro 1768
gen 1769
gen 1770
gen 1771
gen 1772
mp 1009 1713 1773
intro 1774
imp 919 89
= 665 127
imp 1777 89
all 1778
imp 1779 89
imp 1780 975
imp 1781 89
= 169 127
imp 1783 89
all 1784
imp 1785 89
* 127 1
+ 1787 17
= 1788 364
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1786 1793
imp 1794 89
= 112 17
imp 889 1790
imp 1797 89
imp 1796 89
imp 104 1799
= 562 364
imp 1801 89
all 1802
imp 1803 89
+ 900 112
= 1805 364
imp 1806 89
imp 1804 1807
imp 1808 89
+ 563 1
= 1810 512
imp 1811 89
all 1812
imp 1813 89
* 364 17
+ 1815 127
= 1816 512
imp 1817 89
imp 1814 1818
imp 1819 89
= 7 512
imp 1821 89
all 1822
imp 1823 89
* 364 5
+ 1825 1
= 1826 512
imp 1827 89
imp 1824 1828
imp 1829 89
= 127 1
imp 1831 89
imp 37 1832
imp 1833 89
imp 1830 1834
imp 1820 1835
s 512
+ 1837 1
= 1838 519
imp 1839 89
all 1840
imp 1841 89
* 512 112
+ 1843 364
= 1844 519
imp 1845 89
imp 1842 1846
imp 1847 89
= 7 519
imp 1849 89
all 1850
imp 1851 89
* 512 5
+ 1853 1
= 1854 519
imp 1855 89
imp 1852 1856
imp 1857 89
= 364 1
imp 1859 89
imp 906 1860
imp 1861 89
imp 1858 1862
imp 1848 1863
all 1864
* 519 127
+ 1866 17
= 1867 690
imp 1868 89
imp 783 1869
imp 1870 89
= 7 690
imp 1872 89
all 1873
imp 1874 89
* 519 5
+ 1876 1
= 1877 690
imp 1878 89
imp 1875 1879
imp 1880 89
= 127 5
imp 1882 908
imp 1883 89
imp 1881 1884
imp 1871 1885
all 1886
all 1887
= 665 723
imp 1889 89
all 1890
imp 1891 89
+ 817 17
= 1893 723
imp 1894 89
imp 1892 1895
imp 1896 89
= 7 723
imp 1898 89
all 1899
imp 1900 89
* 690 5
+ 1902 1
= 1903 723
imp 1904 89
imp 1901 1905
imp 1906 89
imp 1907 910
imp 1897 1908
all 1909
all 1910
all 1911
= 891 807
imp 1913 89
imp 889 1914
imp 1915 89
= 901 807
imp 1917 89
imp 899 1918
imp 1919 89
imp 1920 910
imp 1916 1921
all 1922
all 1923
all 1924
all 1925
spec 917 364 1098
spec 1926 127 1927
spec 1912 5 1928
spec 1888 112 1929
spec 1865 1 1930
spec 1836 17 1931
mp 1809 1932 1098
mp 1798 1933 1098
mp 1796 1098 1098
intro 1935
intro 1936
mp 1800 1934 1937
intro 1938
dne 1939
intro 1940
mp 889 1098 1098
mp 1789 1942 1098
intro 1943
mp 1798 1941 1944
mp 1796 1098 1945
intro 1946
gen 1947
mp 1791 1098 1948
intro 1949
dne 1950
intro 1951
mp 1792 1098 1098
intro 1953
intro 1954
mp 1794 1098 1955
intro 1956
dne 1957
mp 1792 1952 1958
intro 1959
mp 1786 1098 1098
intro 1961
intro 1962
mp 1794 1098 1963
intro 1964
dne 1965
mp 1786 1960 1966
intro 1967
= 5 127
imp 1219 1969
imp 359 1795
imp 1971 89
imp 1970 1972
mp 1971 1098 1098
intro 1974
intro 1975
mp 1973 1098 1976
intro 1977
dne 1978
= 0 112
imp 1980 89
= 2 127
imp 1982 89
all 1983
imp 1984 89
imp 1716 229
imp 97 1986
spec 210 0 1098
spec 1987 112 1988
spec 97 112 1098
mp 1985 1989 1990
refl 0
law 1992
subst 191 0 112 1098 1993
mp 1219 1098 1994
intro 1995
mp 1981 1991 1996
mp 359 1979 1997
mp 1795 1968 1998
intro 1999
mp 1780 1098 1098
mp 974 2001 1098
intro 2002
mp 1782 2000 2003
mp 37 1098 2004
intro 2005
gen 2006
mp 976 1098 2007
intro 2008
dne 2009
intro 2010
mp 977 1098 1098
intro 2012
intro 2013
mp 979 1098 2014
intro 2015
dne 2016
mp 977 2011 2017
intro 2018
mp 972 1098 1098
intro 2020
intro 2021
mp 979 1098 2022
intro 2023
dne 2024
mp 972 2019 2025
intro 2026
mp 981 1098 1098
intro 2028
intro 2029
mp 983 1098 2030
intro 2031
dne 2032
imp 1714 89
= 2 112
imp 2035 89
all 2036
imp 2037 89
spec 1987 17 1988
spec 97 17 1098
mp 2038 2039 2040
subst 191 0 17 1098 1993
mp 919 1098 2042
intro 2043
mp 2034 2041 2044
mp 493 2033 2045
mp 980 2027 2046
mp 104 1098 2047
intro 2048
= 1 5
mp 986 1098 1098
intro 2051
intro 2052
mp 997 1098 2053
intro 2054
dne 2055
mp 919 2056 1098
refl 1
law 2058
subst 2050 1 112 2057 2059
mp 968 1098 1098
intro 2061
intro 2062
mp 983 1098 2063
intro 2064
dne 2065
mp 919 2066 1098
subst 907 112 1 2060 2067
mp 104 1098 2068
intro 2069
mp 1776 2049 2070
intro 2071
dne 2072
intro 2073
intro 2074
gen 2075
gen 2076
gen 2077
gen 2078
mp 1004 1775 2079
intro 2080
mp 921 1098 1752
spec 931 1 1098
mp 961 2083 1098
intro 2084
intro 2085
mp 934 2082 2086
intro 2087
intro 2088
gen 2089
gen 2090
gen 2091
gen 2092
mp 966 2081 2093
intro 2094
mp 934 1098 1098
intro 2096
intro 2097
mp 936 1098 2098
intro 2099
dne 2100
mp 493 2101 2045
= 147 364
imp 2103 89
imp 899 2104
imp 2105 89
imp 2106 89
all 2107
imp 1219 920
imp 2108 89
imp 359 2110
imp 2111 89
imp 2109 2112
mp 2111 1098 1098
intro 2114
intro 2115
mp 2113 1098 2116
intro 2117
dne 2118
mp 359 2119 1997
imp 1796 187
+ 890 5
= 2122 364
imp 2123 89
imp 511 2124
imp 2125 89
= 665 512
imp 2127 89
all 2128
imp 2129 89
* 364 127
+ 2131 17
= 2132 512
imp 2133 89
imp 2130 2134
imp 2135 89
* 364 112
+ 2137 1
= 2138 512
imp 2139 89
imp 1824 2140
imp 2141 89
= 127 112
imp 2143 908
imp 2144 89
imp 2142 2145
imp 2136 2146
= 562 519
imp 2148 89
all 2149
imp 2150 89
* 512 364
+ 2152 112
= 2153 519
imp 2154 89
imp 2151 2155
imp 2156 89
= 364 5
= 112 1
imp 2159 89
imp 2158 2160
imp 2161 89
imp 1858 2162
imp 2157 2163
all 2164
* 519 512
+ 2166 17
= 2167 690
imp 2168 89
imp 783 2169
imp 2170 89
= 512 5
imp 2172 908
imp 2173 89
imp 1881 2174
imp 2171 2175
all 2176
all 2177
spec 1912 112 1928
spec 2178 5 2179
spec 2165 17 2180
spec 2147 1 2181
mp 2126 2182 1098
mp 2106 2183 1098
mp 2121 2184 1937
intro 2185
dne 2186
intro 2187
mp 2103 1098 1098
intro 2189
intro 2190
mp 2105 1098 2191
intro 2192
dne 2193
mp 2103 2188 2194
intro 2195
mp 899 1098 1098
intro 2197
intro 2198
mp 2105 1098 2199
intro 2200
dne 2201
mp 899 2196 2202
intro 2203
mp 2106 2204 1098
mp 1796 1098 2205
intro 2206
gen 2207
mp 2108 2120 2208
intro 2209
dne 2210
intro 2211
mp 927 1098 1098
intro 2213
intro 2214
mp 929 1098 2215
intro 2216
dne 2217
mp 927 2212 2218
intro 2219
mp 925 1098 1098
intro 2221
intro 2222
mp 929 1098 2223
intro 2224
dne 2225
mp 925 2220 2226
intro 2227
mp 930 2228 1098
mp 37 1098 2229
intro 2230
gen 2231
mp 932 2102 2232
intro 2233
dne 2234
mp 104 1098 2235
intro 2236
mp 938 1098 1098
intro 2238
intro 2239
mp 949 1098 2240
intro 2241
dne 2242
mp 919 2243 1098
subst 2050 1 0 2244 2059
mp 921 1098 1098
intro 2246
intro 2247
mp 936 1098 2248
intro 2249
dne 2250
mp 919 2251 1098
subst 907 0 1 2245 2252
mp 104 1098 2253
intro 2254
mp 1776 2237 2255
intro 2256
dne 2257
intro 2258
intro 2259
gen 2260
gen 2261
gen 2262
gen 2263
mp 956 2095 2264
intro 2265
= 364 193
imp 2267 89
all 2268
= 216 364
imp 2270 89
all 2271
imp 2272 89
spec 337 127 1098
= 216 283
imp 2275 89
all 2276
imp 2277 89
= 216 561
imp 2279 89
all 2280
imp 2281 89
= 562 5
imp 2283 89
all 2284
imp 2285 89
imp 2286 229
imp 2282 2287
spec 1728 168 1729
spec 2288 127 2289
spec 1732 17 1733
mp 2038 2291 2040
mp 2278 2290 2292
intro 1942
intro 2294
mp 894 1098 2295
intro 2296
dne 2297
mp 889 2293 2298
mp 2273 2274 2299
= 127 17
imp 906 89
imp 2301 2302
imp 2303 89
= 562 6
imp 2305 89
all 2306
imp 2307 89
* 193 127
+ 2309 112
= 2310 512
imp 2311 89
imp 2308 2312
imp 2313 89
* 193 17
+ 2315 5
= 2316 512
imp 2317 89
imp 173 2318
imp 2319 89
= 113 364
imp 2321 89
all 2322
imp 2323 89
+ 364 1
= 2325 112
imp 2326 89
all 2327
imp 2328 89
+ 512 1
= 2330 5
imp 2331 89
all 2332
imp 2333 89
= 8 512
imp 2335 89
all 2336
imp 2337 89
imp 2338 1859
imp 2334 2339
spec 214 127 1098
spec 2340 17 2341
= 665 168
imp 2343 89
all 2344
imp 2345 89
* 6 112
+ 2347 17
= 2348 519
+ 58 127
= 2350 519
imp 2351 363
imp 2349 2352
imp 2346 2353
= 562 283
imp 2355 89
all 2356
imp 2357 89
* 168 5
+ 2359 112
= 2360 690
* 168 1
+ 2362 364
= 2363 690
imp 2364 204
imp 2361 2365
imp 2358 2366
all 2367
= 1810 561
imp 2369 89
all 2370
imp 2371 89
* 283 5
+ 2373 127
= 2374 723
= 587 723
imp 2376 204
imp 2375 2377
imp 2372 2378
all 2379
all 2380
= 569 807
= 572 807
imp 2383 204
imp 2382 2384
imp 567 2385
all 2386
all 2387
all 2388
= 569 784
= 572 784
imp 2391 204
imp 2390 2392
imp 567 2393
all 2394
all 2395
all 2396
all 2397
spec 581 512 1098
spec 2398 1 2399
spec 2389 5 2400
spec 2381 112 2401
spec 2368 17 2402
spec 2354 127 2403
mp 173 2404 1098
mp 2317 2405 1098
mp 2311 2406 1098
mp 2329 2342 2407
= 1810 168
imp 2409 89
all 2410
imp 2411 89
* 6 364
+ 2413 127
= 2414 519
+ 58 17
= 2416 519
imp 2417 2338
imp 2415 2418
imp 2412 2419
= 1838 283
imp 2421 89
all 2422
imp 2423 89
+ 2359 364
= 2425 690
+ 2362 112
= 2427 690
imp 2428 204
imp 2426 2429
imp 2424 2430
all 2431
s 519
+ 2433 1
= 2434 561
imp 2435 89
all 2436
imp 2437 89
+ 2373 512
= 2439 723
imp 2440 2377
imp 2438 2441
all 2442
all 2443
spec 2389 112 2400
spec 2444 5 2445
spec 2432 127 2446
spec 2420 17 2447
mp 2308 2448 1098
mp 2311 2449 1098
mp 2317 2450 1098
mp 2324 2408 2451
mp 2301 1098 2452
+ 2309 5
= 2310 2454
+ 1 127
= 2456 42
imp 2457 2301
+ 1 364
= 2459 13
imp 2460 2158
all 2461
spec 46 112 1098
spec 2462 5 2463
spec 2458 2309 2464
= 2414 1
= 519 1
= 2348 2416
= 1 364
refl 127
law 2470
subst 2469 127 17 2452 2471
refl 2316
law 2473
subst 2468 17 127 2472 2474
= 1 2348
subst 2476 2316 512 1098 2474
subst 2467 2316 2454 2475 2477
subst 2466 512 2454 2478 1098
mp 2455 2465 2479
mp 906 2453 2480
intro 2481
intro 2482
mp 2317 1098 1098
intro 2484
intro 2485
mp 2319 1098 2486
intro 2487
dne 2488
mp 2317 2483 2489
intro 2490
mp 173 1098 1098
intro 2492
intro 2493
mp 2319 1098 2494
intro 2495
dne 2496
mp 173 2491 2497
intro 2498
= 665 5
imp 2500 89
all 2501
imp 2502 89
+ 1550 17
= 2504 519
imp 2505 89
imp 2503 2506
imp 2507 89
subst 2508 364 193 1098 1098
mp 2320 2499 2509
intro 2510
mp 2311 1098 1098
intro 2512
intro 2513
mp 2313 1098 2514
intro 2515
dne 2516
mp 2311 2511 2517
intro 2518
mp 2308 1098 1098
intro 2520
intro 2521
mp 2313 1098 2522
intro 2523
dne 2524
mp 2308 2519 2525
intro 2526
= 1810 5
imp 2528 89
all 2529
imp 2530 89
* 1 364
+ 2532 127
= 2533 519
imp 2534 89
imp 2531 2535
imp 2536 89
subst 2537 364 193 1098 1098
mp 2314 2527 2538
mp 2304 1098 2539
intro 2540
gen 2541
mp 2269 2300 2542
intro 2543
dne 2544
intro 2545
intro 2546
gen 2547
gen 2548
gen 2549
gen 2550
gen 2551
gen 2552
mp 918 2266 2553
intro 2554
= 5 2532
imp 816 2556
imp 800 2557
all 2558
all 2559
imp 2338 2560
all 2561
* 1837 723
s 2563
= 665 2564
imp 2565 89
all 2566
imp 2567 89
* 1 2564
+ 2569 112
= 807 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2568 2575
imp 2576 89
* 1837 519
s 2578
= 7 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 5
= 690 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
= 17 1550
imp 2592 2593
imp 2577 2594
* 2433 807
s 2596
= 169 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 17
= 784 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
* 2433 690
s 2611
= 7 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 5
= 723 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
* 1 127
= 5 2626
imp 2625 2627
imp 2610 2628
all 2629
= 2325 364
imp 2631 89
all 2632
imp 2633 89
spec 2561 127 1098
spec 92 127 1098
mp 2634 2635 2636
spec 2630 5 2637
spec 2595 1 2638
mp 764 2639 1098
mp 779 2640 1098
intro 2641
s 283
* 2643 784
s 2644
= 169 2645
imp 2646 89
all 2647
imp 2648 89
* 1 2645
+ 2650 17
= 791 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2649 2656
imp 2657 89
* 2643 723
s 2659
= 7 2660
imp 2661 89
all 2662
imp 2663 89
* 1 2660
+ 2665 5
= 807 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2664 2671
imp 2672 89
imp 2673 2556
imp 2658 2674
all 2675
all 2676
imp 1824 2677
imp 2561 2678
all 2679
= 2 364
imp 2681 89
all 2682
imp 2683 89
* 51 807
s 2685
= 169 2686
imp 2687 89
all 2688
imp 2689 89
* 1 2686
+ 2691 17
= 784 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2690 2697
imp 2698 89
= 7 718
imp 2700 89
all 2701
imp 2702 89
+ 724 5
= 723 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 2703 2709
imp 2710 89
imp 2711 2627
imp 2699 2712
all 2713
all 2714
imp 2684 2715
ind 2561
= 17 2532
= 734 718
imp 2719 89
all 2720
imp 2721 89
+ 724 51
= 723 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2722 2728
imp 2729 89
* 51 723
s 2731
= 734 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 51
= 807 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
= 7 2732
imp 2746 89
all 2747
imp 2748 89
+ 2737 5
= 807 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
= 51 1
imp 2757 2758
imp 2745 2759
= 7 2686
imp 2761 89
all 2762
imp 2763 89
+ 2691 5
= 784 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2764 2770
imp 2771 89
imp 2772 104
imp 2699 2773
all 2774
= 7 786
imp 2776 89
all 2777
imp 2778 89
+ 792 5
= 791 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 2787 104
imp 800 2788
all 2789
all 2790
= 829 462
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 460 2796
imp 2797 89
= 829 617
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 616 2803
imp 2804 89
imp 2805 104
imp 2798 2806
all 2807
all 2808
all 2809
spec 630 690 1098
spec 2810 519 2811
spec 2791 0 2812
spec 2775 51 2813
spec 2760 1 2814
mp 2730 2815 1098
mp 2711 2816 1098
* 51 364
= 1 2818
= 1810 2686
imp 2820 89
all 2821
imp 2822 89
+ 2691 364
= 784 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2823 2829
imp 2830 89
* 51 784
s 2832
= 1838 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 512
= 791 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
= 7 2833
imp 2847 89
all 2848
imp 2849 89
+ 2838 5
= 791 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 2858 1859
imp 2846 2859
* 51 791
s 2861
= 169 2862
imp 2863 89
all 2864
imp 2865 89
* 1 2862
+ 2867 17
= 829 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2866 2873
imp 2874 89
= 7 2862
imp 2876 89
all 2877
imp 2878 89
+ 2867 5
= 829 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2879 2885
imp 2886 89
imp 2887 104
imp 2875 2888
all 2889
* 283 829
s 2891
= 169 2892
imp 2893 89
all 2894
imp 2895 89
v n14
* 1 2892
+ 2898 17
= 2897 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2896 2904
imp 2905 89
= 7 2892
imp 2907 89
all 2908
imp 2909 89
+ 2898 5
= 2897 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2910 2916
imp 2917 89
imp 2918 104
imp 2906 2919
all 2920
all 2921
v n15
= 2923 462
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 460 2928
imp 2929 89
= 2923 617
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 616 2935
imp 2936 89
imp 2937 104
imp 2930 2938
all 2939
all 2940
all 2941
spec 630 807 1098
spec 2942 723 2943
spec 2922 0 2944
spec 2890 127 2945
spec 2860 5 2946
mp 2831 2947 1098
mp 2699 2948 1098
* 51 127
spec 56 127 1098
refl 2950
law 2952
subst 2819 2950 127 2951 2953
subst 2819 127 5 2949 2954
subst 2718 51 1 2817 2955
intro 2956
intro 2957
gen 2958
gen 2959
intro 2960
mp 2716 2717 2961
* 561 791
s 2963
= 7 2964
imp 2965 89
all 2966
imp 2967 89
* 1 2964
+ 2969 5
= 829 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2968 2975
imp 2976 89
imp 2977 89
all 2978
* 168 829
s 2980
= 7 2981
imp 2982 89
all 2983
imp 2984 89
* 1 2981
+ 2986 5
= 2897 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2985 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
= 2923 318
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 307 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
all 3007
spec 335 784 1098
spec 3008 807 3009
spec 2997 17 3010
* 5 512
= 17 3012
* 563 784
s 3014
= 7 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 5
= 791 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
imp 3028 89
all 3029
* 168 791
s 3031
= 7 3032
imp 3033 89
all 3034
imp 3035 89
* 1 3032
+ 3037 5
= 829 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3036 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
= 2897 318
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 307 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
all 3058
spec 335 807 1098
spec 3059 723 3060
spec 3048 112 3061
* 17 519
= 112 3063
* 807 112
* 5 723
+ 3065 3066
s 3067
+ 3068 1
s 1837
* 3070 2897
s 3071
= 3069 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 3067
= 2923 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
* 17 807
+ 3086 5
s 3087
+ 3088 1
* 3070 791
s 3090
= 3089 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 3087
= 829 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
imp 3104 89
imp 3085 3105
imp 3106 89
imp 3107 89
all 3108
* 563 829
s 3110
= 169 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 17
= 2897 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
= 1810 807
imp 3125 89
all 3126
imp 3127 89
= 1838 784
imp 3129 89
all 3130
imp 3131 89
* 1837 2897
s 3133
= 665 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 112
= 2923 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
* 1837 791
s 3148
= 7 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 5
= 829 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
* 784 127
* 5 807
+ 3163 3164
s 3165
+ 3166 1
s 2433
* 3168 2923
s 3169
= 3167 3170
imp 3171 89
all 3172
imp 3173 89
v n16
* 1 3170
+ 3176 3165
= 3175 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3174 3182
imp 3183 89
* 17 784
+ 3185 5
s 3186
+ 3187 1
* 3168 829
s 3189
= 3188 3190
imp 3191 89
all 3192
imp 3193 89
* 1 3190
+ 3195 3186
= 2897 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3194 3201
imp 3202 89
imp 3203 89
imp 3184 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3162 3209
imp 3147 3210
imp 3132 3211
= 2434 791
imp 3213 89
all 3214
imp 3215 89
* 2433 2923
s 3217
= 169 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 17
= 3175 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
* 2433 829
s 3232
= 7 3233
imp 3234 89
all 3235
imp 3236 89
* 1 3233
+ 3238 5
= 2897 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
* 791 112
* 5 784
+ 3247 3248
s 3249
+ 3250 1
s 690
s 3252
* 3253 3175
s 3254
= 3251 3255
imp 3256 89
all 3257
imp 3258 89
v n17
* 1 3255
+ 3261 3249
= 3260 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3259 3267
imp 3268 89
* 17 791
+ 3270 5
s 3271
+ 3272 1
* 3253 2897
s 3274
= 3273 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 3271
= 2923 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3288 89
imp 3269 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3246 3294
imp 3231 3295
imp 3216 3296
all 3297
= 665 829
imp 3299 89
all 3300
imp 3301 89
* 283 3175
s 3303
= 169 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 17
= 3260 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
* 283 2897
s 3318
= 7 3319
imp 3320 89
all 3321
imp 3322 89
* 1 3319
+ 3324 5
= 2923 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3323 3330
imp 3331 89
* 829 112
* 5 791
+ 3333 3334
s 3335
+ 3336 1
* 822 3260
s 3338
= 3337 3339
imp 3340 89
all 3341
imp 3342 89
v n18
* 1 3339
+ 3345 3335
= 3344 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3343 3351
imp 3352 89
* 17 829
+ 3354 5
s 3355
+ 3356 1
* 822 2923
s 3358
= 3357 3359
imp 3360 89
all 3361
imp 3362 89
* 1 3359
+ 3364 3355
= 3175 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3363 3370
imp 3371 89
imp 3372 89
imp 3353 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3332 3378
imp 3317 3379
imp 3302 3380
all 3381
all 3382
spec 3383 127 1098
spec 3298 5 3384
spec 3212 1 3385
mp 3128 3386 1098
mp 3124 3387 1098
mp 3028 3388 1098
* 112 690
= 127 3390
* 1 723
= 364 3392
+ 3066 1
= 562 3091
imp 3395 89
all 3396
imp 3397 89
+ 3096 127
= 829 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3398 3404
imp 3405 89
* 112 784
+ 3407 17
s 3408
+ 3409 1
= 3410 3190
imp 3411 89
all 3412
imp 3413 89
+ 3195 3408
= 2897 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3414 3420
imp 3421 89
= 7 3190
imp 3423 89
all 3424
imp 3425 89
+ 3195 5
= 2897 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3426 3432
imp 3433 89
= 3087 1
imp 3434 3435
imp 3422 3436
= 169 3275
imp 3438 89
all 3439
imp 3440 89
+ 3280 17
= 2923 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
= 7 3275
imp 3450 89
all 3451
imp 3452 89
+ 3280 5
= 2923 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3453 3459
imp 3460 89
imp 3461 104
imp 3449 3462
all 3463
* 283 2923
s 3465
= 169 3466
imp 3467 89
all 3468
imp 3469 89
* 1 3466
+ 3471 17
= 3175 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
= 7 3466
imp 3480 89
all 3481
imp 3482 89
+ 3471 5
= 3175 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3483 3489
imp 3490 89
imp 3491 104
imp 3479 3492
all 3493
all 3494
= 3260 462
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 460 3500
imp 3501 89
= 3260 617
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 616 3507
imp 3508 89
imp 3509 104
imp 3502 3510
all 3511
all 3512
all 3513
spec 630 791 1098
spec 3514 784 3515
spec 3495 563 3516
spec 3464 3394 3517
spec 3437 112 3518
mp 3104 3519 1098
mp 3406 3520 1098
* 3087 723
= 1 3522
* 723 17
* 1 690
+ 3524 3525
= 1810 3072
imp 3527 89
all 3528
imp 3529 89
+ 3077 364
= 2923 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3530 3536
imp 3537 89
+ 3163 3086
s 3539
+ 3540 1
= 3541 3170
imp 3542 89
all 3543
imp 3544 89
+ 3176 3539
= 3175 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3545 3551
imp 3552 89
= 7 3170
imp 3554 89
all 3555
imp 3556 89
+ 3176 5
= 3175 3558
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 3557 3563
imp 3564 89
= 3067 1
imp 3565 3566
imp 3553 3567
= 169 3255
imp 3569 89
all 3570
imp 3571 89
+ 3261 17
= 3260 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3572 3578
imp 3579 89
= 7 3255
imp 3581 89
all 3582
imp 3583 89
+ 3261 5
= 3260 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3584 3590
imp 3591 89
imp 3592 104
imp 3580 3593
all 3594
* 283 3260
s 3596
= 169 3597
imp 3598 89
all 3599
imp 3600 89
* 1 3597
+ 3602 17
= 3344 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3601 3608
imp 3609 89
= 7 3597
imp 3611 89
all 3612
imp 3613 89
+ 3602 5
= 3344 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3614 3620
imp 3621 89
imp 3622 104
imp 3610 3623
all 3624
all 3625
v n19
= 3627 462
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 460 3632
imp 3633 89
= 3627 617
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 616 3639
imp 3640 89
imp 3641 104
imp 3634 3642
all 3643
all 3644
all 3645
spec 630 2897 1098
spec 3646 829 3647
spec 3626 563 3648
spec 3595 3526 3649
spec 3568 127 3650
mp 3085 3651 1098
mp 3538 3652 1098
* 807 1
+ 3654 3066
= 3655 3522
* 5 690
= 169 3149
imp 3658 89
all 3659
imp 3660 89
+ 3154 17
= 829 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3661 3667
imp 3668 89
= 562 3218
imp 3670 89
all 3671
imp 3672 89
+ 3223 127
= 3175 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
= 112 3392
imp 3246 3682
imp 3681 3683
* 3252 3175
s 3685
= 169 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 17
= 3260 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
* 3252 2897
s 3700
= 7 3701
imp 3702 89
all 3703
imp 3704 89
* 1 3701
+ 3706 5
= 2923 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3705 3712
imp 3713 89
* 1 807
= 5 3715
imp 3714 3716
imp 3699 3717
all 3718
= 2330 784
imp 3720 89
all 3721
imp 3722 89
= 2330 1837
imp 3724 89
all 3725
imp 3726 89
+ 519 1
= 3728 2433
imp 3729 89
all 3730
imp 3731 89
= 2434 5
imp 3733 89
all 3734
imp 3735 89
= 3728 5
imp 3737 89
all 3738
imp 3739 89
imp 3736 3740
imp 3732 3741
+ 690 1
= 3743 17
imp 3744 89
all 3745
imp 3746 89
= 3743 5
imp 3748 89
all 3749
imp 3750 89
imp 108 3751
imp 3747 3752
all 3753
spec 125 364 1098
spec 3754 563 3755
spec 3742 807 3756
spec 102 364 1098
mp 3727 3757 3758
mp 3132 3759 1098
mp 3723 1098 3760
spec 3719 17 3761
spec 3684 5 3762
mp 3147 3763 1098
mp 3669 3764 1098
subst 985 17 3657 3765 1747
* 17 723
* 807 3767
+ 3768 3066
= 3769 1
* 690 723
* 5 3771
+ 3525 3772
* 3394 690
= 3522 1
+ 1 3066
* 3776 690
+ 5 3086
* 3778 723
= 3779 1
* 3066 690
+ 3525 3781
* 3086 723
+ 3066 3783
= 3784 3394
= 3783 1
* 723 690
* 5 3787
* 807 723
* 17 3789
= 3790 70
= 3654 3715
spec 66 723 1098
spec 3792 690 3793
refl 3788
law 3795
subst 3791 3787 3771 3794 3796
* 3086 1
* 17 3654
= 3798 3799
* 148 1
* 112 59
= 3801 3802
all 3803
spec 86 5 1098
spec 3804 723 3805
spec 3800 690 3806
subst 3786 3788 3772 3797 3807
refl 3782
law 3809
subst 3785 3781 3772 3808 3810
* 3778 1
+ 59 3798
= 3812 3813
spec 80 1 1098
spec 79 3066 3815
spec 3814 690 3816
subst 3780 3782 3773 3811 3817
= 3522 3392
+ 3086 1
+ 1 3086
= 3820 3821
spec 15 3066 1098
spec 3822 1 3823
refl 3774
law 3825
subst 3819 3394 3776 3824 3826
subst 3775 3777 3773 3818 3827
subst 3523 3774 3773 3828 3826
+ 3772 3525
* 723 807
* 17 3831
+ 3832 1
+ 1 3832
= 3833 3834
spec 15 3772 1098
spec 3835 3525 3836
= 3769 3776
* 723 3657
= 3768 1
* 723 5
* 3841 690
* 807 17
* 3843 723
= 3844 3392
spec 3792 5 3793
refl 3842
law 3847
subst 3845 3841 3066 3846 3848
= 1 3844
* 3843 1
* 807 70
= 3851 3852
* 784 5
* 3854 1
* 784 59
= 3855 3856
all 3857
spec 86 723 1098
spec 3858 5 3859
spec 3853 690 3860
subst 3850 3842 3839 3861 3848
subst 3840 3842 3781 3849 3862
subst 3840 3781 3788 3807 3863
subst 3840 3788 3772 3797 3864
+ 3839 3525
refl 3866
law 3867
subst 3838 3839 3772 3865 3868
subst 3770 3830 3773 3837 3869
subst 3770 3773 3774 3829 3870
subst 3656 3657 17 3766 3871
subst 3523 3526 127 3653 3872
subst 3393 3394 112 3521 3873
intro 3874
mp 3104 1098 1098
intro 3876
intro 3877
mp 3106 1098 3878
intro 3879
dne 3880
mp 3104 3875 3881
intro 3882
mp 3085 1098 1098
intro 3884
intro 3885
mp 3106 1098 3886
intro 3887
dne 3888
mp 3085 3883 3889
intro 3890
mp 3107 3891 1098
mp 3391 1098 3892
intro 3893
gen 3894
mp 3109 3389 3895
intro 3896
dne 3897
mp 3064 1098 3898
intro 3899
gen 3900
mp 3030 3062 3901
intro 3902
dne 3903
mp 3013 1098 3904
intro 3905
gen 3906
mp 2979 3011 3907
intro 3908
dne 3909
intro 3910
intro 3911
gen 3912
gen 3913
intro 3914
intro 3915
gen 3916
mp 2680 2962 3917
mp 2562 2642 3918
intro 3919
intro 3920
intro 3921
intro 3922
intro 3923
gen 3924
gen 3925
gen 3926
gen 3927
gen 3928
gen 3929
gen 3930
gen 3931
gen 3932
mp 885 2555 3933
intro 3934
imp 363 268
imp 229 3936
all 3937
+ 364 17
+ 3939 1
= 3940 5
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 3938 3945
imp 3946 89
imp 3947 89
imp 229 3948
imp 3949 89
imp 3950 89
all 3951
+ 512 112
+ 3953 1
= 3954 5
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 271 3959
imp 3960 89
imp 3961 89
imp 229 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
spec 281 113 1098
spec 3967 5 3968
* 563 5
s 3970
= 562 3971
imp 3972 89
all 3973
imp 3974 89
* 1 3971
+ 3976 127
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3975 3982
imp 3983 89
= 169 519
imp 3985 89
all 3986
imp 3987 89
* 168 690
s 3989
= 7 3990
imp 3991 89
all 3992
imp 3993 89
* 1 3990
+ 3995 5
= 723 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3994 4001
imp 4002 89
imp 4003 325
imp 3988 4004
all 4005
all 4006
imp 4007 89
imp 3984 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 699 650
imp 683 4017
all 4018
all 4019
imp 4020 89
all 4021
= 2325 5
imp 4023 89
all 4024
imp 4025 89
= 8 364
imp 4027 89
all 4028
imp 4029 89
imp 4030 268
imp 229 4031
all 4032
imp 4003 650
imp 3988 4034
all 4035
all 4036
imp 4037 89
all 4038
imp 4039 89
imp 2334 4040
imp 4033 4041
imp 229 4042
* 168 723
s 4044
= 7 4045
imp 4046 89
all 4047
imp 4048 89
* 1 4045
+ 4050 5
= 807 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4049 4056
imp 4057 89
imp 4058 650
imp 511 4059
all 4060
all 4061
imp 4062 89
all 4063
imp 4064 89
imp 3740 4065
imp 271 4066
imp 229 4067
all 4068
= 784 521
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 518 4074
imp 4075 89
imp 4076 650
imp 511 4077
all 4078
all 4079
imp 4080 89
all 4081
imp 4082 89
imp 3751 4083
imp 271 4084
imp 229 4085
all 4086
all 4087
spec 663 127 1098
spec 4088 112 4089
spec 4069 17 4090
spec 4043 1 4091
mp 229 4092 1098
mp 3938 4093 1098
= 2325 3939
imp 4095 89
all 4096
imp 4097 89
= 2330 3953
imp 4099 89
all 4100
imp 4101 89
imp 3958 2334
imp 4102 4103
= 3728 17
imp 4105 89
all 4106
imp 4107 89
imp 108 3740
imp 4108 4109
all 4110
+ 127 5
spec 125 127 1098
spec 4111 4112 4113
spec 4104 1 4114
= 4112 4112
spec 4096 5 1098
refl 4112
law 4118
mp 4116 4117 4119
intro 4120
mp 4098 4115 4121
mp 3944 4122 1098
mp 4026 4094 4123
* 1837 5
s 4125
= 1810 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 364
= 17 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
= 169 690
imp 4140 89
all 4141
imp 4142 89
imp 4058 325
imp 4143 4144
all 4145
all 4146
imp 4147 89
imp 4139 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
* 563 112
s 4157
= 562 4158
imp 4159 89
all 4160
imp 4161 89
* 1 4158
+ 4163 127
= 5 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
= 7 381
imp 4172 89
all 4173
imp 4174 89
* 1 381
+ 4176 5
= 127 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4175 4182
imp 4183 89
= 112 4177
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4175 4189
imp 4190 89
imp 4184 4191
imp 3988 4192
all 4193
all 4194
imp 4195 89
imp 4171 4196
imp 4197 89
imp 4198 89
all 4199
imp 4030 416
imp 229 4201
all 4202
imp 2338 497
imp 229 4204
all 4205
* 1837 127
s 4207
= 169 4208
imp 4209 89
all 4210
imp 4211 89
* 1 4208
+ 4213 17
= 5 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4212 4219
imp 4220 89
= 364 521
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 518 4226
imp 4227 89
imp 4228 535
imp 4143 4229
all 4230
all 4231
imp 4232 89
imp 4221 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 264 4238
imp 4206 4239
imp 493 4240
imp 264 368
imp 229 4242
all 4243
= 169 384
imp 4245 89
all 4246
imp 4247 89
* 1 384
+ 4249 17
= 5 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4248 4255
imp 4256 89
= 512 692
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 689 4262
imp 4263 89
= 112 692
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 689 4269
imp 4270 89
imp 4264 4271
imp 511 4272
all 4273
all 4274
imp 4275 89
imp 4257 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 363 4281
imp 4244 4282
imp 359 4283
all 4284
spec 551 1 1098
spec 550 5 4286
spec 4285 112 4287
spec 4241 17 4288
mp 225 4289 1098
mp 4203 4290 1098
= 3954 17
imp 4292 89
all 4293
imp 4294 89
= 113 3953
imp 4296 89
all 4297
imp 4298 89
+ 519 127
= 128 4300
imp 4301 89
all 4302
imp 4303 89
+ 4300 1
= 4305 5
imp 4306 89
all 4307
imp 4308 89
imp 4309 635
imp 4304 4310
= 2325 17
imp 4312 89
all 4313
imp 4314 89
imp 108 4026
imp 4315 4316
all 4317
spec 125 17 1098
spec 4318 3939 4319
spec 4311 5 4320
+ 17 364
= 4322 3939
spec 4297 364 1098
+ 1 112
= 113 4325
spec 15 17 1098
spec 4326 364 4327
mp 4323 4324 4328
intro 4329
mp 4299 4321 4330
mp 4295 4331 1098
mp 117 4291 4332
* 2433 5
s 4334
= 1838 4335
imp 4336 89
all 4337
imp 4338 89
* 1 4335
+ 4340 512
= 17 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4339 4346
imp 4347 89
= 169 723
imp 4349 89
all 4350
imp 4351 89
* 168 807
s 4353
= 7 4354
imp 4355 89
all 4356
imp 4357 89
* 1 4354
+ 4359 5
= 784 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4358 4365
imp 4366 89
imp 4367 325
imp 4352 4368
all 4369
all 4370
imp 4371 89
imp 4348 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
spec 4378 1 1098
imp 4003 4191
imp 3988 4382
all 4383
all 4384
imp 4385 89
imp 4171 4386
imp 4387 89
spec 4151 17 1098
mp 4171 1098 1098
* 283 512
s 4391
= 7 4392
imp 4393 89
all 4394
imp 4395 89
* 1 4392
+ 4397 5
= 364 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4396 4403
imp 4404 89
= 127 4398
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4396 4410
imp 4411 89
imp 4405 4412
imp 783 4413
= 364 692
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 689 4419
imp 4420 89
imp 4264 4421
imp 4352 4422
all 4423
spec 4424 5 1098
spec 4414 1 4425
mp 3988 4426 1098
imp 816 4405
imp 783 4428
imp 4367 4264
imp 4352 4430
all 4431
spec 4432 5 1098
spec 4429 1 4433
mp 3988 4434 1098
mp 4003 4435 1098
mp 4184 4427 4436
intro 4437
intro 4438
gen 4439
gen 4440
mp 4385 4390 4441
intro 4442
mp 4388 4389 4443
intro 4444
mp 4153 4381 4445
intro 4446
intro 4447
mp 4195 1098 1098
intro 4449
intro 4450
mp 4197 1098 4451
intro 4452
dne 4453
mp 4195 4448 4454
intro 4455
intro 4390
intro 4457
mp 4197 1098 4458
intro 4459
dne 4460
mp 4171 4456 4461
intro 4462
mp 4198 4463 1098
mp 4380 1098 4464
intro 4465
gen 4466
mp 4200 4333 4467
intro 4468
dne 4469
mp 4156 1098 4470
intro 4471
gen 4472
mp 4022 4124 4473
intro 4474
dne 4475
intro 4476
mp 3944 1098 1098
intro 4478
intro 4479
mp 3946 1098 4480
intro 4481
dne 4482
mp 3944 4477 4483
intro 4484
mp 3938 1098 1098
intro 4486
intro 4487
mp 3946 1098 4488
intro 4489
dne 4490
mp 3938 4485 4491
intro 4492
mp 3947 1098 1098
intro 4494
intro 4495
mp 3949 1098 4496
intro 4497
dne 4498
mp 3947 4493 4499
intro 4500
mp 229 1098 1098
intro 4502
intro 4503
mp 3949 1098 4504
intro 4505
dne 4506
mp 229 4501 4507
intro 4508
mp 3950 4509 1098
mp 4016 1098 4510
intro 4511
gen 4512
mp 3952 3969 4513
intro 4514
dne 4515
gen 4516
gen 4517
gen 4518
gen 4519
mp 716 3935 4520
intro 4521
imp 699 4191
imp 1786 4523
all 4524
all 4525
imp 4526 89
all 4527
imp 4528 89
imp 264 4529
all 4530
= 25 17
imp 4532 89
all 4533
imp 4534 89
spec 4530 5 1098
spec 92 5 1098
mp 4535 4536 4537
intro 4538
= 169 561
imp 4540 89
all 4541
imp 4542 89
imp 4543 4523
all 4544
all 4545
imp 4546 89
all 4547
imp 4548 89
imp 423 4549
imp 4530 4550
all 4551
= 2 17
imp 4553 89
all 4554
imp 4555 89
= 169 0
imp 4557 89
all 4558
imp 4559 89
imp 4560 651
all 4561
all 4562
imp 4563 89
all 4564
imp 4565 89
imp 4556 4566
ind 4530
= 512 4177
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4175 4573
imp 4574 89
= 0 318
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 307 4580
imp 4581 89
imp 4575 4582
imp 4560 4583
all 4584
all 4585
spec 4564 0 1098
= 169 17
imp 4588 89
all 4589
imp 4590 89
spec 181 5 1098
= 665 0
imp 4593 89
all 4594
imp 4595 89
imp 97 2503
imp 4596 4597
= 562 17
imp 4599 89
all 4600
imp 4601 89
imp 108 2286
imp 4602 4603
all 4604
spec 125 6 1098
spec 4605 0 4606
spec 4598 5 4607
mp 4560 4608 1098
spec 97 5 1098
mp 4556 4609 4610
mp 4591 4592 4611
intro 4612
dne 4613
intro 4614
intro 4615
gen 4616
gen 4617
mp 4586 4587 4618
intro 4619
intro 4620
mp 4567 4568 4621
mp 264 1098 1098
= 169 563
imp 4624 89
all 4625
imp 4626 89
imp 4003 535
imp 4627 4628
all 4629
all 4630
imp 4631 89
all 4632
imp 4633 89
= 519 4398
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4396 4639
imp 4640 89
imp 4641 89
all 4642
imp 699 89
all 4644
imp 4645 89
= 723 318
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 307 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
all 4656
spec 335 364 1098
spec 4657 127 4658
spec 4646 5 4659
= 169 1837
imp 4661 89
all 4662
imp 4663 89
imp 4058 4271
imp 4664 4665
all 4666
all 4667
imp 4668 89
all 4669
imp 4670 89
* 561 364
s 4672
= 169 4673
imp 4674 89
all 4675
imp 4676 89
* 1 4673
+ 4678 17
= 5 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4677 4684
imp 4685 89
imp 4421 4271
imp 683 4687
all 4688
all 4689
imp 4690 89
imp 4686 4691
imp 4692 89
imp 4693 89
all 4694
= 59 512
imp 4696 89
all 4697
imp 4698 89
imp 4030 4699
imp 229 4700
all 4701
= 169 766
imp 4703 89
all 4704
imp 4705 89
+ 771 17
= 5 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4706 4712
imp 4713 89
= 512 3996
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 3994 4719
imp 4720 89
= 112 3996
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 3994 4726
imp 4727 89
imp 4721 4728
imp 3988 4729
all 4730
all 4731
imp 4732 89
imp 4714 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4030 4738
imp 4702 4739
imp 2273 4740
= 216 512
imp 4742 89
all 4743
imp 4744 89
= 59 519
imp 4746 89
all 4747
imp 4748 89
imp 264 4749
imp 229 4750
all 4751
* 283 519
s 4753
= 169 4754
imp 4755 89
all 4756
imp 4757 89
* 1 4754
+ 4759 17
= 5 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4758 4765
imp 4766 89
= 519 4051
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4049 4772
imp 4773 89
= 112 4051
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4049 4779
imp 4780 89
imp 4774 4781
imp 511 4782
all 4783
all 4784
imp 4785 89
imp 4767 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 2338 4791
imp 4752 4792
imp 4745 4793
all 4794
= 690 521
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 518 4800
imp 4801 89
imp 4802 535
imp 511 4803
all 4804
all 4805
imp 4806 89
imp 507 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 264 4812
imp 500 4813
imp 493 4814
all 4815
all 4816
spec 551 5 1098
spec 4817 112 4818
spec 4795 17 4819
spec 4741 1 4820
mp 359 4821 1098
= 8 519
imp 4823 89
all 4824
imp 4825 89
imp 4826 4699
imp 229 4827
spec 4828 1 1098
mp 229 4829 1098
= 128 512
imp 4831 89
all 4832
imp 4833 89
= 25 364
imp 4835 89
all 4836
imp 4837 89
imp 4026 108
imp 4838 4839
spec 125 1 1098
spec 124 112 4841
spec 4840 364 4842
mp 363 4843 1098
mp 4834 4844 1098
mp 2338 4830 4845
intro 4846
intro 4847
gen 4848
mp 371 4822 4849
= 3728 127
imp 4851 89
all 4852
imp 4853 89
= 25 690
imp 4855 89
all 4856
imp 4857 89
imp 3751 108
imp 4858 4859
spec 124 512 4841
spec 4860 112 4861
* 561 519
s 4863
= 7 4864
imp 4865 89
all 4866
imp 4867 89
* 1 4864
+ 4869 5
= 690 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4868 4875
imp 4876 89
= 8 690
imp 4878 89
all 4879
imp 4880 89
imp 4877 4881
= 8 723
imp 4883 89
all 4884
imp 4885 89
imp 4003 4886
all 4887
= 807 318
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 307 4893
imp 4894 89
= 8 807
imp 4896 89
all 4897
imp 4898 89
imp 4895 4899
all 4900
all 4901
spec 556 512 1098
spec 4902 364 4903
spec 4888 17 4904
spec 4882 1 4905
mp 4641 4906 1098
mp 4826 4862 4907
mp 4854 4908 1098
mp 363 4850 4909
= 169 2433
imp 4911 89
all 4912
imp 4913 89
imp 4367 4728
imp 4914 4915
all 4916
all 4917
imp 4918 89
all 4919
imp 4920 89
spec 4919 1 1098
= 5 364
imp 4923 89
= 665 519
imp 4925 89
all 4926
imp 4927 89
* 283 690
s 4929
= 7 4930
imp 4931 89
all 4932
imp 4933 89
* 1 4930
+ 4935 5
= 512 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4934 4941
imp 4942 89
= 127 4936
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4934 4948
imp 4949 89
imp 4943 4950
imp 4928 4951
= 364 4051
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4049 4957
imp 4958 89
imp 4774 4959
imp 4143 4960
all 4961
spec 4962 5 1098
spec 4952 1 4963
mp 683 4964 1098
* 283 807
s 4966
= 7 4967
imp 4968 89
all 4969
imp 4970 89
* 1 4967
+ 4972 5
= 784 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4971 4978
imp 4979 89
imp 4980 4943
imp 4928 4981
* 168 784
s 4983
= 7 4984
imp 4985 89
all 4986
imp 4987 89
* 1 4984
+ 4989 5
= 791 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4988 4995
imp 4996 89
imp 4997 4774
imp 4143 4998
all 4999
spec 5000 5 1098
spec 4982 1 5001
mp 683 5002 1098
mp 4058 5003 1098
mp 4421 4965 5004
intro 5005
= 25 512
imp 5007 89
all 5008
imp 5009 89
imp 908 2503
imp 121 5011
spec 210 5 1098
spec 5012 364 5013
= 665 6
imp 5015 89
all 5016
imp 5017 89
imp 5018 121
spec 252 5 1098
spec 5019 364 5020
mp 4664 5021 1098
mp 5010 5014 5022
mp 4924 5023 1098
mp 683 5006 5024
mp 4271 1098 5025
intro 5026
* 6 690
s 5028
= 169 5029
imp 5030 89
all 5031
imp 5032 89
* 1 5029
+ 5034 17
= 127 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5033 5040
imp 5041 89
= 1 17
refl 5
law 5044
subst 5043 5 364 1098 5045
= 7 2564
imp 5047 89
all 5048
imp 5049 89
+ 2569 5
= 807 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5050 5056
imp 5057 89
= 127 2618
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 2616 5063
imp 5064 89
= 562 2564
imp 5066 89
all 5067
imp 5068 89
+ 2569 127
= 807 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
= 1810 2597
imp 5078 89
all 5079
imp 5080 89
+ 2602 364
= 784 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5081 5087
imp 5088 89
= 7 2597
imp 5090 89
all 5091
imp 5092 89
+ 2602 5
= 784 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5093 5099
imp 5100 89
imp 5101 1831
imp 5089 5102
* 3252 784
s 5104
= 169 5105
imp 5106 89
all 5107
imp 5108 89
* 1 5105
+ 5110 17
= 791 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5109 5116
imp 5117 89
= 7 5105
imp 5119 89
all 5120
imp 5121 89
+ 5110 5
= 791 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 5122 5128
imp 5129 89
imp 5130 104
imp 5118 5131
all 5132
* 283 791
s 5134
= 169 5135
imp 5136 89
all 5137
imp 5138 89
* 1 5135
+ 5140 17
= 829 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5139 5146
imp 5147 89
= 7 5135
imp 5149 89
all 5150
imp 5151 89
+ 5140 5
= 829 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 5152 5158
imp 5159 89
imp 5160 104
imp 5148 5161
all 5162
all 5163
= 2897 462
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 460 5169
imp 5170 89
= 2897 617
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 616 5176
imp 5177 89
imp 5178 104
imp 5171 5179
all 5180
all 5181
all 5182
spec 630 723 1098
spec 5183 690 5184
spec 5164 364 5185
spec 5133 112 5186
spec 5103 1 5187
mp 5077 5188 1098
mp 5058 5189 1098
subst 5065 112 1 5190 1098
intro 5191
* 6 807
s 5193
= 169 5194
imp 5195 89
all 5196
imp 5197 89
* 1 5194
+ 5199 17
= 784 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5198 5205
imp 5206 89
= 1 512
refl 364
law 5209
subst 5208 364 5 5046 5210
subst 5207 5 364 5211 1098
mp 5058 5192 5212
subst 5042 364 5 5046 5213
mp 4271 1098 5214
intro 5215
mp 4924 5027 5216
intro 5217
dne 5218
intro 5219
intro 5220
gen 5221
gen 5222
mp 4668 4922 5223
intro 5224
intro 5225
mp 4690 1098 1098
intro 5227
intro 5228
mp 4692 1098 5229
intro 5230
dne 5231
mp 4690 5226 5232
intro 5233
mp 4686 1098 1098
intro 5235
intro 5236
mp 4692 1098 5237
intro 5238
dne 5239
mp 4686 5234 5240
intro 5241
mp 4693 5242 1098
mp 4921 1098 5243
intro 5244
gen 5245
mp 4695 4910 5246
intro 5247
dne 5248
mp 4671 1098 5249
intro 5250
gen 5251
mp 4643 4660 5252
intro 5253
dne 5254
mp 4634 1098 5255
intro 5256
gen 5257
mp 4528 4623 5258
intro 5259
dne 5260
intro 5261
= 25 168
imp 5263 89
all 5264
imp 5265 89
imp 186 108
imp 5266 5267
spec 124 193 4841
spec 5268 17 5269
spec 102 1 1098
mp 102 5270 5271
mp 423 5272 1098
mp 264 5262 5273
intro 5274
intro 5275
gen 5276
mp 4552 4622 5277
mp 4531 4539 5278
intro 5279
intro 5280
intro 5281
gen 5282
gen 5283
gen 5284
gen 5285
mp 664 4522 5286
intro 5287
+ 470 5
= 5289 364
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 616 5294
imp 5295 89
+ 470 17
= 5297 364
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 460 5302
imp 5303 89
= 665 4673
imp 5305 89
all 5306
imp 5307 89
* 4673 1
+ 5309 112
= 5310 512
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5308 5315
imp 5316 89
= 7 4673
imp 5318 89
all 5319
imp 5320 89
+ 5309 5
= 5322 512
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5321 5327
imp 5328 89
imp 5329 907
imp 5317 5330
* 766 1
+ 5332 17
= 5333 519
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 4706 5338
imp 5339 89
+ 5332 5
= 5341 519
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 770 5346
imp 5347 89
imp 5348 104
imp 5340 5349
all 5350
= 587 690
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 586 5356
imp 5357 89
= 289 690
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 287 5363
imp 5364 89
imp 5365 104
imp 5358 5366
all 5367
all 5368
spec 606 127 1098
spec 5369 302 5370
spec 5351 5 5371
spec 5331 1 5372
+ 4678 5
= 512 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5321 5379
imp 5380 89
imp 5381 5329
* 514 1
+ 5383 5
= 5384 519
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 518 5389
imp 5390 89
imp 528 5391
all 5392
= 690 318
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 307 5398
imp 5399 89
= 309 690
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 307 5405
imp 5406 89
imp 5400 5407
all 5408
all 5409
spec 611 127 1098
spec 5410 112 5411
spec 5393 17 5412
spec 5382 5 5413
mp 469 5414 1098
mp 5304 5373 5415
spec 5382 1 5413
mp 624 5417 1098
mp 5296 5416 5418
intro 5419
intro 5420
gen 5421
gen 5422
gen 5423
gen 5424
gen 5425
mp 631 5288 5426
intro 5427
mp 307 1098 1098
intro 5429
intro 5430
mp 324 1098 5431
intro 5432
dne 5433
mp 307 1098 5434
mp 322 1098 1098
intro 5436
intro 5437
mp 324 1098 5438
intro 5439
dne 5440
spec 5299 1 1098
* 428 5
+ 5443 17
= 5444 1
subst 2469 127 318 1098 2471
= 5444 42
= 470 461
spec 66 303 1098
spec 5448 1 5449
refl 309
law 5451
subst 5447 308 317 5450 5452
subst 5445 318 127 5446 5453
mp 310 5442 5454
intro 5455
mp 5301 1098 5456
intro 5457
gen 5458
mp 321 5441 5459
intro 5460
dne 5461
mp 313 5435 5462
intro 5463
intro 5464
gen 5465
gen 5466
gen 5467
gen 5468
mp 612 5428 5469
intro 5470
imp 573 89
all 5472
+ 568 17
= 569 5474
= 2456 4325
imp 5476 2143
spec 2462 17 2463
spec 5477 568 5478
* 563 17
+ 5480 127
= 5481 1
= 512 1
* 563 1
+ 5484 112
+ 5480 112
= 5485 5486
imp 264 907
imp 121 5488
spec 214 5 1098
spec 5489 1 5490
= 665 563
imp 5492 89
all 5493
imp 5494 89
= 562 1837
imp 5496 89
all 5497
imp 5498 89
+ 3970 112
= 5500 512
+ 5484 127
= 5502 512
imp 5503 204
imp 5501 5504
imp 5499 5505
= 1810 2433
imp 5507 89
all 5508
imp 5509 89
+ 4125 127
= 5511 519
* 1837 1
+ 5513 364
= 5514 519
imp 5515 204
imp 5512 5516
imp 5510 5517
all 5518
= 1838 3252
imp 5520 89
all 5521
imp 5522 89
+ 4334 364
= 5524 690
* 2433 1
+ 5526 17
= 5527 690
imp 5528 204
imp 5525 5529
imp 5523 5530
all 5531
all 5532
s 723
= 562 5534
imp 5535 89
all 5536
imp 5537 89
* 3252 5
+ 5539 112
= 5540 723
* 3252 1
+ 5542 17
= 5543 723
imp 5544 204
imp 5541 5545
imp 5538 5546
all 5547
all 5548
all 5549
all 2389
spec 581 364 1098
spec 5551 127 5552
spec 5550 17 5553
spec 5533 112 5554
spec 5519 1 5555
spec 5506 5 5556
mp 5495 5557 1098
mp 573 5558 1098
mp 570 5559 1098
mp 108 5491 5560
= 1810 1837
imp 5562 89
all 5563
imp 5564 89
= 5481 512
= 5485 512
imp 5567 264
imp 5566 5568
imp 5565 5569
= 1838 2433
imp 5571 89
all 5572
imp 5573 89
+ 4125 364
= 5575 519
+ 5513 127
= 5577 519
imp 5578 204
imp 5576 5579
imp 5574 5580
all 5581
= 2434 3252
imp 5583 89
all 5584
imp 5585 89
+ 4334 512
= 5587 690
imp 5588 5529
imp 5586 5589
all 5590
all 5591
spec 5550 112 5553
spec 5592 17 5593
spec 5582 5 5594
spec 5570 1 5595
mp 567 5596 1098
mp 570 5597 1098
mp 573 5598 1098
mp 204 5561 5599
subst 5043 5 1 5600 5045
subst 2050 1 5 5601 2059
refl 5474
law 5603
subst 5487 5 1 5602 5604
= 1 5500
refl 572
law 5607
subst 5606 572 364 1098 5608
subst 5483 572 5474 5605 5609
subst 5482 364 5474 5610 1098
mp 5475 5479 5611
mp 1796 1098 5612
intro 5613
gen 5614
mp 5473 1098 5615
intro 5616
dne 5617
mp 37 1098 5618
intro 5619
gen 5620
mp 590 1098 5621
intro 5622
dne 5623
intro 5624
mp 598 1098 1098
intro 5626
intro 5627
mp 600 1098 5628
intro 5629
dne 5630
mp 598 5625 5631
intro 5632
mp 287 1098 1098
intro 5634
intro 5635
mp 600 1098 5636
intro 5637
dne 5638
mp 287 5633 5639
intro 5640
mp 601 5641 1098
intro 5642
mp 591 1098 1098
intro 5644
intro 5645
mp 593 1098 5646
intro 5647
dne 5648
mp 591 5643 5649
intro 5650
mp 586 1098 1098
intro 5652
intro 5653
mp 593 1098 5654
intro 5655
dne 5656
mp 586 5651 5657
intro 5658
mp 594 5659 1098
intro 5660
intro 5661
gen 5662
gen 5663
gen 5664
gen 5665
mp 607 5471 5666
intro 5667
s 5481
+ 5669 1
= 5670 5481
imp 5671 89
all 5672
imp 5673 89
spec 181 569 1098
+ 5500 1
= 5676 5481
imp 5677 89
all 5678
imp 5679 89
= 5670 5500
imp 5681 89
all 5682
imp 5683 89
* 1837 112
+ 5685 364
s 5686
+ 5687 1
* 1837 17
+ 5689 127
= 5688 5690
imp 5691 89
all 5692
imp 5693 89
+ 5690 1
= 5695 5
imp 5696 89
all 5697
imp 5698 89
= 5688 5
imp 5700 89
all 5701
imp 5702 89
imp 5699 5703
imp 5694 5704
* 2433 127
+ 5706 512
s 5707
+ 5708 1
= 5709 17
imp 5710 89
all 5711
imp 5712 89
= 5709 5
imp 5714 89
all 5715
imp 5716 89
imp 108 5717
imp 5713 5718
all 5719
s 569
spec 125 5721 1098
spec 5720 572 5722
spec 5705 569 5723
+ 5480 563
+ 5725 1
= 5726 5500
imp 5727 89
all 5728
imp 5729 89
= 5670 5725
imp 5731 89
all 5732
imp 5733 89
+ 5685 1837
= 5688 5735
imp 5736 89
all 5737
imp 5738 89
+ 5735 1
= 5740 5
imp 5741 89
all 5742
imp 5743 89
imp 5744 5703
imp 5739 5745
+ 568 561
spec 5720 5747 5722
spec 5746 572 5748
+ 5480 561
+ 5750 1
= 5751 5725
imp 5752 89
all 5753
imp 5754 89
= 5670 5750
imp 5756 89
all 5757
imp 5758 89
+ 5685 563
= 5688 5760
imp 5761 89
all 5762
imp 5763 89
+ 5760 1
= 5765 5
imp 5766 89
all 5767
imp 5768 89
imp 5769 5703
imp 5764 5770
+ 568 283
spec 5720 5772 5722
spec 5771 5747 5773
= 5721 5772
= 5669 1
imp 5776 5703
spec 110 5721 1098
spec 5777 5772 5778
= 1 5750
addS 568 112
law 5781
refl 5772
law 5783
subst 5780 5772 5721 5782 5784
mp 5775 5779 5785
mp 5759 5774 5786
+ 5480 1
= 5788 5480
imp 5789 89
all 5790
imp 5791 89
+ 5685 1
= 5793 5685
imp 5794 89
all 5795
imp 5796 89
+ 5685 5
= 5765 5798
imp 5799 89
all 5800
imp 5801 89
imp 2531 5802
imp 5797 5803
+ 5706 1
= 5805 5706
imp 5806 89
all 5807
imp 5808 89
+ 5706 17
+ 5810 1
+ 5706 5
= 5811 5812
imp 5813 89
all 5814
imp 5815 89
imp 108 5816
imp 5809 5817
all 5818
* 3252 364
+ 5820 1
= 5821 112
imp 5822 89
all 5823
imp 5824 89
+ 5820 17
+ 5826 1
= 5827 135
imp 5828 89
all 5829
imp 5830 89
imp 108 5831
imp 5825 5832
all 5833
all 5834
spec 144 568 1098
spec 5835 568 5836
spec 5819 283 5837
spec 5804 561 5838
spec 92 568 1098
mp 5792 5839 5840
mp 567 5841 1098
mp 5755 5787 5842
mp 5734 5749 5843
+ 3970 1
= 5845 5500
imp 5846 89
all 5847
imp 5848 89
= 5726 3970
imp 5850 89
all 5851
imp 5852 89
= 5740 5689
imp 5854 89
all 5855
imp 5856 89
+ 5689 1
= 5858 5
imp 5859 89
all 5860
imp 5861 89
imp 5862 5744
imp 5857 5863
+ 5706 2433
+ 5865 1
= 5866 17
imp 5867 89
all 5868
imp 5869 89
= 5866 5
imp 5871 89
all 5872
imp 5873 89
imp 108 5874
imp 5870 5875
all 5876
spec 125 5747 1098
spec 5877 571 5878
spec 5864 572 5879
* 563 168
+ 5881 1
= 5882 3970
imp 5883 89
all 5884
imp 5885 89
= 5726 5881
imp 5887 89
all 5888
imp 5889 89
* 1837 283
= 5740 5891
imp 5892 89
all 5893
imp 5894 89
+ 5891 1
= 5896 5
imp 5897 89
all 5898
imp 5899 89
imp 5900 5744
imp 5895 5901
* 561 6
spec 5877 5903 5878
spec 5902 571 5904
= 5747 5903
= 5725 1
imp 5907 5744
spec 110 5747 1098
spec 5908 5903 5909
= 1 5881
mulS 561 5
law 5912
refl 5903
law 5914
subst 5911 5903 5747 5913 5915
mp 5906 5910 5916
mp 5890 5905 5917
= 1810 563
imp 5919 89
all 5920
imp 5921 89
= 1838 1837
imp 5923 89
all 5924
imp 5925 89
= 5896 4125
imp 5927 89
all 5928
imp 5929 89
imp 2503 5930
imp 5926 5931
= 2434 2433
imp 5933 89
all 5934
imp 5935 89
* 2433 17
+ 5937 1
= 5938 4334
imp 5939 89
all 5940
imp 5941 89
imp 108 5942
imp 5936 5943
all 5944
+ 3252 1
= 5946 112
imp 5947 89
all 5948
imp 5949 89
* 3252 17
+ 5951 1
= 5952 148
imp 5953 89
all 5954
imp 5955 89
imp 108 5956
imp 5950 5957
all 5958
all 5959
spec 157 561 1098
spec 5960 561 5961
spec 5945 6 5962
spec 5932 1 5963
spec 92 561 1098
mp 5922 5964 5965
mp 186 5966 1098
mp 5886 5918 5967
mp 5853 5880 5968
= 572 572
spec 5847 17 1098
mp 5970 5971 5608
intro 5972
mp 5849 5969 5973
mp 5730 5844 5974
mp 5684 5724 5975
= 572 569
= 5500 1
imp 5978 5699
spec 110 572 1098
spec 5979 569 5980
= 1 5481
refl 569
law 5983
subst 5982 569 364 1098 5984
subst 5978 364 569 5985 1098
mp 5977 5981 5986
mp 5680 5976 5987
mp 5674 5675 5988
intro 5989
imp 204 89
spec 559 1 1098
spec 558 5 5992
mp 5991 5993 1098
mp 186 5990 5994
intro 5995
dne 5996
intro 5997
intro 5998
intro 5999
gen 6000
gen 6001
gen 6002
gen 6003
gen 6004
gen 6005
mp 582 5668 6006
intro 6007
imp 2050 89
spec 210 1 1098
spec 209 5 6010
imp 272 264
spec 206 5 1098
spec 6012 1 6013
mp 200 6014 1098
mp 204 6011 6015
imp 907 121
spec 110 5 1098
spec 6017 1 6018
subst 2050 1 5 1098 2059
mp 104 6019 6020
mp 108 1098 6021
intro 6022
mp 6009 6016 6023
intro 6024
gen 6025
gen 6026
mp 560 6008 6027
intro 6028
+ 5 317
= 6030 127
spec 4836 317 1098
* 5 428
+ 17 6033
= 6034 1
= 25 42
spec 15 5 1098
spec 6036 317 6037
subst 6035 318 127 5446 6038
mp 6031 6032 6039
intro 6040
mp 4838 1098 6041
intro 6042
gen 6043
mp 321 5441 6044
intro 6045
dne 6046
intro 6047
gen 6048
gen 6049
gen 6050
gen 6051
mp 557 6029 6052
intro 6053
s 2413
* 6055 1
* 4673 17
s 6057
= 6056 6058
imp 6059 89
all 6060
imp 6061 89
imp 925 6062
all 6063
imp 6064 89
all 6065
imp 204 368
imp 229 6067
all 6068
* 6 512
s 6070
* 6071 1
* 4392 17
s 6073
= 6072 6074
imp 6075 89
all 6076
imp 6077 89
imp 423 6078
all 6079
imp 6080 89
all 6081
imp 6082 89
imp 6069 6083
imp 359 6084
spec 442 17 1098
spec 6085 5 6086
mp 493 6087 1098
mp 500 6088 1098
+ 4678 112
= 5 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 5308 6095
imp 6096 89
imp 699 4271
imp 683 6098
all 6099
all 6100
imp 6101 89
imp 6097 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
s 5443
* 427 364
+ 6109 17
* 6108 6110
+ 364 6111
= 6112 462
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 460 6117
imp 6118 89
* 766 112
s 6120
* 765 519
+ 6122 127
* 6121 6123
+ 519 6124
= 6125 521
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 518 6130
imp 6131 89
imp 528 6132
imp 511 6133
all 6134
all 6135
imp 6136 89
imp 6119 6137
imp 6138 89
s 308
* 302 127
+ 6141 5
* 6140 6142
+ 127 6143
spec 6105 6144 1098
= 25 427
imp 6146 89
all 6147
imp 6148 89
imp 121 5018
spec 175 5 1098
spec 6150 302 6151
= 128 427
imp 6153 89
all 6154
imp 6155 89
= 25 127
imp 6157 89
all 6158
imp 6159 89
imp 4026 121
imp 2324 6161
= 128 17
imp 6163 89
all 6164
imp 6165 89
imp 108 635
imp 6166 6167
all 6168
spec 125 5 1098
spec 6169 112 6170
spec 6162 302 6171
mp 6160 6172 1098
+ 2950 1
= 6174 427
imp 6175 89
all 6176
imp 6177 89
= 128 2950
imp 6179 89
all 6180
imp 6181 89
= 2325 2818
imp 6183 89
all 6184
imp 6185 89
+ 2818 1
= 6187 5
imp 6188 89
all 6189
imp 6190 89
imp 6191 4026
imp 6186 6192
= 2330 17
imp 6194 89
all 6195
imp 6196 89
imp 108 2334
imp 6197 6198
all 6199
spec 125 112 1098
spec 6200 1522 6201
spec 6193 302 6202
= 112 1522
imp 1831 4026
spec 110 112 1098
spec 6205 1522 6206
= 1 2950
spec 56 112 1098
refl 1522
law 6210
subst 6208 1522 112 6209 6211
mp 6204 6207 6212
mp 6182 6203 6213
= 128 127
imp 6215 89
all 6216
imp 6217 89
= 6187 568
imp 6219 89
all 6220
imp 6221 89
imp 4026 6222
imp 2282 6223
= 216 563
imp 6225 89
all 6226
imp 6227 89
+ 1520 1
= 6229 3970
imp 6230 89
all 6231
imp 6232 89
imp 108 6233
imp 6228 6234
all 6235
= 6229 148
imp 6237 89
all 6238
imp 6239 89
imp 108 6240
imp 493 6241
all 6242
all 6243
spec 157 51 1098
spec 6244 168 6245
spec 6236 112 6246
spec 6224 112 6247
spec 220 17 1098
mp 2278 6248 6249
spec 92 112 1098
mp 6218 6250 6251
mp 6178 6214 6252
mp 6156 6173 6253
mp 6149 6152 6254
mp 460 1098 6255
* 1 6142
+ 6257 127
* 6258 303
+ 6259 5
= 6144 6260
spec 6114 6258 1098
s 470
* 6263 6110
+ 364 6264
* 1 6110
+ 6266 364
* 6267 428
+ 6268 17
= 6265 6269
s 5309
* 4672 512
+ 6272 5
* 6271 6273
+ 512 6274
* 1 6273
+ 6276 512
* 6277 4673
+ 6278 5
= 6275 6279
all 6280
s 5332
* 765 17
+ 6283 5
* 6282 6284
+ 17 6285
* 1 6284
+ 6287 17
* 6288 766
+ 6289 5
= 6286 6290
all 6291
all 6292
spec 455 302 1098
spec 6293 127 6294
spec 6281 5 6295
spec 6270 1 6296
mp 6261 6262 6297
intro 6298
mp 6116 6256 6299
intro 6300
mp 6119 1098 6301
= 5383 6124
imp 6303 89
all 6304
imp 6305 89
= 690 4760
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 4758 6311
imp 6312 89
* 4754 1
= 6314 5
imp 6315 89
all 6316
imp 6317 89
+ 690 5
= 6319 4760
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 4758 6324
imp 6325 89
imp 6318 6326
imp 6313 6327
+ 6272 112
* 6058 6329
* 561 690
s 6331
= 169 6332
imp 6333 89
all 6334
imp 6335 89
* 1 6332
+ 6337 17
= 723 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6336 6343
imp 6344 89
* 6332 1
= 6346 5
imp 6347 89
all 6348
imp 6349 89
+ 723 5
= 6351 6338
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6336 6356
imp 6357 89
imp 6350 6358
imp 6345 6359
all 6360
= 169 802
imp 6362 89
all 6363
imp 6364 89
+ 808 17
= 807 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6365 6371
imp 6372 89
* 802 1
= 6374 5
imp 6375 89
all 6376
imp 6377 89
+ 807 5
= 6379 6366
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6365 6384
imp 6385 89
imp 6378 6386
imp 6373 6387
all 6388
all 6389
= 784 462
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 460 6395
imp 6396 89
+ 784 5
= 6398 462
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 460 6403
imp 6404 89
imp 474 6405
imp 6397 6406
all 6407
all 6408
all 6409
spec 488 512 1098
spec 6410 364 6411
spec 6390 5 6412
spec 6361 1 6413
spec 6328 6330 6414
mp 528 6415 1098
= 5383 6121
imp 6417 89
all 6418
imp 6419 89
* 2579 127
s 6421
= 6314 6422
imp 6423 89
all 6424
imp 6425 89
* 6422 5
= 6314 6427
imp 6428 89
all 6429
imp 6430 89
imp 6426 6431
= 6346 17
imp 6433 89
all 6434
imp 6435 89
= 6346 69
imp 6437 89
all 6438
imp 6439 89
imp 6436 6440
all 6441
spec 249 6055 1098
spec 6442 6058 6443
spec 6432 6329 6444
* 6 519
s 6446
* 6447 1
= 6448 6422
imp 6449 89
all 6450
imp 6451 89
imp 1824 6452
spec 6453 5 1098
mp 511 6454 1098
mp 6420 6445 6455
mp 6306 6416 6456
intro 6457
intro 6458
gen 6459
gen 6460
mp 6136 6302 6461
intro 6462
mp 6139 6145 6463
intro 6464
mp 6107 1098 6465
intro 6466
gen 6467
mp 6066 6089 6468
intro 6469
dne 6470
intro 6471
intro 6472
intro 6473
gen 6474
gen 6475
gen 6476
gen 6477
mp 552 6054 6478
intro 6479
mp 460 1098 1098
intro 6481
intro 6482
mp 468 1098 6483
intro 6484
dne 6485
mp 460 1098 6486
mp 466 1098 1098
intro 6488
intro 6489
mp 468 1098 6490
intro 6491
dne 6492
+ 512 17
= 6494 6090
imp 6495 89
all 6496
imp 6497 89
= 5309 17
imp 6499 89
all 6500
+ 519 112
+ 771 127
= 6502 6503
imp 6504 89
all 6505
imp 6506 89
* 8 4673
+ 6508 112
= 6494 6509
spec 6505 8 1098
* 18 766
+ 6512 127
= 4325 6513
* 5 4673
+ 6515 112
= 1 519
refl 512
law 6518
subst 6517 512 6516 1098 6519
* 17 766
+ 6521 127
+ 6522 1
= 6523 6513
* 766 5
= 1 6525
refl 5309
law 6527
subst 6526 5309 17 1098 6528
subst 985 17 5309 6529 1747
+ 6522 6525
= 6531 1
* 127 364
* 1 6533
* 5 6533
* 5 364
+ 6536 112
+ 6535 6537
+ 5 6538
+ 2532 6539
+ 6534 6540
+ 1 6541
= 1 6513
= 6513 1
+ 6535 6536
+ 5 6545
+ 2532 6546
+ 6534 6547
+ 1 6548
+ 6549 112
* 364 512
* 5 6551
* 17 6551
* 17 512
+ 6553 6554
+ 17 6555
+ 3012 6556
+ 6552 6557
+ 5 6558
+ 6559 127
= 6560 1
+ 6548 112
+ 1 6562
+ 6558 127
+ 5 6564
= 6565 8
= 6564 1
+ 6547 112
+ 6534 6568
+ 6557 127
+ 6552 6570
+ 6552 1
= 6571 6572
= 6570 1
+ 6546 112
+ 2532 6575
+ 6556 127
+ 3012 6577
+ 3012 1
= 6578 6579
= 6577 1
+ 6545 112
+ 5 6582
+ 6555 127
+ 17 6584
= 6585 25
+ 6555 1
+ 6554 1
+ 6553 6588
= 6587 6589
* 512 519
* 112 6591
+ 6592 5
+ 6593 1
+ 6592 8
= 6594 6595
all 6596
spec 23 6535 1098
spec 6597 6536 6598
spec 6590 112 6599
refl 6583
law 6601
subst 6586 6582 6538 6600 6602
+ 6556 1
+ 17 6587
= 6604 6605
+ 112 8
= 159 6607
all 6608
spec 23 5 1098
spec 6609 6545 6610
spec 6606 112 6611
subst 6581 6583 6539 6603 6612
refl 6576
law 6614
subst 6580 6575 6539 6613 6615
+ 6557 1
+ 3012 6604
= 6617 6618
+ 3063 5
+ 6620 1
+ 3063 8
= 6621 6622
all 6623
spec 23 2532 1098
spec 6624 6546 6625
spec 6619 112 6626
subst 6574 6576 6540 6616 6627
refl 6569
law 6629
subst 6573 6568 6540 6628 6630
+ 6558 1
+ 6552 6617
= 6632 6633
* 17 6591
+ 6635 5
+ 6636 1
+ 6635 8
= 6637 6638
all 6639
spec 23 6534 1098
spec 6640 6547 6641
spec 6634 112 6642
subst 6567 6569 6541 6631 6643
refl 6563
law 6645
subst 6566 6562 6541 6644 6646
+ 6559 1
+ 5 6632
= 6648 6649
spec 23 1 1098
spec 22 6548 6651
spec 6650 112 6652
subst 6561 6563 6542 6647 6653
= 6513 2456
= 6512 1
+ 6533 364
+ 51 6657
* 13 6658
+ 5 17
+ 6551 512
+ 51 6661
* 6660 6662
= 6663 1
+ 6534 2532
+ 1 6665
+ 6666 6546
+ 6552 3012
+ 5 6668
+ 6669 6556
= 6670 1
+ 6665 6546
+ 1 6672
+ 6668 6556
+ 5 6674
= 6675 8
+ 6668 1
+ 6552 6579
= 6677 6678
spec 6640 2532 6641
spec 6679 6546 6680
refl 6673
law 6682
subst 6676 6672 6548 6681 6683
+ 6669 1
+ 5 6677
= 6685 6686
spec 22 6665 6651
spec 6687 6546 6688
subst 6671 6673 6549 6684 6689
* 1 6658
* 5 6658
+ 6691 6692
* 5 6662
* 17 6662
+ 6694 6695
= 6696 1
+ 6666 6692
+ 6669 6695
= 6699 6685
= 6695 1
* 5 51
* 5 6657
+ 6702 6703
* 17 51
* 17 6661
+ 6705 6706
= 6707 1
+ 5 6703
+ 17 6706
= 6710 25
+ 6551 1
* 17 6712
+ 6553 70
= 6713 6714
* 112 8
+ 148 238
= 6716 6717
all 6718
spec 74 5 1098
spec 6719 6533 6720
spec 6715 364 6721
refl 6709
law 6723
subst 6711 6703 6545 6722 6724
+ 1 6706
= 6707 6726
spec 53 5 1098
refl 6704
law 6729
subst 6727 6702 5 6728 6730
subst 6708 6709 6546 6725 6731
* 17 216
+ 6705 70
= 6733 6734
spec 6719 51 6720
spec 6735 6657 6736
subst 6701 6704 6546 6732 6737
refl 6698
law 6739
subst 6700 6692 6546 6738 6740
+ 1 6695
= 6696 6742
= 6694 1
* 1 6657
+ 52 6745
* 5 6661
+ 6702 6747
= 6748 1
+ 1 6745
+ 5 6747
= 6751 8
* 5 6712
+ 6552 59
= 6753 6754
spec 74 1 1098
spec 73 6533 6756
spec 6755 364 6757
refl 6750
law 6759
subst 6752 6745 6665 6758 6760
+ 1 6747
= 6748 6762
spec 53 1 1098
refl 6746
law 6765
subst 6763 52 1 6764 6766
subst 6749 6750 6666 6761 6767
* 5 216
+ 6702 59
= 6769 6770
spec 73 51 6756
spec 6771 6657 6772
subst 6744 6746 6666 6768 6773
refl 6693
law 6775
subst 6743 6691 6666 6774 6776
subst 6697 6698 6667 6741 6777
* 6660 1
+ 59 70
= 6779 6780
spec 79 5 3815
spec 6781 6658 6782
subst 6664 6693 6667 6778 6783
subst 6664 6667 6549 6690 6784
* 13 4673
* 6660 766
= 6787 6779
= 766 1
+ 6657 51
+ 6661 51
= 6791 1
+ 51 364
+ 6533 6793
+ 6551 216
+ 51 6712
= 6795 6796
+ 6591 8
+ 6591 1
+ 5 6799
= 6798 6800
all 6801
spec 34 6533 1098
spec 6802 51 6803
spec 6797 364 6804
+ 364 51
+ 6533 6806
+ 512 51
+ 6551 6808
= 6809 6712
+ 1 512
= 2330 6811
spec 15 364 1098
spec 6812 51 6813
refl 6807
law 6815
subst 6810 6806 6793 6814 6816
+ 6661 1
+ 6551 2330
= 6818 6819
+ 6591 5
+ 6821 1
= 6822 6798
all 6823
spec 23 6533 1098
spec 6824 364 6825
spec 6820 51 6826
subst 6792 6807 6794 6817 6827
subst 6792 6794 6658 6805 6828
s 6657
= 1 6791
+ 6657 0
s 6832
+ 6661 0
s 6834
= 6835 193
add0 6657
law 6837
refl 6833
law 6839
subst 6836 6832 6657 6838 6840
addS 6657 0
law 6842
subst 6792 6833 6830 6841 6843
refl 6790
law 6845
subst 6831 6790 6830 6844 6846
= 766 193
= 765 1
+ 51 127
* 6850 364
* 6793 512
= 6852 1
+ 364 6533
spec 6812 6533 6813
+ 2818 6533
+ 735 6551
+ 1 6551
= 6857 6858
spec 56 364 1098
refl 6856
law 6861
subst 6859 2818 364 6860 6862
* 6793 1
* 364 1
+ 55 6865
= 6864 6866
spec 1545 127 1546
spec 6867 364 6868
subst 6853 6856 6854 6863 6869
subst 6853 6854 6657 6855 6870
* 1 512
= 765 6872
= 563 1
+ 127 51
= 2325 2459
spec 15 127 1098
spec 6876 51 6877
= 1 6806
= 6806 1
+ 127 0
s 6881
+ 364 0
s 6883
= 6884 193
add0 127
law 6886
refl 6882
law 6888
subst 6885 6881 127 6887 6889
addS 127 0
law 6891
subst 6880 6882 561 6890 6892
refl 6875
law 6894
subst 6879 6875 561 6893 6895
subst 6874 6875 6850 6878 6896
refl 4672
law 6898
subst 6873 561 6850 6897 6899
subst 6849 6851 6657 6871 6900
refl 4673
law 6902
subst 6848 4672 6657 6901 6903
subst 6789 6830 6790 6847 6904
subst 6789 6790 6658 6829 6905
refl 6786
law 6907
subst 6788 4673 6658 6906 6908
= 6512 771
spec 6036 1 6037
refl 6508
law 6912
subst 6910 8 13 6911 6913
subst 6656 6786 6659 6909 6914
subst 6656 6659 6549 6785 6915
refl 6509
law 6917
subst 6655 6508 6549 6916 6918
subst 6544 6550 6542 6654 6919
subst 6543 6509 6542 6920 6918
+ 6539 6666
+ 6554 127
+ 6553 6923
+ 17 6924
+ 6925 6669
= 6926 1
+ 2532 6538
+ 6534 6928
+ 1 6929
+ 5 6930
+ 3012 6924
+ 6552 6932
+ 5 6933
+ 17 6934
= 6935 1
+ 5 6929
+ 1 6937
+ 17 6933
+ 5 6939
= 6940 8
= 6939 1
+ 5 6928
+ 6534 6943
+ 17 6932
+ 6552 6945
= 6946 6572
+ 17 6579
+ 3012 25
= 6948 6949
+ 5 113
= 6607 6951
all 6952
spec 34 5 1098
spec 6953 2532 6954
spec 6950 6538 6955
refl 6944
law 6957
subst 6947 6943 6540 6956 6958
+ 17 6572
+ 6552 25
= 6960 6961
spec 6953 6534 6954
spec 6962 6928 6963
subst 6942 6944 6541 6959 6964
refl 6938
law 6966
subst 6941 6937 6541 6965 6967
spec 6953 1 6954
spec 32 6929 6969
subst 6936 6938 6542 6968 6970
+ 6538 6666
+ 5 6972
+ 6924 6669
+ 17 6974
= 6975 25
= 6974 1
+ 2532 6537
+ 6534 6978
+ 1 6979
+ 6535 6980
+ 3012 6923
+ 6552 6982
+ 5 6983
+ 6553 6984
= 6985 1
+ 6535 6979
+ 1 6987
+ 6553 6983
+ 5 6989
= 6990 8
= 6989 1
+ 6535 6978
+ 6534 6993
+ 6553 6982
+ 6552 6995
= 6996 6572
+ 6553 6579
+ 6553 1
+ 3012 6999
= 6998 7000
+ 6592 1
+ 5 7002
= 6595 7003
all 7004
spec 34 6535 1098
spec 7005 2532 7006
spec 7001 6537 7007
refl 6994
law 7009
subst 6997 6993 6928 7008 7010
+ 6553 6572
+ 6552 6999
= 7012 7013
spec 7005 6534 7006
spec 7014 6978 7015
subst 6992 6994 6929 7011 7016
refl 6988
law 7018
subst 6991 6987 6929 7017 7019
+ 6553 8
+ 5 6999
= 7021 7022
spec 7005 1 7006
spec 7023 6979 7024
subst 6986 6988 6930 7020 7025
+ 6537 6666
+ 6535 7027
+ 6923 6669
+ 6553 7029
= 7030 6999
= 7029 1
+ 2532 112
+ 6534 7033
+ 1 7034
+ 6536 7035
+ 3012 127
+ 6552 7037
+ 5 7038
+ 6554 7039
= 7040 1
+ 6536 7034
+ 1 7042
+ 6554 7038
+ 5 7044
= 7045 8
= 7044 1
+ 6536 7033
+ 6534 7048
+ 6554 7037
+ 6552 7050
= 7051 6572
+ 6554 6579
+ 3012 6588
= 7053 7054
* 112 519
+ 7056 8
+ 7056 1
+ 5 7058
= 7057 7059
all 7060
spec 34 6536 1098
spec 7061 2532 7062
spec 7055 112 7063
refl 7049
law 7065
subst 7052 7048 6978 7064 7066
+ 6554 6572
+ 6552 6588
= 7068 7069
spec 7061 6534 7062
spec 7070 7033 7071
subst 7047 7049 6979 7067 7072
refl 7043
law 7074
subst 7046 7042 6979 7073 7075
+ 6554 8
+ 5 6588
= 7077 7078
spec 7061 1 7062
spec 7079 7034 7080
subst 7041 7043 6980 7076 7081
+ 112 6666
+ 6536 7083
+ 127 6669
+ 6554 7085
= 7086 6588
= 7085 1
+ 112 6665
+ 1 7089
+ 127 6668
+ 5 7091
= 7092 8
= 7091 1
+ 112 2532
+ 6534 7095
+ 127 3012
+ 6552 7097
= 7098 6572
= 128 2456
spec 15 112 1098
spec 7100 2532 7101
refl 7096
law 7103
subst 7099 7095 7033 7102 7104
+ 127 6572
+ 6552 128
= 7106 7107
+ 364 8
+ 5 2325
= 7109 7110
all 7111
spec 34 112 1098
spec 7112 6534 7113
spec 7108 2532 7114
subst 7094 7096 7034 7105 7115
refl 7090
law 7117
subst 7093 7089 7034 7116 7118
+ 127 8
+ 5 128
= 7120 7121
spec 7112 1 7113
spec 7122 6665 7123
subst 7088 7090 7035 7119 7124
refl 7084
law 7126
subst 7087 7083 7035 7125 7127
+ 6923 1
+ 6554 128
= 7129 7130
+ 7056 5
+ 7132 1
= 7133 7057
all 7134
spec 23 6536 1098
spec 7135 112 7136
spec 7131 6666 7137
subst 7032 7084 7036 7128 7138
subst 7032 7036 6980 7082 7139
refl 7028
law 7141
subst 7031 7027 6980 7140 7142
+ 6924 1
+ 6553 7129
= 7144 7145
spec 6597 6537 6598
spec 7146 6666 7147
subst 6977 7028 6981 7143 7148
subst 6977 6981 6930 7026 7149
refl 6973
law 7151
subst 6976 6972 6930 7150 7152
+ 6925 1
+ 17 7144
= 7154 7155
spec 6609 6538 6610
spec 7156 6666 7157
subst 6927 6973 6931 7153 7158
subst 6927 6931 6542 6971 7159
+ 6539 5309
+ 6925 6525
= 7162 7154
= 6525 1
* 6658 1
* 6662 5
= 7166 1
* 6657 1
+ 55 7168
* 51 5
* 6661 5
+ 7170 7171
= 7172 1
+ 1 7168
+ 5 7171
= 7175 8
= 7171 1
* 6533 1
+ 7178 6865
* 6551 5
+ 7180 1853
= 7181 1
+ 6534 6865
+ 6552 1853
= 7184 6572
* 512 1
= 7186 6872
spec 66 364 1098
spec 7187 1 7188
refl 7183
law 7190
subst 7185 6865 2532 7189 7191
+ 1 1853
= 7181 7193
= 7180 1
* 127 2532
* 364 3012
= 7197 1
* 2626 364
* 6536 1
* 5 6865
= 7200 7201
spec 86 1 1098
spec 85 127 7203
spec 7202 364 7204
* 1787 364
* 1825 512
= 7207 6872
= 6865 2532
spec 66 127 1098
spec 7209 1 7210
refl 7206
law 7212
subst 7208 1787 2626 7211 7213
= 1 7207
* 1825 1
* 364 59
= 7216 7217
* 1853 1
* 512 59
= 7219 7220
all 7221
spec 86 127 1098
spec 7222 1 7223
spec 7218 364 7224
subst 7215 7206 7196 7225 7213
subst 7198 7206 7199 7214 7226
subst 7198 7199 6534 7205 7227
* 127 6865
* 364 1853
= 7230 6865
refl 7229
law 7232
subst 7231 6865 2532 7189 7233
* 6551 1
* 364 7186
= 7235 7236
spec 7222 364 7223
spec 7237 1 7238
subst 7195 7229 7196 7234 7239
subst 7195 7196 6534 7228 7240
refl 7179
law 7242
subst 7194 7178 6534 7241 7243
subst 7182 7183 6665 7192 7244
* 6661 1
+ 7235 7186
= 7246 7247
* 6821 1
* 6591 1
+ 7250 59
= 7249 7251
all 7252
spec 80 6533 1098
spec 7253 364 7254
spec 7248 1 7255
subst 7177 7179 6665 7245 7256
refl 7174
law 7258
subst 7176 7168 6665 7257 7259
+ 1 7171
= 7172 7261
spec 56 1 1098
refl 7169
law 7264
subst 7262 55 1 7263 7265
subst 7173 7174 6666 7260 7266
* 6662 1
+ 55 7246
= 7268 7269
spec 1545 6657 1546
spec 7270 1 7271
subst 7167 7169 6666 7267 7272
= 6525 64
subst 7274 4673 6658 6906 6528
subst 7164 7165 6666 7273 7275
refl 7161
law 7277
subst 7163 5309 6666 7276 7278
+ 1 6525
= 6531 7280
= 6522 1
= 6522 2456
= 6521 1
= 6521 70
refl 6515
law 7286
subst 7285 4673 6658 6906 7287
subst 7284 6692 6546 6738 7288
refl 6516
law 7290
subst 7283 6515 6546 7289 7291
subst 7282 6575 6539 6613 7292
+ 6516 5309
refl 7294
law 7295
subst 7281 6516 6539 7293 7296
subst 6532 7161 6922 7279 7297
subst 6532 6922 6542 7160 7298
subst 6532 6542 6509 6921 7299
subst 6524 5309 17 6530 7300
subst 6514 6516 512 6520 7301
mp 6510 6511 7302
intro 7303
mp 6507 1098 7304
intro 7305
gen 7306
mp 6501 1098 7307
intro 7308
dne 7309
mp 6498 1098 7310
intro 7311
gen 7312
mp 465 6493 7313
intro 7314
dne 7315
mp 479 6487 7316
intro 7317
intro 7318
intro 7319
gen 7320
gen 7321
gen 7322
gen 7323
gen 7324
mp 489 6480 7325
intro 7326
* 666 891
+ 112 7328
= 7329 1
* 5 112
* 1 7331
* 17 112
* 1 7333
* 112 112
* 17 7335
* 1 7336
+ 17 7333
+ 5 7338
+ 7337 7339
+ 7334 7340
+ 7332 7341
+ 64 7342
* 5 891
+ 7344 112
* 7345 561
+ 7346 17
= 1 7347
= 7347 1
+ 7337 7338
+ 7334 7350
+ 7332 7351
+ 64 7352
+ 7353 5
* 5 17
* 17 127
* 5 7356
* 112 127
* 5 7358
* 127 127
* 112 7360
* 5 7361
+ 112 7358
+ 7362 7363
+ 7359 7364
+ 7357 7365
+ 7355 7366
+ 7367 17
= 7368 1
+ 7352 5
+ 64 7370
+ 7366 17
+ 7355 7372
+ 7355 1
= 7373 7374
= 7372 1
+ 7351 5
+ 7332 7377
+ 7365 17
+ 7357 7379
+ 7357 1
= 7380 7381
= 7379 1
+ 7350 5
+ 7334 7384
+ 7364 17
+ 7359 7386
+ 7359 1
= 7387 7388
= 7386 1
+ 7338 5
+ 7337 7391
+ 7363 17
+ 7362 7393
+ 7362 1
= 7394 7395
= 7393 1
+ 5 7333
+ 17 7398
+ 112 25
+ 17 113
= 7400 7401
all 7122
spec 34 17 1098
spec 7403 5 7404
spec 7402 7333 7405
+ 7333 5
+ 17 7407
+ 7358 17
+ 112 7409
= 7410 113
+ 7358 1
+ 1 7358
= 7412 7413
spec 15 7333 1098
spec 7414 5 7415
refl 7408
law 7417
subst 7411 7407 7398 7416 7418
+ 7363 1
+ 112 7412
= 7420 7421
+ 4112 1
= 7423 7120
all 7424
spec 23 17 1098
spec 7425 7333 7426
spec 7422 5 7427
subst 7397 7408 7399 7419 7428
subst 7397 7399 7339 7406 7429
refl 7392
law 7431
subst 7396 7391 7339 7430 7432
+ 7364 1
+ 7362 7420
= 7434 7435
* 364 364
* 127 7437
* 17 7438
+ 7439 5
+ 7440 1
+ 7439 8
= 7441 7442
all 7443
spec 23 7337 1098
spec 7444 7338 7445
spec 7436 5 7446
subst 7390 7392 7340 7433 7447
refl 7385
law 7449
subst 7389 7384 7340 7448 7450
+ 7365 1
+ 7359 7434
= 7452 7453
* 17 6533
+ 7455 5
+ 7456 1
+ 7455 8
= 7457 7458
all 7459
spec 23 7334 1098
spec 7460 7350 7461
spec 7454 5 7462
subst 7383 7385 7341 7451 7463
refl 7378
law 7465
subst 7382 7377 7341 7464 7466
+ 7366 1
+ 7357 7452
= 7468 7469
* 112 364
* 17 7471
+ 7472 5
+ 7473 1
+ 7472 8
= 7474 7475
all 7476
spec 23 7332 1098
spec 7477 7351 7478
spec 7470 5 7479
subst 7376 7378 7342 7467 7480
refl 7371
law 7482
subst 7375 7370 7342 7481 7483
+ 7367 1
+ 7355 7468
= 7485 7486
+ 7407 1
+ 7333 8
= 7488 7489
all 7490
spec 23 64 1098
spec 7491 7352 7492
spec 7487 5 7493
subst 7369 7371 7343 7484 7494
= 7347 42
= 7346 1
+ 7334 17
+ 64 7498
+ 51 112
* 7499 7500
+ 7359 112
+ 7355 7502
* 7503 6850
= 7504 1
+ 64 7332
+ 7506 7351
+ 7355 7357
+ 7508 1
+ 7355 7381
= 7509 7510
spec 7491 7332 7492
spec 7511 7351 7512
* 64 7500
* 7498 7500
+ 7514 7515
* 7355 6850
* 7502 6850
+ 7517 7518
= 7519 1
+ 7506 7515
+ 7508 7518
= 7522 7509
= 7518 1
+ 7334 7337
+ 7525 7338
+ 7359 7362
+ 7527 1
+ 7359 7395
= 7528 7529
spec 7460 7337 7461
spec 7530 7338 7531
* 7334 7500
* 17 7500
+ 7533 7534
* 7359 6850
* 112 6850
+ 7536 7537
= 7538 1
+ 7525 7534
+ 7527 7537
= 7541 7528
= 7537 1
+ 6705 7333
* 112 51
+ 7545 7358
= 7546 7413
spec 53 17 1098
refl 7544
law 7549
subst 7547 6705 17 7548 7550
* 112 216
+ 7545 238
= 7552 7553
* 127 8
+ 900 1787
= 7555 7556
all 7557
spec 74 17 1098
spec 7558 51 7559
spec 7554 112 7560
subst 7543 7544 7338 7551 7561
refl 7540
law 7563
subst 7542 7534 7338 7562 7564
+ 1 7537
= 7538 7566
= 7536 1
* 7334 51
* 7334 112
+ 7569 7570
* 7359 51
* 7359 127
+ 7572 7573
= 7574 1
+ 7334 7570
+ 7359 7573
= 7577 7388
= 7573 1
* 7333 112
* 1 7580
* 7358 127
* 5 7582
= 7583 59
* 7358 1
* 112 1787
= 7585 7586
* 900 1
* 127 59
= 7588 7589
all 7590
spec 86 17 1098
spec 7591 112 7592
spec 7587 112 7593
refl 7581
law 7595
subst 7584 7580 7336 7594 7596
* 7359 1
* 5 7585
= 7598 7599
spec 85 7333 7203
spec 7600 112 7601
subst 7579 7581 7337 7597 7602
refl 7576
law 7604
subst 7578 7570 7337 7603 7605
+ 1 7573
= 7574 7607
spec 53 7334 1098
refl 7571
law 7610
subst 7608 7569 7334 7609 7611
subst 7575 7576 7525 7606 7612
* 7359 216
+ 7572 7598
= 7614 7615
* 7455 8
* 7455 5
* 7455 1
+ 7618 7619
= 7617 7620
all 7621
spec 74 7334 1098
spec 7622 51 7623
spec 7616 112 7624
subst 7568 7571 7525 7613 7625
refl 7535
law 7627
subst 7567 7533 7525 7626 7628
subst 7539 7540 7526 7565 7629
* 7502 1
+ 7598 238
= 7631 7632
* 7456 1
+ 7619 59
= 7634 7635
all 7636
spec 80 7334 1098
spec 7637 17 7638
spec 7633 7500 7639
subst 7524 7535 7526 7630 7640
subst 7524 7526 7351 7532 7641
refl 7521
law 7643
subst 7523 7515 7351 7642 7644
+ 1 7518
= 7519 7646
= 7517 1
* 64 51
* 64 112
+ 7649 7650
* 7355 51
* 7355 127
+ 7652 7653
= 7654 1
+ 64 7650
+ 7355 7653
= 7657 7374
* 7355 1
* 5 70
= 7659 7660
spec 85 5 7203
spec 7661 112 7662
refl 7656
law 7664
subst 7658 7650 7332 7663 7665
+ 1 7653
= 7654 7667
spec 53 64 1098
refl 7651
law 7670
subst 7668 7649 64 7669 7671
subst 7655 7656 7506 7666 7672
* 7355 216
+ 7652 7659
= 7674 7675
* 7333 8
* 7333 5
* 7333 1
+ 7678 7679
= 7677 7680
all 7681
spec 74 64 1098
spec 7682 51 7683
spec 7676 112 7684
subst 7648 7651 7506 7673 7685
refl 7516
law 7687
subst 7647 7514 7506 7686 7688
subst 7520 7521 7507 7645 7689
* 7503 1
+ 7659 7631
= 7691 7692
* 7407 1
+ 7679 59
= 7694 7695
all 7696
spec 80 64 1098
spec 7697 7498 7698
spec 7693 7500 7699
subst 7505 7516 7507 7690 7700
subst 7505 7507 7353 7513 7701
* 7499 283
* 7503 561
= 7704 7691
= 561 1
+ 112 51
spec 7100 51 7101
= 1 6875
= 6875 1
+ 112 0
s 7711
= 6882 193
add0 112
law 7714
refl 7712
law 7716
subst 7713 7711 112 7715 7717
addS 112 0
law 7719
subst 7710 7712 283 7718 7720
refl 7707
law 7722
subst 7709 7707 283 7721 7723
subst 7706 7707 7500 7708 7724
refl 7703
law 7726
subst 7705 283 7500 7725 7727
* 1 561
= 7346 7729
= 7345 1
+ 64 7334
+ 7732 17
+ 7355 7359
+ 7734 1
+ 7355 7388
= 7735 7736
spec 7491 7334 7492
spec 7737 17 7738
= 7345 4325
= 7344 1
* 1 7398
* 5 25
+ 7355 59
= 7743 7744
spec 73 5 6756
spec 7745 7333 7746
= 7344 59
= 891 1
= 891 42
= 1787 2626
spec 66 112 1098
spec 7751 17 7752
refl 445
law 7754
subst 7750 348 7333 7753 7755
subst 7749 7407 7398 7416 7756
refl 448
law 7758
subst 7748 445 7398 7757 7759
subst 7741 7742 7732 7747 7760
refl 449
law 7762
subst 7740 448 7732 7761 7763
subst 7731 7733 7499 7739 7764
refl 450
law 7766
subst 7730 449 7499 7765 7767
subst 7497 7703 7501 7728 7768
subst 7497 7501 7353 7702 7769
refl 451
law 7771
subst 7496 450 7353 7770 7772
subst 7349 7354 7343 7495 7773
subst 7348 451 7343 7774 7772
+ 7337 7398
+ 7334 7776
+ 7332 7777
+ 64 7778
+ 17 7779
+ 17 7358
+ 7362 7781
+ 7359 7782
+ 7357 7783
+ 7355 7784
+ 112 7785
= 7786 1
+ 17 7778
+ 64 7788
+ 112 7784
+ 7355 7790
= 7791 7374
= 7790 1
+ 17 7777
+ 7332 7794
+ 112 7783
+ 7357 7796
= 7797 7381
= 7796 1
+ 17 7776
+ 7334 7800
+ 112 7782
+ 7359 7802
= 7803 7388
= 7802 1
+ 7337 7399
+ 112 7781
+ 7362 7807
= 7808 7395
refl 7806
law 7810
subst 7809 7399 7339 7406 7811
+ 112 7395
+ 7362 113
= 7813 7814
spec 7403 7337 7404
spec 7815 7398 7816
subst 7805 7806 7340 7812 7817
refl 7801
law 7819
subst 7804 7800 7340 7818 7820
+ 112 7388
+ 7359 113
= 7822 7823
spec 7403 7334 7404
spec 7824 7776 7825
subst 7799 7801 7341 7821 7826
refl 7795
law 7828
subst 7798 7794 7341 7827 7829
+ 112 7381
+ 7357 113
= 7831 7832
spec 7403 7332 7404
spec 7833 7777 7834
subst 7793 7795 7342 7830 7835
refl 7789
law 7837
subst 7792 7788 7342 7836 7838
+ 112 7374
+ 7355 113
= 7840 7841
spec 7403 64 7404
spec 7842 7778 7843
subst 7787 7789 7343 7839 7844
= 7329 113
= 7328 1
+ 1 1550
+ 51 7848
* 7849 7398
* 5 127
+ 5 7851
+ 51 7852
* 7853 7781
= 7854 1
+ 7332 7525
+ 64 7856
+ 7398 7857
+ 7357 7527
+ 7355 7859
+ 7781 7860
= 7861 1
+ 7337 7333
+ 7334 7863
+ 7332 7864
+ 64 7865
+ 5 7866
+ 7362 7358
+ 7359 7868
+ 7357 7869
+ 7355 7870
+ 17 7871
= 7872 1
+ 5 7865
+ 64 7874
+ 17 7870
+ 7355 7876
= 7877 7374
= 7876 1
+ 5 7864
+ 7332 7880
+ 17 7869
+ 7357 7882
= 7883 7381
= 7882 1
+ 5 7863
+ 7334 7886
+ 17 7868
+ 7359 7888
= 7889 7388
+ 17 7395
+ 7362 25
= 7891 7892
spec 6953 7337 6954
spec 7893 7333 7894
refl 7887
law 7896
subst 7890 7886 7776 7895 7897
+ 17 7388
+ 7359 25
= 7899 7900
spec 6953 7334 6954
spec 7901 7863 7902
subst 7885 7887 7777 7898 7903
refl 7881
law 7905
subst 7884 7880 7777 7904 7906
+ 17 7381
+ 7357 25
= 7908 7909
spec 6953 7332 6954
spec 7910 7864 7911
subst 7879 7881 7778 7907 7912
refl 7875
law 7914
subst 7878 7874 7778 7913 7915
+ 17 7374
+ 7355 25
= 7917 7918
spec 6953 64 6954
spec 7919 7865 7920
subst 7873 7875 7779 7916 7921
+ 7333 7857
+ 5 7923
+ 7358 7860
+ 17 7925
= 7926 25
= 7925 1
+ 7333 7856
+ 64 7929
+ 7358 7859
+ 7355 7931
= 7932 7374
= 7931 1
+ 7333 7525
+ 7332 7935
+ 7358 7527
+ 7357 7937
= 7938 7381
= 7937 1
+ 7333 7337
+ 7334 7941
+ 7358 7362
+ 7359 7943
= 7944 7388
spec 7414 7337 7415
refl 7942
law 7947
subst 7945 7941 7863 7946 7948
+ 7358 7388
+ 7359 7412
= 7950 7951
+ 6533 8
+ 6533 1
+ 5 7954
= 7953 7955
all 7956
spec 34 7333 1098
spec 7957 7334 7958
spec 7952 7337 7959
subst 7940 7942 7864 7949 7960
refl 7936
law 7962
subst 7939 7935 7864 7961 7963
+ 7358 7381
+ 7357 7412
= 7965 7966
spec 7957 7332 7958
spec 7967 7525 7968
subst 7934 7936 7865 7964 7969
refl 7930
law 7971
subst 7933 7929 7865 7970 7972
+ 7358 7374
+ 7355 7412
= 7974 7975
spec 7957 64 7958
spec 7976 7856 7977
subst 7928 7930 7866 7973 7978
refl 7924
law 7980
subst 7927 7923 7866 7979 7981
+ 7781 1
+ 17 7412
= 7983 7984
spec 6609 7333 6610
spec 7985 7857 7986
subst 7862 7924 7867 7982 7987
subst 7862 7867 7779 7922 7988
* 51 7398
* 7848 7398
+ 7990 7991
* 51 7781
* 7852 7781
+ 7993 7994
= 7995 1
+ 7398 7991
+ 7781 7994
= 7998 7983
= 7994 1
+ 7332 7337
+ 7732 8001
+ 7357 7362
+ 7734 8003
= 8004 1
+ 7334 8001
+ 64 8006
+ 7359 8003
+ 7355 8008
= 8009 7374
+ 7359 7381
+ 7357 7388
= 8011 8012
+ 7455 1
+ 5 8014
= 7458 8015
all 8016
spec 34 7334 1098
spec 8017 7332 8018
spec 8013 7337 8019
refl 8007
law 8021
subst 8010 8006 7856 8020 8022
spec 7737 8001 7738
subst 8005 8007 7857 8023 8024
* 1550 7398
+ 7742 8026
* 5 7781
* 7851 7781
+ 8028 8029
= 8030 1
+ 7732 8026
+ 7734 8029
= 8033 7735
= 8029 1
* 1550 5
* 1550 7333
+ 8036 8037
* 7851 17
* 7851 7358
+ 8039 8040
= 8041 1
+ 7332 8037
+ 7357 8040
= 8044 7381
= 8040 1
* 112 7333
* 1 8047
* 127 7358
* 5 8049
= 8050 59
= 8049 1
* 348 112
* 890 127
= 8054 2626
refl 8053
law 8056
subst 8055 348 7333 7753 8057
= 1 8054
* 890 1
* 127 238
= 8060 8061
all 7218
spec 86 112 1098
spec 8063 17 8064
spec 8062 112 8065
subst 8059 8053 8047 8066 8057
subst 8052 8053 7580 8058 8067
subst 8052 7580 7336 7594 8068
refl 8048
law 8070
subst 8051 8047 7336 8069 8071
* 7851 1
* 5 1787
= 8073 8074
spec 85 112 7203
spec 8075 7333 8076
subst 8046 8048 7337 8072 8077
refl 8043
law 8079
subst 8045 8037 7337 8078 8080
+ 1 8040
= 8041 8082
= 8039 1
* 1 148
* 5 146
= 8086 59
spec 7751 5 7752
refl 8085
law 8089
subst 8087 148 7331 8088 8090
spec 8075 5 8076
subst 8084 8085 7332 8091 8092
refl 8038
law 8094
subst 8083 8036 7332 8093 8095
subst 8042 8043 8001 8081 8096
* 7851 25
+ 8039 8073
= 8098 8099
* 17 364
* 8101 8
* 8101 5
* 8101 1
+ 8103 8104
= 8102 8105
all 8106
spec 74 1550 1098
spec 8107 5 8108
spec 8100 7333 8109
subst 8035 8038 8001 8097 8110
refl 8032
law 8112
subst 8034 8026 8001 8111 8113
+ 1 8029
= 8030 8115
refl 8027
law 8117
subst 8116 7742 7732 7747 8118
subst 8031 8032 8002 8114 8119
* 7852 1
+ 59 8073
= 8121 8122
spec 79 1550 3815
spec 8123 7398 8124
subst 8000 8027 8002 8120 8125
subst 8000 8002 7857 8025 8126
refl 7997
law 8128
subst 7999 7991 7857 8127 8129
+ 1 7994
= 7995 8131
= 7993 1
* 51 7333
+ 7170 8134
* 51 7358
+ 1520 8136
= 8137 1
+ 5 8134
+ 17 8136
= 8140 25
spec 56 7333 1098
refl 8139
law 8143
subst 8141 8134 7333 8142 8144
+ 1 8136
= 8137 8146
spec 56 5 1098
refl 8135
law 8149
subst 8147 7170 5 8148 8150
subst 8138 8139 7398 8145 8151
* 51 25
+ 1520 55
= 8153 8154
* 51 8
+ 7170 55
= 8156 8157
all 8158
spec 74 51 1098
spec 8159 5 8160
spec 8155 7333 8161
subst 8133 8135 7398 8152 8162
refl 7992
law 8164
subst 8132 7990 7398 8163 8165
subst 7996 7997 7858 8130 8166
* 7853 1
+ 55 8121
= 8168 8169
spec 1545 7848 1546
spec 8170 7398 8171
subst 7855 7992 7858 8167 8172
subst 7855 7858 7779 7989 8173
* 7849 445
* 7853 891
= 8176 8168
refl 8175
law 8178
subst 8177 445 7398 7757 8179
* 1 891
= 7328 8181
= 666 1
+ 7848 51
+ 7852 51
= 8185 1
+ 51 1550
+ 1 8187
+ 5 216
+ 51 8
= 8189 8190
spec 34 1 1098
spec 33 51 8192
spec 8191 1550 8193
+ 1550 51
+ 1 8195
+ 7851 51
+ 5 8197
= 8198 8
+ 7851 1
+ 1 7851
= 8200 8201
spec 15 1550 1098
spec 8202 51 8203
refl 8196
law 8205
subst 8199 8195 8187 8204 8206
+ 7852 1
+ 5 8200
= 8208 8209
spec 22 1550 6651
spec 8210 51 8211
subst 8186 8196 8188 8207 8212
subst 8186 8188 7849 8194 8213
s 7848
= 1 8185
+ 7848 0
s 8217
+ 7852 0
s 8219
= 8220 193
add0 7848
law 8222
refl 8218
law 8224
subst 8221 8217 7848 8223 8225
addS 7848 0
law 8227
subst 8186 8218 8215 8226 8228
refl 8184
law 8230
subst 8216 8184 8215 8229 8231
= 666 193
= 568 1
* 7500 1
* 6850 5
= 8236 1
+ 55 238
+ 7170 900
= 8239 1
+ 1 238
+ 5 900
= 8242 8
spec 7751 1 7752
refl 8241
law 8245
subst 8243 238 1550 8244 8246
+ 1 900
= 8239 8248
refl 8238
law 8250
subst 8249 55 1 7263 8251
subst 8240 8241 7848 8247 8252
* 6850 1
+ 55 1787
= 8254 8255
spec 1545 112 1546
spec 8256 1 8257
subst 8237 8238 7848 8253 8258
= 568 64
refl 288
law 8261
subst 8260 283 7500 7725 8262
subst 8234 8235 7848 8259 8263
refl 444
law 8265
subst 8233 288 7848 8264 8266
subst 8183 8215 8184 8232 8267
subst 8183 8184 7849 8214 8268
refl 446
law 8270
subst 8182 444 7849 8269 8271
subst 7847 8175 7850 8180 8272
subst 7847 7850 7779 8174 8273
refl 447
law 8275
subst 7846 446 7779 8274 8276
subst 7330 7780 7343 7845 8277
subst 7330 7343 451 7775 8278
gen 8279
gen 8280
gen 8281
gen 8282
mp 456 7327 8283
intro 8284
imp 423 6062
all 8286
imp 8287 89
all 8288
imp 8289 89
imp 204 8290
all 8291
spec 8291 1 1098
spec 92 1 1098
mp 92 8293 8294
intro 8295
imp 287 6062
all 8297
imp 8298 89
all 8299
imp 8300 89
imp 379 8301
imp 8291 8302
all 8303
= 7 0
imp 8305 89
all 8306
imp 8307 89
imp 8308 434
all 8309
imp 8310 89
all 8311
imp 8312 89
imp 97 8313
ind 8291
s 2347
* 8316 1
* 303 0
s 8318
= 8317 8319
imp 8320 89
all 8321
imp 8322 89
imp 8308 8323
all 8324
spec 8311 0 1098
spec 181 1 1098
imp 97 186
imp 4560 8328
= 665 17
imp 8330 89
all 8331
imp 8332 89
imp 108 2503
imp 8333 8334
all 8335
spec 125 193 1098
spec 8336 0 8337
spec 8329 1 8338
mp 8308 8339 1098
mp 97 8340 1735
mp 180 8327 8341
intro 8342
dne 8343
intro 8344
gen 8345
mp 8325 8326 8346
intro 8347
intro 8348
mp 8314 8315 8349
spec 5268 5 5269
mp 102 8351 5271
mp 379 8352 1098
mp 204 1098 8353
= 7 561
imp 8355 89
all 8356
imp 8357 89
* 766 17
s 8359
= 6072 8360
imp 8361 89
all 8362
imp 8363 89
imp 8358 8364
all 8365
imp 8366 89
all 8367
imp 8368 89
* 384 5
= 8370 6271
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
= 113 112
imp 8377 89
all 8378
imp 8379 89
* 514 5
= 8381 6282
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 925 8388
imp 6218 8389
imp 4702 8390
imp 2273 8391
imp 2338 4749
imp 229 8393
all 8394
* 685 5
s 6314
= 8396 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 379 8404
imp 4838 8405
imp 8395 8406
imp 4745 8407
all 8408
= 216 519
imp 8410 89
all 8411
imp 8412 89
= 59 690
imp 8414 89
all 8415
imp 8416 89
imp 363 8417
imp 229 8418
all 8419
* 3990 5
* 4930 1
s 8422
= 8421 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 379 8430
imp 375 8431
imp 8420 8432
imp 8413 8433
all 8434
all 8435
spec 400 112 1098
spec 8436 17 8437
spec 8409 17 8438
spec 8392 5 8439
mp 359 8440 1098
mp 371 8441 1098
spec 92 17 1098
mp 8380 8442 8443
mp 972 8444 1098
= 7 563
imp 8446 89
all 8447
imp 8448 89
* 2579 17
s 8450
= 6448 8451
imp 8452 89
all 8453
imp 8454 89
imp 8449 8455
all 8456
imp 8457 89
all 8458
imp 8459 89
= 7 1837
imp 8461 89
all 8462
imp 8463 89
* 5029 1
* 2612 17
s 8466
= 8465 8467
imp 8468 89
all 8469
imp 8470 89
imp 8464 8471
all 8472
imp 8473 89
all 8474
imp 8475 89
* 127 8451
+ 8477 17
* 2579 8478
s 8479
= 6448 8480
imp 8481 89
all 8482
imp 8483 89
imp 8449 8484
all 8485
* 17 6271
+ 8487 1
spec 8474 8488 1098
* 3990 1
= 8490 5
imp 8491 89
all 8492
imp 8493 89
s 6525
* 6121 8495
* 112 8495
+ 8497 5
* 766 8498
s 8499
= 1 8480
* 2579 1
s 8502
* 127 8503
+ 8504 1
* 2579 8505
s 8506
* 6422 8503
= 8507 8508
* 2612 1
s 8510
* 5 8511
+ 8512 1
* 2612 8513
s 8514
* 2612 5
s 8516
* 8517 8511
= 8515 8518
all 8519
spec 411 766 1098
spec 8520 112 8521
spec 8509 5 8522
refl 8500
law 8524
subst 8501 8500 8496 8523 8525
= 1 127
imp 8527 89
* 6422 8451
= 6448 8529
imp 8530 89
all 8531
imp 8532 89
* 2612 364
s 8534
= 8490 8535
imp 8536 89
all 8537
imp 8538 89
* 8535 5
= 8490 8540
imp 8541 89
all 8542
imp 8543 89
imp 8539 8544
= 6374 17
imp 8546 89
all 8547
imp 8548 89
= 6374 69
imp 8550 89
all 8551
imp 8552 89
imp 8549 8553
all 8554
* 193 512
s 8556
spec 249 8557 1098
spec 8555 6121 8558
spec 8545 8495 8559
= 8465 8535
imp 8561 89
all 8562
imp 8563 89
imp 1824 8564
spec 8565 1 1098
spec 209 127 6010
spec 252 1 1098
spec 251 127 8568
mp 8449 8569 1098
mp 4030 8567 8570
mp 8528 8571 1098
mp 899 8566 8572
mp 6452 8560 8573
mp 8533 1098 8574
intro 8575
* 2612 112
s 8577
* 8535 8578
= 8465 8579
imp 8580 89
all 8581
imp 8582 89
subst 2050 1 127 1098 2059
* 1837 690
s 8585
* 8586 1
= 8587 5
imp 8588 89
all 8589
imp 8590 89
* 8495 6121
= 1 8529
* 6422 1
* 1 6422
= 8594 8595
spec 66 6121 1098
spec 8596 8495 8597
refl 8496
law 8599
subst 8593 8496 8592 8598 8600
* 563 519
s 8602
* 8603 1
= 8604 8451
imp 8605 89
all 8606
imp 8607 89
= 8587 8578
imp 8609 89
all 8610
imp 8611 89
* 8578 5
= 8587 8613
imp 8614 89
all 8615
imp 8616 89
imp 8612 8617
* 2433 723
s 8619
* 8620 1
= 8621 17
imp 8622 89
all 8623
imp 8624 89
= 8621 69
imp 8626 89
all 8627
imp 8628 89
imp 8625 8629
all 8630
* 561 512
s 8632
spec 249 8633 1098
spec 8631 8495 8634
spec 8618 6121 8635
* 8633 17
= 8637 8495
spec 8606 17 1098
mp 8638 8639 1098
intro 8640
mp 8608 8636 8641
subst 8591 8592 8496 8601 8642
subst 8583 127 1 8584 8643
mp 8533 1098 8644
intro 8645
mp 8528 8576 8646
intro 8647
dne 8648
subst 8494 8496 8500 8526 8649
intro 8650
gen 8651
mp 8486 8489 8652
intro 8653
mp 8476 1098 8654
intro 8655
gen 8656
mp 8373 1098 8657
intro 8658
dne 8659
mp 8460 1098 8660
intro 8661
gen 8662
mp 8376 8445 8663
intro 8664
dne 8665
mp 8369 1098 8666
intro 8667
gen 8668
mp 8289 8354 8669
intro 8670
dne 8671
intro 8672
intro 8673
gen 8674
mp 8304 8350 8675
mp 8292 8296 8676
intro 8677
intro 8678
gen 8679
gen 8680
mp 443 8285 8681
intro 8682
s 148
* 17 8684
+ 8685 5
* 112 8686
s 8687
= 8688 1
* 17 17
* 5 8690
* 1 8691
+ 870 7355
+ 8692 8693
+ 51 8694
s 348
* 8696 8684
= 1 8697
= 8697 1
+ 51 7355
+ 51 870
* 8700 8701
+ 51 7333
+ 51 7331
* 8703 8704
= 8705 1
+ 8692 7355
+ 8701 8707
* 5 7336
+ 8709 7333
+ 8704 8710
= 8711 1
+ 870 8707
+ 51 8713
+ 7331 8710
+ 51 8715
= 8716 216
+ 8709 1
+ 7331 8718
+ 7331 1
+ 8709 8720
= 8719 8721
+ 7356 8
+ 7356 1
+ 5 8724
= 8723 8725
all 8726
spec 34 870 1098
spec 8727 8692 8728
spec 8722 7355 8729
refl 8714
law 8731
subst 8717 8713 8694 8730 8732
+ 8704 1
+ 51 8720
= 8734 8735
+ 1541 1
= 8737 8190
all 8738
spec 23 51 1098
spec 8739 870 8740
spec 8736 8707 8741
subst 8712 8714 8695 8733 8742
* 51 8701
* 7355 8701
+ 8744 8745
* 51 8704
* 7333 8704
+ 8747 8748
= 8749 1
+ 8701 8745
+ 8704 8748
= 8752 8734
= 8748 1
+ 7355 8692
+ 7333 1
+ 1 7333
= 8756 8757
spec 15 7355 1098
spec 8758 8692 8759
* 7355 870
+ 7652 8761
* 7333 51
* 7333 7331
+ 8763 8764
= 8765 1
+ 7355 8761
+ 7333 8764
= 8768 8756
= 8764 1
* 1 8690
* 5 8771
* 5 7335
* 17 8773
= 8774 1
* 64 8690
spec 7661 8690 7662
* 59 8690
* 69 7335
* 1 7335
= 8779 8780
= 70 870
spec 66 5 1098
spec 8782 1 8783
refl 8778
law 8785
subst 8781 59 64 8784 8786
= 1 8779
spec 3804 1 3805
spec 84 8690 8789
subst 8788 8778 8772 8790 8786
subst 8775 8778 8776 8787 8791
subst 8775 8776 8692 8777 8792
* 17 870
* 5 8794
* 112 7331
* 17 8796
= 8797 70
= 8796 1
* 870 17
* 7331 1
* 5 238
= 8801 8802
spec 85 17 7203
spec 8803 17 8804
* 70 17
* 148 112
= 8807 1550
= 238 1550
spec 66 17 1098
spec 8809 1 8810
refl 8806
law 8812
subst 8808 70 870 8811 8813
= 1 8807
spec 7591 1 7592
spec 3803 17 8816
subst 8815 8806 8794 8817 8813
subst 8799 8806 8800 8814 8818
subst 8799 8800 8771 8805 8819
refl 8795
law 8821
subst 8798 8794 8771 8820 8822
* 17 238
= 7679 8824
spec 3804 17 3805
spec 8825 870 8826
subst 8770 8795 8772 8823 8827
subst 8770 8772 8692 8793 8828
refl 8767
law 8830
subst 8769 8761 8692 8829 8831
+ 1 8764
= 8765 8833
spec 53 7355 1098
refl 8762
law 8836
subst 8834 7652 7355 8835 8837
subst 8766 8767 8755 8832 8838
* 7333 216
+ 8763 7679
= 8840 8841
* 7358 8
* 7358 5
+ 8844 7585
= 8843 8845
all 8846
spec 74 7355 1098
spec 8847 51 8848
spec 8842 870 8849
subst 8754 8762 8755 8839 8850
subst 8754 8755 8707 8760 8851
refl 8751
law 8853
subst 8753 8745 8707 8852 8854
+ 1 8748
= 8749 8856
= 8747 1
* 51 51
* 51 870
+ 8859 8860
* 51 7331
+ 8859 8862
= 8863 1
+ 51 8860
+ 51 8862
= 8866 216
spec 56 870 1098
refl 8865
law 8869
subst 8867 8860 870 8868 8870
+ 1 8862
= 8863 8872
spec 56 51 1098
refl 8861
law 8875
subst 8873 8859 51 8874 8876
subst 8864 8865 8701 8871 8877
* 51 216
+ 8859 55
= 8879 8880
spec 8159 51 8160
spec 8881 870 8882
subst 8858 8861 8701 8878 8883
refl 8746
law 8885
subst 8857 8744 8701 8884 8886
subst 8750 8751 8708 8855 8887
* 8703 1
+ 55 7679
= 8889 8890
spec 1545 7355 1546
spec 8891 8701 8892
subst 8706 8746 8708 8888 8893
subst 8706 8708 8695 8743 8894
* 8700 402
* 8703 8684
= 8897 8889
= 8684 1
+ 870 51
+ 1 7331
= 8720 8901
spec 15 870 1098
spec 8902 51 8903
s 870
+ 7331 51
= 1 8906
= 8906 1
+ 870 0
s 8909
+ 7331 0
s 8911
= 8912 193
add0 870
law 8914
refl 8910
law 8916
subst 8913 8909 870 8915 8917
addS 870 0
law 8919
subst 8908 8910 8905 8918 8920
refl 8900
law 8922
subst 8907 8900 8905 8921 8923
= 8684 193
refl 402
law 8926
subst 8925 70 870 8811 8927
subst 8899 8905 8900 8924 8928
subst 8899 8900 8701 8904 8929
refl 8896
law 8931
subst 8898 402 8701 8930 8932
* 1 8684
= 8697 8934
= 8696 1
+ 7355 51
spec 8758 51 8759
s 7355
+ 7333 51
= 1 8940
= 8940 1
+ 7355 0
s 8943
+ 7333 0
s 8945
= 8946 193
add0 7355
law 8948
refl 8944
law 8950
subst 8947 8943 7355 8949 8951
addS 7355 0
law 8953
subst 8942 8944 8939 8952 8954
refl 8937
law 8956
subst 8941 8937 8939 8955 8957
= 8696 193
spec 8809 5 8810
refl 407
law 8961
subst 8959 69 7355 8960 8962
subst 8936 8939 8937 8958 8963
subst 8936 8937 8700 8938 8964
refl 408
law 8966
subst 8935 407 8700 8965 8967
subst 8699 8896 8702 8933 8968
subst 8699 8702 8695 8895 8969
subst 8698 408 8695 8970 8967
+ 8694 51
+ 7331 7333
+ 8709 8973
+ 8974 51
= 8975 1
+ 51 8693
+ 8692 8977
+ 8709 216
+ 51 8718
= 8979 8980
* 17 7361
+ 8982 8
+ 8982 1
+ 5 8984
= 8983 8985
all 8986
spec 34 8692 1098
spec 8987 51 8988
spec 8981 8693 8989
+ 8693 51
+ 8692 8991
+ 8973 51
+ 8709 8993
= 8994 8718
= 8993 1
+ 870 8700
+ 7331 216
= 8998 8735
spec 8727 51 8728
spec 8999 7355 9000
+ 870 8937
+ 7331 8940
= 9003 8720
refl 9002
law 9005
subst 9004 8937 8700 8938 9006
+ 8973 1
+ 7331 8756
= 9008 9009
+ 7356 5
+ 9011 1
= 9012 8723
all 9013
spec 23 870 1098
spec 9014 7355 9015
spec 9010 51 9016
subst 8996 9002 8997 9007 9017
subst 8996 8997 8977 9001 9018
refl 8992
law 9020
subst 8995 8991 8977 9019 9021
+ 8974 1
+ 8709 9008
= 9023 9024
+ 8982 5
+ 9026 1
= 9027 8983
all 9028
spec 23 8692 1098
spec 9029 8693 9030
spec 9025 51 9031
subst 8976 8992 8978 9022 9032
subst 8976 8978 8695 8990 9033
s 8694
= 1 8975
+ 8694 0
s 9037
+ 8974 0
s 9039
= 9040 193
add0 8694
law 9042
refl 9038
law 9044
subst 9041 9037 8694 9043 9045
addS 8694 0
law 9047
subst 8976 9038 9035 9046 9048
refl 8972
law 9050
subst 9036 8972 9035 9049 9051
= 8688 193
= 8687 1
* 1 7355
+ 9055 5
+ 1 9056
* 17 9057
* 5 7333
+ 9059 17
+ 5 9060
* 112 9061
= 9062 1
* 17 9056
+ 70 9064
* 112 9060
+ 148 9066
= 9067 1
+ 870 9064
+ 7331 9066
= 9070 8720
= 9066 1
* 17 9055
+ 9073 69
* 112 9059
+ 9075 348
= 9076 1
+ 8692 69
+ 8709 348
= 9079 8718
refl 9078
law 9081
subst 9080 69 7355 8960 9082
+ 1 348
= 9076 9084
= 9075 1
* 17 7355
* 1 9087
* 5 8047
= 9089 59
= 8047 1
* 7355 17
spec 8825 17 8826
* 69 17
= 8053 1550
refl 9094
law 9096
subst 9095 69 7355 8960 9097
= 1 8053
* 348 1
* 112 70
= 9100 9101
spec 7591 5 7592
spec 9102 17 9103
subst 9099 9094 9087 9104 9097
subst 9091 9094 9092 9098 9105
subst 9091 9092 8691 9093 9106
refl 9088
law 9108
subst 9090 9087 8691 9107 9109
* 870 7355
spec 8803 7355 8804
* 70 7355
* 148 7333
= 9114 7334
refl 9113
law 9116
subst 9115 70 870 8811 9117
= 1 9114
spec 3803 7355 8816
subst 9119 9113 9073 9120 9117
subst 9086 9113 9111 9118 9121
subst 9086 9111 9088 9112 9122
subst 9086 9088 8692 9110 9123
refl 9074
law 9125
subst 9085 9073 8692 9124 9126
subst 9077 9078 8707 9083 9127
+ 9059 1
* 112 9129
+ 9075 238
= 9130 9131
spec 7558 9055 7559
spec 9132 5 9133
subst 9072 9074 8707 9128 9134
refl 9069
law 9136
subst 9071 9064 8707 9135 9137
+ 1 9066
= 9067 9139
refl 9065
law 9141
subst 9140 70 870 8811 9142
subst 9068 9069 8713 9138 9143
spec 7558 1 7559
spec 6718 9056 9145
subst 9063 9065 8713 9144 9146
subst 9063 8713 8694 8730 9147
= 8687 238
= 8686 1
+ 9056 1
+ 9060 5
= 9152 1
+ 9055 13
+ 9059 8
+ 5 9129
= 9155 9156
* 17 7358
+ 9158 8
+ 9158 1
+ 5 9160
= 9159 9161
all 9162
spec 34 9055 1098
spec 9163 1 9164
spec 9157 5 9165
+ 9055 8
+ 9059 18
= 9168 9129
refl 9167
law 9170
subst 9169 8 13 6911 9171
+ 9060 1
+ 9059 25
= 9173 9174
+ 9158 5
+ 9176 1
= 9177 9159
all 9178
spec 23 9055 1098
spec 9179 5 9180
spec 9175 1 9181
subst 9153 9167 9154 9172 9182
subst 9153 9154 9057 9166 9183
= 8686 13
= 8685 1
* 5 8701
* 17 8704
= 9188 1
+ 5 9055
spec 6036 9055 6037
* 5 870
+ 6702 9192
* 17 7331
+ 6705 9194
= 9195 1
+ 5 9192
+ 17 9194
= 9198 25
= 9194 1
* 64 17
spec 7661 17 7662
* 59 17
* 69 112
= 9204 1550
refl 9203
law 9206
subst 9205 59 64 8784 9207
= 1 9204
spec 84 17 8789
subst 9209 9203 9192 9210 9207
subst 9200 9203 9201 9208 9211
subst 9200 9201 9055 9202 9212
refl 9197
law 9214
subst 9199 9192 9055 9213 9215
+ 1 9194
= 9195 9217
refl 9193
law 9219
subst 9218 6702 5 6728 9220
subst 9196 9197 9190 9216 9221
spec 6735 870 6736
subst 9189 9193 9190 9222 9223
subst 9189 9190 9056 9191 9224
= 8685 70
refl 403
law 9227
subst 9226 402 8701 8930 9228
subst 9186 9187 9056 9225 9229
refl 404
law 9231
subst 9185 403 9056 9230 9232
subst 9150 9151 9057 9184 9233
refl 405
law 9235
subst 9149 404 9057 9234 9236
subst 9054 9058 8694 9148 9237
refl 406
law 9239
subst 9053 405 8694 9238 9240
subst 8689 9035 8972 9052 9241
subst 8689 8972 8695 9034 9242
subst 8689 8695 408 8971 9243
gen 9244
gen 9245
gen 9246
mp 412 8683 9247
intro 9248
* 4392 5
* 8633 1
s 9251
= 9250 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
= 58 364
imp 9260 89
all 9261
spec 4701 193 1098
spec 220 1 1098
mp 220 9263 9264
= 113 127
imp 9266 89
all 9267
imp 9268 89
imp 635 186
imp 1786 9270
spec 8336 17 8337
spec 9271 112 9272
+ 193 5
= 9274 17
spec 421 5 1098
+ 6 17
= 9277 1
+ 51 13
+ 168 5
= 1 9280
= 9280 1
+ 51 17
+ 9283 5
= 9284 1
+ 51 18
= 9286 216
refl 8190
law 9288
subst 9287 8 13 6911 9289
+ 9283 1
+ 51 25
= 9291 9292
spec 8739 5 8740
spec 9293 1 9294
subst 9285 8190 9279 9290 9295
= 9280 13
= 168 1
+ 5 51
spec 6036 51 6037
+ 17 51
= 1 9301
= 9301 1
+ 5 0
s 9304
+ 17 0
s 9306
= 9307 193
add0 5
law 9309
refl 9305
law 9311
subst 9308 9304 5 9310 9312
addS 5 0
law 9314
subst 9303 9305 6 9313 9315
refl 9299
law 9317
subst 9302 9299 6 9316 9318
subst 9298 9299 1541 9300 9319
refl 7
law 9321
subst 9297 6 1541 9320 9322
subst 9282 8737 9279 9296 9323
subst 9281 7 9279 9324 9322
+ 216 5
spec 8739 1 8740
spec 8738 5 9327
= 9277 42
= 6 1
+ 1 51
spec 15 1 1098
spec 14 51 9332
= 1 9299
= 9299 1
s 1576
= 9305 193
add0 1
law 9338
refl 9336
law 9340
subst 9337 1576 1 9339 9341
addS 1 0
law 9343
subst 9335 9336 193 9342 9344
refl 9331
law 9346
subst 9334 9331 193 9345 9347
subst 9330 9331 216 9333 9348
refl 9274
law 9350
subst 9329 193 216 9349 9351
subst 9278 9326 9279 9328 9352
subst 9278 9279 7 9325 9353
subst 9278 7 17 1098 9354
mp 9275 9276 9355
intro 9356
mp 423 9273 9357
mp 9269 9358 1098
mp 925 9265 9359
* 4864 5
s 8604
= 9361 9362
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
* 4392 1
* 4391 4391
* 4391 9371
s 9372
= 9370 9373
imp 9374 89
all 9375
= 216 4391
imp 9377 89
all 9378
imp 9379 89
spec 346 380 1098
= 216 568
imp 9382 89
all 9383
imp 9384 89
imp 229 9385
imp 2282 9386
spec 236 168 1098
spec 9387 364 9388
mp 2278 9389 6249
mp 4745 9390 1098
mp 9380 9381 9391
* 751 5
s 8587
= 9393 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
* 561 17
* 561 4863
* 9402 9403
+ 9404 5
* 4864 9405
= 9406 9362
imp 9407 89
all 9408
imp 9409 89
* 283 4391
* 2373 9411
+ 9412 1
spec 9399 9413 1098
* 4392 9413
* 8633 9412
s 9416
= 9415 9417
spec 9408 9412 1098
= 9406 1
* 4392 9412
+ 9421 9370
* 4864 9404
+ 9423 9361
= 9424 1
+ 9421 9373
* 4863 4863
* 4863 9427
s 9428
+ 9423 9429
= 9430 1
* 513 9412
s 9432
+ 9421 9433
* 4753 9404
s 9435
+ 9423 9436
= 9437 1
+ 4392 513
* 9439 9412
s 9440
+ 4864 4753
* 9442 9404
s 9443
* 1 9404
s 9445
= 9444 9446
= 1 8603
= 8603 1
+ 283 168
* 9450 512
s 9451
+ 561 283
* 9453 519
s 9454
= 9455 1
+ 4391 513
s 9457
= 1 9442
+ 4864 1
+ 4863 1
s 9461
= 9460 9462
spec 11 4391 1098
spec 9463 513 9464
refl 9439
law 9466
subst 9459 9439 9458 9465 9467
= 9455 193
* 9453 1
+ 571 288
= 9470 9471
+ 563 5
* 9473 1
+ 5484 59
= 9474 9475
all 9476
spec 80 283 1098
spec 9477 168 9478
spec 9472 512 9479
refl 9452
law 9481
subst 9469 9451 9457 9480 9482
subst 9456 9458 9439 9468 9483
* 1 519
s 9485
= 8603 9486
+ 283 17
s 9488
= 1 9453
addS 283 17
law 9491
refl 9450
law 9493
subst 9490 9450 9489 9492 9494
= 563 193
+ 561 112
= 1 9497
refl 9488
law 9499
subst 9498 9488 127 1098 9500
refl 561
law 9502
subst 9496 127 9488 9501 9503
subst 6874 9489 9450 9495 9504
refl 8633
law 9506
subst 9487 561 9450 9505 9507
subst 9449 9452 9439 9484 9508
subst 9448 8633 9439 9509 9507
refl 9441
law 9511
subst 9447 9439 8633 9510 9512
+ 9421 9432
s 9514
+ 9423 9435
s 9516
= 9517 193
= 1 9443
* 9442 1
* 4864 1
* 4753 1
+ 9521 9522
= 9520 9523
+ 751 5
* 9525 1
* 751 1
+ 9527 59
= 9526 9528
all 9529
spec 80 4392 1098
spec 9530 513 9531
spec 9524 9412 9532
refl 9440
law 9534
subst 9519 9440 9514 9533 9535
refl 9515
law 9537
subst 9518 9514 9440 9536 9538
addS 9421 9432
law 9540
subst 9438 9515 9441 9539 9541
subst 9438 9441 9417 9513 9542
+ 9423 193
= 9430 9544
= 1 9435
= 9435 1
* 168 2373
* 512 9411
* 9548 9549
* 519 9403
* 1 9551
= 9552 9428
* 283 9402
= 1 9554
= 9554 1
* 283 2359
* 283 17
* 561 9558
= 9559 571
refl 9557
law 9561
subst 9560 2359 512 1098 9562
+ 9059 7331
+ 7355 9564
+ 5 9565
= 1 9559
= 9559 1
+ 5 7355
* 7500 9569
* 6850 7338
= 9571 1
+ 9569 9564
+ 7338 1
+ 17 8756
= 9574 9575
spec 6609 7355 6610
spec 9576 9564 9577
* 51 9569
* 112 9569
+ 9579 9580
* 51 7338
* 127 7338
+ 9582 9583
= 9584 1
+ 9569 9580
+ 7338 9583
= 9587 9574
= 9583 1
+ 7331 9059
+ 1 7356
= 8724 9591
spec 15 7331 1098
spec 9592 9059 9593
* 112 7355
+ 148 9595
* 127 7333
+ 146 9597
= 9598 1
+ 7331 9595
+ 7356 9597
= 9601 8724
= 9597 1
* 5 348
* 17 890
= 9605 70
refl 9604
law 9607
subst 9606 348 7333 7753 9608
* 7331 17
* 7356 1
* 17 1787
= 9611 9612
spec 3804 112 3805
spec 9613 17 9614
* 148 17
* 146 112
= 9617 1550
refl 9616
law 9619
subst 9618 148 7331 8088 9620
= 1 9617
* 146 1
* 127 70
= 9623 9624
spec 8063 5 8064
spec 9625 17 9626
subst 9622 9616 9595 9627 9620
subst 9603 9616 9610 9621 9628
subst 9603 9610 9604 9615 9629
subst 9603 9604 9059 9609 9630
refl 9600
law 9632
subst 9602 9595 9059 9631 9633
+ 1 9597
= 9598 9635
refl 9596
law 9637
subst 9636 148 7331 8088 9638
subst 9599 9600 9590 9634 9639
* 127 25
+ 146 1787
= 9641 9642
* 364 8
+ 1825 6865
= 9644 9645
all 9646
spec 74 112 1098
spec 9647 5 9648
spec 9643 7355 9649
subst 9589 9596 9590 9640 9650
subst 9589 9590 9564 9594 9651
refl 9586
law 9653
subst 9588 9580 9564 9652 9654
+ 1 9583
= 9584 9656
= 9582 1
* 51 7355
+ 7170 9659
+ 1520 8134
= 9661 1
+ 5 9659
+ 17 8134
= 9664 25
spec 56 7355 1098
refl 9663
law 9667
subst 9665 9659 7355 9666 9668
+ 1 8134
= 9661 9670
refl 9660
law 9672
subst 9671 7170 5 8148 9673
subst 9662 9663 9569 9669 9674
spec 8155 7355 8161
subst 9658 9660 9569 9675 9676
refl 9581
law 9678
subst 9657 9579 9569 9677 9679
subst 9585 9586 9573 9655 9680
spec 8256 9569 8257
subst 9572 9581 9573 9681 9682
subst 9572 9573 9566 9578 9683
* 7500 2359
* 6850 9558
= 9686 8254
= 9558 1
* 9283 5
* 7500 17
= 9690 1
+ 7170 69
+ 1520 348
= 9693 1
+ 5 69
+ 17 348
= 9696 25
refl 9695
law 9698
subst 9697 69 7355 8960 9699
= 9693 9084
refl 9692
law 9702
subst 9701 7170 5 8148 9703
subst 9694 9695 9569 9700 9704
= 8235 8238
spec 1545 17 1546
spec 9706 5 9707
subst 9691 9692 9569 9705 9708
= 9558 870
= 283 1
spec 4326 51 4327
= 1 7707
= 7707 1
= 7712 193
add0 17
law 9716
refl 9307
law 9718
subst 9715 9306 17 9717 9719
addS 17 0
law 9721
subst 9714 9307 168 9720 9722
refl 9301
law 9724
subst 9713 9301 168 9723 9725
subst 9711 9301 9283 9712 9726
refl 2359
law 9728
subst 9710 168 9283 9727 9729
subst 9688 9689 9569 9709 9730
refl 9685
law 9732
subst 9687 2359 9569 9731 9733
* 1 9558
= 9559 9735
subst 9736 283 7500 7725 9562
subst 9568 9685 9570 9734 9737
subst 9568 9570 9566 9684 9738
subst 9567 9557 9566 9739 9562
+ 5 7331
* 9283 9741
+ 17 7356
* 7500 9743
= 9744 1
+ 7355 9059
+ 9741 9746
+ 7333 9158
+ 9743 9748
= 9749 1
+ 7331 9746
+ 5 9751
+ 7356 9748
+ 17 9753
= 9754 25
= 9753 1
+ 7355 9590
+ 7356 9158
+ 7333 9758
= 9759 8756
refl 9757
law 9761
subst 9760 9590 9564 9594 9762
+ 7356 8756
+ 7333 8724
= 9764 9765
+ 7471 8
+ 7471 1
+ 5 9768
= 9767 9769
all 9770
spec 34 7331 1098
spec 9771 7355 9772
spec 9766 9059 9773
subst 9756 9757 9565 9763 9774
refl 9752
law 9776
subst 9755 9751 9565 9775 9777
+ 9743 1
+ 17 8724
= 9779 9780
spec 6609 7331 6610
spec 9781 9746 9782
subst 9750 9752 9566 9778 9783
* 51 9741
* 17 9741
+ 9785 9786
* 51 9743
* 112 9743
+ 9788 9789
= 9790 1
+ 9741 9786
+ 9743 9789
= 9793 9779
= 9789 1
+ 69 9194
* 112 7356
+ 348 9797
= 9798 1
+ 7355 9194
+ 7333 9797
= 9801 8756
= 9797 1
* 7355 112
spec 8825 112 8826
* 348 127
= 9806 2626
refl 9204
law 9808
subst 9807 69 7355 8960 9809
= 1 9806
spec 9102 112 9103
subst 9811 9204 9194 9812 9809
subst 9803 9204 9804 9810 9813
subst 9803 9804 9059 9805 9814
refl 9800
law 9816
subst 9802 9194 9059 9815 9817
+ 1 9797
= 9798 9819
refl 9796
law 9821
subst 9820 69 7355 8960 9822
subst 9799 9800 9746 9818 9823
* 112 25
+ 348 238
= 9825 9826
spec 7558 5 7559
spec 9827 7331 9828
subst 9795 9796 9746 9824 9829
refl 9792
law 9831
subst 9794 9786 9746 9830 9832
+ 1 9789
= 9790 9834
= 9788 1
+ 7170 8862
* 51 7356
+ 1520 9838
= 9839 1
+ 5 8862
+ 17 9838
= 9842 25
spec 56 7331 1098
refl 9841
law 9845
subst 9843 8862 7331 9844 9846
+ 1 9838
= 9839 9848
refl 9837
law 9850
subst 9849 7170 5 8148 9851
subst 9840 9841 9741 9847 9852
spec 8155 7331 8161
subst 9836 9837 9741 9853 9854
refl 9787
law 9856
subst 9835 9785 9741 9855 9857
subst 9791 9792 9747 9833 9858
spec 9706 9741 9707
subst 9745 9787 9747 9859 9860
subst 9745 9747 9566 9784 9861
* 9283 2373
* 7500 9402
= 9864 8235
= 9402 1
* 7500 5
* 6850 17
= 9868 1
+ 7170 148
+ 1520 146
= 9871 1
+ 5 148
+ 17 146
= 9874 25
refl 9873
law 9876
subst 9875 148 7331 8088 9877
+ 1 146
= 9871 9879
refl 9870
law 9881
subst 9880 7170 5 8148 9882
subst 9872 9873 9741 9878 9883
spec 8256 5 8257
subst 9869 9870 9741 9884 9885
= 9402 870
refl 2373
law 9888
subst 9887 283 7500 7725 9889
subst 9866 9867 9741 9886 9890
refl 9863
law 9892
subst 9865 2373 9741 9891 9893
* 1 9402
= 9554 9895
refl 9548
law 9897
subst 9896 168 9283 9727 9898
subst 9556 9863 9742 9894 9899
subst 9556 9742 9566 9862 9900
subst 9556 9566 9557 9740 9901
subst 9556 9557 4391 9563 9902
subst 9555 9548 4391 9903 9898
* 4863 1
= 9905 9428
= 1 9551
= 9551 1
* 512 283
* 9909 4391
* 519 561
* 9911 4863
* 1 4863
= 9912 9913
* 519 1
= 9915 9485
spec 66 512 1098
spec 9916 283 9917
refl 9910
law 9919
subst 9914 9909 4391 9918 9920
= 1 9912
* 9911 1
* 519 571
= 9923 9924
* 1902 1
* 690 59
= 9926 9927
all 9928
spec 86 512 1098
spec 9929 283 9930
spec 9925 4391 9931
subst 9922 9910 9549 9932 9920
subst 9908 9910 9371 9921 9933
refl 9549
law 9935
subst 9907 9549 9371 9934 9936
refl 9372
law 9938
subst 9906 9371 9549 9937 9939
subst 9553 4391 9548 9904 9940
* 9402 1
* 4753 9942
* 9554 9915
= 9943 9944
* 6331 59
* 690 1
* 568 9947
= 9946 9948
all 9949
* 5480 59
* 3970 70
= 9951 9952
all 9953
all 9954
spec 354 168 1098
spec 9955 512 9956
spec 9950 2373 9957
spec 9945 9411 9958
subst 9547 9550 9372 9941 9959
refl 9432
law 9961
subst 9546 9432 9372 9960 9962
refl 9426
law 9964
subst 9545 9372 9432 9963 9965
subst 9431 9434 9417 9543 9966
+ 9423 1
= 9424 9968
refl 9422
law 9970
subst 9969 9370 9373 1098 9971
subst 9425 9426 9417 9967 9972
+ 9404 1
* 4864 9974
+ 9423 9521
= 9975 9976
* 751 8
+ 9393 9527
= 9978 9979
all 9980
spec 74 4392 1098
spec 9981 9412 9982
spec 9977 1 9983
subst 9420 9422 9417 9973 9984
mp 9418 9419 9985
intro 9986
mp 9410 9414 9987
intro 9988
mp 9401 1098 9989
intro 9990
gen 9991
mp 9376 9392 9992
intro 9993
dne 9994
mp 9369 1098 9995
intro 9996
gen 9997
mp 9262 9360 9998
intro 9999
dne 10000
mp 9259 1098 10001
intro 10002
gen 10003
mp 378 1098 10004
intro 10005
dne 10006
intro 10007
intro 10008
intro 10009
intro 10010
gen 10011
gen 10012
gen 10013
gen 10014
mp 401 9249 10015
intro 10016
* 890 69
= 10018 1
* 112 83
* 112 69
* 127 10021
= 10022 1
* 112 7660
* 146 148
= 1 10025
spec 9625 70 9626
refl 350
law 10028
subst 10026 350 10024 10027 10029
= 10022 1787
= 10021 1
* 17 148
= 1 10033
= 10033 1
= 10033 70
refl 7660
law 10037
subst 10036 70 870 8811 10038
subst 10035 9192 9055 9213 10039
subst 10034 7660 9055 10040 10038
* 17 64
= 9595 1
* 1 69
= 9604 59
refl 10044
law 10046
subst 10045 69 7355 8960 10047
* 870 5
spec 8803 5 8804
* 70 5
= 9616 870
refl 10051
law 10053
subst 10052 70 870 8811 10054
= 1 9616
spec 3803 5 8816
subst 10056 10051 10042 10057 10054
subst 10043 10051 10049 10055 10058
subst 10043 10049 10044 10050 10059
subst 10043 10044 9055 10048 10060
= 10021 238
refl 83
law 10063
subst 10062 59 64 8784 10064
subst 10032 10042 9055 10061 10065
subst 10032 9055 7660 10041 10066
refl 10020
law 10068
subst 10031 83 7660 10067 10069
subst 10023 10024 350 10030 10070
spec 8062 59 8065
subst 10019 10020 350 10071 10072
gen 10073
gen 10074
gen 10075
gen 10076
mp 355 10017 10077
intro 10078
spec 337 1 1098
mp 229 10080 1098
* 17 8690
s 10082
= 2362 10083
imp 10084 89
all 10085
imp 10086 89
s 59
* 6 10088
= 10089 341
spec 10085 10088 1098
s 64
* 193 10092
* 1 1
* 1 10094
s 10095
= 10093 10096
subst 5043 5 193 1098 5045
s 6
* 6 5
s 10100
* 10099 10101
= 10102 1
+ 10094 10095
+ 10094 10104
+ 10094 10105
+ 1 10106
+ 1 10107
+ 1 10108
+ 51 10109
+ 51 10110
* 193 193
* 193 10112
s 10113
* 6 6
* 6 10115
s 10116
= 1 10117
= 10117 1
+ 10110 51
+ 339 340
+ 339 10121
+ 339 10122
+ 5 10123
+ 5 10124
+ 5 10125
+ 51 10126
+ 10127 51
= 10128 1
+ 10109 51
+ 51 10130
+ 10126 51
+ 51 10132
= 10133 216
= 10132 1
+ 51 10108
+ 1 10136
spec 8191 10108 8193
+ 10108 51
+ 1 10139
+ 10125 51
+ 5 10141
= 10142 8
= 10141 1
+ 51 10107
+ 1 10145
spec 8191 10107 8193
+ 10107 51
+ 1 10148
+ 10124 51
+ 5 10150
= 10151 8
= 10150 1
+ 51 10106
+ 1 10154
spec 8191 10106 8193
+ 10106 51
+ 1 10157
+ 10123 51
+ 5 10159
= 10160 8
= 10159 1
+ 51 10105
+ 10094 10163
+ 339 216
+ 339 1
+ 51 10166
= 10165 10167
+ 8690 8
+ 8690 1
+ 5 10170
= 10169 10171
all 10172
spec 34 10094 1098
spec 10173 51 10174
spec 10168 10105 10175
+ 10105 51
+ 10094 10177
+ 10122 51
+ 339 10179
= 10180 10166
= 10179 1
+ 51 10104
+ 10094 10183
spec 10168 10104 10175
+ 10104 51
+ 10094 10186
+ 10121 51
+ 339 10188
= 10189 10166
= 10188 1
+ 51 10095
+ 10094 10192
spec 10168 10095 10175
+ 10095 51
+ 10094 10195
+ 340 51
+ 339 10197
= 10198 10166
+ 340 1
+ 1 340
= 10200 10201
spec 15 10095 1098
spec 10202 51 10203
refl 10196
law 10205
subst 10199 10195 10192 10204 10206
+ 10121 1
+ 339 10200
= 10208 10209
+ 8690 5
+ 10211 1
= 10212 10169
all 10213
spec 23 10094 1098
spec 10214 10095 10215
spec 10210 51 10216
subst 10191 10196 10193 10207 10217
subst 10191 10193 10183 10194 10218
refl 10187
law 10220
subst 10190 10186 10183 10219 10221
+ 10122 1
+ 339 10208
= 10223 10224
spec 10214 10104 10215
spec 10225 51 10226
subst 10182 10187 10184 10222 10227
subst 10182 10184 10163 10185 10228
refl 10178
law 10230
subst 10181 10177 10163 10229 10231
+ 10123 1
+ 339 10223
= 10233 10234
spec 10214 10105 10215
spec 10235 51 10236
subst 10162 10178 10164 10232 10237
subst 10162 10164 10154 10176 10238
refl 10158
law 10240
subst 10161 10157 10154 10239 10241
+ 10124 1
+ 5 10233
= 10243 10244
spec 22 10106 6651
spec 10245 51 10246
subst 10153 10158 10155 10242 10247
subst 10153 10155 10145 10156 10248
refl 10149
law 10250
subst 10152 10148 10145 10249 10251
+ 10125 1
+ 5 10243
= 10253 10254
spec 22 10107 6651
spec 10255 51 10256
subst 10144 10149 10146 10252 10257
subst 10144 10146 10136 10147 10258
refl 10140
law 10260
subst 10143 10139 10136 10259 10261
+ 10126 1
+ 5 10253
= 10263 10264
spec 22 10108 6651
spec 10265 51 10266
subst 10135 10140 10137 10262 10267
subst 10135 10137 10110 10138 10268
refl 10131
law 10270
subst 10134 10130 10110 10269 10271
+ 10127 1
+ 51 10263
= 10273 10274
spec 8739 10109 8740
spec 10275 51 10276
subst 10129 10131 10111 10272 10277
s 10110
= 1 10128
+ 10110 0
s 10281
+ 10127 0
s 10283
= 10284 193
add0 10110
law 10286
refl 10282
law 10288
subst 10285 10281 10110 10287 10289
addS 10110 0
law 10291
subst 10129 10282 10279 10290 10292
refl 10120
law 10294
subst 10280 10120 10279 10293 10295
= 10117 193
= 10116 1
+ 1 10094
+ 1 10299
+ 51 10300
* 216 10301
+ 5 339
+ 5 10303
+ 51 10304
* 1541 10305
= 10306 1
+ 1 10105
+ 10301 10308
+ 5 10122
+ 10305 10310
= 10311 1
+ 10300 10308
+ 51 10313
+ 10304 10310
+ 51 10315
= 10316 216
= 10315 1
+ 10299 10308
+ 1 10319
+ 10303 10310
+ 5 10321
= 10322 8
= 10321 1
+ 10094 10308
+ 1 10325
+ 339 10310
+ 5 10327
= 10328 8
+ 339 8
+ 5 10166
= 10330 10331
spec 10173 1 10174
spec 10332 10105 10333
refl 10326
law 10335
subst 10329 10325 10107 10334 10336
+ 10303 1
= 10338 10331
spec 22 10094 6651
spec 10339 10308 10340
subst 10324 10326 10108 10337 10341
refl 10320
law 10343
subst 10323 10319 10108 10342 10344
+ 10304 1
+ 5 10338
= 10346 10347
spec 22 10299 6651
spec 10348 10308 10349
subst 10318 10320 10109 10345 10350
refl 10314
law 10352
subst 10317 10313 10109 10351 10353
+ 10305 1
+ 51 10346
= 10355 10356
spec 8739 10300 8740
spec 10357 10308 10358
subst 10312 10314 10110 10354 10359
* 51 10301
* 1 10301
+ 10361 10362
* 51 10305
* 5 10305
+ 10364 10365
= 10366 1
+ 10301 10362
+ 10305 10365
= 10369 10355
= 10365 1
* 1 10300
+ 52 10372
* 5 10304
+ 6702 10374
= 10375 1
+ 1 10372
+ 5 10374
= 10378 8
= 10374 1
* 1 10299
+ 10094 10381
* 5 10303
+ 339 10383
= 10384 10166
* 5 8
+ 339 59
= 10386 10387
spec 73 1 6756
spec 10388 10094 10389
refl 10382
law 10391
subst 10385 10381 10104 10390 10392
spec 10388 10299 10389
subst 10380 10382 10105 10393 10394
refl 10377
law 10396
subst 10379 10372 10105 10395 10397
+ 1 10374
= 10375 10399
refl 10373
law 10401
subst 10400 52 1 6764 10402
subst 10376 10377 10308 10398 10403
spec 6771 10300 6772
subst 10371 10373 10308 10404 10405
refl 10368
law 10407
subst 10370 10362 10308 10406 10408
+ 1 10365
= 10366 10410
= 10364 1
* 51 10300
+ 8859 10413
* 51 10304
+ 8859 10415
= 10416 1
+ 51 10413
+ 51 10415
= 10419 216
= 10415 1
* 51 10299
+ 55 10422
* 51 10303
+ 7170 10424
= 10425 1
+ 1 10422
+ 5 10424
= 10428 8
= 10424 1
* 51 10094
+ 55 10431
* 51 339
+ 7170 10433
= 10434 1
+ 1 10431
+ 5 10433
= 10437 8
spec 56 10094 1098
refl 10436
law 10440
subst 10438 10431 10094 10439 10441
+ 1 10433
= 10434 10443
refl 10432
law 10445
subst 10444 55 1 7263 10446
subst 10435 10436 10299 10442 10447
spec 8159 1 8160
spec 8158 10094 10449
subst 10430 10432 10299 10448 10450
refl 10427
law 10452
subst 10429 10422 10299 10451 10453
+ 1 10424
= 10425 10455
refl 10423
law 10457
subst 10456 55 1 7263 10458
subst 10426 10427 10300 10454 10459
spec 8158 10299 10449
subst 10421 10423 10300 10460 10461
refl 10418
law 10463
subst 10420 10413 10300 10462 10464
+ 1 10415
= 10416 10466
refl 10414
law 10468
subst 10467 8859 51 8874 10469
subst 10417 10418 10301 10465 10470
spec 8881 10300 8882
subst 10412 10414 10301 10471 10472
refl 10363
law 10474
subst 10411 10361 10301 10473 10475
subst 10367 10368 10309 10409 10476
spec 1545 1 1546
spec 1544 10301 10478
subst 10307 10363 10309 10477 10479
subst 10307 10309 10110 10360 10480
* 216 10112
* 1541 10115
= 10483 1542
= 10115 1
* 216 216
* 1541 1541
= 10487 1
+ 216 10299
spec 8738 10299 9327
* 1 216
+ 8879 10491
* 51 1541
* 5 1541
+ 10493 10494
= 10495 1
+ 216 10491
+ 1541 10494
= 10498 8737
= 10494 1
+ 52 10094
+ 6702 339
+ 1 339
= 10502 10503
refl 10501
law 10505
subst 10504 52 1 6764 10506
spec 6771 1 6772
subst 10500 10501 10299 10507 10508
refl 10497
law 10510
subst 10499 10491 10299 10509 10511
+ 1 10494
= 10495 10513
= 10493 1
+ 8859 7170
= 10516 1
+ 51 55
+ 51 7170
= 10519 216
refl 10518
law 10521
subst 10520 55 1 7263 10522
+ 1 7170
= 10516 10524
refl 8880
law 10526
subst 10525 8859 51 8874 10527
subst 10517 10518 216 10523 10528
spec 8881 1 8882
subst 10515 8880 216 10529 10530
refl 10492
law 10532
subst 10514 8879 216 10531 10533
subst 10496 10497 10489 10512 10534
spec 1544 216 10478
subst 10488 10492 10489 10535 10536
subst 10488 10489 10301 10490 10537
* 216 193
* 1541 6
= 10540 1542
refl 10539
law 10542
subst 10541 193 216 9349 10543
* 1 6
= 10115 10545
refl 10112
law 10547
subst 10546 193 216 9349 10548
subst 10485 10539 10486 10544 10549
subst 10485 10486 10301 10538 10550
refl 10482
law 10552
subst 10484 10112 10301 10551 10553
* 1 10115
= 10116 10555
refl 10113
law 10557
subst 10556 193 216 9349 10558
subst 10298 10482 10302 10554 10559
subst 10298 10302 10110 10481 10560
refl 10114
law 10562
subst 10297 10113 10110 10561 10563
subst 10119 10279 10120 10296 10564
subst 10119 10120 10111 10278 10565
subst 10118 10114 10111 10566 10563
+ 51 216
+ 51 10299
* 10568 10569
+ 51 1541
+ 51 10303
* 10571 10572
= 10573 1
+ 1 10308
+ 51 10575
+ 10569 10576
+ 5 10310
+ 51 10578
+ 10572 10579
= 10580 1
+ 10299 10576
+ 51 10582
+ 10303 10579
+ 51 10584
= 10585 216
= 10584 1
+ 10094 10576
+ 1 10588
+ 339 10579
+ 5 10590
= 10591 8
= 10590 1
+ 10094 10575
+ 51 10594
+ 339 10578
+ 51 10596
= 10597 216
= 10596 1
spec 10332 10308 10333
subst 10599 10326 10108 10337 10600
refl 10595
law 10602
subst 10598 10594 10108 10601 10603
spec 10168 10575 10175
subst 10593 10595 10136 10604 10605
refl 10589
law 10607
subst 10592 10588 10136 10606 10608
spec 10339 10576 10340
subst 10587 10589 10137 10609 10610
subst 10587 10137 10110 10138 10611
refl 10583
law 10613
subst 10586 10582 10110 10612 10614
+ 10572 1
+ 51 10338
= 10616 10617
spec 8739 10299 8740
spec 10618 10576 10619
subst 10581 10583 10111 10615 10620
* 51 10569
* 216 10569
+ 10622 10623
* 51 10572
* 1541 10572
+ 10625 10626
= 10627 1
+ 10569 10623
+ 10572 10626
= 10630 10616
= 10626 1
+ 1 10104
+ 10569 10633
+ 5 10121
+ 10572 10635
= 10636 1
+ 10299 10633
+ 51 10638
+ 10303 10635
+ 51 10640
= 10641 216
= 10640 1
+ 10094 10633
+ 1 10644
+ 339 10635
+ 5 10646
= 10647 8
spec 10332 10104 10333
refl 10645
law 10650
subst 10648 10644 10308 10649 10651
spec 10339 10633 10340
subst 10643 10645 10575 10652 10653
refl 10639
law 10655
subst 10642 10638 10575 10654 10656
spec 10618 10633 10619
subst 10637 10639 10576 10657 10658
* 1 10569
+ 10622 10660
* 5 10572
+ 10625 10662
= 10663 1
+ 10569 10660
+ 10572 10662
= 10666 10616
= 10662 1
+ 52 10381
+ 6702 10383
= 10670 1
+ 1 10381
+ 5 10383
= 10673 8
refl 10672
law 10675
subst 10674 10381 10104 10390 10676
+ 1 10383
= 10670 10678
refl 10669
law 10680
subst 10679 52 1 6764 10681
subst 10671 10672 10633 10677 10682
spec 6771 10299 6772
subst 10668 10669 10633 10683 10684
refl 10665
law 10686
subst 10667 10660 10633 10685 10687
+ 1 10662
= 10663 10689
= 10625 1
+ 8859 10422
+ 8859 10424
= 10693 1
+ 51 10422
+ 51 10424
= 10696 216
refl 10695
law 10698
subst 10697 10422 10299 10451 10699
= 10693 10455
refl 10692
law 10702
subst 10701 8859 51 8874 10703
subst 10694 10695 10569 10700 10704
spec 8881 10299 8882
subst 10691 10692 10569 10705 10706
refl 10661
law 10708
subst 10690 10622 10569 10707 10709
subst 10664 10665 10634 10688 10710
spec 1544 10569 10478
subst 10632 10661 10634 10711 10712
subst 10632 10634 10576 10659 10713
refl 10629
law 10715
subst 10631 10623 10576 10714 10716
+ 1 10626
= 10627 10718
refl 10624
law 10720
subst 10719 10622 10569 10707 10721
subst 10628 10629 10577 10717 10722
* 10571 1
+ 55 1542
= 10724 10725
spec 1545 216 1546
spec 10726 10569 10727
subst 10574 10624 10577 10723 10728
subst 10574 10577 10111 10621 10729
* 193 1
s 10731
* 10568 10732
* 10571 10101
= 10734 10724
= 10101 1
+ 10299 51
+ 10303 51
= 10738 1
+ 51 10094
+ 1 10740
spec 8191 10094 8193
+ 10094 51
+ 1 10743
+ 339 51
+ 5 10745
= 10746 8
= 10166 10503
spec 15 10094 1098
spec 10748 51 10749
refl 10744
law 10751
subst 10747 10743 10740 10750 10752
spec 10339 51 10340
subst 10739 10744 10741 10753 10754
subst 10739 10741 10569 10742 10755
s 10299
= 1 10738
+ 10299 0
s 10759
+ 10303 0
s 10761
= 10762 193
add0 10299
law 10764
refl 10760
law 10766
subst 10763 10759 10299 10765 10767
addS 10299 0
law 10769
subst 10739 10760 10757 10768 10770
refl 10737
law 10772
subst 10758 10737 10757 10771 10773
= 10101 193
= 10100 1
* 216 1
* 1541 5
= 10778 1
+ 55 10094
+ 7170 339
= 10781 10503
refl 10780
law 10783
subst 10782 55 1 7263 10784
spec 1544 1 10478
subst 10779 10780 10299 10785 10786
= 10100 64
refl 10731
law 10789
subst 10788 193 216 9349 10790
subst 10776 10777 10299 10787 10791
refl 10732
law 10793
subst 10775 10731 10299 10792 10794
subst 10736 10757 10737 10774 10795
subst 10736 10737 10569 10756 10796
refl 10733
law 10798
subst 10735 10732 10569 10797 10799
* 1 10101
= 10102 10801
s 193
= 10099 1
+ 216 51
+ 1541 51
= 10806 1
+ 51 9331
+ 51 9299
= 10809 216
refl 10808
law 10811
subst 10810 9331 216 9333 10812
spec 8738 51 9327
subst 10807 10808 10568 10813 10814
s 216
= 1 10806
+ 216 0
s 10818
+ 1541 0
s 10820
= 10821 193
add0 216
law 10823
refl 10819
law 10825
subst 10822 10818 216 10824 10826
addS 216 0
law 10828
subst 10807 10819 10816 10827 10829
refl 10805
law 10831
subst 10817 10805 10816 10830 10832
= 10099 193
refl 10803
law 10835
subst 10834 193 216 9349 10836
subst 10804 10816 10805 10833 10837
subst 10804 10805 10568 10815 10838
* 10803 10732
refl 10840
law 10841
subst 10802 10803 10568 10839 10842
subst 10103 10733 10570 10800 10843
subst 10103 10570 10111 10730 10844
subst 10103 10111 10114 10567 10845
subst 10097 193 5 10098 10846
mp 10090 10091 10847
intro 10848
mp 10087 1098 10849
intro 10850
gen 10851
mp 196 10081 10852
intro 10853
dne 10854
intro 10855
gen 10856
mp 347 10079 10857
intro 10858
spec 198 1 1098
spec 1717 1 1718
mp 229 10861 1098
subst 2050 1 0 1098 2059
mp 1715 10862 10863
intro 10864
mp 192 10860 10865
intro 10866
gen 10867
mp 338 10859 10868
intro 10869
imp 316 89
all 10871
= 5289 17
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 616 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
* 193 5
spec 300 10883 1098
spec 10882 17 10884
imp 624 89
all 10886
imp 10887 89
spec 10886 1 1098
imp 5296 624
* 381 1
+ 10891 5
= 10892 512
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 4175 10897
imp 10898 89
imp 10899 4575
all 10900
= 309 519
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 307 10906
imp 10907 89
= 519 318
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 307 10913
imp 10914 89
imp 10908 10915
all 10916
all 10917
spec 329 112 1098
spec 10918 17 10919
spec 10901 5 10920
spec 10890 1 10921
mp 316 10922 1098
mp 325 10889 10923
intro 10924
mp 10888 1098 10925
intro 10926
gen 10927
mp 10872 10885 10928
intro 10929
dne 10930
gen 10931
gen 10932
gen 10933
mp 336 10870 10934
intro 10935
mp 315 1098 5431
intro 10937
dne 10938
mp 307 1098 10939
mp 313 1098 1098
intro 10941
intro 10942
mp 315 1098 10943
intro 10944
dne 10945
spec 464 1 1098
= 1 5444
subst 10948 309 127 1098 5452
subst 1859 309 318 5453 10949
mp 319 10947 10950
intro 10951
mp 466 1098 10952
intro 10953
gen 10954
mp 312 10946 10955
intro 10956
dne 10957
mp 322 10940 10958
intro 10959
intro 10960
gen 10961
gen 10962
gen 10963
gen 10964
mp 330 10936 10965
intro 10966
= 289 168
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 287 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 299 10977
all 10978
= 7 168
imp 10980 89
all 10981
imp 10982 89
+ 2362 5
= 10984 0
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 10983 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
ind 299
+ 58 0
= 10996 0
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 220 11001
imp 11002 89
spec 10992 0 1098
mp 220 1098 9264
* 193 0
+ 11006 0
= 11007 0
spec 10998 0 1098
* 6 0
+ 11010 0
= 11011 1
mul0 193
law 11013
add0 11006
law 11015
subst 11012 11006 0 11014 11016
mp 11008 11009 11017
intro 11018
mp 11000 11005 11019
intro 11020
mp 11003 11004 11021
intro 11022
mp 10994 10995 11023
+ 571 5
= 11025 283
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 8358 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
mp 293 1098 1098
intro 11036
intro 11037
mp 295 1098 11038
intro 11039
dne 11040
+ 5484 5
= 11042 561
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 8449 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
= 6 283
imp 11053 89
s 168
+ 11055 1
= 11056 561
imp 11057 89
all 11058
imp 11059 89
+ 571 168
= 11061 283
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 11060 11066
imp 11067 89
spec 11050 6 1098
imp 9298 89
+ 2643 1
= 11071 5
imp 11072 89
all 11073
imp 11074 89
imp 11070 11075
imp 2503 11076
spec 210 6 1098
spec 11077 283 11078
mp 4543 11079 1098
mp 11054 11080 1098
mp 11060 1098 11081
+ 288 6
= 11083 168
spec 11063 1 1098
+ 568 168
= 11086 1
s 289
s 5474
= 11089 193
refl 11088
law 11091
subst 11090 289 17 1098 11092
addS 288 5
law 11094
subst 11087 11088 168 11093 11095
mp 11084 11085 11096
intro 11097
mp 11065 11082 11098
intro 11099
mp 11068 11069 11100
intro 11101
mp 11052 1098 11102
intro 11103
+ 571 0
= 11105 283
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 2282 11110
imp 11111 89
spec 11050 0 1098
spec 220 112 1098
mp 2282 1098 11114
* 283 193
+ 11116 0
= 11117 168
spec 11107 193 1098
+ 5903 0
= 11120 1
+ 288 283
= 5747 1
+ 64 1
+ 64 168
= 11124 11125
= 1 561
= 1 168
refl 6
law 11129
subst 11128 6 283 1098 11130
refl 283
law 11132
subst 11127 283 6 11131 11133
+ 58 6
refl 11135
law 11136
subst 11126 6 283 11134 11137
subst 11123 11083 168 11096 11138
mulS 283 1
law 11140
add0 11116
law 11142
subst 11121 11116 11122 11141 11143
subst 11121 11122 168 11139 11144
mp 11118 11119 11145
intro 11146
mp 11109 11115 11147
intro 11148
mp 11112 11113 11149
intro 11150
mp 11052 1098 11151
intro 11152
mp 11054 11104 11153
intro 11154
dne 11155
mp 11052 1098 11156
intro 11157
gen 11158
mp 292 11041 11159
intro 11160
dne 11161
intro 11162
mp 295 1098 5636
intro 11164
dne 11165
mp 287 11163 11166
mp 11035 1098 11167
intro 11168
gen 11169
mp 298 1098 11170
intro 11171
dne 11172
intro 11173
gen 11174
mp 10979 11024 11175
gen 11176
mp 301 10967 11177
intro 11178
= 8 283
imp 11180 89
all 11181
imp 11182 89
imp 11183 268
imp 229 11184
all 11185
imp 11186 272
imp 11187 89
imp 11188 89
imp 229 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 280 11194
all 11195
= 8 0
imp 11197 89
all 11198
imp 11199 89
imp 11200 268
imp 229 11201
all 11202
imp 11203 200
imp 11204 89
imp 11205 89
imp 229 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
ind 280
= 59 168
imp 11213 89
all 11214
imp 11215 89
imp 11200 11216
imp 229 11217
all 11218
imp 102 89
imp 11219 11220
imp 11221 89
imp 11222 89
imp 220 11223
imp 11224 89
spec 11209 193 1098
= 216 0
imp 11227 89
all 11228
imp 11229 89
spec 181 0 1098
spec 1728 1 1729
spec 1727 0 11232
mp 229 11233 1098
mp 11200 11234 1098
mp 11230 11231 11235
intro 11236
dne 11237
intro 11238
intro 11239
gen 11240
mp 11219 1098 11241
mp 102 11242 5271
intro 11243
mp 11222 11005 11244
intro 11245
mp 11225 11226 11246
intro 11247
mp 11211 11212 11248
= 8 561
imp 11250 89
all 11251
imp 11252 89
imp 11253 268
imp 229 11254
all 11255
imp 635 89
imp 11256 11257
imp 11258 89
imp 11259 89
imp 229 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
* 5 168
= 216 11266
imp 11267 89
all 11268
imp 11269 89
* 17 283
= 59 11271
imp 11272 89
all 11273
imp 11274 89
imp 11183 11275
imp 229 11276
all 11277
= 113 11266
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 11278 11283
imp 11284 89
imp 11285 89
imp 11270 11286
imp 11287 89
spec 11263 10545 1098
spec 236 1 1098
spec 235 6 11290
mp 229 11291 1098
spec 220 5 1098
mp 1723 11292 11293
mp 11270 1098 11294
imp 11128 89
= 70 112
imp 11297 89
all 11298
imp 11299 89
= 70 148
imp 11301 89
all 11302
imp 11303 89
imp 11300 11304
spec 249 1 1098
spec 248 5 11306
spec 11305 168 11307
imp 363 416
imp 229 11309
spec 11310 1 1098
mp 229 11311 1098
spec 251 17 8568
spec 209 168 6010
mp 11183 11314 1098
mp 11296 11315 1098
mp 287 11313 11316
mp 264 11312 11317
mp 268 11308 11318
mp 11275 1098 11319
intro 11320
= 64 11266
spec 11273 5 1098
= 870 11271
subst 2050 1 168 1098 2059
* 1 283
= 288 11326
spec 66 168 1098
spec 11327 5 11328
subst 11324 168 1 11325 11329
mp 11322 11323 11330
intro 11331
mp 11275 1098 11332
intro 11333
mp 11296 11321 11334
intro 11335
dne 11336
intro 11337
intro 11338
gen 11339
mp 11278 1098 11340
= 8 11266
imp 11342 89
all 11343
imp 11344 89
spec 4318 1 4319
spec 6168 10545 11346
mp 121 11347 1098
spec 259 1 1098
spec 258 6 11349
mp 1723 11350 11293
mp 11345 11348 11351
mp 11282 11341 11352
intro 11353
mp 11285 11295 11354
intro 11355
mp 11288 11289 11356
intro 11357
intro 11358
mp 121 1098 1098
intro 11360
intro 11361
mp 273 1098 11362
intro 11363
dne 11364
mp 121 11359 11365
intro 11366
mp 271 1098 1098
intro 11368
intro 11369
mp 273 1098 11370
intro 11371
dne 11372
mp 271 11367 11373
intro 11374
mp 274 1098 1098
intro 11376
intro 11377
mp 276 1098 11378
intro 11379
dne 11380
mp 274 11375 11381
intro 11382
mp 276 1098 4504
intro 11384
dne 11385
mp 229 11383 11386
intro 11387
mp 277 11388 1098
mp 11265 1098 11389
intro 11390
gen 11391
mp 279 1098 11392
intro 11393
dne 11394
intro 11395
gen 11396
mp 11196 11249 11397
gen 11398
mp 282 11179 11399
intro 11400
+ 6705 1
= 11402 69
imp 11403 89
all 11404
imp 11405 89
= 25 6705
imp 11407 89
all 11408
imp 11409 89
= 113 7545
imp 11411 89
all 11412
imp 11413 89
+ 7545 1
= 11415 5
imp 11416 89
all 11417
imp 11418 89
imp 11419 121
imp 11414 11420
spec 6169 6702 6170
spec 11421 59 11422
= 5 6702
spec 6017 6702 6018
= 1 6705
refl 6702
law 11427
subst 11426 6702 5 6728 11428
mp 11424 11425 11429
mp 11410 11423 11430
= 11415 148
imp 11432 89
all 11433
imp 11434 89
imp 229 11435
imp 8380 11436
= 147 900
imp 11438 89
all 11439
imp 11440 89
imp 108 11441
imp 6218 11442
all 11443
+ 1815 1
= 11445 148
imp 11446 89
all 11447
imp 11448 89
imp 108 11449
imp 2329 11450
all 11451
all 11452
spec 157 5 1098
spec 11453 5 11454
spec 11444 51 11455
spec 11437 1 11456
mp 4535 11457 4537
mp 229 11458 1098
mp 11406 11431 11459
intro 11460
gen 11461
gen 11462
mp 260 11401 11463
intro 11464
+ 9301 1
= 11466 9299
imp 11467 89
all 11468
imp 11469 89
= 7423 18
imp 11471 89
all 11472
imp 11473 89
imp 11474 6166
all 11475
spec 166 5 1098
spec 11476 1 11477
spec 164 51 11478
= 169 9299
imp 11480 89
all 11481
imp 11482 89
= 11466 168
imp 11484 89
all 11485
imp 11486 89
+ 7707 1
= 11488 283
imp 11489 89
all 11490
imp 11491 89
= 11488 5
imp 11493 89
all 11494
imp 11495 89
imp 2503 11496
imp 11492 11497
+ 6875 1
= 11499 17
imp 11500 89
all 11501
imp 11502 89
= 11499 5
imp 11504 89
all 11505
imp 11506 89
imp 108 11507
imp 11503 11508
all 11509
spec 125 9299 1098
spec 11510 6 11511
spec 11498 9331 11512
= 9299 6
imp 9303 11496
spec 110 9299 1098
spec 11515 6 11516
subst 11128 6 1541 9320 11130
subst 9303 1541 6 11518 9300
mp 11514 11517 11519
mp 11487 11513 11520
= 7 9299
imp 11522 89
all 11523
imp 11524 89
imp 186 2503
imp 2346 11526
spec 4605 193 4606
spec 11527 9331 11528
mp 173 11529 1098
= 193 9331
imp 9330 186
spec 110 193 1098
spec 11532 9331 11533
subst 9334 9331 216 9333 9347
subst 9330 216 9331 11535 9349
mp 11531 11534 11536
mp 11525 11530 11537
mp 11483 11521 11538
mp 11470 11479 11539
intro 11540
gen 11541
gen 11542
mp 253 11465 11543
intro 11544
= 1787 348
imp 11546 89
all 11547
imp 11548 89
* 112 64
= 11550 69
spec 11547 64 1098
* 127 7355
= 11553 1
* 238 5
* 900 17
= 11556 870
refl 11555
law 11558
subst 11557 238 17 1098 11559
= 1 11556
spec 8063 1 8064
spec 7590 5 11562
subst 11561 11555 11550 11563 11559
subst 11554 11555 69 11560 11564
mp 11551 11552 11565
intro 11566
mp 11549 1098 11567
intro 11568
gen 11569
mp 241 1098 11570
intro 11571
dne 11572
intro 11573
gen 11574
gen 11575
gen 11576
mp 250 11545 11577
intro 11578
+ 8859 1
= 11580 69
imp 11581 89
all 11582
imp 11583 89
= 216 8859
imp 11585 89
all 11586
imp 11587 89
= 11580 5
imp 11589 89
all 11590
imp 11591 89
imp 11592 229
imp 11588 11593
spec 1728 8859 1729
spec 11594 59 11595
= 51 8859
imp 2758 229
spec 110 51 1098
spec 11598 8859 11599
= 1 8859
refl 8859
law 11602
subst 11601 8859 51 8874 11603
mp 11597 11600 11604
mp 11588 11596 11605
= 11580 148
imp 11607 89
all 11608
imp 11609 89
imp 229 11610
imp 493 11611
= 6229 900
imp 11613 89
all 11614
imp 11615 89
imp 108 11616
imp 359 11617
all 11618
spec 6244 5 6245
spec 11619 51 11620
spec 11612 1 11621
mp 225 11622 1098
mp 229 11623 1098
mp 11584 11606 11624
intro 11625
intro 11626
gen 11627
gen 11628
mp 237 11579 11629
intro 11630
gen 1736
mp 221 11631 11632
intro 11633
spec 4605 1 4606
spec 8335 5 11635
spec 5012 1 5013
mp 108 11637 1098
mp 187 11638 1098
mp 186 11636 11639
mp 204 11640 1098
mp 4591 4592 11641
intro 11642
dne 11643
intro 11644
intro 11645
gen 11646
gen 11647
mp 215 11634 11648
intro 11649
mp 192 10860 1098
= 562 112
imp 11652 89
all 11653
imp 11654 89
spec 11653 1 1098
+ 561 5
= 11657 1
= 1 133
refl 135
law 11660
subst 11659 135 17 1098 11661
subst 985 17 135 11662 1747
= 11657 128
+ 51 4325
+ 112 193
+ 127 6
= 1 11667
= 11667 1
+ 112 216
+ 127 1541
= 11671 1
+ 51 113
+ 51 4112
= 11674 216
spec 7100 1 7101
refl 11673
law 11677
subst 11675 113 4325 11676 11678
+ 127 216
+ 51 128
= 11680 11681
spec 7112 51 7113
spec 11682 1 11683
subst 11672 11673 11665 11679 11684
= 11667 128
refl 11666
law 11687
subst 11686 193 216 9349 11688
subst 11669 11670 11665 11685 11689
subst 11668 11666 11665 11690 11688
+ 7500 1
+ 6850 5
= 11693 1
+ 6850 1
= 11695 11681
spec 8739 112 8740
spec 11696 1 11697
subst 11694 11673 11665 11679 11698
= 11657 13
refl 665
law 11701
subst 11700 283 7500 7725 11702
subst 11658 11692 11665 11699 11703
subst 11658 11665 11666 11691 11704
subst 11664 193 5 10098 11705
subst 11658 135 17 11663 11706
mp 8330 11656 11707
intro 11708
mp 11655 1098 11709
intro 11710
gen 11711
mp 196 11651 11712
intro 11713
dne 11714
mp 8333 1098 11715
intro 11716
= 112 113
= 1 7711
refl 9306
law 11720
subst 11719 9306 17 9717 11721
subst 11718 0 1 10863 11722
subst 2159 25 5 1098 11723
mp 37 1098 11724
intro 11725
dne 11726
mp 8333 1098 11727
intro 11728
mp 192 11717 11729
intro 11730
dne 11731
mp 8333 1098 11732
intro 11733
gen 11734
mp 107 1098 11735
intro 11736
dne 11737
intro 11738
intro 11739
gen 11740
gen 11741
mp 211 11650 11742
intro 11743
imp 186 89
= 8 168
imp 11746 89
all 11747
imp 11748 89
imp 11745 11749
all 11750
imp 206 11751
all 11752
imp 97 89
imp 11754 11200
all 11755
ind 206
mp 97 1098 1735
intro 11758
dne 11759
intro 11760
gen 11761
mp 11756 11757 11762
= 25 283
imp 11764 89
all 11765
imp 11766 89
spec 175 1 1098
spec 174 17 11768
imp 11257 363
spec 11770 1 1098
imp 635 2308
spec 175 17 1098
spec 11772 1 11773
mp 121 11774 1098
subst 2286 193 5 10098 11775
mp 8333 1098 11776
intro 11777
mp 272 11771 11778
mp 264 11769 11779
subst 11253 193 5 10098 11780
mp 11767 1098 11781
intro 11782
gen 11783
mp 196 11651 11784
intro 11785
dne 11786
mp 11749 1098 11787
intro 11788
spec 97 6 1098
subst 11183 0 1 10863 11790
mp 11749 1098 11791
intro 11792
mp 192 11789 11793
intro 11794
dne 11795
intro 11796
gen 11797
intro 11798
gen 11799
mp 11753 11763 11800
mp 207 11744 11801
intro 11802
= 193 0
imp 11804 89
= 6 193
imp 11806 89
all 11807
imp 11808 89
imp 11805 11809
imp 198 11810
all 11811
= 0 0
imp 11813 89
= 0 193
imp 11815 89
all 11816
imp 11817 89
imp 11814 11818
ind 198
mp 11813 1098 1993
intro 11821
dne 11822
intro 11823
mp 11819 11820 11824
= 193 193
spec 11807 1 1098
refl 193
law 11828
mp 11826 11827 11829
intro 11830
intro 11831
intro 11832
gen 11833
mp 11812 11825 11834
mp 199 11803 11835
intro 11836
mp 186 11636 1098
spec 110 1 1098
spec 109 5 11839
subst 5043 5 1 1098 5045
mp 2050 11840 11841
mp 204 11838 11842
mp 4591 4592 11843
intro 11844
intro 11845
gen 11846
gen 11847
mp 190 11837 11848
intro 11849
nz 1
law 11851
+ 5 193
= 11853 9304
+ 1 6
= 11855 1576
= 6 0
imp 11856 11857
+ 1 168
= 11859 13
= 168 5
imp 11860 11861
all 11862
spec 46 193 1098
spec 11863 0 11864
spec 11858 5 11865
+ 17 6
= 11867 1
= 1 9306
refl 9304
law 11870
subst 11869 9304 5 9310 11871
subst 9282 5 9304 11872 1098
+ 17 1541
= 11874 1
+ 17 216
= 11876 9292
spec 6953 51 6954
spec 11877 1 11878
subst 11875 8190 9279 9290 11879
= 11867 25
refl 11853
law 11882
subst 11881 193 216 9349 11883
subst 11868 8189 9279 11880 11884
subst 11868 9279 7 9325 11885
subst 11868 7 9304 11873 11886
mp 11854 11866 11887
mp 11804 11852 11888
mp 89 1098 11889
intro 11890
gen 11891
mp 179 1098 11892
intro 11893
dne 11894
intro 11895
gen 11896
mp 182 11850 11897
intro 11898
spec 2344 1 1098
+ 283 5
= 11901 193
= 1 135
refl 25
law 11904
subst 11903 25 5 1098 11905
subst 5043 5 25 11906 5045
= 11901 1
+ 51 42
s 25
s 135
= 1 11911
= 11911 1
+ 42 51
+ 5 112
+ 11915 51
= 11916 1
+ 1 9283
spec 8191 17 8193
+ 1 9301
+ 5 7707
= 11921 8
refl 11920
law 11923
subst 11922 9301 9283 9712 11924
+ 11915 1
= 11926 6951
spec 22 17 6651
spec 11927 51 11928
subst 11917 11920 11918 11925 11929
subst 11917 11918 11909 11919 11930
s 42
= 1 11916
+ 42 0
s 11934
+ 11915 0
s 11936
= 11937 193
add0 42
law 11939
refl 11935
law 11941
subst 11938 11934 42 11940 11942
addS 42 0
law 11944
subst 11917 11935 11932 11943 11945
refl 11914
law 11947
subst 11933 11914 11932 11946 11948
= 11911 193
spec 4326 1 4327
refl 11910
law 11952
subst 11950 25 42 11951 11953
subst 11913 11932 11914 11949 11954
subst 11913 11914 11909 11931 11955
subst 11912 11910 11909 11956 11953
+ 7500 5
= 11958 1
+ 51 135
= 11960 216
refl 9292
law 11962
subst 11961 25 42 11951 11963
= 11692 11673
spec 8739 17 8740
spec 11965 1 11966
subst 11959 9292 11909 11964 11967
= 11901 13
refl 169
law 11970
subst 11969 168 9283 9727 11971
subst 11908 9291 11909 11968 11972
subst 11908 11909 11910 11957 11973
subst 11902 25 5 11907 11974
mp 170 11900 11975
intro 11976
mp 2346 1098 11977
intro 11978
gen 11979
mp 107 1098 11980
intro 11981
dne 11982
intro 11983
gen 11984
gen 11985
mp 176 11899 11986
intro 11987
spec 130 1 1098
+ 113 5
= 11990 18
= 7423 113
= 4112 112
imp 11992 11993
= 3940 8
= 3939 5
imp 11995 11996
all 11997
spec 40 113 1098
spec 11998 17 11999
spec 11994 5 12000
+ 4112 17
= 12002 1
+ 1 11915
+ 133 5
= 1 12005
= 12005 1
+ 17 127
+ 12008 5
= 12009 1
+ 5 4325
spec 32 112 6969
+ 17 4112
= 12013 25
refl 6951
law 12015
subst 12014 113 4325 11676 12016
+ 12008 1
+ 17 128
= 12018 12019
spec 6609 112 6610
spec 12020 1 12021
subst 12010 6951 12011 12017 12022
subst 12010 12011 12004 12012 12023
= 12005 13
spec 7100 5 7101
refl 159
law 12027
subst 12025 135 11915 12026 12028
subst 12007 11926 12004 12024 12029
subst 12006 159 12004 12030 12028
+ 4325 5
+ 5 127
+ 12033 17
= 12034 1
+ 1 135
+ 5 133
= 12037 8
refl 12036
law 12039
subst 12038 135 11915 12026 12040
+ 12033 1
= 12042 7121
spec 22 112 6651
spec 12043 5 12044
subst 12035 12036 12004 12041 12045
= 12002 42
refl 11990
law 12048
subst 12047 113 4325 11676 12049
subst 12003 12032 12004 12046 12050
subst 12003 12004 159 12031 12051
subst 12003 159 18 1098 12052
mp 11991 12001 12053
mp 114 11989 12054
intro 12055
mp 132 1098 12056
intro 12057
gen 12058
mp 162 1098 12059
intro 12060
dne 12061
intro 12062
gen 12063
gen 12064
gen 12065
mp 167 11988 12066
intro 12067
= 2138 146
imp 12069 89
all 12070
imp 12071 89
* 512 127
+ 12073 1
= 12074 2137
imp 12075 89
all 12076
imp 12077 89
+ 7331 1787
+ 2137 12079
= 12080 146
spec 12076 12079 1098
+ 7356 64
+ 12073 12083
= 12084 1550
= 1 6494
refl 475
law 12087
subst 12086 475 127 1098 12088
subst 2469 127 475 12089 2471
* 6494 5
+ 7356 12091
+ 12073 12092
* 6494 1
= 12093 12094
= 1 4112
refl 113
law 12097
subst 12096 113 17 1098 12098
subst 985 17 113 12099 1747
= 12093 1
+ 7331 7471
+ 2532 12102
+ 64 12103
* 475 113
* 6494 4112
= 1 12106
= 12106 1
+ 5 364
* 12109 4325
+ 17 512
* 12111 12033
= 12112 1
+ 64 7331
+ 2532 7471
+ 12114 12115
+ 7355 7356
* 127 512
+ 3012 12118
+ 12117 12119
= 12120 1
+ 7331 12115
+ 64 12122
+ 7356 12119
+ 7355 12124
= 12125 7374
+ 7356 6579
+ 3012 8724
= 12127 12128
spec 9771 2532 9772
spec 12129 7471 12130
refl 12123
law 12132
subst 12126 12122 12103 12131 12133
+ 12117 1
+ 7355 8724
= 12135 12136
spec 7491 7331 7492
spec 12137 12115 12138
subst 12121 12123 12104 12134 12139
* 5 4325
* 364 4325
+ 12141 12142
* 17 12033
* 512 12033
+ 12144 12145
= 12146 1
+ 12114 12142
+ 12117 12145
= 12149 12135
= 12145 1
+ 6865 2137
+ 1853 12073
= 12153 1
+ 2532 2137
+ 3012 12073
= 12156 6579
spec 7187 112 7188
refl 12155
law 12159
subst 12157 2137 7471 12158 12160
+ 1 12073
= 12153 12162
refl 12152
law 12164
subst 12163 6865 2532 7189 12165
subst 12154 12155 12115 12161 12166
* 512 8
+ 1853 7186
= 12168 12169
* 519 8
+ 1876 9915
= 12171 12172
all 12173
spec 74 364 1098
spec 12174 1 12175
spec 12170 112 12176
subst 12151 12152 12115 12167 12177
refl 12148
law 12179
subst 12150 12142 12115 12178 12180
+ 1 12145
= 12146 12182
= 12144 1
+ 59 7331
+ 69 7356
= 12186 9591
refl 12185
law 12188
subst 12187 59 64 8784 12189
spec 6719 1 6720
spec 72 112 12191
subst 12184 12185 12114 12190 12192
refl 12143
law 12194
subst 12183 12141 12114 12193 12195
subst 12147 12148 12116 12181 12196
* 12111 1
+ 70 7186
= 12198 12199
* 135 1
+ 238 59
= 12201 12202
all 12203
spec 80 5 1098
spec 12204 364 12205
spec 12200 4325 12206
subst 12113 12143 12116 12197 12207
subst 12113 12116 12104 12140 12208
* 12109 113
* 12111 4112
= 12211 12198
refl 12210
law 12213
subst 12212 113 4325 11676 12214
* 1 4112
= 12106 12216
spec 6812 5 6813
refl 12105
law 12219
subst 12217 475 12109 12218 12220
subst 12108 12210 12110 12215 12221
subst 12108 12110 12104 12209 12222
subst 12107 12105 12104 12223 12220
+ 2532 7331
+ 64 12225
+ 7471 12226
+ 3012 7356
+ 7355 12228
+ 12118 12229
= 12230 1
+ 7471 12225
+ 64 12232
+ 12118 12228
+ 7355 12234
= 12235 7374
= 12234 1
+ 7471 7331
+ 2532 12238
+ 12118 7356
+ 3012 12240
= 12241 6579
+ 12118 1
+ 1 12118
= 12243 12244
spec 15 7471 1098
spec 12245 7331 12246
refl 12239
law 12248
subst 12242 12238 12102 12247 12249
+ 12118 6579
+ 3012 12243
= 12251 12252
* 364 519
+ 12254 8
+ 12254 1
+ 5 12256
= 12255 12257
all 12258
spec 34 7471 1098
spec 12259 2532 12260
spec 12253 7331 12261
subst 12237 12239 12103 12250 12262
refl 12233
law 12264
subst 12236 12232 12103 12263 12265
+ 12118 7374
+ 7355 12243
= 12267 12268
spec 12259 64 12260
spec 12269 12225 12270
subst 12231 12233 12104 12266 12271
* 475 1
+ 7331 12273
+ 7471 12274
+ 12118 12092
= 12276 12243
= 12092 1
+ 64 2532
+ 7331 12279
+ 7355 3012
+ 7356 12281
= 12282 1
+ 7331 2532
+ 64 12284
+ 7356 3012
+ 7355 12286
= 12287 7374
spec 9592 2532 9593
refl 12285
law 12290
subst 12288 12284 12225 12289 12291
+ 7356 7374
= 12293 12136
spec 9771 64 9772
spec 12294 2532 12295
subst 12283 12285 12226 12292 12296
= 12092 8724
= 12091 1
* 12109 1
* 12111 5
= 12301 1
+ 59 6865
+ 69 1853
= 12304 1
+ 64 6865
+ 7355 1853
= 12307 7374
refl 12306
law 12309
subst 12308 6865 2532 7189 12310
= 12304 7193
refl 12303
law 12313
subst 12312 59 64 8784 12314
subst 12305 12306 12279 12311 12315
spec 12200 1 12206
subst 12302 12303 12279 12316 12317
= 12091 64
refl 12273
law 12320
subst 12319 475 12109 12218 12321
subst 12299 12300 12279 12318 12322
refl 12274
law 12324
subst 12298 12273 12279 12323 12325
subst 12278 12280 12226 12297 12326
refl 12275
law 12328
subst 12277 12274 12226 12327 12329
+ 1 12092
= 12093 12331
+ 2137 12274
refl 12333
law 12334
subst 12332 2137 7471 12158 12335
subst 12101 12275 12227 12330 12336
subst 12101 12227 12104 12272 12337
subst 12101 12104 12105 12224 12338
subst 12095 113 17 12100 12339
subst 12085 475 127 12090 12340
mp 12081 12082 12341
intro 12342
mp 12078 1098 12343
intro 12344
gen 12345
mp 116 1098 12346
intro 12347
dne 12348
mp 12072 1098 12349
intro 12350
gen 12351
mp 131 1098 12352
intro 12353
dne 12354
intro 12355
intro 12356
gen 12357
gen 12358
gen 12359
gen 12360
mp 158 12068 12361
intro 12362
+ 364 112
+ 12364 1
= 12365 133
imp 12366 89
all 12367
imp 12368 89
+ 512 127
+ 12370 1
= 12371 12364
imp 12372 89
all 12373
imp 12374 89
+ 12364 8
= 12376 133
spec 12373 8 1098
+ 12370 18
= 12379 4325
+ 6494 1
= 12379 12381
= 12379 1
+ 112 364
+ 5 12384
+ 1 12385
+ 475 113
+ 6494 4112
= 1 12388
= 12388 1
+ 12109 4325
+ 12111 12033
= 12392 1
+ 1 12384
+ 5 12394
spec 32 12384 6969
+ 364 4325
+ 5 12397
+ 512 12033
+ 17 12399
= 12400 25
= 12399 1
+ 1 12364
+ 5 12370
= 12404 8
spec 6812 112 6813
refl 12403
law 12407
subst 12405 12364 12384 12406 12408
+ 512 8
+ 5 2330
= 12410 12411
+ 519 8
+ 5 3728
= 12413 12414
all 12415
spec 34 364 1098
spec 12416 1 12417
spec 12412 112 12418
subst 12402 12403 12394 12409 12419
refl 12398
law 12421
subst 12401 12397 12394 12420 12422
+ 12111 1
+ 17 2330
= 12424 12425
spec 6609 364 6610
spec 12426 4325 12427
subst 12393 12398 12395 12423 12428
subst 12393 12395 12386 12396 12429
+ 12109 113
+ 12111 4112
= 12432 12424
refl 12431
law 12434
subst 12433 113 4325 11676 12435
+ 1 4112
= 12388 12437
refl 12387
law 12439
subst 12438 475 12109 12218 12440
subst 12390 12431 12391 12436 12441
subst 12390 12391 12386 12430 12442
subst 12389 12387 12386 12443 12440
+ 12384 13
+ 127 512
+ 12446 6660
= 12447 1
+ 1 12109
+ 112 12449
+ 5 12111
+ 127 12451
= 12452 1
+ 112 12109
+ 1 12454
+ 127 12111
+ 5 12456
= 12457 8
+ 127 25
= 12459 12019
spec 7112 5 7113
spec 12460 364 12461
refl 12455
law 12463
subst 12458 12454 12385 12462 12464
spec 7122 12109 7123
subst 12453 12455 12386 12465 12466
+ 364 13
+ 112 12468
+ 512 6660
+ 127 12470
= 12471 128
= 12470 1
+ 1 475
+ 5 6494
= 12475 8
refl 12474
law 12477
subst 12476 475 12109 12218 12478
spec 12412 5 12418
subst 12473 12474 12449 12479 12480
refl 12469
law 12482
subst 12472 12468 12449 12481 12483
+ 12446 1
+ 127 2330
= 12485 12486
+ 475 1
= 12488 7109
all 12489
spec 23 112 1098
spec 12490 364 12491
spec 12487 13 12492
subst 12448 12469 12450 12484 12493
subst 12448 12450 12386 12467 12494
+ 12384 8
+ 12446 18
= 12497 12485
refl 12496
law 12499
subst 12498 8 13 6911 12500
+ 1 18
= 12379 12502
refl 12376
law 12504
subst 12503 12364 12384 12406 12505
subst 12383 12496 12445 12501 12506
subst 12383 12445 12386 12495 12507
subst 12383 12386 12387 12444 12508
subst 12382 113 17 12100 12509
subst 12380 475 127 12090 12510
mp 12377 12378 12511
intro 12512
mp 12375 1098 12513
intro 12514
gen 12515
mp 116 1098 12516
intro 12517
dne 12518
mp 12369 1098 12519
intro 12520
gen 12521
mp 131 1098 12522
intro 12523
dne 12524
intro 12525
intro 12526
gen 12527
gen 12528
gen 12529
gen 12530
mp 145 12363 12531
intro 12532
= 7120 17
spec 2327 8 1098
+ 364 18
= 12536 1
= 12536 13
= 1 3939
subst 12539 4112 112 1098 4119
refl 112
law 12541
subst 8527 112 4112 12540 12542
+ 1 12033
+ 3939 5
= 1 12545
= 12545 1
+ 4322 5
= 12548 1
+ 5 2456
spec 32 127 6969
+ 17 475
= 12552 25
spec 6876 1 6877
refl 7121
law 12555
subst 12553 128 2456 12554 12556
+ 4322 1
+ 17 2325
= 12558 12559
spec 6609 127 6610
spec 12560 1 12561
subst 12549 7121 12550 12557 12562
subst 12549 12550 12544 12551 12563
= 12545 13
spec 6876 5 6877
refl 7423
law 12567
subst 12565 4112 12033 12566 12568
subst 12547 12042 12544 12564 12569
subst 12546 7423 12544 12570 12568
+ 127 13
+ 364 6660
= 12573 1
+ 5 3939
= 12575 8
refl 12437
law 12577
subst 12576 4112 12033 12566 12578
all 12412
spec 34 127 1098
spec 12580 1 12581
spec 7111 5 12582
subst 12574 12437 12544 12579 12583
= 12536 2325
refl 7120
law 12586
subst 12585 8 13 6911 12587
subst 12537 12572 12544 12584 12588
subst 12537 12544 7423 12571 12589
subst 12538 4112 112 12543 12590
subst 12537 113 17 12100 12591
mp 12534 12535 12592
intro 12593
mp 2329 1098 12594
intro 12595
gen 12596
mp 116 1098 12597
intro 12598
dne 12599
mp 6166 1098 12600
intro 12601
gen 12602
mp 116 1098 12603
intro 12604
dne 12605
intro 12606
intro 12607
gen 12608
gen 12609
gen 12610
mp 126 12533 12611
intro 12612
= 9304 1
spec 106 0 1098
= 9306 1
subst 12616 5 1 1098 9310
mp 12614 12615 12617
intro 12618
intro 12619
gen 12620
gen 12621
mp 111 12613 12622
intro 12623
= 9331 193
spec 100 51 1098
= 1 6
subst 12627 193 216 9349 11829
subst 9335 216 193 12628 9333
mp 12625 12626 12629
intro 12630
gen 12631
mp 103 12624 12632
intro 12633
spec 95 1 1098
spec 3 1 1098
mp 3 12635 12636
intro 12637
gen 12638
mp 98 12634 12639
intro 12640
= 1576 1
spec 90 0 1098
mp 12642 12643 9339
intro 12644
gen 12645
mp 93 12641 12646
intro 12647
* 69 193
* 5 193
* 17 12650
= 12649 12651
imp 84 12652
all 12653
* 59 0
* 1 0
* 5 12656
= 12655 12657
ind 84
* 69 0
= 12660 1
* 5 0
* 17 0
= 12663 70
= 1 12662
mul0 1
law 12666
refl 12656
law 12668
subst 12665 12656 0 12667 12669
refl 12662
law 12671
subst 12664 0 12656 12670 12672
= 1 12663
mul0 5
law 12675
subst 12674 12662 0 12676 12672
subst 1715 12662 12657 12673 12677
mul0 59
law 12679
subst 12661 0 12657 12678 12680
mp 12658 12659 12681
* 348 6
= 12683 1
+ 82 69
* 348 5
+ 12686 348
= 12687 1
+ 83 69
+ 10021 348
= 12690 1
+ 59 5
* 17 12692
+ 69 17
* 112 12694
= 12695 238
* 17 6
= 1 12697
mulS 5 1
law 12699
refl 12650
law 12701
subst 12698 12650 12692 12700 12702
refl 12693
law 12704
subst 12696 12692 12650 12703 12705
= 1 12695
* 112 957
+ 10021 238
= 12708 12709
spec 7558 59 7559
spec 12710 5 12711
subst 12707 12693 12689 12712 12705
subst 12691 12693 12651 12706 12713
= 12687 9084
refl 12685
law 12716
subst 12715 82 83 1098 12717
subst 12688 12689 12651 12714 12718
mulS 69 1
law 12720
subst 12684 12685 12651 12719 12721
intro 12722
gen 12723
mp 12654 12682 12724
gen 12725
gen 12726
mp 87 12648 12727
intro 12728
+ 112 17
* 12730 5
= 12731 1
* 1 18
* 5 12730
= 12734 1
+ 870 64
+ 7331 7355
= 12737 1
+ 70 64
+ 148 7355
= 12740 939
spec 66 1 1098
spec 65 5 12742
refl 12739
law 12744
subst 12741 64 59 12743 12745
+ 1 7355
= 12737 12747
spec 65 17 12742
refl 12736
law 12750
subst 12748 870 70 12749 12751
subst 12738 12739 77 12746 12752
* 5 113
+ 7331 59
= 12754 12755
spec 73 17 6756
spec 12756 5 12757
subst 12735 12736 77 12753 12758
* 12730 1
* 1 12730
= 12760 12761
spec 66 18 1098
spec 12762 1 12763
subst 12732 12733 77 12759 12764
gen 12765
gen 12766
gen 12767
mp 81 12729 12768
intro 12769
* 17 11853
* 17 193
+ 69 12772
= 12771 12773
imp 72 12774
all 12775
* 5 1576
+ 59 12662
= 12777 12778
ind 72
* 17 9304
= 12781 1
= 69 1
+ 59 0
+ 69 0
= 12785 957
refl 12784
law 12787
subst 12786 0 12662 12677 12788
= 1 12785
add0 59
law 12791
subst 12790 12784 59 12792 12788
subst 12783 12784 12778 12789 12793
= 12781 70
refl 12777
law 12796
subst 12795 1576 1 9339 12797
subst 12782 59 12778 12794 12798
mp 12779 12780 12799
* 112 11867
= 12801 1
* 17 9
s 18
* 112 12804
= 12805 1
+ 68 17
* 112 18
+ 12808 112
= 12809 1
+ 71 17
+ 348 148
+ 12812 112
= 12813 1
+ 70 17
+ 69 12815
+ 148 112
+ 348 12817
= 12818 926
* 112 6
= 1 12820
mulS 17 1
law 12822
refl 12772
law 12824
subst 12821 12772 12815 12823 12825
refl 12816
law 12827
subst 12819 12815 12772 12826 12828
+ 12812 1
+ 348 939
= 12830 12831
+ 2122 1
+ 890 8
= 12833 12834
all 12835
spec 23 69 1098
spec 12836 70 12837
spec 12832 17 12838
subst 12814 12816 12773 12829 12839
= 12809 4325
refl 12807
law 12842
subst 12841 68 71 1098 12843
subst 12810 12811 12773 12840 12844
mulS 17 8
law 12846
subst 12806 12807 12773 12845 12847
= 12801 238
addS 5 1
law 12850
refl 12771
law 12852
subst 12849 11853 9 12851 12853
subst 12802 12803 12773 12848 12854
intro 12855
gen 12856
mp 12776 12800 12857
gen 12858
gen 12859
mp 75 12770 12860
intro 12861
= 12650 10883
imp 65 12863
all 12864
= 12656 48
ind 65
= 12662 1
* 0 5
= 1 12869
spec 49 1 1098
refl 48
law 12872
subst 12870 48 0 12871 12873
subst 12868 0 48 12874 12667
mp 12866 12867 12875
= 12697 1
= 12694 1
+ 64 5
* 6 17
= 1 12880
spec 62 1 1098
spec 61 5 12882
refl 10883
law 12884
subst 12881 10883 12879 12883 12885
= 12694 42
refl 12692
law 12888
subst 12887 59 64 1098 12889
subst 12878 12879 10883 12886 12890
subst 12877 12692 10883 12891 12700
intro 12892
gen 12893
mp 12865 12876 12894
gen 12895
mp 67 12862 12896
intro 12897
* 6 193
+ 12650 193
= 12899 12900
imp 61 12901
all 12902
+ 12656 0
= 11006 12904
ind 61
= 11010 1
+ 12662 0
= 1 12908
add0 12656
law 12910
refl 12904
law 12912
subst 12909 12904 12656 12911 12913
subst 1715 12656 12904 12914 12670
subst 12907 0 12904 12915 11014
mp 12905 12906 12916
* 168 6
= 12918 1
+ 2359 168
= 12920 1
+ 60 6
+ 69 5
+ 12923 168
= 12924 1
+ 60 5
s 12926
+ 12923 17
s 12928
= 12929 1
+ 12692 1
s 12931
+ 12694 5
s 12933
= 12934 1
+ 12692 193
+ 12694 6
= 12937 11855
refl 12936
law 12939
subst 12938 12692 12650 12703 12940
= 1 12937
addS 12692 1
law 12943
subst 12942 12936 12932 12944 12940
subst 12935 12936 12900 12941 12945
= 12929 193
+ 12923 1
+ 957 5
= 12948 12949
+ 445 1
+ 926 5
= 12951 12952
all 12953
spec 29 59 1098
spec 12954 1 12955
spec 12950 5 12956
refl 12927
law 12958
subst 12947 12926 12931 12957 12959
subst 12930 12932 12900 12946 12960
addS 60 5
law 12962
subst 12925 12927 12900 12961 12963
= 12920 11859
subst 12965 58 60 1098 11137
subst 12921 12922 12900 12964 12966
mulS 6 1
law 12968
subst 12919 11135 12900 12967 12969
intro 12970
gen 12971
mp 12903 12917 12972
gen 12973
mp 63 12898 12974
intro 12975
* 51 193
= 12977 193
imp 56 12978
all 12979
* 51 0
= 12981 0
ind 56
mul0 51
law 12984
mp 12982 12983 12985
* 51 6
= 12987 1
+ 55 51
+ 7170 51
= 12990 1
+ 55 0
s 12992
+ 7170 0
s 12994
= 12995 1
s 55
s 7170
= 12998 193
refl 12997
law 13000
subst 12999 55 1 1098 13001
= 12995 193
add0 55
law 13004
refl 12993
law 13006
subst 13003 12992 55 13005 13007
subst 12996 12997 193 13002 13008
addS 55 0
law 13010
subst 12991 12993 193 13009 13011
mulS 51 1
law 13013
subst 12988 12989 193 13012 13014
intro 13015
gen 13016
mp 12980 12986 13017
mp 57 12976 13018
intro 13019
= 6702 1
+ 12656 1
+ 12662 5
= 13023 1
= 13023 13
refl 13022
law 13026
subst 13025 12656 0 12667 13027
subst 13024 2 1 12636 13028
mulS 1 0
law 13030
subst 13021 13022 1 13029 13031
gen 13032
mp 54 13020 13033
intro 13034
* 0 193
= 13036 0
imp 49 13037
all 13038
* 0 0
= 13040 0
ind 49
mul0 0
law 13043
mp 13041 13042 13044
* 0 6
= 13046 1
+ 48 0
+ 12869 0
= 13049 1
add0 48
law 13051
subst 13050 48 0 1098 13052
mulS 0 1
law 13054
subst 13047 13048 0 13053 13055
intro 13056
gen 13057
mp 13039 13045 13058
mp 50 13035 13059
intro 13060
= 113 25
imp 13062 1796
= 128 8
imp 13064 1882
all 13065
spec 40 17 1098
spec 13066 5 13067
spec 13063 1 13068
= 135 1
= 11915 1
spec 14 5 9332
subst 13071 13 8 13072 1098
subst 13070 42 8 13073 11951
mp 36 13069 13074
intro 13075
gen 13076
gen 13077
gen 13078
mp 47 13061 13079
intro 13080
+ 17 193
= 13082 11853
imp 13083 37
imp 38 13084
all 13085
= 9304 1576
imp 13087 104
ind 38
subst 12616 1576 1 9339 1098
subst 907 9304 1 13090 11872
intro 13091
mp 13088 13089 13092
= 11910 9
inj 25 8
law 13095
+ 112 6
= 13097 1
subst 13098 11853 9 12851 1098
= 1 13097
addS 17 1
law 13101
refl 13082
law 13103
subst 13100 13082 11910 13102 13104
subst 11913 13082 9 13099 13105
mp 13094 13096 13106
mp 36 1098 13107
intro 13108
intro 13109
gen 13110
mp 13086 13093 13111
gen 13112
gen 13113
mp 41 13081 13114
intro 13115
+ 112 18
= 13117 1
+ 12730 5
= 13119 1
+ 6660 1
+ 17 112
+ 13122 1
= 13123 7401
spec 6609 17 6610
spec 13124 1 13125
= 13119 13
spec 4326 5 4327
refl 19
law 13129
subst 13127 18 6660 13128 13130
subst 13120 13121 31 13126 13131
= 1 13119
+ 12730 1
= 13134 7400
spec 7425 5 7426
spec 13135 1 13136
subst 13133 19 20 13137 13130
subst 13118 19 31 13132 13138
gen 13139
gen 13140
gen 13141
mp 35 13116 13142
intro 13143
+ 17 13
+ 135 17
= 1 13146
spec 7425 1 7426
spec 6608 5 13148
refl 26
law 13150
subst 13147 26 13145 13149 13151
= 13117 113
refl 20
law 13154
subst 13153 8 13 6911 13155
subst 13118 13145 26 13152 13156
subst 13120 20 26 13157 13137
gen 13158
gen 13159
gen 13160
mp 30 13144 13161
intro 13162
+ 18 193
+ 17 11853
= 13164 13165
imp 21 13166
all 13167
+ 8 0
+ 5 1576
= 13169 13170
ind 21
+ 18 0
= 13173 1
= 18 25
= 1 9304
refl 1576
law 13177
subst 13176 1576 1 9339 13178
refl 8
law 13180
subst 13175 1 1576 13179 13181
add0 8
law 13183
subst 13174 8 13170 13182 13184
mp 13171 13172 13185
+ 12730 6
= 13187 1
s 19
s 13119
= 13190 1
s 20
s 13117
= 13193 1
+ 17 9
+ 112 12804
= 13196 113
= 1 11867
subst 13198 11853 9 12851 11883
refl 13195
law 13200
subst 13197 9 11853 13199 13201
= 1 13196
addS 17 8
law 13204
subst 13203 13195 13192 13205 13201
subst 13194 13195 13165 13202 13206
= 13190 193
refl 13189
law 13209
subst 13208 19 20 1098 13210
subst 13191 13192 13165 13207 13211
addS 18 1
law 13213
subst 13188 13189 13165 13212 13214
intro 13215
gen 13216
mp 13168 13186 13217
gen 13218
gen 13219
mp 24 13163 13220
intro 13221
= 11853 9274
imp 14 13223
all 13224
= 1576 2
ind 14
+ 0 5
= 1 13228
refl 2
law 13230
subst 13229 2 1 12636 13231
subst 12614 1 2 13232 9339
mp 13226 13227 13233
= 12804 1
s 13
= 1 9277
spec 11 1 1098
spec 10 5 13238
subst 13237 9274 13236 13239 9351
= 12804 193
refl 9
law 13242
subst 13241 8 13 1098 13243
subst 13235 13236 9274 13240 13244
subst 11868 9 9274 13245 12851
intro 13246
gen 13247
mp 13225 13234 13248
gen 13249
mp 16 13222 13250
intro 13251
+ 6 193
s 11853
= 13253 13254
imp 10 13255
all 13256
+ 193 0
= 13258 9336
ind 10
+ 6 0
= 13261 1
subst 11806 1 1576 13179 11829
add0 193
law 13264
subst 13262 193 9336 13263 13265
mp 13259 13260 13266
+ 168 6
= 13268 1
s 7
s 9280
= 13271 1
s 9
s 12804
= 13274 193
refl 13273
law 13276
subst 13275 9 11853 13199 13277
= 13271 193
refl 13270
law 13280
subst 13279 7 9 1098 13281
subst 13272 13273 13254 13278 13282
addS 6 1
law 13284
subst 13269 13270 13254 13283 13285
intro 13286
gen 13287
mp 13257 13267 13288
gen 13289
mp 12 13252 13290
intro 13291
+ 0 193
= 13293 193
imp 3 13294
all 13295
+ 0 0
= 13297 0
ind 3
add0 0
law 13300
mp 13298 13299 13301
+ 0 6
= 13303 1
s 2
s 13228
= 13306 193
refl 13305
law 13308
subst 13307 2 1 1098 13309
addS 0 1
law 13311
subst 13304 13305 193 13310 13312
intro 13313
gen 13314
mp 13296 13302 13315
mp 4 13292 13316"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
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
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ ((n5 * n10) + (n12 * n6))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + ((n5 * n10) + (n12 * n6)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ ((n11 * n5) + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + ((n11 * n5) + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n7 = (n8 * n6)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = ((Nat.succ (Nat.succ 0)) * n0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((n1 = n0) → ((n2 = 0) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (((n1 = n0) → ((n2 = (Nat.succ 0)) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n6)))) → (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ ((n5 * n10) + (n12 * n6))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + ((n5 * n10) + (n12 * n6)))))) ∧ ((∃ n13 : Nat, (((Nat.succ ((n11 * n5) + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + ((n11 * n5) + n12))))))))))))) → (n7 = (n8 * n6)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((n1 = n0) ∧ (n2 = 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))))) → ((n1 = n0) ∧ (n2 = (Nat.succ 0))))))))))) :=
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
