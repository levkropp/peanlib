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
= 2 0
v n1
= 4 0
imp 3 5
v n0
+ 1 7
= 8 2
bot
imp 9 10
all 11
imp 12 10
s 4
+ 14 7
= 15 2
imp 16 10
all 17
imp 18 10
v n2
* 2 20
+ 21 7
v n3
* 2 23
+ 24 1
= 22 25
imp 26 10
imp 19 27
imp 28 10
imp 29 10
all 30
imp 31 10
imp 13 32
imp 33 10
imp 6 34
imp 35 10
+ 21 1
= 7 37
imp 3 38
* 2 7
+ 40 4
= 41 25
imp 42 10
all 43
imp 44 10
imp 45 10
imp 19 46
imp 47 10
imp 13 48
imp 49 10
imp 39 50
imp 51 10
= 4 20
= 7 1
imp 54 10
imp 53 55
imp 56 10
imp 52 57
imp 36 58
all 59
all 60
all 61"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 0
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 7 109
imp 269 76
all 270
imp 271 76
* 94 17
+ 273 1
= 274 109
imp 275 76
imp 272 276
imp 277 76
imp 278 76
all 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
imp 262 164
+ 130 1
= 287 109
imp 288 76
imp 272 289
imp 290 76
imp 291 76
all 292
imp 293 76
imp 268 294
imp 295 76
imp 286 296
imp 297 76
imp 298 86
imp 285 299
all 300
all 301
all 302
all 303
= 7 94
imp 305 76
all 306
imp 307 76
+ 62 1
= 309 94
imp 310 76
imp 308 311
imp 312 76
imp 313 285
all 314
all 315
all 316
all 317
= 5 94
imp 262 319
= 142 94
imp 321 76
all 322
imp 323 76
* 94 1
+ 325 17
= 326 109
imp 327 76
all 328
imp 329 76
imp 330 76
imp 324 331
imp 332 76
imp 268 333
imp 334 76
imp 320 335
imp 336 76
= 1 94
imp 262 338
+ 325 5
= 340 109
imp 341 76
all 342
imp 343 76
imp 344 76
imp 308 345
imp 346 76
imp 268 347
imp 348 76
imp 339 349
imp 350 76
imp 351 86
imp 337 352
all 353
all 354
all 355
all 356
imp 313 351
all 358
all 359
all 360
all 361
= 1 189
= 5 17
hyp
s 189
= 366 0
imp 367 262
= 190 366
imp 369 76
all 370
imp 371 76
= 7 366
imp 373 76
all 374
imp 375 76
* 366 94
+ 377 1
+ 377 189
= 378 379
imp 380 76
imp 376 381
imp 382 76
imp 383 76
all 384
imp 385 76
imp 372 386
imp 387 76
imp 368 388
imp 389 76
imp 367 263
* 366 17
+ 392 1
= 393 379
imp 394 76
imp 376 395
imp 396 76
imp 397 76
all 398
imp 399 76
imp 372 400
imp 401 76
imp 391 402
imp 403 76
* 366 109
+ 405 189
= 378 406
imp 407 76
imp 376 408
imp 409 76
imp 410 76
all 411
imp 412 76
imp 372 413
imp 414 76
imp 368 415
imp 416 76
imp 367 164
* 366 5
+ 419 1
= 420 406
imp 421 76
imp 376 422
imp 423 76
imp 424 76
all 425
imp 426 76
imp 372 427
imp 428 76
imp 418 429
imp 430 76
imp 431 250
imp 417 432
* 366 206
+ 434 189
= 393 435
imp 436 76
imp 376 437
imp 438 76
imp 439 76
all 440
imp 441 76
imp 372 442
imp 443 76
imp 391 444
imp 445 76
= 420 435
imp 447 76
imp 376 448
imp 449 76
imp 450 76
all 451
imp 452 76
imp 372 453
imp 454 76
imp 418 455
imp 456 76
imp 457 86
imp 446 458
all 459
v n6
* 366 461
+ 462 189
= 274 463
imp 464 76
imp 272 465
imp 466 76
imp 467 76
all 468
imp 469 76
imp 268 470
imp 471 76
imp 264 472
imp 473 76
= 287 463
imp 475 76
imp 272 476
imp 477 76
imp 478 76
all 479
imp 480 76
imp 268 481
imp 482 76
imp 286 483
imp 484 76
imp 485 86
imp 474 486
all 487
all 488
+ 392 189
spec 303 490 365
spec 489 366 491
spec 460 5 492
spec 433 17 493
mp 404 494 365
+ 366 1
= 496 366
imp 497 76
all 498
imp 499 76
= 490 490
imp 501 76
imp 500 502
imp 503 76
= 94 0
imp 367 505
+ 405 1
= 507 406
imp 508 76
imp 376 509
imp 510 76
imp 511 76
all 512
imp 513 76
imp 372 514
imp 515 76
imp 506 516
imp 517 76
imp 383 518
imp 424 446
all 520
= 309 435
imp 522 76
imp 308 523
imp 524 76
imp 525 474
all 526
all 527
spec 317 490 365
spec 528 366 529
spec 521 17 530
spec 519 189 531
spec 79 366 365
mp 500 365 533
refl 490
law 535
mp 501 534 536
intro 537
mp 504 532 538
mp 390 495 539
mp 364 365 540
= 189 490
imp 367 542
* 366 1
+ 544 189
= 545 379
imp 546 76
all 547
imp 548 76
imp 549 76
imp 500 550
imp 551 76
imp 372 552
imp 553 76
imp 543 554
imp 555 76
= 1 490
imp 367 557
+ 544 5
= 559 379
imp 560 76
all 561
imp 562 76
imp 563 76
imp 376 564
imp 565 76
imp 372 566
imp 567 76
imp 558 568
imp 569 76
= 5 379
imp 367 571
= 142 366
imp 573 76
all 574
imp 575 76
+ 544 17
= 577 406
imp 578 76
all 579
imp 580 76
imp 581 76
imp 576 582
imp 583 76
imp 372 584
imp 585 76
imp 572 586
imp 587 76
= 1 379
imp 367 589
= 559 406
imp 591 76
all 592
imp 593 76
imp 594 76
imp 376 595
imp 596 76
imp 372 597
imp 598 76
imp 590 599
imp 600 76
imp 601 86
imp 588 602
= 5 406
imp 367 604
= 577 435
imp 606 76
all 607
imp 608 76
imp 609 76
imp 576 610
imp 611 76
imp 372 612
imp 613 76
imp 605 614
imp 615 76
= 1 406
imp 367 617
= 559 435
imp 619 76
all 620
imp 621 76
imp 622 76
imp 376 623
imp 624 76
imp 372 625
imp 626 76
imp 618 627
imp 628 76
imp 629 86
imp 616 630
all 631
= 5 435
imp 262 633
= 326 463
imp 635 76
all 636
imp 637 76
imp 638 76
imp 324 639
imp 640 76
imp 268 641
imp 642 76
imp 634 643
imp 644 76
= 1 435
imp 262 646
= 340 463
imp 648 76
all 649
imp 650 76
imp 651 76
imp 308 652
imp 653 76
imp 268 654
imp 655 76
imp 647 656
imp 657 76
imp 658 86
imp 645 659
all 660
all 661
spec 356 490 365
spec 662 366 663
spec 632 1 664
spec 603 189 665
mp 570 666 365
imp 383 601
imp 424 629
all 669
imp 525 658
all 671
all 672
spec 361 490 365
spec 673 366 674
spec 670 17 675
spec 668 189 676
mp 504 677 538
mp 556 667 678
mp 363 541 679
intro 680
intro 681
intro 682
gen 683
gen 684
gen 685
intro 686
= 0 17
= 0 1
imp 689 76
imp 194 690
spec 162 0 365
spec 691 17 692
= 190 6
imp 694 76
all 695
imp 696 76
= 190 141
imp 698 76
all 699
imp 700 76
imp 159 194
imp 701 702
= 190 17
imp 704 76
all 705
imp 706 76
imp 90 194
imp 707 708
all 709
spec 107 189 365
spec 710 166 711
spec 703 17 712
imp 84 697
spec 148 0 365
spec 714 1 715
spec 84 1 365
mp 84 716 717
mp 697 713 718
mp 308 365 365
intro 720
intro 721
mp 312 365 722
intro 723
dne 724
mp 308 719 725
mp 268 693 726
refl 17
law 728
subst 338 17 0 365 729
mp 688 727 730
intro 731
dne 732
intro 733
mp 339 365 734
mp 308 365 725
spec 342 5 365
mp 310 365 365
intro 738
intro 739
mp 312 365 740
intro 741
dne 742
mp 310 737 743
intro 744
mp 344 736 745
intro 746
intro 747
mp 348 735 748
intro 749
intro 750
gen 751
gen 752
gen 753
gen 754
mp 362 687 755
intro 756
imp 262 76
= 228 109
imp 759 76
all 760
imp 761 76
imp 762 328
imp 763 76
= 142 109
imp 765 76
all 766
imp 767 76
* 109 1
+ 769 17
= 770 206
imp 771 76
all 772
imp 773 76
imp 774 76
imp 768 775
imp 776 76
= 94 17
imp 232 772
imp 779 76
imp 778 76
imp 86 781
= 205 206
imp 783 76
all 784
imp 785 76
+ 243 94
= 787 206
imp 788 76
imp 786 789
imp 790 76
+ 207 1
= 792 461
imp 793 76
all 794
imp 795 76
* 206 17
+ 797 109
= 798 461
imp 799 76
imp 796 800
imp 801 76
= 7 461
imp 803 76
all 804
imp 805 76
* 206 5
+ 807 1
= 808 461
imp 809 76
imp 806 810
imp 811 76
= 109 1
imp 813 76
imp 37 814
imp 815 76
imp 812 816
imp 802 817
s 461
+ 819 1
v n7
= 820 821
imp 822 76
all 823
imp 824 76
* 461 94
+ 826 206
= 827 821
imp 828 76
imp 825 829
imp 830 76
= 7 821
imp 832 76
all 833
imp 834 76
* 461 5
+ 836 1
= 837 821
imp 838 76
imp 835 839
imp 840 76
= 206 1
imp 842 76
imp 249 843
imp 844 76
imp 841 845
imp 831 846
all 847
v n8
= 228 849
imp 850 76
all 851
imp 852 76
* 821 109
+ 854 17
= 855 849
imp 856 76
imp 853 857
imp 858 76
= 7 849
imp 860 76
all 861
imp 862 76
* 821 5
+ 864 1
= 865 849
imp 866 76
imp 863 867
imp 868 76
= 109 5
imp 870 251
imp 871 76
imp 869 872
imp 859 873
all 874
all 875
v n9
= 228 877
imp 878 76
all 879
imp 880 76
* 849 94
+ 882 17
= 883 877
imp 884 76
imp 881 885
imp 886 76
= 7 877
imp 888 76
all 889
imp 890 76
* 849 5
+ 892 1
= 893 877
imp 894 76
imp 891 895
imp 896 76
imp 897 253
imp 887 898
all 899
all 900
all 901
v n10
= 234 903
imp 904 76
imp 232 905
imp 906 76
= 244 903
imp 908 76
imp 242 909
imp 910 76
imp 911 253
imp 907 912
all 913
all 914
all 915
all 916
spec 260 206 365
spec 917 109 918
spec 902 5 919
spec 876 94 920
spec 848 1 921
spec 818 17 922
mp 791 923 365
mp 780 924 365
mp 778 365 365
intro 926
intro 927
mp 782 925 928
intro 929
dne 930
intro 931
mp 232 365 365
mp 771 933 365
intro 934
mp 780 932 935
mp 778 365 936
intro 937
gen 938
mp 773 365 939
intro 940
dne 941
intro 942
mp 774 365 365
intro 944
intro 945
mp 776 365 946
intro 947
dne 948
mp 774 943 949
intro 950
mp 768 365 365
intro 952
intro 953
mp 776 365 954
intro 955
dne 956
mp 768 951 957
intro 958
= 190 109
imp 960 76
all 961
imp 962 76
= 5 109
imp 505 964
imp 963 777
imp 966 76
imp 965 967
mp 966 365 365
intro 969
intro 970
mp 968 365 971
intro 972
dne 973
= 0 94
imp 975 76
= 2 109
imp 977 76
all 978
imp 979 76
imp 690 194
imp 84 981
spec 183 0 365
spec 982 94 983
spec 84 94 365
mp 980 984 985
refl 0
law 987
subst 164 0 94 365 988
mp 505 365 989
intro 990
mp 976 986 991
mp 963 974 992
mp 777 959 993
intro 994
mp 762 365 365
mp 327 996 365
intro 997
mp 764 995 998
mp 37 365 999
intro 1000
gen 1001
mp 329 365 1002
intro 1003
dne 1004
intro 1005
mp 330 365 365
intro 1007
intro 1008
mp 332 365 1009
intro 1010
dne 1011
mp 330 1006 1012
intro 1013
mp 324 365 365
intro 1015
intro 1016
mp 332 365 1017
intro 1018
dne 1019
mp 324 1014 1020
intro 1021
mp 334 365 365
intro 1023
intro 1024
mp 336 365 1025
intro 1026
dne 1027
imp 688 76
= 2 94
imp 1030 76
all 1031
imp 1032 76
spec 982 17 983
spec 84 17 365
mp 1033 1034 1035
subst 164 0 17 365 988
mp 262 365 1037
intro 1038
mp 1029 1036 1039
mp 268 1028 1040
mp 333 1022 1041
mp 86 365 1042
intro 1043
= 1 5
mp 339 365 365
intro 1046
intro 1047
mp 350 365 1048
intro 1049
dne 1050
mp 262 1051 365
refl 1
law 1053
subst 1045 1 94 1052 1054
mp 320 365 365
intro 1056
intro 1057
mp 336 365 1058
intro 1059
dne 1060
mp 262 1061 365
subst 250 94 1 1055 1062
mp 86 365 1063
intro 1064
mp 758 1044 1065
intro 1066
dne 1067
intro 1068
intro 1069
gen 1070
gen 1071
gen 1072
gen 1073
mp 357 757 1074
intro 1075
mp 264 365 734
spec 279 1 365
mp 313 1078 365
intro 1079
intro 1080
mp 282 1077 1081
intro 1082
intro 1083
gen 1084
gen 1085
gen 1086
gen 1087
mp 318 1076 1088
intro 1089
mp 282 365 365
intro 1091
intro 1092
mp 284 365 1093
intro 1094
dne 1095
mp 268 1096 1040
= 129 206
imp 1098 76
imp 242 1099
imp 1100 76
imp 1101 76
all 1102
imp 505 263
imp 1103 76
imp 963 1105
imp 1106 76
imp 1104 1107
mp 1106 365 365
intro 1109
intro 1110
mp 1108 365 1111
intro 1112
dne 1113
mp 963 1114 992
imp 778 160
= 142 206
imp 1117 76
all 1118
imp 1119 76
+ 233 5
= 1121 206
imp 1122 76
imp 1120 1123
imp 1124 76
= 228 461
imp 1126 76
all 1127
imp 1128 76
* 206 109
+ 1130 17
= 1131 461
imp 1132 76
imp 1129 1133
imp 1134 76
* 206 94
+ 1136 1
= 1137 461
imp 1138 76
imp 806 1139
imp 1140 76
= 109 94
imp 1142 251
imp 1143 76
imp 1141 1144
imp 1135 1145
= 205 821
imp 1147 76
all 1148
imp 1149 76
* 461 206
+ 1151 94
= 1152 821
imp 1153 76
imp 1150 1154
imp 1155 76
= 206 5
= 94 1
imp 1158 76
imp 1157 1159
imp 1160 76
imp 841 1161
imp 1156 1162
all 1163
* 821 461
+ 1165 17
= 1166 849
imp 1167 76
imp 853 1168
imp 1169 76
= 461 5
imp 1171 251
imp 1172 76
imp 869 1173
imp 1170 1174
all 1175
all 1176
spec 902 94 919
spec 1177 5 1178
spec 1164 17 1179
spec 1146 1 1180
mp 1125 1181 365
mp 1101 1182 365
mp 1116 1183 928
intro 1184
dne 1185
intro 1186
mp 1098 365 365
intro 1188
intro 1189
mp 1100 365 1190
intro 1191
dne 1192
mp 1098 1187 1193
intro 1194
mp 242 365 365
intro 1196
intro 1197
mp 1100 365 1198
intro 1199
dne 1200
mp 242 1195 1201
intro 1202
mp 1101 1203 365
mp 778 365 1204
intro 1205
gen 1206
mp 1103 1115 1207
intro 1208
dne 1209
intro 1210
mp 275 365 365
intro 1212
intro 1213
mp 277 365 1214
intro 1215
dne 1216
mp 275 1211 1217
intro 1218
mp 272 365 365
intro 1220
intro 1221
mp 277 365 1222
intro 1223
dne 1224
mp 272 1219 1225
intro 1226
mp 278 1227 365
mp 37 365 1228
intro 1229
gen 1230
mp 280 1097 1231
intro 1232
dne 1233
mp 86 365 1234
intro 1235
mp 286 365 365
intro 1237
intro 1238
mp 297 365 1239
intro 1240
dne 1241
mp 262 1242 365
subst 1045 1 0 1243 1054
mp 264 365 365
intro 1245
intro 1246
mp 284 365 1247
intro 1248
dne 1249
mp 262 1250 365
subst 250 0 1 1244 1251
mp 86 365 1252
intro 1253
mp 758 1236 1254
intro 1255
dne 1256
intro 1257
intro 1258
gen 1259
gen 1260
gen 1261
gen 1262
mp 304 1090 1263
intro 1264
= 206 166
imp 1266 76
all 1267
= 190 206
imp 1269 76
all 1270
imp 1271 76
spec 195 109 365
= 190 227
imp 1274 76
all 1275
imp 1276 76
= 190 204
imp 1278 76
all 1279
imp 1280 76
= 205 5
imp 1282 76
all 1283
imp 1284 76
imp 1285 194
imp 1281 1286
spec 710 141 711
spec 1287 109 1288
spec 714 17 715
mp 1033 1290 1035
mp 1277 1289 1291
intro 933
intro 1293
mp 237 365 1294
intro 1295
dne 1296
mp 232 1292 1297
mp 1272 1273 1298
= 109 17
imp 249 76
imp 1300 1301
imp 1302 76
= 205 6
imp 1304 76
all 1305
imp 1306 76
* 166 109
+ 1308 94
= 1309 461
imp 1310 76
imp 1307 1311
imp 1312 76
* 166 17
+ 1314 5
= 1315 461
imp 1316 76
imp 146 1317
imp 1318 76
= 95 206
imp 1320 76
all 1321
imp 1322 76
+ 206 1
= 1324 94
imp 1325 76
all 1326
imp 1327 76
+ 461 1
= 1329 5
imp 1330 76
all 1331
imp 1332 76
= 8 461
imp 1334 76
all 1335
imp 1336 76
imp 1337 842
imp 1333 1338
spec 187 109 365
spec 1339 17 1340
= 228 141
imp 1342 76
all 1343
imp 1344 76
* 6 94
+ 1346 17
= 1347 821
+ 51 109
= 1349 821
= 8 109
imp 1351 76
all 1352
imp 1353 76
imp 1350 1354
imp 1348 1355
imp 1345 1356
= 205 227
imp 1358 76
all 1359
imp 1360 76
* 141 5
+ 1362 94
= 1363 849
* 141 1
+ 1365 206
= 1366 849
imp 1367 177
imp 1364 1368
imp 1361 1369
all 1370
= 792 204
imp 1372 76
all 1373
imp 1374 76
* 227 5
+ 1376 109
= 1377 877
* 227 1
+ 1379 17
= 1380 877
imp 1381 177
imp 1378 1382
imp 1375 1383
all 1384
all 1385
= 213 903
= 216 903
imp 1388 177
imp 1387 1389
imp 211 1390
all 1391
all 1392
all 1393
v n11
= 213 1395
= 216 1395
imp 1397 177
imp 1396 1398
imp 211 1399
all 1400
all 1401
all 1402
all 1403
spec 225 461 365
spec 1404 1 1405
spec 1394 5 1406
spec 1386 94 1407
spec 1371 17 1408
spec 1357 109 1409
mp 146 1410 365
mp 1316 1411 365
mp 1310 1412 365
mp 1328 1341 1413
= 792 141
imp 1415 76
all 1416
imp 1417 76
* 6 206
+ 1419 109
= 1420 821
+ 51 17
= 1422 821
imp 1423 1337
imp 1421 1424
imp 1418 1425
= 820 227
imp 1427 76
all 1428
imp 1429 76
+ 1362 206
= 1431 849
+ 1365 94
= 1433 849
imp 1434 177
imp 1432 1435
imp 1430 1436
all 1437
s 821
+ 1439 1
= 1440 204
imp 1441 76
all 1442
imp 1443 76
+ 1376 461
= 1445 877
imp 1446 1382
imp 1444 1447
all 1448
all 1449
spec 1394 94 1406
spec 1450 5 1451
spec 1438 109 1452
spec 1426 17 1453
mp 1307 1454 365
mp 1310 1455 365
mp 1316 1456 365
mp 1323 1414 1457
mp 1300 365 1458
+ 1308 5
= 1309 1460
+ 1 109
= 1462 42
imp 1463 1300
+ 1 206
= 1465 13
imp 1466 1157
all 1467
spec 46 94 365
spec 1468 5 1469
spec 1464 1308 1470
= 1420 1
= 821 1
= 1347 1422
= 1 206
refl 109
law 1476
subst 1475 109 17 1458 1477
refl 1315
law 1479
subst 1474 17 109 1478 1480
= 1 1347
subst 1482 1315 461 365 1480
subst 1473 1315 1460 1481 1483
subst 1472 461 1460 1484 365
mp 1461 1471 1485
mp 249 1459 1486
intro 1487
intro 1488
mp 1316 365 365
intro 1490
intro 1491
mp 1318 365 1492
intro 1493
dne 1494
mp 1316 1489 1495
intro 1496
mp 146 365 365
intro 1498
intro 1499
mp 1318 365 1500
intro 1501
dne 1502
mp 146 1497 1503
intro 1504
= 228 5
imp 1506 76
all 1507
imp 1508 76
* 1 94
+ 1510 17
= 1511 821
imp 1512 76
imp 1509 1513
imp 1514 76
subst 1515 206 166 365 365
mp 1319 1505 1516
intro 1517
mp 1310 365 365
intro 1519
intro 1520
mp 1312 365 1521
intro 1522
dne 1523
mp 1310 1518 1524
intro 1525
mp 1307 365 365
intro 1527
intro 1528
mp 1312 365 1529
intro 1530
dne 1531
mp 1307 1526 1532
intro 1533
= 792 5
imp 1535 76
all 1536
imp 1537 76
* 1 206
+ 1539 109
= 1540 821
imp 1541 76
imp 1538 1542
imp 1543 76
subst 1544 206 166 365 365
mp 1313 1534 1545
mp 1303 365 1546
intro 1547
gen 1548
mp 1268 1299 1549
intro 1550
dne 1551
intro 1552
intro 1553
gen 1554
gen 1555
gen 1556
gen 1557
gen 1558
gen 1559
mp 261 1265 1560
intro 1561
* 207 17
+ 1563 109
s 1564
+ 1565 1
= 1566 1564
imp 1567 76
all 1568
imp 1569 76
spec 154 213 365
* 207 5
+ 1572 94
+ 1573 1
= 1574 1564
imp 1575 76
all 1576
imp 1577 76
= 1566 1573
imp 1579 76
all 1580
imp 1581 76
* 819 94
+ 1583 206
s 1584
+ 1585 1
* 819 17
+ 1587 109
= 1586 1588
imp 1589 76
all 1590
imp 1591 76
+ 1588 1
= 1593 5
imp 1594 76
all 1595
imp 1596 76
= 1586 5
imp 1598 76
all 1599
imp 1600 76
imp 1597 1601
imp 1592 1602
* 1439 109
+ 1604 461
s 1605
+ 1606 1
= 1607 17
imp 1608 76
all 1609
imp 1610 76
= 1607 5
imp 1612 76
all 1613
imp 1614 76
imp 90 1615
imp 1611 1616
all 1617
s 213
spec 107 1619 365
spec 1618 216 1620
spec 1603 213 1621
+ 1563 207
+ 1623 1
= 1624 1573
imp 1625 76
all 1626
imp 1627 76
= 1566 1623
imp 1629 76
all 1630
imp 1631 76
+ 1583 819
= 1586 1633
imp 1634 76
all 1635
imp 1636 76
+ 1633 1
= 1638 5
imp 1639 76
all 1640
imp 1641 76
imp 1642 1601
imp 1637 1643
+ 212 204
spec 1618 1645 1620
spec 1644 216 1646
+ 1563 204
+ 1648 1
= 1649 1623
imp 1650 76
all 1651
imp 1652 76
= 1566 1648
imp 1654 76
all 1655
imp 1656 76
+ 1583 207
= 1586 1658
imp 1659 76
all 1660
imp 1661 76
+ 1658 1
= 1663 5
imp 1664 76
all 1665
imp 1666 76
imp 1667 1601
imp 1662 1668
+ 212 227
spec 1618 1670 1620
spec 1669 1645 1671
= 1619 1670
= 1565 1
imp 1674 1601
spec 92 1619 365
spec 1675 1670 1676
= 1 1648
addS 212 94
law 1679
refl 1670
law 1681
subst 1678 1670 1619 1680 1682
mp 1673 1677 1683
mp 1657 1672 1684
+ 1563 1
= 1686 1563
imp 1687 76
all 1688
imp 1689 76
+ 1583 1
= 1691 1583
imp 1692 76
all 1693
imp 1694 76
+ 1583 5
= 1663 1696
imp 1697 76
all 1698
imp 1699 76
imp 1538 1700
imp 1695 1701
+ 1604 1
= 1703 1604
imp 1704 76
all 1705
imp 1706 76
+ 1604 17
+ 1708 1
+ 1604 5
= 1709 1710
imp 1711 76
all 1712
imp 1713 76
imp 90 1714
imp 1707 1715
all 1716
s 849
* 1718 206
+ 1719 1
= 1720 94
imp 1721 76
all 1722
imp 1723 76
+ 1719 17
+ 1725 1
= 1726 117
imp 1727 76
all 1728
imp 1729 76
imp 90 1730
imp 1724 1731
all 1732
all 1733
spec 126 212 365
spec 1734 212 1735
spec 1717 227 1736
spec 1702 204 1737
spec 79 212 365
mp 1690 1738 1739
mp 211 1740 365
mp 1653 1685 1741
mp 1632 1647 1742
+ 1572 1
= 1744 1573
imp 1745 76
all 1746
imp 1747 76
= 1624 1572
imp 1749 76
all 1750
imp 1751 76
= 1638 1587
imp 1753 76
all 1754
imp 1755 76
+ 1587 1
= 1757 5
imp 1758 76
all 1759
imp 1760 76
imp 1761 1642
imp 1756 1762
+ 1604 1439
+ 1764 1
= 1765 17
imp 1766 76
all 1767
imp 1768 76
= 1765 5
imp 1770 76
all 1771
imp 1772 76
imp 90 1773
imp 1769 1774
all 1775
spec 107 1645 365
spec 1776 215 1777
spec 1763 216 1778
* 207 141
+ 1780 1
= 1781 1572
imp 1782 76
all 1783
imp 1784 76
= 1624 1780
imp 1786 76
all 1787
imp 1788 76
* 819 227
= 1638 1790
imp 1791 76
all 1792
imp 1793 76
+ 1790 1
= 1795 5
imp 1796 76
all 1797
imp 1798 76
imp 1799 1642
imp 1794 1800
* 204 6
spec 1776 1802 1777
spec 1801 215 1803
= 1645 1802
= 1623 1
imp 1806 1642
spec 92 1645 365
spec 1807 1802 1808
= 1 1780
mulS 204 5
law 1811
refl 1802
law 1813
subst 1810 1802 1645 1812 1814
mp 1805 1809 1815
mp 1789 1804 1816
= 792 207
imp 1818 76
all 1819
imp 1820 76
= 820 819
imp 1822 76
all 1823
imp 1824 76
* 819 5
= 1795 1826
imp 1827 76
all 1828
imp 1829 76
imp 1509 1830
imp 1825 1831
= 1440 1439
imp 1833 76
all 1834
imp 1835 76
* 1439 17
+ 1837 1
* 1439 5
= 1838 1839
imp 1840 76
all 1841
imp 1842 76
imp 90 1843
imp 1836 1844
all 1845
+ 1718 1
= 1847 94
imp 1848 76
all 1849
imp 1850 76
* 1718 17
+ 1852 1
= 1853 130
imp 1854 76
all 1855
imp 1856 76
imp 90 1857
imp 1851 1858
all 1859
all 1860
spec 139 204 365
spec 1861 204 1862
spec 1846 6 1863
spec 1832 1 1864
spec 79 204 365
mp 1821 1865 1866
mp 159 1867 365
mp 1785 1817 1868
mp 1752 1779 1869
= 216 216
spec 1746 17 365
refl 216
law 1873
mp 1871 1872 1874
intro 1875
mp 1748 1870 1876
mp 1628 1743 1877
mp 1582 1622 1878
= 216 213
= 1573 1
imp 1881 1597
spec 92 216 365
spec 1882 213 1883
= 1 1564
refl 213
law 1886
subst 1885 213 206 365 1887
subst 1881 206 213 1888 365
mp 1880 1884 1889
mp 1578 1879 1890
mp 1570 1571 1891
intro 1892
imp 177 76
spec 202 1 365
spec 201 5 1895
mp 1894 1896 365
mp 159 1893 1897
intro 1898
dne 1899
intro 1900
intro 1901
intro 1902
gen 1903
gen 1904
gen 1905
gen 1906
gen 1907
gen 1908
mp 226 1562 1909
intro 1910
imp 1045 76
spec 183 1 365
spec 182 5 1913
imp 103 76
= 8 94
imp 1916 76
all 1917
imp 1918 76
imp 1915 1919
spec 179 5 365
spec 1920 1 1921
mp 173 1922 365
mp 177 1914 1923
imp 250 103
spec 92 5 365
spec 1925 1 1926
subst 1045 1 5 365 1054
mp 86 1927 1928
mp 90 365 1929
intro 1930
mp 1912 1924 1931
intro 1932
gen 1933
gen 1934
mp 203 1911 1935
intro 1936
spec 171 1 365
spec 691 1 692
mp 194 1939 365
subst 1045 1 0 365 1054
mp 689 1940 1941
intro 1942
mp 165 1938 1943
intro 1944
gen 1945
mp 196 1937 1946
intro 1947
= 142 17
imp 1949 76
all 1950
imp 1951 76
spec 154 5 365
= 228 17
imp 1954 76
all 1955
imp 1956 76
imp 90 1509
imp 1957 1958
= 205 17
imp 1960 76
all 1961
imp 1962 76
imp 90 1285
imp 1963 1964
all 1965
spec 107 6 365
spec 1966 1 1967
spec 1959 5 1968
imp 251 1509
imp 103 1970
spec 183 5 365
spec 1971 1 1972
mp 90 1973 365
mp 160 1974 365
mp 159 1969 1975
mp 177 1976 365
mp 1952 1953 1977
intro 1978
dne 1979
intro 1980
intro 1981
gen 1982
gen 1983
mp 188 1948 1984
intro 1985
mp 165 1938 365
= 205 94
imp 1988 76
all 1989
imp 1990 76
spec 1989 1 365
+ 204 5
= 1993 1
= 1 115
refl 117
law 1996
subst 1995 117 17 365 1997
subst 338 17 117 1998 729
= 1993 110
= 1 17
refl 5
law 2002
subst 2001 5 166 365 2003
+ 1 94
+ 189 2005
+ 94 166
+ 109 6
= 1 2008
= 2008 1
+ 94 190
+ 189 5
+ 109 2012
= 2013 1
+ 189 95
+ 109 5
+ 189 2016
= 2017 190
= 110 1462
spec 15 94 365
spec 2019 1 2020
refl 2015
law 2022
subst 2018 95 2005 2021 2023
+ 109 190
+ 189 110
= 2025 2026
+ 206 8
+ 5 1324
= 2028 2029
all 2030
spec 34 94 365
spec 2031 189 2032
spec 2027 1 2033
subst 2014 2015 2006 2024 2034
= 2008 110
= 6 1
+ 1 189
spec 15 1 365
spec 14 189 2039
+ 5 189
= 1 2041
= 2041 1
+ 1 0
s 2044
+ 5 0
s 2046
= 2047 166
add0 1
law 2049
refl 2045
law 2051
subst 2048 2044 1 2050 2052
addS 1 0
law 2054
subst 2043 2045 166 2053 2055
refl 2038
law 2057
subst 2042 2038 166 2056 2058
subst 2037 2038 190 2040 2059
refl 2007
law 2061
subst 2036 166 190 2060 2062
subst 2010 2011 2006 2035 2063
subst 2009 2007 2006 2064 2062
+ 189 94
+ 2066 1
+ 189 109
+ 2068 5
= 2069 1
+ 2068 1
= 2071 2026
+ 2012 1
+ 189 8
= 2073 2074
all 2075
spec 23 189 365
spec 2076 94 2077
spec 2072 1 2078
subst 2070 2015 2006 2024 2079
= 1993 13
= 204 1
+ 94 189
spec 2019 189 2020
+ 109 189
= 1 2085
= 2085 1
+ 94 0
s 2088
+ 109 0
s 2090
= 2091 166
add0 94
law 2093
refl 2089
law 2095
subst 2092 2088 94 2094 2096
addS 94 0
law 2098
subst 2087 2089 227 2097 2099
refl 2083
law 2101
subst 2086 2083 227 2100 2102
subst 2082 2083 2066 2084 2103
refl 228
law 2105
subst 2081 227 2066 2104 2106
subst 1994 2067 2006 2080 2107
subst 1994 2006 2007 2065 2108
subst 2000 166 5 2004 2109
subst 1994 117 17 1999 2110
mp 1954 1992 2111
intro 2112
mp 1991 365 2113
intro 2114
gen 2115
mp 169 1987 2116
intro 2117
dne 2118
mp 1957 365 2119
intro 2120
= 94 95
= 1 2088
+ 17 0
add0 17
law 2125
refl 2124
law 2127
subst 2123 2124 17 2126 2128
subst 2122 0 1 1941 2129
subst 1158 25 5 365 2130
mp 37 365 2131
intro 2132
dne 2133
mp 1957 365 2134
intro 2135
mp 165 2121 2136
intro 2137
dne 2138
mp 1957 365 2139
intro 2140
gen 2141
mp 89 365 2142
intro 2143
dne 2144
intro 2145
intro 2146
gen 2147
gen 2148
mp 184 1986 2149
intro 2150
imp 159 76
= 8 141
imp 2153 76
all 2154
imp 2155 76
imp 2152 2156
all 2157
imp 179 2158
all 2159
imp 84 76
= 8 0
imp 2162 76
all 2163
imp 2164 76
imp 2161 2165
all 2166
ind 179
mp 84 365 717
intro 2169
dne 2170
intro 2171
gen 2172
mp 2167 2168 2173
= 25 227
imp 2175 76
all 2176
imp 2177 76
= 8 204
imp 2179 76
all 2180
imp 2181 76
spec 148 1 365
spec 147 17 2183
= 110 5
imp 2185 76
all 2186
imp 2187 76
imp 2188 76
imp 2189 1354
spec 2190 1 365
imp 2188 1307
spec 148 17 365
spec 2192 1 2193
mp 103 2194 365
subst 1285 166 5 2004 2195
mp 1957 365 2196
intro 2197
mp 1915 2191 2198
mp 1919 2184 2199
subst 2182 166 5 2004 2200
mp 2178 365 2201
intro 2202
gen 2203
mp 169 1987 2204
intro 2205
dne 2206
mp 2156 365 2207
intro 2208
= 8 227
imp 2210 76
all 2211
imp 2212 76
spec 84 6 365
subst 2213 0 1 1941 2214
mp 2156 365 2215
intro 2216
mp 165 2209 2217
intro 2218
dne 2219
intro 2220
gen 2221
intro 2222
gen 2223
mp 2160 2174 2224
mp 180 2151 2225
intro 2226
= 166 0
imp 2228 76
= 6 166
imp 2230 76
all 2231
imp 2232 76
imp 2229 2233
imp 171 2234
all 2235
= 0 0
imp 2237 76
= 0 166
imp 2239 76
all 2240
imp 2241 76
imp 2238 2242
ind 171
mp 2237 365 988
intro 2245
dne 2246
intro 2247
mp 2243 2244 2248
= 166 166
spec 2231 1 365
refl 166
law 2252
mp 2250 2251 2253
intro 2254
intro 2255
intro 2256
gen 2257
mp 2236 2249 2258
mp 172 2227 2259
intro 2260
mp 159 1969 365
spec 92 1 365
spec 91 5 2263
subst 2001 5 1 365 2003
mp 1045 2264 2265
mp 177 2262 2266
mp 1952 1953 2267
intro 2268
intro 2269
gen 2270
gen 2271
mp 163 2261 2272
intro 2273
nz 1
law 2275
+ 5 166
= 2277 2046
+ 1 6
= 2279 2044
= 6 0
imp 2280 2281
+ 1 141
= 2283 13
= 141 5
imp 2284 2285
all 2286
spec 46 166 365
spec 2287 0 2288
spec 2282 5 2289
+ 17 6
= 2291 1
+ 141 5
= 2293 1
= 1 2124
add0 5
law 2296
refl 2046
law 2298
subst 2295 2046 5 2297 2299
subst 2294 5 2046 2300 365
+ 189 13
= 1 2293
+ 189 17
+ 2304 5
= 2305 1
+ 189 18
= 2307 190
= 25 42
spec 15 5 365
spec 2309 1 2310
refl 2074
law 2312
subst 2308 8 13 2311 2313
+ 2304 1
+ 189 25
= 2315 2316
spec 2076 5 2077
spec 2317 1 2318
subst 2306 2074 2302 2314 2319
= 2293 13
= 141 1
spec 2309 189 2310
+ 17 189
= 1 2324
= 2324 1
s 2124
= 2327 166
refl 2047
law 2329
subst 2328 2046 5 2297 2330
addS 5 0
law 2332
subst 2326 2047 6 2331 2333
refl 2041
law 2335
subst 2325 2041 6 2334 2336
subst 2322 2041 2012 2323 2337
refl 7
law 2339
subst 2321 6 2012 2338 2340
subst 2294 2073 2302 2320 2341
subst 2303 7 2302 2342 2340
+ 5 190
+ 17 2012
= 2345 1
+ 17 190
= 2347 2316
+ 94 8
+ 5 95
= 2349 2350
all 2351
spec 34 5 365
spec 2352 189 2353
spec 2348 1 2354
subst 2346 2074 2302 2314 2355
= 2291 25
refl 2277
law 2358
subst 2357 166 190 2060 2359
subst 2292 2344 2302 2356 2360
subst 2292 2302 7 2343 2361
subst 2292 7 2046 2301 2362
mp 2278 2290 2363
mp 2228 2276 2364
mp 76 365 2365
intro 2366
gen 2367
mp 152 365 2368
intro 2369
dne 2370
intro 2371
gen 2372
mp 155 2274 2373
intro 2374
spec 1343 1 365
+ 227 5
= 2377 166
= 1 117
refl 25
law 2380
subst 2379 25 5 365 2381
subst 2001 5 25 2382 2003
= 2377 1
+ 189 42
s 25
s 117
= 1 2387
= 2387 1
+ 42 189
+ 5 94
+ 2391 189
= 2392 1
+ 1 2304
= 2344 2074
spec 34 1 365
spec 33 189 2396
spec 2395 17 2397
+ 1 2324
+ 5 2083
= 2400 8
= 95 2005
spec 15 17 365
spec 2402 189 2403
refl 2399
law 2405
subst 2401 2324 2304 2404 2406
+ 2391 1
= 2408 2350
spec 23 1 365
spec 22 17 2410
spec 2409 189 2411
subst 2393 2399 2394 2407 2412
subst 2393 2394 2385 2398 2413
s 42
= 1 2392
+ 42 0
s 2417
+ 2391 0
s 2419
= 2420 166
add0 42
law 2422
refl 2418
law 2424
subst 2421 2417 42 2423 2425
addS 42 0
law 2427
subst 2393 2418 2415 2426 2428
refl 2390
law 2430
subst 2416 2390 2415 2429 2431
= 2387 166
spec 2402 1 2403
refl 2386
law 2435
subst 2433 25 42 2434 2436
subst 2389 2415 2390 2432 2437
subst 2389 2390 2385 2414 2438
subst 2388 2386 2385 2439 2436
+ 2066 5
= 2441 1
+ 189 117
= 2443 190
refl 2316
law 2445
subst 2444 25 42 2434 2446
= 2067 2015
spec 2076 17 2077
spec 2448 1 2449
subst 2442 2316 2385 2447 2450
= 2377 13
= 227 1
= 1 2083
= 2083 1
= 2089 166
refl 2327
law 2457
subst 2456 2124 17 2126 2458
addS 17 0
law 2460
subst 2455 2327 141 2459 2461
refl 2324
law 2463
subst 2454 2324 141 2462 2464
subst 2453 2324 2304 2404 2465
refl 142
law 2467
subst 2452 141 2304 2466 2468
subst 2384 2315 2385 2451 2469
subst 2384 2385 2386 2440 2470
subst 2378 25 5 2383 2471
mp 143 2376 2472
intro 2473
mp 1345 365 2474
intro 2475
gen 2476
mp 89 365 2477
intro 2478
dne 2479
intro 2480
gen 2481
gen 2482
mp 149 2375 2483
intro 2484
= 1137 128
imp 2486 76
all 2487
imp 2488 76
* 461 109
+ 2490 1
= 2491 1136
imp 2492 76
all 2493
imp 2494 76
* 5 94
+ 2496 769
+ 1136 2497
= 2498 128
spec 2493 2497 365
* 17 109
+ 2501 57
+ 2490 2502
= 2503 1510
+ 206 5
+ 461 17
= 1 2506
refl 2505
law 2508
subst 2507 2505 109 365 2509
subst 1475 109 2505 2510 1477
* 2506 5
+ 2501 2512
+ 2490 2513
* 2506 1
= 2514 2515
= 1 2016
refl 95
law 2518
subst 2517 95 17 365 2519
subst 338 17 95 2520 729
= 2514 1
* 94 206
+ 2496 2523
+ 1539 2524
+ 57 2525
* 2505 95
* 2506 2016
= 1 2528
= 2528 1
+ 5 206
* 2531 2005
+ 17 461
+ 5 109
* 2533 2534
= 2535 1
+ 57 2496
+ 1539 2523
+ 2537 2538
* 5 17
+ 2540 2501
* 5 461
* 109 461
+ 2542 2543
+ 2541 2544
= 2545 1
+ 2496 2538
+ 57 2547
+ 2501 2544
+ 2540 2549
+ 2540 1
= 2550 2551
+ 2542 1
+ 2501 2553
+ 2501 1
+ 2542 2555
= 2554 2556
+ 2523 8
+ 2523 1
+ 5 2559
= 2558 2560
all 2561
spec 34 2496 365
spec 2562 1539 2563
spec 2557 2523 2564
refl 2548
law 2566
subst 2552 2547 2525 2565 2567
+ 2541 1
+ 2540 2555
= 2569 2570
* 17 94
+ 2572 5
+ 2573 1
+ 2572 8
= 2574 2575
all 2576
spec 23 57 365
spec 2577 2496 2578
spec 2571 2538 2579
subst 2546 2548 2526 2568 2580
* 5 2005
* 206 2005
+ 2582 2583
* 17 2534
* 461 2534
+ 2585 2586
= 2587 1
+ 2537 2583
+ 2541 2586
= 2590 2569
= 2586 1
* 206 1
+ 2593 1136
+ 836 2490
= 2595 1
+ 1539 1136
+ 2542 2490
= 2598 2553
* 461 1
* 1 461
= 2600 2601
spec 59 206 365
spec 2602 94 2603
refl 2597
law 2605
subst 2599 1136 2523 2604 2606
+ 1 2490
= 2595 2608
spec 2602 1 2603
refl 2594
law 2611
subst 2609 2593 1539 2610 2612
subst 2596 2597 2538 2607 2613
* 461 8
+ 836 2600
= 2615 2616
* 821 8
* 821 1
+ 864 2619
= 2618 2620
all 2621
spec 67 206 365
spec 2622 1 2623
spec 2617 94 2624
subst 2592 2594 2538 2614 2625
refl 2589
law 2627
subst 2591 2583 2538 2626 2628
+ 1 2586
= 2587 2630
= 2585 1
+ 52 2496
+ 62 2501
+ 1 2501
= 2634 2635
* 1 17
= 63 2637
spec 59 5 365
spec 2638 1 2639
refl 2633
law 2641
subst 2636 52 57 2640 2642
* 94 8
+ 130 325
= 2644 2645
all 2646
spec 67 5 365
spec 2647 1 2648
spec 65 94 2649
subst 2632 2633 2537 2643 2650
refl 2584
law 2652
subst 2631 2582 2537 2651 2653
subst 2588 2589 2539 2629 2654
* 2533 1
+ 63 2600
= 2656 2657
* 117 1
+ 325 52
= 2659 2660
all 2661
spec 73 5 365
spec 2662 206 2663
spec 2658 2005 2664
subst 2536 2584 2539 2655 2665
subst 2536 2539 2526 2581 2666
* 2531 95
* 2533 2016
= 2669 2656
refl 2668
law 2671
subst 2670 95 2005 2021 2672
* 1 2016
= 2528 2674
+ 1 461
= 1329 2676
spec 15 206 365
spec 2677 5 2678
refl 2527
law 2680
subst 2675 2505 2531 2679 2681
subst 2530 2668 2532 2673 2682
subst 2530 2532 2526 2667 2683
subst 2529 2527 2526 2684 2681
+ 1539 2496
+ 57 2686
+ 2523 2687
+ 2542 2501
+ 2540 2689
+ 2543 2690
= 2691 1
+ 2523 2686
+ 57 2693
+ 2543 2689
+ 2540 2695
= 2696 2551
= 2695 1
+ 2523 2496
+ 1539 2699
+ 2543 2501
+ 2542 2701
= 2702 2553
+ 2543 1
+ 1 2543
= 2704 2705
spec 15 2523 365
spec 2706 2496 2707
refl 2700
law 2709
subst 2703 2699 2524 2708 2710
+ 2543 2553
+ 2542 2704
= 2712 2713
* 206 821
+ 2715 8
+ 2715 1
+ 5 2717
= 2716 2718
all 2719
spec 34 2523 365
spec 2720 1539 2721
spec 2714 2496 2722
subst 2698 2700 2525 2711 2723
refl 2694
law 2725
subst 2697 2693 2525 2724 2726
+ 2543 2551
+ 2540 2704
= 2728 2729
spec 2720 57 2721
spec 2730 2686 2731
subst 2692 2694 2526 2727 2732
* 2505 1
+ 2496 2734
+ 2523 2735
+ 2543 2513
= 2737 2704
= 2513 1
+ 57 1539
+ 2496 2740
+ 2540 2542
+ 2501 2742
= 2743 1
+ 2496 1539
+ 57 2745
+ 2501 2542
+ 2540 2747
= 2748 2551
= 2555 2635
spec 15 2496 365
spec 2750 1539 2751
refl 2746
law 2753
subst 2749 2745 2686 2752 2754
+ 2501 2551
= 2756 2570
spec 2562 57 2563
spec 2757 1539 2758
subst 2744 2746 2687 2755 2759
= 2513 2555
= 2512 1
* 2531 1
* 2533 5
= 2764 1
+ 52 2593
+ 62 836
= 2767 1
+ 57 2593
+ 2540 836
= 2770 2551
refl 2769
law 2772
subst 2771 2593 1539 2610 2773
+ 1 836
= 2767 2775
refl 2766
law 2777
subst 2776 52 57 2640 2778
subst 2768 2769 2740 2774 2779
spec 2658 1 2664
subst 2765 2766 2740 2780 2781
= 2512 57
refl 2734
law 2784
subst 2783 2505 2531 2679 2785
subst 2762 2763 2740 2782 2786
refl 2735
law 2788
subst 2761 2734 2740 2787 2789
subst 2739 2741 2687 2760 2790
refl 2736
law 2792
subst 2738 2735 2687 2791 2793
+ 1 2513
= 2514 2795
+ 1136 2735
refl 2797
law 2798
subst 2796 1136 2523 2604 2799
subst 2522 2736 2688 2794 2800
subst 2522 2688 2526 2733 2801
subst 2522 2526 2527 2685 2802
subst 2516 95 17 2521 2803
subst 2504 2505 109 2511 2804
mp 2499 2500 2805
intro 2806
mp 2495 365 2807
intro 2808
gen 2809
mp 98 365 2810
intro 2811
dne 2812
mp 2489 365 2813
intro 2814
gen 2815
mp 113 365 2816
intro 2817
dne 2818
intro 2819
intro 2820
gen 2821
gen 2822
gen 2823
gen 2824
mp 140 2485 2825
intro 2826
+ 206 94
+ 2828 1
= 2829 115
imp 2830 76
all 2831
imp 2832 76
+ 461 109
+ 2834 1
= 2835 2828
imp 2836 76
all 2837
imp 2838 76
+ 2828 8
= 2840 115
spec 2837 8 365
+ 2834 18
= 2843 2005
+ 2506 1
= 2843 2845
= 2843 1
+ 94 206
+ 5 2848
+ 1 2849
+ 2505 95
+ 2506 2016
= 1 2852
= 2852 1
+ 2531 2005
+ 2533 2534
= 2856 1
+ 1 2848
+ 5 2858
spec 2352 1 2353
spec 32 2848 2860
+ 206 2005
+ 5 2862
+ 461 2534
+ 17 2864
= 2865 25
= 2864 1
+ 1 2828
+ 5 2834
= 2869 8
spec 2677 94 2678
refl 2868
law 2872
subst 2870 2828 2848 2871 2873
+ 461 8
+ 5 1329
= 2875 2876
+ 821 8
+ 821 1
+ 5 2879
= 2878 2880
all 2881
spec 34 206 365
spec 2882 1 2883
spec 2877 94 2884
subst 2867 2868 2858 2874 2885
refl 2863
law 2887
subst 2866 2862 2858 2886 2888
+ 2533 1
+ 17 1329
= 2890 2891
+ 117 1
= 2893 2349
all 2894
spec 23 5 365
spec 2895 206 2896
spec 2892 2005 2897
subst 2857 2863 2859 2889 2898
subst 2857 2859 2850 2861 2899
+ 2531 95
+ 2533 2016
= 2902 2890
refl 2901
law 2904
subst 2903 95 2005 2021 2905
+ 1 2016
= 2852 2907
refl 2851
law 2909
subst 2908 2505 2531 2679 2910
subst 2854 2901 2855 2906 2911
subst 2854 2855 2850 2900 2912
subst 2853 2851 2850 2913 2910
+ 2848 13
+ 109 461
+ 5 17
+ 2916 2917
= 2918 1
+ 1 2531
+ 94 2920
+ 5 2533
+ 109 2922
= 2923 1
+ 94 2531
+ 1 2925
+ 109 2533
+ 5 2927
= 2928 8
+ 109 25
+ 17 110
= 2930 2931
spec 2031 5 2032
spec 2932 206 2933
refl 2926
law 2935
subst 2929 2925 2849 2934 2936
+ 109 8
+ 5 110
= 2938 2939
spec 2031 1 2032
spec 2940 2531 2941
subst 2924 2926 2850 2937 2942
+ 206 13
+ 94 2944
+ 461 2917
+ 109 2946
= 2947 110
= 2946 1
+ 1 2505
+ 5 2506
= 2951 8
refl 2950
law 2953
subst 2952 2505 2531 2679 2954
spec 2877 5 2884
subst 2949 2950 2920 2955 2956
refl 2945
law 2958
subst 2948 2944 2920 2957 2959
+ 2916 1
+ 109 1329
= 2961 2962
+ 2505 1
= 2964 2028
all 2965
spec 23 94 365
spec 2966 206 2967
spec 2963 13 2968
subst 2919 2945 2921 2960 2969
subst 2919 2921 2850 2943 2970
+ 2848 8
+ 2916 18
= 2973 2961
refl 2972
law 2975
subst 2974 8 13 2311 2976
+ 1 18
= 2843 2978
refl 2840
law 2980
subst 2979 2828 2848 2871 2981
subst 2847 2972 2915 2977 2982
subst 2847 2915 2850 2971 2983
subst 2847 2850 2851 2914 2984
subst 2846 95 17 2521 2985
subst 2844 2505 109 2511 2986
mp 2841 2842 2987
intro 2988
mp 2839 365 2989
intro 2990
gen 2991
mp 98 365 2992
intro 2993
dne 2994
mp 2833 365 2995
intro 2996
gen 2997
mp 113 365 2998
intro 2999
dne 3000
intro 3001
intro 3002
gen 3003
gen 3004
gen 3005
gen 3006
mp 127 2827 3007
intro 3008
= 110 17
imp 3010 76
all 3011
imp 3012 76
= 2938 17
spec 1326 8 365
+ 206 18
= 3016 1
= 3016 13
= 1 109
+ 206 17
= 1 3020
refl 2016
law 3022
subst 3021 2016 94 365 3023
refl 94
law 3025
subst 3019 94 2016 3024 3026
+ 1 2534
+ 2016 1
+ 3020 5
= 1 3030
= 3030 1
+ 2534 1
+ 17 206
+ 3034 5
= 3035 1
+ 5 1462
spec 32 109 2860
+ 17 2505
= 3039 25
= 1324 1465
spec 15 109 365
spec 3041 1 3042
refl 2939
law 3044
subst 3040 110 1462 3043 3045
+ 3034 1
+ 17 1324
= 3047 3048
spec 2895 109 2896
spec 3049 1 3050
subst 3036 2939 3037 3046 3051
subst 3036 3037 3028 3038 3052
= 3030 13
spec 3041 5 3042
refl 3029
law 3056
subst 3054 2016 2534 3055 3057
subst 3032 3033 3028 3053 3058
subst 3031 3029 3028 3059 3057
+ 109 13
+ 206 2917
= 3062 1
+ 5 3020
= 3064 8
refl 2907
law 3066
subst 3065 2016 2534 3055 3067
all 2877
spec 34 109 365
spec 3069 1 3070
spec 2030 5 3071
subst 3063 2907 3028 3068 3072
= 3016 1324
refl 2938
law 3075
subst 3074 8 13 2311 3076
subst 3017 3061 3028 3073 3077
subst 3017 3028 3029 3060 3078
subst 3018 2016 94 3027 3079
subst 3017 95 17 2521 3080
mp 3014 3015 3081
intro 3082
mp 1328 365 3083
intro 3084
gen 3085
mp 98 365 3086
intro 3087
dne 3088
mp 3013 365 3089
intro 3090
gen 3091
mp 98 365 3092
intro 3093
dne 3094
intro 3095
intro 3096
gen 3097
gen 3098
gen 3099
mp 108 3009 3100
intro 3101
= 2046 1
spec 88 0 365
= 2124 1
subst 3105 5 1 365 2297
mp 3103 3104 3106
intro 3107
intro 3108
gen 3109
gen 3110
mp 93 3102 3111
intro 3112
spec 82 1 365
spec 3 1 365
mp 3 3114 3115
intro 3116
gen 3117
mp 85 3113 3118
intro 3119
= 2044 1
spec 77 0 365
mp 3121 3122 2050
intro 3123
gen 3124
mp 80 3120 3125
intro 3126
+ 94 17
* 3128 5
= 3129 1
* 1 18
* 5 3128
= 3132 1
+ 2637 57
+ 2496 2540
= 3135 1
+ 63 57
+ 130 2540
= 3138 287
spec 59 1 365
spec 58 5 3140
refl 3137
law 3142
subst 3139 57 52 3141 3143
+ 1 2540
= 3135 3145
spec 58 17 3140
refl 3134
law 3148
subst 3146 2637 63 3147 3149
subst 3136 3137 70 3144 3150
* 5 95
+ 2496 52
= 3152 3153
spec 67 1 365
spec 66 17 3155
spec 3154 5 3156
subst 3133 3134 70 3151 3157
* 3128 1
* 1 3128
= 3159 3160
spec 59 18 365
spec 3161 1 3162
subst 3130 3131 70 3158 3163
gen 3164
gen 3165
gen 3166
mp 74 3127 3167
intro 3168
* 17 2277
* 17 166
+ 62 3171
= 3170 3172
imp 65 3173
all 3174
* 5 2044
* 5 0
+ 52 3177
= 3176 3178
ind 65
* 17 2046
= 3181 1
= 62 1
+ 52 0
+ 62 0
= 3185 309
* 17 0
= 1 3187
mul0 5
law 3189
refl 3177
law 3191
subst 3188 3177 0 3190 3192
refl 3184
law 3194
subst 3186 0 3177 3193 3195
= 1 3185
add0 52
law 3198
subst 3197 3184 52 3199 3195
subst 3183 3184 3178 3196 3200
= 3181 63
refl 3176
law 3203
subst 3202 2044 1 2050 3204
subst 3182 52 3178 3201 3205
mp 3179 3180 3206
* 94 2291
= 3208 1
* 17 9
s 18
* 94 3211
= 3212 1
+ 61 17
* 94 18
+ 3215 94
= 3216 1
+ 64 17
+ 273 130
+ 3219 94
= 3220 1
+ 63 17
+ 62 3222
+ 130 94
+ 273 3224
= 3225 274
* 94 6
= 1 3227
mulS 17 1
law 3229
refl 3171
law 3231
subst 3228 3171 3222 3230 3232
refl 3223
law 3234
subst 3226 3222 3171 3233 3235
+ 3219 1
+ 273 287
= 3237 3238
+ 1121 1
+ 233 8
= 3240 3241
all 3242
spec 23 62 365
spec 3243 63 3244
spec 3239 17 3245
subst 3221 3223 3172 3236 3246
= 3216 2005
refl 3214
law 3249
subst 3248 61 64 365 3250
subst 3217 3218 3172 3247 3251
mulS 17 8
law 3253
subst 3213 3214 3172 3252 3254
= 3208 325
addS 5 1
law 3257
refl 3170
law 3259
subst 3256 2277 9 3258 3260
subst 3209 3210 3172 3255 3261
intro 3262
gen 3263
mp 3175 3207 3264
gen 3265
gen 3266
mp 68 3169 3267
intro 3268
* 5 166
* 166 5
= 3270 3271
imp 58 3272
all 3273
* 1 0
= 3275 48
ind 58
= 3177 1
* 0 5
= 1 3279
spec 49 1 365
refl 48
law 3282
subst 3280 48 0 3281 3283
mul0 1
law 3285
subst 3278 0 48 3284 3286
mp 3276 3277 3287
* 17 6
= 3289 1
+ 52 5
+ 62 17
= 3292 1
+ 57 5
* 6 17
= 1 3295
spec 55 1 365
spec 54 5 3297
refl 3271
law 3299
subst 3296 3271 3294 3298 3300
= 3292 42
refl 3291
law 3303
subst 3302 52 57 365 3304
subst 3293 3294 3271 3301 3305
mulS 5 1
law 3307
subst 3290 3291 3271 3306 3308
intro 3309
gen 3310
mp 3274 3288 3311
gen 3312
mp 60 3269 3313
intro 3314
* 6 166
+ 3270 166
= 3316 3317
imp 54 3318
all 3319
* 166 0
+ 3275 0
= 3321 3322
ind 54
* 6 0
= 3325 1
+ 3177 0
= 1 3327
add0 3275
law 3329
refl 3322
law 3331
subst 3328 3322 3275 3330 3332
= 1 3177
refl 3275
law 3335
subst 3334 3275 0 3286 3336
subst 689 3275 3322 3333 3337
mul0 166
law 3339
subst 3326 0 3322 3338 3340
mp 3323 3324 3341
* 141 6
= 3343 1
+ 51 6
+ 1362 141
= 3346 1
+ 53 6
+ 62 5
+ 3349 141
= 3350 1
+ 53 5
s 3352
+ 3349 17
s 3354
= 3355 1
+ 3291 1
s 3357
+ 3292 5
s 3359
= 3360 1
+ 3291 166
+ 3292 6
= 3363 2279
= 1 3289
refl 3270
law 3366
subst 3365 3270 3291 3308 3367
refl 3362
law 3369
subst 3364 3291 3270 3368 3370
= 1 3363
addS 3291 1
law 3373
subst 3372 3362 3358 3374 3370
subst 3361 3362 3317 3371 3375
= 3355 166
+ 3349 1
+ 309 5
= 3378 3379
+ 273 5
+ 3381 1
+ 274 5
= 3382 3383
all 3384
spec 29 52 365
spec 3385 1 3386
spec 3380 5 3387
refl 3353
law 3389
subst 3377 3352 3357 3388 3390
subst 3356 3358 3317 3376 3391
addS 53 5
law 3393
subst 3351 3353 3317 3392 3394
= 3346 2283
refl 3345
law 3397
subst 3396 51 53 365 3398
subst 3347 3348 3317 3395 3399
mulS 6 1
law 3401
subst 3344 3345 3317 3400 3402
intro 3403
gen 3404
mp 3320 3342 3405
gen 3406
mp 56 3315 3407
intro 3408
* 0 166
= 3410 0
imp 49 3411
all 3412
* 0 0
= 3414 0
ind 49
mul0 0
law 3417
mp 3415 3416 3418
* 0 6
= 3420 1
+ 48 0
+ 3279 0
= 3423 1
add0 48
law 3425
subst 3424 48 0 365 3426
mulS 0 1
law 3428
subst 3421 3422 0 3427 3429
intro 3430
gen 3431
mp 3413 3419 3432
mp 50 3409 3433
intro 3434
= 95 25
imp 3436 778
= 110 8
imp 3438 870
all 3439
spec 40 17 365
spec 3440 5 3441
spec 3437 1 3442
= 117 1
= 2391 1
spec 14 5 2039
subst 3445 13 8 3446 365
subst 3444 42 8 3447 2434
mp 36 3443 3448
intro 3449
gen 3450
gen 3451
gen 3452
mp 47 3435 3453
intro 3454
+ 17 166
= 3456 2277
imp 3457 37
imp 38 3458
all 3459
= 2046 2044
imp 3461 86
ind 38
subst 3105 2044 1 2050 365
subst 250 2046 1 3464 2300
intro 3465
mp 3462 3463 3466
= 2386 9
inj 25 8
law 3469
+ 94 6
= 3471 1
subst 3472 2277 9 3258 365
= 1 3471
addS 17 1
law 3475
refl 3456
law 3477
subst 3474 3456 2386 3476 3478
subst 2389 3456 9 3473 3479
mp 3468 3470 3480
mp 36 365 3481
intro 3482
intro 3483
gen 3484
mp 3460 3467 3485
gen 3486
gen 3487
mp 41 3455 3488
intro 3489
+ 94 18
= 3491 1
+ 3128 5
= 3493 1
+ 2917 1
+ 17 94
+ 3496 1
+ 17 95
= 3497 3498
spec 2895 17 2896
spec 3499 1 3500
= 3493 13
spec 2402 5 2403
refl 19
law 3504
subst 3502 18 2917 3503 3505
subst 3494 3495 31 3501 3506
= 1 3493
+ 3128 1
+ 94 25
= 3509 3510
= 3029 2938
all 3512
spec 23 17 365
spec 3513 5 3514
spec 3511 1 3515
subst 3508 19 20 3516 3505
subst 3492 19 31 3507 3517
gen 3518
gen 3519
gen 3520
mp 35 3490 3521
intro 3522
+ 17 13
+ 117 17
= 1 3525
spec 3513 1 3514
spec 2894 5 3527
refl 26
law 3529
subst 3526 26 3524 3528 3530
= 3491 95
refl 20
law 3533
subst 3532 8 13 2311 3534
subst 3492 3524 26 3531 3535
subst 3494 20 26 3536 3516
gen 3537
gen 3538
gen 3539
mp 30 3523 3540
intro 3541
+ 18 166
+ 17 2277
= 3543 3544
imp 21 3545
all 3546
+ 8 0
+ 5 2044
= 3548 3549
ind 21
+ 18 0
= 3552 1
= 18 25
= 1 2046
refl 2044
law 3556
subst 3555 2044 1 2050 3557
refl 8
law 3559
subst 3554 1 2044 3558 3560
add0 8
law 3562
subst 3553 8 3549 3561 3563
mp 3550 3551 3564
+ 3128 6
= 3566 1
s 19
s 3493
= 3569 1
s 20
s 3491
= 3572 1
+ 17 9
+ 94 3211
= 3575 95
= 1 2291
subst 3577 2277 9 3258 2359
refl 3574
law 3579
subst 3576 9 2277 3578 3580
= 1 3575
addS 17 8
law 3583
subst 3582 3574 3571 3584 3580
subst 3573 3574 3544 3581 3585
= 3569 166
refl 3568
law 3588
subst 3587 19 20 365 3589
subst 3570 3571 3544 3586 3590
addS 18 1
law 3592
subst 3567 3568 3544 3591 3593
intro 3594
gen 3595
mp 3547 3565 3596
gen 3597
gen 3598
mp 24 3542 3599
intro 3600
+ 166 5
= 2277 3602
imp 14 3603
all 3604
= 2044 2
ind 14
+ 0 5
= 1 3608
refl 2
law 3610
subst 3609 2 1 3115 3611
subst 3103 1 2 3612 2050
mp 3606 3607 3613
= 3211 1
s 13
+ 6 17
= 1 3617
spec 11 1 365
spec 10 5 3619
refl 3602
law 3621
subst 3618 3602 3616 3620 3622
= 3211 166
refl 9
law 3625
subst 3624 8 13 365 3626
subst 3615 3616 3602 3623 3627
subst 2292 9 3602 3628 3258
intro 3629
gen 3630
mp 3605 3614 3631
gen 3632
mp 16 3601 3633
intro 3634
+ 6 166
s 2277
= 3636 3637
imp 10 3638
all 3639
+ 166 0
= 3641 2045
ind 10
+ 6 0
= 3644 1
subst 2230 1 2044 3558 2253
add0 166
law 3647
subst 3645 166 2045 3646 3648
mp 3642 3643 3649
+ 141 6
= 3651 1
s 7
s 2293
= 3654 1
s 9
s 3211
= 3657 166
refl 3656
law 3659
subst 3658 9 2277 3578 3660
= 3654 166
refl 3653
law 3663
subst 3662 7 9 365 3664
subst 3655 3656 3637 3661 3665
addS 6 1
law 3667
subst 3652 3653 3637 3666 3668
intro 3669
gen 3670
mp 3640 3650 3671
gen 3672
mp 12 3635 3673
intro 3674
+ 0 166
= 3676 166
imp 3 3677
all 3678
+ 0 0
= 3680 0
ind 3
add0 0
law 3683
mp 3681 3682 3684
+ 0 6
= 3686 1
s 2
s 3608
= 3689 166
refl 3688
law 3691
subst 3690 2 1 365 3692
addS 0 1
law 3694
subst 3687 3688 166 3693 3695
intro 3696
gen 3697
mp 3679 3685 3698
mp 4 3675 3699"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (((n1 = n0) → ((n2 = (Nat.succ 0)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))))) → ((n1 = n0) ∧ (n2 = (Nat.succ 0)))))))) :=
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
