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
s 83
+ 84 2
* 83 14
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 0 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
= 32 87
imp 101 10
all 102
imp 103 10
+ 92 6
= 0 105
imp 106 10
all 107
imp 108 10
imp 109 10
imp 104 110
imp 111 10
= 2 83
imp 112 113
imp 100 114
all 115
all 116
all 117
+ 5 2
v n10
= 119 120
imp 121 10
all 122
imp 123 10
+ 83 2
= 125 87
imp 126 10
all 127
imp 128 10
+ 92 82
= 0 130
imp 131 10
all 132
imp 133 10
imp 134 10
imp 129 135
imp 136 10
v n5
+ 138 2
v n9
= 139 140
imp 141 10
all 142
imp 143 10
+ 4 0
= 145 40
s 138
v n16
* 147 148
s 149
= 3 150
imp 151 10
all 152
imp 153 10
v n17
* 2 150
+ 156 0
= 155 157
imp 158 10
all 159
imp 160 10
imp 161 10
imp 154 162
imp 163 10
* 5 148
s 165
= 25 166
imp 167 10
all 168
imp 169 10
* 2 166
+ 171 14
= 155 172
imp 173 10
all 174
imp 175 10
imp 176 10
imp 170 177
imp 178 10
* 147 33
s 180
= 32 181
imp 182 10
all 183
imp 184 10
* 2 181
+ 186 6
= 40 187
imp 188 10
all 189
imp 190 10
imp 191 10
imp 185 192
imp 193 10
* 0 14
+ 6 195
s 196
+ 197 2
s 147
* 199 33
s 200
= 198 201
imp 202 10
all 203
imp 204 10
* 2 201
+ 206 196
= 40 207
imp 208 10
all 209
imp 210 10
imp 211 10
imp 205 212
imp 213 10
imp 194 214
imp 179 215
imp 164 216
imp 146 217
imp 144 218
all 219
all 220
all 221
all 222
all 223
s 5
* 225 14
s 226
= 32 227
imp 228 10
all 229
imp 230 10
* 2 227
+ 232 6
= 0 233
imp 234 10
all 235
imp 236 10
imp 237 10
imp 231 238
imp 239 10
v n11
* 225 241
s 242
= 32 243
imp 244 10
all 245
imp 246 10
v n12
* 2 243
+ 249 6
= 248 250
imp 251 10
all 252
imp 253 10
imp 254 10
imp 247 255
imp 256 10
imp 240 257
imp 224 258
imp 137 259
imp 124 260
all 261
all 262
all 263
all 264
+ 147 2
= 266 26
imp 267 10
all 268
imp 269 10
* 83 0
s 271
= 125 272
imp 273 10
all 274
imp 275 10
* 2 272
+ 277 82
= 4 278
imp 279 10
all 280
imp 281 10
imp 282 10
imp 276 283
imp 284 10
= 139 120
imp 286 10
all 287
imp 288 10
= 145 140
* 147 248
s 291
= 3 292
imp 293 10
all 294
imp 295 10
v n13
* 2 292
+ 298 0
= 297 299
imp 300 10
all 301
imp 302 10
imp 303 10
imp 296 304
imp 305 10
* 5 248
s 307
= 25 308
imp 309 10
all 310
imp 311 10
* 2 308
+ 313 14
= 297 314
imp 315 10
all 316
imp 317 10
imp 318 10
imp 312 319
imp 320 10
* 147 40
s 322
= 32 323
imp 324 10
all 325
imp 326 10
* 2 323
+ 328 6
= 140 329
imp 330 10
all 331
imp 332 10
imp 333 10
imp 327 334
imp 335 10
* 199 40
s 337
= 198 338
imp 339 10
all 340
imp 341 10
* 2 338
+ 343 196
= 140 344
imp 345 10
all 346
imp 347 10
imp 348 10
imp 342 349
imp 350 10
imp 336 351
imp 321 352
imp 306 353
imp 290 354
imp 289 355
all 356
all 357
all 358
all 359
all 360
* 199 0
s 362
= 25 363
imp 364 10
all 365
imp 366 10
* 2 363
+ 368 14
= 4 369
imp 370 10
all 371
imp 372 10
imp 373 10
imp 367 374
imp 375 10
= 32 201
imp 377 10
all 378
imp 379 10
+ 206 6
= 40 381
imp 382 10
all 383
imp 384 10
imp 385 10
imp 380 386
imp 387 10
= 2 6
imp 388 389
imp 376 390
imp 361 391
imp 285 392
imp 270 393
imp 265 394
all 395
all 396
all 397
all 398
all 399
all 400
all 401
all 402
* 83 4
s 404
= 85 405
imp 406 10
all 407
imp 408 10
* 2 405
+ 410 83
= 138 411
imp 412 10
all 413
imp 414 10
imp 415 10
imp 409 416
imp 417 10
= 139 82
imp 419 10
all 420
imp 421 10
= 145 82
* 147 140
s 424
= 3 425
imp 426 10
all 427
imp 428 10
* 2 425
+ 430 0
= 120 431
imp 432 10
all 433
imp 434 10
imp 435 10
imp 429 436
imp 437 10
* 5 140
s 439
= 25 440
imp 441 10
all 442
imp 443 10
* 2 440
+ 445 14
= 120 446
imp 447 10
all 448
imp 449 10
imp 450 10
imp 444 451
imp 452 10
imp 453 215
imp 438 454
imp 423 455
imp 422 456
all 457
all 458
all 459
all 460
all 461
* 84 14
s 463
= 32 464
imp 465 10
all 466
imp 467 10
* 2 464
+ 469 6
= 0 470
imp 471 10
all 472
imp 473 10
imp 474 10
imp 468 475
imp 476 10
imp 477 113
imp 462 478
imp 137 479
imp 418 480
all 481
all 482
all 483
all 484
all 485
* 84 4
s 487
= 85 488
imp 489 10
all 490
imp 491 10
* 2 488
+ 493 83
= 138 494
imp 495 10
all 496
imp 497 10
imp 498 10
imp 492 499
imp 500 10
= 139 83
imp 502 10
all 503
imp 504 10
= 145 83
imp 506 455
imp 505 507
all 508
all 509
all 510
all 511
all 512
s 84
* 514 14
s 515
= 32 516
imp 517 10
all 518
imp 519 10
* 2 516
+ 521 6
= 0 522
imp 523 10
all 524
imp 525 10
imp 526 10
imp 520 527
imp 528 10
= 2 84
imp 529 530
imp 513 531
imp 137 532
imp 501 533
imp 418 534
all 535
all 536
all 537
all 538
all 539
+ 514 2
* 514 4
s 542
= 541 543
imp 544 10
all 545
imp 546 10
* 2 543
+ 548 84
= 138 549
imp 550 10
all 551
imp 552 10
imp 553 10
imp 547 554
imp 555 10
= 139 84
imp 557 10
all 558
imp 559 10
= 145 84
imp 561 455
imp 560 562
all 563
all 564
all 565
all 566
all 567
s 514
* 569 14
s 570
= 32 571
imp 572 10
all 573
imp 574 10
* 2 571
+ 576 6
= 0 577
imp 578 10
all 579
imp 580 10
imp 581 10
imp 575 582
imp 583 10
s 569
= 2 585
imp 584 586
imp 568 587
imp 137 588
imp 556 589
imp 501 590
imp 418 591
all 592
all 593
all 594
all 595
all 596
imp 597 10
imp 540 598
imp 599 10
imp 600 10
imp 486 601
imp 602 10
imp 603 10
imp 403 604
imp 605 10
imp 606 10
imp 118 607
imp 608 10
imp 609 10
imp 81 610
imp 611 10"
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
s 51
+ 717 1
* 51 17
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 112 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
= 7 720
imp 734 89
all 735
imp 736 89
+ 725 5
= 112 738
imp 739 89
all 740
imp 741 89
imp 742 89
imp 737 743
imp 744 89
= 1 51
imp 745 746
imp 733 747
all 748
all 749
all 750
v n10
= 562 752
imp 753 89
all 754
imp 755 89
= 216 720
imp 757 89
all 758
imp 759 89
+ 725 0
= 112 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 760 766
imp 767 89
+ 364 1
v n9
= 769 770
imp 771 89
all 772
imp 773 89
+ 127 112
= 775 690
v n16
* 563 777
s 778
= 665 779
imp 780 89
all 781
imp 782 89
v n17
* 1 779
+ 785 112
= 784 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 783 791
imp 792 89
* 561 777
s 794
= 169 795
imp 796 89
all 797
imp 798 89
* 1 795
+ 800 17
= 784 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 799 806
imp 807 89
* 563 519
s 809
= 7 810
imp 811 89
all 812
imp 813 89
* 1 810
+ 815 5
= 690 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 814 821
imp 822 89
+ 5 348
s 824
+ 825 1
s 563
* 827 519
s 828
= 826 829
imp 830 89
all 831
imp 832 89
* 1 829
+ 834 824
= 690 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 833 840
imp 841 89
imp 823 842
imp 808 843
imp 793 844
imp 776 845
imp 774 846
all 847
all 848
all 849
all 850
all 851
s 561
* 853 17
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
v n11
* 853 869
s 870
= 7 871
imp 872 89
all 873
imp 874 89
v n12
* 1 871
+ 877 5
= 876 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 875 883
imp 884 89
imp 868 885
imp 852 886
imp 768 887
imp 756 888
all 889
all 890
all 891
all 892
+ 563 1
= 894 512
imp 895 89
all 896
imp 897 89
* 51 112
s 899
= 216 900
imp 901 89
all 902
imp 903 89
* 1 900
+ 905 0
= 127 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 904 911
imp 912 89
= 769 752
imp 914 89
all 915
imp 916 89
= 775 770
* 563 876
s 919
= 665 920
imp 921 89
all 922
imp 923 89
v n13
* 1 920
+ 926 112
= 925 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 924 932
imp 933 89
* 561 876
s 935
= 169 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 17
= 925 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
* 563 690
s 950
= 7 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 5
= 770 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
* 827 690
s 965
= 826 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 824
= 770 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
imp 964 979
imp 949 980
imp 934 981
imp 918 982
imp 917 983
all 984
all 985
all 986
all 987
all 988
* 827 112
s 990
= 169 991
imp 992 89
all 993
imp 994 89
* 1 991
+ 996 17
= 127 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 995 1002
imp 1003 89
= 7 829
imp 1005 89
all 1006
imp 1007 89
+ 834 5
= 690 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
= 1 5
imp 1016 1017
imp 1004 1018
imp 989 1019
imp 913 1020
imp 898 1021
imp 893 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
all 1030
* 51 127
s 1032
= 718 1033
imp 1034 89
all 1035
imp 1036 89
* 1 1033
+ 1038 51
= 364 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1037 1044
imp 1045 89
= 769 0
imp 1047 89
all 1048
imp 1049 89
= 775 0
* 563 770
s 1052
= 665 1053
imp 1054 89
all 1055
imp 1056 89
* 1 1053
+ 1058 112
= 752 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1057 1064
imp 1065 89
* 561 770
s 1067
= 169 1068
imp 1069 89
all 1070
imp 1071 89
* 1 1068
+ 1073 17
= 752 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1072 1079
imp 1080 89
imp 1081 843
imp 1066 1082
imp 1051 1083
imp 1050 1084
all 1085
all 1086
all 1087
all 1088
all 1089
* 717 17
s 1091
= 7 1092
imp 1093 89
all 1094
imp 1095 89
* 1 1092
+ 1097 5
= 112 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1096 1103
imp 1104 89
imp 1105 746
imp 1090 1106
imp 768 1107
imp 1046 1108
all 1109
all 1110
all 1111
all 1112
all 1113
* 717 127
s 1115
= 718 1116
imp 1117 89
all 1118
imp 1119 89
* 1 1116
+ 1121 51
= 364 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 1120 1127
imp 1128 89
= 769 51
imp 1130 89
all 1131
imp 1132 89
= 775 51
imp 1134 1083
imp 1133 1135
all 1136
all 1137
all 1138
all 1139
all 1140
s 717
* 1142 17
s 1143
= 7 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 5
= 112 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
= 1 717
imp 1157 1158
imp 1141 1159
imp 768 1160
imp 1129 1161
imp 1046 1162
all 1163
all 1164
all 1165
all 1166
all 1167
+ 1142 1
* 1142 127
s 1170
= 1169 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 717
= 364 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
= 769 717
imp 1185 89
all 1186
imp 1187 89
= 775 717
imp 1189 1083
imp 1188 1190
all 1191
all 1192
all 1193
all 1194
all 1195
s 1142
* 1197 17
s 1198
= 7 1199
imp 1200 89
all 1201
imp 1202 89
* 1 1199
+ 1204 5
= 112 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1203 1210
imp 1211 89
s 1197
= 1 1213
imp 1212 1214
imp 1196 1215
imp 768 1216
imp 1184 1217
imp 1129 1218
imp 1046 1219
all 1220
all 1221
all 1222
all 1223
all 1224
imp 1225 89
imp 1168 1226
imp 1227 89
imp 1228 89
imp 1114 1229
imp 1230 89
imp 1231 89
imp 1031 1232
imp 1233 89
imp 1234 89
imp 751 1235
imp 1236 89
hyp
mp 716 1238 1238
mp 751 1238 1238
mp 1031 1238 1238
mp 1114 1238 1238
mp 1168 1238 1238
mp 1225 1243 1238
intro 1244
mp 1228 1242 1245
intro 1246
mp 1231 1241 1247
intro 1248
mp 1234 1240 1249
intro 1250
mp 1237 1239 1251
intro 1252
intro 1253
* 51 717
+ 0 1255
* 51 51
+ 1256 1257
* 717 51
+ 1258 1259
= 1260 1
+ 51 51
+ 51 1262
+ 51 1263
+ 51 1264
= 1213 1
+ 1264 51
= 1267 1
+ 1263 51
+ 51 1269
= 1270 216
= 1269 1
+ 1262 51
+ 51 1273
= 1274 216
+ 1262 1
+ 51 216
= 1276 1277
+ 51 5
+ 1279 1
+ 51 8
= 1280 1281
all 1282
spec 23 51 1238
spec 1283 51 1284
spec 1278 51 1285
refl 1274
law 1287
subst 1275 1273 1263 1286 1288
+ 1263 1
+ 51 1276
= 1290 1291
spec 1283 1262 1284
spec 1292 51 1293
subst 1272 1274 1264 1289 1294
refl 1270
law 1296
subst 1271 1269 1264 1295 1297
+ 1264 1
+ 51 1290
= 1299 1300
spec 1283 1263 1284
spec 1301 51 1302
subst 1268 1270 1265 1298 1303
s 1264
= 1 1267
+ 1264 0
s 1307
= 1308 193
add0 1264
law 1310
refl 1308
law 1312
subst 1309 1307 1264 1311 1313
addS 1264 0
law 1315
subst 1268 1308 1305 1314 1316
refl 1267
law 1318
subst 1306 1267 1305 1317 1319
= 1213 193
= 1197 1
s 1263
= 1 1269
+ 1263 0
s 1325
= 1326 193
add0 1263
law 1328
refl 1326
law 1330
subst 1327 1325 1263 1329 1331
addS 1263 0
law 1333
subst 1272 1326 1323 1332 1334
refl 1269
law 1336
subst 1324 1269 1323 1335 1337
= 1197 193
= 1142 1
s 1262
= 1 1273
= 1273 1
+ 1262 0
s 1344
= 1345 193
add0 1262
law 1347
refl 1345
law 1349
subst 1346 1344 1262 1348 1350
addS 1262 0
law 1352
subst 1343 1345 1341 1351 1353
refl 1273
law 1355
subst 1342 1273 1341 1354 1356
= 1142 193
= 1 1262
= 1262 1
+ 51 0
s 1361
= 1362 193
add0 51
law 1364
refl 1362
law 1366
subst 1363 1361 51 1365 1367
addS 51 0
law 1369
subst 1360 1362 717 1368 1370
refl 1262
law 1372
subst 1359 1262 717 1371 1373
refl 1142
law 1375
subst 1358 717 1262 1374 1376
subst 1340 1341 1273 1357 1377
subst 1340 1273 1263 1286 1378
refl 1197
law 1380
subst 1339 1142 1263 1379 1381
subst 1322 1323 1269 1338 1382
subst 1322 1269 1264 1295 1383
refl 1213
law 1385
subst 1321 1197 1264 1384 1386
subst 1266 1305 1267 1320 1387
subst 1266 1267 1265 1304 1388
subst 1214 1213 1265 1389 1386
+ 1263 1262
= 1391 1
+ 1262 1262
+ 51 1393
= 1394 216
spec 1278 1262 1285
refl 1394
law 1397
subst 1395 1393 1264 1396 1398
spec 1292 1262 1293
subst 1392 1394 1265 1399 1400
+ 1263 1259
= 1402 1290
= 1259 1
* 1262 51
= 1405 1
+ 1257 1257
= 1407 1
+ 51 1257
= 1409 216
spec 56 51 1238
refl 1409
law 1412
subst 1410 1257 51 1411 1413
+ 1 1257
= 1407 1415
refl 1407
law 1417
subst 1416 1257 51 1411 1418
subst 1408 1409 1262 1414 1419
* 1262 1
+ 55 55
= 1421 1422
* 1279 1
+ 55 59
= 1424 1425
all 1426
spec 80 51 1238
spec 1427 51 1428
spec 1423 51 1429
subst 1406 1407 1262 1420 1430
= 1259 52
refl 1259
law 1433
subst 1432 717 1262 1374 1434
subst 1404 1405 1262 1431 1435
refl 1402
law 1437
subst 1403 1259 1262 1436 1438
+ 1 1259
= 1260 1440
= 1258 1
+ 1262 1257
= 1443 1276
refl 1443
law 1445
subst 1444 1257 51 1411 1446
= 1258 1415
= 1256 1
+ 0 1262
spec 3 1262 1238
= 1256 2
= 1255 1
* 51 1262
= 1454 1
* 51 216
+ 1257 55
= 1456 1457
* 51 8
* 51 5
+ 1460 55
= 1459 1461
all 1462
spec 74 51 1238
spec 1463 51 1464
spec 1458 51 1465
subst 1455 1407 1262 1420 1466
= 1255 55
refl 1255
law 1469
subst 1468 717 1262 1374 1470
subst 1453 1454 1262 1467 1471
refl 1256
law 1473
subst 1452 1255 1262 1472 1474
subst 1449 1450 1262 1451 1475
refl 1258
law 1477
subst 1448 1256 1262 1476 1478
subst 1442 1443 1273 1447 1479
subst 1442 1273 1263 1286 1480
refl 1260
law 1482
subst 1441 1258 1263 1481 1483
subst 1261 1402 1391 1439 1484
subst 1261 1391 1265 1401 1485
subst 1261 1265 1213 1390 1486
s 1260
+ 1488 1
= 1489 1199
imp 1490 89
all 1491
imp 1492 89
+ 1204 1260
= 112 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1493 1499
imp 1500 89
* 1197 112
s 1502
= 169 1503
imp 1504 89
all 1505
imp 1506 89
* 1 1503
+ 1508 17
= 127 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1507 1514
imp 1515 89
= 7 1503
imp 1517 89
all 1518
imp 1519 89
+ 1508 5
= 127 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 1528 104
imp 1516 1529
* 1197 127
s 1531
= 169 1532
imp 1533 89
all 1534
imp 1535 89
* 1 1532
+ 1537 17
= 364 1538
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
= 364 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 1557 104
imp 1545 1558
all 1559
= 169 384
imp 1561 89
all 1562
imp 1563 89
* 1 384
+ 1565 17
= 512 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
= 7 384
imp 1574 89
all 1575
imp 1576 89
+ 1565 5
= 512 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1577 1583
imp 1584 89
imp 1585 104
imp 1573 1586
all 1587
all 1588
= 519 462
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 460 1594
imp 1595 89
= 519 617
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 616 1601
imp 1602 89
imp 1603 104
imp 1596 1604
all 1605
all 1606
all 1607
spec 630 17 1238
spec 1608 5 1609
spec 1589 1142 1610
spec 1560 1 1611
spec 1530 1260 1612
mp 1212 1613 1238
s 1258
+ 1615 1
= 1616 1144
imp 1617 89
all 1618
imp 1619 89
+ 1149 1258
= 112 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1620 1626
imp 1627 89
+ 717 0
= 1629 717
= 718 717
imp 1631 89
all 1632
imp 1633 89
* 1142 364
s 1635
= 1169 1636
imp 1637 89
all 1638
imp 1639 89
* 1 1636
+ 1641 717
= 512 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1640 1647
imp 1648 89
* 51 364
s 1650
= 718 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 51
= 512 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
* 1142 112
s 1665
= 7 1666
imp 1667 89
all 1668
imp 1669 89
* 1 1666
+ 1671 5
= 127 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1670 1677
imp 1678 89
+ 5 1259
s 1680
+ 1681 1
= 1682 1503
imp 1683 89
all 1684
imp 1685 89
+ 1508 1680
= 127 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 1679 1694
imp 1664 1695
imp 1649 1696
imp 1630 1697
imp 1634 1698
* 1142 512
s 1700
= 1169 1701
imp 1702 89
all 1703
imp 1704 89
* 1 1701
+ 1706 717
= 519 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1705 1712
imp 1713 89
* 51 512
s 1715
= 169 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 17
= 519 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
= 7 1171
imp 1730 89
all 1731
imp 1732 89
+ 1176 5
= 364 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1733 1739
imp 1740 89
+ 5 1091
s 1742
+ 1743 1
= 1744 1532
imp 1745 89
all 1746
imp 1747 89
+ 1537 1742
= 364 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1748 1754
imp 1755 89
imp 1741 1756
imp 1729 1757
imp 1714 1758
imp 1630 1759
imp 1634 1760
all 1761
* 1142 519
s 1763
= 665 1764
imp 1765 89
all 1766
imp 1767 89
* 1 1764
+ 1769 112
= 690 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1768 1775
imp 1776 89
* 51 519
s 1778
= 169 1779
imp 1780 89
all 1781
imp 1782 89
* 1 1779
+ 1784 17
= 690 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1783 1790
imp 1791 89
= 7 1636
imp 1793 89
all 1794
imp 1795 89
+ 1641 5
= 512 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1796 1802
imp 1803 89
* 1197 364
s 1805
= 826 1806
imp 1807 89
all 1808
imp 1809 89
* 1 1806
+ 1811 824
= 512 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1810 1817
imp 1818 89
imp 1804 1819
imp 1792 1820
imp 1777 1821
imp 1630 1822
imp 1634 1823
all 1824
all 1825
+ 717 112
= 1827 717
* 1142 690
s 1829
= 665 1830
imp 1831 89
all 1832
imp 1833 89
* 1 1830
+ 1835 112
= 770 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1834 1841
imp 1842 89
* 561 690
s 1844
= 169 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 17
= 770 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
= 7 1701
imp 1859 89
all 1860
imp 1861 89
+ 1706 5
= 519 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1862 1868
imp 1869 89
* 1197 512
s 1871
= 826 1872
imp 1873 89
all 1874
imp 1875 89
* 1 1872
+ 1877 824
= 519 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1876 1883
imp 1884 89
imp 1870 1885
imp 1858 1886
imp 1843 1887
imp 1828 1888
imp 1634 1889
all 1890
all 1891
all 1892
spec 1195 717 1238
spec 1893 0 1894
spec 1826 717 1895
spec 1762 51 1896
spec 1699 1258 1897
spec 92 717 1238
mp 1634 1898 1899
= 1629 1
refl 717
law 1902
subst 1158 717 1262 1374 1903
+ 1 0
= 1629 1905
refl 1629
law 1907
subst 1906 717 1262 1374 1908
subst 1901 1344 1262 1348 1909
subst 1901 1262 717 1904 1910
mp 1630 1900 1911
mp 1184 1912 1238
mp 1046 1913 1238
s 1256
+ 1915 1
= 1916 1092
imp 1917 89
all 1918
imp 1919 89
+ 1097 1256
= 112 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1927 89
= 1262 717
= 216 717
imp 1930 89
all 1931
imp 1932 89
* 717 364
s 1934
= 718 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 51
= 512 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1939 1946
imp 1947 89
* 717 112
s 1949
= 7 1950
imp 1951 89
all 1952
imp 1953 89
* 1 1950
+ 1955 5
= 127 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1954 1961
imp 1962 89
+ 5 1257
s 1964
+ 1965 1
= 1966 1666
imp 1967 89
all 1968
imp 1969 89
+ 1671 1964
= 127 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1970 1976
imp 1977 89
imp 1963 1978
imp 1948 1979
imp 1948 1980
imp 1929 1981
imp 1933 1982
* 717 512
s 1984
= 718 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 51
= 519 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
= 169 1985
imp 1999 89
all 2000
imp 2001 89
+ 1990 17
= 519 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
= 7 1116
imp 2011 89
all 2012
imp 2013 89
+ 1121 5
= 364 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2014 2020
imp 2021 89
+ 5 719
s 2023
+ 2024 1
= 2025 1171
imp 2026 89
all 2027
imp 2028 89
+ 1176 2023
= 364 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2029 2035
imp 2036 89
imp 2022 2037
imp 2010 2038
imp 1998 2039
imp 1929 2040
imp 1933 2041
all 2042
* 717 519
s 2044
= 665 2045
imp 2046 89
all 2047
imp 2048 89
* 1 2045
+ 2050 112
= 690 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2049 2056
imp 2057 89
= 169 2045
imp 2059 89
all 2060
imp 2061 89
+ 2050 17
= 690 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2062 2068
imp 2069 89
= 7 1935
imp 2071 89
all 2072
imp 2073 89
+ 1940 5
= 512 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
= 826 1636
imp 2083 89
all 2084
imp 2085 89
+ 1641 824
= 512 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2086 2092
imp 2093 89
imp 2082 2094
imp 2070 2095
imp 2058 2096
imp 1929 2097
imp 1933 2098
all 2099
all 2100
+ 51 112
= 2102 717
* 717 690
s 2104
= 665 2105
imp 2106 89
all 2107
imp 2108 89
* 1 2105
+ 2110 112
= 770 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
= 7 1985
imp 2119 89
all 2120
imp 2121 89
+ 1990 5
= 519 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
= 826 1701
imp 2131 89
all 2132
imp 2133 89
+ 1706 824
= 519 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2134 2140
imp 2141 89
imp 2130 2142
imp 1858 2143
imp 2118 2144
imp 2103 2145
imp 1933 2146
all 2147
all 2148
all 2149
spec 1195 51 1238
spec 2150 51 2151
spec 2101 51 2152
spec 2043 51 2153
spec 1983 1256 2154
spec 102 51 1238
mp 1933 2155 2156
mp 1929 2157 1904
mp 1129 2158 1238
mp 1129 2159 1238
+ 0 717
= 2161 717
= 2 717
imp 2163 89
all 2164
imp 2165 89
= 7 900
imp 2167 89
all 2168
imp 2169 89
+ 905 5
= 127 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2170 2176
imp 2177 89
+ 5 1255
s 2179
+ 2180 1
= 2181 1950
imp 2182 89
all 2183
imp 2184 89
+ 1955 2179
= 127 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2185 2191
imp 2192 89
imp 2178 2193
imp 1649 2194
imp 1664 2195
imp 2162 2196
imp 2166 2197
= 718 1716
imp 2199 89
all 2200
imp 2201 89
+ 1721 51
= 519 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2202 2208
imp 2209 89
= 169 1701
imp 2211 89
all 2212
imp 2213 89
+ 1706 17
= 519 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2221 89
= 7 1033
imp 2223 89
all 2224
imp 2225 89
+ 1038 5
= 364 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2226 2232
imp 2233 89
= 2025 1116
imp 2235 89
all 2236
imp 2237 89
+ 1121 2023
= 364 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2238 2244
imp 2245 89
imp 2234 2246
imp 2222 2247
imp 2210 2248
imp 2162 2249
imp 2166 2250
all 2251
= 665 1779
imp 2253 89
all 2254
imp 2255 89
+ 1784 112
= 690 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
= 169 1764
imp 2265 89
all 2266
imp 2267 89
+ 1769 17
= 690 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2268 2274
imp 2275 89
= 7 1651
imp 2277 89
all 2278
imp 2279 89
+ 1656 5
= 512 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2280 2286
imp 2287 89
= 826 1935
imp 2289 89
all 2290
imp 2291 89
+ 1940 824
= 512 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2292 2298
imp 2299 89
imp 2288 2300
imp 2276 2301
imp 2264 2302
imp 2162 2303
imp 2166 2304
all 2305
all 2306
+ 0 112
= 2308 717
* 51 690
s 2310
= 665 2311
imp 2312 89
all 2313
imp 2314 89
* 1 2311
+ 2316 112
= 770 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2315 2322
imp 2323 89
= 7 1716
imp 2325 89
all 2326
imp 2327 89
+ 1721 5
= 519 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2328 2334
imp 2335 89
= 826 1985
imp 2337 89
all 2338
imp 2339 89
+ 1990 824
= 519 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2340 2346
imp 2347 89
imp 2336 2348
imp 1858 2349
imp 2324 2350
imp 2309 2351
imp 2166 2352
all 2353
all 2354
all 2355
spec 1195 0 1238
spec 2356 717 2357
spec 2307 51 2358
spec 2252 717 2359
spec 2198 0 2360
spec 97 717 1238
mp 2166 2361 2362
= 2161 1
= 2161 2
refl 2161
law 2366
subst 2365 717 1262 1374 2367
subst 2364 1450 1262 1451 2368
subst 2364 1262 717 1904 2369
mp 2162 2363 2370
mp 1046 2371 1238
mp 1184 2372 1238
mp 768 2373 1238
mp 1928 2160 2374
mp 1628 1914 2375
mp 1501 1614 2376
subst 104 1260 1213 1487 2377
intro 2378
intro 2379
intro 2380
intro 2381
intro 2382
intro 2383
gen 2384
gen 2385
gen 2386
gen 2387
gen 2388
mp 1225 1254 2389
intro 2390
+ 0 1257
+ 2392 1257
= 2393 1
= 2393 1415
= 2392 1
+ 0 51
spec 3 51 1238
= 2392 2
refl 2392
law 2400
subst 2399 1257 51 1411 2401
subst 2396 2397 51 2398 2402
refl 2393
law 2404
subst 2395 2392 51 2403 2405
subst 2394 1409 1262 1414 2406
subst 2394 1262 717 1904 2407
s 2393
+ 2409 1
= 2410 1144
imp 2411 89
all 2412
imp 2413 89
+ 1149 2393
= 112 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2414 2420
imp 2421 89
= 169 1666
imp 2423 89
all 2424
imp 2425 89
+ 1671 17
= 127 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2426 2432
imp 2433 89
imp 1679 104
imp 2434 2435
= 169 1171
imp 2437 89
all 2438
imp 2439 89
+ 1176 17
= 364 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2440 2446
imp 2447 89
imp 1741 104
imp 2448 2449
all 2450
spec 1589 717 1610
spec 2451 1 2452
spec 2436 2393 2453
mp 1157 2454 1238
s 2392
+ 2456 1
= 2457 1092
imp 2458 89
all 2459
imp 2460 89
+ 1097 2392
= 112 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2461 2467
imp 2468 89
= 1361 51
= 216 51
imp 2471 89
all 2472
imp 2473 89
imp 1664 1979
imp 1948 2475
imp 2470 2476
imp 2474 2477
imp 1729 2038
imp 1998 2479
imp 2470 2480
imp 2474 2481
all 2482
imp 1792 2095
imp 2058 2484
imp 2470 2485
imp 2474 2486
all 2487
all 2488
= 2102 51
imp 2490 2145
imp 2474 2491
all 2492
all 2493
all 2494
spec 1140 51 1238
spec 2495 0 2496
spec 2489 51 2497
spec 2483 51 2498
spec 2478 2392 2499
spec 92 51 1238
mp 2474 2500 2501
mp 2470 2502 1365
mp 1129 2503 1238
mp 1046 2504 1238
= 2397 51
= 2 51
imp 2507 89
all 2508
imp 2509 89
= 1966 1950
imp 2511 89
all 2512
imp 2513 89
+ 1955 1964
= 127 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2514 2520
imp 2521 89
imp 2178 2522
imp 1948 2523
imp 1664 2524
imp 2506 2525
imp 2510 2526
imp 2010 2247
imp 2210 2528
imp 2506 2529
imp 2510 2530
all 2531
imp 2070 2301
imp 2264 2533
imp 2506 2534
imp 2510 2535
all 2536
all 2537
= 2308 51
imp 2539 2351
imp 2510 2540
all 2541
all 2542
all 2543
spec 1140 0 1238
spec 2544 51 2545
spec 2538 51 2546
spec 2532 51 2547
spec 2527 0 2548
spec 97 51 1238
mp 2510 2549 2550
mp 2506 2551 2398
mp 1046 2552 1238
mp 1129 2553 1238
mp 768 2554 1238
mp 2469 2505 2555
mp 2422 2455 2556
subst 104 2393 717 2408 2557
intro 2558
intro 2559
intro 2560
intro 2561
intro 2562
gen 2563
gen 2564
gen 2565
gen 2566
gen 2567
mp 1168 2391 2568
intro 2569
= 169 1950
imp 2571 89
all 2572
imp 2573 89
+ 1955 17
= 127 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2574 2580
imp 2581 89
imp 1963 104
imp 2582 2583
= 169 1116
imp 2585 89
all 2586
imp 2587 89
+ 1121 17
= 364 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2022 104
imp 2596 2597
all 2598
spec 1589 51 1610
spec 2599 1 2600
spec 2584 2392 2601
mp 1105 2602 1238
+ 0 0
= 2604 0
= 2 0
imp 2606 89
all 2607
imp 2608 89
imp 1664 2523
imp 1664 2610
imp 2605 2611
imp 2609 2612
imp 1729 2247
imp 2210 2614
imp 2605 2615
imp 2609 2616
all 2617
imp 1792 2301
imp 2264 2619
imp 2605 2620
imp 2609 2621
all 2622
all 2623
= 2308 0
imp 2625 2351
imp 2609 2626
all 2627
all 2628
all 2629
spec 1089 0 1238
spec 2630 0 2631
spec 2624 51 2632
spec 2618 51 2633
spec 2613 0 2634
spec 92 0 1238
mp 2609 2635 2636
add0 0
law 2638
mp 2605 2637 2639
mp 1046 2640 1238
mp 1046 2641 1238
mp 768 2642 1238
mp 2469 2603 2643
subst 104 2392 51 2403 2644
intro 2645
intro 2646
intro 2647
intro 2648
gen 2649
gen 2650
gen 2651
gen 2652
gen 2653
mp 1114 2570 2654
intro 2655
= 169 829
imp 2657 89
all 2658
imp 2659 89
+ 834 17
= 690 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2660 2666
imp 2667 89
s 512
s 2669
* 2670 690
s 2671
= 169 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 17
= 770 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
= 7 2672
imp 2686 89
all 2687
imp 2688 89
+ 2677 5
= 770 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2689 2695
imp 2696 89
imp 2697 104
imp 2685 2698
s 519
s 2700
* 2701 770
s 2702
= 169 2703
imp 2704 89
all 2705
imp 2706 89
* 1 2703
+ 2708 17
= 752 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
= 7 2703
imp 2717 89
all 2718
imp 2719 89
+ 2708 5
= 752 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
imp 2728 104
imp 2716 2729
all 2730
* 283 752
s 2732
= 169 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 17
= 869 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
= 7 2733
imp 2747 89
all 2748
imp 2749 89
+ 2738 5
= 869 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2750 2756
imp 2757 89
imp 2758 104
imp 2746 2759
all 2760
all 2761
= 876 462
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 460 2767
imp 2768 89
= 876 617
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 616 2774
imp 2775 89
imp 2776 104
imp 2769 2777
all 2778
all 2779
all 2780
spec 630 519 1238
spec 2781 512 2782
spec 2762 561 2783
spec 2731 1 2784
spec 2699 5 2785
mp 1016 2786 1238
+ 2669 1
= 2788 519
imp 2789 89
all 2790
imp 2791 89
= 216 1033
imp 2793 89
all 2794
imp 2795 89
+ 1038 0
= 364 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2796 2802
imp 2803 89
= 769 869
imp 2805 89
all 2806
imp 2807 89
= 775 752
* 563 925
s 2810
= 665 2811
imp 2812 89
all 2813
imp 2814 89
v n14
* 1 2811
+ 2817 112
= 2816 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2815 2823
imp 2824 89
* 561 925
s 2826
= 169 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 17
= 2816 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
= 7 1053
imp 2841 89
all 2842
imp 2843 89
+ 1058 5
= 752 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2844 2850
imp 2851 89
* 827 770
s 2853
= 826 2854
imp 2855 89
all 2856
imp 2857 89
* 1 2854
+ 2859 824
= 752 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2858 2865
imp 2866 89
imp 2852 2867
imp 2840 2868
imp 2825 2869
imp 2809 2870
imp 2808 2871
all 2872
all 2873
all 2874
all 2875
all 2876
* 2670 127
s 2878
= 7 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 5
= 364 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
imp 2892 2697
imp 2877 2893
imp 2804 2894
imp 2792 2895
+ 2700 1
= 2897 690
imp 2898 89
all 2899
imp 2900 89
= 512 761
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 760 2906
imp 2907 89
= 769 876
imp 2909 89
all 2910
imp 2911 89
= 775 869
* 563 2816
s 2914
= 665 2915
imp 2916 89
all 2917
imp 2918 89
v n15
* 1 2915
+ 2921 112
= 2920 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2919 2927
imp 2928 89
* 561 2816
s 2930
= 169 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 17
= 2920 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
= 869 816
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 814 2949
imp 2950 89
= 869 835
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 833 2956
imp 2957 89
imp 2951 2958
imp 2944 2959
imp 2929 2960
imp 2913 2961
imp 2912 2962
all 2963
all 2964
all 2965
all 2966
all 2967
* 2701 17
s 2969
= 7 2970
imp 2971 89
all 2972
imp 2973 89
* 1 2970
+ 2975 5
= 512 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2974 2981
imp 2982 89
imp 2983 2728
imp 2968 2984
imp 2908 2985
imp 2901 2986
all 2987
s 690
+ 2989 1
= 2990 770
imp 2991 89
all 2992
imp 2993 89
= 769 925
imp 2995 89
all 2996
imp 2997 89
= 775 876
* 563 2920
s 3000
= 665 3001
imp 3002 89
all 3003
imp 3004 89
* 1 3001
+ 3006 112
= 777 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3005 3012
imp 3013 89
* 561 2920
s 3015
= 169 3016
imp 3017 89
all 3018
imp 3019 89
* 1 3016
+ 3021 17
= 777 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3020 3027
imp 3028 89
imp 3029 843
imp 3014 3030
imp 2999 3031
imp 2998 3032
all 3033
all 3034
all 3035
all 3036
all 3037
s 2989
* 3039 17
s 3040
= 7 3041
imp 3042 89
all 3043
imp 3044 89
* 1 3041
+ 3046 5
= 112 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3045 3052
imp 3053 89
* 3039 752
s 3055
= 7 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 5
= 869 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
imp 3054 3069
imp 3038 3070
imp 768 3071
imp 2994 3072
all 3073
all 3074
spec 892 127 1238
spec 3075 112 3076
spec 2988 17 3077
spec 2896 5 3078
mp 898 3079 1238
mp 913 3080 1238
mp 989 3081 1238
mp 1004 3082 1238
mp 2668 2787 3083
intro 3084
intro 3085
intro 3086
intro 3087
intro 3088
intro 3089
gen 3090
gen 3091
gen 3092
gen 3093
gen 3094
gen 3095
gen 3096
gen 3097
mp 1031 2656 3098
intro 3099
= 169 900
imp 3101 89
all 3102
imp 3103 89
+ 905 17
= 127 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3104 3110
imp 3111 89
imp 2178 104
imp 3112 3113
= 169 1033
imp 3115 89
all 3116
imp 3117 89
+ 1038 17
= 364 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3118 3124
imp 3125 89
imp 2234 104
imp 3126 3127
all 3128
spec 1589 0 1610
spec 3129 1 3130
spec 3114 51 3131
mp 745 3132 1238
mp 733 3133 1238
intro 3134
intro 3135
gen 3136
gen 3137
gen 3138
mp 751 3100 3139
intro 3140
imp 363 268
imp 229 3142
all 3143
+ 364 17
+ 3145 1
= 3146 5
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3144 3151
imp 3152 89
imp 3153 89
imp 229 3154
imp 3155 89
imp 3156 89
all 3157
+ 512 112
+ 3159 1
= 3160 5
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 271 3165
imp 3166 89
imp 3167 89
imp 229 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
spec 281 113 1238
spec 3173 5 3174
* 563 5
s 3176
= 562 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 127
= 17 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
= 169 519
imp 3191 89
all 3192
imp 3193 89
* 168 690
s 3195
= 7 3196
imp 3197 89
all 3198
imp 3199 89
* 1 3196
+ 3201 5
= 770 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3200 3207
imp 3208 89
imp 3209 325
imp 3194 3210
all 3211
all 3212
imp 3213 89
imp 3190 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 699 650
imp 683 3223
all 3224
all 3225
imp 3226 89
all 3227
= 769 5
imp 3229 89
all 3230
imp 3231 89
= 8 364
imp 3233 89
all 3234
imp 3235 89
imp 3236 268
imp 229 3237
all 3238
+ 512 1
= 3240 5
imp 3241 89
all 3242
imp 3243 89
imp 3209 650
imp 3194 3245
all 3246
all 3247
imp 3248 89
all 3249
imp 3250 89
imp 3244 3251
imp 3239 3252
imp 229 3253
+ 519 1
= 3255 5
imp 3256 89
all 3257
imp 3258 89
* 168 770
s 3260
= 7 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 5
= 752 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 650
imp 511 3275
all 3276
all 3277
imp 3278 89
all 3279
imp 3280 89
imp 3259 3281
imp 271 3282
imp 229 3283
all 3284
+ 690 1
= 3286 5
imp 3287 89
all 3288
imp 3289 89
= 869 521
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 518 3295
imp 3296 89
imp 3297 650
imp 511 3298
all 3299
all 3300
imp 3301 89
all 3302
imp 3303 89
imp 3290 3304
imp 271 3305
imp 229 3306
all 3307
all 3308
spec 663 127 1238
spec 3309 112 3310
spec 3285 17 3311
spec 3254 1 3312
mp 229 3313 1238
mp 3144 3314 1238
= 769 3145
imp 3316 89
all 3317
imp 3318 89
= 3240 3159
imp 3320 89
all 3321
imp 3322 89
imp 3164 3244
imp 3323 3324
= 3255 17
imp 3326 89
all 3327
imp 3328 89
imp 108 3259
imp 3329 3330
all 3331
+ 127 5
spec 125 127 1238
spec 3332 3333 3334
spec 3325 1 3335
= 3333 3333
spec 3317 5 1238
refl 3333
law 3339
mp 3337 3338 3340
intro 3341
mp 3319 3336 3342
mp 3150 3343 1238
mp 3232 3315 3344
* 2669 5
s 3346
= 894 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 364
= 17 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
= 169 690
imp 3361 89
all 3362
imp 3363 89
imp 3274 325
imp 3364 3365
all 3366
all 3367
imp 3368 89
imp 3360 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
* 563 112
s 3378
= 562 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 127
= 5 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
= 7 381
imp 3393 89
all 3394
imp 3395 89
* 1 381
+ 3397 5
= 127 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3396 3403
imp 3404 89
= 112 3398
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3396 3410
imp 3411 89
imp 3405 3412
imp 3194 3413
all 3414
all 3415
imp 3416 89
imp 3392 3417
imp 3418 89
imp 3419 89
all 3420
imp 3236 416
imp 229 3422
all 3423
= 8 512
imp 3425 89
all 3426
imp 3427 89
imp 3428 497
imp 229 3429
all 3430
* 2669 127
s 3432
= 169 3433
imp 3434 89
all 3435
imp 3436 89
* 1 3433
+ 3438 17
= 5 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
= 364 521
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 518 3451
imp 3452 89
imp 3453 535
imp 3364 3454
all 3455
all 3456
imp 3457 89
imp 3446 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 264 3463
imp 3431 3464
imp 493 3465
imp 264 368
imp 229 3467
all 3468
= 5 1566
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 1564 3474
imp 3475 89
= 512 692
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 689 3481
imp 3482 89
= 112 692
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 689 3488
imp 3489 89
imp 3483 3490
imp 511 3491
all 3492
all 3493
imp 3494 89
imp 3476 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 363 3500
imp 3469 3501
imp 359 3502
all 3503
spec 551 1 1238
spec 550 5 3505
spec 3504 112 3506
spec 3466 17 3507
mp 225 3508 1238
mp 3424 3509 1238
= 3160 17
imp 3511 89
all 3512
imp 3513 89
= 113 3159
imp 3515 89
all 3516
imp 3517 89
+ 519 127
= 128 3519
imp 3520 89
all 3521
imp 3522 89
+ 3519 1
= 3524 5
imp 3525 89
all 3526
imp 3527 89
imp 3528 635
imp 3523 3529
= 769 17
imp 3531 89
all 3532
imp 3533 89
imp 108 3232
imp 3534 3535
all 3536
spec 125 17 1238
spec 3537 3145 3538
spec 3530 5 3539
+ 17 364
= 3541 3145
spec 3516 364 1238
+ 1 112
= 113 3544
spec 15 17 1238
spec 3545 364 3546
mp 3542 3543 3547
intro 3548
mp 3518 3540 3549
mp 3514 3550 1238
mp 117 3510 3551
* 2700 5
s 3553
= 2788 3554
imp 3555 89
all 3556
imp 3557 89
* 1 3554
+ 3559 512
= 17 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3558 3565
imp 3566 89
= 169 770
imp 3568 89
all 3569
imp 3570 89
* 168 752
s 3572
= 7 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 5
= 869 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 325
imp 3571 3587
all 3588
all 3589
imp 3590 89
imp 3567 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
spec 3597 1 1238
imp 3209 3412
imp 3194 3601
all 3602
all 3603
imp 3604 89
imp 3392 3605
imp 3606 89
spec 3372 17 1238
mp 3392 1238 1238
= 665 690
imp 3610 89
all 3611
imp 3612 89
* 283 512
s 3614
= 7 3615
imp 3616 89
all 3617
imp 3618 89
* 1 3615
+ 3620 5
= 364 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3619 3626
imp 3627 89
= 127 3621
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3619 3633
imp 3634 89
imp 3628 3635
imp 3613 3636
= 364 692
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 689 3642
imp 3643 89
imp 3483 3644
imp 3571 3645
all 3646
spec 3647 5 1238
spec 3637 1 3648
mp 3194 3649 1238
* 283 770
s 3651
= 7 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 5
= 752 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
imp 3665 3628
imp 3613 3666
imp 3586 3483
imp 3571 3668
all 3669
spec 3670 5 1238
spec 3667 1 3671
mp 3194 3672 1238
mp 3209 3673 1238
mp 3405 3650 3674
intro 3675
intro 3676
gen 3677
gen 3678
mp 3604 3609 3679
intro 3680
mp 3607 3608 3681
intro 3682
mp 3374 3600 3683
intro 3684
intro 3685
mp 3416 1238 1238
intro 3687
intro 3688
mp 3418 1238 3689
intro 3690
dne 3691
mp 3416 3686 3692
intro 3693
intro 3609
intro 3695
mp 3418 1238 3696
intro 3697
dne 3698
mp 3392 3694 3699
intro 3700
mp 3419 3701 1238
mp 3599 1238 3702
intro 3703
gen 3704
mp 3421 3552 3705
intro 3706
dne 3707
mp 3377 1238 3708
intro 3709
gen 3710
mp 3228 3345 3711
intro 3712
dne 3713
intro 3714
mp 3150 1238 1238
intro 3716
intro 3717
mp 3152 1238 3718
intro 3719
dne 3720
mp 3150 3715 3721
intro 3722
mp 3144 1238 1238
intro 3724
intro 3725
mp 3152 1238 3726
intro 3727
dne 3728
mp 3144 3723 3729
intro 3730
mp 3153 1238 1238
intro 3732
intro 3733
mp 3155 1238 3734
intro 3735
dne 3736
mp 3153 3731 3737
intro 3738
mp 229 1238 1238
intro 3740
intro 3741
mp 3155 1238 3742
intro 3743
dne 3744
mp 229 3739 3745
intro 3746
mp 3156 3747 1238
mp 3222 1238 3748
intro 3749
gen 3750
mp 3158 3175 3751
intro 3752
dne 3753
gen 3754
gen 3755
gen 3756
gen 3757
mp 716 3141 3758
intro 3759
= 169 127
imp 3761 89
all 3762
imp 3763 89
imp 699 3412
imp 3764 3765
all 3766
all 3767
imp 3768 89
all 3769
imp 3770 89
imp 264 3771
all 3772
= 25 17
imp 3774 89
all 3775
imp 3776 89
spec 3772 5 1238
spec 92 5 1238
mp 3777 3778 3779
intro 3780
= 169 561
imp 3782 89
all 3783
imp 3784 89
imp 3785 3765
all 3786
all 3787
imp 3788 89
all 3789
imp 3790 89
imp 423 3791
imp 3772 3792
all 3793
= 2 17
imp 3795 89
all 3796
imp 3797 89
= 169 0
imp 3799 89
all 3800
imp 3801 89
imp 3802 651
all 3803
all 3804
imp 3805 89
all 3806
imp 3807 89
imp 3798 3808
ind 3772
= 512 3398
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3396 3815
imp 3816 89
= 0 318
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 307 3822
imp 3823 89
imp 3817 3824
imp 3802 3825
all 3826
all 3827
spec 3806 0 1238
= 169 17
imp 3830 89
all 3831
imp 3832 89
spec 181 5 1238
= 665 0
imp 3835 89
all 3836
imp 3837 89
= 665 5
imp 3839 89
all 3840
imp 3841 89
imp 97 3842
imp 3838 3843
= 562 17
imp 3845 89
all 3846
imp 3847 89
= 562 5
imp 3849 89
all 3850
imp 3851 89
imp 108 3852
imp 3848 3853
all 3854
spec 125 6 1238
spec 3855 0 3856
spec 3844 5 3857
mp 3802 3858 1238
spec 97 5 1238
mp 3798 3859 3860
mp 3833 3834 3861
intro 3862
dne 3863
intro 3864
intro 3865
gen 3866
gen 3867
mp 3828 3829 3868
intro 3869
intro 3870
mp 3809 3810 3871
mp 264 1238 1238
= 169 563
imp 3874 89
all 3875
imp 3876 89
imp 3209 535
imp 3877 3878
all 3879
all 3880
imp 3881 89
all 3882
imp 3883 89
= 519 3621
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3619 3889
imp 3890 89
imp 3891 89
all 3892
imp 699 89
all 3894
imp 3895 89
= 770 318
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 307 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
all 3906
spec 335 364 1238
spec 3907 127 3908
spec 3896 5 3909
= 169 2669
imp 3911 89
all 3912
imp 3913 89
imp 3274 3490
imp 3914 3915
all 3916
all 3917
imp 3918 89
all 3919
imp 3920 89
* 561 364
s 3922
= 169 3923
imp 3924 89
all 3925
imp 3926 89
* 1 3923
+ 3928 17
= 5 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3927 3934
imp 3935 89
imp 3644 3490
imp 683 3937
all 3938
all 3939
imp 3940 89
imp 3936 3941
imp 3942 89
imp 3943 89
all 3944
= 216 364
imp 3946 89
all 3947
imp 3948 89
= 59 512
imp 3950 89
all 3951
imp 3952 89
imp 3236 3953
imp 229 3954
all 3955
* 563 512
s 3957
= 169 3958
imp 3959 89
all 3960
imp 3961 89
* 1 3958
+ 3963 17
= 5 3964
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 3962 3969
imp 3970 89
= 512 3202
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3200 3976
imp 3977 89
= 112 3202
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3200 3983
imp 3984 89
imp 3978 3985
imp 3194 3986
all 3987
all 3988
imp 3989 89
imp 3971 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3236 3995
imp 3956 3996
imp 3949 3997
= 216 512
imp 3999 89
all 4000
imp 4001 89
= 59 519
imp 4003 89
all 4004
imp 4005 89
imp 264 4006
imp 229 4007
all 4008
* 283 519
s 4010
= 169 4011
imp 4012 89
all 4013
imp 4014 89
* 1 4011
+ 4016 17
= 5 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
= 519 3267
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 3265 4029
imp 4030 89
= 112 3267
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 3265 4036
imp 4037 89
imp 4031 4038
imp 511 4039
all 4040
all 4041
imp 4042 89
imp 4024 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 3428 4048
imp 4009 4049
imp 4002 4050
all 4051
= 690 521
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 518 4057
imp 4058 89
imp 4059 535
imp 511 4060
all 4061
all 4062
imp 4063 89
imp 507 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 264 4069
imp 500 4070
imp 493 4071
all 4072
all 4073
spec 551 5 1238
spec 4074 112 4075
spec 4052 17 4076
spec 3998 1 4077
mp 359 4078 1238
= 8 519
imp 4080 89
all 4081
imp 4082 89
imp 4083 3953
imp 229 4084
spec 4085 1 1238
mp 229 4086 1238
= 128 512
imp 4088 89
all 4089
imp 4090 89
= 25 364
imp 4092 89
all 4093
imp 4094 89
imp 3232 108
imp 4095 4096
spec 125 1 1238
spec 124 112 4098
spec 4097 364 4099
mp 363 4100 1238
mp 4091 4101 1238
mp 3428 4087 4102
intro 4103
intro 4104
gen 4105
mp 371 4079 4106
= 3255 127
imp 4108 89
all 4109
imp 4110 89
= 25 690
imp 4112 89
all 4113
imp 4114 89
imp 3290 108
imp 4115 4116
spec 124 512 4098
spec 4117 112 4118
* 561 519
s 4120
= 7 4121
imp 4122 89
all 4123
imp 4124 89
* 1 4121
+ 4126 5
= 690 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
= 8 690
imp 4135 89
all 4136
imp 4137 89
imp 4134 4138
= 8 770
imp 4140 89
all 4141
imp 4142 89
imp 3209 4143
all 4144
= 752 318
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 307 4150
imp 4151 89
= 8 752
imp 4153 89
all 4154
imp 4155 89
imp 4152 4156
all 4157
all 4158
spec 556 512 1238
spec 4159 364 4160
spec 4145 17 4161
spec 4139 1 4162
mp 3891 4163 1238
mp 4083 4119 4164
mp 4111 4165 1238
mp 363 4107 4166
= 169 2700
imp 4168 89
all 4169
imp 4170 89
imp 3586 3985
imp 4171 4172
all 4173
all 4174
imp 4175 89
all 4176
imp 4177 89
spec 4176 1 1238
= 5 364
imp 4180 89
= 665 519
imp 4182 89
all 4183
imp 4184 89
* 283 690
s 4186
= 7 4187
imp 4188 89
all 4189
imp 4190 89
* 1 4187
+ 4192 5
= 512 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4191 4198
imp 4199 89
= 127 4193
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4191 4205
imp 4206 89
imp 4200 4207
imp 4185 4208
= 364 3267
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 3265 4214
imp 4215 89
imp 4031 4216
imp 3364 4217
all 4218
spec 4219 5 1238
spec 4209 1 4220
mp 683 4221 1238
imp 2758 4200
imp 4185 4223
* 168 869
s 4225
= 7 4226
imp 4227 89
all 4228
imp 4229 89
* 1 4226
+ 4231 5
= 876 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4230 4237
imp 4238 89
imp 4239 4031
imp 3364 4240
all 4241
spec 4242 5 1238
spec 4224 1 4243
mp 683 4244 1238
mp 3274 4245 1238
mp 3644 4222 4246
intro 4247
= 25 512
imp 4249 89
all 4250
imp 4251 89
= 17 1
imp 4253 89
imp 4254 3842
imp 121 4255
spec 210 5 1238
spec 4256 364 4257
= 665 6
imp 4259 89
all 4260
imp 4261 89
imp 4262 121
spec 252 5 1238
spec 4263 364 4264
mp 3914 4265 1238
mp 4252 4258 4266
mp 4181 4267 1238
mp 683 4248 4268
mp 3490 1238 4269
intro 4270
* 6 690
s 4272
= 169 4273
imp 4274 89
all 4275
imp 4276 89
* 1 4273
+ 4278 17
= 127 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4277 4284
imp 4285 89
= 1 17
refl 5
law 4288
subst 4287 5 364 1238 4289
* 2669 770
s 4291
= 7 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 5
= 752 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
* 2700 690
s 4306
= 7 4307
imp 4308 89
all 4309
imp 4310 89
* 1 4307
+ 4312 5
= 127 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4311 4318
imp 4319 89
= 562 4292
imp 4321 89
all 4322
imp 4323 89
+ 4297 127
= 752 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4324 4330
imp 4331 89
* 2700 752
s 4333
= 894 4334
imp 4335 89
all 4336
imp 4337 89
* 1 4334
+ 4339 364
= 869 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4338 4345
imp 4346 89
= 7 4334
imp 4348 89
all 4349
imp 4350 89
+ 4339 5
= 869 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4351 4357
imp 4358 89
= 127 1
imp 4359 4360
imp 4347 4361
* 2989 869
s 4363
= 169 4364
imp 4365 89
all 4366
imp 4367 89
* 1 4364
+ 4369 17
= 876 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4368 4375
imp 4376 89
= 7 4364
imp 4378 89
all 4379
imp 4380 89
+ 4369 5
= 876 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4381 4387
imp 4388 89
imp 4389 104
imp 4377 4390
all 4391
* 283 876
s 4393
= 169 4394
imp 4395 89
all 4396
imp 4397 89
* 1 4394
+ 4399 17
= 925 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4398 4405
imp 4406 89
= 7 4394
imp 4408 89
all 4409
imp 4410 89
+ 4399 5
= 925 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4411 4417
imp 4418 89
imp 4419 104
imp 4407 4420
all 4421
all 4422
= 2816 462
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 460 4428
imp 4429 89
= 2816 617
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 616 4435
imp 4436 89
imp 4437 104
imp 4430 4438
all 4439
all 4440
all 4441
spec 630 770 1238
spec 4442 690 4443
spec 4423 364 4444
spec 4392 112 4445
spec 4362 1 4446
mp 4332 4447 1238
mp 4305 4448 1238
subst 4320 112 1 4449 1238
intro 4450
* 6 752
s 4452
= 169 4453
imp 4454 89
all 4455
imp 4456 89
* 1 4453
+ 4458 17
= 869 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4457 4464
imp 4465 89
= 1 512
refl 364
law 4468
subst 4467 364 5 4290 4469
subst 4466 5 364 4470 1238
mp 4305 4451 4471
subst 4286 364 5 4290 4472
mp 3490 1238 4473
intro 4474
mp 4181 4271 4475
intro 4476
dne 4477
intro 4478
intro 4479
gen 4480
gen 4481
mp 3918 4179 4482
intro 4483
intro 4484
mp 3940 1238 1238
intro 4486
intro 4487
mp 3942 1238 4488
intro 4489
dne 4490
mp 3940 4485 4491
intro 4492
mp 3936 1238 1238
intro 4494
intro 4495
mp 3942 1238 4496
intro 4497
dne 4498
mp 3936 4493 4499
intro 4500
mp 3943 4501 1238
mp 4178 1238 4502
intro 4503
gen 4504
mp 3945 4167 4505
intro 4506
dne 4507
mp 3921 1238 4508
intro 4509
gen 4510
mp 3893 3910 4511
intro 4512
dne 4513
mp 3884 1238 4514
intro 4515
gen 4516
mp 3770 3873 4517
intro 4518
dne 4519
intro 4520
= 25 168
imp 4522 89
all 4523
imp 4524 89
imp 186 108
imp 4525 4526
spec 124 193 4098
spec 4527 17 4528
spec 102 1 1238
mp 102 4529 4530
mp 423 4531 1238
mp 264 4521 4532
intro 4533
intro 4534
gen 4535
mp 3794 3872 4536
mp 3773 3781 4537
intro 4538
intro 4539
intro 4540
gen 4541
gen 4542
gen 4543
gen 4544
mp 664 3760 4545
intro 4546
+ 470 5
= 4548 364
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 616 4553
imp 4554 89
+ 470 17
= 4556 364
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 460 4561
imp 4562 89
= 665 3923
imp 4564 89
all 4565
imp 4566 89
* 3923 1
+ 4568 112
= 4569 512
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4567 4574
imp 4575 89
= 7 3923
imp 4577 89
all 4578
imp 4579 89
+ 4568 5
= 4581 512
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4580 4586
imp 4587 89
imp 4588 4253
imp 4576 4589
* 3958 1
+ 4591 17
= 4592 519
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 3962 4597
imp 4598 89
= 7 3958
imp 4600 89
all 4601
imp 4602 89
+ 4591 5
= 4604 519
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
imp 4611 104
imp 4599 4612
all 4613
= 587 690
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 586 4619
imp 4620 89
= 289 690
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 287 4626
imp 4627 89
imp 4628 104
imp 4621 4629
all 4630
all 4631
spec 606 127 1238
spec 4632 302 4633
spec 4614 5 4634
spec 4590 1 4635
+ 3928 5
= 512 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4580 4642
imp 4643 89
imp 4644 4588
* 514 1
+ 4646 5
= 4647 519
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 518 4652
imp 4653 89
imp 528 4654
all 4655
= 690 318
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 307 4661
imp 4662 89
= 309 690
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 307 4668
imp 4669 89
imp 4663 4670
all 4671
all 4672
spec 611 127 1238
spec 4673 112 4674
spec 4656 17 4675
spec 4645 5 4676
mp 469 4677 1238
mp 4563 4636 4678
spec 4645 1 4676
mp 624 4680 1238
mp 4555 4679 4681
intro 4682
intro 4683
gen 4684
gen 4685
gen 4686
gen 4687
gen 4688
mp 631 4547 4689
intro 4690
mp 307 1238 1238
intro 4692
intro 4693
mp 324 1238 4694
intro 4695
dne 4696
mp 307 1238 4697
mp 322 1238 1238
intro 4699
intro 4700
mp 324 1238 4701
intro 4702
dne 4703
spec 4558 1 1238
* 428 5
+ 4706 17
= 4707 1
= 1 364
refl 127
law 4710
subst 4709 127 318 1238 4711
= 4707 42
= 470 461
spec 66 303 1238
spec 4714 1 4715
refl 309
law 4717
subst 4713 308 317 4716 4718
subst 4708 318 127 4712 4719
mp 310 4705 4720
intro 4721
mp 4560 1238 4722
intro 4723
gen 4724
mp 321 4704 4725
intro 4726
dne 4727
mp 313 4698 4728
intro 4729
intro 4730
gen 4731
gen 4732
gen 4733
gen 4734
mp 612 4691 4735
intro 4736
imp 573 89
all 4738
= 112 17
+ 568 17
= 569 4741
+ 1 127
= 4743 3544
= 127 112
imp 4744 4745
+ 1 364
= 4747 13
= 364 5
imp 4748 4749
all 4750
spec 46 112 1238
spec 4751 17 4752
spec 4746 568 4753
* 563 17
+ 4755 127
= 4756 1
= 512 1
* 563 1
+ 4759 112
+ 4755 112
= 4760 4761
imp 264 4253
imp 121 4763
spec 214 5 1238
spec 4764 1 4765
= 665 563
imp 4767 89
all 4768
imp 4769 89
= 562 2669
imp 4771 89
all 4772
imp 4773 89
+ 3176 112
= 4775 512
+ 4759 127
= 4777 512
imp 4778 204
imp 4776 4779
imp 4774 4780
= 894 2700
imp 4782 89
all 4783
imp 4784 89
+ 3346 127
= 4786 519
* 2669 1
+ 4788 364
= 4789 519
imp 4790 204
imp 4787 4791
imp 4785 4792
all 4793
= 2788 2989
imp 4795 89
all 4796
imp 4797 89
+ 3553 364
= 4799 690
* 2700 1
+ 4801 17
= 4802 690
imp 4803 204
imp 4800 4804
imp 4798 4805
all 4806
all 4807
s 770
= 562 4809
imp 4810 89
all 4811
imp 4812 89
* 2989 5
+ 4814 112
= 4815 770
* 2989 1
+ 4817 17
= 4818 770
imp 4819 204
imp 4816 4820
imp 4813 4821
all 4822
all 4823
all 4824
= 569 752
= 572 752
imp 4827 204
imp 4826 4828
imp 567 4829
all 4830
all 4831
all 4832
all 4833
spec 581 364 1238
spec 4834 127 4835
spec 4825 17 4836
spec 4808 112 4837
spec 4794 1 4838
spec 4781 5 4839
mp 4770 4840 1238
mp 573 4841 1238
mp 570 4842 1238
mp 108 4766 4843
= 894 2669
imp 4845 89
all 4846
imp 4847 89
= 4756 512
= 4760 512
imp 4850 264
imp 4849 4851
imp 4848 4852
= 2788 2700
imp 4854 89
all 4855
imp 4856 89
+ 3346 364
= 4858 519
+ 4788 127
= 4860 519
imp 4861 204
imp 4859 4862
imp 4857 4863
all 4864
= 2897 2989
imp 4866 89
all 4867
imp 4868 89
+ 3553 512
= 4870 690
imp 4871 4804
imp 4869 4872
all 4873
all 4874
spec 4825 112 4836
spec 4875 17 4876
spec 4865 5 4877
spec 4853 1 4878
mp 567 4879 1238
mp 570 4880 1238
mp 573 4881 1238
mp 204 4844 4882
subst 4287 5 1 4883 4289
refl 1
law 4885
subst 1017 1 5 4884 4886
refl 4741
law 4888
subst 4762 5 1 4887 4889
= 1 4775
refl 572
law 4892
subst 4891 572 364 1238 4893
subst 4758 572 4741 4890 4894
subst 4757 364 4741 4895 1238
mp 4742 4754 4896
mp 4740 1238 4897
intro 4898
gen 4899
mp 4739 1238 4900
intro 4901
dne 4902
mp 37 1238 4903
intro 4904
gen 4905
mp 590 1238 4906
intro 4907
dne 4908
intro 4909
mp 598 1238 1238
intro 4911
intro 4912
mp 600 1238 4913
intro 4914
dne 4915
mp 598 4910 4916
intro 4917
mp 287 1238 1238
intro 4919
intro 4920
mp 600 1238 4921
intro 4922
dne 4923
mp 287 4918 4924
intro 4925
mp 601 4926 1238
intro 4927
mp 591 1238 1238
intro 4929
intro 4930
mp 593 1238 4931
intro 4932
dne 4933
mp 591 4928 4934
intro 4935
mp 586 1238 1238
intro 4937
intro 4938
mp 593 1238 4939
intro 4940
dne 4941
mp 586 4936 4942
intro 4943
mp 594 4944 1238
intro 4945
intro 4946
gen 4947
gen 4948
gen 4949
gen 4950
mp 607 4737 4951
intro 4952
s 4756
+ 4954 1
= 4955 4756
imp 4956 89
all 4957
imp 4958 89
spec 181 569 1238
+ 4775 1
= 4961 4756
imp 4962 89
all 4963
imp 4964 89
= 4955 4775
imp 4966 89
all 4967
imp 4968 89
* 2669 112
+ 4970 364
s 4971
+ 4972 1
* 2669 17
+ 4974 127
= 4973 4975
imp 4976 89
all 4977
imp 4978 89
+ 4975 1
= 4980 5
imp 4981 89
all 4982
imp 4983 89
= 4973 5
imp 4985 89
all 4986
imp 4987 89
imp 4984 4988
imp 4979 4989
* 2700 127
+ 4991 512
s 4992
+ 4993 1
= 4994 17
imp 4995 89
all 4996
imp 4997 89
= 4994 5
imp 4999 89
all 5000
imp 5001 89
imp 108 5002
imp 4998 5003
all 5004
s 569
spec 125 5006 1238
spec 5005 572 5007
spec 4990 569 5008
+ 4755 563
+ 5010 1
= 5011 4775
imp 5012 89
all 5013
imp 5014 89
= 4955 5010
imp 5016 89
all 5017
imp 5018 89
+ 4970 2669
= 4973 5020
imp 5021 89
all 5022
imp 5023 89
+ 5020 1
= 5025 5
imp 5026 89
all 5027
imp 5028 89
imp 5029 4988
imp 5024 5030
+ 568 561
spec 5005 5032 5007
spec 5031 572 5033
+ 4755 561
+ 5035 1
= 5036 5010
imp 5037 89
all 5038
imp 5039 89
= 4955 5035
imp 5041 89
all 5042
imp 5043 89
+ 4970 563
= 4973 5045
imp 5046 89
all 5047
imp 5048 89
+ 5045 1
= 5050 5
imp 5051 89
all 5052
imp 5053 89
imp 5054 4988
imp 5049 5055
+ 568 283
spec 5005 5057 5007
spec 5056 5032 5058
= 5006 5057
= 4954 1
imp 5061 4988
spec 110 5006 1238
spec 5062 5057 5063
= 1 5035
addS 568 112
law 5066
refl 5057
law 5068
subst 5065 5057 5006 5067 5069
mp 5060 5064 5070
mp 5044 5059 5071
+ 4755 1
= 5073 4755
imp 5074 89
all 5075
imp 5076 89
+ 4970 1
= 5078 4970
imp 5079 89
all 5080
imp 5081 89
= 894 5
imp 5083 89
all 5084
imp 5085 89
+ 4970 5
= 5050 5087
imp 5088 89
all 5089
imp 5090 89
imp 5086 5091
imp 5082 5092
+ 4991 1
= 5094 4991
imp 5095 89
all 5096
imp 5097 89
+ 4991 17
+ 5099 1
+ 4991 5
= 5100 5101
imp 5102 89
all 5103
imp 5104 89
imp 108 5105
imp 5098 5106
all 5107
* 2989 364
+ 5109 1
= 5110 112
imp 5111 89
all 5112
imp 5113 89
+ 5109 17
+ 5115 1
= 5116 135
imp 5117 89
all 5118
imp 5119 89
imp 108 5120
imp 5114 5121
all 5122
all 5123
spec 144 568 1238
spec 5124 568 5125
spec 5108 283 5126
spec 5093 561 5127
spec 92 568 1238
mp 5077 5128 5129
mp 567 5130 1238
mp 5040 5072 5131
mp 5019 5034 5132
+ 3176 1
= 5134 4775
imp 5135 89
all 5136
imp 5137 89
= 5011 3176
imp 5139 89
all 5140
imp 5141 89
= 5025 4974
imp 5143 89
all 5144
imp 5145 89
+ 4974 1
= 5147 5
imp 5148 89
all 5149
imp 5150 89
imp 5151 5029
imp 5146 5152
+ 4991 2700
+ 5154 1
= 5155 17
imp 5156 89
all 5157
imp 5158 89
= 5155 5
imp 5160 89
all 5161
imp 5162 89
imp 108 5163
imp 5159 5164
all 5165
spec 125 5032 1238
spec 5166 571 5167
spec 5153 572 5168
* 563 168
+ 5170 1
= 5171 3176
imp 5172 89
all 5173
imp 5174 89
= 5011 5170
imp 5176 89
all 5177
imp 5178 89
* 2669 283
= 5025 5180
imp 5181 89
all 5182
imp 5183 89
+ 5180 1
= 5185 5
imp 5186 89
all 5187
imp 5188 89
imp 5189 5029
imp 5184 5190
* 561 6
spec 5166 5192 5167
spec 5191 571 5193
= 5032 5192
= 5010 1
imp 5196 5029
spec 110 5032 1238
spec 5197 5192 5198
= 1 5170
mulS 561 5
law 5201
refl 5192
law 5203
subst 5200 5192 5032 5202 5204
mp 5195 5199 5205
mp 5179 5194 5206
= 894 563
imp 5208 89
all 5209
imp 5210 89
= 2788 2669
imp 5212 89
all 5213
imp 5214 89
= 5185 3346
imp 5216 89
all 5217
imp 5218 89
imp 3842 5219
imp 5215 5220
= 2897 2700
imp 5222 89
all 5223
imp 5224 89
* 2700 17
+ 5226 1
= 5227 3553
imp 5228 89
all 5229
imp 5230 89
imp 108 5231
imp 5225 5232
all 5233
= 2990 112
imp 5235 89
all 5236
imp 5237 89
* 2989 17
+ 5239 1
= 5240 148
imp 5241 89
all 5242
imp 5243 89
imp 108 5244
imp 5238 5245
all 5246
all 5247
spec 157 561 1238
spec 5248 561 5249
spec 5234 6 5250
spec 5221 1 5251
spec 92 561 1238
mp 5211 5252 5253
mp 186 5254 1238
mp 5175 5207 5255
mp 5142 5169 5256
= 572 572
spec 5136 17 1238
mp 5258 5259 4893
intro 5260
mp 5138 5257 5261
mp 5015 5133 5262
mp 4969 5009 5263
= 572 569
= 4775 1
imp 5266 4984
spec 110 572 1238
spec 5267 569 5268
= 1 4756
refl 569
law 5271
subst 5270 569 364 1238 5272
subst 5266 364 569 5273 1238
mp 5265 5269 5274
mp 4965 5264 5275
mp 4959 4960 5276
intro 5277
imp 204 89
spec 559 1 1238
spec 558 5 5280
mp 5279 5281 1238
mp 186 5278 5282
intro 5283
dne 5284
intro 5285
intro 5286
intro 5287
gen 5288
gen 5289
gen 5290
gen 5291
gen 5292
gen 5293
mp 582 4953 5294
intro 5295
imp 1017 89
spec 210 1 1238
spec 209 5 5298
imp 272 264
spec 206 5 1238
spec 5300 1 5301
mp 200 5302 1238
mp 204 5299 5303
imp 4253 121
spec 110 5 1238
spec 5305 1 5306
subst 1017 1 5 1238 4886
mp 104 5307 5308
mp 108 1238 5309
intro 5310
mp 5297 5304 5311
intro 5312
gen 5313
gen 5314
mp 560 5296 5315
intro 5316
+ 5 317
= 5318 127
spec 4093 317 1238
* 5 428
+ 17 5321
= 5322 1
= 25 42
spec 15 5 1238
spec 5324 317 5325
subst 5323 318 127 4712 5326
mp 5319 5320 5327
intro 5328
mp 4095 1238 5329
intro 5330
gen 5331
mp 321 4704 5332
intro 5333
dne 5334
intro 5335
gen 5336
gen 5337
gen 5338
gen 5339
mp 557 5317 5340
intro 5341
= 7 127
imp 5343 89
all 5344
imp 5345 89
* 6 364
s 5347
* 5348 1
* 3923 17
s 5350
= 5349 5351
imp 5352 89
all 5353
imp 5354 89
imp 5346 5355
all 5356
imp 5357 89
all 5358
imp 204 368
imp 229 5360
all 5361
* 6 512
s 5363
* 5364 1
* 3615 17
s 5366
= 5365 5367
imp 5368 89
all 5369
imp 5370 89
imp 423 5371
all 5372
imp 5373 89
all 5374
imp 5375 89
imp 5362 5376
imp 359 5377
spec 442 17 1238
spec 5378 5 5379
mp 493 5380 1238
mp 500 5381 1238
+ 3928 112
= 5 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 4567 5388
imp 5389 89
imp 699 3490
imp 683 5391
all 5392
all 5393
imp 5394 89
imp 5390 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
s 4706
* 427 364
+ 5402 17
* 5401 5403
+ 364 5404
= 5405 462
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 460 5410
imp 5411 89
* 3958 112
s 5413
* 3957 519
+ 5415 127
* 5414 5416
+ 519 5417
= 5418 521
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 518 5423
imp 5424 89
imp 528 5425
imp 511 5426
all 5427
all 5428
imp 5429 89
imp 5412 5430
imp 5431 89
s 308
* 302 127
+ 5434 5
* 5433 5435
+ 127 5436
spec 5398 5437 1238
= 25 427
imp 5439 89
all 5440
imp 5441 89
imp 121 4262
spec 175 5 1238
spec 5443 302 5444
= 128 427
imp 5446 89
all 5447
imp 5448 89
= 25 127
imp 5450 89
all 5451
imp 5452 89
= 113 364
imp 5454 89
all 5455
imp 5456 89
imp 3232 121
imp 5457 5458
= 128 17
imp 5460 89
all 5461
imp 5462 89
imp 108 635
imp 5463 5464
all 5465
spec 125 5 1238
spec 5466 112 5467
spec 5459 302 5468
mp 5453 5469 1238
+ 1032 1
= 5471 427
imp 5472 89
all 5473
imp 5474 89
= 128 1032
imp 5476 89
all 5477
imp 5478 89
= 769 1650
imp 5480 89
all 5481
imp 5482 89
+ 1650 1
= 5484 5
imp 5485 89
all 5486
imp 5487 89
imp 5488 3232
imp 5483 5489
= 3240 17
imp 5491 89
all 5492
imp 5493 89
imp 108 3244
imp 5494 5495
all 5496
spec 125 112 1238
spec 5497 899 5498
spec 5490 302 5499
= 112 899
imp 4360 3232
spec 110 112 1238
spec 5502 899 5503
= 1 1032
spec 56 112 1238
refl 899
law 5507
subst 5505 899 112 5506 5508
mp 5501 5504 5509
mp 5479 5500 5510
= 128 127
imp 5512 89
all 5513
imp 5514 89
= 216 283
imp 5516 89
all 5517
imp 5518 89
= 216 561
imp 5520 89
all 5521
imp 5522 89
= 5484 568
imp 5524 89
all 5525
imp 5526 89
imp 3232 5527
imp 5523 5528
= 216 563
imp 5530 89
all 5531
imp 5532 89
+ 719 1
= 5534 3176
imp 5535 89
all 5536
imp 5537 89
imp 108 5538
imp 5533 5539
all 5540
= 5534 148
imp 5542 89
all 5543
imp 5544 89
imp 108 5545
imp 493 5546
all 5547
all 5548
spec 157 51 1238
spec 5549 168 5550
spec 5541 112 5551
spec 5529 112 5552
spec 220 17 1238
mp 5519 5553 5554
spec 92 112 1238
mp 5515 5555 5556
mp 5475 5511 5557
mp 5449 5470 5558
mp 5442 5445 5559
mp 460 1238 5560
* 1 5435
+ 5562 127
* 5563 303
+ 5564 5
= 5437 5565
spec 5407 5563 1238
s 470
* 5568 5403
+ 364 5569
* 1 5403
+ 5571 364
* 5572 428
+ 5573 17
= 5570 5574
s 4568
* 3922 512
+ 5577 5
* 5576 5578
+ 512 5579
* 1 5578
+ 5581 512
* 5582 3923
+ 5583 5
= 5580 5584
all 5585
s 4591
* 3957 17
+ 5588 5
* 5587 5589
+ 17 5590
* 1 5589
+ 5592 17
* 5593 3958
+ 5594 5
= 5591 5595
all 5596
all 5597
spec 455 302 1238
spec 5598 127 5599
spec 5586 5 5600
spec 5575 1 5601
mp 5566 5567 5602
intro 5603
mp 5409 5561 5604
intro 5605
mp 5412 1238 5606
= 4646 5417
imp 5608 89
all 5609
imp 5610 89
= 690 4017
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 4015 5616
imp 5617 89
* 4011 1
= 5619 5
imp 5620 89
all 5621
imp 5622 89
+ 690 5
= 5624 4017
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 4015 5629
imp 5630 89
imp 5623 5631
imp 5618 5632
+ 5577 112
* 5351 5634
* 1845 1
= 5636 5
imp 5637 89
all 5638
imp 5639 89
+ 770 5
= 5641 1851
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 1849 5646
imp 5647 89
imp 5640 5648
imp 1858 5649
all 5650
= 169 3652
imp 5652 89
all 5653
imp 5654 89
+ 3657 17
= 752 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5655 5661
imp 5662 89
* 3652 1
= 5664 5
imp 5665 89
all 5666
imp 5667 89
+ 752 5
= 5669 5656
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5655 5674
imp 5675 89
imp 5668 5676
imp 5663 5677
all 5678
all 5679
= 869 462
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 460 5685
imp 5686 89
+ 869 5
= 5688 462
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 460 5693
imp 5694 89
imp 474 5695
imp 5687 5696
all 5697
all 5698
all 5699
spec 488 512 1238
spec 5700 364 5701
spec 5680 5 5702
spec 5651 1 5703
spec 5633 5635 5704
mp 528 5705 1238
= 4646 5414
imp 5707 89
all 5708
imp 5709 89
* 2669 519
s 5711
* 5712 127
s 5713
= 5619 5714
imp 5715 89
all 5716
imp 5717 89
* 5714 5
= 5619 5719
imp 5720 89
all 5721
imp 5722 89
imp 5718 5723
= 5636 17
imp 5725 89
all 5726
imp 5727 89
= 5636 69
imp 5729 89
all 5730
imp 5731 89
imp 5728 5732
all 5733
spec 249 5348 1238
spec 5734 5351 5735
spec 5724 5634 5736
= 7 512
imp 5738 89
all 5739
imp 5740 89
* 6 519
s 5742
* 5743 1
= 5744 5714
imp 5745 89
all 5746
imp 5747 89
imp 5741 5748
spec 5749 5 1238
mp 511 5750 1238
mp 5710 5737 5751
mp 5611 5706 5752
intro 5753
intro 5754
gen 5755
gen 5756
mp 5429 5607 5757
intro 5758
mp 5432 5438 5759
intro 5760
mp 5400 1238 5761
intro 5762
gen 5763
mp 5359 5382 5764
intro 5765
dne 5766
intro 5767
intro 5768
intro 5769
gen 5770
gen 5771
gen 5772
gen 5773
mp 552 5342 5774
intro 5775
mp 460 1238 1238
intro 5777
intro 5778
mp 468 1238 5779
intro 5780
dne 5781
mp 460 1238 5782
mp 466 1238 1238
intro 5784
intro 5785
mp 468 1238 5786
intro 5787
dne 5788
+ 512 17
= 5790 5383
imp 5791 89
all 5792
imp 5793 89
= 4568 17
imp 5795 89
all 5796
+ 519 112
+ 3963 127
= 5798 5799
imp 5800 89
all 5801
imp 5802 89
* 8 3923
+ 5804 112
= 5790 5805
spec 5801 8 1238
* 18 3958
+ 5808 127
= 3544 5809
* 5 3923
+ 5811 112
= 1 519
refl 512
law 5814
subst 5813 512 5812 1238 5815
* 17 3958
+ 5817 127
+ 5818 1
= 5819 5809
= 1 112
* 3958 5
= 1 5822
refl 4568
law 5824
subst 5823 4568 17 1238 5825
refl 17
law 5827
subst 5821 17 4568 5826 5828
+ 5818 5822
= 5830 1
* 127 364
* 1 5832
* 1 364
* 5 5832
* 5 364
+ 5836 112
+ 5835 5837
+ 5 5838
+ 5834 5839
+ 5833 5840
+ 1 5841
= 1 5809
= 5809 1
+ 5835 5836
+ 5 5845
+ 5834 5846
+ 5833 5847
+ 1 5848
+ 5849 112
* 364 512
* 5 5851
* 5 512
* 17 5851
* 17 512
+ 5854 5855
+ 17 5856
+ 5853 5857
+ 5852 5858
+ 5 5859
+ 5860 127
= 5861 1
+ 5848 112
+ 1 5863
+ 5859 127
+ 5 5865
= 5866 8
= 5865 1
+ 5847 112
+ 5833 5869
+ 5858 127
+ 5852 5871
+ 5852 1
= 5872 5873
= 5871 1
+ 5846 112
+ 5834 5876
+ 5857 127
+ 5853 5878
+ 5853 1
= 5879 5880
= 5878 1
+ 5845 112
+ 5 5883
+ 5856 127
+ 17 5885
= 5886 25
+ 5856 1
+ 5855 1
+ 5854 5889
= 5888 5890
* 512 519
* 112 5892
+ 5893 5
+ 5894 1
+ 5893 8
= 5895 5896
all 5897
spec 23 5835 1238
spec 5898 5836 5899
spec 5891 112 5900
refl 5884
law 5902
subst 5887 5883 5838 5901 5903
+ 5857 1
+ 17 5888
= 5905 5906
+ 112 8
= 159 5908
all 5909
spec 23 5 1238
spec 5910 5845 5911
spec 5907 112 5912
subst 5882 5884 5839 5904 5913
refl 5877
law 5915
subst 5881 5876 5839 5914 5916
+ 5858 1
+ 5853 5905
= 5918 5919
* 17 519
+ 5921 5
+ 5922 1
+ 5921 8
= 5923 5924
all 5925
spec 23 5834 1238
spec 5926 5846 5927
spec 5920 112 5928
subst 5875 5877 5840 5917 5929
refl 5870
law 5931
subst 5874 5869 5840 5930 5932
+ 5859 1
+ 5852 5918
= 5934 5935
* 17 5892
+ 5937 5
+ 5938 1
+ 5937 8
= 5939 5940
all 5941
spec 23 5833 1238
spec 5942 5847 5943
spec 5936 112 5944
subst 5868 5870 5841 5933 5945
refl 5864
law 5947
subst 5867 5863 5841 5946 5948
+ 5860 1
+ 5 5934
= 5950 5951
spec 23 1 1238
spec 22 5848 5953
spec 5952 112 5954
subst 5862 5864 5842 5949 5955
= 5809 4743
= 5808 1
+ 5832 364
+ 51 5959
* 13 5960
+ 5 17
+ 5851 512
+ 51 5963
* 5962 5964
= 5965 1
+ 5833 5834
+ 1 5967
+ 5968 5846
+ 5852 5853
+ 5 5970
+ 5971 5857
= 5972 1
+ 5967 5846
+ 1 5974
+ 5970 5857
+ 5 5976
= 5977 8
+ 5970 1
+ 5852 5880
= 5979 5980
spec 5942 5834 5943
spec 5981 5846 5982
refl 5975
law 5984
subst 5978 5974 5848 5983 5985
+ 5971 1
+ 5 5979
= 5987 5988
spec 22 5967 5953
spec 5989 5846 5990
subst 5973 5975 5849 5986 5991
* 1 5960
* 5 5960
+ 5993 5994
* 5 5964
* 17 5964
+ 5996 5997
= 5998 1
+ 5968 5994
+ 5971 5997
= 6001 5987
= 5997 1
* 5 51
* 5 5959
+ 6004 6005
* 17 51
* 17 5963
+ 6007 6008
= 6009 1
+ 5 6005
+ 17 6008
= 6012 25
+ 5851 1
* 17 6014
+ 5854 70
= 6015 6016
* 112 8
+ 148 238
= 6018 6019
all 6020
spec 74 5 1238
spec 6021 5832 6022
spec 6017 364 6023
refl 6011
law 6025
subst 6013 6005 5845 6024 6026
+ 1 6008
= 6009 6028
spec 53 5 1238
refl 6006
law 6031
subst 6029 6004 5 6030 6032
subst 6010 6011 5846 6027 6033
* 17 216
+ 6007 70
= 6035 6036
spec 6021 51 6022
spec 6037 5959 6038
subst 6003 6006 5846 6034 6039
refl 6000
law 6041
subst 6002 5994 5846 6040 6042
+ 1 5997
= 5998 6044
= 5996 1
* 1 5959
+ 52 6047
* 5 5963
+ 6004 6049
= 6050 1
+ 1 6047
+ 5 6049
= 6053 8
* 5 6014
+ 5852 59
= 6055 6056
spec 74 1 1238
spec 73 5832 6058
spec 6057 364 6059
refl 6052
law 6061
subst 6054 6047 5967 6060 6062
+ 1 6049
= 6050 6064
spec 53 1 1238
refl 6048
law 6067
subst 6065 52 1 6066 6068
subst 6051 6052 5968 6063 6069
* 5 216
+ 6004 59
= 6071 6072
spec 73 51 6058
spec 6073 5959 6074
subst 6046 6048 5968 6070 6075
refl 5995
law 6077
subst 6045 5993 5968 6076 6078
subst 5999 6000 5969 6043 6079
* 5962 1
+ 59 70
= 6081 6082
spec 80 1 1238
spec 79 5 6084
spec 6083 5960 6085
subst 5966 5995 5969 6080 6086
subst 5966 5969 5849 5992 6087
* 13 3923
* 5962 3958
= 6090 6081
= 3958 1
+ 5959 51
+ 5963 51
= 6094 1
+ 51 364
+ 5832 6096
+ 5851 216
+ 51 6014
= 6098 6099
+ 5892 8
+ 5892 1
+ 5 6102
= 6101 6103
all 6104
spec 34 5832 1238
spec 6105 51 6106
spec 6100 364 6107
+ 364 51
+ 5832 6109
+ 512 51
+ 5851 6111
= 6112 6014
+ 1 512
= 3240 6114
spec 15 364 1238
spec 6115 51 6116
refl 6110
law 6118
subst 6113 6109 6096 6117 6119
+ 5963 1
+ 5851 3240
= 6121 6122
+ 5892 5
+ 6124 1
= 6125 6101
all 6126
spec 23 5832 1238
spec 6127 364 6128
spec 6123 51 6129
subst 6095 6110 6097 6120 6130
subst 6095 6097 5960 6108 6131
s 5959
= 1 6094
+ 5959 0
s 6135
+ 5963 0
s 6137
= 6138 193
add0 5959
law 6140
refl 6136
law 6142
subst 6139 6135 5959 6141 6143
addS 5959 0
law 6145
subst 6095 6136 6133 6144 6146
refl 6093
law 6148
subst 6134 6093 6133 6147 6149
= 3958 193
= 3957 1
+ 51 127
* 6153 364
* 6096 512
= 6155 1
+ 364 5832
spec 6115 5832 6116
+ 1650 5832
+ 1715 5851
+ 1 5851
= 6160 6161
spec 56 364 1238
refl 6159
law 6164
subst 6162 1650 364 6163 6165
* 6096 1
* 364 1
+ 55 6168
= 6167 6169
spec 1427 127 1428
spec 6170 364 6171
subst 6156 6159 6157 6166 6172
subst 6156 6157 5959 6158 6173
* 1 512
= 3957 6175
= 563 1
+ 127 51
= 769 4747
spec 15 127 1238
spec 6179 51 6180
= 1 6109
= 6109 1
+ 127 0
s 6184
+ 364 0
s 6186
= 6187 193
add0 127
law 6189
refl 6185
law 6191
subst 6188 6184 127 6190 6192
addS 127 0
law 6194
subst 6183 6185 561 6193 6195
refl 6178
law 6197
subst 6182 6178 561 6196 6198
subst 6177 6178 6153 6181 6199
refl 3922
law 6201
subst 6176 561 6153 6200 6202
subst 6152 6154 5959 6174 6203
refl 3923
law 6205
subst 6151 3922 5959 6204 6206
subst 6092 6133 6093 6150 6207
subst 6092 6093 5960 6132 6208
refl 6089
law 6210
subst 6091 3923 5960 6209 6211
= 5808 3963
spec 5324 1 5325
refl 5804
law 6215
subst 6213 8 13 6214 6216
subst 5958 6089 5961 6212 6217
subst 5958 5961 5849 6088 6218
refl 5805
law 6220
subst 5957 5804 5849 6219 6221
subst 5844 5850 5842 5956 6222
subst 5843 5805 5842 6223 6221
+ 5839 5968
+ 5855 127
+ 5854 6226
+ 17 6227
+ 6228 5971
= 6229 1
+ 5834 5838
+ 5833 6231
+ 1 6232
+ 5 6233
+ 5853 6227
+ 5852 6235
+ 5 6236
+ 17 6237
= 6238 1
+ 5 6232
+ 1 6240
+ 17 6236
+ 5 6242
= 6243 8
= 6242 1
+ 5 6231
+ 5833 6246
+ 17 6235
+ 5852 6248
= 6249 5873
+ 17 5880
+ 5853 25
= 6251 6252
+ 5 113
= 5908 6254
all 6255
spec 34 5 1238
spec 6256 5834 6257
spec 6253 5838 6258
refl 6247
law 6260
subst 6250 6246 5840 6259 6261
+ 17 5873
+ 5852 25
= 6263 6264
spec 6256 5833 6257
spec 6265 6231 6266
subst 6245 6247 5841 6262 6267
refl 6241
law 6269
subst 6244 6240 5841 6268 6270
spec 6256 1 6257
spec 32 6232 6272
subst 6239 6241 5842 6271 6273
+ 5838 5968
+ 5 6275
+ 6227 5971
+ 17 6277
= 6278 25
= 6277 1
+ 5834 5837
+ 5833 6281
+ 1 6282
+ 5835 6283
+ 5853 6226
+ 5852 6285
+ 5 6286
+ 5854 6287
= 6288 1
+ 5835 6282
+ 1 6290
+ 5854 6286
+ 5 6292
= 6293 8
= 6292 1
+ 5835 6281
+ 5833 6296
+ 5854 6285
+ 5852 6298
= 6299 5873
+ 5854 5880
+ 5854 1
+ 5853 6302
= 6301 6303
+ 5893 1
+ 5 6305
= 5896 6306
all 6307
spec 34 5835 1238
spec 6308 5834 6309
spec 6304 5837 6310
refl 6297
law 6312
subst 6300 6296 6231 6311 6313
+ 5854 5873
+ 5852 6302
= 6315 6316
spec 6308 5833 6309
spec 6317 6281 6318
subst 6295 6297 6232 6314 6319
refl 6291
law 6321
subst 6294 6290 6232 6320 6322
+ 5854 8
+ 5 6302
= 6324 6325
spec 6308 1 6309
spec 6326 6282 6327
subst 6289 6291 6233 6323 6328
+ 5837 5968
+ 5835 6330
+ 6226 5971
+ 5854 6332
= 6333 6302
= 6332 1
+ 5834 112
+ 5833 6336
+ 1 6337
+ 5836 6338
+ 5853 127
+ 5852 6340
+ 5 6341
+ 5855 6342
= 6343 1
+ 5836 6337
+ 1 6345
+ 5855 6341
+ 5 6347
= 6348 8
= 6347 1
+ 5836 6336
+ 5833 6351
+ 5855 6340
+ 5852 6353
= 6354 5873
+ 5855 5880
+ 5853 5889
= 6356 6357
* 112 519
+ 6359 8
+ 6359 1
+ 5 6361
= 6360 6362
all 6363
spec 34 5836 1238
spec 6364 5834 6365
spec 6358 112 6366
refl 6352
law 6368
subst 6355 6351 6281 6367 6369
+ 5855 5873
+ 5852 5889
= 6371 6372
spec 6364 5833 6365
spec 6373 6336 6374
subst 6350 6352 6282 6370 6375
refl 6346
law 6377
subst 6349 6345 6282 6376 6378
+ 5855 8
+ 5 5889
= 6380 6381
spec 6364 1 6365
spec 6382 6337 6383
subst 6344 6346 6283 6379 6384
+ 112 5968
+ 5836 6386
+ 127 5971
+ 5855 6388
= 6389 5889
= 6388 1
+ 112 5967
+ 1 6392
+ 127 5970
+ 5 6394
= 6395 8
= 6394 1
+ 112 5834
+ 5833 6398
+ 127 5853
+ 5852 6400
= 6401 5873
= 128 4743
spec 15 112 1238
spec 6403 5834 6404
refl 6399
law 6406
subst 6402 6398 6336 6405 6407
+ 127 5873
+ 5852 128
= 6409 6410
+ 364 8
+ 5 769
= 6412 6413
all 6414
spec 34 112 1238
spec 6415 5833 6416
spec 6411 5834 6417
subst 6397 6399 6337 6408 6418
refl 6393
law 6420
subst 6396 6392 6337 6419 6421
+ 127 8
+ 5 128
= 6423 6424
spec 6415 1 6416
spec 6425 5967 6426
subst 6391 6393 6338 6422 6427
refl 6387
law 6429
subst 6390 6386 6338 6428 6430
+ 6226 1
+ 5855 128
= 6432 6433
+ 6359 5
+ 6435 1
= 6436 6360
all 6437
spec 23 5836 1238
spec 6438 112 6439
spec 6434 5968 6440
subst 6335 6387 6339 6431 6441
subst 6335 6339 6283 6385 6442
refl 6331
law 6444
subst 6334 6330 6283 6443 6445
+ 6227 1
+ 5854 6432
= 6447 6448
spec 5898 5837 5899
spec 6449 5968 6450
subst 6280 6331 6284 6446 6451
subst 6280 6284 6233 6329 6452
refl 6276
law 6454
subst 6279 6275 6233 6453 6455
+ 6228 1
+ 17 6447
= 6457 6458
spec 5910 5838 5911
spec 6459 5968 6460
subst 6230 6276 6234 6456 6461
subst 6230 6234 5842 6274 6462
+ 5839 4568
+ 6228 5822
= 6465 6457
= 5822 1
* 5960 1
* 5964 5
= 6469 1
* 5959 1
+ 55 6471
* 5963 5
+ 1460 6473
= 6474 1
+ 1 6471
+ 5 6473
= 6477 8
= 6473 1
* 5832 1
+ 6480 6168
* 5851 5
* 512 5
+ 6482 6483
= 6484 1
+ 5833 6168
+ 5852 6483
= 6487 5873
* 512 1
= 6489 6175
spec 66 364 1238
spec 6490 1 6491
refl 6486
law 6493
subst 6488 6168 5834 6492 6494
+ 1 6483
= 6484 6496
= 6482 1
* 127 5834
* 364 5853
= 6500 1
* 1 127
* 6502 364
* 5836 1
* 5 6168
= 6504 6505
spec 86 1 1238
spec 85 127 6507
spec 6506 364 6508
* 127 1
* 6510 364
* 364 5
* 6512 512
= 6513 6175
= 6168 5834
spec 66 127 1238
spec 6515 1 6516
refl 6511
law 6518
subst 6514 6510 6502 6517 6519
= 1 6513
* 6512 1
* 364 59
= 6522 6523
* 6483 1
* 512 59
= 6525 6526
all 6527
spec 86 127 1238
spec 6528 1 6529
spec 6524 364 6530
subst 6521 6511 6499 6531 6519
subst 6501 6511 6503 6520 6532
subst 6501 6503 5833 6509 6533
* 127 6168
* 364 6483
= 6536 6168
refl 6535
law 6538
subst 6537 6168 5834 6492 6539
* 5851 1
* 364 6489
= 6541 6542
spec 6528 364 6529
spec 6543 1 6544
subst 6498 6535 6499 6540 6545
subst 6498 6499 5833 6534 6546
refl 6481
law 6548
subst 6497 6480 5833 6547 6549
subst 6485 6486 5967 6495 6550
* 5963 1
+ 6541 6489
= 6552 6553
* 6124 1
* 5892 1
+ 6556 59
= 6555 6557
all 6558
spec 80 5832 1238
spec 6559 364 6560
spec 6554 1 6561
subst 6479 6481 5967 6551 6562
refl 6476
law 6564
subst 6478 6471 5967 6563 6565
+ 1 6473
= 6474 6567
spec 56 1 1238
refl 6472
law 6570
subst 6568 55 1 6569 6571
subst 6475 6476 5968 6566 6572
* 5964 1
+ 55 6552
= 6574 6575
spec 1427 5959 1428
spec 6576 1 6577
subst 6470 6472 5968 6573 6578
= 5822 64
subst 6580 3923 5960 6209 5825
subst 6467 6468 5968 6579 6581
refl 6464
law 6583
subst 6466 4568 5968 6582 6584
+ 1 5822
= 5830 6586
= 5818 1
= 5818 4743
= 5817 1
= 5817 70
refl 5811
law 6592
subst 6591 3923 5960 6209 6593
subst 6590 5994 5846 6040 6594
refl 5812
law 6596
subst 6589 5811 5846 6595 6597
subst 6588 5876 5839 5914 6598
+ 5812 4568
refl 6600
law 6601
subst 6587 5812 5839 6599 6602
subst 5831 6464 6225 6585 6603
subst 5831 6225 5842 6463 6604
subst 5831 5842 5805 6224 6605
subst 5820 4568 17 5829 6606
subst 5810 5812 512 5816 6607
mp 5806 5807 6608
intro 6609
mp 5803 1238 6610
intro 6611
gen 6612
mp 5797 1238 6613
intro 6614
dne 6615
mp 5794 1238 6616
intro 6617
gen 6618
mp 465 5789 6619
intro 6620
dne 6621
mp 479 5783 6622
intro 6623
intro 6624
intro 6625
gen 6626
gen 6627
gen 6628
gen 6629
gen 6630
mp 489 5776 6631
intro 6632
* 127 112
+ 6634 17
* 666 6635
+ 112 6636
= 6637 1
* 5 112
* 1 6639
* 17 112
* 1 6641
* 112 112
* 17 6643
* 1 6644
+ 17 6641
+ 5 6646
+ 6645 6647
+ 6642 6648
+ 6640 6649
+ 64 6650
* 5 6635
+ 6652 112
* 6653 561
+ 6654 17
= 1 6655
= 6655 1
+ 6645 6646
+ 6642 6658
+ 6640 6659
+ 64 6660
+ 6661 5
* 5 17
* 17 127
* 5 6664
* 112 127
* 5 6666
* 127 127
* 112 6668
* 5 6669
+ 112 6666
+ 6670 6671
+ 6667 6672
+ 6665 6673
+ 6663 6674
+ 6675 17
= 6676 1
+ 6660 5
+ 64 6678
+ 6674 17
+ 6663 6680
+ 6663 1
= 6681 6682
= 6680 1
+ 6659 5
+ 6640 6685
+ 6673 17
+ 6665 6687
+ 6665 1
= 6688 6689
= 6687 1
+ 6658 5
+ 6642 6692
+ 6672 17
+ 6667 6694
+ 6667 1
= 6695 6696
= 6694 1
+ 6646 5
+ 6645 6699
+ 6671 17
+ 6670 6701
+ 6670 1
= 6702 6703
= 6701 1
+ 5 6641
+ 17 6706
+ 112 25
+ 17 113
= 6708 6709
all 6425
spec 34 17 1238
spec 6711 5 6712
spec 6710 6641 6713
+ 6641 5
+ 17 6715
+ 6666 17
+ 112 6717
= 6718 113
+ 6666 1
+ 1 6666
= 6720 6721
spec 15 6641 1238
spec 6722 5 6723
refl 6716
law 6725
subst 6719 6715 6706 6724 6726
+ 6671 1
+ 112 6720
= 6728 6729
+ 3333 1
= 6731 6423
all 6732
spec 23 17 1238
spec 6733 6641 6734
spec 6730 5 6735
subst 6705 6716 6707 6727 6736
subst 6705 6707 6647 6714 6737
refl 6700
law 6739
subst 6704 6699 6647 6738 6740
+ 6672 1
+ 6670 6728
= 6742 6743
* 364 364
* 127 6745
* 17 6746
+ 6747 5
+ 6748 1
+ 6747 8
= 6749 6750
all 6751
spec 23 6645 1238
spec 6752 6646 6753
spec 6744 5 6754
subst 6698 6700 6648 6741 6755
refl 6693
law 6757
subst 6697 6692 6648 6756 6758
+ 6673 1
+ 6667 6742
= 6760 6761
* 17 5832
+ 6763 5
+ 6764 1
+ 6763 8
= 6765 6766
all 6767
spec 23 6642 1238
spec 6768 6658 6769
spec 6762 5 6770
subst 6691 6693 6649 6759 6771
refl 6686
law 6773
subst 6690 6685 6649 6772 6774
+ 6674 1
+ 6665 6760
= 6776 6777
* 112 364
* 17 6779
+ 6780 5
+ 6781 1
+ 6780 8
= 6782 6783
all 6784
spec 23 6640 1238
spec 6785 6659 6786
spec 6778 5 6787
subst 6684 6686 6650 6775 6788
refl 6679
law 6790
subst 6683 6678 6650 6789 6791
+ 6675 1
+ 6663 6776
= 6793 6794
+ 6715 1
+ 6641 8
= 6796 6797
all 6798
spec 23 64 1238
spec 6799 6660 6800
spec 6795 5 6801
subst 6677 6679 6651 6792 6802
= 6655 42
= 6654 1
+ 6642 17
+ 64 6806
* 6807 2102
+ 6667 112
+ 6663 6809
* 6810 6153
= 6811 1
+ 64 6640
+ 6813 6659
+ 6663 6665
+ 6815 1
+ 6663 6689
= 6816 6817
spec 6799 6640 6800
spec 6818 6659 6819
* 64 2102
* 6806 2102
+ 6821 6822
* 6663 6153
* 6809 6153
+ 6824 6825
= 6826 1
+ 6813 6822
+ 6815 6825
= 6829 6816
= 6825 1
+ 6642 6645
+ 6832 6646
+ 6667 6670
+ 6834 1
+ 6667 6703
= 6835 6836
spec 6768 6645 6769
spec 6837 6646 6838
* 6642 2102
* 17 2102
+ 6840 6841
* 6667 6153
* 112 6153
+ 6843 6844
= 6845 1
+ 6832 6841
+ 6834 6844
= 6848 6835
= 6844 1
+ 6007 6641
* 112 51
+ 6852 6666
= 6853 6721
spec 53 17 1238
refl 6851
law 6856
subst 6854 6007 17 6855 6857
* 112 216
+ 6852 238
= 6859 6860
* 127 8
* 127 5
+ 6863 6510
= 6862 6864
all 6865
spec 74 17 1238
spec 6866 51 6867
spec 6861 112 6868
subst 6850 6851 6646 6858 6869
refl 6847
law 6871
subst 6849 6841 6646 6870 6872
+ 1 6844
= 6845 6874
= 6843 1
* 6642 51
* 6642 112
+ 6877 6878
* 6667 51
* 6667 127
+ 6880 6881
= 6882 1
+ 6642 6878
+ 6667 6881
= 6885 6696
= 6881 1
* 6641 112
* 1 6888
* 6666 127
* 5 6890
= 6891 59
* 6666 1
* 112 6510
= 6893 6894
* 6863 1
* 127 59
= 6896 6897
all 6898
spec 86 17 1238
spec 6899 112 6900
spec 6895 112 6901
refl 6889
law 6903
subst 6892 6888 6644 6902 6904
* 6667 1
* 5 6893
= 6906 6907
spec 85 6641 6507
spec 6908 112 6909
subst 6887 6889 6645 6905 6910
refl 6884
law 6912
subst 6886 6878 6645 6911 6913
+ 1 6881
= 6882 6915
spec 53 6642 1238
refl 6879
law 6918
subst 6916 6877 6642 6917 6919
subst 6883 6884 6832 6914 6920
* 6667 216
+ 6880 6906
= 6922 6923
* 6763 8
* 6763 5
* 6763 1
+ 6926 6927
= 6925 6928
all 6929
spec 74 6642 1238
spec 6930 51 6931
spec 6924 112 6932
subst 6876 6879 6832 6921 6933
refl 6842
law 6935
subst 6875 6840 6832 6934 6936
subst 6846 6847 6833 6873 6937
* 6809 1
+ 6906 238
= 6939 6940
* 6764 1
+ 6927 59
= 6942 6943
all 6944
spec 80 6642 1238
spec 6945 17 6946
spec 6941 2102 6947
subst 6831 6842 6833 6938 6948
subst 6831 6833 6659 6839 6949
refl 6828
law 6951
subst 6830 6822 6659 6950 6952
+ 1 6825
= 6826 6954
= 6824 1
* 64 51
* 64 112
+ 6957 6958
* 6663 51
* 6663 127
+ 6960 6961
= 6962 1
+ 64 6958
+ 6663 6961
= 6965 6682
* 6663 1
* 5 70
= 6967 6968
spec 85 5 6507
spec 6969 112 6970
refl 6964
law 6972
subst 6966 6958 6640 6971 6973
+ 1 6961
= 6962 6975
spec 53 64 1238
refl 6959
law 6978
subst 6976 6957 64 6977 6979
subst 6963 6964 6813 6974 6980
* 6663 216
+ 6960 6967
= 6982 6983
* 6641 8
* 6641 5
* 6641 1
+ 6986 6987
= 6985 6988
all 6989
spec 74 64 1238
spec 6990 51 6991
spec 6984 112 6992
subst 6956 6959 6813 6981 6993
refl 6823
law 6995
subst 6955 6821 6813 6994 6996
subst 6827 6828 6814 6953 6997
* 6810 1
+ 6967 6939
= 6999 7000
* 6715 1
+ 6987 59
= 7002 7003
all 7004
spec 80 64 1238
spec 7005 6806 7006
spec 7001 2102 7007
subst 6812 6823 6814 6998 7008
subst 6812 6814 6661 6820 7009
* 6807 283
* 6810 561
= 7012 6999
= 561 1
+ 112 51
spec 6403 51 6404
= 1 6178
= 6178 1
+ 112 0
s 7019
= 6185 193
add0 112
law 7022
refl 7020
law 7024
subst 7021 7019 112 7023 7025
addS 112 0
law 7027
subst 7018 7020 283 7026 7028
refl 7015
law 7030
subst 7017 7015 283 7029 7031
subst 7014 7015 2102 7016 7032
refl 7011
law 7034
subst 7013 283 2102 7033 7035
* 1 561
= 6654 7037
= 6653 1
+ 64 6642
+ 7040 17
+ 6663 6667
+ 7042 1
+ 6663 6696
= 7043 7044
spec 6799 6642 6800
spec 7045 17 7046
= 6653 3544
= 6652 1
* 1 6706
* 5 25
+ 6663 59
= 7051 7052
spec 73 5 6058
spec 7053 6641 7054
= 6652 59
= 6635 1
= 6635 42
= 6510 6502
spec 66 112 1238
spec 7059 17 7060
refl 445
law 7062
subst 7058 348 6641 7061 7063
subst 7057 6715 6706 6724 7064
refl 448
law 7066
subst 7056 445 6706 7065 7067
subst 7049 7050 7040 7055 7068
refl 449
law 7070
subst 7048 448 7040 7069 7071
subst 7039 7041 6807 7047 7072
refl 450
law 7074
subst 7038 449 6807 7073 7075
subst 6805 7011 6808 7036 7076
subst 6805 6808 6661 7010 7077
refl 451
law 7079
subst 6804 450 6661 7078 7080
subst 6657 6662 6651 6803 7081
subst 6656 451 6651 7082 7080
+ 6645 6706
+ 6642 7084
+ 6640 7085
+ 64 7086
+ 17 7087
+ 17 6666
+ 6670 7089
+ 6667 7090
+ 6665 7091
+ 6663 7092
+ 112 7093
= 7094 1
+ 17 7086
+ 64 7096
+ 112 7092
+ 6663 7098
= 7099 6682
= 7098 1
+ 17 7085
+ 6640 7102
+ 112 7091
+ 6665 7104
= 7105 6689
= 7104 1
+ 17 7084
+ 6642 7108
+ 112 7090
+ 6667 7110
= 7111 6696
= 7110 1
+ 6645 6707
+ 112 7089
+ 6670 7115
= 7116 6703
refl 7114
law 7118
subst 7117 6707 6647 6714 7119
+ 112 6703
+ 6670 113
= 7121 7122
spec 6711 6645 6712
spec 7123 6706 7124
subst 7113 7114 6648 7120 7125
refl 7109
law 7127
subst 7112 7108 6648 7126 7128
+ 112 6696
+ 6667 113
= 7130 7131
spec 6711 6642 6712
spec 7132 7084 7133
subst 7107 7109 6649 7129 7134
refl 7103
law 7136
subst 7106 7102 6649 7135 7137
+ 112 6689
+ 6665 113
= 7139 7140
spec 6711 6640 6712
spec 7141 7085 7142
subst 7101 7103 6650 7138 7143
refl 7097
law 7145
subst 7100 7096 6650 7144 7146
+ 112 6682
+ 6663 113
= 7148 7149
spec 6711 64 6712
spec 7150 7086 7151
subst 7095 7097 6651 7147 7152
= 6637 113
= 6636 1
* 1 112
+ 1 7156
+ 51 7157
* 7158 6706
* 5 127
+ 5 7160
+ 51 7161
* 7162 7089
= 7163 1
+ 6640 6832
+ 64 7165
+ 6706 7166
+ 6665 6834
+ 6663 7168
+ 7089 7169
= 7170 1
+ 6645 6641
+ 6642 7172
+ 6640 7173
+ 64 7174
+ 5 7175
+ 6670 6666
+ 6667 7177
+ 6665 7178
+ 6663 7179
+ 17 7180
= 7181 1
+ 5 7174
+ 64 7183
+ 17 7179
+ 6663 7185
= 7186 6682
= 7185 1
+ 5 7173
+ 6640 7189
+ 17 7178
+ 6665 7191
= 7192 6689
= 7191 1
+ 5 7172
+ 6642 7195
+ 17 7177
+ 6667 7197
= 7198 6696
+ 17 6703
+ 6670 25
= 7200 7201
spec 6256 6645 6257
spec 7202 6641 7203
refl 7196
law 7205
subst 7199 7195 7084 7204 7206
+ 17 6696
+ 6667 25
= 7208 7209
spec 6256 6642 6257
spec 7210 7172 7211
subst 7194 7196 7085 7207 7212
refl 7190
law 7214
subst 7193 7189 7085 7213 7215
+ 17 6689
+ 6665 25
= 7217 7218
spec 6256 6640 6257
spec 7219 7173 7220
subst 7188 7190 7086 7216 7221
refl 7184
law 7223
subst 7187 7183 7086 7222 7224
+ 17 6682
+ 6663 25
= 7226 7227
spec 6256 64 6257
spec 7228 7174 7229
subst 7182 7184 7087 7225 7230
+ 6641 7166
+ 5 7232
+ 6666 7169
+ 17 7234
= 7235 25
= 7234 1
+ 6641 7165
+ 64 7238
+ 6666 7168
+ 6663 7240
= 7241 6682
= 7240 1
+ 6641 6832
+ 6640 7244
+ 6666 6834
+ 6665 7246
= 7247 6689
= 7246 1
+ 6641 6645
+ 6642 7250
+ 6666 6670
+ 6667 7252
= 7253 6696
spec 6722 6645 6723
refl 7251
law 7256
subst 7254 7250 7172 7255 7257
+ 6666 6696
+ 6667 6720
= 7259 7260
+ 5832 8
+ 5832 1
+ 5 7263
= 7262 7264
all 7265
spec 34 6641 1238
spec 7266 6642 7267
spec 7261 6645 7268
subst 7249 7251 7173 7258 7269
refl 7245
law 7271
subst 7248 7244 7173 7270 7272
+ 6666 6689
+ 6665 6720
= 7274 7275
spec 7266 6640 7267
spec 7276 6832 7277
subst 7243 7245 7174 7273 7278
refl 7239
law 7280
subst 7242 7238 7174 7279 7281
+ 6666 6682
+ 6663 6720
= 7283 7284
spec 7266 64 7267
spec 7285 7165 7286
subst 7237 7239 7175 7282 7287
refl 7233
law 7289
subst 7236 7232 7175 7288 7290
+ 7089 1
+ 17 6720
= 7292 7293
spec 5910 6641 5911
spec 7294 7166 7295
subst 7171 7233 7176 7291 7296
subst 7171 7176 7087 7231 7297
* 51 6706
* 7157 6706
+ 7299 7300
* 51 7089
* 7161 7089
+ 7302 7303
= 7304 1
+ 6706 7300
+ 7089 7303
= 7307 7292
= 7303 1
+ 6640 6645
+ 7040 7310
+ 6665 6670
+ 7042 7312
= 7313 1
+ 6642 7310
+ 64 7315
+ 6667 7312
+ 6663 7317
= 7318 6682
+ 6667 6689
+ 6665 6696
= 7320 7321
+ 6763 1
+ 5 7323
= 6766 7324
all 7325
spec 34 6642 1238
spec 7326 6640 7327
spec 7322 6645 7328
refl 7316
law 7330
subst 7319 7315 7165 7329 7331
spec 7045 7310 7046
subst 7314 7316 7166 7332 7333
* 7156 6706
+ 7050 7335
* 5 7089
* 7160 7089
+ 7337 7338
= 7339 1
+ 7040 7335
+ 7042 7338
= 7342 7043
= 7338 1
* 7156 5
* 7156 6641
+ 7345 7346
* 7160 17
* 7160 6666
+ 7348 7349
= 7350 1
+ 6640 7346
+ 6665 7349
= 7353 6689
= 7349 1
* 112 6641
* 1 7356
* 127 6666
* 5 7358
= 7359 59
= 7358 1
* 348 112
* 6634 127
= 7363 6502
refl 7362
law 7365
subst 7364 348 6641 7061 7366
= 1 7363
* 6634 1
* 127 238
= 7369 7370
all 6524
spec 86 112 1238
spec 7372 17 7373
spec 7371 112 7374
subst 7368 7362 7356 7375 7366
subst 7361 7362 6888 7367 7376
subst 7361 6888 6644 6902 7377
refl 7357
law 7379
subst 7360 7356 6644 7378 7380
* 7160 1
* 5 6510
= 7382 7383
spec 85 112 6507
spec 7384 6641 7385
subst 7355 7357 6645 7381 7386
refl 7352
law 7388
subst 7354 7346 6645 7387 7389
+ 1 7349
= 7350 7391
= 7348 1
* 1 148
* 5 146
= 7395 59
spec 7059 5 7060
refl 7394
law 7398
subst 7396 148 6639 7397 7399
spec 7384 5 7385
subst 7393 7394 6640 7400 7401
refl 7347
law 7403
subst 7392 7345 6640 7402 7404
subst 7351 7352 7310 7390 7405
* 7160 25
+ 7348 7382
= 7407 7408
* 17 364
* 7410 8
* 7410 5
* 7410 1
+ 7412 7413
= 7411 7414
all 7415
spec 74 7156 1238
spec 7416 5 7417
spec 7409 6641 7418
subst 7344 7347 7310 7406 7419
refl 7341
law 7421
subst 7343 7335 7310 7420 7422
+ 1 7338
= 7339 7424
refl 7336
law 7426
subst 7425 7050 7040 7055 7427
subst 7340 7341 7311 7423 7428
* 7161 1
+ 59 7382
= 7430 7431
spec 79 7156 6084
spec 7432 6706 7433
subst 7309 7336 7311 7429 7434
subst 7309 7311 7166 7334 7435
refl 7306
law 7437
subst 7308 7300 7166 7436 7438
+ 1 7303
= 7304 7440
= 7302 1
* 51 6641
+ 1460 7443
* 51 6666
+ 719 7445
= 7446 1
+ 5 7443
+ 17 7445
= 7449 25
spec 56 6641 1238
refl 7448
law 7452
subst 7450 7443 6641 7451 7453
+ 1 7445
= 7446 7455
spec 56 5 1238
refl 7444
law 7458
subst 7456 1460 5 7457 7459
subst 7447 7448 6706 7454 7460
* 51 25
+ 719 55
= 7462 7463
spec 1463 5 1464
spec 7464 6641 7465
subst 7442 7444 6706 7461 7466
refl 7301
law 7468
subst 7441 7299 6706 7467 7469
subst 7305 7306 7167 7439 7470
* 7162 1
+ 55 7430
= 7472 7473
spec 1427 7157 1428
spec 7474 6706 7475
subst 7164 7301 7167 7471 7476
subst 7164 7167 7087 7298 7477
* 7158 445
* 7162 6635
= 7480 7472
refl 7479
law 7482
subst 7481 445 6706 7065 7483
* 1 6635
= 6636 7485
= 666 1
+ 7157 51
+ 7161 51
= 7489 1
+ 51 7156
+ 1 7491
+ 5 216
= 7493 1281
spec 34 1 1238
spec 33 51 7495
spec 7494 7156 7496
+ 7156 51
+ 1 7498
+ 7160 51
+ 5 7500
= 7501 8
+ 7160 1
+ 1 7160
= 7503 7504
spec 15 7156 1238
spec 7505 51 7506
refl 7499
law 7508
subst 7502 7498 7491 7507 7509
+ 7161 1
+ 5 7503
= 7511 7512
spec 22 7156 5953
spec 7513 51 7514
subst 7490 7499 7492 7510 7515
subst 7490 7492 7158 7497 7516
s 7157
= 1 7489
+ 7157 0
s 7520
+ 7161 0
s 7522
= 7523 193
add0 7157
law 7525
refl 7521
law 7527
subst 7524 7520 7157 7526 7528
addS 7157 0
law 7530
subst 7490 7521 7518 7529 7531
refl 7488
law 7533
subst 7519 7488 7518 7532 7534
= 666 193
= 568 1
* 2102 1
* 6153 5
= 7539 1
+ 55 238
+ 1460 6863
= 7542 1
+ 1 238
+ 5 6863
= 7545 8
spec 7059 1 7060
refl 7544
law 7548
subst 7546 238 7156 7547 7549
+ 1 6863
= 7542 7551
refl 7541
law 7553
subst 7552 55 1 6569 7554
subst 7543 7544 7157 7550 7555
* 6153 1
+ 55 6510
= 7557 7558
spec 1427 112 1428
spec 7559 1 7560
subst 7540 7541 7157 7556 7561
= 568 64
refl 288
law 7564
subst 7563 283 2102 7033 7565
subst 7537 7538 7157 7562 7566
refl 444
law 7568
subst 7536 288 7157 7567 7569
subst 7487 7518 7488 7535 7570
subst 7487 7488 7158 7517 7571
refl 446
law 7573
subst 7486 444 7158 7572 7574
subst 7155 7479 7159 7484 7575
subst 7155 7159 7087 7478 7576
refl 447
law 7578
subst 7154 446 7087 7577 7579
subst 6638 7088 6651 7153 7580
subst 6638 6651 451 7083 7581
gen 7582
gen 7583
gen 7584
gen 7585
mp 456 6633 7586
intro 7587
imp 423 5355
all 7589
imp 7590 89
all 7591
imp 7592 89
imp 204 7593
all 7594
spec 7594 1 1238
spec 92 1 1238
mp 92 7596 7597
intro 7598
imp 287 5355
all 7600
imp 7601 89
all 7602
imp 7603 89
imp 379 7604
imp 7594 7605
all 7606
= 7 0
imp 7608 89
all 7609
imp 7610 89
imp 7611 434
all 7612
imp 7613 89
all 7614
imp 7615 89
imp 97 7616
ind 7594
* 6 112
s 7619
* 7620 1
* 303 0
s 7622
= 7621 7623
imp 7624 89
all 7625
imp 7626 89
imp 7611 7627
all 7628
spec 7614 0 1238
spec 181 1 1238
imp 97 186
imp 3802 7632
= 665 17
imp 7634 89
all 7635
imp 7636 89
imp 108 3842
imp 7637 7638
all 7639
spec 125 193 1238
spec 7640 0 7641
spec 7633 1 7642
mp 7611 7643 1238
spec 97 1 1238
mp 97 7644 7645
mp 180 7631 7646
intro 7647
dne 7648
intro 7649
gen 7650
mp 7629 7630 7651
intro 7652
intro 7653
mp 7617 7618 7654
spec 4527 5 4528
mp 102 7656 4530
mp 379 7657 1238
mp 204 1238 7658
= 7 561
imp 7660 89
all 7661
imp 7662 89
* 3958 17
s 7664
= 5365 7665
imp 7666 89
all 7667
imp 7668 89
imp 7663 7669
all 7670
imp 7671 89
all 7672
imp 7673 89
* 384 5
= 7675 5576
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
= 169 112
imp 7682 89
all 7683
imp 7684 89
= 113 112
imp 7686 89
all 7687
imp 7688 89
* 514 5
= 7690 5587
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 5346 7697
imp 5515 7698
imp 3956 7699
imp 3949 7700
imp 3428 4006
imp 229 7702
all 7703
* 685 5
s 5619
= 7705 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 379 7713
imp 4095 7714
imp 7704 7715
imp 4002 7716
all 7717
= 216 519
imp 7719 89
all 7720
imp 7721 89
= 59 690
imp 7723 89
all 7724
imp 7725 89
imp 363 7726
imp 229 7727
all 7728
* 3196 5
* 4187 1
s 7731
= 7730 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 379 7739
imp 375 7740
imp 7729 7741
imp 7722 7742
all 7743
all 7744
spec 400 112 1238
spec 7745 17 7746
spec 7718 17 7747
spec 7701 5 7748
mp 359 7749 1238
mp 371 7750 1238
spec 92 17 1238
mp 7689 7751 7752
mp 7685 7753 1238
= 7 563
imp 7755 89
all 7756
imp 7757 89
* 5712 17
s 7759
= 5744 7760
imp 7761 89
all 7762
imp 7763 89
imp 7758 7764
all 7765
imp 7766 89
all 7767
imp 7768 89
= 7 2669
imp 7770 89
all 7771
imp 7772 89
* 4273 1
* 4307 17
s 7775
= 7774 7776
imp 7777 89
all 7778
imp 7779 89
imp 7773 7780
all 7781
imp 7782 89
all 7783
imp 7784 89
* 127 7760
+ 7786 17
* 5712 7787
s 7788
= 5744 7789
imp 7790 89
all 7791
imp 7792 89
imp 7758 7793
all 7794
* 17 5576
+ 7796 1
spec 7783 7797 1238
* 3196 1
= 7799 5
imp 7800 89
all 7801
imp 7802 89
s 5822
* 5414 7804
* 112 7804
+ 7806 5
* 3958 7807
s 7808
= 1 7789
* 5712 1
s 7811
* 127 7812
+ 7813 1
* 5712 7814
s 7815
* 5714 7812
= 7816 7817
* 4307 1
s 7819
* 5 7820
+ 7821 1
* 4307 7822
s 7823
* 4307 5
s 7825
* 7826 7820
= 7824 7827
all 7828
spec 411 3958 1238
spec 7829 112 7830
spec 7818 5 7831
refl 7809
law 7833
subst 7810 7809 7805 7832 7834
= 1 127
imp 7836 89
* 5714 7760
= 5744 7838
imp 7839 89
all 7840
imp 7841 89
* 4307 364
s 7843
= 7799 7844
imp 7845 89
all 7846
imp 7847 89
* 7844 5
= 7799 7849
imp 7850 89
all 7851
imp 7852 89
imp 7848 7853
= 5664 17
imp 7855 89
all 7856
imp 7857 89
= 5664 69
imp 7859 89
all 7860
imp 7861 89
imp 7858 7862
all 7863
* 193 512
s 7865
spec 249 7866 1238
spec 7864 5414 7867
spec 7854 7804 7868
= 7 364
imp 7870 89
all 7871
imp 7872 89
= 7774 7844
imp 7874 89
all 7875
imp 7876 89
imp 5741 7877
spec 7878 1 1238
spec 209 127 5298
spec 252 1 1238
spec 251 127 7881
mp 7758 7882 1238
mp 3236 7880 7883
mp 7837 7884 1238
mp 7873 7879 7885
mp 5748 7869 7886
mp 7842 1238 7887
intro 7888
* 4307 112
s 7890
* 7844 7891
= 7774 7892
imp 7893 89
all 7894
imp 7895 89
subst 1017 1 127 1238 4886
* 2669 690
s 7898
* 7899 1
= 7900 5
imp 7901 89
all 7902
imp 7903 89
* 7804 5414
= 1 7838
* 5714 1
* 1 5714
= 7907 7908
spec 66 5414 1238
spec 7909 7804 7910
refl 7805
law 7912
subst 7906 7805 7905 7911 7913
* 810 1
= 7915 7760
imp 7916 89
all 7917
imp 7918 89
= 7900 7891
imp 7920 89
all 7921
imp 7922 89
* 7891 5
= 7900 7924
imp 7925 89
all 7926
imp 7927 89
imp 7923 7928
* 2700 770
s 7930
* 7931 1
= 7932 17
imp 7933 89
all 7934
imp 7935 89
= 7932 69
imp 7937 89
all 7938
imp 7939 89
imp 7936 7940
all 7941
* 561 512
s 7943
spec 249 7944 1238
spec 7942 7804 7945
spec 7929 5414 7946
* 7944 17
= 7948 7804
spec 7917 17 1238
mp 7949 7950 1238
intro 7951
mp 7919 7947 7952
subst 7904 7905 7805 7914 7953
subst 7896 127 1 7897 7954
mp 7842 1238 7955
intro 7956
mp 7837 7889 7957
intro 7958
dne 7959
subst 7803 7805 7809 7835 7960
intro 7961
gen 7962
mp 7795 7798 7963
intro 7964
mp 7785 1238 7965
intro 7966
gen 7967
mp 7678 1238 7968
intro 7969
dne 7970
mp 7769 1238 7971
intro 7972
gen 7973
mp 7681 7754 7974
intro 7975
dne 7976
mp 7674 1238 7977
intro 7978
gen 7979
mp 7592 7659 7980
intro 7981
dne 7982
intro 7983
intro 7984
gen 7985
mp 7607 7655 7986
mp 7595 7599 7987
intro 7988
intro 7989
gen 7990
gen 7991
mp 443 7588 7992
intro 7993
s 148
* 17 7995
+ 7996 5
* 112 7997
s 7998
= 7999 1
* 17 17
* 5 8001
* 1 8002
* 1 17
+ 8004 6663
+ 8003 8005
+ 51 8006
s 348
* 8008 7995
= 1 8009
= 8009 1
+ 51 6663
+ 51 8004
* 8012 8013
+ 51 6641
+ 51 6639
* 8015 8016
= 8017 1
+ 8003 6663
+ 8013 8019
* 5 6644
+ 8021 6641
+ 8016 8022
= 8023 1
+ 8004 8019
+ 51 8025
+ 6639 8022
+ 51 8027
= 8028 216
+ 8021 1
+ 6639 8030
+ 6639 1
+ 8021 8032
= 8031 8033
+ 6664 8
+ 6664 1
+ 5 8036
= 8035 8037
all 8038
spec 34 8004 1238
spec 8039 8003 8040
spec 8034 6663 8041
refl 8026
law 8043
subst 8029 8025 8006 8042 8044
+ 8016 1
+ 51 8032
= 8046 8047
spec 1283 8004 1284
spec 8048 8019 8049
subst 8024 8026 8007 8045 8050
* 51 8013
* 6663 8013
+ 8052 8053
* 51 8016
* 6641 8016
+ 8055 8056
= 8057 1
+ 8013 8053
+ 8016 8056
= 8060 8046
= 8056 1
+ 6663 8003
+ 6641 1
+ 1 6641
= 8064 8065
spec 15 6663 1238
spec 8066 8003 8067
* 6663 8004
+ 6960 8069
* 6641 51
* 6641 6639
+ 8071 8072
= 8073 1
+ 6663 8069
+ 6641 8072
= 8076 8064
= 8072 1
* 1 8001
* 5 8079
* 5 6643
* 17 8081
= 8082 1
* 64 8001
spec 6969 8001 6970
* 59 8001
* 69 6643
* 1 6643
= 8087 8088
= 70 8004
spec 66 5 1238
spec 8090 1 8091
refl 8086
law 8093
subst 8089 59 64 8092 8094
= 1 8087
* 148 1
* 112 59
= 8097 8098
all 8099
spec 86 5 1238
spec 8100 1 8101
spec 84 8001 8102
subst 8096 8086 8080 8103 8094
subst 8083 8086 8084 8095 8104
subst 8083 8084 8003 8085 8105
* 17 8004
* 5 8107
* 112 6639
* 17 8109
= 8110 70
= 8109 1
* 8004 17
* 6639 1
* 5 238
= 8114 8115
spec 85 17 6507
spec 8116 17 8117
* 70 17
* 148 112
= 8120 7156
= 238 7156
spec 66 17 1238
spec 8122 1 8123
refl 8119
law 8125
subst 8121 70 8004 8124 8126
= 1 8120
spec 6899 1 6900
spec 8099 17 8129
subst 8128 8119 8107 8130 8126
subst 8112 8119 8113 8127 8131
subst 8112 8113 8079 8118 8132
refl 8108
law 8134
subst 8111 8107 8079 8133 8135
* 17 238
= 6987 8137
spec 8100 17 8101
spec 8138 8004 8139
subst 8078 8108 8080 8136 8140
subst 8078 8080 8003 8106 8141
refl 8075
law 8143
subst 8077 8069 8003 8142 8144
+ 1 8072
= 8073 8146
spec 53 6663 1238
refl 8070
law 8149
subst 8147 6960 6663 8148 8150
subst 8074 8075 8063 8145 8151
* 6641 216
+ 8071 6987
= 8153 8154
* 6666 8
* 6666 5
+ 8157 6893
= 8156 8158
all 8159
spec 74 6663 1238
spec 8160 51 8161
spec 8155 8004 8162
subst 8062 8070 8063 8152 8163
subst 8062 8063 8019 8068 8164
refl 8059
law 8166
subst 8061 8053 8019 8165 8167
+ 1 8056
= 8057 8169
= 8055 1
* 51 8004
+ 1257 8172
* 51 6639
+ 1257 8174
= 8175 1
+ 51 8172
+ 51 8174
= 8178 216
spec 56 8004 1238
refl 8177
law 8181
subst 8179 8172 8004 8180 8182
+ 1 8174
= 8175 8184
refl 8173
law 8186
subst 8185 1257 51 1411 8187
subst 8176 8177 8013 8183 8188
spec 1458 8004 1465
subst 8171 8173 8013 8189 8190
refl 8054
law 8192
subst 8170 8052 8013 8191 8193
subst 8058 8059 8020 8168 8194
* 8015 1
+ 55 6987
= 8196 8197
spec 1427 6663 1428
spec 8198 8013 8199
subst 8018 8054 8020 8195 8200
subst 8018 8020 8007 8051 8201
* 8012 402
* 8015 7995
= 8204 8196
= 7995 1
+ 8004 51
+ 1 6639
= 8032 8208
spec 15 8004 1238
spec 8209 51 8210
s 8004
+ 6639 51
= 1 8213
= 8213 1
+ 8004 0
s 8216
+ 6639 0
s 8218
= 8219 193
add0 8004
law 8221
refl 8217
law 8223
subst 8220 8216 8004 8222 8224
addS 8004 0
law 8226
subst 8215 8217 8212 8225 8227
refl 8207
law 8229
subst 8214 8207 8212 8228 8230
= 7995 193
refl 402
law 8233
subst 8232 70 8004 8124 8234
subst 8206 8212 8207 8231 8235
subst 8206 8207 8013 8211 8236
refl 8203
law 8238
subst 8205 402 8013 8237 8239
* 1 7995
= 8009 8241
= 8008 1
+ 6663 51
spec 8066 51 8067
s 6663
+ 6641 51
= 1 8247
= 8247 1
+ 6663 0
s 8250
+ 6641 0
s 8252
= 8253 193
add0 6663
law 8255
refl 8251
law 8257
subst 8254 8250 6663 8256 8258
addS 6663 0
law 8260
subst 8249 8251 8246 8259 8261
refl 8244
law 8263
subst 8248 8244 8246 8262 8264
= 8008 193
spec 8122 5 8123
refl 407
law 8268
subst 8266 69 6663 8267 8269
subst 8243 8246 8244 8265 8270
subst 8243 8244 8012 8245 8271
refl 408
law 8273
subst 8242 407 8012 8272 8274
subst 8011 8203 8014 8240 8275
subst 8011 8014 8007 8202 8276
subst 8010 408 8007 8277 8274
+ 8006 51
+ 6639 6641
+ 8021 8280
+ 8281 51
= 8282 1
+ 51 8005
+ 8003 8284
+ 8021 216
+ 51 8030
= 8286 8287
* 17 6669
+ 8289 8
+ 8289 1
+ 5 8291
= 8290 8292
all 8293
spec 34 8003 1238
spec 8294 51 8295
spec 8288 8005 8296
+ 8005 51
+ 8003 8298
+ 8280 51
+ 8021 8300
= 8301 8030
= 8300 1
+ 8004 8012
+ 6639 216
= 8305 8047
spec 8039 51 8040
spec 8306 6663 8307
+ 8004 8244
+ 6639 8247
= 8310 8032
refl 8309
law 8312
subst 8311 8244 8012 8245 8313
+ 8280 1
+ 6639 8064
= 8315 8316
+ 6664 5
+ 8318 1
= 8319 8035
all 8320
spec 23 8004 1238
spec 8321 6663 8322
spec 8317 51 8323
subst 8303 8309 8304 8314 8324
subst 8303 8304 8284 8308 8325
refl 8299
law 8327
subst 8302 8298 8284 8326 8328
+ 8281 1
+ 8021 8315
= 8330 8331
+ 8289 5
+ 8333 1
= 8334 8290
all 8335
spec 23 8003 1238
spec 8336 8005 8337
spec 8332 51 8338
subst 8283 8299 8285 8329 8339
subst 8283 8285 8007 8297 8340
s 8006
= 1 8282
+ 8006 0
s 8344
+ 8281 0
s 8346
= 8347 193
add0 8006
law 8349
refl 8345
law 8351
subst 8348 8344 8006 8350 8352
addS 8006 0
law 8354
subst 8283 8345 8342 8353 8355
refl 8279
law 8357
subst 8343 8279 8342 8356 8358
= 7999 193
= 7998 1
* 1 6663
+ 8362 5
+ 1 8363
* 17 8364
* 5 6641
+ 8366 17
+ 5 8367
* 112 8368
= 8369 1
* 17 8363
+ 70 8371
* 112 8367
+ 148 8373
= 8374 1
+ 8004 8371
+ 6639 8373
= 8377 8032
= 8373 1
* 17 8362
+ 8380 69
* 112 8366
+ 8382 348
= 8383 1
+ 8003 69
+ 8021 348
= 8386 8030
refl 8385
law 8388
subst 8387 69 6663 8267 8389
+ 1 348
= 8383 8391
= 8382 1
* 17 6663
* 1 8394
* 5 7356
= 8396 59
= 7356 1
* 6663 17
spec 8138 17 8139
* 69 17
= 7362 7156
refl 8401
law 8403
subst 8402 69 6663 8267 8404
= 1 7362
* 348 1
* 112 70
= 8407 8408
spec 6899 5 6900
spec 8409 17 8410
subst 8406 8401 8394 8411 8404
subst 8398 8401 8399 8405 8412
subst 8398 8399 8002 8400 8413
refl 8395
law 8415
subst 8397 8394 8002 8414 8416
* 8004 6663
spec 8116 6663 8117
* 70 6663
* 148 6641
= 8421 6642
refl 8420
law 8423
subst 8422 70 8004 8124 8424
= 1 8421
spec 8099 6663 8129
subst 8426 8420 8380 8427 8424
subst 8393 8420 8418 8425 8428
subst 8393 8418 8395 8419 8429
subst 8393 8395 8003 8417 8430
refl 8381
law 8432
subst 8392 8380 8003 8431 8433
subst 8384 8385 8019 8390 8434
+ 8366 1
* 112 8436
+ 8382 238
= 8437 8438
spec 6866 8362 6867
spec 8439 5 8440
subst 8379 8381 8019 8435 8441
refl 8376
law 8443
subst 8378 8371 8019 8442 8444
+ 1 8373
= 8374 8446
refl 8372
law 8448
subst 8447 70 8004 8124 8449
subst 8375 8376 8025 8445 8450
spec 6866 1 6867
spec 6020 8363 8452
subst 8370 8372 8025 8451 8453
subst 8370 8025 8006 8042 8454
= 7998 238
= 7997 1
+ 8363 1
+ 8367 5
= 8459 1
+ 8362 13
+ 8366 8
+ 5 8436
= 8462 8463
* 17 6666
+ 8465 8
+ 8465 1
+ 5 8467
= 8466 8468
all 8469
spec 34 8362 1238
spec 8470 1 8471
spec 8464 5 8472
+ 8362 8
+ 8366 18
= 8475 8436
refl 8474
law 8477
subst 8476 8 13 6214 8478
+ 8367 1
+ 8366 25
= 8480 8481
+ 8465 5
+ 8483 1
= 8484 8466
all 8485
spec 23 8362 1238
spec 8486 5 8487
spec 8482 1 8488
subst 8460 8474 8461 8479 8489
subst 8460 8461 8364 8473 8490
= 7997 13
= 7996 1
* 5 8013
* 17 8016
= 8495 1
+ 5 8362
spec 5324 8362 5325
* 5 8004
+ 6004 8499
* 17 6639
+ 6007 8501
= 8502 1
+ 5 8499
+ 17 8501
= 8505 25
= 8501 1
* 64 17
spec 6969 17 6970
* 59 17
* 69 112
= 8511 7156
refl 8510
law 8513
subst 8512 59 64 8092 8514
= 1 8511
spec 84 17 8102
subst 8516 8510 8499 8517 8514
subst 8507 8510 8508 8515 8518
subst 8507 8508 8362 8509 8519
refl 8504
law 8521
subst 8506 8499 8362 8520 8522
+ 1 8501
= 8502 8524
refl 8500
law 8526
subst 8525 6004 5 6030 8527
subst 8503 8504 8497 8523 8528
spec 6037 8004 6038
subst 8496 8500 8497 8529 8530
subst 8496 8497 8363 8498 8531
= 7996 70
refl 403
law 8534
subst 8533 402 8013 8237 8535
subst 8493 8494 8363 8532 8536
refl 404
law 8538
subst 8492 403 8363 8537 8539
subst 8457 8458 8364 8491 8540
refl 405
law 8542
subst 8456 404 8364 8541 8543
subst 8361 8365 8006 8455 8544
refl 406
law 8546
subst 8360 405 8006 8545 8547
subst 8000 8342 8279 8359 8548
subst 8000 8279 8007 8341 8549
subst 8000 8007 408 8278 8550
gen 8551
gen 8552
gen 8553
mp 412 7994 8554
intro 8555
* 3615 5
* 7944 1
s 8558
= 8557 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
= 58 364
imp 8567 89
all 8568
spec 3955 193 1238
spec 220 1 1238
mp 220 8570 8571
= 113 127
imp 8573 89
all 8574
imp 8575 89
imp 635 186
imp 3764 8577
spec 7640 17 7641
spec 8578 112 8579
+ 193 5
= 8581 17
spec 421 5 1238
+ 6 17
= 8584 1
+ 51 13
+ 168 5
= 1 8587
= 8587 1
+ 51 17
+ 8590 5
= 8591 1
+ 51 18
= 8593 216
refl 1281
law 8595
subst 8594 8 13 6214 8596
+ 8590 1
+ 51 25
= 8598 8599
spec 1283 5 1284
spec 8600 1 8601
subst 8592 1281 8586 8597 8602
= 8587 13
= 168 1
+ 5 51
spec 5324 51 5325
+ 17 51
= 1 8608
= 8608 1
+ 5 0
s 8611
+ 17 0
s 8613
= 8614 193
add0 5
law 8616
refl 8612
law 8618
subst 8615 8611 5 8617 8619
addS 5 0
law 8621
subst 8610 8612 6 8620 8622
refl 8606
law 8624
subst 8609 8606 6 8623 8625
subst 8605 8606 1279 8607 8626
refl 7
law 8628
subst 8604 6 1279 8627 8629
subst 8589 1280 8586 8603 8630
subst 8588 7 8586 8631 8629
+ 216 5
spec 1283 1 1284
spec 1282 5 8634
= 8584 42
= 6 1
+ 1 51
spec 15 1 1238
spec 14 51 8639
= 1 8606
= 8606 1
s 1905
= 8612 193
add0 1
law 8645
refl 8643
law 8647
subst 8644 1905 1 8646 8648
addS 1 0
law 8650
subst 8642 8643 193 8649 8651
refl 8638
law 8653
subst 8641 8638 193 8652 8654
subst 8637 8638 216 8640 8655
refl 8581
law 8657
subst 8636 193 216 8656 8658
subst 8585 8633 8586 8635 8659
subst 8585 8586 7 8632 8660
subst 8585 7 17 1238 8661
mp 8582 8583 8662
intro 8663
mp 423 8580 8664
mp 8576 8665 1238
mp 5346 8572 8666
* 4121 5
s 7915
= 8668 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
* 3615 1
* 3614 3614
* 3614 8678
s 8679
= 8677 8680
imp 8681 89
all 8682
= 216 3614
imp 8684 89
all 8685
imp 8686 89
spec 346 380 1238
= 216 568
imp 8689 89
all 8690
imp 8691 89
imp 229 8692
imp 5523 8693
spec 236 168 1238
spec 8694 364 8695
mp 5519 8696 5554
mp 4002 8697 1238
mp 8687 8688 8698
* 951 5
s 7900
= 8700 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
* 561 17
* 561 4120
* 8709 8710
+ 8711 5
* 4121 8712
= 8713 8669
imp 8714 89
all 8715
imp 8716 89
* 283 5
* 283 3614
* 8718 8719
+ 8720 1
spec 8706 8721 1238
* 3615 8721
* 7944 8720
s 8724
= 8723 8725
spec 8715 8720 1238
= 8713 1
* 3615 8720
+ 8729 8677
* 4121 8711
+ 8731 8668
= 8732 1
+ 8729 8680
* 4120 4120
* 4120 8735
s 8736
+ 8731 8737
= 8738 1
* 513 8720
s 8740
+ 8729 8741
* 4010 8711
s 8743
+ 8731 8744
= 8745 1
+ 3615 513
* 8747 8720
s 8748
+ 4121 4010
* 8750 8711
s 8751
* 1 8711
s 8753
= 8752 8754
= 1 810
= 810 1
+ 283 168
* 8758 512
s 8759
+ 561 283
* 8761 519
s 8762
= 8763 1
+ 3614 513
s 8765
= 1 8750
+ 4121 1
+ 4120 1
s 8769
= 8768 8770
spec 11 3614 1238
spec 8771 513 8772
refl 8747
law 8774
subst 8767 8747 8766 8773 8775
= 8763 193
* 8761 1
+ 571 288
= 8778 8779
+ 563 5
* 8781 1
+ 4759 59
= 8782 8783
all 8784
spec 80 283 1238
spec 8785 168 8786
spec 8780 512 8787
refl 8760
law 8789
subst 8777 8759 8765 8788 8790
subst 8764 8766 8747 8776 8791
* 1 519
s 8793
= 810 8794
+ 283 17
s 8796
= 1 8761
addS 283 17
law 8799
refl 8758
law 8801
subst 8798 8758 8797 8800 8802
= 563 193
+ 561 112
= 1 8805
refl 8796
law 8807
subst 8806 8796 127 1238 8808
refl 561
law 8810
subst 8804 127 8796 8809 8811
subst 6177 8797 8758 8803 8812
refl 7944
law 8814
subst 8795 561 8758 8813 8815
subst 8757 8760 8747 8792 8816
subst 8756 7944 8747 8817 8815
refl 8749
law 8819
subst 8755 8747 7944 8818 8820
+ 8729 8740
s 8822
+ 8731 8743
s 8824
= 8825 193
= 1 8751
* 8750 1
* 4121 1
* 4010 1
+ 8829 8830
= 8828 8831
+ 951 5
* 8833 1
* 951 1
+ 8835 59
= 8834 8836
all 8837
spec 80 3615 1238
spec 8838 513 8839
spec 8832 8720 8840
refl 8748
law 8842
subst 8827 8748 8822 8841 8843
refl 8823
law 8845
subst 8826 8822 8748 8844 8846
addS 8729 8740
law 8848
subst 8746 8823 8749 8847 8849
subst 8746 8749 8725 8821 8850
+ 8731 193
= 8738 8852
= 1 8743
= 8743 1
* 168 8718
* 512 8719
* 8856 8857
* 519 8710
* 1 8859
= 8860 8736
* 283 8709
= 1 8862
= 8862 1
* 168 5
* 283 8865
* 283 17
* 561 8867
= 8868 571
refl 8866
law 8870
subst 8869 8865 512 1238 8871
+ 8366 6639
+ 6663 8873
+ 5 8874
= 1 8868
= 8868 1
+ 5 6663
* 2102 8878
* 6153 6646
= 8880 1
+ 8878 8873
+ 6646 1
+ 17 8064
= 8883 8884
spec 5910 6663 5911
spec 8885 8873 8886
* 51 8878
* 112 8878
+ 8888 8889
* 51 6646
* 127 6646
+ 8891 8892
= 8893 1
+ 8878 8889
+ 6646 8892
= 8896 8883
= 8892 1
+ 6639 8366
+ 1 6664
= 8036 8900
spec 15 6639 1238
spec 8901 8366 8902
* 112 6663
+ 148 8904
* 127 6641
+ 146 8906
= 8907 1
+ 6639 8904
+ 6664 8906
= 8910 8036
= 8906 1
* 5 348
* 17 6634
= 8914 70
refl 8913
law 8916
subst 8915 348 6641 7061 8917
* 6639 17
* 6664 1
* 17 6510
= 8920 8921
spec 8100 112 8101
spec 8922 17 8923
* 148 17
* 146 112
= 8926 7156
refl 8925
law 8928
subst 8927 148 6639 7397 8929
= 1 8926
* 146 1
* 127 70
= 8932 8933
spec 7372 5 7373
spec 8934 17 8935
subst 8931 8925 8904 8936 8929
subst 8912 8925 8919 8930 8937
subst 8912 8919 8913 8924 8938
subst 8912 8913 8366 8918 8939
refl 8909
law 8941
subst 8911 8904 8366 8940 8942
+ 1 8906
= 8907 8944
refl 8905
law 8946
subst 8945 148 6639 7397 8947
subst 8908 8909 8899 8943 8948
* 127 25
+ 146 6510
= 8950 8951
* 364 8
+ 6512 6168
= 8953 8954
all 8955
spec 74 112 1238
spec 8956 5 8957
spec 8952 6663 8958
subst 8898 8905 8899 8949 8959
subst 8898 8899 8873 8903 8960
refl 8895
law 8962
subst 8897 8889 8873 8961 8963
+ 1 8892
= 8893 8965
= 8891 1
* 51 6663
+ 1460 8968
+ 719 7443
= 8970 1
+ 5 8968
+ 17 7443
= 8973 25
spec 56 6663 1238
refl 8972
law 8976
subst 8974 8968 6663 8975 8977
+ 1 7443
= 8970 8979
refl 8969
law 8981
subst 8980 1460 5 7457 8982
subst 8971 8972 8878 8978 8983
spec 7464 6663 7465
subst 8967 8969 8878 8984 8985
refl 8890
law 8987
subst 8966 8888 8878 8986 8988
subst 8894 8895 8882 8964 8989
spec 7559 8878 7560
subst 8881 8890 8882 8990 8991
subst 8881 8882 8875 8887 8992
* 2102 8865
* 6153 8867
= 8995 7557
= 8867 1
* 8590 5
* 2102 17
= 8999 1
+ 1460 69
+ 719 348
= 9002 1
+ 5 69
+ 17 348
= 9005 25
refl 9004
law 9007
subst 9006 69 6663 8267 9008
= 9002 8391
refl 9001
law 9011
subst 9010 1460 5 7457 9012
subst 9003 9004 8878 9009 9013
= 7538 7541
spec 1427 17 1428
spec 9015 5 9016
subst 9000 9001 8878 9014 9017
= 8867 8004
= 283 1
spec 3545 51 3546
= 1 7015
= 7015 1
= 7020 193
add0 17
law 9025
refl 8614
law 9027
subst 9024 8613 17 9026 9028
addS 17 0
law 9030
subst 9023 8614 168 9029 9031
refl 8608
law 9033
subst 9022 8608 168 9032 9034
subst 9020 8608 8590 9021 9035
refl 8865
law 9037
subst 9019 168 8590 9036 9038
subst 8997 8998 8878 9018 9039
refl 8994
law 9041
subst 8996 8865 8878 9040 9042
* 1 8867
= 8868 9044
subst 9045 283 2102 7033 8871
subst 8877 8994 8879 9043 9046
subst 8877 8879 8875 8993 9047
subst 8876 8866 8875 9048 8871
+ 5 6639
* 8590 9050
+ 17 6664
* 2102 9052
= 9053 1
+ 6663 8366
+ 9050 9055
+ 6641 8465
+ 9052 9057
= 9058 1
+ 6639 9055
+ 5 9060
+ 6664 9057
+ 17 9062
= 9063 25
= 9062 1
+ 6663 8899
+ 6664 8465
+ 6641 9067
= 9068 8064
refl 9066
law 9070
subst 9069 8899 8873 8903 9071
+ 6664 8064
+ 6641 8036
= 9073 9074
+ 6779 8
+ 6779 1
+ 5 9077
= 9076 9078
all 9079
spec 34 6639 1238
spec 9080 6663 9081
spec 9075 8366 9082
subst 9065 9066 8874 9072 9083
refl 9061
law 9085
subst 9064 9060 8874 9084 9086
+ 9052 1
+ 17 8036
= 9088 9089
spec 5910 6639 5911
spec 9090 9055 9091
subst 9059 9061 8875 9087 9092
* 51 9050
* 17 9050
+ 9094 9095
* 51 9052
* 112 9052
+ 9097 9098
= 9099 1
+ 9050 9095
+ 9052 9098
= 9102 9088
= 9098 1
+ 69 8501
* 112 6664
+ 348 9106
= 9107 1
+ 6663 8501
+ 6641 9106
= 9110 8064
= 9106 1
* 6663 112
spec 8138 112 8139
* 348 127
= 9115 6502
refl 8511
law 9117
subst 9116 69 6663 8267 9118
= 1 9115
spec 8409 112 8410
subst 9120 8511 8501 9121 9118
subst 9112 8511 9113 9119 9122
subst 9112 9113 8366 9114 9123
refl 9109
law 9125
subst 9111 8501 8366 9124 9126
+ 1 9106
= 9107 9128
refl 9105
law 9130
subst 9129 69 6663 8267 9131
subst 9108 9109 9055 9127 9132
* 112 25
+ 348 238
= 9134 9135
spec 6866 5 6867
spec 9136 6639 9137
subst 9104 9105 9055 9133 9138
refl 9101
law 9140
subst 9103 9095 9055 9139 9141
+ 1 9098
= 9099 9143
= 9097 1
+ 1460 8174
* 51 6664
+ 719 9147
= 9148 1
+ 5 8174
+ 17 9147
= 9151 25
spec 56 6639 1238
refl 9150
law 9154
subst 9152 8174 6639 9153 9155
+ 1 9147
= 9148 9157
refl 9146
law 9159
subst 9158 1460 5 7457 9160
subst 9149 9150 9050 9156 9161
spec 7464 6639 7465
subst 9145 9146 9050 9162 9163
refl 9096
law 9165
subst 9144 9094 9050 9164 9166
subst 9100 9101 9056 9142 9167
spec 9015 9050 9016
subst 9054 9096 9056 9168 9169
subst 9054 9056 8875 9093 9170
* 8590 8718
* 2102 8709
= 9173 7538
= 8709 1
* 2102 5
* 6153 17
= 9177 1
+ 1460 148
+ 719 146
= 9180 1
+ 5 148
+ 17 146
= 9183 25
refl 9182
law 9185
subst 9184 148 6639 7397 9186
+ 1 146
= 9180 9188
refl 9179
law 9190
subst 9189 1460 5 7457 9191
subst 9181 9182 9050 9187 9192
spec 7559 5 7560
subst 9178 9179 9050 9193 9194
= 8709 8004
refl 8718
law 9197
subst 9196 283 2102 7033 9198
subst 9175 9176 9050 9195 9199
refl 9172
law 9201
subst 9174 8718 9050 9200 9202
* 1 8709
= 8862 9204
refl 8856
law 9206
subst 9205 168 8590 9036 9207
subst 8864 9172 9051 9203 9208
subst 8864 9051 8875 9171 9209
subst 8864 8875 8866 9049 9210
subst 8864 8866 3614 8872 9211
subst 8863 8856 3614 9212 9207
* 4120 1
= 9214 8736
= 1 8859
= 8859 1
* 512 283
* 9218 3614
* 519 561
* 9220 4120
* 1 4120
= 9221 9222
* 519 1
= 9224 8793
spec 66 512 1238
spec 9225 283 9226
refl 9219
law 9228
subst 9223 9218 3614 9227 9229
= 1 9221
* 9220 1
* 519 571
= 9232 9233
* 690 5
* 9235 1
* 690 59
= 9236 9237
all 9238
spec 86 512 1238
spec 9239 283 9240
spec 9234 3614 9241
subst 9231 9219 8857 9242 9229
subst 9217 9219 8678 9230 9243
refl 8857
law 9245
subst 9216 8857 8678 9244 9246
refl 8679
law 9248
subst 9215 8678 8857 9247 9249
subst 8861 3614 8856 9213 9250
* 8709 1
* 4010 9252
* 8862 9224
= 9253 9254
* 1844 59
* 690 1
* 568 9257
= 9256 9258
all 9259
* 4755 59
* 3176 70
= 9261 9262
all 9263
all 9264
spec 354 168 1238
spec 9265 512 9266
spec 9260 8718 9267
spec 9255 8719 9268
subst 8855 8858 8679 9251 9269
refl 8740
law 9271
subst 8854 8740 8679 9270 9272
refl 8734
law 9274
subst 8853 8679 8740 9273 9275
subst 8739 8742 8725 8851 9276
+ 8731 1
= 8732 9278
refl 8730
law 9280
subst 9279 8677 8680 1238 9281
subst 8733 8734 8725 9277 9282
+ 8711 1
* 4121 9284
+ 8731 8829
= 9285 9286
* 951 8
+ 8700 8835
= 9288 9289
all 9290
spec 74 3615 1238
spec 9291 8720 9292
spec 9287 1 9293
subst 8728 8730 8725 9283 9294
mp 8726 8727 9295
intro 9296
mp 8717 8722 9297
intro 9298
mp 8708 1238 9299
intro 9300
gen 9301
mp 8683 8699 9302
intro 9303
dne 9304
mp 8676 1238 9305
intro 9306
gen 9307
mp 8569 8667 9308
intro 9309
dne 9310
mp 8566 1238 9311
intro 9312
gen 9313
mp 378 1238 9314
intro 9315
dne 9316
intro 9317
intro 9318
intro 9319
intro 9320
gen 9321
gen 9322
gen 9323
gen 9324
mp 401 8556 9325
intro 9326
* 6634 69
= 9328 1
* 112 83
* 112 69
* 127 9331
= 9332 1
* 112 6968
* 146 148
= 1 9335
spec 8934 70 8935
refl 350
law 9338
subst 9336 350 9334 9337 9339
= 9332 6510
= 9331 1
* 17 148
= 1 9343
= 9343 1
= 9343 70
refl 6968
law 9347
subst 9346 70 8004 8124 9348
subst 9345 8499 8362 8520 9349
subst 9344 6968 8362 9350 9348
* 17 64
= 8904 1
* 1 69
= 8913 59
refl 9354
law 9356
subst 9355 69 6663 8267 9357
* 8004 5
spec 8116 5 8117
* 70 5
= 8925 8004
refl 9361
law 9363
subst 9362 70 8004 8124 9364
= 1 8925
spec 8099 5 8129
subst 9366 9361 9352 9367 9364
subst 9353 9361 9359 9365 9368
subst 9353 9359 9354 9360 9369
subst 9353 9354 8362 9358 9370
= 9331 238
refl 83
law 9373
subst 9372 59 64 8092 9374
subst 9342 9352 8362 9371 9375
subst 9342 8362 6968 9351 9376
refl 9330
law 9378
subst 9341 83 6968 9377 9379
subst 9333 9334 350 9340 9380
spec 7371 59 7374
subst 9329 9330 350 9381 9382
gen 9383
gen 9384
gen 9385
gen 9386
mp 355 9327 9387
intro 9388
spec 337 1 1238
mp 229 9390 1238
* 168 1
* 17 8001
s 9393
= 9392 9394
imp 9395 89
all 9396
imp 9397 89
s 59
* 6 9399
= 9400 341
spec 9396 9399 1238
s 64
* 193 9403
* 1 1
* 1 9405
s 9406
= 9404 9407
subst 4287 5 193 1238 4289
s 6
* 6 5
s 9411
* 9410 9412
= 9413 1
+ 9405 9406
+ 9405 9415
+ 9405 9416
+ 1 9417
+ 1 9418
+ 1 9419
+ 51 9420
+ 51 9421
* 193 193
* 193 9423
s 9424
* 6 6
* 6 9426
s 9427
= 1 9428
= 9428 1
+ 9421 51
+ 339 340
+ 339 9432
+ 339 9433
+ 5 9434
+ 5 9435
+ 5 9436
+ 51 9437
+ 9438 51
= 9439 1
+ 9420 51
+ 51 9441
+ 9437 51
+ 51 9443
= 9444 216
= 9443 1
+ 51 9419
+ 1 9447
spec 7494 9419 7496
+ 9419 51
+ 1 9450
+ 9436 51
+ 5 9452
= 9453 8
= 9452 1
+ 51 9418
+ 1 9456
spec 7494 9418 7496
+ 9418 51
+ 1 9459
+ 9435 51
+ 5 9461
= 9462 8
= 9461 1
+ 51 9417
+ 1 9465
spec 7494 9417 7496
+ 9417 51
+ 1 9468
+ 9434 51
+ 5 9470
= 9471 8
= 9470 1
+ 51 9416
+ 9405 9474
+ 339 216
+ 339 1
+ 51 9477
= 9476 9478
+ 8001 8
+ 8001 1
+ 5 9481
= 9480 9482
all 9483
spec 34 9405 1238
spec 9484 51 9485
spec 9479 9416 9486
+ 9416 51
+ 9405 9488
+ 9433 51
+ 339 9490
= 9491 9477
= 9490 1
+ 51 9415
+ 9405 9494
spec 9479 9415 9486
+ 9415 51
+ 9405 9497
+ 9432 51
+ 339 9499
= 9500 9477
= 9499 1
+ 51 9406
+ 9405 9503
spec 9479 9406 9486
+ 9406 51
+ 9405 9506
+ 340 51
+ 339 9508
= 9509 9477
+ 340 1
+ 1 340
= 9511 9512
spec 15 9406 1238
spec 9513 51 9514
refl 9507
law 9516
subst 9510 9506 9503 9515 9517
+ 9432 1
+ 339 9511
= 9519 9520
+ 8001 5
+ 9522 1
= 9523 9480
all 9524
spec 23 9405 1238
spec 9525 9406 9526
spec 9521 51 9527
subst 9502 9507 9504 9518 9528
subst 9502 9504 9494 9505 9529
refl 9498
law 9531
subst 9501 9497 9494 9530 9532
+ 9433 1
+ 339 9519
= 9534 9535
spec 9525 9415 9526
spec 9536 51 9537
subst 9493 9498 9495 9533 9538
subst 9493 9495 9474 9496 9539
refl 9489
law 9541
subst 9492 9488 9474 9540 9542
+ 9434 1
+ 339 9534
= 9544 9545
spec 9525 9416 9526
spec 9546 51 9547
subst 9473 9489 9475 9543 9548
subst 9473 9475 9465 9487 9549
refl 9469
law 9551
subst 9472 9468 9465 9550 9552
+ 9435 1
+ 5 9544
= 9554 9555
spec 22 9417 5953
spec 9556 51 9557
subst 9464 9469 9466 9553 9558
subst 9464 9466 9456 9467 9559
refl 9460
law 9561
subst 9463 9459 9456 9560 9562
+ 9436 1
+ 5 9554
= 9564 9565
spec 22 9418 5953
spec 9566 51 9567
subst 9455 9460 9457 9563 9568
subst 9455 9457 9447 9458 9569
refl 9451
law 9571
subst 9454 9450 9447 9570 9572
+ 9437 1
+ 5 9564
= 9574 9575
spec 22 9419 5953
spec 9576 51 9577
subst 9446 9451 9448 9573 9578
subst 9446 9448 9421 9449 9579
refl 9442
law 9581
subst 9445 9441 9421 9580 9582
+ 9438 1
+ 51 9574
= 9584 9585
spec 1283 9420 1284
spec 9586 51 9587
subst 9440 9442 9422 9583 9588
s 9421
= 1 9439
+ 9421 0
s 9592
+ 9438 0
s 9594
= 9595 193
add0 9421
law 9597
refl 9593
law 9599
subst 9596 9592 9421 9598 9600
addS 9421 0
law 9602
subst 9440 9593 9590 9601 9603
refl 9431
law 9605
subst 9591 9431 9590 9604 9606
= 9428 193
= 9427 1
+ 1 9405
+ 1 9610
+ 51 9611
* 216 9612
+ 5 339
+ 5 9614
+ 51 9615
* 1279 9616
= 9617 1
+ 1 9416
+ 9612 9619
+ 5 9433
+ 9616 9621
= 9622 1
+ 9611 9619
+ 51 9624
+ 9615 9621
+ 51 9626
= 9627 216
= 9626 1
+ 9610 9619
+ 1 9630
+ 9614 9621
+ 5 9632
= 9633 8
= 9632 1
+ 9405 9619
+ 1 9636
+ 339 9621
+ 5 9638
= 9639 8
+ 339 8
+ 5 9477
= 9641 9642
spec 9484 1 9485
spec 9643 9416 9644
refl 9637
law 9646
subst 9640 9636 9418 9645 9647
+ 9614 1
= 9649 9642
spec 22 9405 5953
spec 9650 9619 9651
subst 9635 9637 9419 9648 9652
refl 9631
law 9654
subst 9634 9630 9419 9653 9655
+ 9615 1
+ 5 9649
= 9657 9658
spec 22 9610 5953
spec 9659 9619 9660
subst 9629 9631 9420 9656 9661
refl 9625
law 9663
subst 9628 9624 9420 9662 9664
+ 9616 1
+ 51 9657
= 9666 9667
spec 1283 9611 1284
spec 9668 9619 9669
subst 9623 9625 9421 9665 9670
* 51 9612
* 1 9612
+ 9672 9673
* 51 9616
* 5 9616
+ 9675 9676
= 9677 1
+ 9612 9673
+ 9616 9676
= 9680 9666
= 9676 1
* 1 9611
+ 52 9683
* 5 9615
+ 6004 9685
= 9686 1
+ 1 9683
+ 5 9685
= 9689 8
= 9685 1
* 1 9610
+ 9405 9692
* 5 9614
+ 339 9694
= 9695 9477
* 5 8
+ 339 59
= 9697 9698
spec 73 1 6058
spec 9699 9405 9700
refl 9693
law 9702
subst 9696 9692 9415 9701 9703
spec 9699 9610 9700
subst 9691 9693 9416 9704 9705
refl 9688
law 9707
subst 9690 9683 9416 9706 9708
+ 1 9685
= 9686 9710
refl 9684
law 9712
subst 9711 52 1 6066 9713
subst 9687 9688 9619 9709 9714
spec 6073 9611 6074
subst 9682 9684 9619 9715 9716
refl 9679
law 9718
subst 9681 9673 9619 9717 9719
+ 1 9676
= 9677 9721
= 9675 1
* 51 9611
+ 1257 9724
* 51 9615
+ 1257 9726
= 9727 1
+ 51 9724
+ 51 9726
= 9730 216
= 9726 1
* 51 9610
+ 55 9733
* 51 9614
+ 1460 9735
= 9736 1
+ 1 9733
+ 5 9735
= 9739 8
= 9735 1
* 51 9405
+ 55 9742
* 51 339
+ 1460 9744
= 9745 1
+ 1 9742
+ 5 9744
= 9748 8
spec 56 9405 1238
refl 9747
law 9751
subst 9749 9742 9405 9750 9752
+ 1 9744
= 9745 9754
refl 9743
law 9756
subst 9755 55 1 6569 9757
subst 9746 9747 9610 9753 9758
spec 1463 1 1464
spec 1462 9405 9760
subst 9741 9743 9610 9759 9761
refl 9738
law 9763
subst 9740 9733 9610 9762 9764
+ 1 9735
= 9736 9766
refl 9734
law 9768
subst 9767 55 1 6569 9769
subst 9737 9738 9611 9765 9770
spec 1462 9610 9760
subst 9732 9734 9611 9771 9772
refl 9729
law 9774
subst 9731 9724 9611 9773 9775
+ 1 9726
= 9727 9777
refl 9725
law 9779
subst 9778 1257 51 1411 9780
subst 9728 9729 9612 9776 9781
spec 1458 9611 1465
subst 9723 9725 9612 9782 9783
refl 9674
law 9785
subst 9722 9672 9612 9784 9786
subst 9678 9679 9620 9720 9787
spec 1427 1 1428
spec 1426 9612 9789
subst 9618 9674 9620 9788 9790
subst 9618 9620 9421 9671 9791
* 216 9423
* 1279 9426
= 9794 1424
= 9426 1
* 216 216
* 1279 1279
= 9798 1
+ 216 9610
spec 1282 9610 8634
* 1 216
+ 1456 9802
* 51 1279
* 5 1279
+ 9804 9805
= 9806 1
+ 216 9802
+ 1279 9805
= 9809 1280
= 9805 1
+ 52 9405
+ 6004 339
+ 1 339
= 9813 9814
refl 9812
law 9816
subst 9815 52 1 6066 9817
spec 6073 1 6074
subst 9811 9812 9610 9818 9819
refl 9808
law 9821
subst 9810 9802 9610 9820 9822
+ 1 9805
= 9806 9824
= 9804 1
+ 1257 1460
= 9827 1
+ 51 55
+ 51 1460
= 9830 216
refl 9829
law 9832
subst 9831 55 1 6569 9833
+ 1 1460
= 9827 9835
refl 1457
law 9837
subst 9836 1257 51 1411 9838
subst 9828 9829 216 9834 9839
spec 1458 1 1465
subst 9826 1457 216 9840 9841
refl 9803
law 9843
subst 9825 1456 216 9842 9844
subst 9807 9808 9800 9823 9845
spec 1426 216 9789
subst 9799 9803 9800 9846 9847
subst 9799 9800 9612 9801 9848
* 216 193
* 1279 6
= 9851 1424
refl 9850
law 9853
subst 9852 193 216 8656 9854
* 1 6
= 9426 9856
refl 9423
law 9858
subst 9857 193 216 8656 9859
subst 9796 9850 9797 9855 9860
subst 9796 9797 9612 9849 9861
refl 9793
law 9863
subst 9795 9423 9612 9862 9864
* 1 9426
= 9427 9866
refl 9424
law 9868
subst 9867 193 216 8656 9869
subst 9609 9793 9613 9865 9870
subst 9609 9613 9421 9792 9871
refl 9425
law 9873
subst 9608 9424 9421 9872 9874
subst 9430 9590 9431 9607 9875
subst 9430 9431 9422 9589 9876
subst 9429 9425 9422 9877 9874
+ 51 9610
* 1277 9879
+ 51 1279
+ 51 9614
* 9881 9882
= 9883 1
+ 1 9619
+ 51 9885
+ 9879 9886
+ 5 9621
+ 51 9888
+ 9882 9889
= 9890 1
+ 9610 9886
+ 51 9892
+ 9614 9889
+ 51 9894
= 9895 216
= 9894 1
+ 9405 9886
+ 1 9898
+ 339 9889
+ 5 9900
= 9901 8
= 9900 1
+ 9405 9885
+ 51 9904
+ 339 9888
+ 51 9906
= 9907 216
= 9906 1
spec 9643 9619 9644
subst 9909 9637 9419 9648 9910
refl 9905
law 9912
subst 9908 9904 9419 9911 9913
spec 9479 9885 9486
subst 9903 9905 9447 9914 9915
refl 9899
law 9917
subst 9902 9898 9447 9916 9918
spec 9650 9886 9651
subst 9897 9899 9448 9919 9920
subst 9897 9448 9421 9449 9921
refl 9893
law 9923
subst 9896 9892 9421 9922 9924
+ 9882 1
+ 51 9649
= 9926 9927
spec 1283 9610 1284
spec 9928 9886 9929
subst 9891 9893 9422 9925 9930
* 51 9879
* 216 9879
+ 9932 9933
* 51 9882
* 1279 9882
+ 9935 9936
= 9937 1
+ 9879 9933
+ 9882 9936
= 9940 9926
= 9936 1
+ 1 9415
+ 9879 9943
+ 5 9432
+ 9882 9945
= 9946 1
+ 9610 9943
+ 51 9948
+ 9614 9945
+ 51 9950
= 9951 216
= 9950 1
+ 9405 9943
+ 1 9954
+ 339 9945
+ 5 9956
= 9957 8
spec 9643 9415 9644
refl 9955
law 9960
subst 9958 9954 9619 9959 9961
spec 9650 9943 9651
subst 9953 9955 9885 9962 9963
refl 9949
law 9965
subst 9952 9948 9885 9964 9966
spec 9928 9943 9929
subst 9947 9949 9886 9967 9968
* 1 9879
+ 9932 9970
* 5 9882
+ 9935 9972
= 9973 1
+ 9879 9970
+ 9882 9972
= 9976 9926
= 9972 1
+ 52 9692
+ 6004 9694
= 9980 1
+ 1 9692
+ 5 9694
= 9983 8
refl 9982
law 9985
subst 9984 9692 9415 9701 9986
+ 1 9694
= 9980 9988
refl 9979
law 9990
subst 9989 52 1 6066 9991
subst 9981 9982 9943 9987 9992
spec 6073 9610 6074
subst 9978 9979 9943 9993 9994
refl 9975
law 9996
subst 9977 9970 9943 9995 9997
+ 1 9972
= 9973 9999
= 9935 1
+ 1257 9733
+ 1257 9735
= 10003 1
+ 51 9733
+ 51 9735
= 10006 216
refl 10005
law 10008
subst 10007 9733 9610 9762 10009
= 10003 9766
refl 10002
law 10012
subst 10011 1257 51 1411 10013
subst 10004 10005 9879 10010 10014
spec 1458 9610 1465
subst 10001 10002 9879 10015 10016
refl 9971
law 10018
subst 10000 9932 9879 10017 10019
subst 9974 9975 9944 9998 10020
spec 1426 9879 9789
subst 9942 9971 9944 10021 10022
subst 9942 9944 9886 9969 10023
refl 9939
law 10025
subst 9941 9933 9886 10024 10026
+ 1 9936
= 9937 10028
refl 9934
law 10030
subst 10029 9932 9879 10017 10031
subst 9938 9939 9887 10027 10032
* 9881 1
+ 55 1424
= 10034 10035
spec 1427 216 1428
spec 10036 9879 10037
subst 9884 9934 9887 10033 10038
subst 9884 9887 9422 9931 10039
* 193 1
s 10041
* 1277 10042
* 9881 9412
= 10044 10034
= 9412 1
+ 9610 51
+ 9614 51
= 10048 1
+ 51 9405
+ 1 10050
spec 7494 9405 7496
+ 9405 51
+ 1 10053
+ 339 51
+ 5 10055
= 10056 8
= 9477 9814
spec 15 9405 1238
spec 10058 51 10059
refl 10054
law 10061
subst 10057 10053 10050 10060 10062
spec 9650 51 9651
subst 10049 10054 10051 10063 10064
subst 10049 10051 9879 10052 10065
s 9610
= 1 10048
+ 9610 0
s 10069
+ 9614 0
s 10071
= 10072 193
add0 9610
law 10074
refl 10070
law 10076
subst 10073 10069 9610 10075 10077
addS 9610 0
law 10079
subst 10049 10070 10067 10078 10080
refl 10047
law 10082
subst 10068 10047 10067 10081 10083
= 9412 193
= 9411 1
* 216 1
* 1279 5
= 10088 1
+ 55 9405
+ 1460 339
= 10091 9814
refl 10090
law 10093
subst 10092 55 1 6569 10094
spec 1426 1 9789
subst 10089 10090 9610 10095 10096
= 9411 64
refl 10041
law 10099
subst 10098 193 216 8656 10100
subst 10086 10087 9610 10097 10101
refl 10042
law 10103
subst 10085 10041 9610 10102 10104
subst 10046 10067 10047 10084 10105
subst 10046 10047 9879 10066 10106
refl 10043
law 10108
subst 10045 10042 9879 10107 10109
* 1 9412
= 9413 10111
s 193
= 9410 1
+ 216 51
+ 1279 51
= 10116 1
+ 51 8638
+ 51 8606
= 10119 216
refl 10118
law 10121
subst 10120 8638 216 8640 10122
spec 1282 51 8634
subst 10117 10118 1277 10123 10124
s 216
= 1 10116
+ 216 0
s 10128
+ 1279 0
s 10130
= 10131 193
add0 216
law 10133
refl 10129
law 10135
subst 10132 10128 216 10134 10136
addS 216 0
law 10138
subst 10117 10129 10126 10137 10139
refl 10115
law 10141
subst 10127 10115 10126 10140 10142
= 9410 193
refl 10113
law 10145
subst 10144 193 216 8656 10146
subst 10114 10126 10115 10143 10147
subst 10114 10115 1277 10125 10148
* 10113 10042
refl 10150
law 10151
subst 10112 10113 1277 10149 10152
subst 9414 10043 9880 10110 10153
subst 9414 9880 9422 10040 10154
subst 9414 9422 9425 9878 10155
subst 9408 193 5 9409 10156
mp 9401 9402 10157
intro 10158
mp 9398 1238 10159
intro 10160
gen 10161
mp 196 9391 10162
intro 10163
dne 10164
intro 10165
gen 10166
mp 347 9389 10167
intro 10168
spec 198 1 1238
= 0 1
imp 10171 89
imp 229 10172
spec 189 0 1238
spec 10173 1 10174
mp 229 10175 1238
subst 1017 1 0 1238 4886
mp 10171 10176 10177
intro 10178
mp 192 10170 10179
intro 10180
gen 10181
mp 338 10169 10182
intro 10183
imp 316 89
all 10185
= 4548 17
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
imp 616 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
* 193 5
spec 300 10197 1238
spec 10196 17 10198
imp 624 89
all 10200
imp 10201 89
spec 10200 1 1238
imp 4555 624
* 381 1
+ 10205 5
= 10206 512
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 3396 10211
imp 10212 89
imp 10213 3817
all 10214
= 309 519
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 307 10220
imp 10221 89
= 519 318
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 307 10227
imp 10228 89
imp 10222 10229
all 10230
all 10231
spec 329 112 1238
spec 10232 17 10233
spec 10215 5 10234
spec 10204 1 10235
mp 316 10236 1238
mp 325 10203 10237
intro 10238
mp 10202 1238 10239
intro 10240
gen 10241
mp 10186 10199 10242
intro 10243
dne 10244
gen 10245
gen 10246
gen 10247
mp 336 10184 10248
intro 10249
mp 315 1238 4694
intro 10251
dne 10252
mp 307 1238 10253
mp 313 1238 1238
intro 10255
intro 10256
mp 315 1238 10257
intro 10258
dne 10259
spec 464 1 1238
= 364 1
= 1 4707
subst 10263 309 127 1238 4718
subst 10262 309 318 4719 10264
mp 319 10261 10265
intro 10266
mp 466 1238 10267
intro 10268
gen 10269
mp 312 10260 10270
intro 10271
dne 10272
mp 322 10254 10273
intro 10274
intro 10275
gen 10276
gen 10277
gen 10278
gen 10279
mp 330 10250 10280
intro 10281
= 289 168
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 287 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 299 10292
all 10293
= 7 168
imp 10295 89
all 10296
imp 10297 89
+ 9392 5
= 10299 0
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
imp 10298 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
ind 299
+ 58 0
= 10311 0
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 220 10316
imp 10317 89
spec 10307 0 1238
mp 220 1238 8571
* 193 0
+ 10321 0
= 10322 0
spec 10313 0 1238
* 6 0
+ 10325 0
= 10326 1
mul0 193
law 10328
add0 10321
law 10330
subst 10327 10321 0 10329 10331
mp 10323 10324 10332
intro 10333
mp 10315 10320 10334
intro 10335
mp 10318 10319 10336
intro 10337
mp 10309 10310 10338
+ 571 5
= 10340 283
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 7663 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
mp 293 1238 1238
intro 10351
intro 10352
mp 295 1238 10353
intro 10354
dne 10355
+ 4759 5
= 10357 561
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 7758 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
= 6 283
imp 10368 89
s 168
+ 10370 1
= 10371 561
imp 10372 89
all 10373
imp 10374 89
+ 571 168
= 10376 283
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 10375 10381
imp 10382 89
spec 10365 6 1238
imp 8605 89
s 283
+ 10386 1
= 10387 5
imp 10388 89
all 10389
imp 10390 89
imp 10385 10391
imp 3842 10392
spec 210 6 1238
spec 10393 283 10394
mp 3785 10395 1238
mp 10369 10396 1238
mp 10375 1238 10397
+ 288 6
= 10399 168
spec 10378 1 1238
+ 568 168
= 10402 1
s 289
s 4741
= 10405 193
refl 10404
law 10407
subst 10406 289 17 1238 10408
addS 288 5
law 10410
subst 10403 10404 168 10409 10411
mp 10400 10401 10412
intro 10413
mp 10380 10398 10414
intro 10415
mp 10383 10384 10416
intro 10417
mp 10367 1238 10418
intro 10419
+ 571 0
= 10421 283
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 5523 10426
imp 10427 89
spec 10365 0 1238
spec 220 112 1238
mp 5523 1238 10430
* 283 193
+ 10432 0
= 10433 168
spec 10423 193 1238
+ 5192 0
= 10436 1
+ 288 283
= 5032 1
+ 64 1
+ 64 168
= 10440 10441
= 1 561
= 1 168
refl 6
law 10445
subst 10444 6 283 1238 10446
refl 283
law 10448
subst 10443 283 6 10447 10449
+ 58 6
refl 10451
law 10452
subst 10442 6 283 10450 10453
subst 10439 10399 168 10412 10454
mulS 283 1
law 10456
add0 10432
law 10458
subst 10437 10432 10438 10457 10459
subst 10437 10438 168 10455 10460
mp 10434 10435 10461
intro 10462
mp 10425 10431 10463
intro 10464
mp 10428 10429 10465
intro 10466
mp 10367 1238 10467
intro 10468
mp 10369 10420 10469
intro 10470
dne 10471
mp 10367 1238 10472
intro 10473
gen 10474
mp 292 10356 10475
intro 10476
dne 10477
intro 10478
mp 295 1238 4921
intro 10480
dne 10481
mp 287 10479 10482
mp 10350 1238 10483
intro 10484
gen 10485
mp 298 1238 10486
intro 10487
dne 10488
intro 10489
gen 10490
mp 10294 10339 10491
gen 10492
mp 301 10282 10493
intro 10494
= 8 283
imp 10496 89
all 10497
imp 10498 89
imp 10499 268
imp 229 10500
all 10501
imp 10502 272
imp 10503 89
imp 10504 89
imp 229 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 280 10510
all 10511
= 8 0
imp 10513 89
all 10514
imp 10515 89
imp 10516 268
imp 229 10517
all 10518
imp 10519 200
imp 10520 89
imp 10521 89
imp 229 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
ind 280
= 59 168
imp 10529 89
all 10530
imp 10531 89
imp 10516 10532
imp 229 10533
all 10534
imp 102 89
imp 10535 10536
imp 10537 89
imp 10538 89
imp 220 10539
imp 10540 89
spec 10525 193 1238
= 216 0
imp 10543 89
all 10544
imp 10545 89
spec 181 0 1238
imp 108 229
imp 225 10548
all 10549
spec 125 51 1238
spec 10550 1 10551
spec 10549 0 10552
mp 229 10553 1238
mp 10516 10554 1238
mp 10546 10547 10555
intro 10556
dne 10557
intro 10558
intro 10559
gen 10560
mp 10535 1238 10561
mp 102 10562 4530
intro 10563
mp 10538 10320 10564
intro 10565
mp 10541 10542 10566
intro 10567
mp 10527 10528 10568
= 8 561
imp 10570 89
all 10571
imp 10572 89
imp 10573 268
imp 229 10574
all 10575
imp 635 89
imp 10576 10577
imp 10578 89
imp 10579 89
imp 229 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
* 5 168
= 216 10586
imp 10587 89
all 10588
imp 10589 89
* 17 283
= 59 10591
imp 10592 89
all 10593
imp 10594 89
imp 10499 10595
imp 229 10596
all 10597
= 113 10586
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 10598 10603
imp 10604 89
imp 10605 89
imp 10590 10606
imp 10607 89
spec 10583 9856 1238
= 216 168
imp 10610 89
all 10611
imp 10612 89
spec 236 1 1238
spec 235 6 10614
mp 229 10615 1238
spec 220 5 1238
mp 10613 10616 10617
mp 10590 1238 10618
imp 10444 89
= 70 112
imp 10621 89
all 10622
imp 10623 89
= 70 148
imp 10625 89
all 10626
imp 10627 89
imp 10624 10628
spec 249 1 1238
spec 248 5 10630
spec 10629 168 10631
imp 363 416
imp 229 10633
spec 10634 1 1238
mp 229 10635 1238
spec 251 17 7881
spec 209 168 5298
mp 10499 10638 1238
mp 10620 10639 1238
mp 287 10637 10640
mp 264 10636 10641
mp 268 10632 10642
mp 10595 1238 10643
intro 10644
= 64 10586
spec 10593 5 1238
= 8004 10591
subst 1017 1 168 1238 4886
* 1 283
= 288 10650
spec 66 168 1238
spec 10651 5 10652
subst 10648 168 1 10649 10653
mp 10646 10647 10654
intro 10655
mp 10595 1238 10656
intro 10657
mp 10620 10645 10658
intro 10659
dne 10660
intro 10661
intro 10662
gen 10663
mp 10598 1238 10664
= 8 10586
imp 10666 89
all 10667
imp 10668 89
spec 3537 1 3538
spec 5465 9856 10670
mp 121 10671 1238
spec 259 1 1238
spec 258 6 10673
mp 10613 10674 10617
mp 10669 10672 10675
mp 10602 10665 10676
intro 10677
mp 10605 10619 10678
intro 10679
mp 10608 10609 10680
intro 10681
intro 10682
mp 121 1238 1238
intro 10684
intro 10685
mp 273 1238 10686
intro 10687
dne 10688
mp 121 10683 10689
intro 10690
mp 271 1238 1238
intro 10692
intro 10693
mp 273 1238 10694
intro 10695
dne 10696
mp 271 10691 10697
intro 10698
mp 274 1238 1238
intro 10700
intro 10701
mp 276 1238 10702
intro 10703
dne 10704
mp 274 10699 10705
intro 10706
mp 276 1238 3742
intro 10708
dne 10709
mp 229 10707 10710
intro 10711
mp 277 10712 1238
mp 10585 1238 10713
intro 10714
gen 10715
mp 279 1238 10716
intro 10717
dne 10718
intro 10719
gen 10720
mp 10512 10569 10721
gen 10722
mp 282 10495 10723
intro 10724
+ 6007 1
= 10726 69
imp 10727 89
all 10728
imp 10729 89
= 25 6007
imp 10731 89
all 10732
imp 10733 89
= 113 6852
imp 10735 89
all 10736
imp 10737 89
+ 6852 1
= 10739 5
imp 10740 89
all 10741
imp 10742 89
imp 10743 121
imp 10738 10744
spec 5466 6004 5467
spec 10745 59 10746
= 5 6004
spec 5305 6004 5306
= 1 6007
refl 6004
law 10751
subst 10750 6004 5 6030 10752
mp 10748 10749 10753
mp 10734 10747 10754
= 10739 148
imp 10756 89
all 10757
imp 10758 89
imp 229 10759
imp 7689 10760
= 147 6863
imp 10762 89
all 10763
imp 10764 89
imp 108 10765
imp 5515 10766
all 10767
= 769 112
imp 10769 89
all 10770
imp 10771 89
* 364 17
+ 10773 1
= 10774 148
imp 10775 89
all 10776
imp 10777 89
imp 108 10778
imp 10772 10779
all 10780
all 10781
spec 157 5 1238
spec 10782 5 10783
spec 10768 51 10784
spec 10761 1 10785
mp 3777 10786 3779
mp 229 10787 1238
mp 10730 10755 10788
intro 10789
gen 10790
gen 10791
mp 260 10725 10792
intro 10793
+ 8608 1
= 10795 8606
imp 10796 89
all 10797
imp 10798 89
= 6731 18
imp 10800 89
all 10801
imp 10802 89
imp 10803 5463
all 10804
spec 166 5 1238
spec 10805 1 10806
spec 164 51 10807
= 169 8606
imp 10809 89
all 10810
imp 10811 89
= 10795 168
imp 10813 89
all 10814
imp 10815 89
+ 7015 1
= 10817 283
imp 10818 89
all 10819
imp 10820 89
= 10817 5
imp 10822 89
all 10823
imp 10824 89
imp 3842 10825
imp 10821 10826
+ 6178 1
= 10828 17
imp 10829 89
all 10830
imp 10831 89
= 10828 5
imp 10833 89
all 10834
imp 10835 89
imp 108 10836
imp 10832 10837
all 10838
spec 125 8606 1238
spec 10839 6 10840
spec 10827 8638 10841
= 8606 6
imp 8610 10825
spec 110 8606 1238
spec 10844 6 10845
subst 10444 6 1279 8627 10446
subst 8610 1279 6 10847 8607
mp 10843 10846 10848
mp 10816 10842 10849
= 7 8606
imp 10851 89
all 10852
imp 10853 89
= 665 168
imp 10855 89
all 10856
imp 10857 89
imp 186 3842
imp 10858 10859
spec 3855 193 3856
spec 10860 8638 10861
mp 173 10862 1238
= 193 8638
imp 8637 186
spec 110 193 1238
spec 10865 8638 10866
subst 8641 8638 216 8640 8654
subst 8637 216 8638 10868 8656
mp 10864 10867 10869
mp 10854 10863 10870
mp 10812 10850 10871
mp 10799 10808 10872
intro 10873
gen 10874
gen 10875
mp 253 10794 10876
intro 10877
= 6510 348
imp 10879 89
all 10880
imp 10881 89
* 112 64
= 10883 69
spec 10880 64 1238
* 127 6663
= 10886 1
* 238 5
* 6863 17
= 10889 8004
refl 10888
law 10891
subst 10890 238 17 1238 10892
= 1 10889
spec 7372 1 7373
spec 6898 5 10895
subst 10894 10888 10883 10896 10892
subst 10887 10888 69 10893 10897
mp 10884 10885 10898
intro 10899
mp 10882 1238 10900
intro 10901
gen 10902
mp 241 1238 10903
intro 10904
dne 10905
intro 10906
gen 10907
gen 10908
gen 10909
mp 250 10878 10910
intro 10911
+ 1257 1
= 10913 69
imp 10914 89
all 10915
imp 10916 89
= 216 1257
imp 10918 89
all 10919
imp 10920 89
= 10913 5
imp 10922 89
all 10923
imp 10924 89
imp 10925 229
imp 10921 10926
spec 10550 1257 10551
spec 10927 59 10928
= 51 1257
= 51 1
imp 10931 229
spec 110 51 1238
spec 10932 1257 10933
= 1 1257
refl 1257
law 10936
subst 10935 1257 51 1411 10937
mp 10930 10934 10938
mp 10921 10929 10939
= 10913 148
imp 10941 89
all 10942
imp 10943 89
imp 229 10944
imp 493 10945
= 5534 6863
imp 10947 89
all 10948
imp 10949 89
imp 108 10950
imp 359 10951
all 10952
spec 5549 5 5550
spec 10953 51 10954
spec 10946 1 10955
mp 225 10956 1238
mp 229 10957 1238
mp 10917 10940 10958
intro 10959
intro 10960
gen 10961
gen 10962
mp 237 10912 10963
intro 10964
imp 97 220
spec 175 0 1238
spec 10966 1 10967
mp 97 10968 7645
gen 10969
mp 221 10965 10970
intro 10971
spec 3855 1 3856
spec 7639 5 10973
spec 4256 1 4257
mp 108 10975 1238
mp 187 10976 1238
mp 186 10974 10977
mp 204 10978 1238
mp 3833 3834 10979
intro 10980
dne 10981
intro 10982
intro 10983
gen 10984
gen 10985
mp 215 10972 10986
intro 10987
mp 192 10170 1238
= 562 112
imp 10990 89
all 10991
imp 10992 89
spec 10991 1 1238
+ 561 5
= 10995 1
= 1 133
refl 135
law 10998
subst 10997 135 17 1238 10999
subst 5821 17 135 11000 5828
= 10995 128
+ 51 3544
+ 112 193
+ 127 6
= 1 11005
= 11005 1
+ 112 216
+ 127 1279
= 11009 1
+ 51 113
+ 51 3333
= 11012 216
spec 6403 1 6404
refl 11011
law 11015
subst 11013 113 3544 11014 11016
+ 127 216
+ 51 128
= 11018 11019
spec 6415 51 6416
spec 11020 1 11021
subst 11010 11011 11003 11017 11022
= 11005 128
refl 11004
law 11025
subst 11024 193 216 8656 11026
subst 11007 11008 11003 11023 11027
subst 11006 11004 11003 11028 11026
+ 2102 1
+ 6153 5
= 11031 1
+ 6153 1
= 11033 11019
spec 1283 112 1284
spec 11034 1 11035
subst 11032 11011 11003 11017 11036
= 10995 13
refl 665
law 11039
subst 11038 283 2102 7033 11040
subst 10996 11030 11003 11037 11041
subst 10996 11003 11004 11029 11042
subst 11002 193 5 9409 11043
subst 10996 135 17 11001 11044
mp 7634 10994 11045
intro 11046
mp 10993 1238 11047
intro 11048
gen 11049
mp 196 10989 11050
intro 11051
dne 11052
mp 7637 1238 11053
intro 11054
= 112 1
= 112 113
= 1 7019
refl 8613
law 11059
subst 11058 8613 17 9026 11060
subst 11057 0 1 10177 11061
subst 11056 25 5 1238 11062
mp 37 1238 11063
intro 11064
dne 11065
mp 7637 1238 11066
intro 11067
mp 192 11055 11068
intro 11069
dne 11070
mp 7637 1238 11071
intro 11072
gen 11073
mp 107 1238 11074
intro 11075
dne 11076
intro 11077
intro 11078
gen 11079
gen 11080
mp 211 10988 11081
intro 11082
imp 186 89
= 8 168
imp 11085 89
all 11086
imp 11087 89
imp 11084 11088
all 11089
imp 206 11090
all 11091
imp 97 89
imp 11093 10516
all 11094
ind 206
mp 97 1238 7645
intro 11097
dne 11098
intro 11099
gen 11100
mp 11095 11096 11101
= 25 283
imp 11103 89
all 11104
imp 11105 89
spec 175 1 1238
spec 174 17 11107
imp 10577 363
spec 11109 1 1238
= 562 6
imp 11111 89
all 11112
imp 11113 89
imp 635 11114
spec 175 17 1238
spec 11115 1 11116
mp 121 11117 1238
subst 3852 193 5 9409 11118
mp 7637 1238 11119
intro 11120
mp 272 11110 11121
mp 264 11108 11122
subst 10573 193 5 9409 11123
mp 11106 1238 11124
intro 11125
gen 11126
mp 196 10989 11127
intro 11128
dne 11129
mp 11088 1238 11130
intro 11131
spec 97 6 1238
subst 10499 0 1 10177 11133
mp 11088 1238 11134
intro 11135
mp 192 11132 11136
intro 11137
dne 11138
intro 11139
gen 11140
intro 11141
gen 11142
mp 11092 11102 11143
mp 207 11083 11144
intro 11145
= 193 0
imp 11147 89
= 6 193
imp 11149 89
all 11150
imp 11151 89
imp 11148 11152
imp 198 11153
all 11154
= 0 0
imp 11156 89
= 0 193
imp 11158 89
all 11159
imp 11160 89
imp 11157 11161
ind 198
refl 0
law 11164
mp 11156 1238 11165
intro 11166
dne 11167
intro 11168
mp 11162 11163 11169
= 193 193
spec 11150 1 1238
refl 193
law 11173
mp 11171 11172 11174
intro 11175
intro 11176
intro 11177
gen 11178
mp 11155 11170 11179
mp 199 11146 11180
intro 11181
mp 186 10974 1238
spec 110 1 1238
spec 109 5 11184
subst 4287 5 1 1238 4289
mp 1017 11185 11186
mp 204 11183 11187
mp 3833 3834 11188
intro 11189
intro 11190
gen 11191
gen 11192
mp 190 11182 11193
intro 11194
nz 1
law 11196
+ 5 193
= 11198 8611
+ 1 6
= 11200 1905
= 6 0
imp 11201 11202
+ 1 168
= 11204 13
= 168 5
imp 11205 11206
all 11207
spec 46 193 1238
spec 11208 0 11209
spec 11203 5 11210
+ 17 6
= 11212 1
= 1 8613
refl 8611
law 11215
subst 11214 8611 5 8617 11216
subst 8589 5 8611 11217 1238
+ 17 1279
= 11219 1
+ 17 216
= 11221 8599
spec 6256 51 6257
spec 11222 1 11223
subst 11220 1281 8586 8597 11224
= 11212 25
refl 11198
law 11227
subst 11226 193 216 8656 11228
subst 11213 7493 8586 11225 11229
subst 11213 8586 7 8632 11230
subst 11213 7 8611 11218 11231
mp 11199 11211 11232
mp 11147 11197 11233
mp 89 1238 11234
intro 11235
gen 11236
mp 179 1238 11237
intro 11238
dne 11239
intro 11240
gen 11241
mp 182 11195 11242
intro 11243
spec 10856 1 1238
+ 283 5
= 11246 193
= 1 135
refl 25
law 11249
subst 11248 25 5 1238 11250
subst 4287 5 25 11251 4289
= 11246 1
+ 51 42
s 25
s 135
= 1 11256
= 11256 1
+ 42 51
+ 5 112
+ 11260 51
= 11261 1
+ 1 8590
spec 7494 17 7496
+ 1 8608
+ 5 7015
= 11266 8
refl 11265
law 11268
subst 11267 8608 8590 9021 11269
+ 11260 1
= 11271 6254
spec 22 17 5953
spec 11272 51 11273
subst 11262 11265 11263 11270 11274
subst 11262 11263 11254 11264 11275
s 42
= 1 11261
+ 42 0
s 11279
+ 11260 0
s 11281
= 11282 193
add0 42
law 11284
refl 11280
law 11286
subst 11283 11279 42 11285 11287
addS 42 0
law 11289
subst 11262 11280 11277 11288 11290
refl 11259
law 11292
subst 11278 11259 11277 11291 11293
= 11256 193
spec 3545 1 3546
refl 11255
law 11297
subst 11295 25 42 11296 11298
subst 11258 11277 11259 11294 11299
subst 11258 11259 11254 11276 11300
subst 11257 11255 11254 11301 11298
+ 2102 5
= 11303 1
+ 51 135
= 11305 216
refl 8599
law 11307
subst 11306 25 42 11296 11308
= 11030 11011
spec 1283 17 1284
spec 11310 1 11311
subst 11304 8599 11254 11309 11312
= 11246 13
refl 169
law 11315
subst 11314 168 8590 9036 11316
subst 11253 8598 11254 11313 11317
subst 11253 11254 11255 11302 11318
subst 11247 25 5 11252 11319
mp 170 11245 11320
intro 11321
mp 10858 1238 11322
intro 11323
gen 11324
mp 107 1238 11325
intro 11326
dne 11327
intro 11328
gen 11329
gen 11330
mp 176 11244 11331
intro 11332
spec 130 1 1238
+ 113 5
= 11335 18
= 6731 113
= 3333 112
imp 11337 11338
= 3146 8
= 3145 5
imp 11340 11341
all 11342
spec 40 113 1238
spec 11343 17 11344
spec 11339 5 11345
+ 3333 17
= 11347 1
+ 1 11260
+ 133 5
= 1 11350
= 11350 1
+ 17 127
+ 11353 5
= 11354 1
+ 5 3544
spec 32 112 6272
+ 17 3333
= 11358 25
refl 6254
law 11360
subst 11359 113 3544 11014 11361
+ 11353 1
+ 17 128
= 11363 11364
spec 5910 112 5911
spec 11365 1 11366
subst 11355 6254 11356 11362 11367
subst 11355 11356 11349 11357 11368
= 11350 13
spec 6403 5 6404
refl 159
law 11372
subst 11370 135 11260 11371 11373
subst 11352 11271 11349 11369 11374
subst 11351 159 11349 11375 11373
+ 3544 5
+ 5 127
+ 11378 17
= 11379 1
+ 1 135
+ 5 133
= 11382 8
refl 11381
law 11384
subst 11383 135 11260 11371 11385
+ 11378 1
= 11387 6424
spec 22 112 5953
spec 11388 5 11389
subst 11380 11381 11349 11386 11390
= 11347 42
refl 11335
law 11393
subst 11392 113 3544 11014 11394
subst 11348 11377 11349 11391 11395
subst 11348 11349 159 11376 11396
subst 11348 159 18 1238 11397
mp 11336 11346 11398
mp 114 11334 11399
intro 11400
mp 132 1238 11401
intro 11402
gen 11403
mp 162 1238 11404
intro 11405
dne 11406
intro 11407
gen 11408
gen 11409
gen 11410
mp 167 11333 11411
intro 11412
* 364 112
+ 11414 1
= 11415 146
imp 11416 89
all 11417
imp 11418 89
* 512 127
+ 11420 1
= 11421 11414
imp 11422 89
all 11423
imp 11424 89
+ 6639 6510
+ 11414 11426
= 11427 146
spec 11423 11426 1238
+ 6664 64
+ 11420 11430
= 11431 7156
= 1 5790
refl 475
law 11434
subst 11433 475 127 1238 11435
subst 4709 127 475 11436 4711
* 5790 5
+ 6664 11438
+ 11420 11439
* 5790 1
= 11440 11441
= 1 3333
refl 113
law 11444
subst 11443 113 17 1238 11445
subst 5821 17 113 11446 5828
= 11440 1
+ 6639 6779
+ 5834 11449
+ 64 11450
* 475 113
* 5790 3333
= 1 11453
= 11453 1
+ 5 364
* 11456 3544
+ 17 512
* 11458 11378
= 11459 1
+ 64 6639
+ 5834 6779
+ 11461 11462
+ 6663 6664
* 127 512
+ 5853 11465
+ 11464 11466
= 11467 1
+ 6639 11462
+ 64 11469
+ 6664 11466
+ 6663 11471
= 11472 6682
+ 6664 5880
+ 5853 8036
= 11474 11475
spec 9080 5834 9081
spec 11476 6779 11477
refl 11470
law 11479
subst 11473 11469 11450 11478 11480
+ 11464 1
+ 6663 8036
= 11482 11483
spec 6799 6639 6800
spec 11484 11462 11485
subst 11468 11470 11451 11481 11486
* 5 3544
* 364 3544
+ 11488 11489
* 17 11378
* 512 11378
+ 11491 11492
= 11493 1
+ 11461 11489
+ 11464 11492
= 11496 11482
= 11492 1
+ 6168 11414
+ 6483 11420
= 11500 1
+ 5834 11414
+ 5853 11420
= 11503 5880
spec 6490 112 6491
refl 11502
law 11506
subst 11504 11414 6779 11505 11507
+ 1 11420
= 11500 11509
refl 11499
law 11511
subst 11510 6168 5834 6492 11512
subst 11501 11502 11462 11508 11513
* 512 8
+ 6483 6489
= 11515 11516
* 519 8
* 519 5
+ 11519 9224
= 11518 11520
all 11521
spec 74 364 1238
spec 11522 1 11523
spec 11517 112 11524
subst 11498 11499 11462 11514 11525
refl 11495
law 11527
subst 11497 11489 11462 11526 11528
+ 1 11492
= 11493 11530
= 11491 1
+ 59 6639
+ 69 6664
= 11534 8900
refl 11533
law 11536
subst 11535 59 64 8092 11537
spec 6021 1 6022
spec 72 112 11539
subst 11532 11533 11461 11538 11540
refl 11490
law 11542
subst 11531 11488 11461 11541 11543
subst 11494 11495 11463 11529 11544
* 11458 1
+ 70 6489
= 11546 11547
* 135 1
+ 238 59
= 11549 11550
all 11551
spec 80 5 1238
spec 11552 364 11553
spec 11548 3544 11554
subst 11460 11490 11463 11545 11555
subst 11460 11463 11451 11487 11556
* 11456 113
* 11458 3333
= 11559 11546
refl 11558
law 11561
subst 11560 113 3544 11014 11562
* 1 3333
= 11453 11564
spec 6115 5 6116
refl 11452
law 11567
subst 11565 475 11456 11566 11568
subst 11455 11558 11457 11563 11569
subst 11455 11457 11451 11557 11570
subst 11454 11452 11451 11571 11568
+ 5834 6639
+ 64 11573
+ 6779 11574
+ 5853 6664
+ 6663 11576
+ 11465 11577
= 11578 1
+ 6779 11573
+ 64 11580
+ 11465 11576
+ 6663 11582
= 11583 6682
= 11582 1
+ 6779 6639
+ 5834 11586
+ 11465 6664
+ 5853 11588
= 11589 5880
+ 11465 1
+ 1 11465
= 11591 11592
spec 15 6779 1238
spec 11593 6639 11594
refl 11587
law 11596
subst 11590 11586 11449 11595 11597
+ 11465 5880
+ 5853 11591
= 11599 11600
* 364 519
+ 11602 8
+ 11602 1
+ 5 11604
= 11603 11605
all 11606
spec 34 6779 1238
spec 11607 5834 11608
spec 11601 6639 11609
subst 11585 11587 11450 11598 11610
refl 11581
law 11612
subst 11584 11580 11450 11611 11613
+ 11465 6682
+ 6663 11591
= 11615 11616
spec 11607 64 11608
spec 11617 11573 11618
subst 11579 11581 11451 11614 11619
* 475 1
+ 6639 11621
+ 6779 11622
+ 11465 11439
= 11624 11591
= 11439 1
+ 64 5834
+ 6639 11627
+ 6663 5853
+ 6664 11629
= 11630 1
+ 6639 5834
+ 64 11632
+ 6664 5853
+ 6663 11634
= 11635 6682
spec 8901 5834 8902
refl 11633
law 11638
subst 11636 11632 11573 11637 11639
+ 6664 6682
= 11641 11483
spec 9080 64 9081
spec 11642 5834 11643
subst 11631 11633 11574 11640 11644
= 11439 8036
= 11438 1
* 11456 1
* 11458 5
= 11649 1
+ 59 6168
+ 69 6483
= 11652 1
+ 64 6168
+ 6663 6483
= 11655 6682
refl 11654
law 11657
subst 11656 6168 5834 6492 11658
= 11652 6496
refl 11651
law 11661
subst 11660 59 64 8092 11662
subst 11653 11654 11627 11659 11663
spec 11548 1 11554
subst 11650 11651 11627 11664 11665
= 11438 64
refl 11621
law 11668
subst 11667 475 11456 11566 11669
subst 11647 11648 11627 11666 11670
refl 11622
law 11672
subst 11646 11621 11627 11671 11673
subst 11626 11628 11574 11645 11674
refl 11623
law 11676
subst 11625 11622 11574 11675 11677
+ 1 11439
= 11440 11679
+ 11414 11622
refl 11681
law 11682
subst 11680 11414 6779 11505 11683
subst 11448 11623 11575 11678 11684
subst 11448 11575 11451 11620 11685
subst 11448 11451 11452 11572 11686
subst 11442 113 17 11447 11687
subst 11432 475 127 11437 11688
mp 11428 11429 11689
intro 11690
mp 11425 1238 11691
intro 11692
gen 11693
mp 116 1238 11694
intro 11695
dne 11696
mp 11419 1238 11697
intro 11698
gen 11699
mp 131 1238 11700
intro 11701
dne 11702
intro 11703
intro 11704
gen 11705
gen 11706
gen 11707
gen 11708
mp 158 11413 11709
intro 11710
+ 364 112
+ 11712 1
= 11713 133
imp 11714 89
all 11715
imp 11716 89
+ 512 127
+ 11718 1
= 11719 11712
imp 11720 89
all 11721
imp 11722 89
+ 11712 8
= 11724 133
spec 11721 8 1238
+ 11718 18
= 11727 3544
+ 5790 1
= 11727 11729
= 11727 1
+ 112 364
+ 5 11732
+ 1 11733
+ 475 113
+ 5790 3333
= 1 11736
= 11736 1
+ 11456 3544
+ 11458 11378
= 11740 1
+ 1 11732
+ 5 11742
spec 32 11732 6272
+ 364 3544
+ 5 11745
+ 512 11378
+ 17 11747
= 11748 25
= 11747 1
+ 1 11712
+ 5 11718
= 11752 8
spec 6115 112 6116
refl 11751
law 11755
subst 11753 11712 11732 11754 11756
+ 512 8
+ 5 3240
= 11758 11759
+ 519 8
+ 5 3255
= 11761 11762
all 11763
spec 34 364 1238
spec 11764 1 11765
spec 11760 112 11766
subst 11750 11751 11742 11757 11767
refl 11746
law 11769
subst 11749 11745 11742 11768 11770
+ 11458 1
+ 17 3240
= 11772 11773
spec 5910 364 5911
spec 11774 3544 11775
subst 11741 11746 11743 11771 11776
subst 11741 11743 11734 11744 11777
+ 11456 113
+ 11458 3333
= 11780 11772
refl 11779
law 11782
subst 11781 113 3544 11014 11783
+ 1 3333
= 11736 11785
refl 11735
law 11787
subst 11786 475 11456 11566 11788
subst 11738 11779 11739 11784 11789
subst 11738 11739 11734 11778 11790
subst 11737 11735 11734 11791 11788
+ 11732 13
+ 127 512
+ 11794 5962
= 11795 1
+ 1 11456
+ 112 11797
+ 5 11458
+ 127 11799
= 11800 1
+ 112 11456
+ 1 11802
+ 127 11458
+ 5 11804
= 11805 8
+ 127 25
= 11807 11364
spec 6415 5 6416
spec 11808 364 11809
refl 11803
law 11811
subst 11806 11802 11733 11810 11812
spec 6425 11456 6426
subst 11801 11803 11734 11813 11814
+ 364 13
+ 112 11816
+ 512 5962
+ 127 11818
= 11819 128
= 11818 1
+ 1 475
+ 5 5790
= 11823 8
refl 11822
law 11825
subst 11824 475 11456 11566 11826
spec 11760 5 11766
subst 11821 11822 11797 11827 11828
refl 11817
law 11830
subst 11820 11816 11797 11829 11831
+ 11794 1
+ 127 3240
= 11833 11834
+ 475 1
= 11836 6412
all 11837
spec 23 112 1238
spec 11838 364 11839
spec 11835 13 11840
subst 11796 11817 11798 11832 11841
subst 11796 11798 11734 11815 11842
+ 11732 8
+ 11794 18
= 11845 11833
refl 11844
law 11847
subst 11846 8 13 6214 11848
+ 1 18
= 11727 11850
refl 11724
law 11852
subst 11851 11712 11732 11754 11853
subst 11731 11844 11793 11849 11854
subst 11731 11793 11734 11843 11855
subst 11731 11734 11735 11792 11856
subst 11730 113 17 11447 11857
subst 11728 475 127 11437 11858
mp 11725 11726 11859
intro 11860
mp 11723 1238 11861
intro 11862
gen 11863
mp 116 1238 11864
intro 11865
dne 11866
mp 11717 1238 11867
intro 11868
gen 11869
mp 131 1238 11870
intro 11871
dne 11872
intro 11873
intro 11874
gen 11875
gen 11876
gen 11877
gen 11878
mp 145 11711 11879
intro 11880
= 6423 17
spec 10770 8 1238
+ 364 18
= 11884 1
= 11884 13
= 1 3145
subst 11887 3333 112 1238 3340
refl 112
law 11889
subst 7836 112 3333 11888 11890
+ 1 11378
+ 3145 5
= 1 11893
= 11893 1
+ 3541 5
= 11896 1
+ 5 4743
spec 32 127 6272
+ 17 475
= 11900 25
spec 6179 1 6180
refl 6424
law 11903
subst 11901 128 4743 11902 11904
+ 3541 1
+ 17 769
= 11906 11907
spec 5910 127 5911
spec 11908 1 11909
subst 11897 6424 11898 11905 11910
subst 11897 11898 11892 11899 11911
= 11893 13
spec 6179 5 6180
refl 6731
law 11915
subst 11913 3333 11378 11914 11916
subst 11895 11387 11892 11912 11917
subst 11894 6731 11892 11918 11916
+ 127 13
+ 364 5962
= 11921 1
+ 5 3145
= 11923 8
refl 11785
law 11925
subst 11924 3333 11378 11914 11926
all 11760
spec 34 127 1238
spec 11928 1 11929
spec 6414 5 11930
subst 11922 11785 11892 11927 11931
= 11884 769
refl 6423
law 11934
subst 11933 8 13 6214 11935
subst 11885 11920 11892 11932 11936
subst 11885 11892 6731 11919 11937
subst 11886 3333 112 11891 11938
subst 11885 113 17 11447 11939
mp 11882 11883 11940
intro 11941
mp 10772 1238 11942
intro 11943
gen 11944
mp 116 1238 11945
intro 11946
dne 11947
mp 5463 1238 11948
intro 11949
gen 11950
mp 116 1238 11951
intro 11952
dne 11953
intro 11954
intro 11955
gen 11956
gen 11957
gen 11958
mp 126 11881 11959
intro 11960
= 8611 1
spec 106 0 1238
= 8613 1
subst 11964 5 1 1238 8617
mp 11962 11963 11965
intro 11966
intro 11967
gen 11968
gen 11969
mp 111 11961 11970
intro 11971
= 8638 193
spec 100 51 1238
= 1 6
subst 11975 193 216 8656 11174
subst 8642 216 193 11976 8640
mp 11973 11974 11977
intro 11978
gen 11979
mp 103 11972 11980
intro 11981
spec 95 1 1238
spec 3 1 1238
mp 3 11983 11984
intro 11985
gen 11986
mp 98 11982 11987
intro 11988
= 1905 1
spec 90 0 1238
mp 11990 11991 8646
intro 11992
gen 11993
mp 93 11989 11994
intro 11995
* 69 193
* 5 193
* 17 11998
= 11997 11999
imp 84 12000
all 12001
* 59 0
* 1 0
* 5 12004
= 12003 12005
ind 84
* 69 0
= 12008 1
* 5 0
* 17 0
= 12011 70
= 1 12010
mul0 1
law 12014
refl 12004
law 12016
subst 12013 12004 0 12015 12017
refl 12010
law 12019
subst 12012 0 12004 12018 12020
= 1 12011
mul0 5
law 12023
subst 12022 12010 0 12024 12020
subst 10171 12010 12005 12021 12025
mul0 59
law 12027
subst 12009 0 12005 12026 12028
mp 12006 12007 12029
* 348 6
= 12031 1
+ 82 69
* 348 5
+ 12034 348
= 12035 1
+ 83 69
+ 9331 348
= 12038 1
+ 59 5
* 17 12040
+ 69 17
* 112 12042
= 12043 238
* 17 6
= 1 12045
mulS 5 1
law 12047
refl 11998
law 12049
subst 12046 11998 12040 12048 12050
refl 12041
law 12052
subst 12044 12040 11998 12051 12053
= 1 12043
+ 69 1
* 112 12056
+ 9331 238
= 12057 12058
spec 6866 59 6867
spec 12059 5 12060
subst 12055 12041 12037 12061 12053
subst 12039 12041 11999 12054 12062
= 12035 8391
refl 12033
law 12065
subst 12064 82 83 1238 12066
subst 12036 12037 11999 12063 12067
mulS 69 1
law 12069
subst 12032 12033 11999 12068 12070
intro 12071
gen 12072
mp 12002 12030 12073
gen 12074
gen 12075
mp 87 11996 12076
intro 12077
+ 112 17
* 12079 5
= 12080 1
* 1 18
* 5 12079
= 12083 1
+ 8004 64
+ 6639 6663
= 12086 1
+ 70 64
+ 148 6663
+ 148 1
= 12089 12090
spec 66 1 1238
spec 65 5 12092
refl 12088
law 12094
subst 12091 64 59 12093 12095
+ 1 6663
= 12086 12097
spec 65 17 12092
refl 12085
law 12100
subst 12098 8004 70 12099 12101
subst 12087 12088 77 12096 12102
* 5 113
+ 6639 59
= 12104 12105
spec 73 17 6058
spec 12106 5 12107
subst 12084 12085 77 12103 12108
* 12079 1
* 1 12079
= 12110 12111
spec 66 18 1238
spec 12112 1 12113
subst 12081 12082 77 12109 12114
gen 12115
gen 12116
gen 12117
mp 81 12078 12118
intro 12119
* 17 11198
* 17 193
+ 69 12122
= 12121 12123
imp 72 12124
all 12125
* 5 1905
+ 59 12010
= 12127 12128
ind 72
* 17 8611
= 12131 1
= 69 1
+ 59 0
+ 69 0
= 12135 12056
refl 12134
law 12137
subst 12136 0 12010 12025 12138
= 1 12135
add0 59
law 12141
subst 12140 12134 59 12142 12138
subst 12133 12134 12128 12139 12143
= 12131 70
refl 12127
law 12146
subst 12145 1905 1 8646 12147
subst 12132 59 12128 12144 12148
mp 12129 12130 12149
* 112 11212
= 12151 1
* 17 9
s 18
* 112 12154
= 12155 1
+ 68 17
* 112 18
+ 12158 112
= 12159 1
+ 71 17
+ 348 148
+ 12162 112
= 12163 1
+ 70 17
+ 69 12165
+ 148 112
+ 348 12167
+ 348 1
= 12168 12169
* 112 6
= 1 12171
mulS 17 1
law 12173
refl 12122
law 12175
subst 12172 12122 12165 12174 12176
refl 12166
law 12178
subst 12170 12165 12122 12177 12179
+ 12162 1
+ 348 12090
= 12181 12182
+ 6634 5
+ 12184 1
+ 6634 8
= 12185 12186
all 12187
spec 23 69 1238
spec 12188 70 12189
spec 12183 17 12190
subst 12164 12166 12123 12180 12191
= 12159 3544
refl 12157
law 12194
subst 12193 68 71 1238 12195
subst 12160 12161 12123 12192 12196
mulS 17 8
law 12198
subst 12156 12157 12123 12197 12199
= 12151 238
addS 5 1
law 12202
refl 12121
law 12204
subst 12201 11198 9 12203 12205
subst 12152 12153 12123 12200 12206
intro 12207
gen 12208
mp 12126 12150 12209
gen 12210
gen 12211
mp 75 12120 12212
intro 12213
= 11998 10197
imp 65 12215
all 12216
= 12004 48
ind 65
= 12010 1
* 0 5
= 1 12221
spec 49 1 1238
refl 48
law 12224
subst 12222 48 0 12223 12225
subst 12220 0 48 12226 12015
mp 12218 12219 12227
= 12045 1
= 12042 1
+ 64 5
* 6 17
= 1 12232
spec 62 1 1238
spec 61 5 12234
refl 10197
law 12236
subst 12233 10197 12231 12235 12237
= 12042 42
refl 12040
law 12240
subst 12239 59 64 1238 12241
subst 12230 12231 10197 12238 12242
subst 12229 12040 10197 12243 12048
intro 12244
gen 12245
mp 12217 12228 12246
gen 12247
mp 67 12214 12248
intro 12249
* 6 193
+ 11998 193
= 12251 12252
imp 61 12253
all 12254
+ 12004 0
= 10321 12256
ind 61
= 10325 1
+ 12010 0
= 1 12260
add0 12004
law 12262
refl 12256
law 12264
subst 12261 12256 12004 12263 12265
subst 10171 12004 12256 12266 12018
subst 12259 0 12256 12267 10329
mp 12257 12258 12268
* 168 6
= 12270 1
+ 8865 168
= 12272 1
+ 60 6
+ 69 5
+ 12275 168
= 12276 1
+ 60 5
s 12278
+ 12275 17
s 12280
= 12281 1
+ 12040 1
s 12283
+ 12042 5
s 12285
= 12286 1
+ 12040 193
+ 12042 6
= 12289 11200
refl 12288
law 12291
subst 12290 12040 11998 12051 12292
= 1 12289
addS 12040 1
law 12295
subst 12294 12288 12284 12296 12292
subst 12287 12288 12252 12293 12297
= 12281 193
+ 12275 1
+ 12056 5
= 12300 12301
+ 445 1
+ 12169 5
= 12303 12304
all 12305
spec 29 59 1238
spec 12306 1 12307
spec 12302 5 12308
refl 12279
law 12310
subst 12299 12278 12283 12309 12311
subst 12282 12284 12252 12298 12312
addS 60 5
law 12314
subst 12277 12279 12252 12313 12315
= 12272 11204
subst 12317 58 60 1238 10453
subst 12273 12274 12252 12316 12318
mulS 6 1
law 12320
subst 12271 10451 12252 12319 12321
intro 12322
gen 12323
mp 12255 12269 12324
gen 12325
mp 63 12250 12326
intro 12327
* 51 193
= 12329 193
imp 56 12330
all 12331
* 51 0
= 12333 0
ind 56
mul0 51
law 12336
mp 12334 12335 12337
* 51 6
= 12339 1
+ 55 51
+ 1460 51
= 12342 1
+ 55 0
s 12344
+ 1460 0
s 12346
= 12347 1
s 55
s 1460
= 12350 193
refl 12349
law 12352
subst 12351 55 1 1238 12353
= 12347 193
add0 55
law 12356
refl 12345
law 12358
subst 12355 12344 55 12357 12359
subst 12348 12349 193 12354 12360
addS 55 0
law 12362
subst 12343 12345 193 12361 12363
mulS 51 1
law 12365
subst 12340 12341 193 12364 12366
intro 12367
gen 12368
mp 12332 12338 12369
mp 57 12328 12370
intro 12371
= 6004 1
+ 12004 1
+ 12010 5
= 12375 1
= 12375 13
refl 12374
law 12378
subst 12377 12004 0 12015 12379
subst 12376 2 1 11984 12380
mulS 1 0
law 12382
subst 12373 12374 1 12381 12383
gen 12384
mp 54 12372 12385
intro 12386
* 0 193
= 12388 0
imp 49 12389
all 12390
* 0 0
= 12392 0
ind 49
mul0 0
law 12395
mp 12393 12394 12396
* 0 6
= 12398 1
+ 48 0
+ 12221 0
= 12401 1
add0 48
law 12403
subst 12402 48 0 1238 12404
mulS 0 1
law 12406
subst 12399 12400 0 12405 12407
intro 12408
gen 12409
mp 12391 12397 12410
mp 50 12387 12411
intro 12412
= 113 25
imp 12414 4740
= 128 8
= 127 5
imp 12416 12417
all 12418
spec 40 17 1238
spec 12419 5 12420
spec 12415 1 12421
= 135 1
= 11260 1
spec 14 5 8639
subst 12424 13 8 12425 1238
subst 12423 42 8 12426 11296
mp 36 12422 12427
intro 12428
gen 12429
gen 12430
gen 12431
mp 47 12413 12432
intro 12433
+ 17 193
= 12435 11198
imp 12436 37
imp 38 12437
all 12438
= 8611 1905
imp 12440 104
ind 38
subst 11964 1905 1 8646 1238
subst 4253 8611 1 12443 11217
intro 12444
mp 12441 12442 12445
= 11255 9
inj 25 8
law 12448
+ 112 6
= 12450 1
subst 12451 11198 9 12203 1238
= 1 12450
addS 17 1
law 12454
refl 12435
law 12456
subst 12453 12435 11255 12455 12457
subst 11258 12435 9 12452 12458
mp 12447 12449 12459
mp 36 1238 12460
intro 12461
intro 12462
gen 12463
mp 12439 12446 12464
gen 12465
gen 12466
mp 41 12434 12467
intro 12468
+ 112 18
= 12470 1
+ 12079 5
= 12472 1
+ 5962 1
+ 17 112
+ 12475 1
= 12476 6709
spec 5910 17 5911
spec 12477 1 12478
= 12472 13
spec 3545 5 3546
refl 19
law 12482
subst 12480 18 5962 12481 12483
subst 12473 12474 31 12479 12484
= 1 12472
+ 12079 1
= 12487 6708
spec 6733 5 6734
spec 12488 1 12489
subst 12486 19 20 12490 12483
subst 12471 19 31 12485 12491
gen 12492
gen 12493
gen 12494
mp 35 12469 12495
intro 12496
+ 17 13
+ 135 17
= 1 12499
spec 6733 1 6734
spec 5909 5 12501
refl 26
law 12503
subst 12500 26 12498 12502 12504
= 12470 113
refl 20
law 12507
subst 12506 8 13 6214 12508
subst 12471 12498 26 12505 12509
subst 12473 20 26 12510 12490
gen 12511
gen 12512
gen 12513
mp 30 12497 12514
intro 12515
+ 18 193
+ 17 11198
= 12517 12518
imp 21 12519
all 12520
+ 8 0
+ 5 1905
= 12522 12523
ind 21
+ 18 0
= 12526 1
= 18 25
= 1 8611
refl 1905
law 12530
subst 12529 1905 1 8646 12531
refl 8
law 12533
subst 12528 1 1905 12532 12534
add0 8
law 12536
subst 12527 8 12523 12535 12537
mp 12524 12525 12538
+ 12079 6
= 12540 1
s 19
s 12472
= 12543 1
s 20
s 12470
= 12546 1
+ 17 9
+ 112 12154
= 12549 113
= 1 11212
subst 12551 11198 9 12203 11228
refl 12548
law 12553
subst 12550 9 11198 12552 12554
= 1 12549
addS 17 8
law 12557
subst 12556 12548 12545 12558 12554
subst 12547 12548 12518 12555 12559
= 12543 193
refl 12542
law 12562
subst 12561 19 20 1238 12563
subst 12544 12545 12518 12560 12564
addS 18 1
law 12566
subst 12541 12542 12518 12565 12567
intro 12568
gen 12569
mp 12521 12539 12570
gen 12571
gen 12572
mp 24 12516 12573
intro 12574
= 11198 8581
imp 14 12576
all 12577
= 1905 2
ind 14
+ 0 5
= 1 12581
refl 2
law 12583
subst 12582 2 1 11984 12584
subst 11962 1 2 12585 8646
mp 12579 12580 12586
= 12154 1
s 13
= 1 8584
spec 11 1 1238
spec 10 5 12591
subst 12590 8581 12589 12592 8658
= 12154 193
refl 9
law 12595
subst 12594 8 13 1238 12596
subst 12588 12589 8581 12593 12597
subst 11213 9 8581 12598 12203
intro 12599
gen 12600
mp 12578 12587 12601
gen 12602
mp 16 12575 12603
intro 12604
+ 6 193
s 11198
= 12606 12607
imp 10 12608
all 12609
+ 193 0
= 12611 8643
ind 10
+ 6 0
= 12614 1
subst 11149 1 1905 12532 11174
add0 193
law 12617
subst 12615 193 8643 12616 12618
mp 12612 12613 12619
+ 168 6
= 12621 1
s 7
s 8587
= 12624 1
s 9
s 12154
= 12627 193
refl 12626
law 12629
subst 12628 9 11198 12552 12630
= 12624 193
refl 12623
law 12633
subst 12632 7 9 1238 12634
subst 12625 12626 12607 12631 12635
addS 6 1
law 12637
subst 12622 12623 12607 12636 12638
intro 12639
gen 12640
mp 12610 12620 12641
gen 12642
mp 12 12605 12643
intro 12644
+ 0 193
= 12646 193
imp 3 12647
all 12648
ind 3
mp 2605 12650 2639
+ 0 6
= 12652 1
s 2
s 12581
= 12655 193
refl 12654
law 12657
subst 12656 2 1 1238 12658
addS 0 1
law 12660
subst 12653 12654 193 12659 12661
intro 12662
gen 12663
mp 12649 12651 12664
mp 4 12645 12665"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n12 : Nat, ((n9 = ((n12 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, (((n12 + n17) = n8) → False)) → False) → (((n12 + n13) = n8) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n10))) → False)) → False) → (((∀ n17 : Nat, ((n9 = ((n17 * (Nat.succ ((Nat.succ n12) * n10))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 + (n14 * n15))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n10))) → False)) → False) → (((∀ n17 : Nat, ((n9 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n10))) + (n16 + (n14 * n15)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n10))) → False)) → False) → (((∀ n12 : Nat, ((n9 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n10))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n11)) → False)) → False) → False)) → False))))))))) → (((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n8 + n13) = n3) → False)) → False) → (((n8 + n9) = n3) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 + (n10 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (n12 + (n10 * n11)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n7)) → False)) → False) → False)) → False) → (n7 = n6))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((n5 + n10) = 0) → False)) → False) → (((n5 + n6) = 0) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n4)) → False)) → False) → False)) → False) → (n4 = (Nat.succ 0))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((n5 + n10) = (Nat.succ 0)) → False)) → False) → (((n5 + n6) = (Nat.succ 0)) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n4)) → False)) → False) → False)) → False) → (n4 = (Nat.succ (Nat.succ 0))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((n5 + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n5 + n6) = (Nat.succ (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) + n4)) → False)) → False) → False)) → False) → (n4 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (n2 = (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n12 : Nat, (n9 = ((n12 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, ((n12 + n17) = n8)) → (((n12 + n13) = n8) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n10)))) ∧ (∃ n17 : Nat, (n9 = ((n17 * (Nat.succ ((Nat.succ n12) * n10))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 + (n14 * n15))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n10)))) ∧ (∃ n17 : Nat, (n9 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n10))) + (n16 + (n14 * n15)))))))))))))))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n10)))) ∧ (∃ n12 : Nat, (n9 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n10))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n11)))))))))))) → ((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n8 + n13) = n3)) → (((n8 + n9) = n3) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 + (n10 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (n12 + (n10 * n11)))))))))))))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n7)))) → (n7 = n6))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, ((n5 + n10) = 0)) → (((n5 + n6) = 0) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n4)))) → (n4 = (Nat.succ 0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, ((n5 + n10) = (Nat.succ 0))) → (((n5 + n6) = (Nat.succ 0)) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n4)))) → (n4 = (Nat.succ (Nat.succ 0))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + (Nat.succ (Nat.succ 0)))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, ((n5 + n10) = (Nat.succ (Nat.succ 0)))) → (((n5 + n6) = (Nat.succ (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) + n4)))) → (n4 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))) :=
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
