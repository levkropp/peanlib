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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n3
v n2
+ 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
= 3 4
imp 12 8
all 13
imp 14 8
imp 15 8
+ 4 2
= 0 17
imp 18 8
imp 15 19
imp 20 8
imp 21 8
all 22
imp 23 8
imp 16 24
imp 11 25
all 26
all 27
all 28"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
= 2 5
bot
imp 37 38
all 39
imp 40 38
all 41
= 5 1
= 25 5
imp 44 38
all 45
imp 46 38
imp 43 47
all 48
all 49
v n3
+ 51 1
= 52 17
imp 53 38
all 54
imp 55 38
= 52 5
imp 57 38
all 58
imp 59 38
imp 47 60
imp 56 61
all 62
all 63
all 64
+ 51 5
+ 66 1
= 67 18
imp 68 38
all 69
imp 70 38
imp 71 56
all 72
all 73
all 74
s 17
+ 76 1
= 77 6
imp 78 38
all 79
imp 80 38
imp 47 81
all 82
all 83
= 1 0
imp 85 38
s 1
= 5 87
imp 88 38
all 89
imp 90 38
imp 86 91
all 92
imp 47 38
= 8 17
imp 95 38
all 96
imp 97 38
imp 94 98
all 99
all 100
imp 43 38
= 77 5
imp 103 38
all 104
imp 105 38
imp 102 106
imp 47 107
all 108
all 109
= 7 17
imp 111 38
all 112
imp 113 38
imp 94 114
all 115
all 116
imp 106 38
imp 118 98
all 119
all 120
s 66
+ 122 1
= 123 18
imp 124 38
all 125
imp 126 38
s 51
+ 128 1
= 129 17
imp 130 38
all 131
imp 132 38
imp 127 133
all 134
all 135
all 136
= 7 51
imp 138 38
all 139
imp 140 38
imp 141 38
hyp
spec 120 1 143
spec 119 17 144
mp 142 145 143
v n4
= 7 147
imp 148 38
all 149
imp 150 38
+ 147 1
= 17 152
imp 153 38
imp 151 154
imp 155 38
imp 156 38
all 157
imp 158 38
= 5 52
imp 160 38
imp 141 161
imp 162 38
spec 157 1 143
+ 5 147
s 165
+ 166 1
+ 51 147
= 167 168
imp 169 38
all 170
imp 171 38
s 18
+ 173 1
+ 147 5
= 174 175
imp 176 38
all 177
imp 178 38
= 77 147
imp 180 38
all 181
imp 182 38
imp 179 183
spec 136 1 143
spec 135 17 185
spec 184 51 186
v n5
+ 17 188
s 189
+ 190 1
= 191 5
imp 192 38
all 193
imp 194 38
+ 51 17
+ 17 51
+ 1 147
= 152 198
spec 15 51 143
spec 199 17 200
+ 188 147
= 7 202
imp 203 38
all 204
imp 205 38
+ 1 51
spec 199 1 200
= 1 175
refl 52
law 210
subst 209 52 5 143 211
subst 206 5 52 212 143
subst 206 52 207 208 213
subst 195 196 197 201 214
mp 172 187 215
mp 141 143 216
mp 160 217 212
intro 218
mp 163 164 219
intro 220
mp 159 143 221
intro 222
gen 223
mp 59 146 224
intro 225
dne 226
intro 227
intro 228
gen 229
gen 230
gen 231
intro 232
+ 128 5
+ 234 1
= 235 18
imp 236 38
all 237
imp 238 38
s 147
+ 240 5
+ 241 1
= 242 66
imp 243 38
all 244
imp 245 38
+ 240 1
= 247 51
imp 248 38
all 249
imp 250 38
imp 246 251
s 188
+ 253 5
+ 254 1
= 255 18
imp 256 38
all 257
imp 258 38
+ 253 1
= 260 17
imp 261 38
all 262
imp 263 38
imp 259 264
all 265
spec 74 76 143
spec 266 5 267
spec 252 1 268
= 235 122
imp 270 38
all 271
imp 272 38
+ 240 17
+ 274 1
+ 147 17
s 276
= 275 277
imp 278 38
all 279
imp 280 38
+ 277 1
= 282 5
imp 283 38
all 284
imp 285 38
= 275 5
imp 287 38
all 288
imp 289 38
imp 286 290
imp 281 291
+ 253 51
+ 293 1
= 294 17
imp 295 38
all 296
imp 297 38
= 294 5
imp 299 38
all 300
imp 301 38
imp 47 302
imp 298 303
all 304
s 25
spec 64 77 143
spec 305 306 307
spec 292 8 308
= 77 306
= 234 1
imp 311 290
spec 49 77 143
spec 312 306 313
s 52
= 129 315
spec 11 17 143
spec 316 1 317
mp 310 314 318
mp 273 309 319
mp 127 320 143
mp 239 269 321
intro 322
gen 323
gen 324
gen 325
mp 137 233 326
intro 327
imp 98 38
spec 116 1 143
spec 115 5 330
mp 329 331 143
mp 106 143 332
intro 333
dne 334
intro 335
gen 336
gen 337
mp 121 328 338
intro 339
= 1 5
imp 341 38
spec 109 1 143
spec 108 5 343
imp 60 38
= 8 51
imp 346 38
all 347
imp 348 38
imp 345 349
spec 100 5 143
spec 350 1 351
mp 94 352 143
mp 98 344 353
= 17 1
imp 355 60
spec 49 5 143
spec 356 1 357
refl 1
law 359
subst 341 1 5 143 360
mp 43 358 361
mp 47 143 362
intro 363
mp 342 354 364
intro 365
gen 366
gen 367
mp 117 340 368
intro 369
spec 92 1 143
mp 86 371 143
spec 249 1 143
= 241 1
= 1 51
= 1 276
refl 66
law 377
subst 376 66 17 143 378
refl 17
law 380
subst 375 17 66 379 381
= 241 152
= 1 17
refl 5
law 385
subst 384 5 87 143 386
s 0
+ 388 207
+ 51 87
+ 147 6
= 1 391
= 391 1
+ 388 1
+ 51 394
+ 388 5
+ 147 396
= 397 1
+ 388 52
+ 388 175
= 400 394
refl 399
law 402
subst 401 52 207 208 403
+ 147 394
+ 388 152
= 405 406
+ 188 8
+ 188 1
+ 5 409
= 408 410
all 411
spec 29 51 143
spec 412 388 413
spec 407 1 414
subst 398 399 389 404 415
= 391 152
= 6 1
+ 1 388
spec 15 1 143
spec 14 388 420
+ 5 388
= 1 422
= 422 1
+ 1 0
s 425
+ 5 0
s 427
= 428 87
add0 1
law 430
refl 426
law 432
subst 429 425 1 431 433
addS 1 0
law 435
subst 424 426 87 434 436
refl 419
law 438
subst 423 419 87 437 439
subst 418 419 394 421 440
refl 390
law 442
subst 417 87 394 441 443
subst 393 395 389 416 444
subst 392 390 389 445 443
+ 388 51
+ 447 1
+ 388 147
+ 449 5
= 450 1
+ 449 1
= 452 406
+ 396 1
+ 388 8
= 454 455
all 456
spec 23 388 143
spec 457 51 458
spec 453 1 459
subst 451 399 389 404 460
= 241 13
= 240 1
+ 51 388
spec 199 388 200
+ 147 388
= 1 466
= 466 1
+ 51 0
s 469
+ 147 0
s 471
= 472 87
add0 51
law 474
refl 470
law 476
subst 473 469 51 475 477
addS 51 0
law 479
subst 468 470 128 478 480
refl 464
law 482
subst 467 464 128 481 483
subst 463 464 447 465 484
refl 129
law 486
subst 462 128 447 485 487
subst 374 448 389 461 488
subst 374 389 390 446 489
subst 383 87 5 387 490
subst 374 66 17 382 491
mp 130 373 492
intro 493
mp 251 143 494
intro 495
gen 496
mp 90 372 497
intro 498
dne 499
mp 133 143 500
intro 501
= 51 1
= 51 52
subst 341 1 0 143 360
= 1 469
+ 17 0
add0 17
law 508
refl 507
law 510
subst 506 507 17 509 511
subst 504 0 1 505 512
subst 503 25 5 143 513
mp 32 143 514
intro 515
dne 516
mp 133 143 517
intro 518
mp 86 502 519
intro 520
dne 521
mp 133 143 522
intro 523
gen 524
mp 46 143 525
intro 526
dne 527
intro 528
intro 529
gen 530
gen 531
mp 110 370 532
intro 533
= 8 76
imp 535 38
all 536
imp 537 38
imp 118 538
all 539
imp 100 540
all 541
imp 41 38
= 8 0
imp 544 38
all 545
imp 546 38
imp 543 547
all 548
ind 100
spec 41 1 143
mp 41 143 551
intro 552
dne 553
intro 554
gen 555
mp 549 550 556
= 25 128
imp 558 38
all 559
imp 560 38
= 8 240
imp 562 38
all 563
imp 564 38
spec 83 1 143
spec 82 17 566
= 152 5
imp 568 38
all 569
imp 570 38
imp 571 38
= 8 147
imp 573 38
all 574
imp 575 38
imp 572 576
spec 577 1 143
= 247 5
imp 579 38
all 580
imp 581 38
= 247 6
imp 583 38
all 584
imp 585 38
imp 571 586
spec 83 17 143
spec 587 1 588
mp 60 589 143
subst 582 87 5 387 590
mp 133 143 591
intro 592
mp 345 578 593
mp 349 567 594
subst 565 87 5 387 595
mp 561 143 596
intro 597
gen 598
mp 90 372 599
intro 600
dne 601
mp 538 143 602
intro 603
= 8 128
imp 605 38
all 606
imp 607 38
spec 41 6 143
subst 608 0 1 505 609
mp 538 143 610
intro 611
mp 86 604 612
intro 613
dne 614
intro 615
gen 616
intro 617
gen 618
mp 542 557 619
mp 101 534 620
intro 621
= 87 0
imp 623 38
= 6 87
imp 625 38
all 626
imp 627 38
imp 624 628
imp 92 629
all 630
= 0 0
imp 632 38
= 0 87
imp 634 38
all 635
imp 636 38
imp 633 637
ind 92
refl 0
law 640
mp 632 143 641
intro 642
dne 643
intro 644
mp 638 639 645
= 87 87
spec 626 1 143
refl 87
law 649
mp 647 648 650
intro 651
intro 652
intro 653
gen 654
mp 631 646 655
mp 93 622 656
intro 657
= 129 76
imp 659 38
all 660
imp 661 38
spec 660 1 143
= 234 87
= 1 66
refl 25
law 666
subst 665 25 5 143 667
subst 384 5 25 668 386
+ 1 17
+ 388 670
= 1 122
= 122 1
+ 670 388
+ 5 51
+ 675 388
= 676 1
+ 388 17
+ 1 678
+ 5 394
= 680 455
spec 29 1 143
spec 28 388 682
spec 681 17 683
+ 17 388
+ 1 685
+ 5 464
= 687 8
= 52 207
spec 15 17 143
spec 689 388 690
refl 686
law 692
subst 688 685 678 691 693
+ 675 1
+ 5 52
= 695 696
spec 23 1 143
spec 22 17 698
spec 697 388 699
subst 677 686 679 694 700
subst 677 679 671 684 701
s 670
= 1 676
+ 670 0
s 705
+ 675 0
s 707
= 708 87
add0 670
law 710
refl 706
law 712
subst 709 705 670 711 713
addS 670 0
law 715
subst 677 706 703 714 716
refl 674
law 718
subst 704 674 703 717 719
= 122 87
spec 689 1 690
refl 306
law 723
subst 721 25 670 722 724
subst 673 703 674 720 725
subst 673 674 671 702 726
subst 672 306 671 727 724
+ 678 1
+ 447 5
= 730 1
+ 388 25
+ 388 66
= 733 394
refl 732
law 735
subst 734 25 670 722 736
= 448 399
spec 457 17 458
spec 738 1 739
subst 731 732 671 737 740
= 234 13
= 128 1
= 1 464
= 464 1
s 507
= 470 87
refl 746
law 748
subst 747 507 17 509 749
addS 17 0
law 751
subst 745 746 76 750 752
refl 685
law 754
subst 744 685 76 753 755
subst 743 685 678 691 756
refl 77
law 758
subst 742 76 678 757 759
subst 311 729 671 741 760
subst 311 671 306 728 761
subst 664 25 5 669 762
mp 78 663 763
intro 764
mp 662 143 765
intro 766
gen 767
mp 46 143 768
intro 769
dne 770
intro 771
gen 772
gen 773
mp 84 658 774
intro 775
= 152 51
imp 777 38
all 778
imp 779 38
spec 778 1 143
+ 52 5
= 782 18
+ 175 1
= 784 52
= 175 51
imp 785 786
+ 188 17
+ 788 1
= 789 8
= 788 5
imp 790 791
all 792
spec 35 52 143
spec 793 17 794
spec 787 5 795
+ 175 17
= 797 1
+ 1 675
+ 276 5
= 1 800
= 800 1
+ 17 147
+ 803 5
= 804 1
+ 5 207
+ 51 8
= 807 696
all 808
spec 29 5 143
spec 809 1 810
spec 27 51 811
+ 17 175
= 813 25
refl 696
law 815
subst 814 52 207 208 816
+ 803 1
+ 17 152
= 818 819
= 67 807
all 821
spec 23 5 143
spec 822 51 823
spec 820 1 824
subst 805 696 806 817 825
subst 805 806 799 812 826
= 800 13
spec 199 5 200
refl 67
law 830
subst 828 66 675 829 831
subst 802 695 799 827 832
subst 801 67 799 833 831
+ 207 5
+ 165 17
= 836 1
+ 1 66
+ 5 276
= 839 8
refl 838
law 841
subst 840 66 675 829 842
+ 165 1
+ 5 152
= 844 845
spec 22 51 698
spec 846 5 847
subst 837 838 799 843 848
= 797 670
refl 782
law 851
subst 850 52 207 208 852
subst 798 835 799 849 853
subst 798 799 67 834 854
subst 798 67 18 143 855
mp 783 796 856
mp 53 781 857
intro 858
mp 780 143 859
intro 860
gen 861
mp 70 143 862
intro 863
dne 864
intro 865
gen 866
gen 867
gen 868
mp 75 776 869
intro 870
= 152 17
imp 872 38
all 873
imp 874 38
= 409 51
imp 876 38
all 877
imp 878 38
+ 147 8
= 880 17
spec 877 8 143
+ 188 18
= 883 1
subst 209 52 17 143 211
subst 375 17 52 885 381
= 883 13
= 1 147
= 1 788
refl 175
law 890
subst 889 175 51 143 891
refl 51
law 893
subst 888 51 175 892 894
+ 1 165
+ 788 5
= 1 897
= 897 1
+ 189 5
= 900 1
+ 5 198
spec 27 147 811
+ 188 5
+ 17 904
= 905 25
+ 1 188
= 409 907
spec 15 147 143
spec 908 1 909
refl 845
law 911
subst 906 152 198 910 912
+ 189 1
+ 17 409
= 914 915
spec 822 147 823
spec 916 1 917
subst 901 845 902 913 918
subst 901 902 896 903 919
= 897 13
spec 908 5 909
refl 784
law 923
subst 921 175 165 922 924
subst 899 844 896 920 925
subst 898 784 896 926 924
+ 147 13
+ 5 17
+ 188 929
= 930 1
+ 1 175
+ 5 788
= 933 8
refl 932
law 935
subst 934 175 165 922 936
v n6
+ 938 8
+ 938 1
+ 5 940
= 939 941
all 942
spec 29 147 143
spec 943 1 944
spec 411 5 945
subst 931 932 896 937 946
= 883 409
= 25 670
spec 15 5 143
spec 949 1 950
refl 880
law 952
subst 948 8 13 951 953
subst 884 928 896 947 954
subst 884 896 784 927 955
subst 887 175 51 895 956
subst 884 52 17 886 957
mp 881 882 958
intro 959
mp 879 143 960
intro 961
gen 962
mp 55 143 963
intro 964
dne 965
mp 875 143 966
intro 967
gen 968
mp 55 143 969
intro 970
dne 971
intro 972
intro 973
gen 974
gen 975
gen 976
mp 65 871 977
intro 978
= 427 1
spec 45 0 143
= 507 1
add0 5
law 983
subst 982 5 1 143 984
mp 980 981 985
intro 986
intro 987
gen 988
gen 989
mp 50 979 990
intro 991
spec 39 1 143
spec 3 1 143
mp 3 993 994
intro 995
gen 996
mp 42 992 997
intro 998
+ 17 87
+ 5 87
= 1000 1001
imp 1002 32
imp 33 1003
all 1004
= 427 425
imp 1006 43
ind 33
subst 982 425 1 431 143
= 1 507
refl 427
law 1011
subst 1010 427 5 984 1012
subst 355 427 1 1009 1013
intro 1014
mp 1007 1008 1015
= 306 9
inj 25 8
law 1018
+ 51 6
= 1020 1
addS 5 1
law 1022
subst 1021 1001 9 1023 143
= 1 1020
addS 17 1
law 1026
refl 1000
law 1028
subst 1025 1000 306 1027 1029
subst 673 1000 9 1024 1030
mp 1017 1019 1031
mp 31 143 1032
intro 1033
intro 1034
gen 1035
mp 1005 1016 1036
gen 1037
gen 1038
mp 36 999 1039
intro 1040
+ 51 18
= 1042 1
+ 196 5
= 1044 1
+ 929 1
+ 197 1
+ 17 52
= 1047 1048
spec 822 17 823
spec 1049 1 1050
= 1044 13
spec 689 5 690
refl 19
law 1054
subst 1052 18 929 1053 1055
subst 1045 1046 26 1051 1056
= 1 1044
+ 196 1
+ 51 25
= 1059 1060
= 784 880
all 1062
spec 23 17 143
spec 1063 5 1064
spec 1061 1 1065
subst 1058 19 20 1066 1055
subst 1043 19 26 1057 1067
gen 1068
gen 1069
gen 1070
mp 30 1041 1071
intro 1072
+ 18 87
+ 17 1001
= 1074 1075
imp 21 1076
all 1077
+ 8 0
+ 5 425
= 1079 1080
ind 21
+ 18 0
= 1083 1
= 18 25
= 1 427
refl 425
law 1087
subst 1086 425 1 431 1088
refl 8
law 1090
subst 1085 1 425 1089 1091
add0 8
law 1093
subst 1084 8 1080 1092 1094
mp 1081 1082 1095
+ 196 6
= 1097 1
s 19
s 1044
= 1100 1
s 20
s 1042
= 1103 1
+ 17 9
+ 51 173
= 1106 52
+ 17 6
= 1 1108
refl 1001
law 1110
subst 1109 1001 9 1023 1111
refl 1105
law 1113
subst 1107 9 1001 1112 1114
= 1 1106
addS 17 8
law 1117
subst 1116 1105 1102 1118 1114
subst 1104 1105 1075 1115 1119
= 1100 87
refl 1099
law 1122
subst 1121 19 20 143 1123
subst 1101 1102 1075 1120 1124
addS 18 1
law 1126
subst 1098 1099 1075 1125 1127
intro 1128
gen 1129
mp 1078 1096 1130
gen 1131
gen 1132
mp 24 1073 1133
intro 1134
+ 87 5
= 1001 1136
imp 14 1137
all 1138
= 425 2
ind 14
+ 0 5
= 1 1142
refl 2
law 1144
subst 1143 2 1 994 1145
subst 980 1 2 1146 431
mp 1140 1141 1147
= 1108 1
= 173 1
s 13
+ 6 17
= 1 1152
spec 11 1 143
spec 10 5 1154
refl 1136
law 1156
subst 1153 1136 1151 1155 1157
= 173 87
refl 9
law 1160
subst 1159 8 13 143 1161
subst 1150 1151 1136 1158 1162
subst 1149 9 1136 1163 1023
intro 1164
gen 1165
mp 1139 1148 1166
gen 1167
mp 16 1135 1168
intro 1169
+ 6 87
s 1001
= 1171 1172
imp 10 1173
all 1174
+ 87 0
= 1176 426
ind 10
+ 6 0
= 1179 1
subst 625 1 425 1089 650
add0 87
law 1182
subst 1180 87 426 1181 1183
mp 1177 1178 1184
+ 76 6
= 1186 1
s 7
+ 76 5
s 1189
= 1190 1
s 9
s 173
= 1193 87
refl 1192
law 1195
subst 1194 9 1001 1112 1196
= 1190 87
refl 1188
law 1199
subst 1198 7 9 143 1200
subst 1191 1192 1172 1197 1201
addS 6 1
law 1203
subst 1187 1188 1172 1202 1204
intro 1205
gen 1206
mp 1175 1185 1207
gen 1208
mp 12 1170 1209
intro 1210
+ 0 87
= 1212 87
imp 3 1213
all 1214
+ 0 0
= 1216 0
ind 3
add0 0
law 1219
mp 1217 1218 1220
+ 0 6
= 1222 1
s 2
s 1142
= 1225 87
refl 1224
law 1227
subst 1226 2 1 143 1228
addS 0 1
law 1230
subst 1223 1224 87 1229 1231
intro 1232
gen 1233
mp 1215 1221 1234
mp 4 1211 1235"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((n2 = (n0 + n3)) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + n1))) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → False) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (n2 = (n0 + n3))))))))) :=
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
