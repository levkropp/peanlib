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
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 24 6
s 101
+ 102 2
s 24
* 104 0
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 4 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
imp 64 119
imp 30 120
all 121
all 122
imp 23 10
imp 123 124
imp 125 10
imp 126 10
imp 100 127
imp 128 10
imp 129 10
all 130
imp 131 10
imp 132 10
all 133
imp 134 10
imp 135 10
all 136
imp 137 10
all 138
+ 83 2
= 140 87
imp 141 10
all 142
imp 143 10
+ 92 82
= 14 145
imp 146 10
all 147
imp 148 10
imp 149 10
imp 144 150
imp 151 10
* 84 6
s 153
= 85 154
imp 155 10
all 156
imp 157 10
* 2 154
+ 159 83
= 14 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 158 165
imp 166 10
s 1
+ 168 2
= 169 33
imp 170 10
all 171
imp 172 10
* 1 4
s 174
= 25 175
imp 176 10
all 177
imp 178 10
v n5
* 2 175
+ 181 14
= 180 182
imp 183 10
all 184
imp 185 10
imp 186 10
imp 179 187
imp 188 10
* 168 4
s 190
= 32 191
imp 192 10
all 193
imp 194 10
* 2 191
+ 196 6
= 180 197
imp 198 10
all 199
imp 200 10
imp 201 10
imp 195 202
imp 203 10
+ 14 6
s 205
+ 206 2
s 168
* 208 4
s 209
= 207 210
imp 211 10
all 212
imp 213 10
* 2 210
+ 215 205
= 180 216
imp 217 10
all 218
imp 219 10
imp 220 10
imp 214 221
imp 222 10
imp 204 223
imp 189 224
imp 173 225
all 226
all 227
all 228
imp 229 124
imp 230 10
imp 231 10
imp 167 232
imp 233 10
imp 234 10
imp 152 235
imp 236 10
imp 237 10
all 238
imp 239 10
imp 240 10
all 241
imp 242 10
imp 243 10
all 244
imp 245 10
all 246
+ 5 2
s 40
= 248 249
imp 250 10
all 251
imp 252 10
+ 0 6
= 254 33
* 5 180
s 256
= 3 257
imp 258 10
all 259
imp 260 10
* 2 257
+ 262 0
= 26 263
imp 264 10
all 265
imp 266 10
imp 267 10
imp 261 268
imp 269 10
= 248 14
imp 271 10
all 272
imp 273 10
= 2 82
imp 274 275
+ 14 2
= 277 4
imp 278 10
all 279
imp 280 10
+ 180 0
= 282 33
v n12
= 25 284
imp 285 10
all 286
imp 287 10
imp 288 120
all 289
all 290
s 180
+ 292 2
v n10
s 294
* 295 6
s 296
= 293 297
imp 298 10
all 299
imp 300 10
* 2 297
+ 302 180
= 14 303
imp 304 10
all 305
imp 306 10
imp 307 10
imp 301 308
imp 309 10
imp 310 10
imp 291 311
imp 312 10
imp 313 10
imp 100 314
imp 315 10
imp 316 10
all 317
imp 318 10
imp 319 10
all 320
imp 321 10
= 25 294
imp 323 10
all 324
imp 325 10
imp 326 120
all 327
all 328
* 249 6
s 330
= 248 331
imp 332 10
all 333
imp 334 10
* 2 331
+ 336 4
= 14 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 335 342
imp 343 10
imp 344 10
imp 329 345
imp 346 10
imp 347 10
imp 100 348
imp 349 10
imp 350 10
all 351
imp 352 10
imp 353 10
all 354
imp 355 10
= 25 40
imp 357 10
all 358
imp 359 10
imp 360 120
all 361
all 362
s 26
* 364 6
s 365
= 3 366
imp 367 10
all 368
imp 369 10
* 2 366
+ 371 0
= 14 372
imp 373 10
all 374
imp 375 10
imp 376 10
imp 370 377
imp 378 10
imp 379 10
imp 363 380
imp 381 10
imp 382 10
imp 100 383
imp 384 10
imp 385 10
all 386
imp 387 10
imp 388 10
all 389
imp 390 10
* 6 2
* 392 4
= 393 14
imp 394 10
imp 391 395
imp 396 10
imp 397 10
imp 356 398
imp 399 10
imp 400 10
imp 322 401
imp 402 10
imp 403 10
imp 283 404
imp 405 10
imp 406 10
all 407
imp 408 10
imp 409 10
all 410
imp 411 10
imp 412 10
all 413
imp 414 10
imp 415 10
all 416
imp 417 10
imp 281 418
imp 419 10
imp 276 420
imp 421 10
s 254
+ 423 2
s 5
* 425 180
s 426
= 424 427
imp 428 10
all 429
imp 430 10
* 2 427
+ 432 254
= 26 433
imp 434 10
all 435
imp 436 10
imp 437 10
imp 431 438
imp 439 10
imp 422 440
imp 270 441
imp 255 442
imp 253 443
all 444
all 445
all 446
all 447
* 425 6
s 449
= 3 450
imp 451 10
all 452
imp 453 10
* 2 450
+ 455 0
= 14 456
imp 457 10
all 458
imp 459 10
imp 460 10
imp 454 461
imp 462 10
imp 463 10
imp 448 464
imp 465 10
imp 466 10
imp 152 467
imp 468 10
imp 469 10
all 470
imp 471 10
imp 472 10
all 473
imp 474 10
s 33
= 169 476
imp 477 10
all 478
imp 479 10
imp 480 225
all 481
all 482
all 483
imp 484 464
imp 485 10
imp 486 10
imp 167 487
imp 488 10
imp 489 10
imp 152 490
imp 491 10
imp 492 10
all 493
imp 494 10
imp 495 10
all 496
imp 497 10
imp 475 498
all 499
all 500
+ 6 2
= 502 24
imp 503 10
all 504
imp 505 10
= 248 40
imp 507 10
all 508
imp 509 10
= 254 40
imp 511 442
imp 510 512
all 513
all 514
all 515
all 516
imp 517 124
imp 518 10
imp 519 10
imp 152 520
imp 521 10
imp 522 10
all 523
imp 524 10
imp 525 10
all 526
imp 527 10
imp 528 10
all 529
imp 530 10
imp 506 531
all 532
all 533
= 248 295
imp 535 10
all 536
imp 537 10
v n9
= 254 539
imp 540 442
imp 538 541
all 542
all 543
all 544
all 545
s 364
* 547 6
s 548
= 293 549
imp 550 10
all 551
imp 552 10
* 2 549
+ 554 180
= 14 555
imp 556 10
all 557
imp 558 10
imp 559 10
imp 553 560
imp 561 10
imp 562 10
imp 546 563
imp 564 10
imp 565 10
imp 152 566
imp 567 10
imp 568 10
all 569
imp 570 10
imp 571 10
all 572
imp 573 10
s 295
= 248 575
imp 576 10
all 577
imp 578 10
s 539
= 254 580
imp 581 442
imp 579 582
all 583
all 584
all 585
all 586
s 547
* 588 6
s 589
= 248 590
imp 591 10
all 592
imp 593 10
* 2 590
+ 595 4
= 14 596
imp 597 10
all 598
imp 599 10
imp 600 10
imp 594 601
imp 602 10
imp 603 10
imp 587 604
imp 605 10
imp 606 10
imp 152 607
imp 608 10
imp 609 10
all 610
imp 611 10
imp 612 10
all 613
imp 614 10
s 575
= 248 616
imp 617 10
all 618
imp 619 10
s 580
= 254 621
imp 622 442
imp 620 623
all 624
all 625
all 626
all 627
s 588
* 629 6
s 630
= 3 631
imp 632 10
all 633
imp 634 10
* 2 631
+ 636 0
= 14 637
imp 638 10
all 639
imp 640 10
imp 641 10
imp 635 642
imp 643 10
imp 644 10
imp 628 645
imp 646 10
imp 647 10
imp 152 648
imp 649 10
imp 650 10
all 651
imp 652 10
imp 653 10
all 654
imp 655 10
= 2 205
imp 656 657
imp 615 658
imp 574 659
all 660
all 661
all 662
all 663
imp 664 10
imp 534 665
imp 666 10
imp 667 10
imp 501 668
imp 669 10
imp 670 10
imp 247 671
imp 672 10
imp 673 10
imp 139 674
imp 675 10
imp 676 10
imp 81 677
imp 678 10"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 112 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 173 108
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 112
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 121 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 112
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 168 112
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 127
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 127 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 197
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 112 17
* 363 59
* 148 70
= 364 365
all 366
all 367
all 368
all 369
= 231 127
imp 371 89
all 372
imp 373 89
= 8 127
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 112
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 168 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 112
imp 428 89
all 429
imp 430 89
imp 204 431
imp 244 432
all 433
= 7 112
imp 435 89
all 436
imp 437 89
* 6 127
s 439
* 440 1
* 298 127
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 169 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 112
imp 505 89
all 506
imp 507 89
= 59 127
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 169 379
imp 523 89
all 524
imp 525 89
v n6
* 168 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 112 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 200 394
all 573
all 574
s 127
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 112
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 204
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 169 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 127
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 127
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 104
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 104
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 128 5
imp 647 89
all 648
imp 649 89
* 168 127
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 112 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 112
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 169 527
imp 695 89
all 696
imp 697 89
* 168 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
s 51
+ 732 1
* 51 5
s 734
= 733 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 51
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 169 0
imp 749 89
all 750
imp 751 89
* 168 5
s 753
+ 754 1
s 168
* 756 112
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 753
= 127 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 340 771
imp 752 772
all 773
all 774
imp 748 89
imp 775 776
imp 777 89
imp 778 89
imp 748 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
* 168 705
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 543
imp 526 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 379 658
imp 812 89
all 813
imp 814 89
imp 815 89
imp 656 816
imp 817 89
imp 818 543
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 698 772
all 829
all 830
imp 694 89
imp 831 832
imp 833 89
imp 834 89
imp 748 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 527
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 772
all 849
all 850
* 576 112
s 852
+ 853 1
s 576
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 748 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 231 735
imp 890 89
all 891
imp 892 89
+ 740 0
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 893 899
imp 900 89
* 732 5
s 902
= 733 903
imp 904 89
all 905
imp 906 89
* 1 903
+ 908 51
= 17 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 907 914
imp 915 89
s 298
+ 917 1
= 918 0
imp 919 89
all 920
imp 921 89
* 917 127
s 923
= 7 924
imp 925 89
all 926
imp 927 89
* 1 924
+ 929 5
= 379 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 928 935
imp 936 89
s 18
+ 938 1
s 917
* 940 127
s 941
= 939 942
imp 943 89
all 944
imp 945 89
* 1 942
+ 947 18
= 379 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 946 953
imp 954 89
imp 937 955
imp 484 956
imp 922 957
all 958
all 959
all 960
imp 901 89
imp 961 962
imp 963 89
imp 964 89
imp 916 965
imp 966 89
imp 967 89
imp 901 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
= 918 51
imp 977 89
all 978
imp 979 89
imp 980 957
all 981
all 982
all 983
imp 916 89
imp 984 985
imp 986 89
imp 987 89
imp 916 988
imp 989 89
imp 990 89
imp 901 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
s 534
= 918 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 957
all 1005
all 1006
all 1007
= 680 857
imp 1009 89
all 1010
imp 1011 89
+ 862 112
= 17 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1012 1018
imp 1019 89
imp 1020 89
imp 1008 1021
imp 1022 89
imp 1023 89
imp 916 1024
imp 1025 89
imp 1026 89
imp 901 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
= 918 705
imp 1036 89
all 1037
imp 1038 89
imp 1039 957
all 1040
all 1041
all 1042
* 578 5
s 1044
= 680 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 112
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1043 1059
imp 1060 89
imp 1061 89
imp 916 1062
imp 1063 89
imp 1064 89
imp 901 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
s 705
s 1074
= 918 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 957
all 1080
all 1081
all 1082
+ 112 127
s 1084
+ 1085 1
s 578
s 1087
* 1088 5
s 1089
= 1086 1090
imp 1091 89
all 1092
imp 1093 89
* 1 1090
+ 1095 1084
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1094 1101
imp 1102 89
imp 1103 89
imp 1083 1104
imp 1105 89
imp 1106 89
imp 916 1107
imp 1108 89
imp 1109 89
imp 901 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1073 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1035 1124
all 1125
all 1126
imp 1035 89
all 1128
imp 1129 89
all 1130
= 918 534
imp 1132 89
all 1133
imp 1134 89
imp 1135 957
all 1136
all 1137
all 1138
imp 1139 832
imp 1140 89
imp 1141 89
imp 916 1142
imp 1143 89
imp 1144 89
imp 901 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
all 1156
+ 379 112
= 1158 527
v n11
= 169 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 772
all 1165
all 1166
+ 578 1
s 794
* 1169 5
s 1170
= 1168 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 379
= 17 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
imp 1184 89
imp 1167 1185
imp 1186 89
imp 1187 89
imp 748 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
v n10
= 169 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 772
all 1202
all 1203
* 1074 5
s 1205
= 577 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 127
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1204 1220
imp 1221 89
imp 1222 89
imp 748 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
= 169 705
imp 1232 89
all 1233
imp 1234 89
imp 1235 772
all 1236
all 1237
* 844 5
s 1239
= 680 1240
imp 1241 89
all 1242
imp 1243 89
* 1 1240
+ 1245 112
= 17 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1244 1251
imp 1252 89
imp 1253 89
imp 1238 1254
imp 1255 89
imp 1256 89
imp 748 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
* 59 127
= 1266 17
+ 1000 1
= 1268 527
imp 1269 89
all 1270
imp 1271 89
= 127 0
imp 1272 1273
+ 527 1
= 1275 534
imp 1276 89
all 1277
imp 1278 89
+ 794 112
= 1280 1197
v n15
= 169 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 772
all 1287
all 1288
v n13
s 1290
* 1291 5
s 1292
= 1168 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 379
= 17 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
imp 1306 89
imp 1289 1307
imp 1308 89
imp 1309 89
imp 748 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
v n14
= 169 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 772
all 1324
all 1325
v n12
s 1327
* 1328 5
s 1329
= 577 1330
imp 1331 89
all 1332
imp 1333 89
* 1 1330
+ 1335 127
= 17 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1334 1341
imp 1342 89
imp 1343 89
imp 1326 1344
imp 1345 89
imp 1346 89
imp 748 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
* 59 705
= 1356 17
imp 1357 89
imp 1265 1358
imp 1359 89
imp 1360 89
imp 1355 1361
imp 1362 89
imp 1363 89
imp 1318 1364
imp 1365 89
imp 1366 89
imp 1281 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1279 1381
imp 1382 89
imp 1274 1383
imp 1384 89
imp 1267 1385
imp 1265 1386
imp 1231 1387
imp 1196 1388
imp 1159 1389
all 1390
all 1391
all 1392
all 1393
all 1394
all 1395
all 1396
= 7 0
imp 1398 89
all 1399
imp 1400 89
= 51 0
imp 1401 1402
+ 0 112
= 1404 127
= 169 794
imp 1406 89
all 1407
imp 1408 89
imp 1409 772
all 1410
all 1411
* 1000 5
s 1413
= 1168 1414
imp 1415 89
all 1416
imp 1417 89
* 1 1414
+ 1419 379
= 17 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1418 1425
imp 1426 89
imp 1427 89
imp 1412 1428
imp 1429 89
imp 1430 89
imp 748 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
= 577 735
imp 1440 89
all 1441
imp 1442 89
+ 740 127
= 17 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1443 1449
imp 1450 89
imp 1451 89
imp 775 1452
imp 1453 89
imp 1454 89
imp 748 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
* 59 51
= 1464 17
imp 1465 89
imp 1265 1466
imp 1467 89
imp 1468 89
imp 1463 1469
imp 1470 89
imp 1471 89
imp 1439 1472
imp 1473 89
imp 1474 89
imp 1405 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 97 1489
imp 1490 89
imp 1403 1491
imp 1492 89
all 1493
= 0 0
imp 186 1495
+ 127 112
= 1497 379
= 1168 1206
imp 1499 89
all 1500
imp 1501 89
+ 1211 379
= 17 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1502 1508
imp 1509 89
imp 1510 89
imp 1204 1511
imp 1512 89
imp 1513 89
imp 748 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
= 577 1414
imp 1523 89
all 1524
imp 1525 89
+ 1419 127
= 17 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1526 1532
imp 1533 89
imp 1534 89
imp 1412 1535
imp 1536 89
imp 1537 89
imp 748 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
* 59 0
= 1547 17
imp 1548 89
imp 1265 1549
imp 1550 89
imp 1551 89
imp 1546 1552
imp 1553 89
imp 1554 89
imp 1522 1555
imp 1556 89
imp 1557 89
imp 1498 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 204 1572
imp 1573 89
imp 1496 1574
imp 1575 89
imp 186 1576
all 1577
all 1578
= 680 735
imp 1580 89
all 1581
imp 1582 89
+ 740 112
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1583 1589
imp 1590 89
imp 1591 89
imp 961 1592
imp 1593 89
imp 1594 89
imp 916 1595
imp 1596 89
imp 1597 89
imp 901 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 191
all 1607
= 680 903
imp 1609 89
all 1610
imp 1611 89
+ 908 112
= 17 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1612 1618
imp 1619 89
imp 1620 89
imp 984 1621
imp 1622 89
imp 1623 89
imp 916 1624
imp 1625 89
imp 1626 89
imp 901 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
= 1 51
imp 1635 1636
all 1637
s 1000
= 918 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 957
all 1644
all 1645
all 1646
s 855
* 1648 5
s 1649
= 680 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 112
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1647 1664
imp 1665 89
imp 1666 89
imp 916 1667
imp 1668 89
imp 1669 89
imp 901 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
= 918 794
imp 1679 89
all 1680
imp 1681 89
imp 1682 957
all 1683
all 1684
all 1685
= 577 1240
imp 1687 89
all 1688
imp 1689 89
+ 1245 127
= 17 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1690 1696
imp 1697 89
imp 1698 89
imp 1686 1699
imp 1700 89
imp 1701 89
imp 916 1702
imp 1703 89
imp 1704 89
imp 901 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
= 918 1169
imp 1714 89
all 1715
imp 1716 89
imp 1717 957
all 1718
all 1719
all 1720
s 844
* 1722 5
s 1723
= 680 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 112
= 17 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1737 89
imp 1721 1738
imp 1739 89
imp 1740 89
imp 916 1741
imp 1742 89
imp 1743 89
imp 901 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
= 17 8
imp 1753 89
imp 1752 1754
imp 1755 89
imp 1756 89
imp 1713 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1678 1765
all 1766
all 1767
= 577 1045
imp 1769 89
all 1770
imp 1771 89
+ 1050 127
= 17 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1772 1778
imp 1779 89
imp 1780 89
imp 1043 1781
imp 1782 89
imp 1783 89
imp 916 1784
imp 1785 89
imp 1786 89
imp 901 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1073 104
imp 1795 1796
all 1797
all 1798
= 918 1074
imp 1800 89
all 1801
imp 1802 89
imp 1803 957
all 1804
all 1805
all 1806
* 1087 5
s 1808
= 577 1809
imp 1810 89
all 1811
imp 1812 89
* 1 1809
+ 1814 127
= 17 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1813 1820
imp 1821 89
imp 1822 89
imp 1807 1823
imp 1824 89
imp 1825 89
imp 916 1826
imp 1827 89
imp 1828 89
imp 901 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
= 680 1809
imp 1838 89
all 1839
imp 1840 89
+ 1814 112
= 17 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 1849 89
imp 1807 1850
imp 1851 89
imp 1852 89
imp 916 1853
imp 1854 89
imp 1855 89
imp 901 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 104
imp 1837 1865
all 1866
all 1867
imp 1868 89
imp 1799 1869
imp 1870 89
all 1871
all 1799
s 1497
+ 1874 1
= 1875 1090
imp 1876 89
all 1877
imp 1878 89
+ 1095 1497
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
imp 1887 89
imp 1083 1888
imp 1889 89
imp 1890 89
imp 916 1891
imp 1892 89
imp 1893 89
imp 901 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1864 1902
imp 1795 1903
all 1904
all 1905
all 1906
imp 186 89
imp 1908 204
all 1909
all 1910
imp 775 1592
imp 1912 89
imp 1913 89
imp 748 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 1636
all 1923
imp 851 1021
imp 1925 89
imp 1926 89
imp 748 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
= 169 534
imp 1936 89
all 1937
imp 1938 89
imp 1939 772
all 1940
all 1941
imp 1942 1059
imp 1943 89
imp 1944 89
imp 748 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
* 168 1
= 5 1954
imp 1955 89
imp 1953 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1935 1961
all 1962
all 1963
imp 1942 1781
imp 1965 89
imp 1966 89
imp 748 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1953 104
imp 1975 1976
all 1977
all 1978
all 1979
imp 1265 1267
imp 1231 1981
imp 1196 1982
imp 1159 1983
imp 1385 1984
all 1985
all 1986
all 1987
all 1988
all 1989
all 1990
all 1991
+ 298 17
= 1993 127
= 1168 127
imp 1995 89
all 1996
imp 1997 89
= 5 0
imp 1998 1999
= 128 379
imp 2001 89
all 2002
imp 2003 89
+ 534 112
= 2005 705
= 169 1290
imp 2007 89
all 2008
imp 2009 89
imp 2010 772
all 2011
all 2012
s 1160
* 2014 5
s 2015
= 1168 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 379
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
imp 2029 89
imp 2013 2030
imp 2031 89
imp 2032 89
imp 748 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
= 169 1327
imp 2042 89
all 2043
imp 2044 89
imp 2045 772
all 2046
all 2047
s 1197
* 2049 5
s 2050
= 577 2051
imp 2052 89
all 2053
imp 2054 89
* 1 2051
+ 2056 127
= 17 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2055 2062
imp 2063 89
imp 2064 89
imp 2048 2065
imp 2066 89
imp 2067 89
imp 748 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
* 59 379
= 2077 17
imp 2078 89
imp 1265 2079
imp 2080 89
imp 2081 89
imp 2076 2082
imp 2083 89
imp 2084 89
imp 2041 2085
imp 2086 89
imp 2087 89
imp 2006 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2004 2102
imp 2103 89
imp 2000 2104
imp 2105 89
= 1168 576
imp 2107 89
all 2108
imp 2109 89
imp 2110 191
= 577 379
imp 2112 89
all 2113
imp 2114 89
+ 1000 112
= 2116 705
= 169 1328
imp 2118 89
all 2119
imp 2120 89
imp 2121 772
all 2122
all 2123
s 2049
* 2125 5
s 2126
= 577 2127
imp 2128 89
all 2129
imp 2130 89
* 1 2127
+ 2132 127
= 17 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2131 2138
imp 2139 89
imp 2140 89
imp 2124 2141
imp 2142 89
imp 2143 89
imp 748 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 1267 89
imp 1265 2153
imp 2154 89
imp 2155 89
imp 2152 2156
imp 2157 89
imp 2158 89
imp 2041 2159
imp 2160 89
imp 2161 89
imp 2117 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2115 2176
imp 2177 89
imp 2111 2178
imp 2179 89
+ 1087 1
= 2181 576
imp 2182 89
all 2183
imp 2184 89
imp 2185 216
= 2116 1074
= 169 1291
imp 2188 89
all 2189
imp 2190 89
imp 2191 772
all 2192
all 2193
s 2014
* 2195 5
s 2196
= 1168 2197
imp 2198 89
all 2199
imp 2200 89
* 1 2197
+ 2202 379
= 17 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2201 2208
imp 2209 89
imp 2210 89
imp 2194 2211
imp 2212 89
imp 2213 89
imp 748 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
+ 379 127
* 59 2223
= 2224 17
imp 2225 89
imp 1265 2226
imp 2227 89
imp 2228 89
imp 2152 2229
imp 2230 89
imp 2231 89
imp 2222 2232
imp 2233 89
imp 2234 89
imp 2187 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 582 2249
imp 2250 89
imp 2186 2251
imp 2252 89
imp 2180 2253
imp 2106 2254
imp 1994 2255
all 2256
all 2257
all 2258
all 2259
all 2260
imp 843 244
all 2262
all 2263
= 680 17
imp 2265 89
all 2266
imp 2267 89
imp 2268 191
imp 1231 2156
imp 2270 89
imp 2271 89
imp 1196 2272
imp 2273 89
imp 2274 89
imp 1159 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 390 2289
imp 2290 89
imp 2269 2291
imp 2292 89
imp 2293 191
imp 2268 2294
all 2295
all 2296
all 2297
= 577 112
imp 2299 89
all 2300
imp 2301 89
imp 2302 1999
= 113 127
imp 2304 89
all 2305
imp 2306 89
+ 527 112
= 2308 534
= 1168 2051
imp 2310 89
all 2311
imp 2312 89
+ 2056 379
= 17 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
imp 2321 89
imp 2048 2322
imp 2323 89
imp 2324 89
imp 748 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
= 577 1171
imp 2334 89
all 2335
imp 2336 89
+ 1176 127
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2344 89
imp 2345 89
imp 1167 2346
imp 2347 89
imp 2348 89
imp 748 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 2082
imp 2358 89
imp 2359 89
imp 2333 2360
imp 2361 89
imp 2362 89
imp 2309 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2307 2377
imp 2378 89
imp 2303 2379
imp 2380 89
imp 2302 191
imp 2357 2156
imp 2383 89
imp 2384 89
imp 2333 2385
imp 2386 89
imp 2387 89
imp 2309 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2307 2402
imp 2403 89
imp 2382 2404
imp 2405 89
imp 2406 104
imp 2381 2407
all 2408
all 2409
all 2410
all 2411
imp 180 1402
= 1497 127
imp 1546 1469
imp 2415 89
imp 2416 89
imp 1439 2417
imp 2418 89
imp 2419 89
imp 2414 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 92 2434
imp 2435 89
imp 2413 2436
imp 2437 89
all 2438
= 577 298
imp 2440 89
all 2441
imp 2442 89
imp 2443 191
= 680 127
imp 2445 89
all 2446
imp 2447 89
+ 844 112
= 2449 534
= 169 2014
imp 2451 89
all 2452
imp 2453 89
imp 2454 772
all 2455
all 2456
s 1169
* 2458 5
s 2459
= 577 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 127
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
imp 2473 89
imp 2457 2474
imp 2475 89
imp 2476 89
imp 748 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 2156
imp 2486 89
imp 2487 89
imp 2333 2488
imp 2489 89
imp 2490 89
imp 2450 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2448 2505
imp 2506 89
imp 2444 2507
imp 2508 89
+ 855 1
= 2510 298
imp 2511 89
all 2512
imp 2513 89
imp 2514 216
= 680 576
imp 2516 89
all 2517
imp 2518 89
= 2449 1000
= 1168 2127
imp 2521 89
all 2522
imp 2523 89
+ 2132 379
= 17 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2524 2530
imp 2531 89
imp 2532 89
imp 2124 2533
imp 2534 89
imp 2535 89
imp 748 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2485 2229
imp 2545 89
imp 2546 89
imp 2544 2547
imp 2548 89
imp 2549 89
imp 2520 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2519 2564
imp 2565 89
imp 2515 2566
imp 2567 89
imp 2509 2568
imp 2381 2569
all 2570
all 2571
all 2572
all 2573
imp 2293 89
all 2575
imp 2576 89
all 2577
all 2578
= 8 168
imp 2580 89
all 2581
imp 2582 89
= 577 705
imp 2584 89
all 2585
imp 2586 89
= 135 705
* 576 379
s 2589
= 680 2590
imp 2591 89
all 2592
imp 2593 89
* 1 2590
+ 2595 112
= 527 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2594 2601
imp 2602 89
= 577 17
imp 2604 89
all 2605
imp 2606 89
imp 2607 191
= 25 127
imp 2609 89
all 2610
imp 2611 89
= 1158 534
imp 2333 2272
imp 2614 89
imp 2615 89
imp 2613 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2612 2630
imp 2631 89
imp 2608 2632
imp 2633 89
s 135
+ 2635 1
* 855 379
s 2637
= 2636 2638
imp 2639 89
all 2640
imp 2641 89
* 1 2638
+ 2643 135
= 527 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2642 2649
imp 2650 89
imp 2634 2651
imp 2603 2652
imp 2588 2653
imp 2587 2654
all 2655
all 2656
all 2657
all 2658
imp 2659 832
imp 2660 89
imp 2661 89
imp 901 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2583 2673
all 2674
all 2675
* 51 705
s 2677
= 231 2678
imp 2679 89
all 2680
imp 2681 89
* 1 2678
+ 2683 0
= 794 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2682 2689
imp 2690 89
* 51 527
s 2692
= 231 2693
imp 2694 89
all 2695
imp 2696 89
* 1 2693
+ 2698 0
= 534 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2697 2704
imp 2705 89
* 51 127
s 2707
= 231 2708
imp 2709 89
all 2710
imp 2711 89
* 1 2708
+ 2713 0
= 379 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2712 2719
imp 2720 89
s 1319
= 577 2722
imp 2723 89
all 2724
imp 2725 89
= 135 1290
* 576 1327
s 2728
= 680 2729
imp 2730 89
all 2731
imp 2732 89
* 1 2729
+ 2734 112
= 1290 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2733 2740
imp 2741 89
* 855 1327
s 2743
= 2636 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 135
= 1290 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
imp 2634 2757
imp 2742 2758
imp 2727 2759
imp 2726 2760
all 2761
all 2762
all 2763
all 2764
s 2722
= 577 2766
imp 2767 89
all 2768
imp 2769 89
= 135 1291
* 576 1197
s 2772
= 680 2773
imp 2774 89
all 2775
imp 2776 89
* 1 2773
+ 2778 112
= 1160 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2777 2784
imp 2785 89
* 855 1197
s 2787
= 2636 2788
imp 2789 89
all 2790
imp 2791 89
* 1 2788
+ 2793 135
= 1160 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2792 2799
imp 2800 89
imp 2634 2801
imp 2786 2802
imp 2771 2803
imp 2770 2804
all 2805
all 2806
all 2807
all 2808
s 2766
= 577 2810
imp 2811 89
all 2812
imp 2813 89
s 1291
= 135 2815
* 576 705
s 2817
= 680 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 112
= 794 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
* 855 705
s 2832
= 2636 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 135
= 794 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
imp 2634 2846
imp 2831 2847
imp 2816 2848
imp 2814 2849
all 2850
all 2851
all 2852
all 2853
* 2125 705
s 2855
= 680 2856
imp 2857 89
all 2858
imp 2859 89
* 1 2856
+ 2861 112
= 794 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2860 2867
imp 2868 89
* 2125 527
s 2870
= 169 2871
imp 2872 89
all 2873
imp 2874 89
* 1 2871
+ 2876 17
= 534 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
s 2125
* 2885 127
s 2886
= 7 2887
imp 2888 89
all 2889
imp 2890 89
* 1 2887
+ 2892 5
= 379 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2891 2898
imp 2899 89
= 1 18
imp 2900 2901
imp 2884 2902
imp 2869 2903
imp 2854 2904
imp 2809 2905
imp 2765 2906
imp 2721 2907
imp 2706 2908
imp 2691 2909
all 2910
all 2911
all 2912
all 2913
all 2914
all 2915
all 2916
all 2917
all 2918
all 2919
= 577 2049
imp 2921 89
all 2922
imp 2923 89
= 135 794
imp 2925 2653
imp 2924 2926
all 2927
all 2928
all 2929
all 2930
= 1168 1724
imp 2932 89
all 2933
imp 2934 89
+ 1729 379
= 17 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2935 2941
imp 2942 89
imp 2943 89
imp 2931 2944
imp 2945 89
imp 2946 89
imp 901 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
= 577 2125
imp 2956 89
all 2957
imp 2958 89
= 135 1169
imp 2960 2653
imp 2959 2961
all 2962
all 2963
all 2964
all 2965
s 1722
* 2967 5
s 2968
= 577 2969
imp 2970 89
all 2971
imp 2972 89
* 1 2969
+ 2974 127
= 17 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2973 2980
imp 2981 89
imp 2982 89
imp 2966 2983
imp 2984 89
imp 2985 89
imp 901 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
= 577 2885
imp 2995 89
all 2996
imp 2997 89
= 135 2458
imp 2999 2653
imp 2998 3000
all 3001
all 3002
all 3003
all 3004
s 2967
* 3006 5
s 3007
= 680 3008
imp 3009 89
all 3010
imp 3011 89
* 1 3008
+ 3013 112
= 17 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3012 3019
imp 3020 89
imp 3021 89
imp 3005 3022
imp 3023 89
imp 3024 89
imp 901 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 2901
imp 2994 3034
imp 2955 3035
all 3036
all 3037
all 3038
all 3039
= 577 1074
imp 3041 89
all 3042
imp 3043 89
= 135 534
imp 3045 2653
imp 3044 3046
all 3047
all 3048
all 3049
all 3050
imp 3051 1021
imp 3052 89
imp 3053 89
imp 901 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 1035
all 3063
= 577 1075
imp 3065 89
all 3066
imp 3067 89
= 135 1000
imp 3069 2653
imp 3068 3070
all 3071
all 3072
all 3073
all 3074
imp 3075 1664
imp 3076 89
imp 3077 89
imp 901 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 1678
all 3087
imp 3088 89
imp 3064 3089
imp 3090 89
all 3091
all 3064
imp 3040 89
imp 2676 3094
imp 3095 89
imp 3096 89
imp 3093 3097
imp 3098 89
imp 3099 89
imp 1157 3100
imp 3101 89
imp 3102 89
imp 889 3103
imp 3104 89
hyp
mp 731 3106 3106
mp 889 3106 3106
mp 1157 3106 3106
mp 3093 3106 3106
mp 2676 3106 3106
mp 3040 3111 3106
intro 3112
mp 3096 3110 3113
intro 3114
mp 3099 3109 3115
intro 3116
mp 3102 3108 3117
intro 3118
mp 3105 3107 3119
intro 3120
intro 3121
spec 3091 1 3106
mp 3064 3106 3106
intro 3124
intro 3125
mp 3090 3123 3126
intro 3127
dne 3128
gen 3129
mp 3093 3122 3130
intro 3131
s 1075
= 577 3133
imp 3134 89
all 3135
imp 3136 89
= 135 1639
imp 3138 2653
imp 3137 3139
all 3140
all 3141
all 3142
all 3143
s 1648
* 3145 5
s 3146
= 680 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 112
= 17 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
imp 3160 89
imp 3144 3161
imp 3162 89
imp 3163 89
imp 901 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
s 1639
= 918 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 957
all 3178
all 3179
all 3180
imp 3181 3161
imp 3182 89
imp 3183 89
imp 916 3184
imp 3185 89
imp 3186 89
imp 901 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3172 3195
all 3196
imp 3197 89
imp 3088 3198
imp 3199 89
imp 3091 3200
all 3201
= 577 51
imp 3203 89
all 3204
imp 3205 89
= 135 0
imp 3207 2653
imp 3206 3208
all 3209
all 3210
all 3211
all 3212
imp 3213 1621
imp 3214 89
imp 3215 89
imp 901 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 1635
all 3225
= 577 732
imp 3227 89
all 3228
imp 3229 89
= 135 51
imp 3231 2653
imp 3230 3232
all 3233
all 3234
all 3235
all 3236
s 732
* 3238 5
s 3239
= 680 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 112
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
imp 3253 89
imp 3237 3254
imp 3255 89
imp 3256 89
imp 901 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 918 732
imp 3266 89
all 3267
imp 3268 89
imp 3269 957
all 3270
all 3271
all 3272
imp 3273 3254
imp 3274 89
imp 3275 89
imp 916 3276
imp 3277 89
imp 3278 89
imp 901 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3265 3287
all 3288
imp 3289 89
imp 3226 3290
imp 3291 89
ind 3091
= 577 903
imp 3294 89
all 3295
imp 3296 89
+ 908 127
= 17 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3297 3303
imp 3304 89
imp 3305 89
imp 984 3306
imp 3307 89
imp 3308 89
imp 916 3309
imp 3310 89
imp 3311 89
imp 901 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
= 1168 903
imp 3321 89
all 3322
imp 3323 89
+ 908 379
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 89
imp 984 3333
imp 3334 89
imp 3335 89
imp 916 3336
imp 3337 89
imp 3338 89
imp 901 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
= 1 112
* 732 17
s 3349
= 577 3350
imp 3351 89
all 3352
imp 3353 89
* 1 3350
+ 3355 127
= 112 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
= 7 3350
imp 3364 89
all 3365
imp 3366 89
+ 3355 5
= 112 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3367 3373
imp 3374 89
= 112 1
imp 3375 3376
imp 3363 3377
* 732 112
s 3379
= 169 3380
imp 3381 89
all 3382
imp 3383 89
* 1 3380
+ 3385 17
= 127 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3384 3391
imp 3392 89
= 7 3380
imp 3394 89
all 3395
imp 3396 89
+ 3385 5
= 127 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3397 3403
imp 3404 89
imp 3405 104
imp 3393 3406
all 3407
= 527 477
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 475 3413
imp 3414 89
= 527 632
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 631 3420
imp 3421 89
imp 3422 104
imp 3415 3423
all 3424
all 3425
all 3426
spec 645 5 3106
spec 3427 1 3428
spec 643 51 3429
spec 3408 17 3430
spec 3378 51 3431
mp 1620 3432 3106
+ 0 51
spec 3 51 3106
= 231 0
imp 3436 89
all 3437
imp 3438 89
imp 3439 1402
= 2 0
imp 3441 89
all 3442
imp 3443 89
= 1404 0
= 1168 735
imp 3446 89
all 3447
imp 3448 89
+ 740 379
= 17 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 3457 89
imp 775 3458
imp 3459 89
imp 3460 89
imp 748 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 1472
imp 3470 89
imp 3471 89
imp 3445 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3444 3486
imp 3487 89
imp 3440 3488
imp 3489 89
+ 0 0
= 3491 0
= 231 51
imp 3493 89
all 3494
imp 3495 89
* 51 17
s 3497
= 231 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 0
= 112 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
imp 3439 191
imp 1463 2156
imp 3513 89
imp 3514 89
imp 3469 3515
imp 3516 89
imp 3517 89
imp 3445 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3444 3532
imp 3533 89
imp 3512 3534
imp 3535 89
+ 0 5
s 3537
+ 3538 1
= 3539 3350
imp 3540 89
all 3541
imp 3542 89
+ 3355 3537
= 112 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3543 3549
imp 3550 89
imp 3536 3551
imp 3511 3552
imp 3492 3553
imp 3496 3554
= 3537 0
* 51 112
s 3557
= 231 3558
imp 3559 89
all 3560
imp 3561 89
* 1 3558
+ 3563 0
= 127 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3562 3569
imp 3570 89
imp 240 191
= 25 0
imp 3573 89
all 3574
imp 3575 89
= 1158 0
imp 3469 2272
imp 3578 89
imp 3579 89
imp 3577 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3576 3594
imp 3595 89
imp 3572 3596
imp 3597 89
= 3539 3380
imp 3599 89
all 3600
imp 3601 89
+ 3385 3537
= 127 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3602 3608
imp 3609 89
imp 3598 3610
imp 3571 3611
imp 3556 3612
imp 3496 3613
all 3614
= 680 2708
imp 3616 89
all 3617
imp 3618 89
+ 2713 112
= 379 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3619 3625
imp 3626 89
* 732 127
s 3628
= 2636 3629
imp 3630 89
all 3631
imp 3632 89
* 1 3629
+ 3634 135
= 379 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3633 3640
imp 3641 89
imp 3598 3642
imp 3627 3643
imp 3556 3644
imp 3496 3645
all 3646
all 3647
spec 3212 0 3106
spec 3648 0 3649
spec 3615 0 3650
spec 3555 51 3651
spec 92 51 3106
mp 3496 3652 3653
add0 0
law 3655
mp 3492 3654 3656
mp 901 3657 3106
spec 1493 0 3106
mp 3490 3658 3659
subst 3375 3434 51 3435 3660
mp 916 3433 3661
refl 17
law 3663
subst 3348 17 51 3662 3664
subst 1635 51 17 3665 3106
intro 3666
mp 1620 3106 3106
intro 3668
intro 3669
mp 3214 3106 3670
intro 3671
dne 3672
mp 1620 3667 3673
intro 3674
mp 3213 3106 3106
intro 3676
intro 3677
mp 3214 3106 3678
intro 3679
dne 3680
mp 3213 3675 3681
intro 3682
mp 3215 3106 3106
intro 3684
intro 3685
mp 3217 3106 3686
intro 3687
dne 3688
mp 3215 3683 3689
intro 3690
mp 901 3106 3106
intro 3692
intro 3693
mp 3217 3106 3694
intro 3695
dne 3696
mp 901 3691 3697
intro 3698
mp 3218 3699 3106
mp 3347 3106 3700
intro 3701
gen 3702
mp 3220 3106 3703
intro 3704
dne 3705
mp 3320 3106 3706
intro 3707
gen 3708
mp 3223 3106 3709
intro 3710
dne 3711
intro 3712
gen 3713
mp 3226 3106 3714
= 577 3240
imp 3716 89
all 3717
imp 3718 89
+ 3245 127
= 17 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3719 3725
imp 3726 89
imp 3727 89
imp 3273 3728
imp 3729 89
imp 3730 89
imp 916 3731
imp 3732 89
imp 3733 89
imp 901 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
= 1168 3240
imp 3743 89
all 3744
imp 3745 89
+ 3245 379
= 17 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3746 3752
imp 3753 89
imp 3754 89
imp 3273 3755
imp 3756 89
imp 3757 89
imp 916 3758
imp 3759 89
imp 3760 89
imp 901 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
= 733 3240
imp 3770 89
all 3771
imp 3772 89
+ 3245 51
= 17 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3773 3779
imp 3780 89
* 3238 17
s 3782
= 577 3783
imp 3784 89
all 3785
imp 3786 89
* 1 3783
+ 3788 127
= 112 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3787 3794
imp 3795 89
= 7 3783
imp 3797 89
all 3798
imp 3799 89
+ 3788 5
= 112 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3800 3806
imp 3807 89
imp 3808 3376
imp 3796 3809
* 3238 112
s 3811
= 169 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 17
= 127 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
= 7 3812
imp 3826 89
all 3827
imp 3828 89
+ 3817 5
= 127 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3829 3835
imp 3836 89
imp 3837 104
imp 3825 3838
all 3839
spec 643 732 3429
spec 3840 17 3841
spec 3810 51 3842
mp 3253 3843 3106
= 733 0
imp 3845 89
all 3846
imp 3847 89
imp 3848 1402
= 2 51
imp 3850 89
all 3851
imp 3852 89
= 1404 51
= 169 51
imp 3855 89
all 3856
imp 3857 89
imp 3858 772
all 3859
all 3860
imp 3861 3333
imp 3862 89
imp 3863 89
imp 748 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 1472
imp 3873 89
imp 3874 89
imp 3854 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3853 3889
imp 3890 89
imp 3849 3891
imp 3892 89
= 231 903
imp 3894 89
all 3895
imp 3896 89
+ 908 0
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3897 3903
imp 3904 89
+ 51 0
= 3906 51
= 733 732
imp 3908 89
all 3909
imp 3910 89
= 231 3350
imp 3912 89
all 3913
imp 3914 89
+ 3355 0
= 112 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3915 3921
imp 3922 89
imp 3848 191
imp 3872 3515
imp 3925 89
imp 3926 89
imp 3854 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3853 3941
imp 3942 89
imp 3924 3943
imp 3944 89
= 3539 3783
imp 3946 89
all 3947
imp 3948 89
+ 3788 3537
= 112 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3949 3955
imp 3956 89
imp 3945 3957
imp 3923 3958
imp 3907 3959
imp 3911 3960
+ 51 5
= 3962 51
= 231 3380
imp 3964 89
all 3965
imp 3966 89
+ 3385 0
= 127 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3967 3973
imp 3974 89
= 733 17
imp 3976 89
all 3977
imp 3978 89
imp 3979 191
= 25 51
imp 3981 89
all 3982
imp 3983 89
= 1158 51
imp 3872 2272
imp 3986 89
imp 3987 89
imp 3985 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 3984 4002
imp 4003 89
imp 3980 4004
imp 4005 89
= 3539 3812
imp 4007 89
all 4008
imp 4009 89
+ 3817 3537
= 127 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4010 4016
imp 4017 89
imp 4006 4018
imp 3975 4019
imp 3963 4020
imp 3911 4021
all 4022
= 680 3629
imp 4024 89
all 4025
imp 4026 89
+ 3634 112
= 379 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4027 4033
imp 4034 89
* 3238 127
s 4036
= 2636 4037
imp 4038 89
all 4039
imp 4040 89
* 1 4037
+ 4042 135
= 379 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4041 4048
imp 4049 89
imp 4006 4050
imp 4035 4051
imp 3963 4052
imp 3911 4053
all 4054
all 4055
spec 3236 51 3106
spec 4056 0 4057
spec 4023 0 4058
spec 3961 51 4059
spec 92 732 3106
mp 3911 4060 4061
add0 51
law 4063
mp 3907 4062 4064
imp 3496 1495
+ 51 112
= 4067 0
imp 3861 3306
imp 4069 89
imp 4070 89
imp 748 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 1552
imp 4080 89
imp 4081 89
imp 3469 4082
imp 4083 89
imp 4084 89
imp 4068 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 3439 4099
imp 4100 89
imp 4066 4101
imp 4102 89
= 3434 51
= 231 732
imp 4105 89
all 4106
imp 4107 89
imp 3496 191
imp 4079 2156
imp 4110 89
imp 4111 89
imp 3469 4112
imp 4113 89
imp 4114 89
imp 4068 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 3439 4129
imp 4130 89
imp 4109 4131
imp 4132 89
imp 4133 3551
imp 3511 4134
imp 4104 4135
imp 4108 4136
= 3537 51
imp 4138 3612
imp 4108 4139
all 4140
imp 4138 3644
imp 4108 4142
all 4143
all 4144
spec 3236 0 3106
spec 4145 0 4146
spec 4141 51 4147
spec 4137 0 4148
+ 51 51
= 4150 732
spec 4106 51 3106
= 1 732
= 1 4150
= 4150 1
s 3906
= 4156 193
refl 4156
law 4158
subst 4157 3906 51 4064 4159
addS 51 0
law 4161
subst 4155 4156 732 4160 4162
refl 4150
law 4164
subst 4154 4150 732 4163 4165
refl 732
law 4167
subst 4153 732 4150 4166 4168
mp 4151 4152 4169
intro 4170
mp 4108 4149 4171
mp 4104 4172 3435
mp 901 4173 3106
imp 244 1495
imp 216 89
all 4176
imp 4177 89
= 1497 0
imp 3469 1555
imp 4180 89
imp 4181 89
imp 4179 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4178 4196
imp 4197 89
imp 4175 4198
imp 4199 89
imp 244 4200
spec 1578 0 3106
spec 4201 51 4202
mp 3496 4203 3653
mp 4103 4174 4204
subst 3375 3491 0 3656 4205
mp 3905 4065 4206
spec 1493 51 3106
mp 3893 4207 4208
subst 3808 3434 51 3435 4209
mp 3781 3844 4210
subst 3348 17 51 4211 3664
s 1404
+ 4213 1
= 4214 3240
imp 4215 89
all 4216
imp 4217 89
+ 3245 1404
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4226 89
imp 3273 4227
imp 4228 89
imp 4229 89
imp 916 4230
imp 4231 89
imp 4232 89
imp 901 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 1635 4241
imp 976 4242
imp 961 1452
imp 4244 89
imp 4245 89
imp 916 4246
imp 4247 89
imp 4248 89
imp 901 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
= 1875 3240
imp 4258 89
all 4259
imp 4260 89
+ 3245 1497
= 17 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4261 4267
imp 4268 89
imp 4269 89
imp 3273 4270
imp 4271 89
imp 4272 89
imp 916 4273
imp 4274 89
imp 4275 89
imp 901 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 1635 4284
imp 4257 4285
all 4286
spec 1906 0 3106
spec 4287 0 4288
spec 4243 51 4289
mp 976 4290 3106
mp 999 4291 3106
subst 3287 3434 51 3435 4292
subst 3287 51 17 4212 4293
intro 4294
mp 3253 3106 3106
intro 4296
intro 4297
mp 3255 3106 4298
intro 4299
dne 4300
mp 3253 4295 4301
intro 4302
mp 3237 3106 3106
intro 4304
intro 4305
mp 3255 3106 4306
intro 4307
dne 4308
mp 3237 4303 4309
intro 4310
mp 3256 3106 3106
intro 4312
intro 4313
mp 3258 3106 4314
intro 4315
dne 4316
mp 3256 4311 4317
intro 4318
mp 3258 3106 3694
intro 4320
dne 4321
mp 901 4319 4322
intro 4323
mp 3259 4324 3106
mp 3769 3106 4325
intro 4326
gen 4327
mp 3261 3106 4328
intro 4329
dne 4330
mp 3742 3106 4331
intro 4332
gen 4333
mp 3264 3106 4334
intro 4335
dne 4336
intro 4337
gen 4338
mp 3289 3715 4339
intro 4340
mp 3292 3293 4341
mp 3088 3106 3106
intro 4343
intro 4344
mp 3090 3106 4345
intro 4346
dne 4347
mp 3088 3106 4348
= 577 1169
imp 4350 89
all 4351
imp 4352 89
imp 4353 2654
all 4354
all 4355
all 4356
all 4357
imp 4358 1850
imp 4359 89
imp 4360 89
imp 901 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
= 169 168
imp 4372 89
all 4373
imp 4374 89
= 8 298
imp 4376 89
all 4377
imp 4378 89
imp 2587 2926
all 4380
all 4381
all 4382
all 4383
imp 4384 832
imp 4385 89
imp 4386 89
imp 901 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4379 4398
spec 2675 5 3106
spec 4399 6 4400
spec 92 6 3106
mp 4375 4401 4402
= 918 3133
imp 4404 89
all 4405
imp 4406 89
imp 4407 957
all 4408
all 4409
all 4410
s 1088
* 4412 5
s 4413
= 577 4414
imp 4415 89
all 4416
imp 4417 89
* 1 4414
+ 4419 127
= 17 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4418 4425
imp 4426 89
imp 4427 89
imp 4411 4428
imp 4429 89
imp 4430 89
imp 916 4431
imp 4432 89
imp 4433 89
imp 901 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
= 680 2969
imp 4443 89
all 4444
imp 4445 89
+ 2974 112
= 17 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4446 4452
imp 4453 89
imp 4454 89
imp 2966 4455
imp 4456 89
imp 4457 89
imp 901 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
= 918 917
imp 4469 89
all 4470
imp 4471 89
= 8 855
imp 4473 89
all 4474
imp 4475 89
= 135 2049
imp 4477 2653
imp 2587 4478
all 4479
all 4480
all 4481
all 4482
imp 4483 832
imp 4484 89
imp 4485 89
imp 901 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4476 4497
spec 2675 168 3106
spec 4498 756 4499
spec 92 756 3106
mp 4472 4500 4501
s 2458
= 918 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 957
all 4508
all 4509
all 4510
= 1168 3008
imp 4512 89
all 4513
imp 4514 89
+ 3013 379
= 17 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4515 4521
imp 4522 89
imp 4523 89
imp 4511 4524
imp 4525 89
imp 4526 89
imp 916 4527
imp 4528 89
imp 4529 89
imp 901 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
= 918 2885
imp 4539 89
all 4540
imp 4541 89
imp 4542 957
all 4543
all 4544
all 4545
s 3173
* 4547 5
s 4548
= 680 4549
imp 4550 89
all 4551
imp 4552 89
* 1 4549
+ 4554 112
= 17 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 4553 4560
imp 4561 89
imp 4562 89
imp 4546 4563
imp 4564 89
imp 4565 89
imp 916 4566
imp 4567 89
imp 4568 89
imp 901 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 3005 4524
imp 4578 89
imp 4579 89
imp 901 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
= 577 1724
imp 4589 89
all 4590
imp 4591 89
+ 1729 127
= 17 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4592 4598
imp 4599 89
imp 4600 89
imp 2931 4601
imp 4602 89
imp 4603 89
imp 901 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
= 577 2014
imp 4613 89
all 4614
imp 4615 89
= 135 1197
imp 4617 2653
imp 4616 4618
all 4619
all 4620
all 4621
all 4622
* 1639 5
s 4624
= 1168 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 379
= 17 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4629 4636
imp 4637 89
imp 4638 89
imp 4623 4639
imp 4640 89
imp 4641 89
imp 901 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
= 577 2195
imp 4651 89
all 4652
imp 4653 89
imp 4654 4478
all 4655
all 4656
all 4657
all 4658
* 3173 5
s 4660
= 577 4661
imp 4662 89
all 4663
imp 4664 89
* 1 4661
+ 4666 127
= 17 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4665 4672
imp 4673 89
imp 4674 89
imp 4659 4675
imp 4676 89
imp 4677 89
imp 901 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
s 2195
= 577 4687
imp 4688 89
all 4689
imp 4690 89
= 135 2125
imp 4692 2653
imp 4691 4693
all 4694
all 4695
all 4696
all 4697
imp 4698 4563
imp 4699 89
imp 4700 89
imp 901 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 2901
imp 4686 4710
imp 4650 4711
= 577 1328
imp 4713 89
all 4714
imp 4715 89
= 135 1160
imp 4717 2653
imp 4716 4718
all 4719
all 4720
all 4721
all 4722
+ 844 1
* 1075 5
s 4725
= 4724 4726
imp 4727 89
all 4728
imp 4729 89
* 1 4726
+ 4731 527
= 17 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4730 4737
imp 4738 89
imp 4739 89
imp 4723 4740
imp 4741 89
imp 4742 89
imp 901 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
s 1328
= 577 4752
imp 4753 89
all 4754
imp 4755 89
= 135 2014
imp 4757 2653
imp 4756 4758
all 4759
all 4760
all 4761
all 4762
* 3133 5
s 4764
= 577 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 127
= 17 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
imp 4778 89
imp 4763 4779
imp 4780 89
imp 4781 89
imp 901 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
s 4752
= 577 4791
imp 4792 89
all 4793
imp 4794 89
= 135 2195
imp 4796 2653
imp 4795 4797
all 4798
all 4799
all 4800
all 4801
s 3133
* 4803 5
s 4804
= 680 4805
imp 4806 89
all 4807
imp 4808 89
* 1 4805
+ 4810 112
= 17 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4809 4816
imp 4817 89
imp 4818 89
imp 4802 4819
imp 4820 89
imp 4821 89
imp 901 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
= 1 135
imp 4830 4831
imp 4790 4832
imp 4751 4833
all 4834
= 577 1291
imp 4836 89
all 4837
imp 4838 89
= 135 1327
imp 4840 2653
imp 4839 4841
all 4842
all 4843
all 4844
all 4845
= 1168 2460
imp 4847 89
all 4848
imp 4849 89
+ 2465 379
= 17 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4850 4856
imp 4857 89
imp 4858 89
imp 4846 4859
imp 4860 89
imp 4861 89
imp 901 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
= 577 2815
imp 4871 89
all 4872
imp 4873 89
= 135 1328
imp 4875 2653
imp 4874 4876
all 4877
all 4878
all 4879
all 4880
* 4503 5
s 4882
= 577 4883
imp 4884 89
all 4885
imp 4886 89
* 1 4883
+ 4888 127
= 17 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4887 4894
imp 4895 89
imp 4896 89
imp 4881 4897
imp 4898 89
imp 4899 89
imp 901 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
s 2815
= 577 4909
imp 4910 89
all 4911
imp 4912 89
= 135 4752
imp 4914 2653
imp 4913 4915
all 4916
all 4917
all 4918
all 4919
s 4503
* 4921 5
s 4922
= 680 4923
imp 4924 89
all 4925
imp 4926 89
* 1 4923
+ 4928 112
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4927 4934
imp 4935 89
imp 4936 89
imp 4920 4937
imp 4938 89
imp 4939 89
imp 901 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 2901
imp 4908 4949
imp 4870 4950
all 4951
all 4952
spec 3039 112 3106
spec 4953 5 4954
spec 4835 1 4955
spec 4712 17 4956
mp 4612 4957 3106
mp 4466 4958 3106
mp 4588 4959 3106
subst 3348 17 8 4960 3664
= 918 2458
imp 4962 89
all 4963
imp 4964 89
imp 4965 957
all 4966
all 4967
all 4968
imp 4969 4455
imp 4970 89
imp 4971 89
imp 916 4972
imp 4973 89
imp 4974 89
imp 901 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 1721 4601
imp 4984 89
imp 4985 89
imp 916 4986
imp 4987 89
imp 4988 89
imp 901 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
= 918 2049
imp 4998 89
all 4999
imp 5000 89
imp 5001 957
all 5002
all 5003
all 5004
imp 5005 4639
imp 5006 89
imp 5007 89
imp 916 5008
imp 5009 89
imp 5010 89
imp 901 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
= 918 2125
imp 5020 89
all 5021
imp 5022 89
imp 5023 957
all 5024
all 5025
all 5026
= 680 4661
imp 5028 89
all 5029
imp 5030 89
+ 4666 112
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5031 5037
imp 5038 89
imp 5039 89
imp 5027 5040
imp 5041 89
imp 5042 89
imp 916 5043
imp 5044 89
imp 5045 89
imp 901 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
s 1158
+ 5055 1
= 5056 4549
imp 5057 89
all 5058
imp 5059 89
+ 4554 1158
= 17 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5060 5066
imp 5067 89
imp 5068 89
imp 4546 5069
imp 5070 89
imp 5071 89
imp 916 5072
imp 5073 89
imp 5074 89
imp 901 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5054 5083
imp 5019 5084
= 918 2014
imp 5086 89
all 5087
imp 5088 89
imp 5089 957
all 5090
all 5091
all 5092
= 577 4726
imp 5094 89
all 5095
imp 5096 89
+ 4731 127
= 17 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5097 5103
imp 5104 89
imp 5105 89
imp 5093 5106
imp 5107 89
imp 5108 89
imp 916 5109
imp 5110 89
imp 5111 89
imp 901 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
= 918 2195
imp 5121 89
all 5122
imp 5123 89
imp 5124 957
all 5125
all 5126
all 5127
= 680 4765
imp 5129 89
all 5130
imp 5131 89
+ 4770 112
= 17 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
imp 5140 89
imp 5128 5141
imp 5142 89
imp 5143 89
imp 916 5144
imp 5145 89
imp 5146 89
imp 901 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
= 918 4687
imp 5156 89
all 5157
imp 5158 89
imp 5159 957
all 5160
all 5161
all 5162
= 1875 4805
imp 5164 89
all 5165
imp 5166 89
+ 4810 1497
= 17 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5167 5173
imp 5174 89
imp 5175 89
imp 5163 5176
imp 5177 89
imp 5178 89
imp 916 5179
imp 5180 89
imp 5181 89
imp 901 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5155 5190
imp 5120 5191
all 5192
spec 1906 298 3106
spec 5193 5 5194
spec 5085 1 5195
= 680 4625
imp 5197 89
all 5198
imp 5199 89
+ 4630 112
= 17 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5200 5206
imp 5207 89
imp 5208 89
imp 4623 5209
imp 5210 89
imp 5211 89
imp 901 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5005 5209
imp 5221 89
imp 5222 89
imp 916 5223
imp 5224 89
imp 5225 89
imp 901 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5220 5234
all 5235
imp 4659 5040
imp 5237 89
imp 5238 89
imp 901 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 5054
all 5248
imp 5249 89
imp 5236 5250
mp 5236 3106 3106
intro 5252
intro 5253
mp 5251 3106 5254
intro 5255
dne 5256
spec 5235 5 5257
mp 4612 5258 3106
mp 4997 5196 5259
mp 5249 3106 3106
intro 5261
intro 5262
mp 5251 3106 5263
intro 5264
dne 5265
spec 5248 1 5266
mp 4466 5267 3106
mp 4983 5260 5268
subst 4577 8 17 4961 5269
mp 4538 3106 5270
intro 5271
gen 5272
mp 4468 4502 5273
intro 5274
dne 5275
mp 4442 3106 5276
intro 5277
gen 5278
mp 4371 4403 5279
intro 5280
dne 5281
intro 5282
gen 5283
mp 3197 4349 5284
intro 5285
intro 5286
gen 5287
mp 3202 4342 5288
mp 3092 3132 5289
intro 5290
+ 112 17
= 5 5292
= 17 1497
= 4724 4765
imp 5295 89
all 5296
imp 5297 89
+ 4770 527
= 17 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5298 5304
imp 5305 89
imp 5306 89
imp 4763 5307
imp 5308 89
imp 5309 89
imp 901 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
= 112 2223
+ 527 379
= 127 5319
imp 2816 2653
imp 2814 5321
all 5322
all 5323
all 5324
all 5325
s 2885
* 5327 5
s 5328
= 1268 5329
imp 5330 89
all 5331
imp 5332 89
* 1 5329
+ 5334 534
= 17 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5333 5340
imp 5341 89
imp 5342 89
imp 5326 5343
imp 5344 89
imp 5345 89
imp 901 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
+ 534 527
= 379 5354
+ 705 534
= 527 5356
* 2195 127
s 5358
= 7 5359
imp 5360 89
all 5361
imp 5362 89
* 1 5359
+ 5364 5
= 379 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5363 5370
imp 5371 89
imp 5372 89
all 5373
= 7 396
imp 5375 89
all 5376
imp 5377 89
* 1 396
+ 5379 5
= 527 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
= 534 333
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 322 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
all 5400
spec 350 112 3106
spec 5401 17 5402
spec 5390 1169 5403
+ 794 705
= 534 5405
* 4791 112
s 5407
= 7 5408
imp 5409 89
all 5410
imp 5411 89
* 1 5408
+ 5413 5
= 127 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
imp 5421 89
all 5422
imp 818 89
all 5424
imp 5425 89
= 527 333
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 322 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
all 5436
spec 350 17 3106
spec 5437 5 5438
spec 5426 2125 5439
+ 1197 794
= 705 5441
+ 1160 1
= 794 5443
+ 5 51
= 1 1197
+ 17 51
s 5447
+ 5448 1
* 4791 379
s 5450
= 5449 5451
imp 5452 89
all 5453
imp 5454 89
* 1 5451
+ 5456 5447
= 527 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5455 5462
imp 5463 89
+ 2049 1
= 5465 5451
imp 5466 89
all 5467
imp 5468 89
+ 5456 1197
= 527 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5469 5475
imp 5476 89
+ 2014 1
* 4909 527
s 5479
= 5478 5480
imp 5481 89
all 5482
imp 5483 89
* 1 5480
+ 5485 1160
= 534 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5484 5491
imp 5492 89
= 7 5480
imp 5494 89
all 5495
imp 5496 89
+ 5485 5
= 534 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5497 5503
imp 5504 89
= 1197 1
imp 5505 5506
imp 5493 5507
* 2810 534
s 5509
= 169 5510
imp 5511 89
all 5512
imp 5513 89
* 1 5510
+ 5515 17
= 705 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5514 5521
imp 5522 89
= 7 5510
imp 5524 89
all 5525
imp 5526 89
+ 5515 5
= 705 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5527 5533
imp 5534 89
imp 5535 104
imp 5523 5536
all 5537
* 298 705
s 5539
= 169 5540
imp 5541 89
all 5542
imp 5543 89
* 1 5540
+ 5545 17
= 794 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5544 5551
imp 5552 89
= 7 5540
imp 5554 89
all 5555
imp 5556 89
+ 5545 5
= 794 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5557 5563
imp 5564 89
imp 5565 104
imp 5553 5566
all 5567
all 5568
= 1197 477
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 475 5574
imp 5575 89
= 1197 632
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 631 5581
imp 5582 89
imp 5583 104
imp 5576 5584
all 5585
all 5586
all 5587
spec 645 379 3106
spec 5588 127 5589
spec 5569 2195 5590
spec 5538 794 5591
spec 5508 5445 5592
mp 5477 5593 3106
+ 4752 1
= 5595 0
imp 5596 89
all 5597
imp 5598 89
imp 5599 1402
= 2 1328
imp 5601 89
all 5602
imp 5603 89
s 1282
= 1404 5605
v n20
s 5607
= 169 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 772
all 5613
all 5614
v n18
s 5616
s 5617
* 5618 5
s 5619
= 1168 5620
imp 5621 89
all 5622
imp 5623 89
* 1 5620
+ 5625 379
= 17 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5624 5631
imp 5632 89
imp 5633 89
imp 5615 5634
imp 5635 89
imp 5636 89
imp 748 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 1472
imp 5646 89
imp 5647 89
imp 5606 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5604 5662
imp 5663 89
imp 5600 5664
imp 5665 89
* 4752 379
s 5667
= 169 5668
imp 5669 89
all 5670
imp 5671 89
* 1 5668
+ 5673 17
= 527 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5672 5679
imp 5680 89
+ 2014 0
= 5682 2014
= 5595 4752
imp 5684 89
all 5685
imp 5686 89
+ 2815 1
= 5688 2815
imp 5689 89
all 5690
imp 5691 89
+ 1328 0
= 5693 1328
* 2815 527
s 5695
= 680 5696
imp 5697 89
all 5698
imp 5699 89
* 1 5696
+ 5701 112
= 534 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5700 5707
imp 5708 89
= 5688 0
imp 5710 89
all 5711
imp 5712 89
imp 5713 191
= 2 1291
imp 5715 89
all 5716
imp 5717 89
v n16
s 5719
= 1404 5720
v n21
s 5722
= 169 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 772
all 5728
all 5729
v n19
s 5731
s 5732
* 5733 5
s 5734
= 1168 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 379
= 17 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
imp 5748 89
imp 5730 5749
imp 5750 89
imp 5751 89
imp 748 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 3515
imp 5761 89
imp 5762 89
imp 5721 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5718 5777
imp 5778 89
imp 5714 5779
imp 5780 89
= 2636 5480
imp 5782 89
all 5783
imp 5784 89
+ 5485 135
= 534 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5785 5791
imp 5792 89
imp 5781 5793
imp 5709 5794
imp 5694 5795
imp 5692 5796
+ 2766 1
= 5798 2766
imp 5799 89
all 5800
imp 5801 89
+ 1291 5
= 5803 1291
* 2766 534
s 5805
= 577 5806
imp 5807 89
all 5808
imp 5809 89
* 1 5806
+ 5811 127
= 705 5812
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 5810 5817
imp 5818 89
= 5798 17
imp 5820 89
all 5821
imp 5822 89
imp 5823 191
= 25 2722
imp 5825 89
all 5826
imp 5827 89
v n17
s 5829
= 1158 5830
v n22
s 5832
= 169 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 772
all 5838
all 5839
s 5608
* 5841 5
s 5842
= 1168 5843
imp 5844 89
all 5845
imp 5846 89
* 1 5843
+ 5848 379
= 17 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5847 5854
imp 5855 89
imp 5856 89
imp 5840 5857
imp 5858 89
imp 5859 89
imp 748 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 2272
imp 5869 89
imp 5870 89
imp 5831 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5828 5885
imp 5886 89
imp 5824 5887
imp 5888 89
+ 127 5
s 5890
+ 5891 1
= 5892 5510
imp 5893 89
all 5894
imp 5895 89
+ 5515 5890
= 705 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5896 5902
imp 5903 89
imp 5889 5904
imp 5819 5905
imp 5804 5906
imp 5802 5907
all 5908
s 5605
+ 5910 1
= 5911 5910
imp 5912 89
all 5913
imp 5914 89
+ 2722 5
= 5916 2722
* 5910 705
s 5918
= 680 5919
imp 5920 89
all 5921
imp 5922 89
* 1 5919
+ 5924 112
= 794 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5923 5930
imp 5931 89
= 5911 17
imp 5933 89
all 5934
imp 5935 89
imp 5936 191
= 25 5605
imp 5938 89
all 5939
imp 5940 89
= 1158 5617
v n23
s 5943
= 169 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 772
all 5949
all 5950
s 5723
* 5952 5
s 5953
= 1168 5954
imp 5955 89
all 5956
imp 5957 89
* 1 5954
+ 5959 379
= 17 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 5958 5965
imp 5966 89
imp 5967 89
imp 5951 5968
imp 5969 89
imp 5970 89
imp 748 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 2272
imp 5980 89
imp 5981 89
imp 5942 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5941 5996
imp 5997 89
imp 5937 5998
imp 5999 89
s 5910
* 6001 705
s 6002
= 2636 6003
imp 6004 89
all 6005
imp 6006 89
* 1 6003
+ 6008 135
= 794 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6007 6014
imp 6015 89
imp 6000 6016
imp 5932 6017
imp 5917 6018
imp 5915 6019
all 6020
all 6021
s 5720
= 577 6023
imp 6024 89
all 6025
imp 6026 89
= 135 5605
* 576 794
s 6029
= 680 6030
imp 6031 89
all 6032
imp 6033 89
* 1 6030
+ 6035 112
= 1197 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6034 6041
imp 6042 89
* 855 794
s 6044
= 2636 6045
imp 6046 89
all 6047
imp 6048 89
* 1 6045
+ 6050 135
= 1197 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6049 6056
imp 6057 89
imp 2634 6058
imp 6043 6059
imp 6028 6060
imp 6027 6061
all 6062
all 6063
all 6064
spec 6065 2014 3106
spec 6022 5 6066
spec 5909 0 6067
spec 5797 51 6068
spec 92 2195 3106
mp 5687 6069 6070
= 5693 1
+ 51 1160
= 1 1328
= 1328 1
+ 1160 51
+ 1327 1
+ 1 1327
= 6077 6078
spec 15 1160 3106
spec 6079 51 6080
+ 1327 51
= 1 6082
= 6082 1
+ 1160 0
s 6085
+ 1327 0
s 6087
= 6088 193
add0 1160
law 6090
refl 6086
law 6092
subst 6089 6085 1160 6091 6093
addS 1160 0
law 6095
subst 6084 6086 2014 6094 6096
refl 6076
law 6098
subst 6083 6076 2014 6097 6099
subst 6075 6076 6073 6081 6100
refl 2014
law 6102
subst 6074 2014 6073 6101 6103
+ 6073 0
add0 6073
law 6106
+ 1 0
= 5693 6108
refl 5682
law 6110
subst 6109 2014 6073 6101 6111
subst 6072 6105 6073 6107 6112
subst 6072 6073 2014 6104 6113
mp 5683 6071 6114
mp 5681 6115 3106
spec 1493 2014 3106
mp 5666 6116 6117
mp 5464 5594 6118
refl 794
law 6120
subst 5446 794 5445 6119 6121
+ 1160 5447
= 1 6123
+ 1 51
= 1 794
s 5445
+ 6127 1
s 4791
* 6129 112
s 6130
= 6128 6131
imp 6132 89
all 6133
imp 6134 89
* 1 6131
+ 6136 5445
= 127 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6135 6142
imp 6143 89
+ 1169 1
= 6145 6131
imp 6146 89
all 6147
imp 6148 89
+ 6136 794
= 127 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6149 6155
imp 6156 89
s 4909
* 6158 127
s 6159
= 5465 6160
imp 6161 89
all 6162
imp 6163 89
* 1 6160
+ 6165 1197
= 379 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6164 6171
imp 6172 89
= 7 6160
imp 6174 89
all 6175
imp 6176 89
+ 6165 5
= 379 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6177 6183
imp 6184 89
= 794 1
imp 6185 6186
imp 6173 6187
s 2810
* 6189 379
s 6190
= 169 6191
imp 6192 89
all 6193
imp 6194 89
* 1 6191
+ 6196 17
= 527 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6195 6202
imp 6203 89
= 7 6191
imp 6205 89
all 6206
imp 6207 89
+ 6196 5
= 527 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6208 6214
imp 6215 89
imp 6216 104
imp 6204 6217
all 6218
* 298 527
s 6220
= 169 6221
imp 6222 89
all 6223
imp 6224 89
* 1 6221
+ 6226 17
= 534 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6225 6232
imp 6233 89
= 7 6221
imp 6235 89
all 6236
imp 6237 89
+ 6226 5
= 534 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6238 6244
imp 6245 89
imp 6246 104
imp 6234 6247
all 6248
all 6249
= 705 477
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 475 6255
imp 6256 89
= 705 632
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 631 6262
imp 6263 89
imp 6264 104
imp 6257 6265
all 6266
all 6267
all 6268
spec 645 112 3106
spec 6269 17 6270
spec 6250 4687 6271
spec 6219 705 6272
spec 6188 6125 6273
mp 6157 6274 3106
+ 4791 1
= 6276 0
imp 6277 89
all 6278
imp 6279 89
imp 6280 1402
= 2 4752
imp 6282 89
all 6283
imp 6284 89
= 1404 5910
= 169 5841
imp 6287 89
all 6288
imp 6289 89
imp 6290 772
all 6291
all 6292
s 5618
* 6294 5
s 6295
= 1168 6296
imp 6297 89
all 6298
imp 6299 89
* 1 6296
+ 6301 379
= 17 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6300 6307
imp 6308 89
imp 6309 89
imp 6293 6310
imp 6311 89
imp 6312 89
imp 748 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 1472
imp 6322 89
imp 6323 89
imp 6286 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6285 6338
imp 6339 89
imp 6281 6340
imp 6341 89
+ 2195 0
= 6343 2195
= 6276 4791
imp 6345 89
all 6346
imp 6347 89
+ 4909 1
= 6349 4909
imp 6350 89
all 6351
imp 6352 89
+ 4752 0
= 6354 4752
* 4909 127
s 6356
= 169 6357
imp 6358 89
all 6359
imp 6360 89
* 1 6357
+ 6362 17
= 379 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6361 6368
imp 6369 89
= 6349 0
imp 6371 89
all 6372
imp 6373 89
imp 6374 191
= 2 2815
imp 6376 89
all 6377
imp 6378 89
= 1404 6023
= 169 5952
imp 6381 89
all 6382
imp 6383 89
imp 6384 772
all 6385
all 6386
s 5733
* 6388 5
s 6389
= 1168 6390
imp 6391 89
all 6392
imp 6393 89
* 1 6390
+ 6395 379
= 17 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6394 6401
imp 6402 89
imp 6403 89
imp 6387 6404
imp 6405 89
imp 6406 89
imp 748 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 3515
imp 6416 89
imp 6417 89
imp 6380 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6379 6432
imp 6433 89
imp 6375 6434
imp 6435 89
= 939 6160
imp 6437 89
all 6438
imp 6439 89
+ 6165 18
= 379 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6440 6446
imp 6447 89
imp 6436 6448
imp 6370 6449
imp 6355 6450
imp 6353 6451
+ 2810 1
= 6453 2810
imp 6454 89
all 6455
imp 6456 89
+ 2815 5
= 6458 2815
* 2810 379
s 6460
= 680 6461
imp 6462 89
all 6463
imp 6464 89
* 1 6461
+ 6466 112
= 527 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6465 6472
imp 6473 89
= 6453 17
imp 6475 89
all 6476
imp 6477 89
imp 6478 191
= 25 2766
imp 6480 89
all 6481
imp 6482 89
s 5830
= 1158 6484
s 5833
= 169 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 772
all 6491
all 6492
s 5841
* 6494 5
s 6495
= 1168 6496
imp 6497 89
all 6498
imp 6499 89
* 1 6496
+ 6501 379
= 17 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 6500 6507
imp 6508 89
imp 6509 89
imp 6493 6510
imp 6511 89
imp 6512 89
imp 748 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 2272
imp 6522 89
imp 6523 89
imp 6485 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6483 6538
imp 6539 89
imp 6479 6540
imp 6541 89
= 2636 6191
imp 6543 89
all 6544
imp 6545 89
+ 6196 135
= 527 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6546 6552
imp 6553 89
imp 6542 6554
imp 6474 6555
imp 6459 6556
imp 6457 6557
all 6558
+ 6001 1
= 6560 6001
imp 6561 89
all 6562
imp 6563 89
+ 2766 5
= 6565 2766
* 6001 527
s 6567
= 680 6568
imp 6569 89
all 6570
imp 6571 89
* 1 6568
+ 6573 112
= 534 6574
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 6572 6579
imp 6580 89
= 6560 17
imp 6582 89
all 6583
imp 6584 89
imp 6585 191
= 25 5910
imp 6587 89
all 6588
imp 6589 89
= 1158 5618
s 5944
= 169 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 772
all 6597
all 6598
s 5952
* 6600 5
s 6601
= 1168 6602
imp 6603 89
all 6604
imp 6605 89
* 1 6602
+ 6607 379
= 17 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6606 6613
imp 6614 89
imp 6615 89
imp 6599 6616
imp 6617 89
imp 6618 89
imp 748 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 2272
imp 6628 89
imp 6629 89
imp 6591 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6590 6644
imp 6645 89
imp 6586 6646
imp 6647 89
s 6001
* 6649 527
s 6650
= 2636 6651
imp 6652 89
all 6653
imp 6654 89
* 1 6651
+ 6656 135
= 534 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6655 6662
imp 6663 89
imp 6648 6664
imp 6581 6665
imp 6566 6666
imp 6564 6667
all 6668
all 6669
s 6023
= 577 6671
imp 6672 89
all 6673
imp 6674 89
= 135 5910
* 576 534
s 6677
= 680 6678
imp 6679 89
all 6680
imp 6681 89
* 1 6678
+ 6683 112
= 705 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6682 6689
imp 6690 89
* 855 534
s 6692
= 2636 6693
imp 6694 89
all 6695
imp 6696 89
* 1 6693
+ 6698 135
= 705 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6697 6704
imp 6705 89
imp 2634 6706
imp 6691 6707
imp 6676 6708
imp 6675 6709
all 6710
all 6711
all 6712
spec 6713 2195 3106
spec 6670 1 6714
spec 6559 0 6715
spec 6452 51 6716
spec 92 4687 3106
mp 6348 6717 6718
= 6354 1
+ 51 6073
= 1 4752
= 4752 1
+ 6073 51
+ 51 1327
+ 6725 51
= 6726 1
+ 51 6076
+ 51 6082
= 6729 231
refl 6728
law 6731
subst 6730 6076 6073 6081 6732
+ 6725 1
+ 51 6077
= 6734 6735
+ 3962 1
+ 51 8
= 6737 6738
all 6739
spec 23 51 3106
spec 6740 1160 6741
spec 6736 51 6742
subst 6727 6728 6721 6733 6743
s 6073
= 1 6726
s 6105
+ 6725 0
s 6748
= 6749 193
refl 6747
law 6751
subst 6750 6105 6073 6107 6752
addS 6073 0
law 6754
subst 6727 6747 6745 6753 6755
refl 6724
law 6757
subst 6746 6724 6745 6756 6758
= 4752 193
refl 2195
law 6761
subst 6760 2014 6073 6101 6762
subst 6723 6745 6724 6759 6763
subst 6723 6724 6721 6744 6764
subst 6722 2195 6721 6765 6762
+ 6721 0
add0 6721
law 6768
= 6354 6108
refl 6343
law 6771
subst 6770 2195 6721 6765 6772
subst 6720 6767 6721 6769 6773
subst 6720 6721 2195 6766 6774
mp 6344 6719 6775
mp 5421 6776 3106
spec 1493 2195 3106
mp 6342 6777 6778
mp 6144 6275 6779
refl 705
law 6781
subst 6126 705 6125 6780 6782
= 6125 6123
+ 1197 5
= 1 5
* 4752 534
s 6787
= 5478 6788
imp 6789 89
all 6790
imp 6791 89
* 1 6788
+ 6793 1160
= 705 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6792 6799
imp 6800 89
all 6713
all 6065
= 577 5720
imp 6804 89
all 6805
imp 6806 89
= 135 1282
* 576 1160
s 6809
= 680 6810
imp 6811 89
all 6812
imp 6813 89
* 1 6810
+ 6815 112
= 1327 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6814 6821
imp 6822 89
* 855 1160
s 6824
= 2636 6825
imp 6826 89
all 6827
imp 6828 89
* 1 6825
+ 6830 135
= 1327 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6829 6836
imp 6837 89
imp 2634 6838
imp 6823 6839
imp 6808 6840
imp 6807 6841
all 6842
all 6843
all 6844
all 6845
* 51 379
s 6847
= 231 6848
imp 6849 89
all 6850
imp 6851 89
* 1 6848
+ 6853 0
= 527 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6852 6859
imp 6860 89
* 51 534
s 6862
= 231 6863
imp 6864 89
all 6865
imp 6866 89
* 1 6863
+ 6868 0
= 705 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 6867 6874
imp 6875 89
= 577 5830
imp 6877 89
all 6878
imp 6879 89
= 135 5719
imp 6881 2759
imp 6880 6882
all 6883
all 6884
all 6885
all 6886
= 577 6484
imp 6888 89
all 6889
imp 6890 89
= 135 5720
imp 6892 2803
imp 6891 6893
all 6894
all 6895
all 6896
all 6897
s 6484
= 577 6899
imp 6900 89
all 6901
imp 6902 89
= 135 6023
imp 6904 2848
imp 6903 6905
all 6906
all 6907
all 6908
all 6909
+ 1328 1
* 2815 705
s 6912
= 6911 6913
imp 6914 89
all 6915
imp 6916 89
* 1 6913
+ 6918 1327
= 794 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 6917 6924
imp 6925 89
= 7 6357
imp 6927 89
all 6928
imp 6929 89
+ 6362 5
= 379 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6930 6936
imp 6937 89
+ 1160 17
= 1 6939
imp 6938 6940
imp 5709 6941
imp 6926 6942
imp 6910 6943
imp 6898 6944
imp 6887 6945
imp 2721 6946
imp 2706 6947
imp 2691 6948
* 51 794
s 6950
= 231 6951
imp 6952 89
all 6953
imp 6954 89
* 1 6951
+ 6956 0
= 1197 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6955 6962
imp 6963 89
= 577 5617
imp 6965 89
all 6966
imp 6967 89
= 135 5829
* 576 1290
s 6970
= 680 6971
imp 6972 89
all 6973
imp 6974 89
* 1 6971
+ 6976 112
= 1319 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6975 6982
imp 6983 89
* 855 1290
s 6985
= 2636 6986
imp 6987 89
all 6988
imp 6989 89
* 1 6986
+ 6991 135
= 1319 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6990 6997
imp 6998 89
imp 2634 6999
imp 6984 7000
imp 6969 7001
imp 6968 7002
all 7003
all 7004
all 7005
all 7006
= 577 5618
imp 7008 89
all 7009
imp 7010 89
= 135 5830
imp 7012 6840
imp 7011 7013
all 7014
all 7015
all 7016
all 7017
= 577 6294
imp 7019 89
all 7020
imp 7021 89
= 135 6484
imp 7023 6060
imp 7022 7024
all 7025
all 7026
all 7027
all 7028
+ 1291 1
* 2766 794
s 7031
= 7030 7032
imp 7033 89
all 7034
imp 7035 89
* 1 7032
+ 7037 1290
= 1197 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7036 7043
imp 7044 89
= 169 5806
imp 7046 89
all 7047
imp 7048 89
+ 5811 17
= 705 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7049 7055
imp 7056 89
= 7 6461
imp 7058 89
all 7059
imp 7060 89
+ 6466 5
= 527 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7061 7067
imp 7068 89
+ 1327 5
= 1 7070
imp 7069 7071
imp 7057 7072
imp 7045 7073
imp 7029 7074
imp 7018 7075
imp 7007 7076
imp 6861 7077
imp 6876 7078
imp 6964 7079
all 7080
* 51 1197
s 7082
= 231 7083
imp 7084 89
all 7085
imp 7086 89
* 1 7083
+ 7088 0
= 1160 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7087 7094
imp 7095 89
= 577 5732
imp 7097 89
all 7098
imp 7099 89
= 135 5616
* 576 1319
s 7102
= 680 7103
imp 7104 89
all 7105
imp 7106 89
* 1 7103
+ 7108 112
= 1282 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7107 7114
imp 7115 89
* 855 1319
s 7117
= 2636 7118
imp 7119 89
all 7120
imp 7121 89
* 1 7118
+ 7123 135
= 1282 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7122 7129
imp 7130 89
imp 2634 7131
imp 7116 7132
imp 7101 7133
imp 7100 7134
all 7135
all 7136
all 7137
all 7138
= 577 5733
imp 7140 89
all 7141
imp 7142 89
= 135 5617
imp 7144 2759
imp 7143 7145
all 7146
all 7147
all 7148
all 7149
= 577 6388
imp 7151 89
all 7152
imp 7153 89
= 135 5618
imp 7155 2803
imp 7154 7156
all 7157
all 7158
all 7159
all 7160
* 5910 1197
s 7162
= 680 7163
imp 7164 89
all 7165
imp 7166 89
* 1 7163
+ 7168 112
= 1160 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7167 7174
imp 7175 89
= 169 5919
imp 7177 89
all 7178
imp 7179 89
+ 5924 17
= 794 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7180 7186
imp 7187 89
= 7 6568
imp 7189 89
all 7190
imp 7191 89
+ 6573 5
= 534 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7192 7198
imp 7199 89
imp 7200 2901
imp 7188 7201
imp 7176 7202
imp 7161 7203
imp 7150 7204
imp 7139 7205
imp 2706 7206
imp 2691 7207
imp 7096 7208
all 7209
all 7210
* 51 1160
s 7212
= 231 7213
imp 7214 89
all 7215
imp 7216 89
* 1 7213
+ 7218 0
= 1327 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7217 7224
imp 7225 89
= 705 2714
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 2712 7231
imp 7232 89
= 577 5608
imp 7234 89
all 7235
imp 7236 89
= 135 5731
* 576 1282
s 7239
= 680 7240
imp 7241 89
all 7242
imp 7243 89
* 1 7240
+ 7245 112
= 5719 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7244 7251
imp 7252 89
* 855 1282
s 7254
= 2636 7255
imp 7256 89
all 7257
imp 7258 89
* 1 7255
+ 7260 135
= 5719 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
imp 2634 7268
imp 7253 7269
imp 7238 7270
imp 7237 7271
all 7272
all 7273
all 7274
all 7275
= 577 5841
imp 7277 89
all 7278
imp 7279 89
= 135 5732
imp 7281 7001
imp 7280 7282
all 7283
all 7284
all 7285
all 7286
= 577 6494
imp 7288 89
all 7289
imp 7290 89
= 135 5733
= 1327 2824
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 2822 7297
imp 7298 89
= 1327 2839
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 2837 7304
imp 7305 89
imp 2634 7306
imp 7299 7307
imp 7292 7308
imp 7291 7309
all 7310
all 7311
all 7312
all 7313
* 6023 1160
s 7315
= 680 7316
imp 7317 89
all 7318
imp 7319 89
* 1 7316
+ 7321 112
= 1327 7322
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 7320 7327
imp 7328 89
* 6023 794
s 7330
= 169 7331
imp 7332 89
all 7333
imp 7334 89
* 1 7331
+ 7336 17
= 1197 7337
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 7335 7342
imp 7343 89
* 6671 127
s 7345
= 7 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 5
= 705 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
imp 7359 2901
imp 7344 7360
imp 7329 7361
imp 7314 7362
imp 7287 7363
imp 7276 7364
imp 7233 7365
imp 6964 7366
imp 7226 7367
all 7368
all 7369
all 7370
* 51 1327
s 7372
= 231 7373
imp 7374 89
all 7375
imp 7376 89
* 1 7373
+ 7378 0
= 1290 7379
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7377 7384
imp 7385 89
= 577 5723
imp 7387 89
all 7388
imp 7389 89
= 135 5607
* 576 5719
s 7392
= 680 7393
imp 7394 89
all 7395
imp 7396 89
* 1 7393
+ 7398 112
= 5829 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7397 7404
imp 7405 89
* 855 5719
s 7407
= 2636 7408
imp 7409 89
all 7410
imp 7411 89
* 1 7408
+ 7413 135
= 5829 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7412 7419
imp 7420 89
imp 2634 7421
imp 7406 7422
imp 7391 7423
imp 7390 7424
all 7425
all 7426
all 7427
all 7428
= 577 5952
imp 7430 89
all 7431
imp 7432 89
= 135 5608
imp 7434 7133
imp 7433 7435
all 7436
all 7437
all 7438
all 7439
= 577 6600
imp 7441 89
all 7442
imp 7443 89
= 135 5841
imp 7445 2848
imp 7444 7446
all 7447
all 7448
all 7449
all 7450
* 6484 1327
s 7452
= 680 7453
imp 7454 89
all 7455
imp 7456 89
* 1 7453
+ 7458 112
= 1290 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7457 7464
imp 7465 89
* 6484 1197
s 7467
= 169 7468
imp 7469 89
all 7470
imp 7471 89
* 1 7468
+ 7473 17
= 1160 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 7472 7479
imp 7480 89
* 6899 127
s 7482
= 7 7483
imp 7484 89
all 7485
imp 7486 89
* 1 7483
+ 7488 5
= 379 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7487 7494
imp 7495 89
imp 7496 2901
imp 7481 7497
imp 7466 7498
imp 7451 7499
imp 7440 7500
imp 7429 7501
imp 2721 7502
imp 7096 7503
imp 7386 7504
all 7505
all 7506
all 7507
all 7508
* 51 1290
s 7510
= 231 7511
imp 7512 89
all 7513
imp 7514 89
* 1 7511
+ 7516 0
= 1319 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7515 7522
imp 7523 89
= 1327 2699
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 2697 7529
imp 7530 89
= 577 5833
imp 7532 89
all 7533
imp 7534 89
= 135 5722
* 576 5829
s 7537
= 680 7538
imp 7539 89
all 7540
imp 7541 89
* 1 7538
+ 7543 112
= 5616 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7542 7549
imp 7550 89
* 855 5829
s 7552
= 2636 7553
imp 7554 89
all 7555
imp 7556 89
* 1 7553
+ 7558 135
= 5616 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7557 7564
imp 7565 89
imp 2634 7566
imp 7551 7567
imp 7536 7568
imp 7535 7569
all 7570
all 7571
all 7572
all 7573
= 577 6486
imp 7575 89
all 7576
imp 7577 89
= 135 5723
= 5719 2779
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 2777 7584
imp 7585 89
= 5719 2794
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 2792 7591
imp 7592 89
imp 2634 7593
imp 7586 7594
imp 7579 7595
imp 7578 7596
all 7597
all 7598
all 7599
all 7600
s 6486
= 577 7602
imp 7603 89
all 7604
imp 7605 89
= 135 5952
imp 7607 2848
imp 7606 7608
all 7609
all 7610
all 7611
all 7612
* 5618 1290
s 7614
= 680 7615
imp 7616 89
all 7617
imp 7618 89
* 1 7615
+ 7620 112
= 1319 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7619 7626
imp 7627 89
* 5618 527
s 7629
= 169 7630
imp 7631 89
all 7632
imp 7633 89
* 1 7630
+ 7635 17
= 1327 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7634 7641
imp 7642 89
* 6294 127
s 7644
= 7 7645
imp 7646 89
all 7647
imp 7648 89
* 1 7645
+ 7650 5
= 379 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7649 7656
imp 7657 89
imp 7658 2901
imp 7643 7659
imp 7628 7660
imp 7613 7661
imp 7601 7662
imp 7574 7663
imp 2721 7664
imp 7531 7665
imp 7524 7666
all 7667
all 7668
all 7669
all 7670
all 7671
* 51 1319
s 7673
= 231 7674
imp 7675 89
all 7676
imp 7677 89
* 1 7674
+ 7679 0
= 1282 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 7678 7685
imp 7686 89
= 577 5944
imp 7688 89
all 7689
imp 7690 89
= 135 5832
* 576 5616
s 7693
= 680 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 112
= 5731 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
* 855 5616
s 7708
= 2636 7709
imp 7710 89
all 7711
imp 7712 89
* 1 7709
+ 7714 135
= 5731 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7713 7720
imp 7721 89
imp 2634 7722
imp 7707 7723
imp 7692 7724
imp 7691 7725
all 7726
all 7727
all 7728
all 7729
= 577 6592
imp 7731 89
all 7732
imp 7733 89
= 135 5833
imp 7735 2803
imp 7734 7736
all 7737
all 7738
all 7739
all 7740
s 6592
= 577 7742
imp 7743 89
all 7744
imp 7745 89
= 135 6486
imp 7747 2848
imp 7746 7748
all 7749
all 7750
all 7751
all 7752
* 5733 1319
s 7754
= 680 7755
imp 7756 89
all 7757
imp 7758 89
* 1 7755
+ 7760 112
= 1282 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 7759 7766
imp 7767 89
* 5733 527
s 7769
= 169 7770
imp 7771 89
all 7772
imp 7773 89
* 1 7770
+ 7775 17
= 534 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 7774 7781
imp 7782 89
* 6388 127
s 7784
= 7 7785
imp 7786 89
all 7787
imp 7788 89
* 1 7785
+ 7790 5
= 379 7791
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7789 7796
imp 7797 89
imp 7798 2901
imp 7783 7799
imp 7768 7800
imp 7753 7801
imp 7741 7802
imp 7730 7803
imp 2721 7804
imp 2706 7805
imp 7687 7806
all 7807
all 7808
all 7809
all 7810
all 7811
all 7812
= 5719 2684
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 2682 7818
imp 7819 89
v n24
s 7821
= 577 7822
imp 7823 89
all 7824
imp 7825 89
= 135 5943
= 5607 2735
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 2733 7832
imp 7833 89
= 5607 2750
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 2748 7839
imp 7840 89
imp 2634 7841
imp 7834 7842
imp 7827 7843
imp 7826 7844
all 7845
all 7846
all 7847
all 7848
s 7822
= 577 7850
imp 7851 89
all 7852
imp 7853 89
= 135 5944
imp 7855 2803
imp 7854 7856
all 7857
all 7858
all 7859
all 7860
s 7850
= 577 7862
imp 7863 89
all 7864
imp 7865 89
= 135 6592
imp 7867 2848
imp 7866 7868
all 7869
all 7870
all 7871
all 7872
* 5841 705
s 7874
= 680 7875
imp 7876 89
all 7877
imp 7878 89
* 1 7875
+ 7880 112
= 5719 7881
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7879 7886
imp 7887 89
* 5841 527
s 7889
= 169 7890
imp 7891 89
all 7892
imp 7893 89
* 1 7890
+ 7895 17
= 534 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7894 7901
imp 7902 89
* 6494 127
s 7904
= 7 7905
imp 7906 89
all 7907
imp 7908 89
* 1 7905
+ 7910 5
= 379 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 7909 7916
imp 7917 89
imp 7918 2901
imp 7903 7919
imp 7888 7920
imp 7873 7921
imp 7861 7922
imp 7849 7923
imp 2721 7924
imp 2706 7925
imp 7820 7926
all 7927
all 7928
all 7929
all 7930
all 7931
all 7932
all 7933
v n25
s 7935
= 577 7936
imp 7937 89
all 7938
imp 7939 89
= 135 7821
imp 7941 2759
imp 7940 7942
all 7943
all 7944
all 7945
all 7946
s 7936
= 577 7948
imp 7949 89
all 7950
imp 7951 89
= 135 7822
imp 7953 2803
imp 7952 7954
all 7955
all 7956
all 7957
all 7958
s 7948
= 577 7960
imp 7961 89
all 7962
imp 7963 89
= 135 7850
imp 7965 2848
imp 7964 7966
all 7967
all 7968
all 7969
all 7970
* 5952 705
s 7972
= 680 7973
imp 7974 89
all 7975
imp 7976 89
* 1 7973
+ 7978 112
= 794 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7977 7984
imp 7985 89
* 5952 527
s 7987
= 169 7988
imp 7989 89
all 7990
imp 7991 89
* 1 7988
+ 7993 17
= 534 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7992 7999
imp 8000 89
* 6600 127
s 8002
= 7 8003
imp 8004 89
all 8005
imp 8006 89
* 1 8003
+ 8008 5
= 379 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8007 8014
imp 8015 89
imp 8016 2901
imp 8001 8017
imp 7986 8018
imp 7971 8019
imp 7959 8020
imp 7947 8021
imp 2721 8022
imp 2706 8023
imp 2691 8024
all 8025
all 8026
all 8027
all 8028
all 8029
all 8030
all 8031
all 8032
spec 2919 1160 3106
spec 8033 534 8034
spec 7934 527 8035
spec 7813 379 8036
spec 7672 127 8037
spec 7509 112 8038
spec 7371 17 8039
spec 7211 1197 8040
spec 7081 5 8041
spec 6949 1 8042
mp 6876 8043 3106
mp 6861 8044 3106
mp 3571 8045 3106
mp 6846 8046 3106
mp 6803 8047 3106
mp 6802 8048 3106
mp 6801 8049 3106
mp 5681 8050 3106
mp 5421 8051 3106
refl 1
law 8053
subst 6786 1 6785 8052 8054
+ 6939 51
= 8056 1
+ 5 1197
+ 51 8058
+ 1197 5445
= 6123 1
+ 1197 3962
+ 51 17
+ 1160 8063
= 8064 1
+ 51 6785
+ 51 6939
= 8067 231
+ 1 1160
= 5443 8069
spec 15 1197 3106
spec 8070 5 8071
refl 8066
law 8073
subst 8068 6785 8058 8072 8074
+ 1160 231
+ 51 5443
= 8076 8077
+ 1327 8
+ 5 6077
= 8079 8080
all 8081
spec 34 1197 3106
spec 8082 51 8083
spec 8078 5 8084
subst 8065 8066 8059 8075 8085
= 6123 5443
= 25 42
spec 15 5 3106
spec 8088 51 8089
refl 8060
law 8091
subst 8087 5445 3962 8090 8092
subst 8061 8062 8059 8086 8093
subst 6124 8060 8059 8094 8092
+ 8058 51
+ 17 1160
+ 8097 51
= 8098 1
+ 51 1197
+ 5 8100
+ 17 231
+ 51 25
= 8102 8103
+ 112 8
+ 5 113
= 8105 8106
all 8107
spec 34 5 3106
spec 8108 51 8109
spec 8104 1197 8110
+ 1197 51
+ 5 8112
+ 17 6076
= 8114 25
spec 8070 51 8071
refl 8113
law 8117
subst 8115 8112 8100 8116 8118
+ 8097 1
+ 17 5443
= 8120 8121
= 159 8105
all 8123
spec 23 5 3106
spec 8124 1197 8125
spec 8122 51 8126
subst 8099 8113 8101 8119 8127
subst 8099 8101 8059 8111 8128
= 8056 6125
+ 6785 51
refl 8131
law 8132
subst 8130 6785 8058 8072 8133
subst 8057 8096 8059 8129 8134
subst 8057 8059 8060 8095 8135
subst 6784 6785 1 8055 8136
subst 6124 6125 705 6783 8137
subst 5444 5445 794 6122 8138
mp 5442 3106 8139
intro 8140
gen 8141
mp 5423 5440 8142
intro 8143
dne 8144
mp 5406 3106 8145
intro 8146
gen 8147
mp 5374 5404 8148
intro 8149
dne 8150
intro 8151
mp 5342 3106 3106
intro 8153
intro 8154
mp 5344 3106 8155
intro 8156
dne 8157
mp 5342 8152 8158
intro 8159
mp 5326 3106 3106
intro 8161
intro 8162
mp 5344 3106 8163
intro 8164
dne 8165
mp 5326 8160 8166
intro 8167
mp 5345 3106 3106
intro 8169
intro 8170
mp 5347 3106 8171
intro 8172
dne 8173
mp 5345 8168 8174
intro 8175
mp 5347 3106 3694
intro 8177
dne 8178
mp 901 8176 8179
intro 8180
mp 5348 8181 3106
mp 5357 3106 8182
intro 8183
gen 8184
mp 5350 3106 8185
intro 8186
dne 8187
mp 5355 3106 8188
intro 8189
gen 8190
mp 5353 3106 8191
intro 8192
dne 8193
intro 8194
mp 5306 3106 3106
intro 8196
intro 8197
mp 5308 3106 8198
intro 8199
dne 8200
mp 5306 8195 8201
intro 8202
mp 4763 3106 3106
intro 8204
intro 8205
mp 5308 3106 8206
intro 8207
dne 8208
mp 4763 8203 8209
intro 8210
mp 5309 3106 3106
intro 8212
intro 8213
mp 5311 3106 8214
intro 8215
dne 8216
mp 5309 8211 8217
intro 8218
mp 5311 3106 3694
intro 8220
dne 8221
mp 901 8219 8222
intro 8223
mp 5312 8224 3106
mp 5320 3106 8225
intro 8226
gen 8227
mp 5314 3106 8228
intro 8229
dne 8230
mp 5318 3106 8231
intro 8232
gen 8233
mp 5317 3106 8234
intro 8235
dne 8236
intro 8237
mp 2943 3106 3106
intro 8239
intro 8240
mp 2945 3106 8241
intro 8242
dne 8243
mp 2943 8238 8244
intro 8245
mp 2931 3106 3106
intro 8247
intro 8248
mp 2945 3106 8249
intro 8250
dne 8251
mp 2931 8246 8252
intro 8253
mp 2946 3106 3106
intro 8255
intro 8256
mp 2948 3106 8257
intro 8258
dne 8259
mp 2946 8254 8260
intro 8261
mp 2948 3106 3694
intro 8263
dne 8264
mp 901 8262 8265
intro 8266
mp 2949 8267 3106
mp 5294 3106 8268
intro 8269
gen 8270
mp 2951 3106 8271
intro 8272
dne 8273
mp 5293 3106 8274
intro 8275
gen 8276
mp 2954 3106 8277
intro 8278
dne 8279
intro 8280
intro 8281
intro 8282
gen 8283
gen 8284
gen 8285
gen 8286
mp 3040 5291 8287
intro 8288
= 8 2014
imp 8290 89
all 8291
imp 8292 89
= 169 2773
imp 8294 89
all 8295
imp 8296 89
+ 2778 17
= 1160 8298
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 8297 8303
imp 8304 89
= 7 2833
imp 8306 89
all 8307
imp 8308 89
+ 2838 5
= 794 8310
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 8309 8315
imp 8316 89
imp 8317 2901
imp 8305 8318
imp 2742 8319
all 8320
all 8321
all 8322
imp 8293 8323
all 8324
* 2195 794
s 8326
= 577 8327
imp 8328 89
all 8329
imp 8330 89
* 1 8327
+ 8332 127
= 1197 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8331 8338
imp 8339 89
* 2195 534
s 8341
= 680 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 112
= 705 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
* 4687 379
s 8356
= 7 8357
imp 8358 89
all 8359
imp 8360 89
* 1 8357
+ 8362 5
= 527 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8361 8368
imp 8369 89
= 1 5292
imp 8370 8371
imp 8355 8372
imp 8340 8373
* 4752 1197
s 8375
= 1168 8376
imp 8377 89
all 8378
imp 8379 89
* 1 8376
+ 8381 379
= 1160 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8380 8387
imp 8388 89
* 4752 705
s 8390
= 169 8391
imp 8392 89
all 8393
imp 8394 89
* 1 8391
+ 8396 17
= 794 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8395 8402
imp 8403 89
* 4791 527
s 8405
= 7 8406
imp 8407 89
all 8408
imp 8409 89
* 1 8406
+ 8411 5
= 534 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 8410 8417
imp 8418 89
= 1 5890
imp 8419 8420
imp 8404 8421
imp 8389 8422
all 8423
* 2815 1160
s 8425
= 680 8426
imp 8427 89
all 8428
imp 8429 89
* 1 8426
+ 8431 112
= 1327 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 8430 8437
imp 8438 89
* 2815 794
s 8440
= 169 8441
imp 8442 89
all 8443
imp 8444 89
* 1 8441
+ 8446 17
= 1197 8447
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 8445 8452
imp 8453 89
* 4909 534
s 8455
= 7 8456
imp 8457 89
all 8458
imp 8459 89
* 1 8456
+ 8461 5
= 705 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8460 8467
imp 8468 89
imp 8469 2901
imp 8454 8470
imp 8439 8471
all 8472
all 8473
= 5465 2049
imp 8475 89
all 8476
imp 8477 89
spec 8324 1169 3106
spec 92 1169 3106
mp 8478 8479 8480
spec 8474 17 8481
spec 8424 5 8482
spec 8374 1 8483
mp 2869 8484 3106
mp 2884 8485 3106
mp 2900 8486 3106
intro 8487
= 7 2014
imp 8489 89
all 8490
imp 8491 89
= 680 2744
imp 8493 89
all 8494
imp 8495 89
+ 2749 112
= 1290 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 8496 8502
imp 8503 89
= 169 2788
imp 8505 89
all 8506
imp 8507 89
+ 2793 17
= 1160 8509
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 8508 8514
imp 8515 89
* 1648 705
s 8517
= 7 8518
imp 8519 89
all 8520
imp 8521 89
* 1 8518
+ 8523 5
= 794 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8522 8529
imp 8530 89
imp 8531 2901
imp 8516 8532
imp 8504 8533
all 8534
all 8535
all 8536
imp 8492 8537
imp 8324 8538
all 8539
= 2 2049
imp 8541 89
all 8542
imp 8543 89
= 680 7213
imp 8545 89
all 8546
imp 8547 89
+ 7218 112
= 1327 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
= 169 6951
imp 8557 89
all 8558
imp 8559 89
+ 6956 17
= 1197 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8560 8566
imp 8567 89
* 732 534
s 8569
= 7 8570
imp 8571 89
all 8572
imp 8573 89
* 1 8570
+ 8575 5
= 705 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8574 8581
imp 8582 89
imp 8583 2901
imp 8568 8584
imp 8556 8585
all 8586
all 8587
all 8588
imp 8544 8589
ind 8324
= 5 42
= 577 7373
imp 8593 89
all 8594
imp 8595 89
+ 7378 127
= 1290 8597
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 8596 8602
imp 8603 89
= 7 7373
imp 8605 89
all 8606
imp 8607 89
+ 7378 5
= 1290 8609
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 8608 8614
imp 8615 89
imp 8616 3376
imp 8604 8617
= 169 7511
imp 8619 89
all 8620
imp 8621 89
+ 7516 17
= 1319 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8622 8628
imp 8629 89
= 7 7511
imp 8631 89
all 8632
imp 8633 89
+ 7516 5
= 1319 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8634 8640
imp 8641 89
imp 8642 104
imp 8630 8643
all 8644
* 298 1319
s 8646
= 169 8647
imp 8648 89
all 8649
imp 8650 89
* 1 8647
+ 8652 17
= 1282 8653
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
imp 8651 8658
imp 8659 89
= 7 8647
imp 8661 89
all 8662
imp 8663 89
+ 8652 5
= 1282 8665
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
imp 8664 8670
imp 8671 89
imp 8672 104
imp 8660 8673
all 8674
all 8675
= 5719 477
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 475 8681
imp 8682 89
= 5719 632
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 631 8688
imp 8689 89
imp 8690 104
imp 8683 8691
all 8692
all 8693
all 8694
spec 645 1160 3106
spec 8695 1197 8696
spec 8676 0 8697
spec 8645 17 8698
spec 8618 0 8699
mp 8556 8700 3106
mp 7226 8701 3106
subst 3348 17 0 8702 3664
= 5 2
= 1 17
= 680 7083
imp 8706 89
all 8707
imp 8708 89
+ 7088 112
= 1160 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8709 8715
imp 8716 89
= 7 7083
imp 8718 89
all 8719
imp 8720 89
+ 7088 5
= 1160 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8721 8727
imp 8728 89
= 17 1
imp 8729 8730
imp 8717 8731
= 169 7213
imp 8733 89
all 8734
imp 8735 89
+ 7218 17
= 1327 8737
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 8736 8742
imp 8743 89
= 7 7213
imp 8745 89
all 8746
imp 8747 89
+ 7218 5
= 1327 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8748 8754
imp 8755 89
imp 8756 104
imp 8744 8757
all 8758
* 298 1327
s 8760
= 169 8761
imp 8762 89
all 8763
imp 8764 89
* 1 8761
+ 8766 17
= 1290 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8765 8772
imp 8773 89
= 7 8761
imp 8775 89
all 8776
imp 8777 89
+ 8766 5
= 1290 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8778 8784
imp 8785 89
imp 8786 104
imp 8774 8787
all 8788
all 8789
= 1319 477
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 475 8795
imp 8796 89
= 1319 632
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 631 8802
imp 8803 89
imp 8804 104
imp 8797 8805
all 8806
all 8807
all 8808
spec 645 794 3106
spec 8809 705 8810
spec 8790 0 8811
spec 8759 5 8812
spec 8732 0 8813
mp 8568 8814 3106
mp 6964 8815 3106
refl 5
law 8817
subst 8705 5 0 8816 8818
= 1 3491
= 231 8570
imp 8821 89
all 8822
imp 8823 89
+ 8575 0
= 705 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8824 8830
imp 8831 89
* 732 705
s 8833
= 169 8834
imp 8835 89
all 8836
imp 8837 89
* 1 8834
+ 8839 17
= 794 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8838 8845
imp 8846 89
= 7 8834
imp 8848 89
all 8849
imp 8850 89
+ 8839 5
= 794 8852
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 8851 8857
imp 8858 89
imp 8859 104
imp 8847 8860
* 732 794
s 8862
= 169 8863
imp 8864 89
all 8865
imp 8866 89
* 1 8863
+ 8868 17
= 1197 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 8867 8874
imp 8875 89
= 7 8863
imp 8877 89
all 8878
imp 8879 89
+ 8868 5
= 1197 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8880 8886
imp 8887 89
imp 8888 104
imp 8876 8889
all 8890
* 298 1197
s 8892
= 169 8893
imp 8894 89
all 8895
imp 8896 89
* 1 8893
+ 8898 17
= 1160 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 8897 8904
imp 8905 89
= 7 8893
imp 8907 89
all 8908
imp 8909 89
+ 8898 5
= 1160 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8910 8916
imp 8917 89
imp 8918 104
imp 8906 8919
all 8920
all 8921
= 1327 477
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 475 8927
imp 8928 89
= 1327 632
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 631 8934
imp 8935 89
imp 8936 104
imp 8929 8937
all 8938
all 8939
all 8940
spec 645 534 3106
spec 8941 527 8942
spec 8922 51 8943
spec 8891 1 8944
spec 8861 0 8945
mp 8583 8946 3106
= 231 2815
imp 8948 89
all 8949
imp 8950 89
imp 8951 1495
+ 6023 112
= 8953 0
= 577 6390
imp 8955 89
all 8956
imp 8957 89
+ 6395 127
= 17 8959
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 8958 8964
imp 8965 89
imp 8966 89
imp 6387 8967
imp 8968 89
imp 8969 89
imp 748 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 1552
imp 8979 89
imp 8980 89
imp 3469 8981
imp 8982 89
imp 8983 89
imp 8954 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 5713 8998
imp 8999 89
imp 8952 9000
imp 9001 89
+ 0 4752
= 9003 4752
= 231 4909
imp 9005 89
all 9006
imp 9007 89
= 231 2810
imp 9009 89
all 9010
imp 9011 89
+ 0 2815
= 9013 2815
= 231 2766
imp 9015 89
all 9016
imp 9017 89
imp 9018 191
= 5798 0
imp 9020 89
all 9021
imp 9022 89
+ 6484 112
= 9024 0
= 577 6496
imp 9026 89
all 9027
imp 9028 89
+ 6501 127
= 17 9030
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 9029 9035
imp 9036 89
imp 9037 89
imp 6493 9038
imp 9039 89
imp 9040 89
imp 748 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 9049 2156
imp 9050 89
imp 9051 89
imp 3469 9052
imp 9053 89
imp 9054 89
imp 9025 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9023 9069
imp 9070 89
imp 9019 9071
imp 9072 89
= 3539 8834
imp 9074 89
all 9075
imp 9076 89
+ 8839 3537
= 794 9078
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
imp 9077 9083
imp 9084 89
imp 9073 9085
imp 2691 9086
imp 9014 9087
imp 9012 9088
= 231 6001
imp 9090 89
all 9091
imp 9092 89
= 3537 2766
= 3539 8863
imp 9095 89
all 9096
imp 9097 89
+ 8868 3537
= 1197 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 9098 9104
imp 9105 89
imp 3598 9106
imp 6964 9107
imp 9094 9108
imp 9093 9109
all 9110
= 231 6671
imp 9112 89
all 9113
imp 9114 89
= 3537 5910
* 732 1197
s 9117
= 2636 9118
imp 9119 89
all 9120
imp 9121 89
* 1 9118
+ 9123 135
= 1160 9124
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 9122 9129
imp 9130 89
imp 3598 9131
imp 8717 9132
imp 9116 9133
imp 9115 9134
all 9135
all 9136
imp 6904 6840
imp 6903 9138
all 9139
all 9140
all 9141
spec 9142 0 3106
spec 9137 0 9143
spec 9111 4752 9144
spec 9089 0 9145
spec 235 4752 3106
mp 9008 9146 9147
= 9013 1
+ 51 6725
= 1 2815
= 2815 1
+ 51 1290
+ 9153 51
= 9154 1
+ 1290 51
+ 51 9156
= 9157 231
+ 1290 1
+ 1 1290
= 9159 9160
spec 15 1327 3106
spec 9161 51 9162
refl 6729
law 9164
subst 9158 6082 6725 9163 9165
+ 9153 1
+ 51 9159
= 9167 9168
spec 6740 1327 6741
spec 9169 51 9170
subst 9155 6729 9150 9166 9171
s 6725
= 1 9154
+ 9153 0
s 9175
= 9176 193
add0 6725
law 9178
refl 6749
law 9180
subst 9177 6748 6725 9179 9181
addS 6725 0
law 9183
subst 9155 6749 9173 9182 9184
refl 6726
law 9186
subst 9174 6726 9173 9185 9187
= 2815 193
= 1291 1
= 1 9156
= 9156 1
+ 1290 0
s 9193
= 9194 193
add0 1327
law 9196
refl 6088
law 9198
subst 9195 6087 1327 9197 9199
addS 1327 0
law 9201
subst 9192 6088 1328 9200 9202
refl 6082
law 9204
subst 9191 6082 1328 9203 9205
subst 9190 6082 6725 9163 9206
refl 4752
law 9208
subst 9189 1328 6725 9207 9209
subst 9152 9173 6726 9188 9210
subst 9152 6726 9150 9172 9211
subst 9151 4752 9150 9212 9209
+ 0 9150
spec 3 9150 3106
= 9013 2
refl 9003
law 9217
subst 9216 4752 9150 9212 9218
subst 9149 9214 9150 9215 9219
subst 9149 9150 4752 9213 9220
mp 9004 9148 9221
mp 6876 9222 3106
spec 4201 4752 4202
spec 235 1328 3106
mp 8951 9224 9225
mp 9002 9223 9226
subst 8859 3491 0 3656 9227
mp 8832 8947 9228
subst 6786 1 0 9229 8054
refl 3491
law 9231
subst 8820 3491 0 3656 9232
subst 8820 0 1 9230 9233
subst 8704 0 5 8819 9234
subst 8592 0 17 8703 9235
intro 9236
intro 9237
intro 9238
gen 9239
gen 9240
gen 9241
intro 9242
mp 8590 8591 9243
* 578 1290
s 9245
= 7 9246
imp 9247 89
all 9248
imp 9249 89
* 1 9246
+ 9251 5
= 1319 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9250 9257
imp 9258 89
imp 9259 89
all 9260
* 168 1319
s 9262
= 7 9263
imp 9264 89
all 9265
imp 9266 89
* 1 9263
+ 9268 5
= 1282 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 9267 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
= 5719 333
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 322 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
all 9289
spec 350 1327 3106
spec 9290 1160 9291
spec 9279 112 9292
* 844 1327
s 9294
= 7 9295
imp 9296 89
all 9297
imp 9298 89
* 1 9295
+ 9300 5
= 1290 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9299 9306
imp 9307 89
imp 9308 89
all 9309
* 168 1290
s 9311
= 7 9312
imp 9313 89
all 9314
imp 9315 89
* 1 9312
+ 9317 5
= 1319 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 9316 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
= 1282 333
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 322 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
all 9338
spec 350 1160 3106
spec 9339 1197 9340
spec 9328 127 9341
* 1639 1160
s 9343
= 7 9344
imp 9345 89
all 9346
imp 9347 89
* 1 9344
+ 9349 5
= 1327 9350
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
imp 9348 9355
imp 9356 89
imp 9357 89
all 9358
* 168 1327
s 9360
= 7 9361
imp 9362 89
all 9363
imp 9364 89
* 1 9361
+ 9366 5
= 1290 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 9365 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
= 1319 333
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 322 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
all 9387
spec 350 1197 3106
spec 9388 794 9389
spec 9377 578 9390
+ 534 1
= 9392 5829
imp 9393 89
all 9394
= 1268 5830
imp 9396 89
all 9397
imp 9398 89
+ 1074 1
= 9400 6
imp 9401 89
all 9402
imp 9403 89
+ 705 1
= 9405 5
imp 9406 89
all 9407
imp 9408 89
imp 9404 9409
spec 267 527 3106
spec 9410 5719 9411
mp 9399 9412 3106
= 6145 17
imp 9414 89
all 9415
imp 9416 89
imp 9417 191
= 25 794
imp 9419 89
all 9420
imp 9421 89
= 1158 1327
= 169 5829
imp 9424 89
all 9425
imp 9426 89
imp 9427 772
all 9428
all 9429
* 5605 5
s 9431
= 1168 9432
imp 9433 89
all 9434
imp 9435 89
* 1 9432
+ 9437 379
= 17 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 9436 9443
imp 9444 89
imp 9445 89
imp 9430 9446
imp 9447 89
imp 9448 89
imp 748 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 2272
imp 9458 89
imp 9459 89
imp 9423 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9422 9474
imp 9475 89
imp 9418 9476
imp 9477 89
imp 9478 89
all 9479
= 5465 17
imp 9481 89
all 9482
imp 9483 89
imp 9484 191
= 25 1197
imp 9486 89
all 9487
imp 9488 89
= 1158 1290
= 169 5616
imp 9491 89
all 9492
imp 9493 89
imp 9494 772
all 9495
all 9496
* 5720 5
s 9498
= 1168 9499
imp 9500 89
all 9501
imp 9502 89
* 1 9499
+ 9504 379
= 17 9505
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 9503 9510
imp 9511 89
imp 9512 89
imp 9497 9513
imp 9514 89
imp 9515 89
imp 748 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 2272
imp 9525 89
imp 9526 89
imp 9490 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9489 9541
imp 9542 89
imp 9485 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
spec 2578 534 3106
spec 9548 1 9549
= 5465 298
imp 9551 89
all 9552
imp 9553 89
imp 9554 191
= 680 1197
imp 9556 89
all 9557
imp 9558 89
= 2449 1290
imp 9524 2488
imp 9561 89
imp 9562 89
imp 9560 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9559 9577
imp 9578 89
imp 9555 9579
imp 9580 89
imp 9581 89
all 9582
= 5478 17
imp 9584 89
all 9585
imp 9586 89
imp 9587 191
= 25 1160
imp 9589 89
all 9590
imp 9591 89
= 1158 1319
= 169 5731
imp 9594 89
all 9595
imp 9596 89
imp 9597 772
all 9598
all 9599
* 5830 5
s 9601
= 1168 9602
imp 9603 89
all 9604
imp 9605 89
* 1 9602
+ 9607 379
= 17 9608
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 9606 9613
imp 9614 89
imp 9615 89
imp 9600 9616
imp 9617 89
imp 9618 89
imp 748 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9627 2272
imp 9628 89
imp 9629 89
imp 9593 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9592 9644
imp 9645 89
imp 9588 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
spec 2578 705 3106
spec 9651 6 9652
+ 1 705
= 534 9654
+ 527 17
s 9656
+ 9657 1
* 2125 5616
s 9659
= 9658 9660
imp 9661 89
all 9662
imp 9663 89
* 1 9660
+ 9665 9656
= 5731 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9664 9671
imp 9672 89
= 6145 9660
imp 9674 89
all 9675
imp 9676 89
+ 9665 794
= 5731 9678
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 9677 9683
imp 9684 89
* 2195 5731
s 9686
= 5465 9687
imp 9688 89
all 9689
imp 9690 89
* 1 9687
+ 9692 1197
= 5607 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9691 9698
imp 9699 89
= 7 9687
imp 9701 89
all 9702
imp 9703 89
+ 9692 5
= 5607 9705
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
imp 9704 9710
imp 9711 89
imp 9712 6186
imp 9700 9713
* 4752 5607
s 9715
= 169 9716
imp 9717 89
all 9718
imp 9719 89
* 1 9716
+ 9721 17
= 5722 9722
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9720 9727
imp 9728 89
= 7 9716
imp 9730 89
all 9731
imp 9732 89
+ 9721 5
= 5722 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9733 9739
imp 9740 89
imp 9741 104
imp 9729 9742
all 9743
* 298 5722
s 9745
= 169 9746
imp 9747 89
all 9748
imp 9749 89
* 1 9746
+ 9751 17
= 5832 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9750 9757
imp 9758 89
= 7 9746
imp 9760 89
all 9761
imp 9762 89
+ 9751 5
= 5832 9764
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9763 9769
imp 9770 89
imp 9771 104
imp 9759 9772
all 9773
all 9774
= 5943 477
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 475 9780
imp 9781 89
= 5943 632
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 631 9787
imp 9788 89
imp 9789 104
imp 9782 9790
all 9791
all 9792
all 9793
spec 645 5616 3106
spec 9794 5829 9795
spec 9775 1169 9796
spec 9744 705 9797
spec 9714 490 9798
mp 9685 9799 3106
= 5465 112
imp 9801 89
all 9802
imp 9803 89
imp 9804 1999
= 113 1197
imp 9806 89
all 9807
imp 9808 89
= 2308 1290
imp 9524 2360
imp 9811 89
imp 9812 89
imp 9810 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9809 9827
imp 9828 89
imp 9805 9829
imp 9830 89
* 2049 5616
s 9832
= 4724 9833
imp 9834 89
all 9835
imp 9836 89
* 1 9833
+ 9838 527
= 5731 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9837 9844
imp 9845 89
+ 794 17
= 9847 5731
= 5465 5608
imp 9849 89
all 9850
imp 9851 89
= 5478 5723
imp 9853 89
all 9854
imp 9855 89
+ 1197 112
= 9857 5607
* 2014 5731
s 9859
= 1268 9860
imp 9861 89
all 9862
imp 9863 89
* 1 9860
+ 9865 534
= 5607 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9864 9871
imp 9872 89
= 5478 127
imp 9874 89
all 9875
imp 9876 89
imp 9877 191
= 128 1160
imp 9879 89
all 9880
imp 9881 89
= 2005 1319
imp 2076 2156
imp 9884 89
imp 9885 89
imp 9627 9886
imp 9887 89
imp 9888 89
imp 9883 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9882 9903
imp 9904 89
imp 9878 9905
imp 9906 89
+ 534 5
s 9908
+ 9909 1
= 9910 9687
imp 9911 89
all 9912
imp 9913 89
+ 9692 9908
= 5607 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 9914 9920
imp 9921 89
imp 9907 9922
imp 9873 9923
imp 9858 9924
imp 9856 9925
= 6911 5833
imp 9927 89
all 9928
imp 9929 89
+ 1160 5
= 9931 5722
* 1328 5607
s 9933
= 9400 9934
imp 9935 89
all 9936
imp 9937 89
* 1 9934
+ 9939 705
= 5722 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9938 9945
imp 9946 89
= 6911 17
imp 9948 89
all 9949
imp 9950 89
imp 9951 191
= 25 1327
imp 9953 89
all 9954
imp 9955 89
= 1158 1282
= 169 5607
imp 9958 89
all 9959
imp 9960 89
imp 9961 772
all 9962
all 9963
* 5617 5
s 9965
= 1168 9966
imp 9967 89
all 9968
imp 9969 89
* 1 9966
+ 9971 379
= 17 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9970 9977
imp 9978 89
imp 9979 89
imp 9964 9980
imp 9981 89
imp 9982 89
imp 748 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 2272
imp 9992 89
imp 9993 89
imp 9957 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 9956 10008
imp 10009 89
imp 9952 10010
imp 10011 89
+ 705 5
s 10013
+ 10014 1
= 10015 9716
imp 10016 89
all 10017
imp 10018 89
+ 9721 10013
= 5722 10020
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 10019 10025
imp 10026 89
imp 10012 10027
imp 9947 10028
imp 9932 10029
imp 9930 10030
all 10031
= 7030 5944
imp 10033 89
all 10034
imp 10035 89
= 7070 5832
* 1291 5722
s 10038
= 680 10039
imp 10040 89
all 10041
imp 10042 89
* 1 10039
+ 10044 112
= 5832 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 10043 10050
imp 10051 89
= 7030 17
imp 10053 89
all 10054
imp 10055 89
imp 10056 191
= 25 1290
imp 10058 89
all 10059
imp 10060 89
= 1158 5719
= 169 5722
imp 10063 89
all 10064
imp 10065 89
imp 10066 772
all 10067
all 10068
* 5732 5
s 10070
= 1168 10071
imp 10072 89
all 10073
imp 10074 89
* 1 10071
+ 10076 379
= 17 10077
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 10075 10082
imp 10083 89
imp 10084 89
imp 10069 10085
imp 10086 89
imp 10087 89
imp 748 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10096 2272
imp 10097 89
imp 10098 89
imp 10062 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10061 10113
imp 10114 89
imp 10057 10115
imp 10116 89
* 2815 5722
s 10118
= 2636 10119
imp 10120 89
all 10121
imp 10122 89
* 1 10119
+ 10124 135
= 5832 10125
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 10123 10130
imp 10131 89
imp 10117 10132
imp 10052 10133
imp 10037 10134
imp 10036 10135
all 10136
all 10137
* 576 5832
s 10139
= 680 10140
imp 10141 89
all 10142
imp 10143 89
* 1 10140
+ 10145 112
= 5943 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10144 10151
imp 10152 89
* 855 5832
s 10154
= 2636 10155
imp 10156 89
all 10157
imp 10158 89
* 1 10155
+ 10160 135
= 5943 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10159 10166
imp 10167 89
imp 2634 10168
imp 10153 10169
imp 7827 10170
imp 7826 10171
all 10172
all 10173
all 10174
spec 10175 794 3106
spec 10138 379 10176
spec 10032 17 10177
spec 9926 5 10178
+ 1197 1
= 10180 5607
imp 10181 89
all 10182
imp 10183 89
= 5443 5
imp 10185 89
all 10186
imp 10187 89
= 5478 6
imp 10189 89
all 10190
imp 10191 89
imp 10188 10192
spec 175 794 3106
spec 10193 5731 10194
imp 10192 10188
spec 267 794 3106
spec 10196 5731 10197
mp 9852 10198 3106
mp 10184 10195 10199
mp 9852 10179 10200
mp 9848 10201 3106
mp 9846 10202 3106
mp 9831 10203 3106
mp 9673 9800 10204
subst 6126 705 490 10205 6782
+ 9656 1
= 534 10207
= 1 705
s 490
+ 10210 1
* 2125 5719
s 10212
= 10211 10213
imp 10214 89
all 10215
imp 10216 89
* 1 10213
+ 10218 490
= 5829 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10217 10224
imp 10225 89
= 9400 10213
imp 10227 89
all 10228
imp 10229 89
+ 10218 705
= 5829 10231
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 10230 10236
imp 10237 89
* 2195 5829
s 10239
= 6145 10240
imp 10241 89
all 10242
imp 10243 89
* 1 10240
+ 10245 794
= 5616 10246
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
imp 10244 10251
imp 10252 89
= 7 10240
imp 10254 89
all 10255
imp 10256 89
+ 10245 5
= 5616 10258
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 10257 10263
imp 10264 89
= 705 1
imp 10265 10266
imp 10253 10267
* 4752 5616
s 10269
= 169 10270
imp 10271 89
all 10272
imp 10273 89
* 1 10270
+ 10275 17
= 5731 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 10274 10281
imp 10282 89
= 7 10270
imp 10284 89
all 10285
imp 10286 89
+ 10275 5
= 5731 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10287 10293
imp 10294 89
imp 10295 104
imp 10283 10296
all 10297
* 298 5731
s 10299
= 169 10300
imp 10301 89
all 10302
imp 10303 89
* 1 10300
+ 10305 17
= 5607 10306
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 10304 10311
imp 10312 89
= 7 10300
imp 10314 89
all 10315
imp 10316 89
+ 10305 5
= 5607 10318
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 10317 10323
imp 10324 89
imp 10325 104
imp 10313 10326
all 10327
all 10328
= 5722 477
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 475 10334
imp 10335 89
= 5722 632
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 631 10341
imp 10342 89
imp 10343 104
imp 10336 10344
all 10345
all 10346
all 10347
spec 645 5719 3106
spec 10348 1282 10349
spec 10329 1169 10350
spec 10298 534 10351
spec 10268 128 10352
mp 10238 10353 3106
* 2049 5719
s 10355
= 1168 10356
imp 10357 89
all 10358
imp 10359 89
* 1 10356
+ 10361 379
= 5829 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
imp 10360 10367
imp 10368 89
+ 794 168
= 10370 5732
= 5465 5841
imp 10372 89
all 10373
imp 10374 89
= 5478 5952
imp 10376 89
all 10377
imp 10378 89
+ 1197 298
= 10380 5608
* 2014 5829
s 10382
= 4724 10383
imp 10384 89
all 10385
imp 10386 89
* 1 10383
+ 10388 527
= 5616 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 10387 10394
imp 10395 89
= 5478 576
imp 10397 89
all 10398
imp 10399 89
imp 10400 191
= 577 1160
imp 10402 89
all 10403
imp 10404 89
= 2116 1319
imp 9627 2159
imp 10407 89
imp 10408 89
imp 10406 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 10405 10423
imp 10424 89
imp 10401 10425
imp 10426 89
+ 527 5
s 10428
+ 10429 1
= 10430 10240
imp 10431 89
all 10432
imp 10433 89
+ 10245 10428
= 5616 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 10434 10440
imp 10441 89
imp 10427 10442
imp 10396 10443
imp 10381 10444
imp 10379 10445
= 6911 6486
imp 10447 89
all 10448
imp 10449 89
= 9931 5723
* 1328 5616
s 10452
= 1268 10453
imp 10454 89
all 10455
imp 10456 89
* 1 10453
+ 10458 534
= 5731 10459
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 10457 10464
imp 10465 89
= 9910 10270
imp 10467 89
all 10468
imp 10469 89
+ 10275 9908
= 5731 10471
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 10470 10476
imp 10477 89
imp 10012 10478
imp 10466 10479
imp 10451 10480
imp 10450 10481
all 10482
= 7030 6592
imp 10484 89
all 10485
imp 10486 89
= 7070 5833
* 1291 5731
s 10489
= 680 10490
imp 10491 89
all 10492
imp 10493 89
* 1 10490
+ 10495 112
= 5607 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 10494 10501
imp 10502 89
* 2815 5731
s 10504
= 2636 10505
imp 10506 89
all 10507
imp 10508 89
* 1 10505
+ 10510 135
= 5607 10511
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10509 10516
imp 10517 89
imp 10117 10518
imp 10503 10519
imp 10488 10520
imp 10487 10521
all 10522
all 10523
* 576 5607
s 10525
= 680 10526
imp 10527 89
all 10528
imp 10529 89
* 1 10526
+ 10531 112
= 5722 10532
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 10530 10537
imp 10538 89
* 855 5607
s 10540
= 2636 10541
imp 10542 89
all 10543
imp 10544 89
* 1 10541
+ 10546 135
= 5722 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10545 10552
imp 10553 89
imp 2634 10554
imp 10539 10555
imp 7855 10556
imp 7854 10557
all 10558
all 10559
all 10560
spec 10561 794 3106
spec 10524 127 10562
spec 10483 168 10563
spec 10446 1 10564
+ 5608 1
= 10566 5841
imp 10567 89
all 10568
imp 10569 89
+ 5723 1
= 10571 5
imp 10572 89
all 10573
imp 10574 89
= 5478 5
imp 10576 89
all 10577
imp 10578 89
imp 10575 10579
imp 9856 10580
= 6911 5
imp 10582 89
all 10583
imp 10584 89
imp 108 10585
imp 9951 10586
all 10587
spec 125 1169 3106
spec 10588 5732 10589
spec 10581 5733 10590
mp 9852 10591 10200
spec 102 5732 3106
mp 10570 10592 10593
mp 10375 10565 10594
= 10380 193
= 1 5607
= 1 9857
refl 9847
law 10599
subst 10598 9847 5731 3106 10600
refl 5731
law 10602
subst 10597 5731 9847 10601 10603
= 10380 1
+ 17 794
+ 51 10606
s 9847
s 9857
= 1 10609
= 10609 1
+ 10606 51
+ 112 1197
+ 10613 51
= 10614 1
+ 51 794
+ 17 10616
+ 112 231
+ 51 113
= 10618 10619
+ 127 8
+ 5 128
= 10621 10622
all 10623
spec 34 17 3106
spec 10624 51 10625
spec 10620 794 10626
+ 794 51
+ 17 10628
+ 112 8112
= 10630 113
+ 1 1197
= 10180 10632
spec 15 794 3106
spec 10633 51 10634
refl 10629
law 10636
subst 10631 10628 10616 10635 10637
+ 10613 1
+ 112 10180
= 10639 10640
+ 5890 1
= 10642 10621
all 10643
spec 23 17 3106
spec 10644 794 10645
spec 10641 51 10646
subst 10615 10629 10617 10638 10647
subst 10615 10617 10607 10627 10648
s 10606
= 1 10614
+ 10606 0
s 10652
+ 10613 0
s 10654
= 10655 193
add0 10606
law 10657
refl 10653
law 10659
subst 10656 10652 10606 10658 10660
addS 10606 0
law 10662
subst 10615 10653 10650 10661 10663
refl 10612
law 10665
subst 10651 10612 10650 10664 10666
= 10609 193
spec 10633 17 10634
refl 10608
law 10670
subst 10668 9847 10606 10669 10671
subst 10611 10650 10612 10667 10672
subst 10611 10612 10607 10649 10673
subst 10610 10608 10607 10674 10671
+ 794 8063
+ 1197 4067
= 10677 1
+ 51 9847
+ 51 9857
= 10680 231
refl 10679
law 10682
subst 10681 9847 10606 10669 10683
+ 1197 231
+ 51 10180
= 10685 10686
+ 1160 8
+ 5 5443
= 10688 10689
all 10690
spec 34 794 3106
spec 10691 51 10692
spec 10687 17 10693
subst 10678 10679 10607 10684 10694
= 10380 10180
= 298 1
+ 1 112
= 113 10698
spec 15 17 3106
spec 10699 51 10700
+ 112 51
= 1 10702
= 10702 1
+ 17 0
s 10705
+ 112 0
s 10707
= 10708 193
add0 17
law 10710
refl 10706
law 10712
subst 10709 10705 17 10711 10713
addS 17 0
law 10715
subst 10704 10706 168 10714 10716
refl 5447
law 10718
subst 10703 5447 168 10717 10719
subst 10697 5447 8063 10701 10720
refl 10370
law 10722
subst 10696 168 8063 10721 10723
subst 10605 10676 10607 10695 10724
subst 10605 10607 10608 10675 10725
subst 10596 9847 5731 10604 10726
mp 10371 10595 10727
mp 10369 10728 3106
mp 9581 10729 3106
mp 10226 10354 10730
refl 534
law 10732
subst 10209 534 128 10731 10733
+ 9656 490
= 1 10735
= 1 534
+ 127 18
s 10738
+ 10739 1
* 2885 1319
s 10741
= 10740 10742
imp 10743 89
all 10744
imp 10745 89
* 1 10742
+ 10747 10738
= 1282 10748
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
imp 10746 10753
imp 10754 89
= 1268 10742
imp 10756 89
all 10757
imp 10758 89
+ 10747 534
= 1282 10760
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
imp 10759 10765
imp 10766 89
* 4687 1282
s 10768
= 9400 10769
imp 10770 89
all 10771
imp 10772 89
* 1 10769
+ 10774 705
= 5719 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10773 10780
imp 10781 89
= 7 10769
imp 10783 89
all 10784
imp 10785 89
+ 10774 5
= 5719 10787
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
imp 10786 10792
imp 10793 89
= 534 1
imp 10794 10795
imp 10782 10796
* 4791 5719
s 10798
= 169 10799
imp 10800 89
all 10801
imp 10802 89
* 1 10799
+ 10804 17
= 5829 10805
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 10803 10810
imp 10811 89
= 7 10799
imp 10813 89
all 10814
imp 10815 89
+ 10804 5
= 5829 10817
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 10816 10822
imp 10823 89
imp 10824 104
imp 10812 10825
all 10826
* 298 5829
s 10828
= 169 10829
imp 10830 89
all 10831
imp 10832 89
* 1 10829
+ 10834 17
= 5616 10835
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 10833 10840
imp 10841 89
= 7 10829
imp 10843 89
all 10844
imp 10845 89
+ 10834 5
= 5616 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10846 10852
imp 10853 89
imp 10854 104
imp 10842 10855
all 10856
all 10857
= 5731 477
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 475 10863
imp 10864 89
= 5731 632
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 631 10870
imp 10871 89
imp 10872 104
imp 10865 10873
all 10874
all 10875
all 10876
spec 645 1319 3106
spec 10877 1290 10878
spec 10858 2458 10879
spec 10827 527 10880
spec 10797 8105 10881
mp 10767 10882 3106
+ 2125 1
= 10884 298
imp 10885 89
all 10886
imp 10887 89
imp 10888 216
= 680 2049
imp 10890 89
all 10891
imp 10892 89
= 2449 1291
= 169 5617
imp 10895 89
all 10896
imp 10897 89
imp 10898 772
all 10899
all 10900
* 6023 5
s 10902
= 1168 10903
imp 10904 89
all 10905
imp 10906 89
* 1 10903
+ 10908 379
= 17 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10907 10914
imp 10915 89
imp 10916 89
imp 10901 10917
imp 10918 89
imp 10919 89
imp 748 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 2547
imp 10929 89
imp 10930 89
imp 10894 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10893 10945
imp 10946 89
imp 10889 10947
imp 10948 89
* 2125 1319
s 10950
= 577 10951
imp 10952 89
all 10953
imp 10954 89
* 1 10951
+ 10956 127
= 1282 10957
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 10955 10962
imp 10963 89
+ 1169 168
= 10965 5733
= 10884 6494
imp 10967 89
all 10968
imp 10969 89
+ 2195 1
= 10971 6600
imp 10972 89
all 10973
imp 10974 89
+ 2049 298
= 10976 5841
* 2195 1282
s 10978
= 1168 10979
imp 10980 89
all 10981
imp 10982 89
* 1 10979
+ 10984 379
= 5719 10985
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 10983 10990
imp 10991 89
= 10971 576
imp 10993 89
all 10994
imp 10995 89
imp 10996 191
= 2116 2722
= 169 5732
imp 10999 89
all 11000
imp 11001 89
imp 11002 772
all 11003
all 11004
* 6484 5
s 11006
= 1168 11007
imp 11008 89
all 11009
imp 11010 89
* 1 11007
+ 11012 379
= 17 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11011 11018
imp 11019 89
imp 11020 89
imp 11005 11021
imp 11022 89
imp 11023 89
imp 748 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 2159
imp 11033 89
imp 11034 89
imp 10998 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 4616 11049
imp 11050 89
imp 10997 11051
imp 11052 89
= 10211 10769
imp 11054 89
all 11055
imp 11056 89
+ 10774 490
= 5719 11058
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 11057 11063
imp 11064 89
imp 11053 11065
imp 10992 11066
imp 10977 11067
imp 10975 11068
= 5595 7602
imp 11070 89
all 11071
imp 11072 89
+ 2014 5
= 11074 5952
* 4752 5719
s 11076
= 4724 11077
imp 11078 89
all 11079
imp 11080 89
* 1 11077
+ 11082 527
= 5829 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 11081 11088
imp 11089 89
= 5595 17
imp 11091 89
all 11092
imp 11093 89
imp 11094 191
= 25 1328
imp 11096 89
all 11097
imp 11098 89
= 1158 5605
imp 5645 2272
imp 11101 89
imp 11102 89
imp 11100 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11099 11117
imp 11118 89
imp 11095 11119
imp 11120 89
= 10430 10799
imp 11122 89
all 11123
imp 11124 89
+ 10804 10428
= 5829 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11125 11131
imp 11132 89
imp 11121 11133
imp 11090 11134
imp 11075 11135
imp 11073 11136
all 11137
= 5688 7742
imp 11139 89
all 11140
imp 11141 89
+ 1328 5
= 11143 6486
* 2815 5829
s 11145
= 680 11146
imp 11147 89
all 11148
imp 11149 89
* 1 11146
+ 11151 112
= 5616 11152
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 11150 11157
imp 11158 89
= 5688 17
imp 11160 89
all 11161
imp 11162 89
imp 11163 191
= 25 1291
imp 11165 89
all 11166
imp 11167 89
= 1158 5720
imp 5760 2272
imp 11170 89
imp 11171 89
imp 11169 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11168 11186
imp 11187 89
imp 11164 11188
imp 11189 89
* 4909 5829
s 11191
= 2636 11192
imp 11193 89
all 11194
imp 11195 89
* 1 11192
+ 11197 135
= 5616 11198
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 11196 11203
imp 11204 89
imp 11190 11205
imp 11159 11206
imp 11144 11207
imp 11142 11208
all 11209
all 11210
imp 7867 7724
imp 7866 11212
all 11213
all 11214
all 11215
spec 11216 1169 3106
spec 11211 112 11217
spec 11138 168 11218
spec 11069 8 11219
+ 5841 1
= 11221 6494
imp 11222 89
all 11223
imp 11224 89
= 10884 5841
imp 11226 89
all 11227
imp 11228 89
= 10971 5952
imp 11230 89
all 11231
imp 11232 89
+ 5952 1
= 11234 5
imp 11235 89
all 11236
imp 11237 89
= 10971 5
imp 11239 89
all 11240
imp 11241 89
imp 11238 11242
imp 11233 11243
= 5595 5
imp 11245 89
all 11246
imp 11247 89
imp 108 11248
imp 11094 11249
all 11250
spec 125 2458 3106
spec 11251 5733 11252
spec 11244 6388 11253
= 10971 6
imp 11255 89
all 11256
imp 11257 89
imp 10579 11258
spec 175 1169 3106
spec 11259 5732 11260
mp 9852 11261 10200
mp 11229 11254 11262
spec 102 5733 3106
mp 11225 11263 11264
mp 10970 11220 11265
s 193
= 10976 11267
= 10976 1
+ 51 10607
s 10608
s 10609
= 1 11272
= 11272 1
+ 10607 51
+ 51 10613
+ 11276 51
= 11277 1
+ 51 10612
+ 51 10614
= 11280 231
refl 11279
law 11282
subst 11281 10612 10607 10649 11283
+ 11276 1
+ 51 10639
= 11285 11286
spec 6740 10606 6741
spec 11287 51 11288
subst 11278 11279 11270 11284 11289
s 10607
= 1 11277
+ 10607 0
s 11293
+ 11276 0
s 11295
= 11296 193
add0 10607
law 11298
refl 11294
law 11300
subst 11297 11293 10607 11299 11301
addS 10607 0
law 11303
subst 11278 11294 11291 11302 11304
refl 11275
law 11306
subst 11292 11275 11291 11305 11307
= 11272 193
refl 11271
law 11310
subst 11309 10608 10607 10674 11311
subst 11274 11291 11275 11308 11312
subst 11274 11275 11270 11290 11313
subst 11273 11271 11270 11314 11311
+ 10616 8063
+ 8100 4067
= 11317 1
+ 51 10676
+ 51 10677
= 11320 231
refl 11319
law 11322
subst 11321 10676 10607 10695 11323
+ 8100 1
= 11325 10686
spec 6740 794 6741
spec 11326 8063 11327
subst 11318 11319 11270 11324 11328
+ 10616 168
+ 8100 298
= 11331 11325
refl 11330
law 11333
subst 11332 168 8063 10721 11334
+ 1 298
= 10976 11336
= 2049 1
= 1 8112
= 8112 1
+ 794 0
s 11341
+ 1197 0
s 11343
= 11344 193
add0 794
law 11346
refl 11342
law 11348
subst 11345 11341 794 11347 11349
addS 794 0
law 11351
subst 11340 11342 1169 11350 11352
refl 10628
law 11354
subst 11339 10628 1169 11353 11355
subst 11338 10628 10616 10635 11356
refl 10965
law 11358
subst 11337 1169 10616 11357 11359
subst 11269 11330 11316 11335 11360
subst 11269 11316 11270 11329 11361
subst 11269 11270 11271 11315 11362
subst 11268 9847 5731 10604 11363
mp 10966 11266 11364
mp 10964 11365 3106
= 17 0
imp 9877 11367
* 59 527
= 11369 17
imp 11370 89
imp 1265 11371
imp 11372 89
imp 11373 89
imp 2076 11374
imp 11375 89
imp 11376 89
imp 9627 11377
imp 11378 89
imp 11379 89
imp 9883 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
imp 9882 11394
imp 11395 89
imp 11368 11396
imp 11397 89
imp 10996 3573
+ 527 127
* 59 11400
= 11401 17
imp 11402 89
imp 1265 11403
imp 11404 89
imp 11405 89
imp 2152 11406
imp 11407 89
imp 11408 89
imp 11032 11409
imp 11410 89
imp 11411 89
imp 10998 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 4616 11426
imp 11427 89
imp 11399 11428
imp 11429 89
imp 10427 11430
imp 11398 11431
= 6911 379
imp 11433 89
all 11434
imp 11435 89
imp 11436 1999
+ 379 1
= 11438 1327
imp 11439 89
all 11440
imp 11441 89
+ 705 112
= 11443 1282
= 577 2016
imp 11445 89
all 11446
imp 11447 89
+ 2021 127
= 17 11449
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 11448 11454
imp 11455 89
imp 11456 89
imp 2013 11457
imp 11458 89
imp 11459 89
imp 748 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 2082
imp 11469 89
imp 11470 89
imp 9991 11471
imp 11472 89
imp 11473 89
imp 11444 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11442 11488
imp 11489 89
imp 11437 11490
imp 11491 89
= 6911 578
imp 11493 89
all 11494
imp 11495 89
imp 11496 191
= 1168 1327
imp 11498 89
all 11499
imp 11500 89
+ 1074 112
= 11502 1282
= 577 2197
imp 11504 89
all 11505
imp 11506 89
+ 2202 127
= 17 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
imp 11507 11513
imp 11514 89
imp 11515 89
imp 2194 11516
imp 11517 89
imp 11518 89
imp 748 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 2156
imp 11528 89
imp 11529 89
imp 9991 11530
imp 11531 89
imp 11532 89
imp 11503 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11501 11547
imp 11548 89
imp 11497 11549
imp 11550 89
= 5595 578
imp 11552 89
all 11553
imp 11554 89
imp 11555 216
= 1168 1328
imp 11557 89
all 11558
imp 11559 89
= 11502 5605
imp 11527 2229
imp 11562 89
imp 11563 89
imp 5645 11564
imp 11565 89
imp 11566 89
imp 11561 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11560 11581
imp 11582 89
imp 11556 11583
imp 11584 89
imp 11551 11585
imp 11492 11586
all 11587
= 7030 112
imp 11589 89
all 11590
imp 11591 89
imp 11592 1999
= 113 1290
imp 11594 89
all 11595
imp 11596 89
= 2308 5719
imp 10096 2360
imp 11599 89
imp 11600 89
imp 11598 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11597 11615
imp 11616 89
imp 11593 11617
imp 11618 89
= 7030 298
imp 11620 89
all 11621
imp 11622 89
imp 11623 191
= 680 1290
imp 11625 89
all 11626
imp 11627 89
= 2449 5719
imp 10096 2488
imp 11630 89
imp 11631 89
imp 11629 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11628 11646
imp 11647 89
imp 11624 11648
imp 11649 89
= 5688 298
imp 11651 89
all 11652
imp 11653 89
imp 11654 216
= 680 1291
imp 11656 89
all 11657
imp 11658 89
= 2449 5720
imp 5760 2547
imp 11661 89
imp 11662 89
imp 11660 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11659 11677
imp 11678 89
imp 11655 11679
imp 11680 89
imp 11650 11681
imp 11619 11682
all 11683
all 11684
spec 2573 794 3106
spec 11685 17 11686
spec 11588 5 11687
spec 11432 1 11688
mp 9831 11689 3106
mp 9581 11690 3106
mp 10949 11366 11691
mp 10755 10883 11692
refl 527
law 11694
subst 10737 527 8105 11693 11695
+ 1 18
= 11697 10735
= 1 127
= 7 10979
imp 11700 89
all 11701
imp 11702 89
+ 10984 5
= 5719 11704
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 11703 11709
imp 11710 89
= 1 5319
imp 11711 11712
imp 10396 11713
imp 9873 11714
= 169 10453
imp 11716 89
all 11717
imp 11718 89
+ 10458 17
= 5731 11720
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
imp 11719 11725
imp 11726 89
= 7 11077
imp 11728 89
all 11729
imp 11730 89
+ 11082 5
= 5829 11732
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 11731 11737
imp 11738 89
= 1 9908
imp 11739 11740
imp 11727 11741
imp 9947 11742
all 11743
= 169 10490
imp 11745 89
all 11746
imp 11747 89
+ 10495 17
= 5607 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11748 11754
imp 11755 89
= 7 11146
imp 11757 89
all 11758
imp 11759 89
+ 11151 5
= 5616 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 11760 11766
imp 11767 89
imp 11768 2901
imp 11756 11769
imp 10052 11770
all 11771
all 11772
= 10180 5608
imp 11774 89
all 11775
imp 11776 89
= 10180 2049
imp 11778 89
all 11779
imp 11780 89
= 5443 2014
imp 11782 89
all 11783
imp 11784 89
imp 10579 10188
imp 11785 11786
= 6077 17
imp 11788 89
all 11789
imp 11790 89
= 6077 5
imp 11792 89
all 11793
imp 11794 89
imp 108 11795
imp 11791 11796
all 11797
spec 125 794 3106
spec 11798 1169 11799
spec 11787 5732 11800
spec 102 794 3106
mp 11781 11801 11802
mp 9852 11803 3106
mp 11777 3106 11804
spec 11773 379 11805
spec 11744 127 11806
spec 11715 112 11807
mp 9846 11808 3106
mp 10369 11809 3106
mp 10964 11810 3106
refl 112
law 11812
subst 11699 112 2223 11811 11813
+ 5319 18
= 11815 1
+ 127 379
+ 5 11817
+ 1 11818
+ 490 128
= 10735 1
+ 5 379
+ 1 127
+ 11822 11823
+ 17 527
+ 11825 11822
= 11826 1
+ 1 11817
+ 5 11828
spec 8108 1 8109
spec 32 11817 11830
+ 379 11823
+ 5 11832
+ 527 11822
+ 17 11834
= 11835 25
= 11834 1
+ 1 2223
+ 5 5319
= 11839 8
+ 1 527
= 1275 11841
spec 15 379 3106
spec 11842 127 11843
refl 11838
law 11845
subst 11840 2223 11817 11844 11846
+ 527 8
+ 5 1275
= 11848 11849
+ 534 8
+ 5 9392
= 11851 11852
all 11853
spec 34 379 3106
spec 11854 1 11855
spec 11850 127 11856
subst 11837 11838 11828 11847 11857
refl 11833
law 11859
subst 11836 11832 11828 11858 11860
+ 11825 1
+ 17 1275
= 11862 11863
spec 8124 379 8125
spec 11864 11823 11865
subst 11827 11833 11829 11861 11866
subst 11827 11829 11819 11831 11867
+ 11822 128
+ 11825 490
= 11870 11862
+ 1 379
= 11438 11872
spec 15 127 3106
spec 11873 1 11874
refl 11869
law 11876
subst 11871 128 11823 11875 11877
+ 1 490
= 10735 11879
spec 11842 5 11843
refl 11820
law 11882
subst 11880 490 11822 11881 11883
subst 11821 11869 11824 11878 11884
subst 11821 11824 11819 11868 11885
subst 10736 11820 11819 11886 11883
+ 11817 13
+ 379 527
+ 5 17
+ 11889 11890
= 11891 1
+ 1 11822
+ 127 11893
+ 5 11825
+ 379 11895
= 11896 1
+ 127 11822
+ 1 11898
+ 379 11825
+ 5 11900
= 11901 8
+ 379 25
+ 17 11438
= 11903 11904
all 11850
spec 34 127 3106
spec 11906 5 11907
spec 11905 379 11908
refl 11899
law 11910
subst 11902 11898 11818 11909 11911
+ 379 8
+ 5 11438
= 11913 11914
spec 11906 1 11907
spec 11915 11822 11916
subst 11897 11899 11819 11912 11917
+ 379 13
+ 127 11919
+ 527 11890
+ 379 11921
= 11922 11438
= 11921 1
+ 5 9656
= 11925 8
refl 11879
law 11927
subst 11926 490 11822 11881 11928
spec 11850 5 11856
subst 11924 11879 11893 11929 11930
refl 11920
law 11932
subst 11923 11919 11893 11931 11933
+ 11889 1
+ 379 1275
= 11935 11936
+ 10428 1
= 11938 11848
all 11939
spec 23 127 3106
spec 11940 379 11941
spec 11937 13 11942
subst 11892 11920 11894 11934 11943
subst 11892 11894 11819 11918 11944
+ 11817 8
+ 11889 18
= 11947 11935
spec 8088 1 8089
refl 11946
law 11950
subst 11948 8 13 11949 11951
= 11815 11697
+ 2223 8
refl 11954
law 11955
subst 11953 2223 11817 11844 11956
subst 11816 11946 11888 11952 11957
subst 11816 11888 11819 11945 11958
subst 11816 11819 11820 11887 11959
subst 11698 2223 112 11814 11960
subst 10736 8105 527 11696 11961
subst 10208 128 534 10734 11962
subst 9655 490 705 10206 11963
mp 5357 3106 11964
intro 11965
gen 11966
mp 9583 9653 11967
intro 11968
dne 11969
mp 5355 3106 11970
intro 11971
gen 11972
mp 9480 9550 11973
intro 11974
dne 11975
mp 5320 3106 11976
intro 11977
gen 11978
mp 9395 9413 11979
intro 11980
dne 11981
mp 5318 3106 11982
intro 11983
gen 11984
mp 9359 9391 11985
intro 11986
dne 11987
mp 5294 3106 11988
intro 11989
gen 11990
mp 9310 9342 11991
intro 11992
dne 11993
mp 5293 3106 11994
intro 11995
gen 11996
mp 9261 9293 11997
intro 11998
dne 11999
intro 12000
intro 12001
intro 12002
gen 12003
gen 12004
gen 12005
intro 12006
intro 12007
gen 12008
mp 8540 9244 12009
mp 8325 8488 12010
intro 12011
intro 12012
intro 12013
intro 12014
intro 12015
intro 12016
intro 12017
intro 12018
intro 12019
gen 12020
gen 12021
gen 12022
gen 12023
gen 12024
gen 12025
gen 12026
gen 12027
gen 12028
gen 12029
mp 2920 8289 12030
intro 12031
= 7 168
imp 12033 89
all 12034
imp 12035 89
imp 3044 2654
all 12037
all 12038
all 12039
all 12040
imp 12041 1021
imp 12042 89
imp 12043 89
imp 901 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12036 12055
imp 2674 12056
all 12057
= 2 6
imp 12059 89
all 12060
imp 12061 89
= 577 0
imp 12063 89
all 12064
imp 12065 89
imp 12066 3046
all 12067
all 12068
all 12069
all 12070
imp 12071 1592
imp 12072 89
imp 12073 89
imp 901 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 12062 12085
ind 2674
= 135 527
imp 12088 2653
imp 12066 12089
all 12090
all 12091
all 12092
all 12093
imp 12094 962
imp 12095 89
imp 12096 89
imp 901 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
spec 12083 0 3106
= 0 894
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
imp 893 12111
imp 12112 89
= 135 379
= 0 2596
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
imp 2594 12119
imp 12120 89
= 0 2644
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
imp 2642 12126
imp 12127 89
imp 2634 12128
imp 12121 12129
imp 12114 12130
imp 12066 12131
all 12132
all 12133
all 12134
all 12135
imp 12113 89
imp 12136 12137
imp 12138 89
imp 12139 89
imp 12113 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
spec 12103 0 3106
* 51 0
s 12147
= 231 12148
imp 12149 89
all 12150
imp 12151 89
* 1 12148
+ 12153 0
= 0 12154
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
imp 12152 12159
imp 12160 89
= 135 127
* 576 0
s 12163
= 680 12164
imp 12165 89
all 12166
imp 12167 89
* 1 12164
+ 12169 112
= 0 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 12168 12175
imp 12176 89
* 855 0
s 12178
= 2636 12179
imp 12180 89
all 12181
imp 12182 89
* 1 12179
+ 12184 135
= 0 12185
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
imp 12183 12190
imp 12191 89
imp 2634 12192
imp 12177 12193
imp 12162 12194
imp 12066 12195
all 12196
all 12197
all 12198
all 12199
imp 12161 89
imp 12200 12201
imp 12202 89
imp 12203 89
imp 12161 12204
imp 12205 89
spec 12143 0 3106
= 3906 12148
spec 12150 0 3106
= 3906 1
= 1 12148
= 12148 193
mul0 51
law 12213
refl 12148
law 12215
subst 12212 12147 0 12214 12216
subst 12211 12148 51 12217 12216
subst 12210 51 12148 12218 4064
mp 12208 12209 12219
intro 12220
mp 12152 3106 12221
* 0 12148
+ 12223 0
= 0 12224
spec 12156 0 3106
= 1 12224
= 12224 1
= 12224 6108
= 12223 1
* 0 51
spec 49 51 3106
= 12223 48
refl 12223
law 12234
subst 12233 12148 51 12217 12235
subst 12230 12231 0 12232 12236
refl 12224
law 12238
subst 12229 12223 0 12237 12239
subst 12228 3491 0 3656 12240
subst 12227 12224 0 12241 12239
mp 12225 12226 12242
intro 12243
mp 12158 12222 12244
intro 12245
mp 12161 3106 12246
= 577 127
imp 12248 89
all 12249
imp 12250 89
spec 181 112 3106
= 2 127
imp 12253 89
all 12254
imp 12255 89
= 1168 0
imp 12257 89
all 12258
imp 12259 89
= 1168 5
imp 12261 89
all 12262
imp 12263 89
imp 97 12264
imp 12260 12265
= 4724 17
imp 12267 89
all 12268
imp 12269 89
= 4724 5
imp 12271 89
all 12272
imp 12273 89
imp 108 12274
imp 12270 12275
all 12276
spec 125 298 3106
spec 12277 0 12278
spec 12266 112 12279
mp 12066 12280 3106
spec 97 112 3106
mp 12256 12281 12282
mp 12251 12252 12283
intro 12284
dne 12285
intro 12286
intro 12287
intro 12288
intro 12289
gen 12290
gen 12291
gen 12292
gen 12293
mp 12200 3106 12294
mp 12161 12295 12246
intro 12296
mp 12203 12247 12297
intro 12298
mp 12206 12207 12299
intro 12300
mp 12145 12146 12301
intro 12302
mp 12105 12106 12303
intro 12304
intro 12305
mp 12086 12087 12306
= 25 168
imp 12308 89
all 12309
imp 12310 89
imp 186 108
imp 12311 12312
spec 125 1 3106
spec 124 193 12314
spec 12313 6 12315
spec 102 1 3106
mp 102 12316 12317
mp 12036 12318 3106
mp 2583 3106 12319
imp 4353 2926
all 12321
all 12322
all 12323
all 12324
imp 12325 1850
imp 12326 89
imp 12327 89
imp 901 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 2924 4618
all 12340
all 12341
all 12342
all 12343
imp 12344 1738
imp 12345 89
imp 12346 89
imp 901 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 4616 4718
all 12359
all 12360
all 12361
all 12362
imp 12363 5209
imp 12364 89
imp 12365 89
imp 901 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
= 1168 6
imp 12378 89
all 12379
imp 12380 89
= 11438 5
imp 12382 89
all 12383
imp 12384 89
imp 12381 12385
spec 267 112 3106
spec 12386 127 12387
mp 582 12388 3106
imp 4716 4841
all 12390
all 12391
all 12392
all 12393
= 680 4726
imp 12395 89
all 12396
imp 12397 89
+ 4731 112
= 17 12399
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
imp 12398 12404
imp 12405 89
imp 12406 89
imp 12394 12407
imp 12408 89
imp 12409 89
imp 901 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12270 191
= 25 527
imp 12423 89
all 12424
imp 12425 89
= 1158 794
= 1168 1330
imp 12428 89
all 12429
imp 12430 89
+ 1335 379
= 17 12432
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 12431 12437
imp 12438 89
imp 12439 89
imp 1326 12440
imp 12441 89
imp 12442 89
imp 748 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 12451 2272
imp 12452 89
imp 12453 89
imp 12427 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12426 12468
imp 12469 89
imp 12422 12470
imp 12471 89
imp 12472 89
all 12473
= 1268 17
imp 12475 89
all 12476
imp 12477 89
imp 12478 191
= 25 534
imp 12480 89
all 12481
imp 12482 89
= 1158 1197
imp 1318 2272
imp 12485 89
imp 12486 89
imp 12484 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12483 12501
imp 12502 89
imp 12479 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
spec 2578 127 3106
spec 12508 1 12509
imp 2727 2653
imp 4839 12511
all 12512
all 12513
all 12514
all 12515
= 680 2460
imp 12517 89
all 12518
imp 12519 89
+ 2465 112
= 17 12521
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 12520 12526
imp 12527 89
imp 12528 89
imp 12516 12529
imp 12530 89
imp 12531 89
imp 901 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
s 2005
+ 12544 1
= 12545 4726
imp 12546 89
all 12547
imp 12548 89
+ 4731 2005
= 17 12550
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
imp 12549 12555
imp 12556 89
= 169 2049
imp 12558 89
all 12559
imp 12560 89
imp 12561 715
all 12562
all 12563
imp 12564 89
imp 12557 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 803 340
imp 2454 12573
all 12574
all 12575
imp 12576 89
imp 12528 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
* 168 794
s 12586
= 7 12587
imp 12588 89
all 12589
imp 12590 89
* 1 12587
+ 12592 5
= 1197 12593
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
imp 12591 12598
imp 12599 89
imp 12600 340
imp 698 12601
all 12602
all 12603
imp 12604 89
imp 694 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
all 12613
= 1160 707
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 704 12619
imp 12620 89
imp 12621 340
imp 698 12622
all 12623
all 12624
imp 12625 89
imp 694 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
all 12634
all 12635
spec 730 112 3106
spec 12636 17 12637
spec 12614 578 12638
spec 12585 128 12639
= 135 1319
imp 12641 2653
imp 2726 12642
all 12643
all 12644
all 12645
all 12646
= 680 2127
imp 12648 89
all 12649
imp 12650 89
+ 2132 112
= 17 12652
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
imp 12651 12657
imp 12658 89
imp 12659 89
imp 12647 12660
imp 12661 89
imp 12662 89
imp 901 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
= 577 5605
imp 12675 89
all 12676
imp 12677 89
imp 6808 2653
imp 12678 12679
all 12680
all 12681
all 12682
all 12683
= 680 2197
imp 12685 89
all 12686
imp 12687 89
+ 2202 112
= 17 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 12688 12694
imp 12695 89
imp 12696 89
imp 12684 12697
imp 12698 89
imp 12699 89
imp 901 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
+ 794 379
s 12712
+ 12713 1
= 12714 2127
imp 12715 89
all 12716
imp 12717 89
+ 2132 12712
= 17 12719
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 12718 12724
imp 12725 89
imp 12726 89
imp 12647 12727
imp 12728 89
imp 12729 89
imp 901 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
spec 12709 9656 3106
= 112 894
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
imp 893 12744
imp 12745 89
= 534 2596
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
imp 2594 12751
imp 12752 89
= 534 2644
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 2642 12758
imp 12759 89
imp 2634 12760
imp 12753 12761
imp 2727 12762
imp 4839 12763
all 12764
all 12765
all 12766
all 12767
+ 705 127
s 12769
+ 12770 1
= 12771 2460
imp 12772 89
all 12773
imp 12774 89
+ 2465 12769
= 112 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 12775 12781
imp 12782 89
imp 12783 89
imp 12768 12784
imp 12785 89
imp 12786 89
imp 12746 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
spec 12736 5 3106
imp 12557 89
imp 12394 12794
imp 12795 89
imp 12796 89
imp 901 12797
imp 12798 89
spec 12790 1 3106
= 231 1074
imp 12801 89
all 12802
imp 12803 89
= 231 1169
imp 12805 89
all 12806
imp 12807 89
= 7 2693
imp 12809 89
all 12810
imp 12811 89
+ 2698 5
= 534 12813
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 12812 12818
imp 12819 89
= 7 3498
imp 12821 89
all 12822
imp 12823 89
+ 3503 5
= 112 12825
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 12824 12830
imp 12831 89
imp 12820 12832
imp 12808 12833
spec 12563 0 3106
spec 12834 0 12835
spec 235 534 3106
mp 12804 12836 12837
mp 6861 12838 3106
mp 901 3106 12839
= 112 1160
imp 12841 89
= 577 1327
imp 12843 89
all 12844
imp 12845 89
= 2510 1328
imp 12847 89
all 12848
imp 12849 89
= 2181 1291
imp 12851 89
all 12852
imp 12853 89
* 1087 1197
s 12855
= 7 12856
imp 12857 89
all 12858
imp 12859 89
* 1 12856
+ 12861 5
= 1160 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 12860 12867
imp 12868 89
* 1087 527
s 12870
= 7 12871
imp 12872 89
all 12873
imp 12874 89
* 1 12871
+ 12876 5
= 534 12877
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
imp 12875 12882
imp 12883 89
imp 12869 12884
imp 12854 12885
= 169 2722
imp 12887 89
all 12888
imp 12889 89
* 168 1160
s 12891
= 7 12892
imp 12893 89
all 12894
imp 12895 89
* 1 12892
+ 12897 5
= 1327 12898
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
imp 12896 12903
imp 12904 89
imp 12905 714
imp 12890 12906
all 12907
spec 12908 298 3106
spec 12886 25 12909
= 2181 6
imp 12911 89
all 12912
imp 12913 89
imp 12264 12914
spec 175 298 3106
spec 12915 1160 12916
mp 12846 12917 3106
mp 12850 12910 12918
= 1168 1290
imp 12920 89
all 12921
imp 12922 89
= 133 1290
* 578 1197
s 12925
= 577 12926
imp 12927 89
all 12928
imp 12929 89
* 1 12926
+ 12931 127
= 1160 12932
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 12930 12937
imp 12938 89
= 1168 112
imp 12940 89
all 12941
imp 12942 89
imp 12943 191
= 113 379
imp 12945 89
all 12946
imp 12947 89
= 2308 705
imp 2041 2385
imp 12950 89
imp 12951 89
imp 12949 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12948 12966
imp 12967 89
imp 12944 12968
imp 12969 89
= 5892 12856
imp 12971 89
all 12972
imp 12973 89
+ 12861 5890
= 1160 12975
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
imp 12974 12980
imp 12981 89
imp 12970 12982
imp 12939 12983
imp 12924 12984
imp 12923 12985
= 4724 1319
imp 12987 89
all 12988
imp 12989 89
= 490 1319
* 844 1160
s 12992
= 1168 12993
imp 12994 89
all 12995
imp 12996 89
* 1 12993
+ 12998 379
= 1327 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12997 13004
imp 13005 89
* 1722 1160
s 13007
= 10211 13008
imp 13009 89
all 13010
imp 13011 89
* 1 13008
+ 13013 490
= 1327 13014
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 13012 13019
imp 13020 89
imp 12472 13021
imp 13006 13022
imp 12991 13023
imp 12990 13024
all 13025
= 1268 1282
imp 13027 89
all 13028
imp 13029 89
= 10428 1282
* 1000 1327
s 13032
= 680 13033
imp 13034 89
all 13035
imp 13036 89
* 1 13033
+ 13038 112
= 1290 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13037 13044
imp 13045 89
* 1639 1327
s 13047
= 2636 13048
imp 13049 89
all 13050
imp 13051 89
* 1 13048
+ 13053 135
= 1290 13054
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 13052 13059
imp 13060 89
imp 12505 13061
imp 13046 13062
imp 13031 13063
imp 13030 13064
all 13065
all 13066
= 577 5719
imp 13068 89
all 13069
imp 13070 89
imp 6881 7001
imp 13071 13072
all 13073
all 13074
all 13075
spec 13076 112 3106
spec 13067 17 13077
spec 13026 5 13078
spec 12986 1 13079
mp 12846 13080 3106
mp 4840 13081 3106
all 12908
= 169 5605
imp 13084 89
all 13085
imp 13086 89
imp 9374 803
imp 13087 13088
all 13089
all 13090
= 1168 1291
imp 13092 89
all 13093
imp 13094 89
* 578 527
s 13096
= 7 13097
imp 13098 89
all 13099
imp 13100 89
* 1 13097
+ 13102 5
= 534 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 13101 13108
imp 13109 89
= 7 12926
imp 13111 89
all 13112
imp 13113 89
+ 12931 5
= 1160 13115
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
imp 13114 13120
imp 13121 89
imp 13110 13122
imp 13095 13123
imp 13091 13124
= 169 5720
imp 13126 89
all 13127
imp 13128 89
imp 9325 12600
imp 13129 13130
all 13131
all 13132
imp 714 12905
imp 12890 13134
imp 13133 13135
all 13136
* 168 1197
s 13138
= 7 13139
imp 13140 89
all 13141
imp 13142 89
* 1 13139
+ 13144 5
= 1160 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13143 13150
imp 13151 89
imp 9276 13152
imp 526 13153
all 13154
all 13155
imp 803 9374
imp 811 13157
imp 13156 13158
all 13159
all 13160
* 168 1282
s 13162
= 7 13163
imp 13164 89
all 13165
imp 13166 89
* 1 13163
+ 13168 5
= 5719 13169
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 13167 13174
imp 13175 89
= 1327 536
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
imp 533 13181
imp 13182 89
imp 13176 13183
imp 526 13184
all 13185
all 13186
= 1197 658
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 656 13192
imp 13193 89
imp 13194 9325
imp 811 13195
imp 13187 13196
all 13197
all 13198
all 13199
* 168 5719
s 13201
= 7 13202
imp 13203 89
all 13204
imp 13205 89
* 1 13202
+ 13207 5
= 5829 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13206 13213
imp 13214 89
imp 13215 543
imp 526 13216
all 13217
all 13218
imp 818 9276
imp 811 13220
imp 13219 13221
all 13222
all 13223
all 13224
all 13225
= 5616 796
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 793 13231
imp 13232 89
imp 13233 543
imp 526 13234
all 13235
all 13236
= 5719 536
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
imp 533 13242
imp 13243 89
imp 818 13244
imp 811 13245
imp 13237 13246
all 13247
all 13248
all 13249
all 13250
all 13251
spec 827 794 3106
spec 13252 705 13253
spec 13226 379 13254
spec 13200 127 13255
spec 13161 2014 13256
spec 13137 112 13257
spec 13125 17 13258
mp 13083 13259 3106
mp 4716 13260 3106
mp 2603 13261 3106
mp 6043 13082 13262
mp 2634 13263 3106
mp 6058 12919 13264
intro 13265
= 128 1327
imp 13267 89
all 13268
imp 13269 89
= 127 1
imp 13271 89
imp 13272 12264
imp 12385 13273
spec 210 112 3106
spec 13274 1160 13275
spec 12386 1160 12387
mp 4716 13277 3106
mp 13270 13276 13278
mp 12842 13279 3106
mp 12846 13266 13280
mp 2651 3106 13281
intro 13282
s 133
+ 13284 1
s 6
* 13286 527
s 13287
= 13285 13288
imp 13289 89
all 13290
imp 13291 89
* 1 13288
+ 13293 133
= 534 13294
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13292 13299
imp 13300 89
subst 11699 112 1160 3106 11813
s 11890
+ 13303 1
= 13304 5696
imp 13305 89
all 13306
imp 13307 89
+ 5701 11890
= 534 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 13308 13314
imp 13315 89
* 1328 379
s 13317
= 680 13318
imp 13319 89
all 13320
imp 13321 89
* 1 13318
+ 13323 112
= 527 13324
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 13322 13329
imp 13330 89
= 5478 13318
imp 13332 89
all 13333
imp 13334 89
+ 13323 1160
= 527 13336
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 13335 13341
imp 13342 89
* 1291 527
s 13344
= 6911 13345
imp 13346 89
all 13347
imp 13348 89
* 1 13345
+ 13350 1327
= 534 13351
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
imp 13349 13356
imp 13357 89
= 7 13345
imp 13359 89
all 13360
imp 13361 89
+ 13350 5
= 534 13363
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
imp 13362 13368
imp 13369 89
= 1160 1
imp 13370 13371
imp 13358 13372
* 2722 534
s 13374
= 169 13375
imp 13376 89
all 13377
imp 13378 89
* 1 13375
+ 13380 17
= 705 13381
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 13379 13386
imp 13387 89
= 7 13375
imp 13389 89
all 13390
imp 13391 89
+ 13380 5
= 705 13393
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 13392 13398
imp 13399 89
imp 13400 104
imp 13388 13401
all 13402
spec 5569 1160 5590
spec 13403 1197 13404
spec 13373 17 13405
* 1328 794
s 13407
= 5478 13408
imp 13409 89
all 13410
imp 13411 89
* 1 13408
+ 13413 1160
= 1197 13414
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 13412 13419
imp 13420 89
= 6911 1328
imp 13422 89
all 13423
imp 13424 89
= 7030 1291
imp 13426 89
all 13427
imp 13428 89
* 1291 1197
s 13430
= 7 13431
imp 13432 89
all 13433
imp 13434 89
* 1 13431
+ 13436 5
= 1160 13437
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
imp 13435 13442
imp 13443 89
imp 13444 13370
imp 13429 13445
spec 12908 1160 3106
spec 13446 1197 13447
spec 92 2014 3106
mp 13425 13448 13449
mp 13421 13450 3106
mp 13343 13406 13451
* 6 527
s 13453
= 577 13454
imp 13455 89
all 13456
imp 13457 89
* 1 13454
+ 13459 127
= 534 13460
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 13458 13465
imp 13466 89
subst 13467 112 1160 3106 3106
mp 13331 13452 13468
s 7070
+ 13470 1
= 13471 5696
imp 13472 89
all 13473
imp 13474 89
+ 5701 7070
= 534 13476
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
imp 13475 13481
imp 13482 89
= 6911 705
imp 13484 89
all 13485
imp 13486 89
imp 13487 191
= 9405 1327
imp 13489 89
all 13490
imp 13491 89
+ 1160 112
= 13493 1282
= 169 5719
imp 13495 89
all 13496
imp 13497 89
imp 13498 772
all 13499
all 13500
* 2722 5
s 13502
= 577 13503
imp 13504 89
all 13505
imp 13506 89
* 1 13503
+ 13508 127
= 17 13509
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 13507 13514
imp 13515 89
imp 13516 89
imp 13501 13517
imp 13518 89
imp 13519 89
imp 748 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 2156
imp 13529 89
imp 13530 89
imp 9991 13531
imp 13532 89
imp 13533 89
imp 13494 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13492 13548
imp 13549 89
imp 13488 13550
imp 13551 89
= 527 0
imp 13487 13553
* 59 1197
= 13555 17
imp 13556 89
imp 1265 13557
imp 13558 89
imp 13559 89
imp 13528 13560
imp 13561 89
imp 13562 89
imp 9991 13563
imp 13564 89
imp 13565 89
imp 13494 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13492 13580
imp 13581 89
imp 13554 13582
imp 13583 89
= 7030 794
imp 13585 89
all 13586
imp 13587 89
= 534 0
imp 13588 13589
+ 794 1
= 13591 1290
imp 13592 89
all 13593
imp 13594 89
+ 1327 112
= 13596 5719
= 577 9432
imp 13598 89
all 13599
imp 13600 89
+ 9437 127
= 17 13602
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 13601 13607
imp 13608 89
imp 13609 89
imp 9430 13610
imp 13611 89
imp 13612 89
imp 748 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
* 59 1160
= 13622 17
imp 13623 89
imp 1265 13624
imp 13625 89
imp 13626 89
imp 13621 13627
imp 13628 89
imp 13629 89
imp 10096 13630
imp 13631 89
imp 13632 89
imp 13597 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 13595 13647
imp 13648 89
imp 13590 13649
imp 13650 89
imp 13588 191
imp 13621 2156
imp 13653 89
imp 13654 89
imp 10096 13655
imp 13656 89
imp 13657 89
imp 13597 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13595 13672
imp 13673 89
imp 13652 13674
imp 13675 89
imp 13676 10795
imp 13651 13677
+ 2722 1
= 13679 1197
imp 13680 89
all 13681
imp 13682 89
imp 13683 1999
= 10180 1319
imp 13685 89
all 13686
imp 13687 89
+ 1290 112
= 13689 5829
= 169 5832
imp 13691 89
all 13692
imp 13693 89
imp 13694 772
all 13695
all 13696
* 5608 5
s 13698
= 1168 13699
imp 13700 89
all 13701
imp 13702 89
* 1 13699
+ 13704 379
= 17 13705
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
imp 13703 13710
imp 13711 89
imp 13712 89
imp 13697 13713
imp 13714 89
imp 13715 89
imp 748 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
= 577 9499
imp 13725 89
all 13726
imp 13727 89
+ 9504 127
= 17 13729
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
imp 13728 13734
imp 13735 89
imp 13736 89
imp 9497 13737
imp 13738 89
imp 13739 89
imp 748 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 2082
imp 13749 89
imp 13750 89
imp 13724 13751
imp 13752 89
imp 13753 89
imp 13690 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
imp 13688 13768
imp 13769 89
imp 13684 13770
imp 13771 89
imp 13683 191
imp 13748 2156
imp 13774 89
imp 13775 89
imp 13724 13776
imp 13777 89
imp 13778 89
imp 13690 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13688 13793
imp 13794 89
imp 13773 13795
imp 13796 89
imp 13797 104
imp 13772 13798
all 13799
+ 5605 1
= 13801 112
imp 13802 89
all 13803
imp 13804 89
imp 13805 1999
= 113 1282
imp 13807 89
all 13808
imp 13809 89
= 2308 5616
= 169 5943
imp 13812 89
all 13813
imp 13814 89
imp 13815 772
all 13816
all 13817
* 5723 5
s 13819
= 1168 13820
imp 13821 89
all 13822
imp 13823 89
* 1 13820
+ 13825 379
= 17 13826
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
imp 13824 13831
imp 13832 89
imp 13833 89
imp 13818 13834
imp 13835 89
imp 13836 89
imp 748 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13845 2360
imp 13846 89
imp 13847 89
imp 13811 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13810 13862
imp 13863 89
imp 13806 13864
imp 13865 89
imp 13805 191
imp 13845 2385
imp 13868 89
imp 13869 89
imp 13811 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
imp 13810 13884
imp 13885 89
imp 13867 13886
imp 13887 89
imp 13888 104
imp 13866 13889
all 13890
all 13891
spec 2411 1160 3106
spec 13892 534 13893
spec 13800 527 13894
spec 13678 1 13895
mp 13584 13896 3106
= 7030 5
imp 13898 89
all 13899
imp 13900 89
imp 13901 1999
= 8 1290
imp 13903 89
all 13904
imp 13905 89
= 1497 5719
imp 1546 2082
imp 13908 89
imp 13909 89
imp 10096 13910
imp 13911 89
imp 13912 89
imp 13907 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 13906 13927
imp 13928 89
imp 13902 13929
imp 13930 89
+ 1160 534
= 13932 9931
= 9654 42
= 705 17
imp 13934 13935
+ 1 794
= 13937 13
= 794 5
imp 13938 13939
all 13940
spec 46 534 3106
spec 13941 5 13942
spec 13936 1160 13943
+ 1327 705
= 13945 1
+ 1327 17
= 1 13947
= 42 1290
subst 13949 112 1160 3106 3106
refl 9931
law 13951
subst 13948 9931 1327 13950 13952
subst 13946 1327 9931 13953 3106
mp 13933 13944 13954
subst 10209 534 5 13955 10733
imp 438 1999
= 2308 127
imp 1439 2360
imp 13959 89
imp 13960 89
imp 13958 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 121 13975
imp 13976 89
imp 13957 13977
imp 13978 89
subst 13979 112 1160 3106 3106
subst 13931 5 534 13956 13980
mp 13552 13897 13981
subst 13483 527 1 13982 3106
subst 13316 1197 17 13469 13983
subst 13301 1160 112 13302 13984
mp 2651 3106 13985
intro 13986
mp 12842 13283 13987
intro 13988
dne 13989
intro 13990
intro 13991
intro 13992
intro 13993
gen 13994
gen 13995
gen 13996
gen 13997
mp 12394 3106 13998
mp 12557 13999 3106
intro 14000
mp 12796 12840 14001
intro 14002
mp 12799 12800 14003
intro 14004
mp 12792 12793 14005
intro 14006
mp 12738 12739 14007
intro 14008
intro 14009
mp 12564 3106 3106
intro 14011
intro 14012
mp 12566 3106 14013
intro 14014
dne 14015
mp 12564 14010 14016
intro 14017
mp 12557 3106 3106
intro 14019
intro 14020
mp 12566 3106 14021
intro 14022
dne 14023
mp 12557 14018 14024
intro 14025
mp 12567 14026 3106
mp 12711 3106 14027
intro 14028
gen 14029
mp 12569 3106 14030
intro 14031
dne 14032
mp 12674 3106 14033
intro 14034
gen 14035
mp 12572 12640 14036
intro 14037
dne 14038
mp 12543 3106 14039
intro 14040
gen 14041
mp 12474 12510 14042
intro 14043
dne 14044
mp 12421 3106 14045
intro 14046
gen 14047
mp 2003 12389 14048
intro 14049
dne 14050
intro 14051
mp 694 3106 3106
intro 14053
intro 14054
mp 2660 3106 14055
intro 14056
dne 14057
mp 694 14052 14058
intro 14059
mp 2659 3106 3106
intro 14061
intro 14062
mp 2660 3106 14063
intro 14064
dne 14065
mp 2659 14060 14066
intro 14067
mp 2661 3106 3106
intro 14069
intro 14070
mp 2663 3106 14071
intro 14072
dne 14073
mp 2661 14068 14074
intro 14075
mp 2663 3106 3694
intro 14077
dne 14078
mp 901 14076 14079
intro 14080
mp 2664 14081 3106
mp 12377 3106 14082
intro 14083
gen 14084
mp 2666 3106 14085
intro 14086
dne 14087
mp 12358 3106 14088
intro 14089
gen 14090
mp 2669 3106 14091
intro 14092
dne 14093
mp 12339 3106 14094
intro 14095
gen 14096
mp 2672 12320 14097
intro 14098
dne 14099
intro 14100
intro 14101
gen 14102
mp 12058 12307 14103
gen 14104
mp 2676 12032 14105
intro 14106
= 918 17
imp 14108 89
all 14109
imp 14110 89
imp 14111 191
= 25 298
imp 14113 89
all 14114
imp 14115 89
= 1158 844
imp 2457 4859
imp 14118 89
imp 14119 89
imp 748 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 2272
imp 14129 89
imp 14130 89
imp 14117 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14116 14145
imp 14146 89
imp 14112 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
all 14152
imp 2578 14153
all 14154
imp 3598 89
all 14156
imp 14157 89
all 14158
ind 2578
spec 14156 0 3106
spec 4201 1 4202
= 0 1
imp 14163 89
imp 14164 244
imp 97 14165
spec 210 0 3106
spec 14166 1 14167
spec 97 1 3106
mp 97 14168 14169
refl 0
law 14171
subst 191 0 1 3106 14172
mp 191 3106 14173
intro 14174
mp 14164 14170 14175
mp 244 14162 14176
mp 4200 14161 14177
intro 14178
mp 14158 3106 14179
intro 14180
imp 244 1402
imp 3469 2417
imp 14183 89
imp 14184 89
imp 4179 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 4178 14199
imp 14200 89
imp 14182 14201
imp 14202 89
spec 14156 51 3106
subst 6786 1 0 3106 8054
subst 14203 0 1 14205 3659
mp 14203 14204 14206
intro 14207
mp 14158 3106 14208
intro 14209
mp 192 14181 14210
intro 14211
dne 14212
gen 14213
mp 14159 14160 14214
spec 198 1 3106
mp 192 14216 3106
= 2510 112
imp 14218 89
all 14219
imp 14220 89
imp 14221 191
= 113 576
imp 14223 89
all 14224
imp 14225 89
= 2308 1000
imp 2544 2385
imp 14228 89
imp 14229 89
imp 14227 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 14226 14244
imp 14245 89
imp 14222 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 2634 89
all 14252
= 1168 17
imp 14254 89
all 14255
imp 14256 89
imp 14257 191
= 25 379
imp 14259 89
all 14260
imp 14261 89
= 1158 705
imp 2041 2272
imp 14264 89
imp 14265 89
imp 14263 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 14262 14280
imp 14281 89
imp 14258 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
spec 14287 1 3106
= 2181 127
imp 14289 89
all 14290
imp 14291 89
imp 14292 191
= 128 578
imp 14294 89
all 14295
imp 14296 89
= 2005 1074
imp 2222 9886
imp 14299 89
imp 14300 89
imp 14298 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14297 14315
imp 14316 89
imp 14293 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
= 1168 298
imp 14323 89
all 14324
imp 14325 89
imp 14326 191
= 680 379
imp 14328 89
all 14329
imp 14330 89
= 2449 705
imp 2041 2488
imp 14333 89
imp 14334 89
imp 14332 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
imp 14331 14349
imp 14350 89
imp 14327 14351
imp 14352 89
imp 14353 89
all 14354
imp 12474 89
spec 14356 6 3106
+ 1722 1
= 14358 379
imp 14359 89
all 14360
imp 14361 89
imp 14362 191
= 11438 844
imp 14364 89
all 14365
imp 14366 89
= 11443 1169
imp 12890 772
all 14369
all 14370
* 4752 5
s 14372
= 1168 14373
imp 14374 89
all 14375
imp 14376 89
* 1 14373
+ 14378 379
= 17 14379
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 14377 14384
imp 14385 89
imp 14386 89
imp 14371 14387
imp 14388 89
imp 14389 89
imp 748 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 11468 2156
imp 14399 89
imp 14400 89
imp 14398 14401
imp 14402 89
imp 14403 89
imp 14368 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 14367 14418
imp 14419 89
imp 14363 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14292 216
imp 2076 2229
imp 14427 89
imp 14428 89
imp 2222 14429
imp 14430 89
imp 14431 89
imp 14298 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14297 14446
imp 14447 89
imp 14426 14448
imp 14449 89
spec 14423 8 3106
= 14358 5
imp 14452 89
all 14453
imp 14454 89
= 18 0
imp 14455 14456
= 8 844
imp 14458 89
all 14459
imp 14460 89
= 1497 1169
* 59 5319
= 14463 17
imp 14464 89
imp 1265 14465
imp 14466 89
imp 14467 89
imp 1546 14468
imp 14469 89
imp 14470 89
imp 14398 14471
imp 14472 89
imp 14473 89
imp 14462 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14461 14488
imp 14489 89
imp 14457 14490
imp 14491 89
subst 11699 112 168 3106 11813
imp 12943 1999
imp 2041 2360
imp 14495 89
imp 14496 89
imp 12949 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 12948 14511
imp 14512 89
imp 14494 14513
imp 14514 89
= 4724 127
imp 14516 89
all 14517
imp 14518 89
imp 14519 11367
= 128 527
imp 14521 89
all 14522
imp 14523 89
= 2005 794
imp 12451 11377
imp 14526 89
imp 14527 89
imp 14525 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14524 14542
imp 14543 89
imp 14520 14544
imp 14545 89
= 4724 576
imp 14547 89
all 14548
imp 14549 89
imp 14550 191
= 577 527
imp 14552 89
all 14553
imp 14554 89
= 2116 794
imp 12451 2159
imp 14557 89
imp 14558 89
imp 14556 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 14555 14573
imp 14574 89
imp 14551 14575
imp 14576 89
= 14358 576
imp 14578 89
all 14579
imp 14580 89
imp 14581 3573
= 577 844
imp 14583 89
all 14584
imp 14585 89
= 2116 1169
imp 14398 11409
imp 14588 89
imp 14589 89
imp 14587 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 14586 14604
imp 14605 89
imp 14582 14606
imp 14607 89
imp 14577 14608
imp 14546 14609
= 1268 379
imp 14611 89
all 14612
imp 14613 89
imp 14614 1999
= 11438 534
imp 14616 89
all 14617
imp 14618 89
= 11443 1197
imp 1318 11471
imp 14621 89
imp 14622 89
imp 14620 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14619 14637
imp 14638 89
imp 14615 14639
imp 14640 89
= 1268 578
imp 14642 89
all 14643
imp 14644 89
imp 14645 191
= 1168 534
imp 14647 89
all 14648
imp 14649 89
= 11502 1197
imp 1318 11530
imp 14652 89
imp 14653 89
imp 14651 14654
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14650 14668
imp 14669 89
imp 14646 14670
imp 14671 89
+ 1639 1
= 14673 578
imp 14674 89
all 14675
imp 14676 89
imp 14677 216
= 1168 1000
imp 14679 89
all 14680
imp 14681 89
= 11502 2049
imp 13087 772
all 14684
all 14685
* 2815 5
s 14687
= 1168 14688
imp 14689 89
all 14690
imp 14691 89
* 1 14688
+ 14693 379
= 17 14694
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14692 14699
imp 14700 89
imp 14701 89
imp 14686 14702
imp 14703 89
imp 14704 89
imp 748 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 14713 11564
imp 14714 89
imp 14715 89
imp 14683 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14682 14730
imp 14731 89
imp 14678 14732
imp 14733 89
imp 14672 14734
imp 14641 14735
all 14736
= 9400 112
imp 14738 89
all 14739
imp 14740 89
imp 14741 1999
= 113 705
imp 14743 89
all 14744
imp 14745 89
= 2308 1160
= 1168 13503
imp 14748 89
all 14749
imp 14750 89
+ 13508 379
= 17 14752
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
imp 14751 14757
imp 14758 89
imp 14759 89
imp 13501 14760
imp 14761 89
imp 14762 89
imp 748 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14771 2360
imp 14772 89
imp 14773 89
imp 14747 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 14746 14788
imp 14789 89
imp 14742 14790
imp 14791 89
= 9400 298
imp 14793 89
all 14794
imp 14795 89
imp 14796 191
= 680 705
imp 14798 89
all 14799
imp 14800 89
= 2449 1160
imp 14771 2488
imp 14803 89
imp 14804 89
imp 14802 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14801 14819
imp 14820 89
imp 14797 14821
imp 14822 89
+ 1075 1
= 14824 298
imp 14825 89
all 14826
imp 14827 89
imp 14828 216
= 680 1074
imp 14830 89
all 14831
imp 14832 89
= 2449 2014
imp 13129 772
all 14835
all 14836
* 2766 5
s 14838
= 1168 14839
imp 14840 89
all 14841
imp 14842 89
* 1 14839
+ 14844 379
= 17 14845
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 14843 14850
imp 14851 89
imp 14852 89
imp 14837 14853
imp 14854 89
imp 14855 89
imp 748 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14864 2547
imp 14865 89
imp 14866 89
imp 14834 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14833 14881
imp 14882 89
imp 14829 14883
imp 14884 89
imp 14823 14885
imp 14792 14886
all 14887
all 14888
spec 2573 127 3106
spec 14889 17 14890
spec 14737 5 14891
spec 14610 1 14892
mp 14515 14893 3106
mp 14353 14894 3106
subst 14492 168 112 14493 14895
mp 14450 14451 14896
intro 14897
mp 14425 3106 14898
intro 14899
gen 14900
mp 14355 14357 14901
intro 14902
dne 14903
mp 14322 3106 14904
intro 14905
gen 14906
mp 14253 14288 14907
intro 14908
dne 14909
mp 14251 3106 14910
intro 14911
gen 14912
mp 196 14217 14913
intro 14914
dne 14915
mp 14152 3106 14916
intro 14917
+ 756 1
= 14919 5
imp 14920 89
all 14921
imp 14922 89
imp 14923 1402
= 1497 578
imp 12561 772
all 14926
all 14927
= 1168 4726
imp 14929 89
all 14930
imp 14931 89
+ 4731 379
= 17 14933
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
imp 14932 14938
imp 14939 89
imp 14940 89
imp 14928 14941
imp 14942 89
imp 14943 89
imp 748 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 2417
imp 14953 89
imp 14954 89
imp 14925 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 2583 14969
imp 14970 89
imp 14924 14971
imp 14972 89
spec 14150 51 3106
= 918 5
imp 14975 89
all 14976
imp 14977 89
imp 14978 1402
= 1497 844
imp 14128 2417
imp 14981 89
imp 14982 89
imp 14980 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 4379 14997
imp 14998 89
imp 14979 14999
imp 15000 89
spec 1493 6 3106
subst 15001 0 1 14205 15002
mp 14973 14974 15003
intro 15004
mp 14152 3106 15005
intro 15006
mp 192 14918 15007
intro 15008
dne 15009
gen 15010
intro 15011
gen 15012
mp 14155 14215 15013
mp 2579 14107 15014
intro 15015
imp 2302 89
= 112 17
imp 15018 89
= 17 112
imp 15020 89
imp 3376 89
= 577 5
imp 15023 89
all 15024
imp 15025 89
imp 15022 15026
imp 650 15027
spec 210 17 3106
spec 15028 112 15029
imp 12264 89
= 8 379
imp 15032 89
all 15033
imp 15034 89
imp 15031 15035
spec 1910 112 3106
spec 15036 17 15037
mp 15017 15038 3106
mp 2307 15030 15039
subst 3348 17 112 3106 3664
mp 15018 3106 15041
intro 15042
mp 15021 15040 15043
imp 2185 14456
imp 2152 14468
imp 15046 89
imp 15047 89
imp 2222 15048
imp 15049 89
imp 15050 89
imp 2187 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 582 15065
imp 15066 89
imp 15045 15067
imp 15068 89
imp 2110 1999
imp 2152 2082
imp 15071 89
imp 15072 89
imp 2041 15073
imp 15074 89
imp 15075 89
imp 2117 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 2115 15090
imp 15091 89
imp 15070 15092
imp 15093 89
imp 1998 11367
imp 2041 11377
imp 15096 89
imp 15097 89
imp 2006 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 2004 15112
imp 15113 89
imp 15095 15114
imp 15115 89
+ 576 5
= 15117 379
= 4724 379
imp 15119 89
all 15120
imp 15121 89
= 112 0
imp 15122 15123
= 11438 527
imp 15125 89
all 15126
imp 15127 89
= 11443 794
* 59 534
= 15130 17
imp 15131 89
imp 1265 15132
imp 15133 89
imp 15134 89
imp 11468 15135
imp 15136 89
imp 15137 89
imp 12451 15138
imp 15139 89
imp 15140 89
imp 15129 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15128 15155
imp 15156 89
imp 15124 15157
imp 15158 89
= 4724 578
imp 15160 89
all 15161
imp 15162 89
imp 15163 191
= 1168 527
imp 15165 89
all 15166
imp 15167 89
= 11502 794
imp 12451 11530
imp 15170 89
imp 15171 89
imp 15169 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15168 15186
imp 15187 89
imp 15164 15188
imp 15189 89
= 14358 578
imp 15191 89
all 15192
imp 15193 89
= 113 0
imp 15194 15195
= 1168 844
imp 15197 89
all 15198
imp 15199 89
= 11502 1169
+ 534 127
* 59 15202
= 15203 17
imp 15204 89
imp 1265 15205
imp 15206 89
imp 15207 89
imp 11527 15208
imp 15209 89
imp 15210 89
imp 14398 15211
imp 15212 89
imp 15213 89
imp 15201 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 15200 15228
imp 15229 89
imp 15196 15230
imp 15231 89
imp 15190 15232
imp 15159 15233
imp 15118 15234
+ 578 17
= 15236 527
imp 1272 1999
imp 1355 2082
imp 15239 89
imp 15240 89
imp 1318 15241
imp 15242 89
imp 15243 89
imp 1281 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 1279 15258
imp 15259 89
imp 15238 15260
imp 15261 89
= 1268 844
imp 15263 89
all 15264
imp 15265 89
imp 15266 191
= 4724 534
imp 15268 89
all 15269
imp 15270 89
+ 1169 112
= 15272 1197
= 577 14373
imp 15274 89
all 15275
imp 15276 89
+ 14378 127
= 17 15278
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
imp 15277 15283
imp 15284 89
imp 15285 89
imp 14371 15286
imp 15287 89
imp 15288 89
imp 748 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15297 2156
imp 15298 89
imp 15299 89
imp 1318 15300
imp 15301 89
imp 15302 89
imp 15273 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15271 15317
imp 15318 89
imp 15267 15319
imp 15320 89
= 14673 844
imp 15322 89
all 15323
imp 15324 89
imp 15325 216
= 4724 1000
imp 15327 89
all 15328
imp 15329 89
= 15272 2049
imp 15297 2229
imp 15332 89
imp 15333 89
imp 14713 15334
imp 15335 89
imp 15336 89
imp 15331 15337
imp 15338 89
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 15330 15351
imp 15352 89
imp 15326 15353
imp 15354 89
imp 15321 15355
imp 15262 15356
imp 15237 15357
all 15358
+ 844 17
= 15360 534
= 9400 534
imp 15362 89
all 15363
imp 15364 89
imp 15365 1999
= 9392 705
imp 15367 89
all 15368
imp 15369 89
= 9857 1160
= 577 1293
imp 15372 89
all 15373
imp 15374 89
+ 1298 127
= 17 15376
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 15375 15381
imp 15382 89
imp 15383 89
imp 1289 15384
imp 15385 89
imp 15386 89
imp 748 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
imp 15395 2082
imp 15396 89
imp 15397 89
imp 14771 15398
imp 15399 89
imp 15400 89
imp 15371 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 15370 15415
imp 15416 89
imp 15366 15417
imp 15418 89
= 9400 1000
imp 15420 89
all 15421
imp 15422 89
imp 15423 191
= 1268 705
imp 15425 89
all 15426
imp 15427 89
+ 2049 112
= 15429 1160
= 577 14688
imp 15431 89
all 15432
imp 15433 89
+ 14693 127
= 17 15435
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
imp 15434 15440
imp 15441 89
imp 15442 89
imp 14686 15443
imp 15444 89
imp 15445 89
imp 748 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 15454 2156
imp 15455 89
imp 15456 89
imp 14771 15457
imp 15458 89
imp 15459 89
imp 15430 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 15428 15474
imp 15475 89
imp 15424 15476
imp 15477 89
= 14824 1000
imp 15479 89
all 15480
imp 15481 89
imp 15482 216
= 1268 1074
imp 15484 89
all 15485
imp 15486 89
= 15429 2014
imp 15454 2229
imp 15489 89
imp 15490 89
imp 14864 15491
imp 15492 89
imp 15493 89
imp 15488 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
imp 15505 89
all 15506
imp 15507 89
imp 15487 15508
imp 15509 89
imp 15483 15510
imp 15511 89
imp 15478 15512
imp 15419 15513
imp 15361 15514
all 15515
all 15516
= 1993 705
= 6145 127
imp 15519 89
all 15520
imp 15521 89
imp 15522 1999
= 128 794
imp 15524 89
all 15525
imp 15526 89
= 2005 1327
imp 9457 2085
imp 15529 89
imp 15530 89
imp 15528 15531
imp 15532 89
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 15527 15545
imp 15546 89
imp 15523 15547
imp 15548 89
= 6145 576
imp 15550 89
all 15551
imp 15552 89
imp 15553 191
= 577 794
imp 15555 89
all 15556
imp 15557 89
= 2116 1327
imp 9457 2159
imp 15560 89
imp 15561 89
imp 15559 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15558 15576
imp 15577 89
imp 15554 15578
imp 15579 89
+ 2458 1
= 15581 576
imp 15582 89
all 15583
imp 15584 89
imp 15585 216
= 2116 1328
= 169 5830
imp 15588 89
all 15589
imp 15590 89
imp 15591 772
all 15592
all 15593
* 5910 5
s 15595
= 1168 15596
imp 15597 89
all 15598
imp 15599 89
* 1 15596
+ 15601 379
= 17 15602
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
imp 15600 15607
imp 15608 89
imp 15609 89
imp 15594 15610
imp 15611 89
imp 15612 89
imp 748 15613
imp 15614 89
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 15621 2232
imp 15622 89
imp 15623 89
imp 15587 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 4353 15638
imp 15639 89
imp 15586 15640
imp 15641 89
imp 15580 15642
imp 15549 15643
imp 15518 15644
all 15645
all 15646
all 15647
spec 2260 127 3106
spec 15648 112 15649
spec 15517 1 15650
spec 15359 17 15651
spec 15235 5 15652
mp 2445 15653 3106
mp 15116 15654 3106
mp 15094 15655 3106
mp 15069 3106 15656
intro 15657
gen 15658
mp 2447 15044 15659
intro 15660
dne 15661
mp 2568 3106 15662
intro 15663
imp 2185 191
imp 2222 2159
imp 15666 89
imp 15667 89
imp 2187 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
all 15680
imp 15681 89
imp 582 15682
imp 15683 89
imp 15665 15684
imp 15685 89
= 13 51
= 680 112
imp 15688 89
all 15689
imp 15690 89
imp 15691 1402
= 113 112
imp 15693 89
all 15694
imp 15695 89
= 2308 527
imp 2357 1469
imp 15698 89
imp 15699 89
imp 1196 15700
imp 15701 89
imp 15702 89
imp 15697 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15696 15717
imp 15718 89
imp 15692 15719
imp 15720 89
imp 15691 1999
imp 1196 2360
imp 15723 89
imp 15724 89
imp 15697 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 15696 15739
imp 15740 89
imp 15722 15741
imp 15742 89
imp 12251 11367
= 128 127
imp 15745 89
all 15746
imp 15747 89
= 2005 534
imp 2333 11377
imp 15750 89
imp 15751 89
imp 15749 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
all 15764
imp 15765 89
imp 15748 15766
imp 15767 89
imp 15744 15768
imp 15769 89
imp 12251 191
imp 2333 9886
imp 15772 89
imp 15773 89
imp 15749 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 15748 15788
imp 15789 89
imp 15771 15790
imp 15791 89
imp 15792 8730
imp 15770 15793
= 1168 379
imp 15795 89
all 15796
imp 15797 89
imp 15798 1999
= 11438 379
imp 15800 89
all 15801
imp 15802 89
= 11443 705
imp 2041 11471
imp 15805 89
imp 15806 89
imp 15804 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 15803 15821
imp 15822 89
imp 15799 15823
imp 15824 89
imp 15798 191
imp 2041 14401
imp 15827 89
imp 15828 89
imp 15804 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15803 15843
imp 15844 89
imp 15826 15845
imp 15846 89
imp 15847 104
imp 15825 15848
all 15849
= 4724 112
imp 15851 89
all 15852
imp 15853 89
imp 15854 1999
= 113 527
imp 15856 89
all 15857
imp 15858 89
= 2308 794
imp 12451 2360
imp 15861 89
imp 15862 89
imp 15860 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15859 15877
imp 15878 89
imp 15855 15879
imp 15880 89
imp 15854 191
imp 12451 2385
imp 15883 89
imp 15884 89
imp 15860 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
imp 15896 89
all 15897
imp 15898 89
imp 15859 15899
imp 15900 89
imp 15882 15901
imp 15902 89
imp 15903 104
imp 15881 15904
all 15905
all 15906
spec 2411 17 3106
spec 15907 17 15908
spec 15850 5 15909
spec 15794 51 15910
= 7 127
imp 15912 89
all 15913
imp 15914 89
imp 15915 11367
= 2005 127
imp 1439 11377
imp 15918 89
imp 15919 89
imp 15917 15920
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
imp 650 15934
imp 15935 89
imp 15916 15936
imp 15937 89
subst 15938 112 17 3106 3106
mp 15743 15911 15939
spec 2438 17 3106
mp 15721 15940 15941
subst 8705 5 51 15942 8818
imp 2180 191
imp 2110 15944
imp 12472 191
imp 12270 15946
all 15947
spec 2297 112 3106
spec 15948 168 15949
spec 15945 1 15950
= 7 576
imp 15952 89
all 15953
imp 15954 89
subst 11699 112 17 3106 11813
spec 92 168 3106
subst 15955 17 112 15956 15957
mp 2443 15951 15958
mp 2509 15959 3106
subst 6786 1 0 15960 8054
subst 3493 0 1 15961 4064
subst 15687 51 5 15943 15962
refl 8
law 15964
subst 2901 8 51 15963 15965
imp 15955 1402
= 2116 127
imp 2152 1469
imp 15969 89
imp 15970 89
imp 1439 15971
imp 15972 89
imp 15973 89
imp 15968 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
all 15986
imp 15987 89
imp 15026 15988
imp 15989 89
imp 15967 15990
imp 15991 89
= 298 193
refl 168
law 15994
subst 15993 17 112 15956 15995
spec 2438 168 3106
subst 15992 168 298 15996 15997
subst 15686 51 8 15966 15998
mp 2568 3106 15999
intro 16000
mp 15019 15664 16001
intro 16002
dne 16003
mp 2568 3106 16004
intro 16005
= 13 0
imp 1998 191
imp 2041 9886
imp 16009 89
imp 16010 89
imp 2006 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 2004 16025
imp 16026 89
imp 16008 16027
imp 16028 89
imp 16029 191
imp 1998 16030
spec 15948 17 15949
spec 16031 5 16032
mp 2302 16033 3106
mp 2381 16034 3106
subst 8705 5 0 16035 8818
= 113 298
imp 16037 89
all 16038
imp 16039 89
imp 650 12264
imp 1998 16041
spec 12277 17 12278
spec 16042 168 16043
mp 2302 16044 3106
spec 102 17 3106
mp 16040 16045 16046
mp 2443 15951 16047
mp 2509 16048 3106
subst 6786 1 0 16049 8054
subst 3441 0 1 16050 3656
subst 16007 0 5 16036 16051
subst 2901 8 0 16052 15965
= 2181 5
imp 16054 89
all 16055
imp 16056 89
imp 16057 1495
= 8 578
imp 16059 89
all 16060
imp 16061 89
= 1497 1074
imp 2222 1555
imp 16064 89
imp 16065 89
imp 16063 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
imp 16062 16080
imp 16081 89
imp 16058 16082
imp 16083 89
imp 16057 16084
spec 1578 298 3106
spec 16085 168 16086
spec 12915 17 12916
mp 2302 16088 3106
mp 2514 16087 16089
subst 15686 0 8 16053 16090
mp 2568 3106 16091
intro 16092
mp 15017 16006 16093
intro 16094
dne 16095
intro 16096
intro 16097
gen 16098
gen 16099
gen 16100
gen 16101
mp 2574 15016 16102
intro 16103
spec 888 1 3106
= 169 17
imp 16106 89
all 16107
imp 16108 89
imp 16109 1402
= 25 17
imp 16111 89
all 16112
imp 16113 89
= 1158 379
imp 1231 1469
imp 16116 89
imp 16117 89
imp 1522 16118
imp 16119 89
imp 16120 89
imp 16115 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
imp 16114 16135
imp 16136 89
imp 16110 16137
imp 16138 89
* 52 51
= 16140 1
+ 5 0
= 16142 5
= 10705 17
= 1464 5
imp 16145 15721
imp 1922 16146
imp 1975 16147
imp 1975 16148
imp 16144 16149
= 10707 112
= 1168 1240
imp 16152 89
all 16153
imp 16154 89
+ 1245 379
= 17 16156
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
imp 16155 16161
imp 16162 89
imp 16163 89
imp 1238 16164
imp 16165 89
imp 16166 89
imp 748 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 1238 1699
imp 16176 89
imp 16177 89
imp 748 16178
imp 16179 89
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
imp 12251 1402
imp 2076 1469
imp 16188 89
imp 16189 89
imp 2333 16190
imp 16191 89
imp 16192 89
imp 15749 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 15748 16207
imp 16208 89
imp 16187 16209
imp 16210 89
imp 1465 16211
imp 1922 16212
imp 16186 16213
imp 16175 16214
imp 16151 16215
all 16216
+ 127 0
= 16218 127
imp 15798 1402
imp 11468 1469
imp 16221 89
imp 16222 89
imp 2041 16223
imp 16224 89
imp 16225 89
imp 15804 16226
imp 16227 89
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 15803 16240
imp 16241 89
imp 16220 16242
imp 16243 89
imp 1465 16244
imp 1922 16245
imp 1546 16246
imp 1439 16247
imp 16219 16248
all 16249
all 16250
= 4724 527
imp 16252 89
all 16253
imp 16254 89
imp 16255 1402
= 1275 527
imp 16257 89
all 16258
imp 16259 89
= 1280 794
imp 1355 1469
imp 16262 89
imp 16263 89
imp 12451 16264
imp 16265 89
imp 16266 89
imp 16261 16267
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 16260 16281
imp 16282 89
imp 16256 16283
imp 16284 89
imp 1465 16285
imp 1265 16286
imp 1231 16287
imp 1522 16288
imp 16115 16289
all 16290
all 16291
all 16292
= 1268 534
imp 16294 89
all 16295
imp 16296 89
imp 16297 1273
= 9392 534
imp 16299 89
all 16300
imp 16301 89
= 9857 1197
imp 15395 1361
imp 16304 89
imp 16305 89
imp 1318 16306
imp 16307 89
imp 16308 89
imp 16303 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16302 16323
imp 16324 89
imp 16298 16325
imp 16326 89
imp 1267 16327
imp 1265 16328
imp 2357 16329
imp 1196 16330
imp 15697 16331
all 16332
all 16333
all 16334
all 16335
= 9400 527
imp 16337 89
all 16338
imp 16339 89
imp 16340 1273
= 1275 705
imp 16342 89
all 16343
imp 16344 89
= 1280 1160
imp 14771 1364
imp 16347 89
imp 16348 89
imp 16346 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16345 16363
imp 16364 89
imp 16341 16365
imp 16366 89
imp 1267 16367
imp 1265 16368
imp 1231 16369
imp 2333 16370
imp 2613 16371
all 16372
all 16373
all 16374
all 16375
all 16376
spec 1396 5 3106
spec 16377 5 16378
spec 16336 51 16379
spec 16293 0 16380
spec 16251 1 16381
spec 16217 1 16382
spec 16150 51 16383
add0 5
law 16385
mp 16143 16384 16386
mp 843 16387 3106
mp 843 16388 3106
mp 787 16389 3106
* 5 51
* 16391 51
= 16392 1
spec 53 1 3106
= 16392 52
refl 16140
law 16396
subst 16395 52 1 16394 16397
subst 16393 52 1 16394 16398
mp 16141 16390 16399
mp 16139 3106 16400
intro 16401
gen 16402
mp 887 16105 16403
intro 16404
dne 16405
gen 16406
mp 2439 16104 16407
intro 16408
= 680 1206
imp 16410 89
all 16411
imp 16412 89
+ 1211 112
= 17 16414
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 16413 16419
imp 16420 89
imp 16421 89
imp 1204 16422
imp 16423 89
imp 16424 89
imp 748 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
all 16434
spec 888 127 3106
= 127 112
imp 1265 89
all 16438
spec 888 17 3106
= 379 127
= 69 193
imp 16442 89
all 16443
= 59 0
imp 16445 89
spec 198 59 3106
= 0 59
imp 244 14164
spec 189 0 3106
spec 16449 59 16450
= 231 148
imp 16452 89
all 16453
imp 16454 89
imp 244 16455
imp 508 16456
spec 251 5 3106
spec 16457 1 16458
= 680 2051
imp 16460 89
all 16461
imp 16462 89
+ 2056 112
= 17 16464
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
imp 16463 16469
imp 16470 89
imp 16471 89
imp 2048 16472
imp 16473 89
imp 16474 89
imp 748 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
imp 16483 244
spec 2263 527 3106
spec 16484 5 16485
mp 2357 16486 3106
mp 240 16459 16487
= 680 1414
imp 16489 89
all 16490
imp 16491 89
+ 1419 112
= 17 16493
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
imp 16492 16498
imp 16499 89
imp 16500 89
imp 1412 16501
imp 16502 89
imp 16503 89
imp 748 16504
imp 16505 89
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
all 16510
imp 16511 89
imp 16512 244
spec 2263 112 3106
spec 16513 1 16514
mp 1265 16515 3106
mp 244 16488 16516
mp 248 16451 16517
= 1 69
refl 59
law 16520
subst 16519 59 0 3106 16521
mp 16448 16518 16522
intro 16523
mp 16446 16447 16524
= 527 379
* 527 193
* 379 193
= 16527 16528
* 534 193
= 16530 16527
= 534 527
imp 16531 16532
* 705 193
= 16534 221
= 705 5
imp 16535 16536
all 16537
spec 229 527 3106
spec 16538 379 16539
spec 16533 1 16540
* 534 1
* 527 1
= 16542 16543
* 534 363
= 16545 1
* 69 527
* 379 69
* 363 534
= 16549 1
* 69 379
* 363 527
= 16552 1
* 17 379
* 5 16554
* 527 363
= 1 16556
= 16556 1
* 5 17
* 379 16559
* 17 112
* 527 16561
= 16562 1
* 379 17
* 5 16564
* 527 112
* 17 16566
= 16567 70
* 1 527
= 16543 16569
spec 66 379 3106
spec 16570 17 16571
refl 16565
law 16573
subst 16568 16564 16554 16572 16574
* 5 379
* 16576 17
* 17 527
* 16578 1
* 17 16543
= 16579 16580
* 148 1
* 112 59
= 16582 16583
all 16584
spec 86 5 3106
spec 16585 379 16586
spec 16581 17 16587
* 379 5
* 16589 17
* 527 17
* 16591 112
* 1 112
= 16592 16593
spec 16570 5 16571
refl 16590
law 16596
subst 16594 16589 16576 16595 16597
= 1 16592
* 16591 1
* 527 70
= 16600 16601
* 534 5
* 16603 1
* 534 59
= 16604 16605
all 16606
spec 86 379 3106
spec 16607 5 16608
spec 16602 17 16609
subst 16599 16590 16560 16610 16597
subst 16563 16590 16577 16598 16611
subst 16563 16577 16565 16588 16612
subst 16563 16565 16555 16575 16613
= 16556 16543
= 253 16593
spec 66 17 3106
spec 16616 5 16617
refl 16548
law 16619
subst 16615 69 16559 16618 16620
subst 16558 16560 16555 16614 16621
subst 16557 16548 16555 16622 16620
* 16559 379
* 16561 1
* 17 253
= 16625 16626
spec 16585 17 16586
spec 16627 379 16628
= 16552 16569
refl 16551
law 16631
subst 16630 69 16559 16618 16632
subst 16553 16624 16555 16629 16633
subst 16553 16555 16548 16623 16634
= 1 16552
= 4724 2016
imp 16637 89
all 16638
imp 16639 89
+ 2021 527
= 17 16641
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
imp 16640 16646
imp 16647 89
imp 16648 89
imp 2013 16649
imp 16650 89
imp 16651 89
imp 748 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
= 15202 705
= 6145 705
imp 16662 89
all 16663
imp 16664 89
= 379 0
imp 16665 16666
= 9405 794
imp 16668 89
all 16669
imp 16670 89
= 13493 1327
* 59 794
= 16673 17
imp 16674 89
imp 1265 16675
imp 16676 89
imp 16677 89
imp 13528 16678
imp 16679 89
imp 16680 89
imp 9457 16681
imp 16682 89
imp 16683 89
imp 16672 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16671 16698
imp 16699 89
imp 16667 16700
imp 16701 89
= 5465 794
imp 16703 89
all 16704
imp 16705 89
imp 16706 13553
= 13591 1197
imp 16708 89
all 16709
imp 16710 89
= 13596 1290
imp 13621 13560
imp 16713 89
imp 16714 89
imp 9524 16715
imp 16716 89
imp 16717 89
imp 16712 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
imp 16711 16732
imp 16733 89
imp 16707 16734
imp 16735 89
+ 705 379
= 16737 794
= 1268 1330
imp 16739 89
all 16740
imp 16741 89
+ 1335 534
= 17 16743
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 16742 16748
imp 16749 89
imp 16750 89
imp 1326 16751
imp 16752 89
imp 16753 89
imp 748 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
* 253 527
= 16763 127
imp 16433 16764
imp 16660 16765
imp 16762 16766
imp 16738 16767
imp 16736 16768
= 5478 1197
imp 16770 89
all 16771
imp 16772 89
imp 16773 13589
= 10180 1160
imp 16775 89
all 16776
imp 16777 89
= 13689 1319
imp 13748 13627
imp 16780 89
imp 16781 89
imp 9627 16782
imp 16783 89
imp 16784 89
imp 16779 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16778 16799
imp 16800 89
imp 16774 16801
imp 16802 89
+ 794 527
= 16804 1197
= 9400 1293
imp 16806 89
all 16807
imp 16808 89
+ 1298 705
= 17 16810
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
imp 16809 16815
imp 16816 89
imp 16817 89
imp 1289 16818
imp 16819 89
imp 16820 89
imp 748 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
= 680 1171
imp 16830 89
all 16831
imp 16832 89
+ 1176 112
= 17 16834
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
imp 16833 16839
imp 16840 89
imp 16841 89
imp 1167 16842
imp 16843 89
imp 16844 89
imp 748 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
= 15130 379
imp 16853 16854
imp 1355 16855
imp 16829 16856
imp 16805 16857
imp 16803 16858
all 16859
= 6911 1160
imp 16861 89
all 16862
imp 16863 89
= 705 0
imp 16864 16865
= 5443 1327
imp 16867 89
all 16868
imp 16869 89
+ 1319 112
= 16871 1282
= 577 9602
imp 16873 89
all 16874
imp 16875 89
+ 9607 127
= 17 16877
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
imp 16876 16882
imp 16883 89
imp 16884 89
imp 9600 16885
imp 16886 89
imp 16887 89
imp 748 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
* 59 1327
= 16897 17
imp 16898 89
imp 1265 16899
imp 16900 89
imp 16901 89
imp 16896 16902
imp 16903 89
imp 16904 89
imp 9991 16905
imp 16906 89
imp 16907 89
imp 16872 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 16870 16922
imp 16923 89
imp 16866 16924
imp 16925 89
+ 1197 534
= 16927 1160
imp 16483 1357
imp 15395 16929
imp 14771 16930
imp 16928 16931
imp 16926 16932
all 16933
all 16934
= 7030 1327
imp 16936 89
all 16937
imp 16938 89
= 794 0
imp 16939 16940
= 6077 1290
imp 16942 89
all 16943
imp 16944 89
+ 1282 112
= 16946 5719
= 577 9966
imp 16948 89
all 16949
imp 16950 89
+ 9971 127
= 17 16952
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
imp 16951 16957
imp 16958 89
imp 16959 89
imp 9964 16960
imp 16961 89
imp 16962 89
imp 748 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
* 59 1290
= 16972 17
imp 16973 89
imp 1265 16974
imp 16975 89
imp 16976 89
imp 16971 16977
imp 16978 89
imp 16979 89
imp 10096 16980
imp 16981 89
imp 16982 89
imp 16947 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16945 16997
imp 16998 89
imp 16941 16999
imp 17000 89
imp 1265 16674
imp 13528 17002
imp 9457 17003
imp 16672 17004
imp 17001 17005
all 17006
all 17007
all 17008
= 13679 1290
imp 17010 89
all 17011
imp 17012 89
imp 17013 1273
= 9159 1319
imp 17015 89
all 17016
imp 17017 89
+ 5719 112
= 17019 5829
= 577 10071
imp 17021 89
all 17022
imp 17023 89
+ 10076 127
= 17 17025
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
imp 17024 17030
imp 17031 89
imp 17032 89
imp 10069 17033
imp 17034 89
imp 17035 89
imp 748 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 17044 1361
imp 17045 89
imp 17046 89
imp 13724 17047
imp 17048 89
imp 17049 89
imp 17020 17050
imp 17051 89
imp 17052 89
all 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 17018 17064
imp 17065 89
imp 17014 17066
imp 17067 89
imp 13621 1981
imp 9524 17069
imp 16712 17070
imp 17068 17071
all 17072
all 17073
all 17074
all 17075
= 13801 527
imp 17077 89
all 17078
imp 17079 89
imp 17080 1273
= 1275 1282
imp 17082 89
all 17083
imp 17084 89
= 1280 5616
imp 13845 1364
imp 17087 89
imp 17088 89
imp 17086 17089
imp 17090 89
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
all 17101
imp 17102 89
imp 17085 17103
imp 17104 89
imp 17081 17105
imp 17106 89
imp 9627 1982
imp 9593 17108
imp 17107 17109
all 17110
all 17111
all 17112
all 17113
all 17114
spec 1991 705 3106
spec 17115 534 17116
spec 17076 379 17117
spec 17009 127 17118
spec 16935 112 17119
spec 16860 17 17120
spec 16769 5 17121
mp 16702 17122 3106
mp 16661 17123 3106
mp 16660 17124 3106
mp 2333 17125 3106
mp 1546 17126 3106
subst 16636 16551 112 17127 16632
subst 13271 16551 16548 16635 17128
imp 16665 13553
imp 9457 13563
imp 17131 89
imp 17132 89
imp 16672 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 16671 17147
imp 17148 89
imp 17130 17149
imp 17150 89
imp 16706 13589
imp 9524 13630
imp 17153 89
imp 17154 89
imp 16712 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 16711 17169
imp 17170 89
imp 17152 17171
imp 17172 89
* 253 534
= 17174 127
imp 16433 17175
imp 16660 17176
imp 16762 17177
imp 16738 17178
imp 17173 17179
imp 16773 16865
imp 13748 16902
imp 17182 89
imp 17183 89
imp 9627 17184
imp 17185 89
imp 17186 89
imp 16779 17187
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 16778 17201
imp 17202 89
imp 17181 17203
imp 17204 89
= 1356 379
imp 16853 17206
imp 1355 17207
imp 16829 17208
imp 16805 17209
imp 17205 17210
all 17211
imp 16864 16940
imp 16896 16977
imp 17214 89
imp 17215 89
imp 9991 17216
imp 17217 89
imp 17218 89
imp 16872 17219
imp 17220 89
imp 17221 89
all 17222
imp 17223 89
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 16870 17233
imp 17234 89
imp 17213 17235
imp 17236 89
imp 16483 16674
imp 15395 17238
imp 14771 17239
imp 16928 17240
imp 17237 17241
all 17242
all 17243
= 1197 0
imp 16939 17245
* 59 1319
= 17247 17
imp 17248 89
imp 1265 17249
imp 17250 89
imp 17251 89
imp 16971 17252
imp 17253 89
imp 17254 89
imp 10096 17255
imp 17256 89
imp 17257 89
imp 16947 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 16945 17272
imp 17273 89
imp 17246 17274
imp 17275 89
imp 1265 13556
imp 13528 17277
imp 9457 17278
imp 16672 17279
imp 17276 17280
all 17281
all 17282
all 17283
spec 17076 527 17117
spec 17284 127 17285
spec 17244 112 17286
spec 17212 17 17287
spec 17180 5 17288
mp 17151 17289 3106
mp 16661 17290 3106
mp 16660 17291 3106
mp 2333 17292 3106
mp 1546 17293 3106
subst 16550 112 16548 17129 17294
* 5 16578
= 1 16549
* 16559 527
spec 16627 527 16628
* 1 534
= 16549 17300
refl 16547
law 17302
subst 17301 69 16559 16618 17303
subst 16550 17298 17296 17299 17304
subst 17297 16547 17296 17305 17303
* 527 16559
* 534 16561
= 17308 1
* 5 16591
* 534 112
* 17 17311
= 17312 70
= 16542 17300
spec 66 527 3106
spec 17314 17 17315
refl 17310
law 17317
subst 17313 16591 16578 17316 17318
* 5 527
* 17320 17
* 17 534
* 17322 1
* 17 16542
= 17323 17324
spec 16585 527 16586
spec 17325 17 17326
* 527 5
* 17328 17
* 534 17
* 17330 112
= 17331 16593
spec 17314 5 17315
refl 17329
law 17334
subst 17332 17328 17320 17333 17335
= 1 17331
* 17330 1
* 534 70
= 17338 17339
* 705 5
* 17341 1
* 705 59
= 17342 17343
all 17344
spec 86 527 3106
spec 17345 5 17346
spec 17340 17 17347
subst 17337 17329 17307 17348 17335
subst 17309 17329 17321 17336 17349
subst 17309 17321 17310 17327 17350
subst 17309 17310 17296 17319 17351
= 16545 16542
* 527 69
refl 17354
law 17355
subst 17353 69 16559 16618 17356
subst 16546 17307 17296 17352 17357
subst 16546 17296 16547 17306 17358
subst 16546 16547 16548 17295 17359
subst 16544 69 193 3106 17360
mp 16529 16541 17361
mp 16526 3106 17362
intro 17363
gen 17364
mp 16444 16525 17365
intro 17366
dne 17367
mp 16441 3106 17368
intro 17369
gen 17370
mp 16439 16440 17371
intro 17372
dne 17373
mp 16437 3106 17374
intro 17375
gen 17376
mp 16435 16436 17377
intro 17378
dne 17379
mp 15018 3106 17380
intro 17381
gen 17382
mp 16435 16436 17383
intro 17384
dne 17385
mp 37 3106 17386
intro 17387
gen 17388
mp 2306 15039 17389
intro 17390
dne 17391
mp 104 3106 17392
intro 17393
spec 16031 1 16032
mp 2302 17395 3106
mp 2406 17396 3106
subst 6786 1 0 17397 8054
subst 8730 0 1 17398 16035
mp 104 3106 17399
intro 17400
mp 15017 17394 17401
intro 17402
dne 17403
intro 17404
intro 17405
gen 17406
gen 17407
gen 17408
gen 17409
mp 2412 16409 17410
intro 17411
mp 2269 3106 3106
intro 17413
intro 17414
mp 2292 3106 17415
intro 17416
dne 17417
mp 2268 17418 3106
intro 17419
intro 17420
gen 17421
gen 17422
gen 17423
mp 2298 17412 17424
intro 17425
imp 1935 244
all 17427
imp 2263 17428
all 17429
imp 1922 244
all 17431
ind 2263
spec 1923 1 3106
mp 1922 17434 3106
subst 6786 1 51 17435 8054
spec 235 0 3106
subst 244 51 1 17436 17437
intro 17438
gen 17439
mp 17432 17433 17440
= 169 1000
imp 17442 89
all 17443
imp 17444 89
imp 17445 772
all 17446
all 17447
imp 17448 1850
imp 17449 89
imp 17450 89
imp 748 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
= 5 303
imp 17460 89
imp 1265 17461
imp 17462 89
imp 17463 89
all 17464
imp 17465 89
imp 17459 17466
spec 1963 5 3106
spec 17467 1 17468
mp 1935 17469 3106
subst 8705 5 1954 3106 8818
= 231 298
imp 17472 89
all 17473
imp 17474 89
= 231 576
imp 17476 89
all 17477
imp 17478 89
= 231 583
imp 17480 89
all 17481
imp 17482 89
imp 244 17483
imp 17479 17484
spec 251 168 3106
spec 17485 1 17486
spec 235 17 3106
mp 17475 17487 17488
imp 1265 244
spec 17490 1 3106
mp 1953 17491 3106
mp 244 17489 17492
subst 244 1954 5 17471 17493
intro 17494
mp 1955 3106 3106
intro 17496
intro 17497
mp 1957 3106 17498
intro 17499
dne 17500
mp 1955 17495 17501
intro 17502
mp 1953 3106 3106
intro 17504
intro 17505
mp 1957 3106 17506
intro 17507
dne 17508
mp 1953 17503 17509
intro 17510
mp 1958 17511 3106
mp 240 3106 17512
intro 17513
gen 17514
mp 1960 17470 17515
intro 17516
dne 17517
intro 17518
gen 17519
intro 17520
gen 17521
mp 17430 17441 17522
mp 2264 17426 17523
intro 17524
imp 15194 14456
imp 11527 14468
imp 17527 89
imp 17528 89
imp 14398 17529
imp 17530 89
imp 17531 89
imp 15201 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
imp 15200 17546
imp 17547 89
imp 17526 17548
imp 17549 89
= 5292 0
imp 15325 17551
* 59 5354
= 17553 17
imp 17554 89
imp 1265 17555
imp 17556 89
imp 17557 89
imp 15297 17558
imp 17559 89
imp 17560 89
imp 14713 17561
imp 17562 89
imp 17563 89
imp 15331 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
all 17573
imp 17574 89
imp 17575 89
all 17576
imp 17577 89
imp 15330 17578
imp 17579 89
imp 17552 17580
imp 17581 89
imp 15482 4179
* 59 5356
= 17584 17
imp 17585 89
imp 1265 17586
imp 17587 89
imp 17588 89
imp 15454 17589
imp 17590 89
imp 17591 89
imp 14864 17592
imp 17593 89
imp 17594 89
imp 15488 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 15487 17609
imp 17610 89
imp 17583 17611
imp 17612 89
* 578 1
* 1239 17614
* 17615 1497
* 1000 17
= 17616 17617
* 1074 112
s 17619
+ 17620 1
= 17621 4726
imp 17622 89
all 17623
imp 17624 89
+ 4731 17619
= 17 17626
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
imp 17625 17631
imp 17632 89
imp 17633 89
imp 14928 17634
imp 17635 89
imp 17636 89
imp 748 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
all 17643
imp 17644 89
* 1169 127
s 17646
+ 17647 1
= 17648 2460
imp 17649 89
all 17650
imp 17651 89
+ 2465 17646
= 17 17653
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 17652 17658
imp 17659 89
imp 17660 89
imp 2457 17661
imp 17662 89
imp 17663 89
imp 748 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
* 2049 379
s 17673
+ 17674 1
= 17675 2127
imp 17676 89
all 17677
imp 17678 89
+ 2132 17673
= 17 17680
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 17679 17685
imp 17686 89
imp 17687 89
imp 2124 17688
imp 17689 89
imp 17690 89
imp 748 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
+ 844 578
= 17700 1000
+ 1000 844
= 17702 1074
* 2014 527
s 17704
+ 17705 1
= 17706 2197
imp 17707 89
all 17708
imp 17709 89
+ 2202 17704
= 17 17711
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
imp 17710 17716
imp 17717 89
imp 17718 89
imp 2194 17719
imp 17720 89
imp 17721 89
imp 748 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 2457 12529
imp 17731 89
imp 17732 89
imp 748 17733
imp 17734 89
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
* 17617 1
* 17742 2223
= 17743 17619
= 15581 1074
imp 17745 89
all 17746
imp 17747 89
= 2223 0
imp 17748 17749
= 9400 1169
imp 17751 89
all 17752
imp 17753 89
+ 2014 112
= 17755 1328
= 577 14839
imp 17757 89
all 17758
imp 17759 89
+ 14844 127
= 17 17761
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
imp 17760 17766
imp 17767 89
imp 17768 89
imp 14837 17769
imp 17770 89
imp 17771 89
imp 748 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
* 59 5405
= 17781 17
imp 17782 89
imp 1265 17783
imp 17784 89
imp 17785 89
imp 17780 17786
imp 17787 89
imp 17788 89
imp 15621 17789
imp 17790 89
imp 17791 89
imp 17756 17792
imp 17793 89
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
all 17804
imp 17805 89
imp 17754 17806
imp 17807 89
imp 17750 17808
imp 17809 89
imp 17744 17810
imp 17741 17811
imp 17699 17812
imp 17730 17813
imp 17703 17814
+ 1074 1000
= 17816 1169
* 1328 534
s 17818
+ 17819 1
= 17820 14373
imp 17821 89
all 17822
imp 17823 89
+ 14378 17818
= 17 17825
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
imp 17824 17830
imp 17831 89
imp 17832 89
imp 14371 17833
imp 17834 89
imp 17835 89
imp 748 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
imp 2124 12660
imp 17845 89
imp 17846 89
imp 748 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
= 14463 17646
= 10884 1169
imp 17857 89
all 17858
imp 17859 89
= 5319 0
imp 17860 17861
= 6145 2049
imp 17863 89
all 17864
imp 17865 89
+ 1328 112
= 17867 1291
= 577 15596
imp 17869 89
all 17870
imp 17871 89
+ 15601 127
= 17 17873
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
imp 17872 17878
imp 17879 89
imp 17880 89
imp 15594 17881
imp 17882 89
imp 17883 89
imp 748 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
* 59 5441
= 17893 17
imp 17894 89
imp 1265 17895
imp 17896 89
imp 17897 89
imp 17892 17898
imp 17899 89
imp 17900 89
imp 10928 17901
imp 17902 89
imp 17903 89
imp 17868 17904
imp 17905 89
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
all 17916
imp 17917 89
imp 17866 17918
imp 17919 89
imp 17862 17920
imp 17921 89
imp 17856 17922
imp 17855 17923
imp 11527 17924
imp 17844 17925
imp 17817 17926
all 17927
+ 1169 1074
= 17929 2049
imp 2194 12697
imp 17931 89
imp 17932 89
imp 748 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
= 10971 2049
imp 17942 89
all 17943
imp 17944 89
= 5354 0
imp 17945 17946
= 5465 2014
imp 17948 89
all 17949
imp 17950 89
+ 1291 112
= 17952 2722
= 577 10903
imp 17954 89
all 17955
imp 17956 89
+ 10908 127
= 17 17958
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
imp 17957 17963
imp 17964 89
imp 17965 89
imp 10901 17966
imp 17967 89
imp 17968 89
imp 748 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
all 17975
imp 17976 89
+ 1160 1197
* 59 17978
= 17979 17
imp 17980 89
imp 1265 17981
imp 17982 89
imp 17983 89
imp 17977 17984
imp 17985 89
imp 17986 89
imp 11032 17987
imp 17988 89
imp 17989 89
imp 17953 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 17951 18004
imp 18005 89
imp 17947 18006
imp 18007 89
imp 17554 18008
imp 17941 18009
imp 15297 18010
imp 14713 18011
imp 17930 18012
all 18013
all 18014
= 5595 2014
imp 18016 89
all 18017
imp 18018 89
= 5356 0
imp 18019 18020
= 5478 1328
imp 18022 89
all 18023
imp 18024 89
+ 2722 112
= 18026 5605
= 577 11007
imp 18028 89
all 18029
imp 18030 89
+ 11012 127
= 17 18032
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
imp 18031 18037
imp 18038 89
imp 18039 89
imp 11005 18040
imp 18041 89
imp 18042 89
imp 748 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
+ 1327 1160
* 59 18052
= 18053 17
imp 18054 89
imp 1265 18055
imp 18056 89
imp 18057 89
imp 18051 18058
imp 18059 89
imp 18060 89
imp 5645 18061
imp 18062 89
imp 18063 89
imp 18027 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 18025 18078
imp 18079 89
imp 18021 18080
imp 18081 89
imp 17585 18082
imp 1265 18083
imp 15454 18084
imp 14864 18085
imp 15488 18086
all 18087
all 18088
all 18089
= 5688 1328
imp 18091 89
all 18092
imp 18093 89
imp 18094 1273
= 6911 1291
imp 18096 89
all 18097
imp 18098 89
+ 5605 112
= 18100 5720
= 577 5620
imp 18102 89
all 18103
imp 18104 89
+ 5625 127
= 17 18106
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
imp 18105 18111
imp 18112 89
imp 18113 89
imp 5615 18114
imp 18115 89
imp 18116 89
imp 748 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
all 18123
imp 18124 89
imp 18125 1361
imp 18126 89
imp 18127 89
imp 5760 18128
imp 18129 89
imp 18130 89
imp 18101 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18099 18145
imp 18146 89
imp 18095 18147
imp 18148 89
imp 1267 18149
imp 1265 18150
imp 17780 18151
imp 15621 18152
imp 17756 18153
all 18154
all 18155
all 18156
all 18157
= 1158 1291
= 5798 527
imp 18160 89
all 18161
imp 18162 89
imp 18163 1273
= 1275 2722
imp 18165 89
all 18166
imp 18167 89
= 1280 5830
imp 5868 1364
imp 18170 89
imp 18171 89
imp 18169 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 18168 18186
imp 18187 89
imp 18164 18188
imp 18189 89
imp 1267 18190
imp 1265 18191
imp 1231 18192
imp 10928 18193
imp 18159 18194
all 18195
all 18196
all 18197
all 18198
all 18199
spec 1396 1000 3106
spec 18200 844 18201
spec 18158 1497 18202
spec 18090 578 18203
spec 18015 17617 18204
spec 17928 1239 18205
spec 17815 17614 18206
= 17702 1
+ 844 379
s 18209
+ 1000 527
s 18211
= 18212 193
refl 18210
law 18214
subst 18213 18209 534 3106 18215
+ 51 11889
+ 51 18217
= 1 18212
= 18212 1
+ 18217 51
+ 527 534
+ 51 18222
+ 18223 51
= 18224 1
+ 11889 51
+ 51 18226
+ 18222 51
+ 51 18228
= 18229 231
= 18228 1
+ 51 527
+ 379 18232
+ 527 231
+ 51 1275
= 18234 18235
spec 11854 51 11855
spec 18236 527 18237
+ 527 51
+ 379 18239
+ 534 51
+ 527 18241
= 18242 1275
+ 1 534
= 9392 18244
spec 15 527 3106
spec 18245 51 18246
refl 18240
law 18248
subst 18243 18239 18232 18247 18249
+ 18222 1
+ 527 9392
= 18251 18252
+ 9908 1
= 18254 11851
all 18255
spec 23 379 3106
spec 18256 527 18257
spec 18253 51 18258
subst 18231 18240 18233 18250 18259
subst 18231 18233 18217 18238 18260
refl 18227
law 18262
subst 18230 18226 18217 18261 18263
+ 18223 1
+ 51 18251
= 18265 18266
spec 6740 11889 6741
spec 18267 51 18268
subst 18225 18227 18218 18264 18269
s 18217
= 1 18224
+ 18217 0
s 18273
+ 18223 0
s 18275
= 18276 193
add0 18217
law 18278
refl 18274
law 18280
subst 18277 18273 18217 18279 18281
addS 18217 0
law 18283
subst 18225 18274 18271 18282 18284
refl 18221
law 18286
subst 18272 18221 18271 18285 18287
= 18211 1
+ 18232 379
+ 51 534
+ 18291 527
= 18292 1
+ 51 5319
+ 51 5354
= 18295 231
spec 18245 379 18246
refl 18294
law 18298
subst 18296 5319 11889 18297 18299
+ 18291 1
+ 51 9392
= 18301 18302
spec 6740 527 6741
spec 18303 379 18304
subst 18293 18294 18217 18300 18305
= 18211 11841
= 1000 1
= 1 18241
= 18241 1
+ 527 0
s 18311
+ 534 0
s 18313
= 18314 193
add0 527
law 18316
refl 18312
law 18318
subst 18315 18311 527 18317 18319
addS 527 0
law 18321
subst 18310 18312 844 18320 18322
refl 18239
law 18324
subst 18309 18239 844 18323 18325
subst 18308 18239 18232 18247 18326
refl 18209
law 18328
subst 18307 844 18232 18327 18329
subst 18289 18290 18217 18306 18330
subst 18213 18209 18217 18331 18215
subst 18220 18271 18221 18288 18332
subst 18220 18221 18218 18270 18333
subst 18219 18210 18218 18334 18215
+ 51 379
+ 18232 18336
+ 18291 18232
= 18338 1
+ 527 18336
+ 51 18340
+ 534 18232
+ 51 18342
= 18343 231
= 18342 1
+ 534 231
= 18346 18302
+ 705 8
+ 5 9405
= 18348 18349
all 18350
spec 34 527 3106
spec 18351 51 18352
spec 18347 379 18353
subst 18345 18294 18217 18300 18354
refl 18341
law 18356
subst 18344 18340 18217 18355 18357
spec 18303 18336 18304
subst 18339 18341 18218 18358 18359
+ 18232 578
+ 18291 844
= 18362 18301
= 844 1
+ 379 51
spec 11842 51 11843
= 1 18239
= 18239 1
+ 379 0
s 18369
= 18312 193
add0 379
law 18372
refl 18370
law 18374
subst 18371 18369 379 18373 18375
addS 379 0
law 18377
subst 18368 18370 578 18376 18378
refl 18365
law 18380
subst 18367 18365 578 18379 18381
subst 18364 18365 18336 18366 18382
refl 18361
law 18384
subst 18363 578 18336 18383 18385
+ 1 844
= 17702 18387
refl 17700
law 18389
subst 18388 844 18232 18327 18390
subst 18208 18361 18337 18386 18391
subst 18208 18337 18218 18360 18392
subst 18208 18218 18210 18335 18393
subst 18208 18210 1000 18216 18394
mp 17701 18207 18395
= 680 2016
imp 18397 89
all 18398
imp 18399 89
+ 2021 112
= 17 18401
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
imp 18400 18406
imp 18407 89
imp 18408 89
imp 2013 18409
imp 18410 89
imp 18411 89
imp 748 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
* 2014 112
s 18421
+ 18422 1
= 18423 2197
imp 18424 89
all 18425
imp 18426 89
+ 2202 18421
= 17 18428
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 18427 18433
imp 18434 89
imp 18435 89
imp 2194 18436
imp 18437 89
imp 18438 89
imp 748 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 18420 18447
spec 884 534 3106
spec 18448 17 18449
mp 2333 18450 3106
mp 17699 18396 18451
* 2049 112
s 18453
+ 18454 1
= 18455 2127
imp 18456 89
all 18457
imp 18458 89
+ 2132 18453
= 17 18460
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
imp 18459 18465
imp 18466 89
imp 18467 89
imp 2124 18468
imp 18469 89
imp 18470 89
imp 748 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 16483 18479
spec 884 527 3106
spec 18480 5 18481
mp 2357 18482 3106
mp 17672 18452 18483
* 1169 112
s 18485
+ 18486 1
= 18487 2460
imp 18488 89
all 18489
imp 18490 89
+ 2465 18485
= 17 18492
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
imp 18491 18497
imp 18498 89
imp 18499 89
imp 2457 18500
imp 18501 89
imp 18502 89
imp 748 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 16853 18511
spec 884 379 3106
spec 18512 1 18513
mp 16433 18514 3106
mp 17645 18484 18515
* 17617 1239
* 18517 2223
= 18518 1
* 5 17614
* 18520 127
* 844 18521
* 1239 1
* 18523 112
* 578 18524
+ 18522 18525
* 17 1239
* 18527 379
* 1000 18528
* 17617 5
* 18530 127
* 844 18531
+ 18529 18532
= 18533 1
* 844 17
* 578 17
+ 18535 18536
* 1000 112
* 844 112
+ 18538 18539
* 193 112
= 18540 18541
= 1 18211
subst 18543 18209 534 3106 18329
subst 10209 534 18209 18544 10733
= 18540 1
+ 16554 16578
+ 17 18547
+ 17 18548
* 18210 17
* 18212 112
= 1 18551
= 18551 1
* 18218 17
+ 51 18223
* 18555 112
= 18556 1
* 18217 17
+ 3497 18558
* 18223 112
+ 3557 18560
= 18561 1
+ 17 18558
+ 112 18560
= 18564 113
= 18560 1
* 11889 17
+ 3497 18567
* 18222 112
+ 3557 18569
= 18570 1
+ 17 18567
+ 112 18569
= 18573 113
= 18569 1
+ 16564 16591
+ 16566 17311
= 18577 1
+ 16554 16591
* 112 527
+ 18580 17311
+ 18580 1
= 18581 18582
refl 18579
law 18584
subst 18583 16591 16578 17316 18585
+ 1 17311
= 18577 18587
refl 18576
law 18589
subst 18588 16564 16554 16572 18590
subst 18578 18579 18547 18586 18591
* 18222 1
+ 16543 16542
= 18593 18594
* 9908 1
+ 16542 59
= 18596 18597
all 18598
spec 80 379 3106
spec 18599 527 18600
spec 18595 17 18601
subst 18575 18576 18547 18592 18602
refl 18572
law 18604
subst 18574 18567 18547 18603 18605
+ 1 18569
= 18570 18607
spec 56 17 3106
refl 18568
law 18610
subst 18608 3497 17 18609 18611
subst 18571 18572 18548 18606 18612
* 18223 1
+ 55 18593
= 18614 18615
* 3962 1
+ 55 59
= 18617 18618
all 18619
spec 80 51 3106
spec 18620 11889 18621
spec 18616 17 18622
subst 18566 18568 18548 18613 18623
refl 18563
law 18625
subst 18565 18558 18548 18624 18626
+ 1 18560
= 18561 18628
refl 18559
law 18630
subst 18629 3497 17 18609 18631
subst 18562 18563 18549 18627 18632
* 18555 1
+ 55 18614
= 18634 18635
spec 18620 18217 18621
spec 18636 17 18637
subst 18557 18559 18549 18633 18638
= 18551 16593
refl 18550
law 18641
subst 18640 18210 18218 18334 18642
subst 18553 18554 18549 18639 18643
subst 18552 18550 18549 18644 18642
+ 17 16578
+ 17 16554
+ 18646 18647
* 112 534
+ 112 18649
+ 112 18580
+ 18650 18651
= 18652 1
+ 16578 18647
+ 17 18654
+ 18649 18651
+ 112 18656
= 18657 113
= 18656 1
+ 16578 16554
+ 17 18660
+ 18649 18580
+ 112 18662
= 18663 113
+ 18649 1
+ 1 18649
= 18665 18666
spec 15 16578 3106
spec 18667 16554 18668
refl 18661
law 18670
subst 18664 18660 18547 18669 18671
+ 18649 113
+ 112 18665
= 18673 18674
* 127 705
+ 18676 8
+ 18676 1
+ 5 18678
= 18677 18679
all 18680
spec 34 16578 3106
spec 18681 17 18682
spec 18675 16554 18683
subst 18659 18661 18548 18672 18684
refl 18655
law 18686
subst 18658 18654 18548 18685 18687
+ 18650 1
= 18689 18674
spec 10644 16578 10645
spec 18690 18647 18691
subst 18653 18655 18549 18688 18692
+ 18646 18536
+ 18650 18539
= 18695 18689
= 18539 1
* 18336 17
* 18232 112
= 18699 1
+ 3497 16564
+ 3557 16566
= 18702 1
+ 17 16564
+ 112 16566
= 18705 113
refl 18704
law 18707
subst 18706 16564 16554 16572 18708
+ 1 16566
= 18702 18710
refl 18701
law 18712
subst 18711 3497 17 18609 18713
subst 18703 18704 18647 18709 18714
* 18232 1
+ 55 16543
= 18716 18717
spec 18620 379 18621
spec 18718 17 18719
subst 18700 18701 18647 18715 18720
= 18539 16593
refl 18536
law 18723
subst 18722 578 18336 18383 18724
subst 18697 18698 18647 18721 18725
refl 18694
law 18727
subst 18696 18536 18647 18726 18728
+ 1 18539
= 18540 18730
= 18538 1
* 18232 17
* 18291 112
= 18734 1
+ 3497 16591
+ 3557 17311
= 18737 1
+ 17 16591
+ 112 17311
= 18740 113
refl 18739
law 18742
subst 18741 16591 16578 17316 18743
= 18737 18587
refl 18736
law 18746
subst 18745 3497 17 18609 18747
subst 18738 18739 18646 18744 18748
* 18291 1
+ 55 16542
= 18750 18751
spec 18620 527 18621
spec 18752 17 18753
subst 18735 18736 18646 18749 18754
= 18538 16593
refl 18535
law 18757
subst 18756 844 18232 18327 18758
subst 18732 18733 18646 18755 18759
refl 18537
law 18761
subst 18731 18535 18646 18760 18762
subst 18546 18694 18648 18729 18763
subst 18546 18648 18549 18693 18764
subst 18546 18549 18550 18645 18765
subst 18542 18209 534 18545 18766
* 1000 1
+ 18768 18532
= 18769 18540
= 1 18528
+ 527 578
= 18772 534
imp 15365 1273
imp 14771 16306
imp 18775 89
imp 18776 89
imp 15371 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
imp 15370 18791
imp 18792 89
imp 18774 18793
imp 18794 89
+ 534 844
= 18796 705
* 70 379
= 18798 112
imp 17741 18799
imp 2333 18800
imp 16660 18801
imp 18797 18802
imp 16702 18803
+ 705 1000
= 18805 794
= 11369 127
imp 17855 18807
imp 11468 18808
imp 16762 18809
imp 18806 18810
imp 16736 18811
all 18812
+ 794 1074
= 18814 1197
imp 17941 15131
imp 1355 18816
imp 1318 18817
imp 18815 18818
imp 16803 18819
all 18820
all 18821
imp 1265 1357
imp 15395 18823
imp 14771 18824
imp 15371 18825
imp 16926 18826
all 18827
all 18828
all 18829
imp 16939 1273
imp 16971 1361
imp 18832 89
imp 18833 89
imp 10096 18834
imp 18835 89
imp 18836 89
imp 16947 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 18848 89
all 18849
imp 18850 89
imp 16945 18851
imp 18852 89
imp 18831 18853
imp 18854 89
imp 13528 1981
imp 9457 18856
imp 16672 18857
imp 18855 18858
all 18859
all 18860
all 18861
all 18862
= 13679 527
imp 18864 89
all 18865
imp 18866 89
imp 18867 1273
= 1275 1319
imp 18869 89
all 18870
imp 18871 89
= 1280 5829
imp 13724 1364
imp 18874 89
imp 18875 89
imp 18873 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 18872 18890
imp 18891 89
imp 18868 18892
imp 18893 89
imp 9524 1982
imp 9490 18895
imp 18894 18896
all 18897
all 18898
all 18899
all 18900
all 18901
spec 1991 534 3106
spec 18902 527 18903
spec 18863 127 18904
spec 18830 578 18905
spec 18822 17 18906
spec 18813 5 18907
spec 18804 17614 18908
mp 18795 18909 3106
= 18796 1
subst 18543 18209 18217 18331 18329
= 18796 9392
refl 18772
law 18914
subst 18913 578 18336 18383 18915
subst 18911 18340 18217 18355 18916
subst 18911 18217 18209 18912 18917
subst 18911 18209 534 3106 18918
mp 18773 18910 18919
mp 2333 18920 3106
mp 2357 18921 3106
mp 17645 18922 18515
refl 18521
law 18924
subst 18771 18521 17 18923 18925
* 844 1
+ 18538 18927
= 18928 18540
= 1 18531
= 18209 534
imp 15423 15123
imp 15454 15135
imp 18933 89
imp 18934 89
imp 14771 18935
imp 18936 89
imp 18937 89
imp 15430 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
imp 18949 89
all 18950
imp 18951 89
imp 15428 18952
imp 18953 89
imp 18932 18954
imp 18955 89
= 6145 1074
imp 18957 89
all 18958
imp 18959 89
imp 18960 1273
= 9400 794
imp 18962 89
all 18963
imp 18964 89
= 17755 1327
imp 17780 1361
imp 18967 89
imp 18968 89
imp 9457 18969
imp 18970 89
imp 18971 89
imp 18966 18972
imp 18973 89
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
imp 18983 89
all 18984
imp 18985 89
imp 18965 18986
imp 18987 89
imp 18961 18988
imp 18989 89
= 18211 705
* 17742 127
= 18992 112
imp 16853 18993
imp 17699 18994
imp 16660 18995
imp 18991 18996
imp 18990 18997
= 5465 1169
imp 18999 89
all 19000
imp 19001 89
imp 19002 16666
= 6145 1197
imp 19004 89
all 19005
imp 19006 89
= 17867 1290
imp 17892 16678
imp 19009 89
imp 19010 89
imp 9524 19011
imp 19012 89
imp 19013 89
imp 19008 19014
imp 19015 89
imp 19016 89
all 19017
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
imp 19007 19028
imp 19029 89
imp 19003 19030
imp 19031 89
+ 1074 534
= 19033 794
= 2077 127
imp 16483 19035
imp 11527 19036
imp 16762 19037
imp 19034 19038
imp 19032 19039
all 19040
= 5478 2049
imp 19042 89
all 19043
imp 19044 89
imp 19045 13553
= 5465 1160
imp 19047 89
all 19048
imp 19049 89
= 17952 1319
imp 17977 13560
imp 19052 89
imp 19053 89
imp 9627 19054
imp 19055 89
imp 19056 89
imp 19051 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
imp 19050 19071
imp 19072 89
imp 19046 19073
imp 19074 89
+ 1169 705
= 19076 1197
imp 18420 11370
imp 15297 19078
imp 1318 19079
imp 19077 19080
imp 19075 19081
all 19082
all 19083
= 6911 2014
imp 19085 89
all 19086
imp 19087 89
imp 19088 13589
= 5478 1327
imp 19090 89
all 19091
imp 19092 89
= 18026 1282
imp 18051 13627
imp 19095 89
imp 19096 89
imp 9991 19097
imp 19098 89
imp 19099 89
imp 19094 19100
imp 19101 89
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
all 19109
imp 19110 89
imp 19111 89
all 19112
imp 19113 89
imp 19093 19114
imp 19115 89
imp 19089 19116
imp 19117 89
imp 1265 15131
imp 15454 19119
imp 14771 19120
imp 15430 19121
imp 19118 19122
all 19123
all 19124
all 19125
= 7030 1328
imp 19127 89
all 19128
imp 19129 89
imp 19130 1273
= 6911 1290
imp 19132 89
all 19133
imp 19134 89
= 18100 5719
imp 10096 18128
imp 19137 89
imp 19138 89
imp 19136 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 19135 19153
imp 19154 89
imp 19131 19155
imp 19156 89
imp 17780 1981
imp 9457 19158
imp 18966 19159
imp 19157 19160
all 19161
all 19162
all 19163
all 19164
spec 18902 844 18903
spec 19165 112 19166
spec 19126 379 19167
spec 19084 17 19168
spec 19041 1239 19169
spec 18998 1 19170
mp 18956 19171 3106
mp 18931 19172 3106
mp 2333 19173 3106
mp 17672 19174 18483
mp 16433 19175 3106
refl 18524
law 19177
subst 18930 18524 17 19176 19178
subst 18929 17 18524 19179 18762
subst 18770 17 18521 18926 19180
subst 18534 18537 17617 18767 19181
* 5 112
* 1 19183
* 112 379
* 5 19185
* 1 19186
* 379 527
* 112 19188
* 5 19189
* 1 19190
* 5 18580
* 1 19192
* 5 127
* 1 19194
* 127 379
* 5 19196
* 1 19197
* 127 19188
* 5 19199
* 1 19200
* 127 527
* 5 19202
* 1 19203
+ 19201 19204
+ 19198 19205
+ 19195 19206
+ 19193 19207
+ 19191 19208
+ 19187 19209
+ 19184 19210
= 1 18533
+ 19191 19193
+ 19187 19213
+ 19184 19214
+ 19207 19215
* 17 19188
* 5 19217
* 527 534
* 379 19219
* 17 19220
* 5 19221
* 379 534
* 17 19223
* 5 19224
+ 19222 19225
+ 19218 19226
+ 16555 19227
* 17 127
* 5 19229
* 17 19202
* 5 19231
* 127 19219
* 17 19233
* 5 19234
* 127 534
* 17 19236
* 5 19237
+ 19235 19238
+ 19232 19239
+ 19230 19240
+ 19228 19241
= 19242 1
+ 19193 19206
+ 19191 19244
+ 19187 19245
+ 19184 19246
+ 19195 19247
+ 19238 19227
+ 19235 19249
+ 19232 19250
+ 19230 19251
+ 16555 19252
= 19253 1
+ 19195 19246
+ 19184 19255
+ 16555 19251
+ 19230 19257
+ 19230 1
= 19258 19259
= 19257 1
+ 19195 19245
+ 19187 19262
+ 16555 19250
+ 19232 19264
+ 19232 1
= 19265 19266
= 19264 1
+ 19195 19244
+ 19191 19269
+ 16555 19249
+ 19235 19271
+ 19235 1
= 19272 19273
+ 19238 1
+ 16555 19275
+ 16555 1
+ 19238 19277
= 19276 19278
* 17 18580
+ 19280 8
+ 19280 1
+ 5 19282
= 19281 19283
all 19284
spec 34 19195 3106
spec 19285 19193 19286
spec 19279 19206 19287
refl 19270
law 19289
subst 19274 19269 19208 19288 19290
+ 16555 19273
+ 19235 19277
= 19292 19293
spec 19285 19191 19286
spec 19294 19244 19295
subst 19268 19270 19209 19291 19296
refl 19263
law 19298
subst 19267 19262 19209 19297 19299
+ 16555 19266
+ 19232 19277
= 19301 19302
spec 19285 19187 19286
spec 19303 19245 19304
subst 19261 19263 19210 19300 19305
refl 19256
law 19307
subst 19260 19255 19210 19306 19308
+ 16555 19259
+ 19230 19277
= 19310 19311
spec 19285 19184 19286
spec 19312 19246 19313
subst 19254 19256 19211 19309 19314
+ 19206 19215
+ 19195 19316
+ 19227 19241
+ 16555 19318
= 19319 19277
= 19318 1
+ 19193 19205
+ 19191 19322
+ 19187 19323
+ 19184 19324
+ 19198 19325
+ 19238 19226
+ 19235 19327
+ 19232 19328
+ 19230 19329
+ 19218 19330
= 19331 1
+ 19198 19324
+ 19184 19333
+ 19218 19329
+ 19230 19335
= 19336 19259
= 19335 1
+ 19198 19323
+ 19187 19339
+ 19218 19328
+ 19232 19341
= 19342 19266
= 19341 1
+ 19198 19322
+ 19191 19345
+ 19218 19327
+ 19235 19347
= 19348 19273
+ 19218 19275
+ 19218 1
+ 19238 19351
= 19350 19352
* 112 19219
* 17 19354
+ 19355 8
+ 19355 1
+ 5 19357
= 19356 19358
all 19359
spec 34 19198 3106
spec 19360 19193 19361
spec 19353 19205 19362
refl 19346
law 19364
subst 19349 19345 19244 19363 19365
+ 19218 19273
+ 19235 19351
= 19367 19368
spec 19360 19191 19361
spec 19369 19322 19370
subst 19344 19346 19245 19366 19371
refl 19340
law 19373
subst 19343 19339 19245 19372 19374
+ 19218 19266
+ 19232 19351
= 19376 19377
spec 19360 19187 19361
spec 19378 19323 19379
subst 19338 19340 19246 19375 19380
refl 19334
law 19382
subst 19337 19333 19246 19381 19383
+ 19218 19259
+ 19230 19351
= 19385 19386
spec 19360 19184 19361
spec 19387 19324 19388
subst 19332 19334 19247 19384 19389
+ 19205 19215
+ 19198 19391
+ 19226 19241
+ 19218 19393
= 19394 19351
= 19393 1
+ 19193 19204
+ 19191 19397
+ 19187 19398
+ 19184 19399
+ 19201 19400
+ 19238 19225
+ 19235 19402
+ 19232 19403
+ 19230 19404
+ 19222 19405
= 19406 1
+ 19201 19399
+ 19184 19408
+ 19222 19404
+ 19230 19410
= 19411 19259
= 19410 1
+ 19201 19398
+ 19187 19414
+ 19222 19403
+ 19232 19416
= 19417 19266
= 19416 1
+ 19201 19397
+ 19191 19420
+ 19222 19402
+ 19235 19422
= 19423 19273
+ 19222 19275
+ 19222 1
+ 19238 19426
= 19425 19427
* 534 705
* 527 19429
* 112 19430
* 17 19431
+ 19432 8
+ 19432 1
+ 5 19434
= 19433 19435
all 19436
spec 34 19201 3106
spec 19437 19193 19438
spec 19428 19204 19439
refl 19421
law 19441
subst 19424 19420 19322 19440 19442
+ 19222 19273
+ 19235 19426
= 19444 19445
spec 19437 19191 19438
spec 19446 19397 19447
subst 19419 19421 19323 19443 19448
refl 19415
law 19450
subst 19418 19414 19323 19449 19451
+ 19222 19266
+ 19232 19426
= 19453 19454
spec 19437 19187 19438
spec 19455 19398 19456
subst 19413 19415 19324 19452 19457
refl 19409
law 19459
subst 19412 19408 19324 19458 19460
+ 19222 19259
+ 19230 19426
= 19462 19463
spec 19437 19184 19438
spec 19464 19399 19465
subst 19407 19409 19325 19461 19466
+ 19204 19215
+ 19201 19468
+ 19225 19241
+ 19222 19470
= 19471 19426
= 19470 1
+ 19204 19214
+ 19184 19474
+ 19225 19240
+ 19230 19476
= 19477 19259
= 19476 1
+ 19204 19213
+ 19187 19480
+ 19225 19239
+ 19232 19482
= 19483 19266
= 19482 1
+ 19204 19193
+ 19191 19486
+ 19225 19238
+ 19235 19488
= 19489 19273
+ 19225 1
+ 1 19225
= 19491 19492
spec 15 19204 3106
spec 19493 19193 19494
refl 19487
law 19496
subst 19490 19486 19397 19495 19497
+ 19225 19273
+ 19235 19491
= 19499 19500
* 527 705
* 112 19502
* 17 19503
+ 19504 8
+ 19504 1
+ 5 19506
= 19505 19507
all 19508
spec 34 19204 3106
spec 19509 19191 19510
spec 19501 19193 19511
subst 19485 19487 19398 19498 19512
refl 19481
law 19514
subst 19484 19480 19398 19513 19515
+ 19225 19266
+ 19232 19491
= 19517 19518
spec 19509 19187 19510
spec 19519 19213 19520
subst 19479 19481 19399 19516 19521
refl 19475
law 19523
subst 19478 19474 19399 19522 19524
+ 19225 19259
+ 19230 19491
= 19526 19527
spec 19509 19184 19510
spec 19528 19214 19529
subst 19473 19475 19400 19525 19530
refl 19469
law 19532
subst 19472 19468 19400 19531 19533
+ 19226 1
+ 19222 19491
= 19535 19536
+ 19432 5
+ 19538 1
= 19539 19433
all 19540
spec 23 19201 3106
spec 19541 19204 19542
spec 19537 19215 19543
subst 19396 19469 19401 19534 19544
subst 19396 19401 19325 19467 19545
refl 19392
law 19547
subst 19395 19391 19325 19546 19548
+ 19227 1
+ 19218 19535
= 19550 19551
+ 19355 5
+ 19553 1
= 19554 19356
all 19555
spec 23 19198 3106
spec 19556 19205 19557
spec 19552 19215 19558
subst 19321 19392 19326 19549 19559
subst 19321 19326 19247 19390 19560
refl 19317
law 19562
subst 19320 19316 19247 19561 19563
+ 19228 1
+ 16555 19550
= 19565 19566
+ 19280 5
+ 19568 1
= 19569 19281
all 19570
spec 23 19195 3106
spec 19571 19206 19572
spec 19567 19215 19573
subst 19243 19317 19248 19564 19574
subst 19243 19248 19211 19315 19575
+ 19207 18525
+ 19228 18532
= 19578 19565
= 18532 1
+ 19184 19193
* 18336 19581
+ 19230 19238
* 18232 19583
= 19584 1
+ 19187 19191
+ 19581 19586
+ 19232 19235
+ 19583 19588
= 19589 1
+ 19193 19586
+ 19184 19591
+ 19238 19588
+ 19230 19593
= 19594 19259
= 19593 1
+ 19193 19191
+ 19187 19597
+ 19238 19235
+ 19232 19599
= 19600 19266
+ 1 19238
= 19275 19602
spec 15 19193 3106
spec 19603 19191 19604
refl 19598
law 19606
subst 19601 19597 19213 19605 19607
+ 19238 19266
+ 19232 19275
= 19609 19610
* 379 705
* 112 19612
* 17 19613
+ 19614 8
+ 19614 1
+ 5 19616
= 19615 19617
all 19618
spec 34 19193 3106
spec 19619 19187 19620
spec 19611 19191 19621
subst 19596 19598 19214 19608 19622
refl 19592
law 19624
subst 19595 19591 19214 19623 19625
+ 19583 1
+ 19230 19275
= 19627 19628
* 17 19185
+ 19630 5
+ 19631 1
+ 19630 8
= 19632 19633
all 19634
spec 23 19184 3106
spec 19635 19193 19636
spec 19629 19586 19637
subst 19590 19592 19215 19626 19638
* 51 19581
* 379 19581
+ 19640 19641
* 51 19583
* 527 19583
+ 19643 19644
= 19645 1
+ 19581 19641
+ 19583 19644
= 19648 19627
= 19644 1
* 379 19184
* 379 19193
+ 19651 19652
* 527 19230
* 527 19238
+ 19654 19655
= 19656 1
+ 19187 19652
+ 19232 19655
= 19659 19266
= 19655 1
* 379 19192
* 1 19662
* 527 19237
* 5 19664
= 19665 59
= 19664 1
* 379 18580
* 5 19668
* 527 19236
* 17 19670
= 19671 70
= 19670 1
* 19185 527
* 19202 1
* 127 16543
= 19675 19676
* 16589 1
* 379 59
= 19678 19679
all 19680
spec 86 112 3106
spec 19681 379 19682
spec 19677 527 19683
* 379 112
* 19685 527
* 527 127
* 19687 534
= 19688 17300
spec 16570 112 16571
refl 19686
law 19691
subst 19689 19685 19185 19690 19692
= 1 19688
* 19687 1
* 127 1
* 527 19696
= 19695 19697
spec 16607 112 16608
spec 19698 527 19699
subst 19694 19686 19668 19700 19692
subst 19673 19686 19674 19693 19701
subst 19673 19674 19189 19684 19702
refl 19669
law 19704
subst 19672 19668 19189 19703 19705
* 16576 18580
spec 16581 18580 16587
* 16589 18580
* 16591 19236
* 1 19236
= 19710 19711
refl 19709
law 19713
subst 19712 16589 16576 16595 19714
= 1 19710
spec 16602 18580 16609
subst 19716 19709 19662 19717 19714
subst 19667 19709 19707 19715 19718
subst 19667 19707 19669 19708 19719
subst 19667 19669 19190 19706 19720
refl 19663
law 19722
subst 19666 19662 19190 19721 19723
* 1 379
* 19725 19192
* 17320 1
* 5 16543
= 19727 19728
spec 86 1 3106
spec 85 379 19730
spec 19729 19192 19731
* 379 1
* 19733 19192
* 17328 19237
* 1 19237
= 19735 19736
spec 16570 1 16571
refl 19734
law 19739
subst 19737 19733 19725 19738 19740
= 1 19735
* 17328 1
* 527 59
= 19743 19744
spec 16607 1 16608
spec 19745 19192 19746
subst 19742 19734 19652 19747 19740
subst 19661 19734 19726 19741 19748
subst 19661 19726 19663 19732 19749
subst 19661 19663 19191 19724 19750
refl 19658
law 19752
subst 19660 19652 19191 19751 19753
+ 1 19655
= 19656 19755
= 19654 1
* 379 19183
* 1 19758
* 527 19229
* 5 19760
= 19761 59
= 19760 1
* 5 19685
* 17 19687
= 19765 70
refl 19764
law 19767
subst 19766 19685 19185 19690 19768
* 16576 112
spec 16581 112 16587
* 16589 112
* 16591 127
* 1 127
= 19773 19774
refl 19772
law 19776
subst 19775 16589 16576 16595 19777
= 1 19773
spec 16602 112 16609
subst 19779 19772 19758 19780 19777
subst 19763 19772 19770 19778 19781
subst 19763 19770 19764 19771 19782
subst 19763 19764 19186 19769 19783
refl 19759
law 19785
subst 19762 19758 19186 19784 19786
* 19725 19183
spec 19729 19183 19731
* 19733 19183
* 17328 19229
* 1 19229
= 19791 19792
refl 19790
law 19794
subst 19793 19733 19725 19738 19795
= 1 19791
spec 19745 19183 19746
subst 19797 19790 19651 19798 19795
subst 19757 19790 19788 19796 19799
subst 19757 19788 19759 19789 19800
subst 19757 19759 19187 19787 19801
refl 19653
law 19803
subst 19756 19651 19187 19802 19804
subst 19657 19658 19586 19754 19805
* 527 19259
+ 19654 16543
= 19807 19808
* 534 8
+ 16603 16542
= 19810 19811
all 19812
spec 74 379 3106
spec 19813 19184 19814
spec 19809 19193 19815
subst 19650 19653 19586 19806 19816
refl 19647
law 19818
subst 19649 19641 19586 19817 19819
+ 1 19644
= 19645 19821
= 19643 1
* 51 19184
* 51 19193
+ 19824 19825
* 51 19230
* 51 19238
+ 19827 19828
= 19829 1
+ 19184 19825
+ 19230 19828
= 19832 19259
spec 56 19193 3106
refl 19831
law 19835
subst 19833 19825 19193 19834 19836
+ 1 19828
= 19829 19838
spec 56 19184 3106
refl 19826
law 19841
subst 19839 19824 19184 19840 19842
subst 19830 19831 19581 19837 19843
* 51 19259
+ 19827 55
= 19845 19846
* 51 8
+ 734 55
= 19848 19849
all 19850
spec 74 51 3106
spec 19851 19184 19852
spec 19847 19193 19853
subst 19823 19826 19581 19844 19854
refl 19642
law 19856
subst 19822 19640 19581 19855 19857
subst 19646 19647 19587 19820 19858
spec 18718 19581 18719
subst 19585 19642 19587 19859 19860
subst 19585 19587 19215 19639 19861
* 18336 18524
* 18232 18531
= 19864 18716
= 18531 1
* 1 17320
+ 64 19867
* 19868 112
* 5 17322
+ 16559 19870
* 19871 127
= 19872 1
* 64 112
* 19867 112
+ 19874 19875
* 16559 127
* 19870 127
+ 19877 19878
= 19879 1
+ 19184 19875
+ 19230 19878
= 19882 19259
= 19878 1
* 17320 112
* 1 19885
* 17322 127
* 5 19887
= 19888 59
= 19887 1
* 5 16566
* 534 127
* 17 19892
= 19893 70
spec 17314 112 17315
refl 19891
law 19896
subst 19894 16566 18580 19895 19897
spec 17325 112 17326
subst 19890 19891 19192 19898 19899
refl 19886
law 19901
subst 19889 19885 19192 19900 19902
* 19870 1
* 5 17323
= 19904 19905
spec 85 17320 19730
spec 19906 112 19907
subst 19884 19886 19193 19903 19908
refl 19881
law 19910
subst 19883 19875 19193 19909 19911
+ 1 19878
= 19879 19913
* 16559 1
* 5 70
= 19915 19916
spec 85 5 19730
spec 19917 112 19918
refl 19876
law 19920
subst 19914 19874 19184 19919 19921
subst 19880 19881 19581 19912 19922
* 19871 1
+ 19915 19904
= 19924 19925
+ 16561 5
* 19927 1
+ 16625 59
= 19928 19929
all 19930
spec 80 64 3106
spec 19931 19867 19932
spec 19926 112 19933
subst 19873 19876 19581 19923 19934
= 18531 19774
= 18530 1
+ 5 17320
* 19938 1
+ 17 17322
* 19940 5
= 19941 1
+ 59 19727
* 17322 5
+ 69 19944
= 19945 1
+ 64 19727
+ 16559 19944
+ 16559 1
= 19948 19949
= 19944 1
* 5 16569
* 5 534
* 17 19953
= 19954 1
* 64 527
spec 19917 527 19918
* 69 534
= 19958 17300
* 1 17
= 70 19960
spec 66 5 3106
spec 19961 1 19962
refl 11369
law 19964
subst 19959 59 64 19963 19965
= 1 19958
spec 16585 1 16586
spec 84 527 19968
subst 19967 11369 19952 19969 19965
subst 19955 11369 19956 19966 19970
subst 19955 19956 19867 19957 19971
* 17 16603
= 19973 70
spec 17314 1 17315
refl 19728
law 19976
subst 19974 16543 16569 19975 19977
spec 17325 1 17326
subst 19951 19728 19952 19978 19979
subst 19951 19952 19867 19972 19980
refl 19947
law 19982
subst 19950 19727 19867 19981 19983
+ 1 19944
= 19945 19985
refl 19943
law 19987
subst 19986 59 64 19963 19988
subst 19946 19947 19868 19984 19989
* 19940 1
+ 70 17323
= 19991 19992
* 135 1
+ 253 59
= 19994 19995
all 19996
spec 80 5 3106
spec 19997 17320 19998
spec 19993 1 19999
subst 19942 19943 19868 19990 20000
= 18530 64
= 17617 1
* 18232 5
* 18291 17
= 20005 1
+ 734 17328
+ 3497 17330
= 20008 1
+ 5 17328
+ 17 17330
= 20011 25
refl 20010
law 20013
subst 20012 17328 17320 17333 20014
+ 1 17330
= 20008 20016
spec 56 5 3106
refl 20007
law 20019
subst 20017 734 5 20018 20020
subst 20009 20010 19938 20015 20021
spec 18752 5 18753
subst 20006 20007 19938 20022 20023
= 17617 19960
refl 1239
law 20026
subst 20025 844 18232 18327 20027
subst 20003 20004 19938 20024 20028
refl 18523
law 20030
subst 20002 1239 19938 20029 20031
subst 19937 19939 19868 20001 20032
subst 19936 18523 19868 20033 19178
subst 19866 19869 19581 19935 20034
refl 19863
law 20036
subst 19865 18524 19581 20035 20037
* 1 18531
= 18532 20039
refl 18525
law 20041
subst 20040 578 18336 18383 20042
subst 19580 19863 19582 20038 20043
subst 19580 19582 19215 19862 20044
refl 19577
law 20046
subst 19579 18525 19215 20045 20047
+ 1 18532
= 18533 20049
= 18529 1
+ 19195 19198
* 18232 20052
+ 16555 19218
* 18291 20054
= 20055 1
+ 20052 19205
+ 20054 1
+ 16555 19351
= 20058 20059
spec 19571 19198 19572
spec 20060 19205 20061
* 51 20052
* 527 20052
+ 20063 20064
* 51 20054
* 534 20054
+ 20066 20067
= 20068 1
+ 20052 20064
+ 20054 20067
= 20071 20058
= 20067 1
+ 19204 19201
spec 19493 19201 19494
* 527 19195
* 527 19198
+ 20076 20077
* 534 16555
* 534 19218
+ 20079 20080
= 20081 1
+ 19204 20077
+ 19225 20080
= 20084 19491
= 20080 1
* 527 19197
* 1 20087
* 534 19217
* 5 20089
= 20090 59
= 20089 1
* 527 19196
* 5 20093
* 534 19188
* 17 20095
= 20096 70
= 20095 1
* 527 379
* 127 20099
* 534 527
* 379 20101
= 20102 19733
spec 17314 379 17315
refl 20100
law 20105
subst 20103 20099 19188 20104 20106
* 19202 379
* 19223 1
* 379 16542
= 20109 20110
all 19745
spec 86 127 3106
spec 20112 527 20113
spec 20111 379 20114
* 19687 379
* 534 379
* 20117 527
= 20118 16569
spec 17314 127 17315
refl 20116
law 20121
subst 20119 19687 19202 20120 20122
= 1 20118
* 20117 1
* 534 19733
= 20125 20126
spec 17345 127 17346
spec 20127 379 20128
subst 20124 20116 20093 20129 20122
subst 20098 20116 20108 20123 20130
subst 20098 20108 20100 20115 20131
subst 20098 20100 19199 20107 20132
refl 20094
law 20134
subst 20097 20093 19199 20133 20135
* 17320 19196
spec 17325 19196 17326
* 17328 19196
* 17330 19188
* 1 19188
= 20140 20141
refl 20139
law 20143
subst 20142 17328 17320 17333 20144
= 1 20140
spec 17340 19196 17347
subst 20146 20139 20087 20147 20144
subst 20092 20139 20137 20145 20148
subst 20092 20137 20094 20138 20149
subst 20092 20094 19200 20136 20150
refl 20088
law 20152
subst 20091 20087 19200 20151 20153
* 16569 19197
* 19953 1
* 5 16542
= 20156 20157
spec 85 527 19730
spec 20158 19197 20159
* 16543 19197
* 16603 19217
* 1 19217
= 20162 20163
refl 20161
law 20165
subst 20164 16543 16569 19975 20166
= 1 20162
spec 17345 1 17346
spec 16606 19197 20169
subst 20168 20161 20077 20170 20166
subst 20086 20161 20155 20167 20171
subst 20086 20155 20088 20160 20172
subst 20086 20088 19201 20154 20173
refl 20083
law 20175
subst 20085 20077 19201 20174 20176
+ 1 20080
= 20081 20178
= 20079 1
* 527 19194
* 1 20181
* 534 16554
* 5 20183
= 20184 59
= 20183 1
* 5 19687
* 17 20117
= 20188 70
refl 20187
law 20190
subst 20189 19687 19202 20120 20191
* 17320 127
spec 17325 127 17326
* 17328 127
* 17330 379
= 20196 19725
refl 20195
law 20198
subst 20197 17328 17320 17333 20199
= 1 20196
spec 17340 127 17347
subst 20201 20195 20181 20202 20199
subst 20186 20195 20193 20200 20203
subst 20186 20193 20187 20194 20204
subst 20186 20187 19203 20192 20205
refl 20182
law 20207
subst 20185 20181 19203 20206 20208
* 16569 19194
spec 20158 19194 20159
* 16543 19194
* 16603 16554
* 1 16554
= 20213 20214
refl 20212
law 20216
subst 20215 16543 16569 19975 20217
= 1 20213
spec 16606 19194 20169
subst 20219 20212 20076 20220 20217
subst 20180 20212 20210 20218 20221
subst 20180 20210 20182 20211 20222
subst 20180 20182 19204 20209 20223
refl 20078
law 20225
subst 20179 20076 19204 20224 20226
subst 20082 20083 20074 20177 20227
* 534 19277
+ 20079 16542
= 20229 20230
* 705 8
* 705 1
+ 17341 20233
= 20232 20234
all 20235
spec 74 527 3106
spec 20236 19195 20237
spec 20231 19198 20238
subst 20073 20078 20074 20228 20239
subst 20073 20074 19205 20075 20240
refl 20070
law 20242
subst 20072 20064 19205 20241 20243
+ 1 20067
= 20068 20245
= 20066 1
* 51 19195
* 51 19198
+ 20248 20249
* 51 16555
* 51 19218
+ 20251 20252
= 20253 1
+ 19195 20249
+ 16555 20252
= 20256 19277
spec 56 19198 3106
refl 20255
law 20259
subst 20257 20249 19198 20258 20260
+ 1 20252
= 20253 20262
spec 56 19195 3106
refl 20250
law 20265
subst 20263 20248 19195 20264 20266
subst 20254 20255 20052 20261 20267
* 51 19277
+ 20251 55
= 20269 20270
spec 19851 19195 19852
spec 20271 19198 20272
subst 20247 20250 20052 20268 20273
refl 20065
law 20275
subst 20246 20063 20052 20274 20276
subst 20069 20070 20057 20244 20277
spec 18752 20052 18753
subst 20056 20065 20057 20278 20279
subst 20056 20057 19207 20062 20280
* 18232 18521
* 18291 18528
= 20283 18750
= 18528 1
* 1 16576
+ 64 20286
* 20287 127
+ 16559 17296
* 20289 379
= 20290 1
* 64 127
* 20286 127
+ 20292 20293
* 17296 379
+ 16624 20295
= 20296 1
+ 19195 20293
+ 16555 20295
= 20299 19277
= 20295 1
* 16576 127
* 1 20302
* 16578 379
* 5 20304
= 20305 59
= 20304 1
* 379 127
* 5 20308
* 17 20099
= 20310 70
spec 16570 127 16571
refl 20309
law 20313
subst 20311 20308 19196 20312 20314
spec 16581 127 16587
subst 20307 20309 19197 20315 20316
refl 20303
law 20318
subst 20306 20302 19197 20317 20319
* 17296 1
* 5 16579
= 20321 20322
spec 85 16576 19730
spec 20323 127 20324
subst 20301 20303 19198 20320 20325
refl 20298
law 20327
subst 20300 20293 19198 20326 20328
+ 1 20295
= 20296 20330
spec 19917 127 19918
refl 20294
law 20333
subst 20331 20292 19195 20332 20334
subst 20297 20298 20052 20329 20335
* 20289 1
+ 19915 20321
= 20337 20338
spec 19931 20286 19932
spec 20339 127 20340
subst 20291 20294 20052 20336 20341
= 18528 19725
= 18527 1
+ 1 19725
* 5 20345
* 17 19938
= 20347 1
* 5 19725
+ 59 20349
* 17 17320
+ 69 20351
= 20352 1
+ 64 20349
+ 16559 20351
= 20355 19949
= 20351 1
* 64 379
spec 19917 379 19918
= 16547 16569
refl 2077
law 20361
subst 20360 59 64 19963 20362
= 1 16547
spec 84 379 19968
subst 20364 2077 20349 20365 20362
subst 20357 2077 20358 20363 20366
subst 20357 20358 20286 20359 20367
refl 20354
law 20369
subst 20356 20349 20286 20368 20370
+ 1 20351
= 20352 20372
refl 20350
law 20374
subst 20373 59 64 19963 20375
subst 20353 20354 20287 20371 20376
* 112 8
+ 148 253
= 20378 20379
all 20380
spec 74 5 3106
spec 20381 1 20382
spec 72 19725 20383
subst 20348 20350 20287 20377 20384
= 18527 70
= 1239 1
* 18336 1
= 20004 1
+ 55 19733
= 20007 1
+ 1 19733
= 20010 8
refl 20392
law 20394
subst 20393 19733 19725 19738 20395
+ 1 17328
= 20007 20397
spec 56 1 3106
refl 20390
law 20400
subst 20398 55 1 20399 20401
subst 20391 20392 20345 20396 20402
spec 18718 1 18719
subst 20389 20390 20345 20403 20404
= 1239 64
refl 17614
law 20407
subst 20406 578 18336 18383 20408
subst 20387 20388 20345 20405 20409
refl 18520
law 20411
subst 20386 17614 20345 20410 20412
subst 20344 20346 20287 20385 20413
subst 20343 18520 20287 20414 18925
subst 20285 20288 20052 20342 20415
refl 20282
law 20417
subst 20284 18521 20052 20416 20418
* 1 18528
= 18529 20420
refl 18522
law 20422
subst 20421 844 18232 18327 20423
subst 20051 20282 20053 20419 20424
subst 20051 20053 19207 20281 20425
refl 18526
law 20427
subst 20050 18522 19207 20426 20428
subst 18534 19577 19216 20048 20429
subst 18534 19216 19211 19576 20430
subst 19212 18526 19211 20431 20428
* 5 19188
* 1 20433
+ 20434 19867
+ 20286 20435
+ 64 20436
* 20437 1084
* 17 19219
* 5 20439
+ 20440 19870
+ 17296 20441
+ 16559 20442
* 20443 11817
= 20444 1
+ 19184 19195
+ 20446 19246
+ 19230 16555
+ 20448 19251
= 20449 1
+ 20448 1
= 20451 19311
spec 19635 19195 19636
spec 20452 19246 20453
subst 20450 19256 19211 19309 20454
* 64 1084
* 20436 1084
+ 20456 20457
* 16559 11817
* 20442 11817
+ 20459 20460
= 20461 1
+ 20446 20457
+ 20448 20460
= 20464 20451
= 20460 1
+ 19187 19198
+ 20467 19323
+ 19232 19218
+ 20469 19328
= 20470 1
+ 20469 1
= 20472 19377
* 112 19223
* 17 20474
+ 20475 5
+ 20476 1
+ 20475 8
= 20477 20478
all 20479
spec 23 19187 3106
spec 20480 19198 20481
spec 20473 19323 20482
subst 20471 19340 19246 19375 20483
* 20286 1084
* 20435 1084
+ 20485 20486
* 17296 11817
* 20441 11817
+ 20488 20489
= 20490 1
+ 20467 20486
+ 20469 20489
= 20493 20472
= 20489 1
+ 19191 19201
+ 20496 19397
+ 19235 19222
+ 20498 19402
= 20499 1
+ 20498 1
= 20501 19445
* 379 19429
* 112 20503
* 17 20504
+ 20505 5
+ 20506 1
+ 20505 8
= 20507 20508
all 20509
spec 23 19191 3106
spec 20510 19201 20511
spec 20502 19397 20512
subst 20500 19421 19323 19443 20513
* 20434 1084
* 19867 1084
+ 20515 20516
* 20440 11817
* 19870 11817
+ 20518 20519
= 20520 1
+ 20496 20516
+ 20498 20519
= 20523 20501
= 20519 1
* 19867 127
+ 19875 20526
* 19870 379
+ 19878 20528
= 20529 1
+ 19193 20526
+ 19238 20528
= 20532 19275
= 20528 1
* 1 20193
* 17322 379
* 5 20536
= 20537 59
= 20536 1
subst 20539 20187 19203 20192 20194
refl 20535
law 20541
subst 20538 20193 19203 20540 20542
spec 19906 127 19907
subst 20534 20535 19204 20543 20544
refl 20531
law 20546
subst 20533 20526 19204 20545 20547
+ 1 20528
= 20529 20549
refl 20527
law 20551
subst 20550 19875 19193 19909 20552
subst 20530 20531 19397 20548 20553
* 19870 128
+ 19878 19904
= 20555 20556
* 112 705
* 17 20558
* 20559 8
* 20559 5
* 20559 1
+ 20561 20562
= 20560 20563
all 20564
spec 74 19867 3106
spec 20565 112 20566
spec 20557 127 20567
subst 20525 20527 19397 20554 20568
refl 20522
law 20570
subst 20524 20516 19397 20569 20571
+ 1 20519
= 20520 20573
= 20518 1
* 20434 112
* 20434 127
+ 20576 20577
* 20440 127
* 20440 379
+ 20579 20580
= 20581 1
+ 19191 20577
+ 19235 20580
= 20584 19273
= 20580 1
* 20433 127
* 1 20587
* 20439 379
* 5 20589
= 20590 59
= 20589 1
* 19188 127
* 5 20593
* 19219 379
* 17 20595
= 20596 70
= 20595 1
* 379 19202
* 527 19223
= 20600 1
* 19196 527
* 19188 1
* 379 16543
= 20603 20604
spec 20112 379 20113
spec 20605 527 20606
* 20308 527
* 20099 534
= 20609 17300
refl 20608
law 20611
subst 20610 20308 19196 20312 20612
= 1 20609
* 20099 1
* 527 19733
= 20615 20616
spec 16607 127 16608
spec 20617 527 20618
subst 20614 20608 20599 20619 20612
subst 20601 20608 20602 20613 20620
subst 20601 20602 19199 20607 20621
* 379 19687
* 527 20117
= 20624 16543
refl 20623
law 20626
subst 20625 19687 19202 20120 20627
* 19219 1
* 527 16542
= 20629 20630
spec 16607 527 16608
spec 20631 127 20632
subst 20598 20623 20599 20628 20633
subst 20598 20599 19199 20622 20634
refl 20594
law 20636
subst 20597 20593 19199 20635 20637
* 20439 1
* 17 20629
= 20639 20640
spec 16585 19188 16586
spec 20641 127 20642
subst 20592 20594 19200 20638 20643
refl 20588
law 20645
subst 20591 20587 19200 20644 20646
* 20440 1
* 5 20639
= 20648 20649
spec 85 20433 19730
spec 20650 127 20651
subst 20586 20588 19201 20647 20652
refl 20583
law 20654
subst 20585 20577 19201 20653 20655
+ 1 20580
= 20581 20657
= 20579 1
* 20433 112
* 1 20660
* 20439 127
* 5 20662
= 20663 59
= 20662 1
* 19188 112
* 5 20666
* 19219 127
* 17 20668
= 20669 70
= 20668 1
* 379 16566
* 527 19892
= 20673 16543
refl 20672
law 20675
subst 20674 16566 18580 19895 20676
spec 20631 112 20632
subst 20671 20672 19668 20677 20678
subst 20671 19668 19189 19703 20679
refl 20667
law 20681
subst 20670 20666 19189 20680 20682
spec 20641 112 20642
subst 20665 20667 19190 20683 20684
refl 20661
law 20686
subst 20664 20660 19190 20685 20687
spec 20650 112 20651
subst 20659 20661 19191 20688 20689
refl 20578
law 20691
subst 20658 20576 19191 20690 20692
subst 20582 20583 20496 20656 20693
* 20440 128
+ 20579 20648
= 20695 20696
* 112 19429
* 17 20698
* 20699 8
* 20699 5
* 20699 1
+ 20701 20702
= 20700 20703
all 20704
spec 74 20434 3106
spec 20705 112 20706
spec 20697 127 20707
subst 20575 20578 20496 20694 20708
refl 20517
law 20710
subst 20574 20515 20496 20709 20711
subst 20521 20522 20497 20572 20712
* 20441 1
+ 20648 19904
= 20714 20715
+ 20699 5
* 20717 1
+ 20702 59
= 20718 20719
all 20720
spec 80 20434 3106
spec 20721 19867 20722
spec 20716 1084 20723
subst 20495 20517 20497 20713 20724
subst 20495 20497 19323 20514 20725
refl 20492
law 20727
subst 20494 20486 19323 20726 20728
+ 1 20489
= 20490 20730
= 20488 1
* 20286 112
+ 20733 20293
* 17296 127
+ 20735 20295
= 20736 1
+ 19187 20293
+ 19232 20295
= 20739 19266
refl 20738
law 20741
subst 20740 20293 19198 20326 20742
= 20736 20330
= 20735 1
* 1 19770
* 16578 127
* 5 20747
= 20748 59
= 20747 1
subst 20750 19764 19186 19769 19771
refl 20746
law 20752
subst 20749 19770 19186 20751 20753
spec 20323 112 20324
subst 20745 20746 19187 20754 20755
refl 20734
law 20757
subst 20744 20733 19187 20756 20758
subst 20737 20738 20467 20743 20759
* 17296 128
+ 20735 20321
= 20761 20762
* 17 18649
* 20764 8
* 20764 5
* 20764 1
+ 20766 20767
= 20765 20768
all 20769
spec 74 20286 3106
spec 20770 112 20771
spec 20763 127 20772
subst 20732 20734 20467 20760 20773
refl 20487
law 20775
subst 20731 20485 20467 20774 20776
subst 20491 20492 20468 20729 20777
* 20442 1
+ 20321 20714
= 20779 20780
+ 20764 5
* 20782 1
+ 20767 59
= 20783 20784
all 20785
spec 80 20286 3106
spec 20786 20435 20787
spec 20781 1084 20788
subst 20466 20487 20468 20778 20789
subst 20466 20468 19246 20484 20790
refl 20463
law 20792
subst 20465 20457 19246 20791 20793
+ 1 20460
= 20461 20795
= 20459 1
+ 19874 20292
+ 19877 16624
= 20799 1
+ 19184 20292
+ 19230 16624
= 20802 19259
refl 20801
law 20804
subst 20803 20292 19195 20332 20805
+ 1 16624
= 20799 20807
refl 20798
law 20809
subst 20808 19874 19184 19919 20810
subst 20800 20801 20446 20806 20811
* 16559 128
+ 19877 19915
= 20813 20814
* 16561 8
* 16561 5
+ 20817 16625
= 20816 20818
all 20819
spec 74 64 3106
spec 20820 112 20821
spec 20815 127 20822
subst 20797 20798 20446 20812 20823
refl 20458
law 20825
subst 20796 20456 20446 20824 20826
subst 20462 20463 20447 20794 20827
* 20443 1
+ 19915 20779
= 20829 20830
spec 19931 20436 19932
spec 20831 1084 20832
subst 20445 20458 20447 20828 20833
subst 20445 20447 19211 20455 20834
* 20437 1497
* 20443 2223
= 20837 20829
spec 11873 112 11874
refl 20836
law 20840
subst 20838 1497 1084 20839 20841
* 1 2223
= 18518 20843
= 18517 1
* 19938 20345
* 19940 19938
= 20847 1
+ 20287 20435
+ 20289 1
+ 17296 1
+ 16559 20851
= 20850 20852
+ 19927 1
+ 16561 8
= 20854 20855
all 20856
spec 23 64 3106
spec 20857 20286 20858
spec 20853 20435 20859
* 17320 20345
+ 20346 20861
* 17322 19938
+ 20347 20863
= 20864 1
+ 20287 20861
+ 20289 20863
= 20867 20850
= 20863 1
+ 19867 20434
+ 19870 1
+ 1 19870
= 20871 20872
spec 15 19867 3106
spec 20873 20434 20874
* 17320 19725
+ 19727 20876
* 17322 17320
+ 19944 20878
= 20879 1
+ 19867 20876
+ 19870 20878
= 20882 20871
= 20878 1
* 5 20141
* 5 19219
* 17 20886
= 20887 1
* 64 19188
spec 19917 19188 19918
* 59 19188
* 69 19219
* 1 19219
= 20892 20893
refl 20891
law 20895
subst 20894 59 64 19963 20896
= 1 20892
spec 84 19188 19968
subst 20898 20891 20885 20899 20896
subst 20888 20891 20889 20897 20900
subst 20888 20889 20434 20890 20901
* 527 19725
* 5 20903
* 534 17320
* 17 20905
= 20906 70
= 20905 1
* 1 20099
* 5 20101
= 20910 59
refl 20909
law 20912
subst 20911 20099 19188 20104 20913
* 16569 379
spec 20158 379 20159
* 16543 379
* 16603 527
= 20918 16569
refl 20917
law 20920
subst 20919 16543 16569 19975 20921
= 1 20918
spec 16606 379 20169
subst 20923 20917 20903 20924 20921
subst 20908 20917 20915 20922 20925
subst 20908 20915 20909 20916 20926
subst 20908 20909 20141 20914 20927
refl 20904
law 20929
subst 20907 20903 20141 20928 20930
spec 17325 19725 17326
subst 20884 20904 20885 20931 20932
subst 20884 20885 20434 20902 20933
refl 20881
law 20935
subst 20883 20876 20434 20934 20936
+ 1 20878
= 20879 20938
refl 20877
law 20940
subst 20939 19727 19867 19981 20941
subst 20880 20881 20870 20937 20942
* 17322 8
+ 19944 17323
= 20944 20945
* 20558 8
* 20558 5
* 20558 1
+ 20948 20949
= 20947 20950
all 20951
spec 74 17320 3106
spec 20952 1 20953
spec 20946 19725 20954
subst 20869 20877 20870 20943 20955
subst 20869 20870 20435 20875 20956
refl 20866
law 20958
subst 20868 20861 20435 20957 20959
+ 1 20863
= 20864 20961
refl 20862
law 20963
subst 20962 20346 20287 20385 20964
subst 20865 20866 20849 20960 20965
spec 19993 20345 19999
subst 20848 20862 20849 20966 20967
subst 20848 20849 20437 20860 20968
* 19938 17614
* 19940 1239
= 20971 19991
refl 20970
law 20973
subst 20972 17614 20345 20410 20974
* 1 1239
= 18517 20976
refl 17615
law 20978
subst 20977 1239 19938 20029 20979
subst 20845 20970 20846 20975 20980
subst 20845 20846 20437 20969 20981
refl 17616
law 20983
subst 20844 17615 20437 20982 20984
subst 18519 20836 20438 20842 20985
subst 18519 20438 19211 20835 20986
subst 18519 19211 18526 20432 20987
subst 18519 18526 17617 19182 20988
mp 17618 18516 20989
mp 17613 3106 20990
intro 20991
gen 20992
mp 16435 16436 20993
intro 20994
dne 20995
mp 17582 3106 20996
intro 20997
gen 20998
mp 16435 16436 20999
intro 21000
dne 21001
mp 17550 3106 21002
intro 21003
gen 21004
mp 16435 16436 21005
intro 21006
dne 21007
intro 21008
intro 21009
intro 21010
gen 21011
gen 21012
gen 21013
gen 21014
gen 21015
mp 2261 17525 21016
intro 21017
mp 1382 3106 3106
intro 21019
intro 21020
mp 1384 3106 21021
intro 21022
dne 21023
spec 1277 112 3106
mp 1159 21025 3106
intro 21026
mp 1279 21024 21027
= 16551 112
= 16552 127
* 127 112
* 21031 534
= 21032 379
* 20308 705
= 21034 527
* 20099 794
= 21036 1
= 6145 1293
imp 21038 89
all 21039
imp 21040 89
+ 1298 794
= 17 21042
imp 21043 89
all 21044
imp 21045 89
imp 21046 89
imp 21041 21047
imp 21048 89
imp 21049 89
imp 1289 21050
imp 21051 89
imp 21052 89
imp 748 21053
imp 21054 89
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
all 21059
imp 21060 89
= 5465 13503
imp 21062 89
all 21063
imp 21064 89
+ 13508 1197
= 17 21066
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
imp 21065 21071
imp 21072 89
imp 21073 89
imp 13501 21074
imp 21075 89
imp 21076 89
imp 748 21077
imp 21078 89
imp 21079 89
all 21080
imp 21081 89
imp 21082 89
all 21083
imp 21084 89
= 680 13503
imp 21086 89
all 21087
imp 21088 89
+ 13508 112
= 17 21090
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
imp 21089 21095
imp 21096 89
imp 21097 89
imp 13501 21098
imp 21099 89
imp 21100 89
imp 748 21101
imp 21102 89
imp 21103 89
all 21104
imp 21105 89
imp 21106 89
all 21107
imp 21108 89
imp 21109 10795
imp 21085 21110
= 680 9432
imp 21112 89
all 21113
imp 21114 89
+ 9437 112
= 17 21116
imp 21117 89
all 21118
imp 21119 89
imp 21120 89
imp 21115 21121
imp 21122 89
imp 21123 89
imp 9430 21124
imp 21125 89
imp 21126 89
imp 748 21127
imp 21128 89
imp 21129 89
all 21130
imp 21131 89
imp 21132 89
all 21133
imp 21134 89
imp 21135 104
imp 13621 21136
all 21137
spec 1979 1197 3106
spec 21138 527 21139
spec 21111 17 21140
mp 21061 21141 3106
mp 1318 21142 3106
subst 10737 527 17 21143 11695
* 19725 794
= 21145 112
= 1 527
= 9400 1330
imp 21148 89
all 21149
imp 21150 89
+ 1335 705
= 17 21152
imp 21153 89
all 21154
imp 21155 89
imp 21156 89
imp 21151 21157
imp 21158 89
imp 21159 89
imp 1326 21160
imp 21161 89
imp 21162 89
imp 748 21163
imp 21164 89
imp 21165 89
all 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
= 680 1293
imp 21172 89
all 21173
imp 21174 89
+ 1298 112
= 17 21176
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
imp 21175 21181
imp 21182 89
imp 21183 89
imp 1289 21184
imp 21185 89
imp 21186 89
imp 748 21187
imp 21188 89
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
= 527 1
imp 21195 21196
imp 21061 21197
imp 21109 104
imp 13528 21199
all 21200
spec 1979 794 3106
spec 21201 379 21202
spec 21198 5 21203
mp 21171 21204 3106
mp 1355 21205 3106
refl 379
law 21207
subst 21147 379 5 21206 21208
* 70 794
= 21210 112
= 1 379
= 1268 2051
imp 21213 89
all 21214
imp 21215 89
+ 2056 534
= 17 21217
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
imp 21216 21222
imp 21223 89
imp 21224 89
imp 2048 21225
imp 21226 89
imp 21227 89
imp 748 21228
imp 21229 89
imp 21230 89
all 21231
imp 21232 89
imp 21233 89
all 21234
imp 21235 89
= 9400 2016
imp 21237 89
all 21238
imp 21239 89
+ 2021 705
= 17 21241
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
imp 21240 21246
imp 21247 89
imp 21248 89
imp 2013 21249
imp 21250 89
imp 21251 89
imp 748 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
= 379 1
imp 18420 21261
imp 21260 21262
= 680 1330
imp 21264 89
all 21265
imp 21266 89
+ 1335 112
= 17 21268
imp 21269 89
all 21270
imp 21271 89
imp 21272 89
imp 21267 21273
imp 21274 89
imp 21275 89
imp 1326 21276
imp 21277 89
imp 21278 89
imp 748 21279
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
imp 21287 104
imp 1355 21288
all 21289
spec 1979 534 3106
spec 21290 127 21291
spec 21263 1 21292
mp 21236 21293 3106
imp 526 772
all 21295
all 21296
* 298 5
s 21298
= 577 21299
imp 21300 89
all 21301
imp 21302 89
* 1 21299
+ 21304 127
= 17 21305
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
imp 21303 21310
imp 21311 89
imp 21312 89
imp 21297 21313
imp 21314 89
imp 21315 89
imp 748 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
all 21322
imp 21323 89
+ 794 534
= 1280 21325
= 11823 9654
= 127 705
imp 21327 21328
= 11872 13
= 379 5
imp 21330 21331
all 21332
spec 46 112 3106
spec 21333 534 21334
spec 21329 794 21335
+ 1197 127
= 21337 1
+ 1197 705
= 1 21339
refl 21325
law 21341
subst 21340 21325 1197 3106 21342
subst 21338 1197 21325 21343 3106
mp 21326 21336 21344
subst 21324 112 534 21345 3106
mp 16483 21294 21346
refl 127
law 21348
subst 21212 127 1 21347 21349
subst 21211 1 127 21350 3106
subst 21146 5 379 21209 21351
subst 21037 17 527 21144 21352
intro 21353
mp 1357 3106 3106
intro 21355
intro 21356
mp 1359 3106 21357
intro 21358
dne 21359
mp 1357 21354 21360
intro 21361
mp 1265 3106 3106
intro 21363
intro 21364
mp 1359 3106 21365
intro 21366
dne 21367
mp 1265 21362 21368
intro 21369
mp 1360 3106 3106
intro 21371
intro 21372
mp 1362 3106 21373
intro 21374
dne 21375
mp 1360 21370 21376
intro 21377
mp 1355 3106 3106
intro 21379
intro 21380
mp 1362 3106 21381
intro 21382
dne 21383
mp 1355 21378 21384
intro 21385
mp 1363 3106 3106
intro 21387
intro 21388
mp 1365 3106 21389
intro 21390
dne 21391
mp 1363 21386 21392
intro 21393
mp 1318 3106 3106
intro 21395
intro 21396
mp 1365 3106 21397
intro 21398
dne 21399
mp 1318 21394 21400
intro 21401
mp 1366 3106 3106
intro 21403
intro 21404
mp 1368 3106 21405
intro 21406
dne 21407
mp 1366 21402 21408
intro 21409
mp 1281 3106 3106
intro 21411
intro 21412
mp 1368 3106 21413
intro 21414
dne 21415
mp 1281 21410 21416
intro 21417
mp 1369 21418 3106
mp 21035 3106 21419
intro 21420
gen 21421
mp 1371 3106 21422
intro 21423
dne 21424
mp 21033 3106 21425
intro 21426
gen 21427
mp 1374 3106 21428
intro 21429
dne 21430
mp 21030 3106 21431
intro 21432
gen 21433
mp 1377 3106 21434
intro 21435
dne 21436
mp 21029 3106 21437
intro 21438
gen 21439
mp 1380 21028 21440
intro 21441
dne 21442
intro 21443
intro 21444
intro 21445
intro 21446
intro 21447
gen 21448
gen 21449
gen 21450
gen 21451
gen 21452
gen 21453
gen 21454
mp 1992 21018 21455
intro 21456
imp 17448 1823
imp 21458 89
imp 21459 89
imp 748 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
imp 17459 104
imp 21468 21469
all 21470
all 21471
imp 1979 21472
all 21473
imp 1922 104
imp 1463 21475
all 21476
all 21477
ind 1979
spec 1923 5 3106
mp 1463 21480 3106
subst 8730 51 1 17436 21481
intro 21482
intro 21483
gen 21484
gen 21485
mp 21478 21479 21486
= 17 303
imp 21488 89
imp 1265 21489
imp 21490 89
imp 21491 89
all 21492
= 169 1074
imp 21494 89
all 21495
imp 21496 89
imp 21497 772
all 21498
all 21499
imp 21500 1738
imp 21501 89
imp 21502 89
imp 748 21503
imp 21504 89
imp 21505 89
all 21506
imp 21507 89
imp 21508 89
all 21509
imp 21510 89
= 5 586
imp 21512 89
imp 16512 21513
imp 21514 89
imp 21515 89
all 21516
imp 21517 89
imp 21511 21518
spec 1963 17 3106
spec 21519 5 21520
mp 21468 21521 3106
= 17 586
imp 21523 89
imp 16512 21524
imp 21525 89
imp 21526 89
all 21527
imp 21500 4601
imp 21529 89
imp 21530 89
imp 748 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
all 21537
imp 21538 89
= 169 1169
imp 21540 89
all 21541
imp 21542 89
imp 21543 772
all 21544
all 21545
imp 21546 5209
imp 21547 89
imp 21548 89
imp 748 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
all 21555
imp 21556 89
= 5 17614
imp 21558 89
imp 16433 21559
imp 21560 89
imp 21561 89
all 21562
imp 21563 89
imp 21557 21564
spec 1963 112 3106
spec 21565 5 21566
mp 21539 21567 3106
= 18536 1
mp 21523 3106 3106
intro 21570
intro 21571
mp 21525 3106 21572
intro 21573
dne 21574
subst 3348 17 586 21575 3664
= 18536 17614
imp 16433 8730
imp 1522 21578
imp 16853 104
imp 2357 21580
all 21581
spec 21582 5 3106
spec 21579 1 21583
= 112 583
imp 21585 89
imp 1546 21586
mp 1546 3106 3106
intro 21588
intro 21589
mp 21587 3106 21590
intro 21591
dne 21592
mp 1546 21584 21593
mp 16512 3106 3106
intro 21595
intro 21596
mp 21525 3106 21597
intro 21598
dne 21599
mp 16512 21594 21600
refl 583
law 21602
subst 21577 5 1 21601 21603
subst 21569 586 17 21576 21604
mp 21585 3106 3106
intro 21606
intro 21607
mp 21587 3106 21608
intro 21609
dne 21610
subst 13271 583 17 21605 21611
mp 15018 3106 21612
intro 21613
gen 21614
mp 21528 21568 21615
intro 21616
dne 21617
mp 37 3106 21618
intro 21619
gen 21620
mp 21493 21522 21621
intro 21622
dne 21623
intro 21624
intro 21625
gen 21626
gen 21627
intro 21628
gen 21629
mp 21474 21487 21630
mp 1980 21457 21631
intro 21632
imp 21493 89
= 112 586
imp 21635 89
imp 16512 21636
imp 21637 89
imp 21638 89
all 21639
imp 21640 89
s 18536
= 7 21642
imp 21643 89
all 21644
imp 21645 89
* 1 21642
+ 21647 5
= 112 21648
imp 21649 89
all 21650
imp 21651 89
imp 21652 89
imp 21646 21653
imp 21654 89
imp 21655 89
all 21656
= 379 333
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
imp 322 21662
imp 21663 89
imp 21664 89
all 21665
imp 21666 89
all 21667
spec 350 5 3106
spec 21668 1 21669
spec 348 112 21670
= 127 17614
imp 21672 89
imp 16433 21673
imp 21674 89
imp 21675 89
all 21676
imp 21677 89
spec 21676 1 3106
= 127 741
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
imp 739 21684
imp 21685 89
= 527 764
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
imp 762 21691
imp 21692 89
imp 5433 21693
imp 1235 21694
all 21695
all 21696
= 169 1240
imp 21698 89
all 21699
imp 21700 89
+ 1245 17
= 127 21702
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
imp 21701 21707
imp 21708 89
imp 21709 89
imp 21697 21710
imp 21711 89
imp 21712 89
imp 21686 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
spec 16510 17 3106
= 733 3498
imp 21720 89
all 21721
imp 21722 89
+ 3503 51
= 112 21724
imp 21725 89
all 21726
imp 21727 89
imp 21728 89
imp 21723 21729
imp 21730 89
* 756 127
s 21732
= 755 21733
imp 21734 89
all 21735
imp 21736 89
* 1 21733
+ 21738 753
= 379 21739
imp 21740 89
all 21741
imp 21742 89
imp 21743 89
imp 21737 21744
imp 21745 89
imp 818 21746
imp 1939 21747
all 21748
all 21749
imp 21750 21656
imp 21751 89
imp 21752 89
imp 21731 21753
imp 21754 89
spec 21716 5 3106
mp 21731 3106 3106
= 7 399
imp 21758 89
all 21759
imp 21760 89
* 1 399
+ 21762 5
= 527 21763
imp 21764 89
all 21765
imp 21766 89
imp 21767 89
imp 21761 21768
imp 21769 89
+ 21299 1
* 917 379
s 21772
= 21771 21773
imp 21774 89
all 21775
imp 21776 89
* 1 21773
+ 21778 21298
= 527 21779
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
imp 21777 21784
imp 21785 89
imp 21770 21786
imp 14833 21787
* 756 527
s 21789
= 755 21790
imp 21791 89
all 21792
imp 21793 89
* 1 21790
+ 21795 753
= 534 21796
imp 21797 89
all 21798
imp 21799 89
imp 21800 89
imp 21794 21801
imp 21802 89
imp 543 21803
imp 21543 21804
all 21805
spec 21806 5 3106
spec 21788 1 21807
= 9392 1000
imp 21809 89
all 21810
imp 21811 89
= 680 5
imp 21813 89
all 21814
imp 21815 89
imp 9409 21816
imp 14801 21817
imp 108 15026
imp 2607 21819
all 21820
spec 125 6 3106
spec 21821 527 21822
spec 21818 844 21823
mp 1939 21824 3106
spec 102 527 3106
mp 21812 21825 21826
mp 17445 21808 21827
mp 818 21828 3106
intro 21829
intro 21830
gen 21831
gen 21832
mp 21750 3106 21833
mp 21655 21834 3106
intro 21835
mp 21752 21757 21836
intro 21837
mp 21755 21756 21838
intro 21839
mp 21718 21719 21840
intro 21841
mp 16512 3106 21842
+ 1045 1
* 1087 17
s 21845
= 21844 21846
imp 21847 89
all 21848
imp 21849 89
* 1 21846
+ 21851 1044
= 112 21852
imp 21853 89
all 21854
imp 21855 89
imp 21856 89
imp 21850 21857
imp 21858 89
= 577 21846
imp 21860 89
all 21861
imp 21862 89
+ 21851 127
= 112 21864
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
imp 21863 21869
imp 21870 89
* 1722 112
s 21872
= 1168 21873
imp 21874 89
all 21875
imp 21876 89
* 1 21873
+ 21878 379
= 127 21879
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
imp 21877 21884
imp 21885 89
= 7 21873
imp 21887 89
all 21888
imp 21889 89
+ 21878 5
= 127 21891
imp 21892 89
all 21893
imp 21894 89
imp 21895 89
imp 21890 21896
imp 21897 89
imp 21898 13271
imp 21886 21899
* 1639 127
s 21901
= 169 21902
imp 21903 89
all 21904
imp 21905 89
* 1 21902
+ 21907 17
= 379 21908
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
imp 21906 21913
imp 21914 89
= 7 21902
imp 21916 89
all 21917
imp 21918 89
+ 21907 5
= 379 21920
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 21919 21925
imp 21926 89
imp 21927 104
imp 21915 21928
all 21929
= 169 399
imp 21931 89
all 21932
imp 21933 89
+ 21762 17
= 527 21935
imp 21936 89
all 21937
imp 21938 89
imp 21939 89
imp 21934 21940
imp 21941 89
imp 21770 104
imp 21942 21943
all 21944
all 21945
= 534 477
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
imp 475 21951
imp 21952 89
= 534 632
imp 21954 89
all 21955
imp 21956 89
imp 21957 89
imp 631 21958
imp 21959 89
imp 21960 104
imp 21953 21961
all 21962
all 21963
all 21964
spec 645 17 3106
spec 21965 5 21966
spec 21946 576 21967
spec 21930 112 21968
spec 21900 586 21969
mp 21871 21970 3106
= 1168 578
imp 21972 89
all 21973
imp 21974 89
= 4724 844
imp 21976 89
all 21977
imp 21978 89
s 18539
= 7 21980
imp 21981 89
all 21982
imp 21983 89
* 1 21980
+ 21985 5
= 127 21986
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
imp 21984 21991
imp 21992 89
+ 1240 1
= 21994 21873
imp 21995 89
all 21996
imp 21997 89
+ 21878 1239
= 127 21999
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
imp 21998 22004
imp 22005 89
imp 21993 22006
imp 21979 22007
imp 17445 21747
all 22009
spec 22010 127 3106
spec 22008 1 22011
spec 92 576 3106
mp 21975 22012 22013
mp 21655 22014 3106
mp 21859 21971 22015
mp 21635 21843 22016
intro 22017
mp 21638 21679 22018
intro 22019
mp 21678 3106 22020
intro 22021
gen 22022
mp 21657 21671 22023
intro 22024
dne 22025
intro 22026
mp 1020 3106 3106
intro 22028
intro 22029
mp 1925 3106 22030
intro 22031
dne 22032
mp 1020 22027 22033
intro 22034
mp 851 3106 3106
intro 22036
intro 22037
mp 1925 3106 22038
intro 22039
dne 22040
mp 851 22035 22041
intro 22042
mp 1926 3106 3106
intro 22044
intro 22045
mp 1928 3106 22046
intro 22047
dne 22048
mp 1926 22043 22049
intro 22050
mp 748 3106 3106
intro 22052
intro 22053
mp 1928 3106 22054
intro 22055
dne 22056
mp 748 22051 22057
intro 22058
mp 1929 22059 3106
mp 21641 3106 22060
intro 22061
gen 22062
mp 1931 3106 22063
intro 22064
dne 22065
mp 21634 3106 22066
intro 22067
gen 22068
mp 1934 3106 22069
intro 22070
dne 22071
intro 22072
gen 22073
gen 22074
mp 1964 21633 22075
intro 22076
= 5 51
= 17 51
= 577 3498
imp 22080 89
all 22081
imp 22082 89
+ 3503 127
= 112 22084
imp 22085 89
all 22086
imp 22087 89
imp 22088 89
imp 22083 22089
imp 22090 89
imp 12832 3376
imp 22091 22092
= 169 3558
imp 22094 89
all 22095
imp 22096 89
+ 3563 17
= 127 22098
imp 22099 89
all 22100
imp 22101 89
imp 22102 89
imp 22097 22103
imp 22104 89
= 7 3558
imp 22106 89
all 22107
imp 22108 89
+ 3563 5
= 127 22110
imp 22111 89
all 22112
imp 22113 89
imp 22114 89
imp 22109 22115
imp 22116 89
imp 22117 104
imp 22105 22118
all 22119
spec 643 0 3429
spec 22120 17 22121
spec 22093 51 22122
mp 1591 22123 3106
mp 748 22124 3106
intro 22125
mp 1591 3106 3106
intro 22127
intro 22128
mp 1912 3106 22129
intro 22130
dne 22131
mp 1591 22126 22132
intro 22133
mp 775 3106 3106
intro 22135
intro 22136
mp 1912 3106 22137
intro 22138
dne 22139
mp 775 22134 22140
intro 22141
mp 1913 3106 3106
intro 22143
intro 22144
mp 1915 3106 22145
intro 22146
dne 22147
mp 1913 22142 22148
intro 22149
mp 1915 3106 22054
intro 22151
dne 22152
mp 748 22150 22153
intro 22154
mp 1916 22155 3106
mp 22079 3106 22156
intro 22157
gen 22158
mp 1918 3106 22159
intro 22160
dne 22161
mp 22078 3106 22162
intro 22163
gen 22164
mp 1921 3106 22165
intro 22166
dne 22167
intro 22168
gen 22169
mp 1924 22077 22170
intro 22171
imp 204 89
spec 574 1 3106
spec 573 5 22174
mp 22173 22175 3106
mp 186 3106 22176
intro 22177
dne 22178
intro 22179
gen 22180
gen 22181
mp 1911 22172 22182
intro 22183
imp 1686 1254
imp 22185 89
imp 22186 89
imp 916 22187
imp 22188 89
imp 22189 89
imp 901 22190
imp 22191 89
imp 22192 89
all 22193
imp 22194 89
imp 22195 89
all 22196
imp 22197 89
= 1086 2969
imp 22199 89
all 22200
imp 22201 89
+ 2974 1084
= 17 22203
imp 22204 89
all 22205
imp 22206 89
imp 22207 89
imp 22202 22208
imp 22209 89
imp 22210 89
imp 4969 22211
imp 22212 89
imp 22213 89
imp 916 22214
imp 22215 89
imp 22216 89
imp 901 22217
imp 22218 89
imp 22219 89
all 22220
imp 22221 89
imp 22222 89
all 22223
imp 22224 89
imp 22225 89
imp 22198 22226
imp 22227 89
imp 22228 89
all 22229
= 918 1197
imp 22231 89
all 22232
imp 22233 89
imp 22234 957
all 22235
all 22236
all 22237
imp 22238 16501
imp 22239 89
imp 22240 89
imp 916 22241
imp 22242 89
imp 22243 89
imp 901 22244
imp 22245 89
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
all 22250
imp 22251 89
= 1086 4661
imp 22253 89
all 22254
imp 22255 89
+ 4666 1084
= 17 22257
imp 22258 89
all 22259
imp 22260 89
imp 22261 89
imp 22256 22262
imp 22263 89
imp 22264 89
imp 5027 22265
imp 22266 89
imp 22267 89
imp 916 22268
imp 22269 89
imp 22270 89
imp 901 22271
imp 22272 89
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
all 22277
imp 22278 89
imp 22279 89
imp 22252 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
imp 1752 22285
spec 1126 17 3106
spec 22286 1 22287
mp 1864 22288 3106
s 2223
+ 22290 1
= 22291 2969
imp 22292 89
all 22293
imp 22294 89
+ 2974 2223
= 17 22296
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
imp 22295 22301
imp 22302 89
imp 22303 89
imp 4969 22304
imp 22305 89
imp 22306 89
imp 916 22307
imp 22308 89
imp 22309 89
imp 901 22310
imp 22311 89
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
+ 112 379
s 22319
+ 22320 1
= 22321 4661
imp 22322 89
all 22323
imp 22324 89
+ 4666 22319
= 17 22326
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
imp 22325 22331
imp 22332 89
imp 22333 89
imp 5027 22334
imp 22335 89
imp 22336 89
imp 916 22337
imp 22338 89
imp 22339 89
imp 901 22340
imp 22341 89
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
all 22346
imp 22347 89
imp 1686 16164
imp 22349 89
imp 22350 89
imp 916 22351
imp 22352 89
imp 22353 89
imp 901 22354
imp 22355 89
imp 22356 89
all 22357
imp 22358 89
imp 22359 89
all 22360
imp 22361 89
imp 22238 1535
imp 22363 89
imp 22364 89
imp 916 22365
imp 22366 89
imp 22367 89
imp 901 22368
imp 22369 89
imp 22370 89
all 22371
imp 22372 89
imp 22373 89
all 22374
imp 22375 89
imp 22252 104
imp 22376 22377
= 918 1160
imp 22379 89
all 22380
imp 22381 89
imp 22382 957
all 22383
all 22384
all 22385
imp 22386 1220
imp 22387 89
imp 22388 89
imp 916 22389
imp 22390 89
imp 22391 89
imp 901 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
all 22398
imp 22399 89
imp 22386 16422
imp 22401 89
imp 22402 89
imp 916 22403
imp 22404 89
imp 22405 89
imp 901 22406
imp 22407 89
imp 22408 89
all 22409
imp 22410 89
imp 22411 89
all 22412
imp 22413 89
imp 22414 104
imp 22400 22415
all 22416
spec 1799 112 3106
spec 22417 1 22418
spec 22378 17 22419
mp 22198 3106 3106
intro 22421
intro 22422
mp 22227 3106 22423
intro 22424
dne 22425
mp 22198 22420 22426
mp 22362 22427 3106
mp 22225 3106 3106
intro 22429
intro 22430
mp 22227 3106 22431
intro 22432
dne 22433
subst 22348 1 17 22428 22434
mp 22318 3106 22435
intro 22436
gen 22437
mp 22230 22289 22438
intro 22439
dne 22440
intro 22441
intro 22442
gen 22443
gen 22444
gen 22445
mp 1907 22184 22446
intro 22447
spec 1871 1 3106
mp 1799 3106 3106
intro 22450
intro 22451
mp 1870 22449 22452
intro 22453
dne 22454
gen 22455
mp 1873 22448 22456
intro 22457
= 577 1090
imp 22459 89
all 22460
imp 22461 89
+ 1095 127
= 17 22463
imp 22464 89
all 22465
imp 22466 89
imp 22467 89
imp 22462 22468
imp 22469 89
imp 22470 89
imp 1083 22471
imp 22472 89
imp 22473 89
imp 916 22474
imp 22475 89
imp 22476 89
imp 901 22477
imp 22478 89
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
all 22483
imp 22484 89
= 680 1090
imp 22486 89
all 22487
imp 22488 89
+ 1095 112
= 17 22490
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
imp 22489 22495
imp 22496 89
imp 22497 89
imp 1083 22498
imp 22499 89
imp 22500 89
imp 916 22501
imp 22502 89
imp 22503 89
imp 901 22504
imp 22505 89
imp 22506 89
all 22507
imp 22508 89
imp 22509 89
all 22510
imp 22511 89
imp 22512 104
imp 22485 22513
all 22514
all 22515
imp 22516 89
imp 1868 22517
imp 22518 89
imp 1871 22519
all 22520
imp 1606 104
imp 4257 22522
all 22523
all 22524
imp 1635 104
imp 3320 22526
all 22527
all 22528
imp 22529 89
imp 22525 22530
imp 22531 89
ind 1871
spec 1607 1 3106
mp 1606 22534 3106
subst 6786 1 0 22535 8054
spec 1607 5 3106
mp 4257 22537 3106
subst 8730 0 1 22536 22538
intro 22539
intro 22540
gen 22541
gen 22542
mp 22525 3106 22543
spec 1637 1 3106
mp 1635 22545 3106
subst 6786 1 51 22546 8054
spec 1637 5 3106
mp 3320 22548 3106
subst 8730 51 1 22547 22549
intro 22550
intro 22551
gen 22552
gen 22553
mp 22529 22544 22554
intro 22555
mp 22532 22533 22556
mp 1868 3106 3106
intro 22558
intro 22559
mp 1870 3106 22560
intro 22561
dne 22562
mp 1868 3106 22563
= 112 8
imp 22565 89
imp 5234 22566
imp 22567 89
imp 22568 89
imp 22376 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
imp 22574 89
all 22575
imp 5093 12407
imp 22577 89
imp 22578 89
imp 916 22579
imp 22580 89
imp 22581 89
imp 901 22582
imp 22583 89
imp 22584 89
all 22585
imp 22586 89
imp 22587 89
all 22588
imp 22589 89
imp 22590 1754
imp 22591 89
imp 22592 89
imp 22400 22593
imp 22594 89
imp 22595 89
all 22596
imp 22597 89
imp 22598 89
all 22599
imp 22600 89
imp 4983 22601
spec 1767 17 3106
spec 22602 5 22603
mp 22485 22604 3106
= 918 1327
imp 22606 89
all 22607
imp 22608 89
imp 22609 957
all 22610
all 22611
all 22612
imp 22613 2346
imp 22614 89
imp 22615 89
imp 916 22616
imp 22617 89
imp 22618 89
imp 901 22619
imp 22620 89
imp 22621 89
all 22622
imp 22623 89
imp 22624 89
all 22625
imp 22626 89
= 918 1328
imp 22628 89
all 22629
imp 22630 89
imp 22631 957
all 22632
all 22633
all 22634
imp 22635 12529
imp 22636 89
imp 22637 89
imp 916 22638
imp 22639 89
imp 22640 89
imp 901 22641
imp 22642 89
imp 22643 89
all 22644
imp 22645 89
imp 22646 89
all 22647
imp 22648 89
= 127 8
imp 22650 89
imp 22649 22651
imp 22652 89
imp 22653 89
imp 22627 22654
imp 22655 89
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
all 22660
= 1168 4661
imp 22662 89
all 22663
imp 22664 89
+ 4666 379
= 17 22666
imp 22667 89
all 22668
imp 22669 89
imp 22670 89
imp 22665 22671
imp 22672 89
imp 22673 89
imp 5027 22674
imp 22675 89
imp 22676 89
imp 916 22677
imp 22678 89
imp 22679 89
imp 901 22680
imp 22681 89
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
all 22686
imp 22687 89
= 918 1290
imp 22689 89
all 22690
imp 22691 89
imp 22692 957
all 22693
all 22694
all 22695
imp 22696 2065
imp 22697 89
imp 22698 89
imp 916 22699
imp 22700 89
imp 22701 89
imp 901 22702
imp 22703 89
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
all 22708
imp 22709 89
= 918 1291
imp 22711 89
all 22712
imp 22713 89
imp 22714 957
all 22715
all 22716
all 22717
imp 22718 12660
imp 22719 89
imp 22720 89
imp 916 22721
imp 22722 89
imp 22723 89
imp 901 22724
imp 22725 89
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
all 22730
imp 22731 89
imp 22732 1754
imp 22733 89
imp 22734 89
imp 22710 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
imp 5155 22743
spec 1767 127 3106
spec 22744 17 22745
mp 22688 22746 3106
= 1497 1
subst 21212 127 8 3106 21349
= 10698 18
= 4724 1171
imp 22751 89
all 22752
imp 22753 89
+ 1176 527
= 17 22755
imp 22756 89
all 22757
imp 22758 89
imp 22759 89
imp 22754 22760
imp 22761 89
imp 22762 89
imp 22613 22763
imp 22764 89
imp 22765 89
imp 916 22766
imp 22767 89
imp 22768 89
imp 901 22769
imp 22770 89
imp 22771 89
all 22772
imp 22773 89
imp 22774 89
all 22775
imp 22776 89
imp 22696 21225
imp 22778 89
imp 22779 89
imp 916 22780
imp 22781 89
imp 22782 89
imp 901 22783
imp 22784 89
imp 22785 89
all 22786
imp 22787 89
imp 22788 89
all 22789
imp 22790 89
imp 22696 16472
imp 22792 89
imp 22793 89
imp 916 22794
imp 22795 89
imp 22796 89
imp 901 22797
imp 22798 89
imp 22799 89
all 22800
imp 22801 89
imp 22802 89
all 22803
imp 22804 89
imp 22805 13271
imp 22791 22806
= 918 1319
imp 22808 89
all 22809
imp 22810 89
imp 22811 957
all 22812
all 22813
all 22814
imp 22815 11457
imp 22816 89
imp 22817 89
imp 916 22818
imp 22819 89
imp 22820 89
imp 901 22821
imp 22822 89
imp 22823 89
all 22824
imp 22825 89
imp 22826 89
all 22827
imp 22828 89
imp 22815 18409
imp 22830 89
imp 22831 89
imp 916 22832
imp 22833 89
imp 22834 89
imp 901 22835
imp 22836 89
imp 22837 89
all 22838
imp 22839 89
imp 22840 89
all 22841
imp 22842 89
imp 22843 104
imp 22829 22844
all 22845
all 22846
= 918 2722
imp 22848 89
all 22849
imp 22850 89
imp 22851 957
all 22852
all 22853
all 22854
imp 22855 11516
imp 22856 89
imp 22857 89
imp 916 22858
imp 22859 89
imp 22860 89
imp 901 22861
imp 22862 89
imp 22863 89
all 22864
imp 22865 89
imp 22866 89
all 22867
imp 22868 89
imp 22855 12697
imp 22870 89
imp 22871 89
imp 916 22872
imp 22873 89
imp 22874 89
imp 901 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
imp 22880 89
all 22881
imp 22882 89
imp 22883 104
imp 22869 22884
all 22885
all 22886
imp 22887 89
imp 22847 22888
mp 22847 3106 3106
intro 22890
intro 22891
mp 22889 3106 22892
intro 22893
dne 22894
spec 22846 112 22895
spec 22807 5 22896
mp 22777 22897 3106
mp 22627 22898 3106
subst 11699 112 5 22899 11813
= 25 18
imp 22635 4859
imp 22902 89
imp 22903 89
imp 916 22904
imp 22905 89
imp 22906 89
imp 901 22907
imp 22908 89
imp 22909 89
all 22910
imp 22911 89
imp 22912 89
all 22913
imp 22914 89
= 4724 2127
imp 22916 89
all 22917
imp 22918 89
+ 2132 527
= 17 22920
imp 22921 89
all 22922
imp 22923 89
imp 22924 89
imp 22919 22925
imp 22926 89
imp 22927 89
imp 22718 22928
imp 22929 89
imp 22930 89
imp 916 22931
imp 22932 89
imp 22933 89
imp 901 22934
imp 22935 89
imp 22936 89
all 22937
imp 22938 89
imp 22939 89
all 22940
imp 22941 89
imp 22732 3376
imp 22942 22943
mp 22887 3106 3106
intro 22945
intro 22946
mp 22889 3106 22947
intro 22948
dne 22949
spec 22886 17 22950
spec 22944 1 22951
mp 22915 22952 3106
mp 22649 22953 3106
subst 3348 17 1 22954 3664
subst 22901 1 17 22955 15965
subst 22750 5 112 22900 22956
subst 22748 8 127 22749 22957
subst 21196 5292 127 22958 3106
intro 22959
mp 22650 3106 3106
intro 22961
intro 22962
mp 22652 3106 22963
intro 22964
dne 22965
mp 22650 22960 22966
intro 22967
mp 22649 3106 3106
intro 22969
intro 22970
mp 22652 3106 22971
intro 22972
dne 22973
mp 22649 22968 22974
intro 22975
mp 22653 3106 3106
intro 22977
intro 22978
mp 22655 3106 22979
intro 22980
dne 22981
mp 22653 22976 22982
intro 22983
mp 22627 3106 3106
intro 22985
intro 22986
mp 22655 3106 22987
intro 22988
dne 22989
mp 22627 22984 22990
intro 22991
mp 22656 22992 3106
mp 16441 3106 22993
intro 22994
gen 22995
mp 22658 3106 22996
intro 22997
dne 22998
mp 16437 3106 22999
intro 23000
gen 23001
mp 22661 22747 23002
intro 23003
dne 23004
intro 23005
mp 22565 3106 3106
intro 23007
intro 23008
mp 22567 3106 23009
intro 23010
dne 23011
mp 22565 23006 23012
intro 23013
mp 5234 3106 3106
intro 23015
intro 23016
mp 22567 3106 23017
intro 23018
dne 23019
mp 5234 23014 23020
intro 23021
mp 22568 3106 3106
intro 23023
intro 23024
mp 22570 3106 23025
intro 23026
dne 23027
mp 22568 23022 23028
intro 23029
mp 22376 3106 3106
intro 23031
intro 23032
mp 22570 3106 23033
intro 23034
dne 23035
mp 22376 23030 23036
intro 23037
mp 22571 23038 3106
mp 15018 3106 23039
intro 23040
gen 23041
mp 22573 3106 23042
intro 23043
dne 23044
mp 37 3106 23045
intro 23046
gen 23047
mp 22576 22605 23048
intro 23049
dne 23050
intro 23051
intro 23052
gen 23053
gen 23054
mp 22516 22564 23055
intro 23056
intro 23057
gen 23058
mp 22521 22557 23059
mp 1872 22458 23060
intro 23061
imp 22576 89
imp 22590 22651
imp 23064 89
imp 23065 89
imp 22400 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
= 379 8
imp 23075 89
imp 22649 23076
imp 23077 89
imp 23078 89
imp 22627 23079
imp 23080 89
imp 23081 89
all 23082
imp 23083 89
imp 23084 89
all 23085
imp 23086 89
imp 21898 89
all 23088
spec 5426 576 5439
= 527 8
imp 23091 89
imp 22732 23092
imp 23093 89
imp 23094 89
imp 22710 23095
imp 23096 89
imp 23097 89
all 23098
imp 23099 89
imp 23100 89
all 23101
imp 23102 89
imp 22613 1185
imp 23104 89
imp 23105 89
imp 916 23106
imp 23107 89
imp 23108 89
imp 901 23109
imp 23110 89
imp 23111 89
all 23112
imp 23113 89
imp 23114 89
all 23115
imp 23116 89
= 379 25
imp 23118 89
imp 22649 23119
imp 23120 89
imp 23121 89
imp 23117 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
spec 23101 5 3106
spec 23125 1 3106
= 379 894
imp 23130 89
all 23131
imp 23132 89
imp 23133 89
imp 893 23134
imp 23135 89
= 379 909
imp 23137 89
all 23138
imp 23139 89
imp 23140 89
imp 907 23141
imp 23142 89
= 705 930
imp 23144 89
all 23145
imp 23146 89
imp 23147 89
imp 928 23148
imp 23149 89
= 705 948
imp 23151 89
all 23152
imp 23153 89
imp 23154 89
imp 946 23155
imp 23156 89
imp 23150 23157
imp 6257 23158
imp 22234 23159
all 23160
all 23161
all 23162
= 379 16493
imp 23164 89
all 23165
imp 23166 89
imp 23167 89
imp 16492 23168
imp 23169 89
imp 23170 89
imp 23163 23171
imp 23172 89
imp 23173 89
imp 23143 23174
imp 23175 89
imp 23176 89
imp 23136 23177
imp 23178 89
imp 23179 89
all 23180
imp 23181 89
spec 22398 112 3106
= 733 3380
imp 23184 89
all 23185
imp 23186 89
+ 3385 51
= 127 23188
imp 23189 89
all 23190
imp 23191 89
imp 23192 89
imp 23187 23193
imp 23194 89
* 917 527
s 23196
= 7 23197
imp 23198 89
all 23199
imp 23200 89
* 1 23197
+ 23202 5
= 534 23203
imp 23204 89
all 23205
imp 23206 89
imp 23207 89
imp 23201 23208
imp 23209 89
* 940 527
s 23211
= 939 23212
imp 23213 89
all 23214
imp 23215 89
* 1 23212
+ 23217 18
= 534 23218
imp 23219 89
all 23220
imp 23221 89
imp 23222 89
imp 23216 23223
imp 23224 89
imp 23210 23225
imp 6234 23226
imp 1682 23227
all 23228
all 23229
all 23230
= 169 21980
imp 23232 89
all 23233
imp 23234 89
+ 21985 17
= 127 23236
imp 23237 89
all 23238
imp 23239 89
imp 23240 89
imp 23235 23241
imp 23242 89
imp 23243 89
imp 23231 23244
imp 23245 89
imp 23246 89
imp 23195 23247
imp 23248 89
imp 23249 89
imp 3571 23250
imp 23251 89
spec 23180 17 3106
mp 3571 3106 3106
mp 23195 3106 3106
= 2510 2125
imp 23256 89
all 23257
imp 23258 89
= 7 6693
imp 23260 89
all 23261
imp 23262 89
+ 6698 5
= 705 23264
imp 23265 89
all 23266
imp 23267 89
imp 23268 89
imp 23263 23269
imp 23270 89
* 1648 534
s 23272
= 2636 23273
imp 23274 89
all 23275
imp 23276 89
* 1 23273
+ 23278 135
= 705 23279
imp 23280 89
all 23281
imp 23282 89
imp 23283 89
imp 23277 23284
imp 23285 89
imp 23271 23286
imp 6691 23287
imp 23259 23288
= 2181 2195
imp 23290 89
all 23291
imp 23292 89
* 578 705
s 23294
= 169 23295
imp 23296 89
all 23297
imp 23298 89
* 1 23295
+ 23300 17
= 794 23301
imp 23302 89
all 23303
imp 23304 89
imp 23305 89
imp 23299 23306
imp 23307 89
* 1087 705
s 23309
= 7 23310
imp 23311 89
all 23312
imp 23313 89
* 1 23310
+ 23315 5
= 794 23316
imp 23317 89
all 23318
imp 23319 89
imp 23320 89
imp 23314 23321
imp 23322 89
* 1088 705
s 23324
= 939 23325
imp 23326 89
all 23327
imp 23328 89
* 1 23325
+ 23330 18
= 794 23331
imp 23332 89
all 23333
imp 23334 89
imp 23335 89
imp 23329 23336
imp 23337 89
imp 23323 23338
imp 23308 23339
imp 23293 23340
all 23341
= 918 4752
imp 23343 89
all 23344
imp 23345 89
* 298 794
s 23347
= 169 23348
imp 23349 89
all 23350
imp 23351 89
* 1 23348
+ 23353 17
= 1197 23354
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
imp 23352 23359
imp 23360 89
* 917 794
s 23362
= 7 23363
imp 23364 89
all 23365
imp 23366 89
* 1 23363
+ 23368 5
= 1197 23369
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
imp 23367 23374
imp 23375 89
* 940 794
s 23377
= 939 23378
imp 23379 89
all 23380
imp 23381 89
* 1 23378
+ 23383 18
= 1197 23384
imp 23385 89
all 23386
imp 23387 89
imp 23388 89
imp 23382 23389
imp 23390 89
imp 23376 23391
imp 23361 23392
imp 23346 23393
all 23394
all 23395
spec 23396 17 3106
spec 23342 5 23397
spec 23289 1 23398
= 13591 2458
imp 23400 89
all 23401
imp 23402 89
= 2510 1197
imp 23404 89
all 23405
imp 23406 89
= 10180 5
imp 23408 89
all 23409
imp 23410 89
= 2510 5
imp 23412 89
all 23413
imp 23414 89
imp 23411 23415
imp 23407 23416
= 2181 17
imp 23418 89
all 23419
imp 23420 89
imp 108 16057
imp 23421 23422
all 23423
spec 125 756 3106
spec 23424 705 23425
spec 23417 1075 23426
mp 1682 23427 3106
= 6145 2458
imp 23429 89
all 23430
imp 23431 89
= 13591 1169
imp 23433 89
all 23434
imp 23435 89
= 5465 5
imp 23437 89
all 23438
imp 23439 89
imp 23440 23411
imp 11781 23441
= 5443 17
imp 23443 89
all 23444
imp 23445 89
imp 108 10188
imp 23446 23447
all 23448
spec 125 705 3106
spec 23449 1074 23450
spec 23442 1075 23451
spec 102 705 3106
mp 23436 23452 23453
= 6145 1169
imp 23455 89
all 23456
imp 23457 89
imp 23440 23440
imp 8478 23459
imp 108 10579
imp 9587 23461
all 23462
spec 125 1074 3106
spec 23463 1074 23464
spec 23460 1075 23465
spec 92 1074 3106
mp 23458 23466 23467
spec 102 1074 3106
mp 23432 23468 23469
mp 23432 23454 23470
mp 23403 23428 23471
mp 4965 23399 23472
mp 6234 23473 3106
mp 23210 23474 3106
intro 23475
intro 23476
intro 23477
gen 23478
gen 23479
gen 23480
mp 23231 3106 23481
mp 23243 23482 3106
intro 23483
mp 23246 23255 23484
intro 23485
mp 23249 23254 23486
intro 23487
mp 23252 23253 23488
intro 23489
mp 23182 23183 23490
intro 23491
mp 22400 3106 23492
imp 5001 23159
all 23494
all 23495
all 23496
= 169 4625
imp 23498 89
all 23499
imp 23500 89
+ 4630 17
= 379 23502
imp 23503 89
all 23504
imp 23505 89
imp 23506 89
imp 23501 23507
imp 23508 89
imp 23509 89
imp 23497 23510
imp 23511 89
imp 23512 89
imp 23143 23513
imp 23514 89
imp 23515 89
imp 23136 23516
imp 23517 89
imp 23518 89
all 23519
imp 23520 89
spec 22588 112 3106
imp 1717 23227
all 23523
all 23524
all 23525
imp 23526 23088
imp 23527 89
imp 23528 89
imp 23195 23529
imp 23530 89
imp 23531 89
imp 3571 23532
imp 23533 89
spec 23519 17 3106
= 2510 2049
imp 23536 89
all 23537
imp 23538 89
imp 23440 23415
imp 23539 23540
spec 23424 1074 23425
spec 23541 1075 23542
mp 1717 23543 3106
mp 23432 23544 23469
mp 4965 23399 23545
mp 6234 23546 3106
mp 23210 23547 3106
intro 23548
intro 23549
intro 23550
gen 23551
gen 23552
gen 23553
mp 23526 3106 23554
mp 21898 23555 3106
intro 23556
mp 23528 23255 23557
intro 23558
mp 23531 23254 23559
intro 23560
mp 23534 23535 23561
intro 23562
mp 23521 23522 23563
intro 23564
mp 22590 3106 23565
* 2967 112
s 23567
= 939 23568
imp 23569 89
all 23570
imp 23571 89
* 1 23568
+ 23573 18
= 127 23574
imp 23575 89
all 23576
imp 23577 89
imp 23578 89
imp 23572 23579
imp 23580 89
= 1168 23568
imp 23582 89
all 23583
imp 23584 89
+ 23573 379
= 127 23586
imp 23587 89
all 23588
imp 23589 89
imp 23590 89
imp 23585 23591
imp 23592 89
* 3173 127
s 23594
= 4724 23595
imp 23596 89
all 23597
imp 23598 89
* 1 23595
+ 23600 527
= 379 23601
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
imp 23599 23606
imp 23607 89
= 7 23595
imp 23609 89
all 23610
imp 23611 89
+ 23600 5
= 379 23613
imp 23614 89
all 23615
imp 23616 89
imp 23617 89
imp 23612 23618
imp 23619 89
imp 23620 21261
imp 23608 23621
* 3133 379
s 23623
= 169 23624
imp 23625 89
all 23626
imp 23627 89
* 1 23624
+ 23629 17
= 527 23630
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
imp 23628 23635
imp 23636 89
= 7 23624
imp 23638 89
all 23639
imp 23640 89
+ 23629 5
= 527 23642
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
imp 23641 23647
imp 23648 89
imp 23649 104
imp 23637 23650
all 23651
spec 6250 1087 6271
spec 23652 127 23653
spec 23622 8 23654
mp 23593 23655 3106
= 14358 1722
imp 23657 89
all 23658
imp 23659 89
= 14673 1639
imp 23661 89
all 23662
imp 23663 89
* 1000 127
s 23665
= 680 23666
imp 23667 89
all 23668
imp 23669 89
* 1 23666
+ 23671 112
= 379 23672
imp 23673 89
all 23674
imp 23675 89
imp 23676 89
imp 23670 23677
imp 23678 89
= 2636 23595
imp 23680 89
all 23681
imp 23682 89
+ 23600 135
= 379 23684
imp 23685 89
all 23686
imp 23687 89
imp 23688 89
imp 23683 23689
imp 23690 89
imp 21927 23691
imp 23679 23692
imp 23664 23693
= 14824 1075
imp 23695 89
all 23696
imp 23697 89
* 1074 379
s 23699
= 169 23700
imp 23701 89
all 23702
imp 23703 89
* 1 23700
+ 23705 17
= 527 23706
imp 23707 89
all 23708
imp 23709 89
imp 23710 89
imp 23704 23711
imp 23712 89
* 1075 379
s 23714
= 7 23715
imp 23716 89
all 23717
imp 23718 89
* 1 23715
+ 23720 5
= 527 23721
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
imp 23719 23726
imp 23727 89
= 939 23624
imp 23729 89
all 23730
imp 23731 89
+ 23629 18
= 527 23733
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
imp 23732 23738
imp 23739 89
imp 23728 23740
imp 23713 23741
imp 23698 23742
all 23743
imp 4965 23227
all 23745
all 23746
spec 23747 379 3106
spec 23744 5 23748
spec 23694 1 23749
spec 92 1087 3106
mp 23660 23750 23751
mp 23243 23752 3106
mp 21898 23753 3106
mp 23581 23656 23754
mp 22650 23566 23755
intro 23756
mp 23065 23493 23757
intro 23758
mp 23068 23129 23759
intro 23760
mp 23127 23128 23761
intro 23762
mp 23103 3106 23763
intro 23764
gen 23765
mp 23089 23090 23766
intro 23767
dne 23768
mp 23087 3106 23769
intro 23770
gen 23771
mp 21657 21671 23772
intro 23773
dne 23774
intro 23775
mp 1663 3106 3106
intro 23777
intro 23778
mp 1665 3106 23779
intro 23780
dne 23781
mp 1663 23776 23782
intro 23783
mp 1647 3106 3106
intro 23785
intro 23786
mp 1665 3106 23787
intro 23788
dne 23789
mp 1647 23784 23790
intro 23791
mp 1666 3106 3106
intro 23793
intro 23794
mp 1668 3106 23795
intro 23796
dne 23797
mp 1666 23792 23798
intro 23799
mp 916 3106 3106
intro 23801
intro 23802
mp 1668 3106 23803
intro 23804
dne 23805
mp 916 23800 23806
intro 23807
mp 1669 3106 3106
intro 23809
intro 23810
mp 1671 3106 23811
intro 23812
dne 23813
mp 1669 23808 23814
intro 23815
mp 1671 3106 3694
intro 23817
dne 23818
mp 901 23816 23819
intro 23820
mp 1672 23821 3106
mp 23074 3106 23822
intro 23823
gen 23824
mp 1674 3106 23825
intro 23826
dne 23827
mp 23063 3106 23828
intro 23829
gen 23830
mp 1677 3106 23831
intro 23832
dne 23833
intro 23834
gen 23835
gen 23836
mp 1768 23062 23837
intro 23838
mp 916 3433 3106
intro 23840
mp 1622 3106 3670
intro 23842
dne 23843
mp 1620 23841 23844
intro 23845
mp 984 3106 3106
intro 23847
intro 23848
mp 1622 3106 23849
intro 23850
dne 23851
mp 984 23846 23852
intro 23853
mp 1623 3106 3106
intro 23855
intro 23856
mp 1625 3106 23857
intro 23858
dne 23859
mp 1623 23854 23860
intro 23861
mp 1625 3106 23803
intro 23863
dne 23864
mp 916 23862 23865
intro 23866
mp 1626 3106 3106
intro 23868
intro 23869
mp 1628 3106 23870
intro 23871
dne 23872
mp 1626 23867 23873
intro 23874
mp 1628 3106 3694
intro 23876
dne 23877
mp 901 23875 23878
intro 23879
mp 1629 23880 3106
mp 22079 3106 23881
intro 23882
gen 23883
mp 1631 3106 23884
intro 23885
dne 23886
mp 22078 3106 23887
intro 23888
gen 23889
mp 1634 3106 23890
intro 23891
dne 23892
intro 23893
gen 23894
mp 1638 23839 23895
intro 23896
spec 22093 0 22122
mp 1591 23898 3106
mp 901 23899 3106
intro 23900
mp 1593 3106 22129
intro 23902
dne 23903
mp 1591 23901 23904
intro 23905
mp 961 3106 3106
intro 23907
intro 23908
mp 1593 3106 23909
intro 23910
dne 23911
mp 961 23906 23912
intro 23913
mp 1594 3106 3106
intro 23915
intro 23916
mp 1596 3106 23917
intro 23918
dne 23919
mp 1594 23914 23920
intro 23921
mp 1596 3106 23803
intro 23923
dne 23924
mp 916 23922 23925
intro 23926
mp 1597 3106 3106
intro 23928
intro 23929
mp 1599 3106 23930
intro 23931
dne 23932
mp 1597 23927 23933
intro 23934
mp 1599 3106 3694
intro 23936
dne 23937
mp 901 23935 23938
intro 23939
mp 1600 23940 3106
mp 11367 3106 23941
intro 23942
gen 23943
mp 1602 3106 23944
intro 23945
dne 23946
mp 1999 3106 23947
intro 23948
gen 23949
mp 1605 3106 23950
intro 23951
dne 23952
intro 23953
gen 23954
mp 1608 23897 23955
intro 23956
intro 14172
mp 1496 3106 23958
spec 181 5 3106
imp 108 21816
imp 2268 23961
spec 21821 1 21822
spec 23962 5 23963
mp 186 23964 3106
mp 204 23965 3106
mp 16109 23960 23966
intro 23967
dne 23968
intro 23969
mp 1573 23959 23970
intro 23971
intro 23972
gen 23973
gen 23974
mp 1579 23957 23975
intro 23976
imp 752 1402
= 2 17
imp 23979 89
all 23980
imp 23981 89
= 1404 379
imp 1522 1472
imp 23984 89
imp 23985 89
imp 23983 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 23982 24000
imp 24001 89
imp 23978 24002
imp 24003 89
* 55 51
= 24005 1
= 3537 5
+ 0 17
= 24008 17
= 24005 5
= 680 0
imp 24011 89
all 24012
imp 24013 89
imp 24014 1402
= 2 112
imp 24016 89
all 24017
imp 24018 89
= 1404 527
imp 1196 1472
imp 24021 89
imp 24022 89
imp 24020 24023
imp 24024 89
imp 24025 89
all 24026
imp 24027 89
imp 24028 89
all 24029
imp 24030 89
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
all 24035
imp 24036 89
imp 24019 24037
imp 24038 89
imp 24015 24039
imp 24040 89
imp 24010 24041
imp 1953 24042
imp 787 24043
imp 1975 24044
imp 24009 24045
= 1404 112
imp 12066 1402
= 1404 534
imp 2333 1472
imp 24050 89
imp 24051 89
imp 24049 24052
imp 24053 89
imp 24054 89
all 24055
imp 24056 89
imp 24057 89
all 24058
imp 24059 89
imp 24060 89
all 24061
imp 24062 89
imp 24063 89
all 24064
imp 24065 89
imp 12256 24066
imp 24067 89
imp 24048 24068
imp 24069 89
imp 1465 24070
imp 1265 24071
imp 1463 24072
imp 16175 24073
imp 24047 24074
all 24075
+ 0 127
= 24077 127
imp 12260 1402
= 2 379
imp 24080 89
all 24081
imp 24082 89
= 1404 705
imp 2041 1472
imp 24085 89
imp 24086 89
imp 24084 24087
imp 24088 89
imp 24089 89
all 24090
imp 24091 89
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
imp 24098 89
all 24099
imp 24100 89
imp 24083 24101
imp 24102 89
imp 24079 24103
imp 24104 89
imp 1465 24105
imp 16512 24106
imp 1463 24107
imp 1439 24108
imp 24078 24109
all 24110
all 24111
= 4724 0
imp 24113 89
all 24114
imp 24115 89
imp 24116 1402
= 2 527
imp 24118 89
all 24119
imp 24120 89
= 1404 794
imp 12451 1472
imp 24123 89
imp 24124 89
imp 24122 24125
imp 24126 89
imp 24127 89
all 24128
imp 24129 89
imp 24130 89
all 24131
imp 24132 89
imp 24133 89
all 24134
imp 24135 89
imp 24136 89
all 24137
imp 24138 89
imp 24121 24139
imp 24140 89
imp 24117 24141
imp 24142 89
imp 1465 24143
imp 1265 24144
imp 1463 24145
imp 1522 24146
imp 23983 24147
all 24148
all 24149
all 24150
= 1268 0
imp 24152 89
all 24153
imp 24154 89
imp 24155 1273
= 2 534
imp 24157 89
all 24158
imp 24159 89
= 1404 1197
imp 1463 1361
imp 24162 89
imp 24163 89
imp 1318 24164
imp 24165 89
imp 24166 89
imp 24161 24167
imp 24168 89
imp 24169 89
all 24170
imp 24171 89
imp 24172 89
all 24173
imp 24174 89
imp 24175 89
all 24176
imp 24177 89
imp 24178 89
all 24179
imp 24180 89
imp 24160 24181
imp 24182 89
imp 24156 24183
imp 24184 89
imp 1267 24185
imp 1265 24186
imp 1463 24187
imp 1196 24188
imp 24020 24189
all 24190
all 24191
all 24192
all 24193
spec 16377 0 16378
spec 24194 51 24195
spec 24151 5 24196
spec 24112 1 24197
spec 24076 51 24198
spec 24046 1 24199
spec 3 5 3106
mp 24007 24200 24201
mp 843 24202 3106
mp 787 24203 3106
mp 843 24204 3106
* 734 51
= 24206 1
= 24206 52
refl 24005
law 24209
subst 24208 55 1 20399 24210
subst 24207 52 1 16394 24211
mp 24006 24205 24212
mp 24004 3106 24213
intro 24214
gen 24215
mp 887 16105 24216
intro 24217
dne 24218
gen 24219
mp 1494 23977 24220
intro 24221
spec 181 527 3106
= 9392 5
imp 24224 89
all 24225
imp 24226 89
= 9400 5
imp 24228 89
all 24229
imp 24230 89
imp 24227 24231
imp 15365 24232
= 6145 5
imp 24234 89
all 24235
imp 24236 89
imp 108 24237
imp 9417 24238
all 24239
spec 125 844 3106
spec 24240 379 24241
spec 24233 527 24242
mp 1272 24243 3106
mp 1279 24244 21027
mp 16297 24223 24245
intro 24246
dne 24247
intro 24248
mp 1274 3106 24249
+ 705 527
= 24251 794
imp 16853 15132
imp 24253 89
imp 24254 89
imp 11468 24255
imp 24256 89
imp 24257 89
imp 12451 24258
imp 24259 89
imp 24260 89
imp 24252 24261
imp 24262 89
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
all 24267
imp 24268 89
imp 24269 89
all 24270
imp 24271 89
spec 1379 112 3106
+ 534 379
= 24274 705
= 1268 2016
imp 24276 89
all 24277
imp 24278 89
+ 2021 534
= 17 24280
imp 24281 89
all 24282
imp 24283 89
imp 24284 89
imp 24279 24285
imp 24286 89
imp 24287 89
imp 2013 24288
imp 24289 89
imp 24290 89
imp 748 24291
imp 24292 89
imp 24293 89
all 24294
imp 24295 89
imp 24296 89
all 24297
imp 24298 89
imp 18807 89
imp 16433 24300
imp 24301 89
imp 24302 89
imp 2076 24303
imp 24304 89
imp 24305 89
imp 24299 24306
imp 24307 89
imp 24308 89
imp 24275 24309
imp 24310 89
imp 24311 89
all 24312
imp 24313 89
imp 24314 89
all 24315
imp 24316 89
spec 24270 17 3106
= 11400 534
= 4724 2051
imp 24320 89
all 24321
imp 24322 89
+ 2056 527
= 17 24324
imp 24325 89
all 24326
imp 24327 89
imp 24328 89
imp 24323 24329
imp 24330 89
imp 24331 89
imp 2048 24332
imp 24333 89
imp 24334 89
imp 748 24335
imp 24336 89
imp 24337 89
all 24338
imp 24339 89
imp 24340 89
all 24341
imp 24342 89
imp 18799 89
imp 16512 24344
imp 24345 89
imp 24346 89
imp 1196 24347
imp 24348 89
imp 24349 89
imp 24343 24350
imp 24351 89
imp 24352 89
imp 24319 24353
imp 24354 89
imp 24355 89
all 24356
imp 24357 89
spec 24315 5 3106
spec 24356 1 3106
mp 1159 3106 3106
mp 1196 3106 3106
mp 1231 3106 3106
mp 1267 21363 3106
intro 24364
mp 2155 24363 24365
intro 24366
mp 2271 24362 24367
intro 24368
mp 2274 24361 24369
intro 24370
mp 2277 24360 24371
intro 24372
mp 24358 24359 24373
intro 24374
mp 24317 24318 24375
intro 24376
mp 24272 24273 24377
intro 24378
intro 24379
mp 1382 24250 24380
intro 24381
intro 24382
intro 24383
intro 24384
intro 24385
intro 24386
gen 24387
gen 24388
gen 24389
gen 24390
gen 24391
gen 24392
gen 24393
mp 1397 24222 24394
intro 24395
imp 1156 1130
all 24397
imp 1606 89
all 24399
imp 24400 89
ind 1156
spec 24399 0 3106
mp 976 24403 3106
intro 24404
mp 24401 24402 24405
spec 1130 1 3106
intro 24407
gen 24408
mp 24398 24406 24409
mp 1157 24396 24410
intro 24411
imp 1678 89
all 24413
imp 24414 89
imp 1130 24415
all 24416
imp 1635 89
all 24418
imp 24419 89
ind 1130
spec 24418 51 3106
mp 999 24422 3106
intro 24423
mp 24420 24421 24424
imp 22512 89
all 24426
imp 24427 89
imp 22230 89
imp 1864 24429
spec 1126 5 3106
spec 24430 1 24431
mp 1035 24432 3106
imp 4983 89
all 24434
imp 24435 89
spec 24434 13 3106
mp 1118 3106 3106
intro 24438
intro 24439
mp 1120 3106 24440
intro 24441
dne 24442
mp 1118 24437 24443
intro 24444
mp 24436 3106 24445
intro 24446
gen 24447
mp 1123 24433 24448
intro 24449
dne 24450
mp 24428 3106 24451
intro 24452
gen 24453
mp 1129 3106 24454
intro 24455
dne 24456
intro 24457
gen 24458
mp 24417 24425 24459
mp 1131 24412 24460
intro 24461
= 22321 2969
imp 24463 89
all 24464
imp 24465 89
+ 2974 22319
= 17 24467
imp 24468 89
all 24469
imp 24470 89
imp 24471 89
imp 24466 24472
imp 24473 89
imp 24474 89
imp 4969 24475
imp 24476 89
imp 24477 89
imp 916 24478
imp 24479 89
imp 24480 89
imp 901 24481
imp 24482 89
imp 24483 89
all 24484
imp 24485 89
imp 24486 89
all 24487
imp 24488 89
imp 24489 89
imp 22198 24490
imp 24491 89
imp 24492 89
all 24493
imp 24494 89
+ 112 527
s 24496
+ 24497 1
= 24498 4661
imp 24499 89
all 24500
imp 24501 89
+ 4666 24496
= 17 24503
imp 24504 89
all 24505
imp 24506 89
imp 24507 89
imp 24502 24508
imp 24509 89
imp 24510 89
imp 5027 24511
imp 24512 89
imp 24513 89
imp 916 24514
imp 24515 89
imp 24516 89
imp 901 24517
imp 24518 89
imp 24519 89
all 24520
imp 24521 89
imp 24522 89
all 24523
imp 24524 89
imp 24525 89
imp 22252 24526
imp 24527 89
imp 24528 89
all 24529
imp 24530 89
+ 112 534
s 24532
+ 24533 1
= 24534 4765
imp 24535 89
all 24536
imp 24537 89
+ 4770 24532
= 17 24539
imp 24540 89
all 24541
imp 24542 89
imp 24543 89
imp 24538 24544
imp 24545 89
imp 24546 89
imp 5128 24547
imp 24548 89
imp 24549 89
imp 916 24550
imp 24551 89
imp 24552 89
imp 901 24553
imp 24554 89
imp 24555 89
all 24556
imp 24557 89
imp 24558 89
all 24559
imp 24560 89
imp 24561 89
imp 22414 24562
imp 24563 89
imp 24564 89
all 24565
imp 24566 89
spec 24565 1 3106
= 127 894
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
imp 893 24573
imp 24574 89
= 127 909
imp 24576 89
all 24577
imp 24578 89
imp 24579 89
imp 907 24580
imp 24581 89
= 534 930
imp 24583 89
all 24584
imp 24585 89
imp 24586 89
imp 928 24587
imp 24588 89
= 534 948
imp 24590 89
all 24591
imp 24592 89
imp 24593 89
imp 946 24594
imp 24595 89
imp 24589 24596
imp 21953 24597
imp 1682 24598
all 24599
all 24600
all 24601
imp 24602 21710
imp 24603 89
imp 24604 89
imp 24582 24605
imp 24606 89
imp 24607 89
imp 24575 24608
imp 24609 89
imp 24610 89
all 24611
imp 24612 89
spec 22250 17 3106
= 733 3350
imp 24615 89
all 24616
imp 24617 89
+ 3355 51
= 112 24619
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
imp 24618 24624
imp 24625 89
= 7 21773
imp 24627 89
all 24628
imp 24629 89
+ 21778 5
= 527 24631
imp 24632 89
all 24633
imp 24634 89
imp 24635 89
imp 24630 24636
imp 24637 89
* 940 379
s 24639
= 939 24640
imp 24641 89
all 24642
imp 24643 89
* 1 24640
+ 24645 18
= 527 24646
imp 24647 89
all 24648
imp 24649 89
imp 24650 89
imp 24644 24651
imp 24652 89
imp 24638 24653
imp 21942 24654
imp 1039 24655
all 24656
all 24657
all 24658
imp 24659 21656
imp 24660 89
imp 24661 89
imp 24626 24662
imp 24663 89
imp 24664 89
imp 3511 24665
imp 24666 89
spec 24611 5 3106
mp 3511 3106 3106
mp 24626 3106 3106
= 2510 1169
imp 24671 89
all 24672
imp 24673 89
* 576 527
s 24675
= 680 24676
imp 24677 89
all 24678
imp 24679 89
* 1 24676
+ 24681 112
= 534 24682
imp 24683 89
all 24684
imp 24685 89
imp 24686 89
imp 24680 24687
imp 24688 89
* 855 527
s 24690
= 7 24691
imp 24692 89
all 24693
imp 24694 89
* 1 24691
+ 24696 5
= 534 24697
imp 24698 89
all 24699
imp 24700 89
imp 24701 89
imp 24695 24702
imp 24703 89
* 1648 527
s 24705
= 2636 24706
imp 24707 89
all 24708
imp 24709 89
* 1 24706
+ 24711 135
= 534 24712
imp 24713 89
all 24714
imp 24715 89
imp 24716 89
imp 24710 24717
imp 24718 89
imp 24704 24719
imp 24689 24720
imp 24674 24721
= 2181 2049
imp 24723 89
all 24724
imp 24725 89
* 578 534
s 24727
= 169 24728
imp 24729 89
all 24730
imp 24731 89
* 1 24728
+ 24733 17
= 705 24734
imp 24735 89
all 24736
imp 24737 89
imp 24738 89
imp 24732 24739
imp 24740 89
* 1087 534
s 24742
= 7 24743
imp 24744 89
all 24745
imp 24746 89
* 1 24743
+ 24748 5
= 705 24749
imp 24750 89
all 24751
imp 24752 89
imp 24753 89
imp 24747 24754
imp 24755 89
* 1088 534
s 24757
= 939 24758
imp 24759 89
all 24760
imp 24761 89
* 1 24758
+ 24763 18
= 705 24764
imp 24765 89
all 24766
imp 24767 89
imp 24768 89
imp 24762 24769
imp 24770 89
imp 24756 24771
imp 24741 24772
imp 24726 24773
all 24774
* 917 705
s 24776
= 7 24777
imp 24778 89
all 24779
imp 24780 89
* 1 24777
+ 24782 5
= 794 24783
imp 24784 89
all 24785
imp 24786 89
imp 24787 89
imp 24781 24788
imp 24789 89
* 940 705
s 24791
= 939 24792
imp 24793 89
all 24794
imp 24795 89
* 1 24792
+ 24797 18
= 794 24798
imp 24799 89
all 24800
imp 24801 89
imp 24802 89
imp 24796 24803
imp 24804 89
imp 24790 24805
imp 5553 24806
imp 5089 24807
all 24808
all 24809
spec 24810 17 3106
spec 24775 5 24811
spec 24722 1 24812
= 9405 1074
imp 24814 89
all 24815
imp 24816 89
= 2510 794
imp 24818 89
all 24819
imp 24820 89
= 13591 5
imp 24822 89
all 24823
imp 24824 89
imp 24825 23415
imp 24821 24826
spec 23424 534 23425
spec 24827 1000 24828
mp 1039 24829 3106
spec 102 534 3106
mp 24817 24830 24831
mp 1803 24813 24832
mp 21942 24833 3106
mp 24638 24834 3106
intro 24835
intro 24836
intro 24837
gen 24838
gen 24839
gen 24840
mp 24659 3106 24841
mp 21655 24842 3106
intro 24843
mp 24661 24670 24844
intro 24845
mp 24664 24669 24846
intro 24847
mp 24667 24668 24848
intro 24849
mp 24613 24614 24850
intro 24851
mp 22252 3106 24852
= 169 2458
imp 24854 89
all 24855
imp 24856 89
imp 543 340
imp 24857 24858
all 24859
all 24860
imp 24861 89
imp 24510 24862
imp 24863 89
imp 24864 89
all 24865
imp 24866 89
imp 24867 89
all 24868
= 169 2125
imp 24870 89
all 24871
imp 24872 89
imp 24873 715
all 24874
all 24875
imp 24876 89
imp 5140 24877
imp 24878 89
imp 24879 89
all 24880
imp 24881 89
imp 24882 89
all 24883
imp 24884 89
imp 698 12573
all 24886
all 24887
imp 24888 89
imp 694 24889
imp 24890 89
imp 24891 89
all 24892
imp 24893 89
imp 24894 89
all 24895
imp 24896 89
all 24897
= 1197 707
imp 24899 89
all 24900
imp 24901 89
imp 24902 89
imp 704 24903
imp 24904 89
imp 24905 340
imp 698 24906
all 24907
all 24908
imp 24909 89
imp 694 24910
imp 24911 89
imp 24912 89
all 24913
imp 24914 89
imp 24915 89
all 24916
imp 24917 89
all 24918
all 24919
spec 730 17 3106
spec 24920 5 24921
spec 24898 855 24922
spec 24885 10698 24923
+ 127 534
s 24925
+ 24926 1
= 24927 4765
imp 24928 89
all 24929
imp 24930 89
+ 4770 24925
= 17 24932
imp 24933 89
all 24934
imp 24935 89
imp 24936 89
imp 24931 24937
imp 24938 89
imp 24939 89
imp 5128 24940
imp 24941 89
imp 24942 89
imp 916 24943
imp 24944 89
imp 24945 89
imp 901 24946
imp 24947 89
imp 24948 89
all 24949
imp 24950 89
imp 24951 89
all 24952
imp 24953 89
imp 23346 957
all 24955
all 24956
all 24957
+ 379 705
s 24959
+ 24960 1
= 24961 4883
imp 24962 89
all 24963
imp 24964 89
+ 4888 24959
= 17 24966
imp 24967 89
all 24968
imp 24969 89
imp 24970 89
imp 24965 24971
imp 24972 89
imp 24973 89
imp 24958 24974
imp 24975 89
imp 24976 89
imp 916 24977
imp 24978 89
imp 24979 89
imp 901 24980
imp 24981 89
imp 24982 89
all 24983
imp 24984 89
imp 24985 89
all 24986
imp 24987 89
= 112 909
imp 24989 89
all 24990
imp 24991 89
imp 24992 89
imp 907 24993
imp 24994 89
= 527 930
imp 24996 89
all 24997
imp 24998 89
imp 24999 89
imp 928 25000
imp 25001 89
= 527 948
imp 25003 89
all 25004
imp 25005 89
imp 25006 89
imp 946 25007
imp 25008 89
imp 25002 25009
imp 3415 25010
imp 5124 25011
all 25012
all 25013
all 25014
= 112 24932
imp 25016 89
all 25017
imp 25018 89
imp 25019 89
imp 24931 25020
imp 25021 89
imp 25022 89
imp 25015 25023
imp 25024 89
imp 25025 89
imp 24995 25026
imp 25027 89
imp 25028 89
imp 12746 25029
imp 25030 89
imp 25031 89
all 25032
imp 25033 89
spec 24986 5 3106
spec 25032 1 3106
= 231 1639
imp 25037 89
all 25038
imp 25039 89
= 231 1075
imp 25041 89
all 25042
imp 25043 89
= 7 6848
imp 25045 89
all 25046
imp 25047 89
+ 6853 5
= 527 25049
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
imp 25048 25054
imp 25055 89
imp 25056 12832
imp 25044 25057
spec 24860 0 3106
spec 25058 0 25059
spec 235 844 3106
mp 25040 25060 25061
mp 2721 25062 3106
mp 901 3106 25063
= 733 3629
imp 25065 89
all 25066
imp 25067 89
+ 3634 51
= 379 25069
imp 25070 89
all 25071
imp 25072 89
imp 25073 89
imp 25068 25074
imp 25075 89
= 733 1639
imp 25077 89
all 25078
imp 25079 89
= 733 1075
imp 25081 89
all 25082
imp 25083 89
* 732 379
s 25085
= 7 25086
imp 25087 89
all 25088
imp 25089 89
* 1 25086
+ 25091 5
= 527 25092
imp 25093 89
all 25094
imp 25095 89
imp 25096 89
imp 25090 25097
imp 25098 89
imp 25099 3375
imp 25084 25100
spec 24860 51 3106
spec 25101 51 25102
= 231 1000
imp 25104 89
all 25105
imp 25106 89
= 733 6
imp 25108 89
all 25109
imp 25110 89
imp 244 25111
spec 175 51 3106
spec 25112 844 25113
spec 235 527 3106
mp 25107 25114 25115
mp 25080 25103 25116
mp 25076 25117 3106
mp 916 3106 25118
= 17 794
imp 25120 89
* 940 534
s 25122
= 939 25123
imp 25124 89
all 25125
imp 25126 89
* 1 25123
+ 25128 18
= 705 25129
imp 25130 89
all 25131
imp 25132 89
imp 25133 89
imp 25127 25134
imp 25135 89
+ 940 1
= 25137 2125
imp 25138 89
all 25139
imp 25140 89
+ 1648 1
= 25142 2195
imp 25143 89
all 25144
imp 25145 89
* 1648 379
s 25147
= 7 25148
imp 25149 89
all 25150
imp 25151 89
* 1 25148
+ 25153 5
= 527 25154
imp 25155 89
all 25156
imp 25157 89
imp 25158 89
imp 25152 25159
imp 25160 89
imp 8531 25161
imp 25146 25162
= 169 4752
imp 25164 89
all 25165
imp 25166 89
imp 12600 543
imp 25167 25168
all 25169
spec 25170 756 3106
spec 25163 8 25171
= 25142 6
imp 25173 89
all 25174
imp 25175 89
imp 23415 25176
spec 175 756 3106
spec 25177 1169 25178
mp 5001 25179 3106
mp 25141 25172 25180
* 917 534
s 25182
= 7 25183
imp 25184 89
all 25185
imp 25186 89
* 1 25183
+ 25188 5
= 705 25189
imp 25190 89
all 25191
imp 25192 89
imp 25193 89
imp 25187 25194
imp 25195 89
* 298 534
s 25197
= 169 25198
imp 25199 89
all 25200
imp 25201 89
* 1 25198
+ 25203 17
= 705 25204
imp 25205 89
all 25206
imp 25207 89
imp 25208 89
imp 25202 25209
imp 25210 89
= 2510 2014
imp 25212 89
all 25213
imp 25214 89
= 2636 8518
imp 25216 89
all 25217
imp 25218 89
+ 8523 135
= 794 25220
imp 25221 89
all 25222
imp 25223 89
imp 25224 89
imp 25219 25225
imp 25226 89
imp 8317 25227
imp 2831 25228
imp 25215 25229
= 2181 1328
imp 25231 89
all 25232
imp 25233 89
* 578 794
s 25235
= 169 25236
imp 25237 89
all 25238
imp 25239 89
* 1 25236
+ 25241 17
= 1197 25242
imp 25243 89
all 25244
imp 25245 89
imp 25246 89
imp 25240 25247
imp 25248 89
* 1087 794
s 25250
= 7 25251
imp 25252 89
all 25253
imp 25254 89
* 1 25251
+ 25256 5
= 1197 25257
imp 25258 89
all 25259
imp 25260 89
imp 25261 89
imp 25255 25262
imp 25263 89
* 1088 794
s 25265
= 939 25266
imp 25267 89
all 25268
imp 25269 89
* 1 25266
+ 25271 18
= 1197 25272
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
imp 25270 25277
imp 25278 89
imp 25264 25279
imp 25249 25280
imp 25234 25281
all 25282
* 917 1197
s 25284
= 7 25285
imp 25286 89
all 25287
imp 25288 89
* 1 25285
+ 25290 5
= 1160 25291
imp 25292 89
all 25293
imp 25294 89
imp 25295 89
imp 25289 25296
imp 25297 89
* 940 1197
s 25299
= 939 25300
imp 25301 89
all 25302
imp 25303 89
* 1 25300
+ 25305 18
= 1160 25306
imp 25307 89
all 25308
imp 25309 89
imp 25310 89
imp 25304 25311
imp 25312 89
imp 25298 25313
imp 8906 25314
imp 22714 25315
all 25316
all 25317
spec 25318 17 3106
spec 25283 5 25319
spec 25230 1 25320
mp 5001 25321 3106
= 680 2125
imp 25323 89
all 25324
imp 25325 89
all 25170
= 169 2815
imp 25328 89
all 25329
imp 25330 89
imp 13152 714
imp 25331 25332
all 25333
all 25334
= 7 2590
imp 25336 89
all 25337
imp 25338 89
+ 2595 5
= 527 25340
imp 25341 89
all 25342
imp 25343 89
imp 25344 89
imp 25339 25345
imp 25346 89
= 7 2818
imp 25348 89
all 25349
imp 25350 89
+ 2823 5
= 794 25352
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
imp 25351 25357
imp 25358 89
imp 25347 25359
imp 4654 25360
imp 25335 25361
= 169 2766
imp 25363 89
all 25364
imp 25365 89
imp 12905 803
imp 25366 25367
all 25368
all 25369
imp 543 12600
imp 25167 25371
imp 25370 25372
all 25373
imp 9374 12600
imp 526 25375
all 25376
all 25377
imp 714 13152
imp 811 25379
imp 25378 25380
all 25381
all 25382
= 1160 536
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
imp 533 25388
imp 25389 89
imp 9325 25390
imp 526 25391
all 25392
all 25393
= 794 658
imp 25395 89
all 25396
imp 25397 89
imp 25398 89
imp 656 25399
imp 25400 89
imp 25401 12905
imp 811 25402
imp 25394 25403
all 25404
all 25405
all 25406
imp 9276 543
imp 526 25408
all 25409
all 25410
imp 818 9374
imp 811 25412
imp 25411 25413
all 25414
all 25415
all 25416
all 25417
= 5719 796
imp 25419 89
all 25420
imp 25421 89
imp 25422 89
imp 793 25423
imp 25424 89
imp 25425 543
imp 526 25426
all 25427
all 25428
= 1319 536
imp 25430 89
all 25431
imp 25432 89
imp 25433 89
imp 533 25434
imp 25435 89
imp 818 25436
imp 811 25437
imp 25429 25438
all 25439
all 25440
all 25441
all 25442
all 25443
spec 827 534 3106
spec 25444 527 25445
spec 25418 127 25446
spec 25407 112 25447
spec 25383 2458 25448
spec 25374 17 25449
spec 25362 5 25450
mp 25327 25451 3106
= 680 917
imp 25453 89
all 25454
imp 25455 89
= 577 855
imp 25457 89
all 25458
imp 25459 89
imp 23415 15026
imp 25460 25461
imp 108 12264
imp 14257 25463
all 25464
spec 125 168 3106
spec 25465 756 25466
spec 25462 2458 25467
spec 102 168 3106
mp 25456 25468 25469
mp 5023 25470 3106
mp 25326 25452 25471
mp 484 25472 3106
mp 25211 25322 25473
= 2510 2195
imp 25475 89
all 25476
imp 25477 89
= 7 2638
imp 25479 89
all 25480
imp 25481 89
+ 2643 5
= 527 25483
imp 25484 89
all 25485
imp 25486 89
imp 25487 89
imp 25482 25488
imp 25489 89
imp 25490 8317
imp 25478 25491
imp 25335 25492
spec 25374 168 25449
spec 25493 1 25494
mp 25327 25495 3106
mp 5023 25496 3106
mp 937 25497 3106
mp 25196 25474 25498
mp 25136 25181 25499
intro 25500
= 2510 6
imp 25502 89
all 25503
imp 25504 89
imp 15026 25505
spec 175 168 3106
spec 25506 794 25507
spec 15028 794 15029
= 577 6
imp 25510 89
all 25511
imp 25512 89
imp 25513 650
spec 267 17 3106
spec 25514 794 25515
imp 25505 15026
spec 267 168 3106
spec 25517 1169 25518
mp 5023 25519 3106
mp 10893 25516 25520
mp 9809 25509 25521
mp 25121 25522 3106
mp 9559 25508 25523
mp 5001 25501 25524
mp 955 3106 25525
intro 25526
s 5292
+ 25528 1
s 13286
* 25530 379
s 25531
= 25529 25532
imp 25533 89
all 25534
imp 25535 89
* 1 25532
+ 25537 5292
= 527 25538
imp 25539 89
all 25540
imp 25541 89
imp 25542 89
imp 25536 25543
imp 25544 89
subst 3348 17 794 3106 3664
= 13304 8357
imp 25547 89
all 25548
imp 25549 89
+ 8362 11890
= 527 25551
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
imp 25550 25556
imp 25557 89
* 2049 127
s 25559
= 169 25560
imp 25561 89
all 25562
imp 25563 89
* 1 25560
+ 25565 17
= 379 25566
imp 25567 89
all 25568
imp 25569 89
imp 25570 89
imp 25564 25571
imp 25572 89
= 4724 25560
imp 25574 89
all 25575
imp 25576 89
+ 25565 527
= 379 25578
imp 25579 89
all 25580
imp 25581 89
imp 25582 89
imp 25577 25583
imp 25584 89
* 2014 379
s 25586
= 1268 25587
imp 25588 89
all 25589
imp 25590 89
* 1 25587
+ 25592 534
= 527 25593
imp 25594 89
all 25595
imp 25596 89
imp 25597 89
imp 25591 25598
imp 25599 89
= 7 25587
imp 25601 89
all 25602
imp 25603 89
+ 25592 5
= 527 25605
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
imp 25604 25610
imp 25611 89
imp 25612 21196
imp 25600 25613
* 1328 527
s 25615
= 169 25616
imp 25617 89
all 25618
imp 25619 89
* 1 25616
+ 25621 17
= 534 25622
imp 25623 89
all 25624
imp 25625 89
imp 25626 89
imp 25620 25627
imp 25628 89
= 7 25616
imp 25630 89
all 25631
imp 25632 89
+ 25621 5
= 534 25634
imp 25635 89
all 25636
imp 25637 89
imp 25638 89
imp 25633 25639
imp 25640 89
imp 25641 104
imp 25629 25642
all 25643
= 7 25198
imp 25645 89
all 25646
imp 25647 89
+ 25203 5
= 705 25649
imp 25650 89
all 25651
imp 25652 89
imp 25653 89
imp 25648 25654
imp 25655 89
imp 25656 104
imp 25211 25657
all 25658
all 25659
= 794 477
imp 25661 89
all 25662
imp 25663 89
imp 25664 89
imp 475 25665
imp 25666 89
= 794 632
imp 25668 89
all 25669
imp 25670 89
imp 25671 89
imp 631 25672
imp 25673 89
imp 25674 104
imp 25667 25675
all 25676
all 25677
all 25678
spec 645 127 3106
spec 25679 112 25680
spec 25660 794 25681
spec 25644 379 25682
spec 25614 5 25683
* 2049 534
s 25685
= 4724 25686
imp 25687 89
all 25688
imp 25689 89
* 1 25686
+ 25691 527
= 705 25692
imp 25693 89
all 25694
imp 25695 89
imp 25696 89
imp 25690 25697
imp 25698 89
= 5465 2125
imp 25700 89
all 25701
imp 25702 89
= 5478 2195
imp 25704 89
all 25705
imp 25706 89
* 2014 705
s 25708
= 7 25709
imp 25710 89
all 25711
imp 25712 89
* 1 25709
+ 25714 5
= 794 25715
imp 25716 89
all 25717
imp 25718 89
imp 25719 89
imp 25713 25720
imp 25721 89
imp 25722 25612
imp 25707 25723
spec 25170 794 3106
spec 25724 379 25725
= 5478 2014
imp 25727 89
all 25728
imp 25729 89
imp 10579 10579
imp 25730 25731
spec 10588 1169 10589
spec 25732 2458 25733
mp 8478 25734 8480
spec 102 1169 3106
mp 25703 25735 25736
mp 25703 25726 25737
mp 25699 25738 3106
mp 25585 25684 25739
* 6 379
s 25741
= 680 25742
imp 25743 89
all 25744
imp 25745 89
* 1 25742
+ 25747 112
= 527 25748
imp 25749 89
all 25750
imp 25751 89
imp 25752 89
imp 25746 25753
imp 25754 89
subst 25755 17 794 3106 3106
mp 25573 25740 25756
= 9910 8357
imp 25758 89
all 25759
imp 25760 89
+ 8362 9908
= 527 25762
imp 25763 89
all 25764
imp 25765 89
imp 25766 89
imp 25761 25767
imp 25768 89
* 2125 127
s 25770
= 7 25771
imp 25772 89
all 25773
imp 25774 89
* 1 25771
+ 25776 5
= 379 25777
imp 25778 89
all 25779
imp 25780 89
imp 25781 89
imp 25775 25782
imp 25783 89
= 6145 25771
imp 25785 89
all 25786
imp 25787 89
+ 25776 794
= 379 25789
imp 25790 89
all 25791
imp 25792 89
imp 25793 89
imp 25788 25794
imp 25795 89
* 2195 379
s 25797
= 5465 25798
imp 25799 89
all 25800
imp 25801 89
* 1 25798
+ 25803 1197
= 527 25804
imp 25805 89
all 25806
imp 25807 89
imp 25808 89
imp 25802 25809
imp 25810 89
= 7 25798
imp 25812 89
all 25813
imp 25814 89
+ 25803 5
= 527 25816
imp 25817 89
all 25818
imp 25819 89
imp 25820 89
imp 25815 25821
imp 25822 89
imp 25823 6186
imp 25811 25824
* 4752 527
s 25826
= 169 25827
imp 25828 89
all 25829
imp 25830 89
* 1 25827
+ 25832 17
= 534 25833
imp 25834 89
all 25835
imp 25836 89
imp 25837 89
imp 25831 25838
imp 25839 89
= 7 25827
imp 25841 89
all 25842
imp 25843 89
+ 25832 5
= 534 25845
imp 25846 89
all 25847
imp 25848 89
imp 25849 89
imp 25844 25850
imp 25851 89
imp 25852 104
imp 25840 25853
all 25854
spec 25660 1169 25681
spec 25855 705 25856
spec 25825 1 25857
* 2125 534
s 25859
= 6145 25860
imp 25861 89
all 25862
imp 25863 89
* 1 25860
+ 25865 794
= 705 25866
imp 25867 89
all 25868
imp 25869 89
imp 25870 89
imp 25864 25871
imp 25872 89
= 10884 2125
imp 25874 89
all 25875
imp 25876 89
= 10971 2195
imp 25878 89
all 25879
imp 25880 89
* 2195 705
s 25882
= 7 25883
imp 25884 89
all 25885
imp 25886 89
* 1 25883
+ 25888 5
= 794 25889
imp 25890 89
all 25891
imp 25892 89
imp 25893 89
imp 25887 25894
imp 25895 89
imp 25896 25823
imp 25881 25897
spec 25170 1169 3106
spec 25898 705 25899
spec 92 2458 3106
mp 25877 25900 25901
mp 25873 25902 3106
mp 25796 25858 25903
* 13286 379
s 25905
= 169 25906
imp 25907 89
all 25908
imp 25909 89
* 1 25906
+ 25911 17
= 527 25912
imp 25913 89
all 25914
imp 25915 89
imp 25916 89
imp 25910 25917
imp 25918 89
subst 25919 17 794 3106 3106
mp 25784 25904 25920
subst 25769 705 1 25921 3106
subst 25558 379 5 25757 25922
subst 25545 794 17 25546 25923
mp 955 3106 25924
intro 25925
mp 25121 25527 25926
intro 25927
dne 25928
intro 25929
intro 25930
intro 25931
gen 25932
gen 25933
gen 25934
mp 5027 3106 25935
mp 24510 25936 3106
intro 25937
mp 24513 25119 25938
intro 25939
mp 24516 25064 25940
intro 25941
mp 24519 25036 25942
intro 25943
mp 25034 25035 25944
intro 25945
intro 25946
mp 24861 3106 3106
intro 25948
intro 25949
mp 24863 3106 25950
intro 25951
dne 25952
mp 24861 25947 25953
intro 25954
mp 24510 3106 3106
intro 25956
intro 25957
mp 24863 3106 25958
intro 25959
dne 25960
mp 24510 25955 25961
intro 25962
mp 24864 25963 3106
mp 24988 3106 25964
intro 25965
gen 25966
mp 24866 3106 25967
intro 25968
dne 25969
mp 24954 3106 25970
intro 25971
gen 25972
mp 24869 24924 25973
intro 25974
dne 25975
mp 24525 24853 25976
intro 25977
mp 24528 24568 25978
intro 25979
mp 24567 3106 25980
intro 25981
gen 25982
mp 21657 21671 25983
intro 25984
dne 25985
intro 25986
mp 1022 3106 22030
intro 25988
dne 25989
mp 1020 25987 25990
intro 25991
mp 1008 3106 3106
intro 25993
intro 25994
mp 1022 3106 25995
intro 25996
dne 25997
mp 1008 25992 25998
intro 25999
mp 1023 3106 3106
intro 26001
intro 26002
mp 1025 3106 26003
intro 26004
dne 26005
mp 1023 26000 26006
intro 26007
mp 1025 3106 23803
intro 26009
dne 26010
mp 916 26008 26011
intro 26012
mp 1026 3106 3106
intro 26014
intro 26015
mp 1028 3106 26016
intro 26017
dne 26018
mp 1026 26013 26019
intro 26020
mp 1028 3106 3694
intro 26022
dne 26023
mp 901 26021 26024
intro 26025
mp 1029 26026 3106
mp 24531 3106 26027
intro 26028
gen 26029
mp 1031 3106 26030
intro 26031
dne 26032
mp 24495 3106 26033
intro 26034
gen 26035
mp 1034 3106 26036
intro 26037
dne 26038
intro 26039
gen 26040
gen 26041
mp 1127 24462 26042
intro 26043
s 3238
= 26045 894
imp 26046 89
all 26047
imp 26048 89
imp 26049 89
imp 893 26050
imp 26051 89
= 26045 909
imp 26053 89
all 26054
imp 26055 89
imp 26056 89
imp 907 26057
imp 26058 89
= 26045 477
imp 26060 89
all 26061
imp 26062 89
imp 26063 89
imp 475 26064
imp 26065 89
= 26045 930
imp 26067 89
all 26068
imp 26069 89
imp 26070 89
imp 928 26071
imp 26072 89
= 26045 948
imp 26074 89
all 26075
imp 26076 89
imp 26077 89
imp 946 26078
imp 26079 89
imp 26073 26080
imp 26066 26081
imp 980 26082
all 26083
all 26084
all 26085
imp 26059 89
imp 26086 26087
imp 26088 89
imp 26089 89
imp 26059 26090
imp 26091 89
imp 26092 89
imp 26052 26093
imp 26094 89
imp 26095 89
all 26096
imp 26097 89
spec 997 26045 3106
* 51 51
s 26100
= 231 26101
imp 26102 89
all 26103
imp 26104 89
* 1 26101
+ 26106 0
= 26045 26107
imp 26108 89
all 26109
imp 26110 89
imp 26111 89
imp 26105 26112
imp 26113 89
* 732 51
s 26115
= 733 26116
imp 26117 89
all 26118
imp 26119 89
* 1 26116
+ 26121 51
= 26045 26122
imp 26123 89
all 26124
imp 26125 89
imp 26126 89
imp 26120 26127
imp 26128 89
* 298 51
s 26130
= 169 26131
imp 26132 89
all 26133
imp 26134 89
* 1 26131
+ 26136 17
= 26045 26137
imp 26138 89
all 26139
imp 26140 89
imp 26141 89
imp 26135 26142
imp 26143 89
* 917 51
s 26145
= 7 26146
imp 26147 89
all 26148
imp 26149 89
* 1 26146
+ 26151 5
= 26045 26152
imp 26153 89
all 26154
imp 26155 89
imp 26156 89
imp 26150 26157
imp 26158 89
* 940 51
s 26160
= 939 26161
imp 26162 89
all 26163
imp 26164 89
* 1 26161
+ 26166 18
= 26045 26167
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
imp 26165 26172
imp 26173 89
imp 26159 26174
imp 26144 26175
imp 980 26176
all 26177
all 26178
all 26179
imp 26129 89
imp 26180 26181
imp 26182 89
imp 26183 89
imp 26129 26184
imp 26185 89
imp 26186 89
imp 26114 26187
imp 26188 89
spec 26096 51 3106
= 4150 26101
spec 26103 51 3106
= 1 26101
= 26101 1
= 26101 193
spec 56 51 3106
refl 26101
law 26197
subst 26195 26100 51 26196 26198
subst 26194 732 4150 4166 26199
subst 26193 26101 4150 26200 26198
mp 26191 26192 26201
intro 26202
mp 26105 3106 26203
* 732 26101
+ 26205 0
= 26045 26206
spec 26109 732 3106
= 26045 1
+ 51 4150
+ 51 26210
= 1 26206
= 26206 1
+ 26211 0
add0 26211
law 26215
= 26206 6108
= 26205 1
* 4150 4150
= 26219 1
+ 4150 4150
+ 4150 1
+ 51 231
= 26222 26223
spec 6740 51 6741
spec 26224 4150 26225
* 51 4150
+ 26227 26227
= 26228 1
+ 4150 26227
= 26230 26222
= 26227 1
+ 26100 26100
= 26233 1
+ 51 26100
= 26235 231
refl 26235
law 26237
subst 26236 26100 51 26196 26238
+ 1 26100
= 26233 26240
refl 26233
law 26242
subst 26241 26100 51 26196 26243
subst 26234 26235 4150 26239 26244
* 51 231
+ 26100 55
= 26246 26247
spec 19851 51 19852
spec 26248 51 26249
subst 26232 26233 4150 26245 26250
refl 26230
law 26252
subst 26231 26227 4150 26251 26253
+ 1 26227
= 26228 26255
refl 26228
law 26257
subst 26256 26227 4150 26251 26258
subst 26229 26230 26221 26254 26259
* 4150 1
+ 55 55
= 26261 26262
spec 18620 51 18621
spec 26263 4150 26264
subst 26220 26228 26221 26260 26265
subst 26220 26221 26211 26226 26266
* 4150 26101
= 26268 26261
refl 26268
law 26270
subst 26269 26101 4150 26200 26271
= 26205 26106
refl 26205
law 26274
subst 26273 732 4150 4166 26275
subst 26218 26268 26219 26272 26276
subst 26218 26219 26211 26267 26277
refl 26206
law 26279
subst 26217 26205 26211 26278 26280
subst 26213 26214 26211 26216 26281
subst 26212 26206 26211 26282 26280
+ 26210 51
= 26284 1
+ 4150 51
+ 51 26286
= 26287 231
spec 26224 51 26225
refl 26287
law 26290
subst 26288 26286 26210 26289 26291
+ 26210 1
+ 51 26222
= 26293 26294
spec 6740 4150 6741
spec 26295 51 26296
subst 26285 26287 26211 26292 26297
s 26210
= 1 26284
+ 26210 0
s 26301
= 26302 193
add0 26210
law 26304
refl 26302
law 26306
subst 26303 26301 26210 26305 26307
addS 26210 0
law 26309
subst 26285 26302 26299 26308 26310
refl 26284
law 26312
subst 26300 26284 26299 26311 26313
= 26045 193
= 3238 1
s 4150
= 1 26286
= 26286 1
+ 4150 0
s 26320
= 26321 193
add0 4150
law 26323
refl 26321
law 26325
subst 26322 26320 4150 26324 26326
addS 4150 0
law 26328
subst 26319 26321 26317 26327 26329
refl 26286
law 26331
subst 26318 26286 26317 26330 26332
= 3238 193
refl 3238
law 26335
subst 26334 732 4150 4166 26336
subst 26316 26317 26286 26333 26337
subst 26316 26286 26210 26289 26338
refl 26045
law 26340
subst 26315 3238 26210 26339 26341
subst 26209 26299 26284 26314 26342
subst 26209 26284 26211 26298 26343
subst 26209 26211 26206 26283 26344
mp 26207 26208 26345
intro 26346
mp 26111 26204 26347
intro 26348
mp 26114 3106 26349
+ 732 51
= 26351 26116
spec 26118 51 3106
= 26351 1
= 1 26116
= 26116 1
= 26116 193
= 26115 1
* 4150 51
= 26359 1
spec 26263 51 26264
subst 26360 26233 4150 26245 26361
= 26115 52
refl 26115
law 26364
subst 26363 732 4150 4166 26365
subst 26358 26359 4150 26362 26366
refl 26116
law 26368
subst 26357 26115 4150 26367 26369
subst 26356 26317 26286 26333 26370
subst 26356 26286 26210 26289 26371
subst 26355 26116 26210 26372 26369
= 26351 6125
refl 26351
law 26375
subst 26374 732 4150 4166 26376
subst 26354 26286 26210 26289 26377
subst 26354 26210 26116 26373 26378
mp 26352 26353 26379
intro 26380
mp 26120 3106 26381
* 51 26116
+ 26383 51
= 26045 26384
spec 26124 51 3106
= 1 26384
= 26384 1
= 26384 6125
= 26383 1
* 51 26210
= 26391 1
+ 26100 26227
= 26393 1
+ 51 26227
= 26395 231
refl 26395
law 26397
subst 26396 26227 4150 26251 26398
= 26393 26255
refl 26393
law 26401
subst 26400 26100 51 26196 26402
subst 26394 26395 26210 26399 26403
spec 26248 4150 26249
subst 26392 26393 26210 26404 26405
= 26383 55
refl 26383
law 26408
subst 26407 26116 26210 26372 26409
subst 26390 26391 26210 26406 26410
refl 26384
law 26412
subst 26389 26383 26210 26411 26413
subst 26388 26284 26211 26298 26414
subst 26387 26384 26211 26415 26413
subst 26209 26211 26384 26416 26344
mp 26385 26386 26417
intro 26418
mp 26126 26382 26419
intro 26420
mp 26129 3106 26421
= 918 298
imp 26423 89
all 26424
imp 26425 89
spec 181 168 3106
= 2510 51
imp 26428 89
all 26429
imp 26430 89
imp 244 23415
imp 26431 26432
spec 23424 51 23425
spec 26433 168 26434
mp 980 26435 3106
mp 17475 26436 17488
mp 26426 26427 26437
intro 26438
dne 26439
intro 26440
intro 26441
intro 26442
gen 26443
gen 26444
gen 26445
mp 26180 3106 26446
mp 26129 26447 26421
intro 26448
mp 26183 26422 26449
intro 26450
mp 26186 26350 26451
intro 26452
mp 26189 26190 26453
intro 26454
mp 26098 26099 26455
intro 26456
mp 999 26044 26457
intro 26458
imp 922 26082
all 26460
all 26461
all 26462
imp 26052 89
imp 26463 26464
imp 26465 89
imp 26466 89
imp 26059 26467
imp 26468 89
imp 26469 89
imp 26052 26470
imp 26471 89
imp 26472 89
all 26473
imp 26474 89
spec 974 26045 3106
imp 922 26176
all 26477
all 26478
all 26479
imp 26114 89
imp 26480 26481
imp 26482 89
imp 26483 89
imp 26129 26484
imp 26485 89
imp 26486 89
imp 26114 26487
imp 26488 89
spec 26473 51 3106
= 2 298
imp 26491 89
all 26492
imp 26493 89
= 2510 0
imp 26495 89
all 26496
imp 26497 89
imp 97 23415
imp 26498 26499
spec 23424 0 23425
spec 26500 168 26501
mp 922 26502 3106
spec 97 168 3106
mp 26494 26503 26504
mp 26426 26427 26505
intro 26506
dne 26507
intro 26508
intro 26509
intro 26510
gen 26511
gen 26512
gen 26513
mp 26480 3106 26514
mp 26114 26515 26349
intro 26516
mp 26483 26422 26517
intro 26518
mp 26486 26350 26519
intro 26520
mp 26489 26490 26521
intro 26522
mp 26475 26476 26523
intro 26524
mp 976 26459 26525
intro 26526
imp 1935 89
all 26528
imp 26529 89
imp 888 26530
all 26531
imp 1922 89
all 26533
imp 26534 89
ind 888
spec 26533 51 3106
mp 787 26537 3106
intro 26538
mp 26535 26536 26539
imp 17459 89
all 26541
imp 26542 89
spec 26541 58 3106
* 578 112
s 26545
+ 26546 1
= 26547 1809
imp 26548 89
all 26549
imp 26550 89
+ 1814 26545
= 17 26552
imp 26553 89
all 26554
imp 26555 89
imp 26556 89
imp 26551 26557
imp 26558 89
imp 26559 89
imp 17448 26560
imp 26561 89
imp 26562 89
imp 748 26563
imp 26564 89
imp 26565 89
all 26566
imp 26567 89
imp 26568 89
all 26569
imp 26570 89
imp 1953 26571
spec 884 5 3106
spec 26572 1 26573
mp 843 26574 3106
mp 882 26544 26575
intro 26576
mp 26543 3106 26577
intro 26578
gen 26579
mp 887 3106 26580
intro 26581
dne 26582
intro 26583
gen 26584
mp 26532 26540 26585
mp 889 26527 26586
intro 26587
* 578 127
s 26589
+ 26590 1
= 26591 1809
imp 26592 89
all 26593
imp 26594 89
+ 1814 26589
= 17 26596
imp 26597 89
all 26598
imp 26599 89
imp 26600 89
imp 26595 26601
imp 26602 89
imp 26603 89
imp 17448 26604
imp 26605 89
imp 26606 89
imp 748 26607
imp 26608 89
imp 26609 89
all 26610
imp 26611 89
imp 26612 89
all 26613
imp 26614 89
* 844 379
s 26616
+ 26617 1
= 26618 1724
imp 26619 89
all 26620
imp 26621 89
+ 1729 26616
= 17 26623
imp 26624 89
all 26625
imp 26626 89
imp 26627 89
imp 26622 26628
imp 26629 89
imp 26630 89
imp 21500 26631
imp 26632 89
imp 26633 89
imp 748 26634
imp 26635 89
imp 26636 89
all 26637
imp 26638 89
imp 26639 89
all 26640
imp 26641 89
imp 5387 340
imp 21497 26643
all 26644
all 26645
imp 26646 89
imp 26630 26647
imp 26648 89
imp 26649 89
all 26650
imp 26651 89
imp 26652 89
all 26653
imp 21543 24858
all 26655
all 26656
imp 26657 89
imp 5208 26658
imp 26659 89
imp 26660 89
all 26661
imp 26662 89
imp 26663 89
all 26664
imp 26665 89
* 298 17
= 794 707
imp 26668 89
all 26669
imp 26670 89
imp 26671 89
imp 704 26672
imp 26673 89
imp 26674 340
imp 698 26675
all 26676
all 26677
imp 26678 89
imp 694 26679
imp 26680 89
imp 26681 89
all 26682
imp 26683 89
imp 26684 89
all 26685
imp 26686 89
all 26687
all 26688
spec 730 5 3106
spec 26689 1 26690
spec 728 298 26691
spec 26666 26667 26692
* 1000 527
s 26694
+ 26695 1
= 26696 4625
imp 26697 89
all 26698
imp 26699 89
+ 4630 26694
= 17 26701
imp 26702 89
all 26703
imp 26704 89
imp 26705 89
imp 26700 26706
imp 26707 89
imp 26708 89
imp 21546 26709
imp 26710 89
imp 26711 89
imp 748 26712
imp 26713 89
imp 26714 89
all 26715
imp 26716 89
imp 26717 89
all 26718
imp 26719 89
* 1074 534
s 26721
+ 26722 1
= 26723 4726
imp 26724 89
all 26725
imp 26726 89
+ 4731 26721
= 17 26728
imp 26729 89
all 26730
imp 26731 89
imp 26732 89
imp 26727 26733
imp 26734 89
imp 26735 89
imp 14928 26736
imp 26737 89
imp 26738 89
imp 748 26739
imp 26740 89
imp 26741 89
all 26742
imp 26743 89
imp 26744 89
all 26745
imp 26746 89
= 112 741
imp 26748 89
all 26749
imp 26750 89
imp 26751 89
imp 739 26752
imp 26753 89
= 379 764
imp 26755 89
all 26756
imp 26757 89
imp 26758 89
imp 762 26759
imp 26760 89
imp 21664 26761
imp 21543 26762
all 26763
all 26764
= 112 26701
imp 26766 89
all 26767
imp 26768 89
imp 26769 89
imp 26700 26770
imp 26771 89
imp 26772 89
imp 26765 26773
imp 26774 89
imp 26775 89
imp 26754 26776
imp 26777 89
imp 26778 89
all 26779
imp 26780 89
spec 26745 5 3106
spec 26779 1 3106
= 733 3558
imp 26784 89
all 26785
imp 26786 89
+ 3563 51
= 127 26788
imp 26789 89
all 26790
imp 26791 89
imp 26792 89
imp 26787 26793
imp 26794 89
= 231 844
imp 26796 89
all 26797
imp 26798 89
= 7 2708
imp 26800 89
all 26801
imp 26802 89
+ 2713 5
= 379 26804
imp 26805 89
all 26806
imp 26807 89
imp 26808 89
imp 26803 26809
imp 26810 89
imp 26811 12832
imp 25107 26812
spec 26645 0 3106
spec 26813 51 26814
spec 235 379 3106
mp 26799 26815 26816
mp 26795 26817 3106
mp 748 3106 26818
= 5 534
imp 26820 89
* 756 379
s 26822
= 755 26823
imp 26824 89
all 26825
imp 26826 89
* 1 26823
+ 26828 753
= 527 26829
imp 26830 89
all 26831
imp 26832 89
imp 26833 89
imp 26827 26834
imp 26835 89
= 14919 1074
imp 26837 89
all 26838
imp 26839 89
imp 23210 937
imp 1717 26841
imp 714 5387
imp 12561 26843
all 26844
spec 26845 6 3106
spec 26842 58 26846
= 918 6
imp 26848 89
all 26849
imp 26850 89
imp 21816 26851
spec 175 6 3106
spec 26852 534 26853
mp 1235 26854 3106
mp 26840 26847 26855
= 680 794
imp 26857 89
all 26858
imp 26859 89
= 21771 23197
imp 26861 89
all 26862
imp 26863 89
+ 23202 21298
= 534 26865
imp 26866 89
all 26867
imp 26868 89
imp 26869 89
imp 26864 26870
imp 26871 89
imp 6246 26872
imp 26860 26873
* 756 534
s 26875
= 755 26876
imp 26877 89
all 26878
imp 26879 89
* 1 26876
+ 26881 753
= 705 26882
imp 26883 89
all 26884
imp 26885 89
imp 26886 89
imp 26880 26887
imp 26888 89
imp 714 26889
imp 1201 26890
all 26891
spec 26892 5 3106
spec 26874 1 26893
mp 1235 26894 3106
all 26845
imp 2454 804
all 26897
all 26898
= 680 1169
imp 26900 89
all 26901
imp 26902 89
imp 639 6246
imp 26903 26904
imp 26899 26905
imp 12600 714
imp 2121 26907
all 26908
all 26909
imp 5387 714
imp 12561 26911
imp 26910 26912
all 26913
imp 13152 803
imp 526 26915
all 26916
all 26917
imp 543 803
imp 811 26919
imp 26918 26920
all 26921
all 26922
= 1197 536
imp 26924 89
all 26925
imp 26926 89
imp 26927 89
imp 533 26928
imp 26929 89
imp 12905 26930
imp 526 26931
all 26932
all 26933
= 705 658
imp 26935 89
all 26936
imp 26937 89
imp 26938 89
imp 656 26939
imp 26940 89
imp 26941 12600
imp 811 26942
imp 26934 26943
all 26944
all 26945
all 26946
imp 9374 543
imp 526 26948
all 26949
all 26950
imp 818 13152
imp 811 26952
imp 26951 26953
all 26954
all 26955
all 26956
all 26957
= 1319 796
imp 26959 89
all 26960
imp 26961 89
imp 26962 89
imp 793 26963
imp 26964 89
imp 26965 543
imp 526 26966
all 26967
all 26968
imp 818 13183
imp 811 26970
imp 26969 26971
all 26972
all 26973
all 26974
all 26975
all 26976
spec 827 379 3106
spec 26977 127 26978
spec 26958 112 26979
spec 26947 17 26980
spec 26923 1000 26981
spec 26914 5 26982
spec 26906 1 26983
mp 26896 26984 3106
mp 21497 26985 3106
mp 340 26986 3106
mp 5387 26895 26987
mp 26836 26856 26988
intro 26989
= 25 705
imp 26991 89
all 26992
imp 26993 89
imp 8730 89
imp 26995 21816
imp 121 26996
spec 210 5 3106
spec 26997 534 26998
= 680 6
imp 27000 89
all 27001
imp 27002 89
imp 27003 121
spec 267 5 3106
spec 27004 534 27005
mp 21497 27006 3106
mp 26994 26999 27007
mp 26821 27008 3106
mp 1235 26990 27009
mp 771 3106 27010
intro 27011
* 6 17
s 27013
+ 27014 1
* 13286 127
s 27016
= 27015 27017
imp 27018 89
all 27019
imp 27020 89
* 1 27017
+ 27022 27013
= 379 27023
imp 27024 89
all 27025
imp 27026 89
imp 27027 89
imp 27021 27028
imp 27029 89
subst 8705 5 534 3106 8818
+ 1171 1
* 2458 127
s 27033
= 27032 27034
imp 27035 89
all 27036
imp 27037 89
* 1 27034
+ 27039 1170
= 379 27040
imp 27041 89
all 27042
imp 27043 89
imp 27044 89
imp 27038 27045
imp 27046 89
= 7 17620
imp 27048 89
all 27049
imp 27050 89
* 1 17620
+ 27052 5
= 127 27053
imp 27054 89
all 27055
imp 27056 89
imp 27057 89
imp 27051 27058
imp 27059 89
= 1268 17620
imp 27061 89
all 27062
imp 27063 89
+ 27052 534
= 127 27065
imp 27066 89
all 27067
imp 27068 89
imp 27069 89
imp 27064 27070
imp 27071 89
= 9400 17647
imp 27073 89
all 27074
imp 27075 89
* 1 17647
+ 27077 705
= 379 27078
imp 27079 89
all 27080
imp 27081 89
imp 27082 89
imp 27076 27083
imp 27084 89
= 7 17647
imp 27086 89
all 27087
imp 27088 89
+ 27077 5
= 379 27090
imp 27091 89
all 27092
imp 27093 89
imp 27094 89
imp 27089 27095
imp 27096 89
imp 27097 10795
imp 27085 27098
= 169 17674
imp 27100 89
all 27101
imp 27102 89
* 1 17674
+ 27104 17
= 527 27105
imp 27106 89
all 27107
imp 27108 89
imp 27109 89
imp 27103 27110
imp 27111 89
= 7 17674
imp 27113 89
all 27114
imp 27115 89
+ 27104 5
= 527 27117
imp 27118 89
all 27119
imp 27120 89
imp 27121 89
imp 27116 27122
imp 27123 89
imp 27124 104
imp 27112 27125
all 27126
spec 6250 534 6271
spec 27127 527 27128
spec 27099 1 27129
= 1268 23700
imp 27131 89
all 27132
imp 27133 89
+ 23705 534
= 527 27135
imp 27136 89
all 27137
imp 27138 89
imp 27139 89
imp 27134 27140
imp 27141 89
= 9400 1074
imp 27143 89
all 27144
imp 27145 89
* 1169 527
s 27147
= 7 27148
imp 27149 89
all 27150
imp 27151 89
* 1 27148
+ 27153 5
= 534 27154
imp 27155 89
all 27156
imp 27157 89
imp 27158 89
imp 27152 27159
imp 27160 89
imp 27161 27097
imp 23458 27162
spec 26845 534 3106
spec 27163 527 27164
spec 92 1000 3106
mp 27146 27165 27166
mp 27142 27167 3106
mp 27072 27130 27168
= 169 440
imp 27170 89
all 27171
imp 27172 89
* 1 440
+ 27174 17
= 379 27175
imp 27176 89
all 27177
imp 27178 89
imp 27179 89
imp 27173 27180
imp 27181 89
subst 27182 5 534 3106 3106
mp 27060 27169 27183
subst 27047 527 1 27184 3106
subst 27030 534 5 27031 27185
mp 771 3106 27186
intro 27187
mp 26821 27012 27188
intro 27189
dne 27190
intro 27191
intro 27192
gen 27193
gen 27194
mp 21500 3106 27195
mp 26630 27196 3106
intro 27197
mp 26633 26819 27198
intro 27199
mp 26636 26783 27200
intro 27201
mp 26781 26782 27202
intro 27203
intro 27204
mp 26646 3106 3106
intro 27206
intro 27207
mp 26648 3106 27208
intro 27209
dne 27210
mp 26646 27205 27211
intro 27212
mp 26630 3106 3106
intro 27214
intro 27215
mp 26648 3106 27216
intro 27217
dne 27218
mp 26630 27213 27219
intro 27220
mp 26649 27221 3106
mp 26747 3106 27222
intro 27223
gen 27224
mp 26651 3106 27225
intro 27226
dne 27227
mp 26720 3106 27228
intro 27229
gen 27230
mp 26654 26693 27231
intro 27232
dne 27233
intro 27234
mp 833 3106 14055
intro 27236
dne 27237
mp 694 27235 27238
intro 27239
mp 831 3106 3106
intro 27241
intro 27242
mp 833 3106 27243
intro 27244
dne 27245
mp 831 27240 27246
intro 27247
mp 834 3106 3106
intro 27249
intro 27250
mp 836 3106 27251
intro 27252
dne 27253
mp 834 27248 27254
intro 27255
mp 836 3106 22054
intro 27257
dne 27258
mp 748 27256 27259
intro 27260
mp 837 27261 3106
mp 26642 3106 27262
intro 27263
gen 27264
mp 839 3106 27265
intro 27266
dne 27267
mp 26615 3106 27268
intro 27269
gen 27270
mp 842 3106 27271
intro 27272
dne 27273
intro 27274
gen 27275
gen 27276
mp 885 26588 27277
intro 27278
imp 25656 89
all 27280
imp 803 89
all 27282
imp 27283 89
= 1197 333
imp 27285 89
all 27286
imp 27287 89
imp 27288 89
imp 322 27289
imp 27290 89
imp 27291 89
all 27292
imp 27293 89
all 27294
spec 350 527 3106
spec 27295 379 27296
spec 27284 5 27297
= 169 24676
imp 27299 89
all 27300
imp 27301 89
+ 24681 17
= 534 27303
imp 27304 89
all 27305
imp 27306 89
imp 27307 89
imp 27302 27308
imp 27309 89
= 7 24676
imp 27311 89
all 27312
imp 27313 89
+ 24681 5
= 534 27315
imp 27316 89
all 27317
imp 27318 89
imp 27319 89
imp 27314 27320
imp 27321 89
imp 27322 104
imp 27310 27323
= 7 24728
imp 27325 89
all 27326
imp 27327 89
+ 24733 5
= 705 27329
imp 27330 89
all 27331
imp 27332 89
imp 27333 89
imp 27328 27334
imp 27335 89
imp 27336 104
imp 24741 27337
all 27338
spec 5569 17 5590
spec 27339 1 27340
spec 27324 5 27341
imp 25359 27322
imp 2115 27343
imp 698 26907
all 27345
spec 27346 17 3106
spec 27344 1 27347
mp 2448 27348 3106
mp 25656 27349 3106
mp 21770 27342 27350
mp 21942 27351 3106
subst 25359 1 5 27352 3106
mp 25211 3106 27353
intro 27354
gen 27355
mp 27281 27298 27356
intro 27357
dne 27358
intro 27359
intro 27360
intro 27361
gen 27362
gen 27363
gen 27364
gen 27365
gen 27366
gen 27367
gen 27368
mp 828 27279 27369
intro 27370
= 51 741
imp 27372 89
all 27373
imp 27374 89
imp 27375 89
imp 739 27376
imp 27377 89
= 51 333
imp 27379 89
all 27380
imp 27381 89
imp 27382 89
imp 322 27383
imp 27384 89
= 51 764
imp 27386 89
all 27387
imp 27388 89
imp 27389 89
imp 762 27390
imp 27391 89
imp 27385 27392
imp 752 27393
all 27394
all 27395
imp 27378 89
imp 27396 27397
imp 27398 89
imp 27399 89
imp 27378 27400
imp 27401 89
imp 27402 89
all 27403
imp 27404 89
spec 785 51 3106
= 733 26101
imp 27407 89
all 27408
imp 27409 89
+ 26106 51
= 51 27411
imp 27412 89
all 27413
imp 27414 89
imp 27415 89
imp 27410 27416
imp 27417 89
* 168 51
s 27419
= 7 27420
imp 27421 89
all 27422
imp 27423 89
* 1 27420
+ 27425 5
= 51 27426
imp 27427 89
all 27428
imp 27429 89
imp 27430 89
imp 27424 27431
imp 27432 89
* 756 51
s 27434
= 755 27435
imp 27436 89
all 27437
imp 27438 89
* 1 27435
+ 27440 753
= 51 27441
imp 27442 89
all 27443
imp 27444 89
imp 27445 89
imp 27439 27446
imp 27447 89
imp 27433 27448
imp 752 27449
all 27450
all 27451
imp 27418 89
imp 27452 27453
imp 27454 89
imp 27455 89
imp 27418 27456
imp 27457 89
spec 27403 51 3106
+ 732 0
= 27460 26101
spec 27408 0 3106
= 27460 1
= 27460 6108
refl 27460
law 27465
subst 27464 732 4150 4166 27466
subst 27463 26320 4150 26324 27467
subst 27463 4150 26101 26201 27468
mp 27461 27462 27469
intro 27470
mp 27410 3106 27471
* 0 26101
+ 27473 51
= 51 27474
spec 27413 0 3106
= 1 27474
= 27474 1
= 27474 6125
= 27473 1
* 0 4150
spec 49 4150 3106
= 27473 48
refl 27473
law 27484
subst 27483 26101 4150 26200 27485
subst 27480 27481 0 27482 27486
refl 27474
law 27488
subst 27479 27473 0 27487 27489
subst 27478 3434 51 3435 27490
subst 27477 27474 51 27491 27489
mp 27475 27476 27492
intro 27493
mp 27415 27472 27494
intro 27495
mp 27418 3106 27496
imp 97 21816
imp 24014 27498
spec 21821 0 21822
spec 27499 5 27500
mp 752 27501 3106
spec 97 5 3106
mp 23982 27502 27503
mp 16109 23960 27504
intro 27505
dne 27506
intro 27507
intro 27508
gen 27509
gen 27510
mp 27452 3106 27511
mp 27418 27512 27496
intro 27513
mp 27455 27497 27514
intro 27515
mp 27458 27459 27516
intro 27517
mp 27405 27406 27518
intro 27519
mp 787 27371 27520
intro 27521
imp 378 283
imp 244 27523
all 27524
+ 379 17
+ 27526 1
= 27527 5
imp 27528 89
all 27529
imp 27530 89
imp 27531 89
imp 27525 27532
imp 27533 89
imp 27534 89
imp 244 27535
imp 27536 89
imp 27537 89
all 27538
+ 2308 1
= 27540 5
imp 27541 89
all 27542
imp 27543 89
imp 27544 89
imp 286 27545
imp 27546 89
imp 27547 89
imp 244 27548
imp 27549 89
imp 27550 89
all 27551
imp 27552 89
spec 296 113 3106
spec 27553 5 27554
imp 1939 12573
all 27556
all 27557
imp 27558 89
imp 1780 27559
imp 27560 89
imp 27561 89
all 27562
imp 27563 89
imp 27564 89
all 27565
imp 27566 89
imp 714 665
imp 698 27568
all 27569
all 27570
imp 27571 89
all 27572
imp 15035 283
imp 244 27574
all 27575
= 1275 5
imp 27577 89
all 27578
imp 27579 89
imp 803 665
imp 1939 27581
all 27582
all 27583
imp 27584 89
all 27585
imp 27586 89
imp 27580 27587
imp 27576 27588
imp 244 27589
imp 12600 665
imp 526 27591
all 27592
all 27593
imp 27594 89
all 27595
imp 27596 89
imp 24227 27597
imp 286 27598
imp 244 27599
all 27600
imp 25390 665
imp 526 27602
all 27603
all 27604
imp 27605 89
all 27606
imp 27607 89
imp 9409 27608
imp 286 27609
imp 244 27610
all 27611
all 27612
spec 678 127 3106
spec 27613 112 27614
spec 27601 17 27615
spec 27590 1 27616
mp 244 27617 3106
mp 27525 27618 3106
= 11438 27526
imp 27620 89
all 27621
imp 27622 89
= 1275 2308
imp 27624 89
all 27625
imp 27626 89
imp 27544 27580
imp 27627 27628
= 9392 17
imp 27630 89
all 27631
imp 27632 89
imp 108 24227
imp 27633 27634
all 27635
spec 125 127 3106
spec 27636 5890 27637
spec 27629 1 27638
= 5890 5890
spec 27621 5 3106
refl 5890
law 27642
mp 27640 27641 27643
intro 27644
mp 27623 27639 27645
mp 27531 27646 3106
mp 12385 27619 27647
imp 1235 12601
all 27649
all 27650
imp 27651 89
imp 16163 27652
imp 27653 89
imp 27654 89
all 27655
imp 27656 89
imp 27657 89
all 27658
imp 27659 89
= 577 26546
imp 27661 89
all 27662
imp 27663 89
* 1 26546
+ 27665 127
= 5 27666
imp 27667 89
all 27668
imp 27669 89
imp 27670 89
imp 27664 27671
imp 27672 89
= 127 5380
imp 27674 89
all 27675
imp 27676 89
imp 27677 89
imp 5378 27678
imp 27679 89
= 112 5380
imp 27681 89
all 27682
imp 27683 89
imp 27684 89
imp 5378 27685
imp 27686 89
imp 27680 27687
imp 1939 27688
all 27689
all 27690
imp 27691 89
imp 27673 27692
imp 27693 89
imp 27694 89
all 27695
imp 15035 431
imp 244 27697
all 27698
= 8 527
imp 27700 89
all 27701
imp 27702 89
imp 27703 512
imp 244 27704
all 27705
* 844 127
s 27707
= 169 27708
imp 27709 89
all 27710
imp 27711 89
* 1 27708
+ 27713 17
= 5 27714
imp 27715 89
all 27716
imp 27717 89
imp 27718 89
imp 27712 27719
imp 27720 89
= 379 536
imp 27722 89
all 27723
imp 27724 89
imp 27725 89
imp 533 27726
imp 27727 89
imp 27728 550
imp 1235 27729
all 27730
all 27731
imp 27732 89
imp 27721 27733
imp 27734 89
imp 27735 89
all 27736
imp 27737 89
imp 279 27738
imp 27706 27739
imp 508 27740
imp 279 383
imp 244 27742
all 27743
= 5 21935
imp 27745 89
all 27746
imp 27747 89
imp 27748 89
imp 21934 27749
imp 27750 89
= 527 707
imp 27752 89
all 27753
imp 27754 89
imp 27755 89
imp 704 27756
imp 27757 89
= 112 707
imp 27759 89
all 27760
imp 27761 89
imp 27762 89
imp 704 27763
imp 27764 89
imp 27758 27765
imp 526 27766
all 27767
all 27768
imp 27769 89
imp 27751 27770
imp 27771 89
imp 27772 89
all 27773
imp 27774 89
imp 378 27775
imp 27744 27776
imp 374 27777
all 27778
spec 566 1 3106
spec 565 5 27780
spec 27779 112 27781
spec 27741 17 27782
mp 240 27783 3106
mp 27699 27784 3106
= 27540 17
imp 27786 89
all 27787
imp 27788 89
= 113 2308
imp 27790 89
all 27791
imp 27792 89
= 128 15202
imp 27794 89
all 27795
imp 27796 89
+ 15202 1
= 27798 5
imp 27799 89
all 27800
imp 27801 89
imp 27802 650
imp 27797 27803
= 11438 17
imp 27805 89
all 27806
imp 27807 89
imp 108 12385
imp 27808 27809
all 27810
spec 125 17 3106
spec 27811 27526 27812
spec 27804 5 27813
+ 17 379
= 27815 27526
spec 27791 379 3106
spec 10699 379 10700
mp 27816 27817 27818
intro 27819
mp 27793 27814 27820
mp 27789 27821 3106
mp 117 27785 27822
= 4724 1414
imp 27824 89
all 27825
imp 27826 89
+ 1419 527
= 17 27828
imp 27829 89
all 27830
imp 27831 89
imp 27832 89
imp 27827 27833
imp 27834 89
imp 13152 340
imp 1409 27836
all 27837
all 27838
imp 27839 89
imp 27835 27840
imp 27841 89
imp 27842 89
all 27843
imp 27844 89
imp 27845 89
all 27846
imp 27847 89
spec 27846 1 3106
imp 803 27687
imp 1939 27850
all 27851
all 27852
imp 27853 89
imp 27673 27854
imp 27855 89
spec 27655 17 3106
mp 27673 3106 3106
= 379 6239
imp 27859 89
all 27860
imp 27861 89
imp 27862 89
imp 6238 27863
imp 27864 89
= 127 6239
imp 27866 89
all 27867
imp 27868 89
imp 27869 89
imp 6238 27870
imp 27871 89
imp 27865 27872
imp 14801 27873
= 379 707
imp 27875 89
all 27876
imp 27877 89
imp 27878 89
imp 704 27879
imp 27880 89
imp 27758 27881
imp 1409 27882
all 27883
spec 27884 5 3106
spec 27874 1 27885
mp 1939 27886 3106
= 7 23348
imp 27888 89
all 27889
imp 27890 89
+ 23353 5
= 1197 27892
imp 27893 89
all 27894
imp 27895 89
imp 27896 89
imp 27891 27897
imp 27898 89
imp 27899 27865
imp 14801 27900
imp 13152 27758
imp 1409 27902
all 27903
spec 27904 5 3106
spec 27901 1 27905
mp 1939 27906 3106
mp 803 27907 3106
mp 27680 27887 27908
intro 27909
intro 27910
gen 27911
gen 27912
mp 27853 27858 27913
intro 27914
mp 27856 27857 27915
intro 27916
mp 27657 27849 27917
intro 27918
intro 27919
mp 27691 3106 3106
intro 27921
intro 27922
mp 27693 3106 27923
intro 27924
dne 27925
mp 27691 27920 27926
intro 27927
intro 27858
intro 27929
mp 27693 3106 27930
intro 27931
dne 27932
mp 27673 27928 27933
intro 27934
mp 27694 27935 3106
mp 27848 3106 27936
intro 27937
gen 27938
mp 27696 27823 27939
intro 27940
dne 27941
mp 27660 3106 27942
intro 27943
gen 27944
mp 27573 27648 27945
intro 27946
dne 27947
intro 27948
mp 27531 3106 3106
intro 27950
intro 27951
mp 27533 3106 27952
intro 27953
dne 27954
mp 27531 27949 27955
intro 27956
mp 27525 3106 3106
intro 27958
intro 27959
mp 27533 3106 27960
intro 27961
dne 27962
mp 27525 27957 27963
intro 27964
mp 27534 3106 3106
intro 27966
intro 27967
mp 27536 3106 27968
intro 27969
dne 27970
mp 27534 27965 27971
intro 27972
mp 244 3106 3106
intro 27974
intro 27975
mp 27536 3106 27976
intro 27977
dne 27978
mp 244 27973 27979
intro 27980
mp 27537 27981 3106
mp 27567 3106 27982
intro 27983
gen 27984
mp 27539 27555 27985
intro 27986
dne 27987
gen 27988
gen 27989
gen 27990
gen 27991
mp 731 27522 27992
intro 27993
= 169 127
imp 27995 89
all 27996
imp 27997 89
imp 714 27687
imp 27998 27999
all 28000
all 28001
imp 28002 89
all 28003
imp 28004 89
imp 279 28005
all 28006
spec 28006 5 3106
spec 92 5 3106
mp 16114 28008 28009
intro 28010
= 169 576
imp 28012 89
all 28013
imp 28014 89
imp 28015 27999
all 28016
all 28017
imp 28018 89
all 28019
imp 28020 89
imp 438 28021
imp 28006 28022
all 28023
imp 752 666
all 28025
all 28026
imp 28027 89
all 28028
imp 28029 89
imp 23982 28030
ind 28006
= 0 333
imp 28033 89
all 28034
imp 28035 89
imp 28036 89
imp 322 28037
imp 28038 89
imp 5387 28039
imp 752 28040
all 28041
all 28042
spec 28028 0 3106
mp 28043 28044 27511
intro 28045
intro 28046
mp 28031 28032 28047
mp 279 3106 3106
= 169 578
imp 28050 89
all 28051
imp 28052 89
imp 803 550
imp 28053 28054
all 28055
all 28056
imp 28057 89
all 28058
imp 28059 89
imp 6246 89
all 28061
imp 714 89
all 28063
imp 28064 89
= 794 333
imp 28066 89
all 28067
imp 28068 89
imp 28069 89
imp 322 28070
imp 28071 89
imp 28072 89
all 28073
imp 28074 89
all 28075
spec 350 379 3106
spec 28076 127 28077
spec 28065 5 28078
imp 12600 27765
imp 848 28080
all 28081
all 28082
imp 28083 89
all 28084
imp 28085 89
= 169 2590
imp 28087 89
all 28088
imp 28089 89
+ 2595 17
= 5 28091
imp 28092 89
all 28093
imp 28094 89
imp 28095 89
imp 28090 28096
imp 28097 89
imp 27881 27765
imp 698 28099
all 28100
all 28101
imp 28102 89
imp 28098 28103
imp 28104 89
imp 28105 89
all 28106
= 231 379
imp 28108 89
all 28109
imp 28110 89
= 59 527
imp 28112 89
all 28113
imp 28114 89
imp 15035 28115
imp 244 28116
all 28117
= 169 13097
imp 28119 89
all 28120
imp 28121 89
+ 13102 17
= 5 28123
imp 28124 89
all 28125
imp 28126 89
imp 28127 89
imp 28122 28128
imp 28129 89
= 527 796
imp 28131 89
all 28132
imp 28133 89
imp 28134 89
imp 793 28135
imp 28136 89
= 112 796
imp 28138 89
all 28139
imp 28140 89
imp 28141 89
imp 793 28142
imp 28143 89
imp 28137 28144
imp 1939 28145
all 28146
all 28147
imp 28148 89
imp 28130 28149
imp 28150 89
imp 28151 89
all 28152
imp 28153 89
imp 15035 28154
imp 28118 28155
imp 28111 28156
= 231 527
imp 28158 89
all 28159
imp 28160 89
= 59 534
imp 28162 89
all 28163
imp 28164 89
imp 279 28165
imp 244 28166
all 28167
= 5 25204
imp 28169 89
all 28170
imp 28171 89
imp 28172 89
imp 25202 28173
imp 28174 89
= 534 12593
imp 28176 89
all 28177
imp 28178 89
imp 28179 89
imp 12591 28180
imp 28181 89
= 112 12593
imp 28183 89
all 28184
imp 28185 89
imp 28186 89
imp 12591 28187
imp 28188 89
imp 28182 28189
imp 526 28190
all 28191
all 28192
imp 28193 89
imp 28175 28194
imp 28195 89
imp 28196 89
all 28197
imp 28198 89
imp 27703 28199
imp 28168 28200
imp 28161 28201
all 28202
= 705 536
imp 28204 89
all 28205
imp 28206 89
imp 28207 89
imp 533 28208
imp 28209 89
imp 28210 550
imp 526 28211
all 28212
all 28213
imp 28214 89
imp 522 28215
imp 28216 89
imp 28217 89
all 28218
imp 28219 89
imp 279 28220
imp 515 28221
imp 508 28222
all 28223
all 28224
spec 566 5 3106
spec 28225 112 28226
spec 28203 17 28227
spec 28157 1 28228
mp 374 28229 3106
= 8 534
imp 28231 89
all 28232
imp 28233 89
imp 28234 28115
imp 244 28235
spec 28236 1 3106
mp 244 28237 3106
imp 12385 108
imp 14262 28239
spec 124 112 12314
spec 28240 379 28241
mp 378 28242 3106
mp 14524 28243 3106
mp 27703 28238 28244
intro 28245
intro 28246
gen 28247
mp 386 28230 28248
= 9392 127
imp 28250 89
all 28251
imp 28252 89
imp 9409 108
imp 26994 28254
spec 124 527 12314
spec 28255 112 28256
= 7 6678
imp 28258 89
all 28259
imp 28260 89
+ 6683 5
= 705 28262
imp 28263 89
all 28264
imp 28265 89
imp 28266 89
imp 28261 28267
imp 28268 89
= 8 705
imp 28270 89
all 28271
imp 28272 89
imp 28269 28273
= 8 794
imp 28275 89
all 28276
imp 28277 89
imp 803 28278
all 28279
= 8 1197
imp 28281 89
all 28282
imp 28283 89
imp 27291 28284
all 28285
all 28286
spec 571 527 3106
spec 28287 379 28288
spec 28280 17 28289
spec 28274 1 28290
mp 6246 28291 3106
mp 28234 28257 28292
mp 28253 28293 3106
mp 378 28249 28294
imp 13152 28144
imp 17445 28296
all 28297
all 28298
imp 28299 89
all 28300
imp 28301 89
spec 28300 1 3106
= 5 379
imp 28304 89
= 680 534
imp 28306 89
all 28307
imp 28308 89
= 527 5558
imp 28310 89
all 28311
imp 28312 89
imp 28313 89
imp 5557 28314
imp 28315 89
= 127 5558
imp 28317 89
all 28318
imp 28319 89
imp 28320 89
imp 5557 28321
imp 28322 89
imp 28316 28323
imp 28309 28324
= 379 12593
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
imp 12591 28330
imp 28331 89
imp 28182 28332
imp 1235 28333
all 28334
spec 28335 5 3106
spec 28325 1 28336
mp 698 28337 3106
imp 8918 28316
imp 28309 28339
imp 12905 28182
imp 1235 28341
all 28342
spec 28343 5 3106
spec 28340 1 28344
mp 698 28345 3106
mp 12600 28346 3106
mp 27881 28338 28347
intro 28348
spec 26997 379 26998
spec 27004 379 27005
mp 848 28351 3106
mp 12426 28350 28352
mp 28305 28353 3106
mp 698 28349 28354
mp 27765 3106 28355
intro 28356
* 6 705
s 28358
= 169 28359
imp 28360 89
all 28361
imp 28362 89
* 1 28359
+ 28364 17
= 127 28365
imp 28366 89
all 28367
imp 28368 89
imp 28369 89
imp 28363 28370
imp 28371 89
subst 8705 5 379 3106 8818
* 844 794
s 28374
= 7 28375
imp 28376 89
all 28377
imp 28378 89
* 1 28375
+ 28380 5
= 1197 28381
imp 28382 89
all 28383
imp 28384 89
imp 28385 89
imp 28379 28386
imp 28387 89
* 1000 705
s 28389
= 7 28390
imp 28391 89
all 28392
imp 28393 89
* 1 28390
+ 28395 5
= 127 28396
imp 28397 89
all 28398
imp 28399 89
imp 28400 89
imp 28394 28401
imp 28402 89
= 577 28375
imp 28404 89
all 28405
imp 28406 89
+ 28380 127
= 1197 28408
imp 28409 89
all 28410
imp 28411 89
imp 28412 89
imp 28407 28413
imp 28414 89
* 1000 1197
s 28416
= 1168 28417
imp 28418 89
all 28419
imp 28420 89
* 1 28417
+ 28422 379
= 1160 28423
imp 28424 89
all 28425
imp 28426 89
imp 28427 89
imp 28421 28428
imp 28429 89
= 7 28417
imp 28431 89
all 28432
imp 28433 89
+ 28422 5
= 1160 28435
imp 28436 89
all 28437
imp 28438 89
imp 28439 89
imp 28434 28440
imp 28441 89
imp 28442 13271
imp 28430 28443
* 1074 1160
s 28445
= 169 28446
imp 28447 89
all 28448
imp 28449 89
* 1 28446
+ 28451 17
= 1327 28452
imp 28453 89
all 28454
imp 28455 89
imp 28456 89
imp 28450 28457
imp 28458 89
= 7 28446
imp 28460 89
all 28461
imp 28462 89
+ 28451 5
= 1327 28464
imp 28465 89
all 28466
imp 28467 89
imp 28468 89
imp 28463 28469
imp 28470 89
imp 28471 104
imp 28459 28472
all 28473
spec 8790 379 8811
spec 28474 112 28475
spec 28444 1 28476
mp 28415 28477 3106
mp 28388 28478 3106
subst 28403 112 1 28479 3106
intro 28480
* 6 1197
s 28482
= 169 28483
imp 28484 89
all 28485
imp 28486 89
* 1 28483
+ 28488 17
= 1160 28489
imp 28490 89
all 28491
imp 28492 89
imp 28493 89
imp 28487 28494
imp 28495 89
subst 21147 379 5 28373 21208
subst 28496 5 379 28497 3106
mp 28388 28481 28498
subst 28372 379 5 28373 28499
mp 27765 3106 28500
intro 28501
mp 28305 28357 28502
intro 28503
dne 28504
intro 28505
intro 28506
gen 28507
gen 28508
mp 28083 28303 28509
intro 28510
intro 28511
mp 28102 3106 3106
intro 28513
intro 28514
mp 28104 3106 28515
intro 28516
dne 28517
mp 28102 28512 28518
intro 28519
mp 28098 3106 3106
intro 28521
intro 28522
mp 28104 3106 28523
intro 28524
dne 28525
mp 28098 28520 28526
intro 28527
mp 28105 28528 3106
mp 28302 3106 28529
intro 28530
gen 28531
mp 28107 28295 28532
intro 28533
dne 28534
mp 28086 3106 28535
intro 28536
gen 28537
mp 28062 28079 28538
intro 28539
dne 28540
mp 28060 3106 28541
intro 28542
gen 28543
mp 28004 28049 28544
intro 28545
dne 28546
intro 28547
spec 12313 17 12315
mp 102 28549 12317
mp 438 28550 3106
mp 279 28548 28551
intro 28552
intro 28553
gen 28554
mp 28024 28048 28555
mp 28007 28011 28556
intro 28557
intro 28558
intro 28559
gen 28560
gen 28561
gen 28562
gen 28563
mp 679 27994 28564
intro 28565
+ 485 5
= 28567 379
imp 28568 89
all 28569
imp 28570 89
imp 28571 89
imp 631 28572
imp 28573 89
+ 485 17
= 28575 379
imp 28576 89
all 28577
imp 28578 89
imp 28579 89
imp 475 28580
imp 28581 89
* 2590 1
+ 28583 112
= 28584 527
imp 28585 89
all 28586
imp 28587 89
imp 28588 89
imp 2594 28589
imp 28590 89
+ 28583 5
= 28592 527
imp 28593 89
all 28594
imp 28595 89
imp 28596 89
imp 25339 28597
imp 28598 89
imp 28599 8730
imp 28591 28600
* 13097 1
+ 28602 17
= 28603 534
imp 28604 89
all 28605
imp 28606 89
imp 28607 89
imp 28122 28608
imp 28609 89
+ 28602 5
= 28611 534
imp 28612 89
all 28613
imp 28614 89
imp 28615 89
imp 13101 28616
imp 28617 89
imp 28618 104
imp 28610 28619
all 28620
= 602 705
imp 28622 89
all 28623
imp 28624 89
imp 28625 89
imp 601 28626
imp 28627 89
= 304 705
imp 28629 89
all 28630
imp 28631 89
imp 28632 89
imp 302 28633
imp 28634 89
imp 28635 104
imp 28628 28636
all 28637
all 28638
spec 621 127 3106
spec 28639 317 28640
spec 28621 5 28641
spec 28601 1 28642
imp 25347 28599
* 529 1
+ 28645 5
= 28646 534
imp 28647 89
all 28648
imp 28649 89
imp 28650 89
imp 533 28651
imp 28652 89
imp 543 28653
all 28654
= 705 333
imp 28656 89
all 28657
imp 28658 89
imp 28659 89
imp 322 28660
imp 28661 89
= 324 705
imp 28663 89
all 28664
imp 28665 89
imp 28666 89
imp 322 28667
imp 28668 89
imp 28662 28669
all 28670
all 28671
spec 626 127 3106
spec 28672 112 28673
spec 28655 17 28674
spec 28644 5 28675
mp 484 28676 3106
mp 28582 28643 28677
spec 28644 1 28675
mp 639 28679 3106
mp 28574 28678 28680
intro 28681
intro 28682
gen 28683
gen 28684
gen 28685
gen 28686
gen 28687
mp 646 28566 28688
intro 28689
mp 322 3106 3106
intro 28691
intro 28692
mp 339 3106 28693
intro 28694
dne 28695
mp 322 3106 28696
mp 337 3106 3106
intro 28698
intro 28699
mp 339 3106 28700
intro 28701
dne 28702
spec 28577 1 3106
* 443 5
+ 28705 17
= 28706 1
subst 21212 127 333 3106 21349
= 28706 42
= 485 476
spec 66 318 3106
spec 28710 1 28711
refl 324
law 28713
subst 28709 323 332 28712 28714
subst 28707 333 127 28708 28715
mp 325 28704 28716
intro 28717
mp 28579 3106 28718
intro 28719
gen 28720
mp 336 28703 28721
intro 28722
dne 28723
mp 328 28697 28724
intro 28725
intro 28726
gen 28727
gen 28728
gen 28729
gen 28730
mp 627 28690 28731
intro 28732
imp 588 89
all 28734
+ 583 17
= 584 28736
= 11823 10698
imp 28738 16437
spec 21333 17 21334
spec 28739 583 28740
+ 18536 127
= 28742 1
+ 17614 112
+ 18536 112
= 28744 28745
imp 279 8730
imp 121 28747
spec 214 5 3106
spec 28748 1 28749
= 680 578
imp 28751 89
all 28752
imp 28753 89
+ 1044 112
= 28755 527
+ 17614 127
= 28757 527
imp 28758 204
imp 28756 28759
imp 14586 28760
+ 1239 127
= 28762 534
+ 18927 379
= 28764 534
imp 28765 204
imp 28763 28766
imp 14682 28767
all 28768
= 4724 1074
imp 28770 89
all 28771
imp 28772 89
+ 1413 379
= 28774 705
+ 18768 17
= 28776 705
imp 28777 204
imp 28775 28778
imp 28773 28779
all 28780
all 28781
+ 1205 112
= 28783 794
* 1074 1
+ 28785 17
= 28786 794
imp 28787 204
imp 28784 28788
imp 4353 28789
all 28790
all 28791
all 28792
= 584 1197
= 587 1197
imp 28795 204
imp 28794 28796
imp 582 28797
all 28798
all 28799
all 28800
all 28801
spec 596 379 3106
spec 28802 127 28803
spec 28793 17 28804
spec 28782 112 28805
spec 28769 1 28806
spec 28761 5 28807
mp 28754 28808 3106
mp 588 28809 3106
mp 585 28810 3106
mp 108 28750 28811
= 28742 527
= 28744 527
imp 28814 279
imp 28813 28815
imp 15200 28816
+ 1239 379
= 28818 534
+ 18927 127
= 28820 534
imp 28821 204
imp 28819 28822
imp 15330 28823
all 28824
+ 1413 527
= 28826 705
imp 28827 28778
imp 15487 28828
all 28829
all 28830
spec 28793 112 28804
spec 28831 17 28832
spec 28825 5 28833
spec 28817 1 28834
mp 582 28835 3106
mp 585 28836 3106
mp 588 28837 3106
mp 204 28812 28838
subst 8705 5 1 28839 8818
subst 6786 1 5 28840 8054
refl 28736
law 28842
subst 28746 5 1 28841 28843
= 1 28755
refl 587
law 28846
subst 28845 587 379 3106 28847
subst 21196 587 28736 28844 28848
subst 28743 379 28736 28849 3106
mp 28737 28741 28850
mp 15018 3106 28851
intro 28852
gen 28853
mp 28735 3106 28854
intro 28855
dne 28856
mp 37 3106 28857
intro 28858
gen 28859
mp 605 3106 28860
intro 28861
dne 28862
intro 28863
mp 613 3106 3106
intro 28865
intro 28866
mp 615 3106 28867
intro 28868
dne 28869
mp 613 28864 28870
intro 28871
mp 302 3106 3106
intro 28873
intro 28874
mp 615 3106 28875
intro 28876
dne 28877
mp 302 28872 28878
intro 28879
mp 616 28880 3106
intro 28881
mp 606 3106 3106
intro 28883
intro 28884
mp 608 3106 28885
intro 28886
dne 28887
mp 606 28882 28888
intro 28889
mp 601 3106 3106
intro 28891
intro 28892
mp 608 3106 28893
intro 28894
dne 28895
mp 601 28890 28896
intro 28897
mp 609 28898 3106
intro 28899
intro 28900
gen 28901
gen 28902
gen 28903
gen 28904
mp 622 28733 28905
intro 28906
s 28742
+ 28908 1
= 28909 28742
imp 28910 89
all 28911
imp 28912 89
spec 181 584 3106
+ 28755 1
= 28915 28742
imp 28916 89
all 28917
imp 28918 89
= 28909 28755
imp 28920 89
all 28921
imp 28922 89
+ 18539 379
s 28924
+ 28925 1
+ 18535 127
= 28926 28927
imp 28928 89
all 28929
imp 28930 89
+ 28927 1
= 28932 5
imp 28933 89
all 28934
imp 28935 89
= 28926 5
imp 28937 89
all 28938
imp 28939 89
imp 28936 28940
imp 28931 28941
+ 23665 527
s 28943
+ 28944 1
= 28945 17
imp 28946 89
all 28947
imp 28948 89
= 28945 5
imp 28950 89
all 28951
imp 28952 89
imp 108 28953
imp 28949 28954
all 28955
s 584
spec 125 28957 3106
spec 28956 587 28958
spec 28942 584 28959
+ 18536 578
+ 28961 1
= 28962 28755
imp 28963 89
all 28964
imp 28965 89
= 28909 28961
imp 28967 89
all 28968
imp 28969 89
+ 18539 844
= 28926 28971
imp 28972 89
all 28973
imp 28974 89
+ 28971 1
= 28976 5
imp 28977 89
all 28978
imp 28979 89
imp 28980 28940
imp 28975 28981
+ 583 576
spec 28956 28983 28958
spec 28982 587 28984
+ 18536 576
+ 28986 1
= 28987 28961
imp 28988 89
all 28989
imp 28990 89
= 28909 28986
imp 28992 89
all 28993
imp 28994 89
+ 18539 578
= 28926 28996
imp 28997 89
all 28998
imp 28999 89
+ 28996 1
= 29001 5
imp 29002 89
all 29003
imp 29004 89
imp 29005 28940
imp 29000 29006
+ 583 298
spec 28956 29008 28958
spec 29007 28983 29009
= 28957 29008
= 28908 1
imp 29012 28940
spec 110 28957 3106
spec 29013 29008 29014
= 1 28986
addS 583 112
law 29017
refl 29008
law 29019
subst 29016 29008 28957 29018 29020
mp 29011 29015 29021
mp 28995 29010 29022
+ 18536 1
= 29024 18536
imp 29025 89
all 29026
imp 29027 89
+ 18539 1
= 29029 18539
imp 29030 89
all 29031
imp 29032 89
+ 18539 5
= 29001 29034
imp 29035 89
all 29036
imp 29037 89
imp 12264 29038
imp 29033 29039
+ 23665 1
= 29041 23665
imp 29042 89
all 29043
imp 29044 89
+ 23665 17
+ 29046 1
+ 23665 5
= 29047 29048
imp 29049 89
all 29050
imp 29051 89
imp 108 29052
imp 29045 29053
all 29054
+ 23699 1
= 29056 112
imp 29057 89
all 29058
imp 29059 89
+ 23699 17
+ 29061 1
= 29062 135
imp 29063 89
all 29064
imp 29065 89
imp 108 29066
imp 29060 29067
all 29068
all 29069
spec 144 583 3106
spec 29070 583 29071
spec 29055 298 29072
spec 29040 576 29073
spec 92 583 3106
mp 29028 29074 29075
mp 582 29076 3106
mp 28991 29023 29077
mp 28970 28985 29078
+ 1044 1
= 29080 28755
imp 29081 89
all 29082
imp 29083 89
= 28962 1044
imp 29085 89
all 29086
imp 29087 89
= 28976 18535
imp 29089 89
all 29090
imp 29091 89
+ 18535 1
= 29093 5
imp 29094 89
all 29095
imp 29096 89
imp 29097 28980
imp 29092 29098
+ 23665 1000
+ 29100 1
= 29101 17
imp 29102 89
all 29103
imp 29104 89
= 29101 5
imp 29106 89
all 29107
imp 29108 89
imp 108 29109
imp 29105 29110
all 29111
spec 125 28983 3106
spec 29112 586 29113
spec 29099 587 29114
* 578 168
+ 29116 1
= 29117 1044
imp 29118 89
all 29119
imp 29120 89
= 28962 29116
imp 29122 89
all 29123
imp 29124 89
* 844 298
= 28976 29126
imp 29127 89
all 29128
imp 29129 89
+ 29126 1
= 29131 5
imp 29132 89
all 29133
imp 29134 89
imp 29135 28980
imp 29130 29136
* 576 6
spec 29112 29138 29113
spec 29137 586 29139
= 28983 29138
= 28961 1
imp 29142 28980
spec 110 28983 3106
spec 29143 29138 29144
= 1 29116
mulS 576 5
law 29147
refl 29138
law 29149
subst 29146 29138 28983 29148 29150
mp 29141 29145 29151
mp 29125 29140 29152
= 29131 1239
imp 29154 89
all 29155
imp 29156 89
imp 21816 29157
imp 21979 29158
= 1268 1000
imp 29160 89
all 29161
imp 29162 89
+ 17617 1
= 29164 1413
imp 29165 89
all 29166
imp 29167 89
imp 108 29168
imp 29163 29169
all 29170
* 1074 17
+ 29172 1
= 29173 148
imp 29174 89
all 29175
imp 29176 89
imp 108 29177
imp 14741 29178
all 29179
all 29180
spec 157 576 3106
spec 29181 576 29182
spec 29171 6 29183
spec 29159 1 29184
mp 21975 29185 22013
mp 186 29186 3106
mp 29121 29153 29187
mp 29088 29115 29188
= 587 587
spec 29082 17 3106
mp 29190 29191 28847
intro 29192
mp 29084 29189 29193
mp 28966 29079 29194
mp 28923 28960 29195
= 587 584
= 28755 1
imp 29198 28936
spec 110 587 3106
spec 29199 584 29200
= 1 28742
refl 584
law 29203
subst 29202 584 379 3106 29204
subst 29198 379 584 29205 3106
mp 29197 29201 29206
mp 28919 29196 29207
mp 28913 28914 29208
intro 29209
mp 186 29210 22176
intro 29211
dne 29212
intro 29213
intro 29214
intro 29215
gen 29216
gen 29217
gen 29218
gen 29219
gen 29220
gen 29221
mp 597 28907 29222
intro 29223
imp 6786 89
spec 210 1 3106
spec 209 5 29226
imp 287 279
spec 206 5 3106
spec 29228 1 29229
mp 200 29230 3106
mp 204 29227 29231
imp 8730 121
spec 110 5 3106
spec 29233 1 29234
subst 6786 1 5 3106 8054
mp 104 29235 29236
mp 108 3106 29237
intro 29238
mp 29225 29232 29239
intro 29240
gen 29241
gen 29242
mp 575 29224 29243
intro 29244
+ 5 332
= 29246 127
spec 14260 332 3106
* 5 443
+ 17 29249
= 29250 1
spec 8088 332 8089
subst 29251 333 127 28708 29252
mp 29247 29248 29253
intro 29254
mp 14262 3106 29255
intro 29256
gen 29257
mp 336 28703 29258
intro 29259
dne 29260
intro 29261
gen 29262
gen 29263
gen 29264
gen 29265
mp 572 29245 29266
intro 29267
* 25742 1
* 2590 17
s 29270
= 29269 29271
imp 29272 89
all 29273
imp 29274 89
imp 15915 29275
all 29276
imp 29277 89
all 29278
imp 204 383
imp 244 29280
all 29281
* 13454 1
* 6221 17
s 29284
= 29283 29285
imp 29286 89
all 29287
imp 29288 89
imp 438 29289
all 29290
imp 29291 89
all 29292
imp 29293 89
imp 29282 29294
imp 374 29295
spec 457 17 3106
spec 29296 5 29297
mp 508 29298 3106
mp 515 29299 3106
= 5 2596
imp 29301 89
all 29302
imp 29303 89
imp 29304 89
imp 2594 29305
imp 29306 89
imp 714 27765
imp 698 29308
all 29309
all 29310
imp 29311 89
imp 29307 29312
imp 29313 89
imp 29314 89
all 29315
imp 29316 89
s 28705
* 442 379
+ 29319 17
* 29318 29320
+ 379 29321
= 29322 477
imp 29323 89
all 29324
imp 29325 89
imp 29326 89
imp 475 29327
imp 29328 89
* 13097 112
s 29330
* 13096 534
+ 29332 127
* 29331 29333
+ 534 29334
= 29335 536
imp 29336 89
all 29337
imp 29338 89
imp 29339 89
imp 533 29340
imp 29341 89
imp 543 29342
imp 526 29343
all 29344
all 29345
imp 29346 89
imp 29329 29347
imp 29348 89
s 323
* 317 127
+ 29351 5
* 29350 29352
+ 127 29353
spec 29315 29354 3106
= 25 442
imp 29356 89
all 29357
imp 29358 89
imp 121 27003
spec 175 5 3106
spec 29360 317 29361
= 128 442
imp 29363 89
all 29364
imp 29365 89
imp 12385 121
imp 12948 29367
= 128 17
imp 29369 89
all 29370
imp 29371 89
imp 108 650
imp 29372 29373
all 29374
spec 125 5 3106
spec 29375 112 29376
spec 29368 317 29377
mp 2612 29378 3106
+ 2707 1
= 29380 442
imp 29381 89
all 29382
imp 29383 89
= 128 2707
imp 29385 89
all 29386
imp 29387 89
= 11438 6847
imp 29389 89
all 29390
imp 29391 89
+ 6847 1
= 29393 5
imp 29394 89
all 29395
imp 29396 89
imp 29397 12385
imp 29392 29398
= 1275 17
imp 29400 89
all 29401
imp 29402 89
imp 108 27580
imp 29403 29404
all 29405
spec 125 112 3106
spec 29406 3557 29407
spec 29399 317 29408
= 112 3557
imp 13271 12385
spec 110 112 3106
spec 29411 3557 29412
= 1 2707
spec 56 112 3106
refl 3557
law 29416
subst 29414 3557 112 29415 29417
mp 29410 29413 29418
mp 29388 29409 29419
= 29393 583
imp 29421 89
all 29422
imp 29423 89
imp 12385 29424
imp 17479 29425
= 231 578
imp 29427 89
all 29428
imp 29429 89
+ 3497 1
= 29431 1044
imp 29432 89
all 29433
imp 29434 89
imp 108 29435
imp 29430 29436
all 29437
= 29431 148
imp 29439 89
all 29440
imp 29441 89
imp 108 29442
imp 508 29443
all 29444
all 29445
spec 157 51 3106
spec 29446 168 29447
spec 29438 112 29448
spec 29426 112 29449
mp 17475 29450 17488
spec 92 112 3106
mp 15748 29451 29452
mp 29384 29420 29453
mp 29366 29379 29454
mp 29359 29362 29455
mp 475 3106 29456
* 1 29352
+ 29458 127
* 29459 318
+ 29460 5
= 29354 29461
spec 29324 29459 3106
s 485
* 29464 29320
+ 379 29465
* 1 29320
+ 29467 379
* 29468 443
+ 29469 17
= 29466 29470
s 28583
* 2589 527
+ 29473 5
* 29472 29474
+ 527 29475
* 1 29474
+ 29477 527
* 29478 2590
+ 29479 5
= 29476 29480
all 29481
s 28602
* 13096 17
+ 29484 5
* 29483 29485
+ 17 29486
* 1 29485
+ 29488 17
* 29489 13097
+ 29490 5
= 29487 29491
all 29492
all 29493
spec 470 317 3106
spec 29494 127 29495
spec 29482 5 29496
spec 29471 1 29497
mp 29462 29463 29498
intro 29499
mp 29326 29457 29500
intro 29501
mp 29329 3106 29502
= 28645 29334
imp 29504 89
all 29505
imp 29506 89
* 25198 1
= 29508 5
imp 29509 89
all 29510
imp 29511 89
= 10013 25204
imp 29513 89
all 29514
imp 29515 89
imp 29516 89
imp 25202 29517
imp 29518 89
imp 29512 29519
imp 25211 29520
+ 29473 112
* 29271 29522
= 169 2818
imp 29524 89
all 29525
imp 29526 89
+ 2823 17
= 794 29528
imp 29529 89
all 29530
imp 29531 89
imp 29532 89
imp 29527 29533
imp 29534 89
* 2818 1
= 29536 5
imp 29537 89
all 29538
imp 29539 89
+ 794 5
= 29541 29528
imp 29542 89
all 29543
imp 29544 89
imp 29545 89
imp 29527 29546
imp 29547 89
imp 29540 29548
imp 29535 29549
all 29550
* 23348 1
= 29552 5
imp 29553 89
all 29554
imp 29555 89
= 6785 23354
imp 29557 89
all 29558
imp 29559 89
imp 29560 89
imp 23352 29561
imp 29562 89
imp 29556 29563
imp 23361 29564
all 29565
all 29566
= 1160 477
imp 29568 89
all 29569
imp 29570 89
imp 29571 89
imp 475 29572
imp 29573 89
= 9931 477
imp 29575 89
all 29576
imp 29577 89
imp 29578 89
imp 475 29579
imp 29580 89
imp 489 29581
imp 29574 29582
all 29583
all 29584
all 29585
spec 503 527 3106
spec 29586 379 29587
spec 29567 5 29588
spec 29551 1 29589
spec 29521 29523 29590
mp 543 29591 3106
= 28645 29331
imp 29593 89
all 29594
imp 29595 89
* 844 534
s 29597
* 29598 127
s 29599
= 29508 29600
imp 29601 89
all 29602
imp 29603 89
* 29600 5
= 29508 29605
imp 29606 89
all 29607
imp 29608 89
imp 29604 29609
= 29536 17
imp 29611 89
all 29612
imp 29613 89
= 29536 69
imp 29615 89
all 29616
imp 29617 89
imp 29614 29618
all 29619
spec 264 25742 3106
spec 29620 29271 29621
spec 29610 29522 29622
= 7 527
imp 29624 89
all 29625
imp 29626 89
* 6 534
s 29628
* 29629 1
= 29630 29600
imp 29631 89
all 29632
imp 29633 89
imp 29627 29634
spec 29635 5 3106
mp 526 29636 3106
mp 29596 29623 29637
mp 29507 29592 29638
intro 29639
intro 29640
gen 29641
gen 29642
mp 29346 29503 29643
intro 29644
mp 29349 29355 29645
intro 29646
mp 29317 3106 29647
intro 29648
gen 29649
mp 29279 29300 29650
intro 29651
dne 29652
intro 29653
intro 29654
intro 29655
gen 29656
gen 29657
gen 29658
gen 29659
mp 567 29268 29660
intro 29661
mp 475 3106 3106
intro 29663
intro 29664
mp 483 3106 29665
intro 29666
dne 29667
mp 475 3106 29668
mp 481 3106 3106
intro 29670
intro 29671
mp 483 3106 29672
intro 29673
dne 29674
= 9656 2596
imp 29676 89
all 29677
imp 29678 89
= 28583 17
imp 29680 89
all 29681
+ 13102 127
= 2005 29683
imp 29684 89
all 29685
imp 29686 89
* 8 2590
+ 29688 112
= 9656 29689
spec 29685 8 3106
* 18 13097
+ 29692 127
= 10698 29693
* 5 2590
+ 29695 112
subst 10737 527 29696 3106 11695
* 17 13097
+ 29698 127
+ 29699 1
= 29700 29693
* 13097 5
= 1 29702
refl 28583
law 29704
subst 29703 28583 17 3106 29705
subst 3348 17 28583 29706 3664
+ 29699 29702
= 29708 1
* 1 19196
+ 16576 112
+ 19197 29711
+ 5 29712
+ 19725 29713
+ 29710 29714
+ 1 29715
= 1 29693
= 29693 1
+ 19197 16576
+ 5 29719
+ 19725 29720
+ 29710 29721
+ 1 29722
+ 29723 112
+ 19217 16578
+ 17 29725
+ 17320 29726
+ 20433 29727
+ 5 29728
+ 29729 127
= 29730 1
+ 29722 112
+ 1 29732
+ 29728 127
+ 5 29734
= 29735 8
= 29734 1
+ 29721 112
+ 29710 29738
+ 29727 127
+ 20433 29740
+ 20433 1
= 29741 29742
= 29740 1
+ 29720 112
+ 19725 29745
+ 29726 127
+ 17320 29747
+ 17320 1
= 29748 29749
= 29747 1
+ 29719 112
+ 5 29752
+ 29725 127
+ 17 29754
= 29755 25
+ 29725 1
+ 16578 1
+ 19217 29758
= 29757 29759
+ 19354 5
+ 29761 1
+ 19354 8
= 29762 29763
all 29764
spec 23 19197 3106
spec 29765 16576 29766
spec 29760 112 29767
refl 29753
law 29769
subst 29756 29752 29712 29768 29770
+ 29726 1
+ 17 29757
= 29772 29773
spec 8124 29719 8125
spec 29774 112 29775
subst 29751 29753 29713 29771 29776
refl 29746
law 29778
subst 29750 29745 29713 29777 29779
+ 29727 1
+ 17320 29772
= 29781 29782
+ 17322 5
+ 29784 1
+ 17322 8
= 29785 29786
all 29787
spec 23 19725 3106
spec 29788 29720 29789
spec 29783 112 29790
subst 29744 29746 29714 29780 29791
refl 29739
law 29793
subst 29743 29738 29714 29792 29794
+ 29728 1
+ 20433 29781
= 29796 29797
+ 20439 5
+ 29799 1
+ 20439 8
= 29800 29801
all 29802
spec 23 29710 3106
spec 29803 29721 29804
spec 29798 112 29805
subst 29737 29739 29715 29795 29806
refl 29733
law 29808
subst 29736 29732 29715 29807 29809
+ 29729 1
+ 5 29796
= 29811 29812
spec 23 1 3106
spec 22 29722 29814
spec 29813 112 29815
subst 29731 29733 29716 29810 29816
= 29693 11823
= 29692 1
+ 19196 379
+ 51 29820
* 13 29821
+ 19188 527
+ 51 29823
* 11890 29824
= 29825 1
+ 29710 19725
+ 1 29827
+ 29828 29720
+ 20433 17320
+ 5 29830
+ 29831 29726
= 29832 1
+ 29827 29720
+ 1 29834
+ 29830 29726
+ 5 29836
= 29837 8
+ 29830 1
+ 20433 29749
= 29839 29840
spec 29803 19725 29804
spec 29841 29720 29842
refl 29835
law 29844
subst 29838 29834 29722 29843 29845
+ 29831 1
+ 5 29839
= 29847 29848
spec 22 29827 29814
spec 29849 29720 29850
subst 29833 29835 29723 29846 29851
* 1 29821
* 5 29821
+ 29853 29854
* 5 29824
* 17 29824
+ 29856 29857
= 29858 1
+ 29828 29854
+ 29831 29857
= 29861 29847
= 29857 1
* 5 29820
+ 16391 29864
* 17 51
* 17 29823
+ 29866 29867
= 29868 1
+ 5 29864
+ 17 29867
= 29871 25
+ 19188 1
* 17 29873
+ 19217 70
= 29874 29875
spec 20381 19196 20382
spec 29876 379 29877
refl 29870
law 29879
subst 29872 29864 29719 29878 29880
+ 1 29867
= 29868 29882
spec 53 5 3106
refl 29865
law 29885
subst 29883 16391 5 29884 29886
subst 29869 29870 29720 29881 29887
* 17 231
+ 29866 70
= 29889 29890
spec 20381 51 20382
spec 29891 29820 29892
subst 29863 29865 29720 29888 29893
refl 29860
law 29895
subst 29862 29854 29720 29894 29896
+ 1 29857
= 29858 29898
= 29856 1
* 1 29820
+ 52 29901
* 5 29823
+ 16391 29903
= 29904 1
+ 1 29901
+ 5 29903
= 29907 8
* 5 29873
+ 20433 59
= 29909 29910
spec 74 1 3106
spec 73 19196 29912
spec 29911 379 29913
refl 29906
law 29915
subst 29908 29901 29827 29914 29916
+ 1 29903
= 29904 29918
refl 29902
law 29920
subst 29919 52 1 16394 29921
subst 29905 29906 29828 29917 29922
* 5 231
+ 16391 59
= 29924 29925
spec 73 51 29912
spec 29926 29820 29927
subst 29900 29902 29828 29923 29928
refl 29855
law 29930
subst 29899 29853 29828 29929 29931
subst 29859 29860 29829 29897 29932
* 11890 1
+ 59 70
= 29934 29935
spec 80 1 3106
spec 79 5 29937
spec 29936 29821 29938
subst 29826 29855 29829 29933 29939
subst 29826 29829 29723 29852 29940
* 13 2590
* 11890 13097
= 29943 29934
= 13097 1
+ 29820 51
+ 29823 51
= 29947 1
+ 19196 18336
+ 19188 231
+ 51 29873
= 29950 29951
+ 19219 8
+ 19219 1
+ 5 29954
= 29953 29955
all 29956
spec 34 19196 3106
spec 29957 51 29958
spec 29952 379 29959
+ 19196 18365
+ 19188 18239
= 29962 29873
refl 29961
law 29964
subst 29963 18365 18336 18366 29965
+ 29823 1
+ 19188 1275
= 29967 29968
+ 19219 5
+ 29970 1
= 29971 29953
all 29972
spec 23 19196 3106
spec 29973 379 29974
spec 29969 51 29975
subst 29948 29961 29949 29966 29976
subst 29948 29949 29821 29960 29977
s 29820
= 1 29947
+ 29820 0
s 29981
+ 29823 0
s 29983
= 29984 193
add0 29820
law 29986
refl 29982
law 29988
subst 29985 29981 29820 29987 29989
addS 29820 0
law 29991
subst 29948 29982 29979 29990 29992
refl 29946
law 29994
subst 29980 29946 29979 29993 29995
= 13097 193
= 13096 1
+ 51 127
* 29999 379
* 18336 527
= 30001 1
+ 379 19196
spec 11842 19196 11843
+ 6847 19196
+ 2692 19188
+ 1 19188
= 30006 30007
spec 56 379 3106
refl 30005
law 30010
subst 30008 6847 379 30009 30011
= 20388 20390
spec 18620 127 18621
spec 30013 379 30014
subst 30002 30005 30003 30012 30015
subst 30002 30003 29820 30004 30016
= 13096 16569
= 578 1
+ 127 51
spec 11873 51 11874
= 1 18365
= 18365 1
s 16218
= 18370 193
add0 127
law 30026
refl 30024
law 30028
subst 30025 16218 127 30027 30029
addS 127 0
law 30031
subst 30023 30024 576 30030 30032
refl 30020
law 30034
subst 30022 30020 576 30033 30035
subst 30019 30020 29999 30021 30036
refl 2589
law 30038
subst 30018 576 29999 30037 30039
subst 29998 30000 29820 30017 30040
refl 2590
law 30042
subst 29997 2589 29820 30041 30043
subst 29945 29979 29946 29996 30044
subst 29945 29946 29821 29978 30045
refl 29942
law 30047
subst 29944 2590 29821 30046 30048
= 29692 13102
refl 29688
law 30051
subst 30050 8 13 11949 30052
subst 29819 29942 29822 30049 30053
subst 29819 29822 29723 29941 30054
refl 29689
law 30056
subst 29818 29688 29723 30055 30057
subst 29718 29724 29716 29817 30058
subst 29717 29689 29716 30059 30057
+ 29713 29828
+ 16578 127
+ 19217 30062
+ 17 30063
+ 30064 29831
= 30065 1
+ 19725 29712
+ 29710 30067
+ 1 30068
+ 5 30069
+ 17320 30063
+ 20433 30071
+ 5 30072
+ 17 30073
= 30074 1
+ 5 30068
+ 1 30076
+ 17 30072
+ 5 30078
= 30079 8
= 30078 1
+ 5 30067
+ 29710 30082
+ 17 30071
+ 20433 30084
= 30085 29742
+ 17 29749
+ 17320 25
= 30087 30088
spec 8108 19725 8109
spec 30089 29712 30090
refl 30083
law 30092
subst 30086 30082 29714 30091 30093
+ 17 29742
+ 20433 25
= 30095 30096
spec 8108 29710 8109
spec 30097 30067 30098
subst 30081 30083 29715 30094 30099
refl 30077
law 30101
subst 30080 30076 29715 30100 30102
spec 32 30068 11830
subst 30075 30077 29716 30103 30104
+ 29712 29828
+ 5 30106
+ 30063 29831
+ 17 30108
= 30109 25
= 30108 1
+ 19725 29711
+ 29710 30112
+ 1 30113
+ 19197 30114
+ 17320 30062
+ 20433 30116
+ 5 30117
+ 19217 30118
= 30119 1
+ 19197 30113
+ 1 30121
+ 19217 30117
+ 5 30123
= 30124 8
= 30123 1
+ 19197 30112
+ 29710 30127
+ 19217 30116
+ 20433 30129
= 30130 29742
+ 19217 29749
+ 19217 1
+ 17320 30133
= 30132 30134
+ 19354 1
+ 5 30136
= 29763 30137
all 30138
spec 34 19197 3106
spec 30139 19725 30140
spec 30135 29711 30141
refl 30128
law 30143
subst 30131 30127 30067 30142 30144
+ 19217 29742
+ 20433 30133
= 30146 30147
spec 30139 29710 30140
spec 30148 30112 30149
subst 30126 30128 30068 30145 30150
refl 30122
law 30152
subst 30125 30121 30068 30151 30153
+ 19217 8
+ 5 30133
= 30155 30156
spec 30139 1 30140
spec 30157 30113 30158
subst 30120 30122 30069 30154 30159
+ 29711 29828
+ 19197 30161
+ 30062 29831
+ 19217 30163
= 30164 30133
= 30163 1
+ 19725 112
+ 29710 30167
+ 1 30168
+ 16576 30169
+ 17320 127
+ 20433 30171
+ 5 30172
+ 16578 30173
= 30174 1
+ 16576 30168
+ 1 30176
+ 16578 30172
+ 5 30178
= 30179 8
= 30178 1
+ 16576 30167
+ 29710 30182
+ 16578 30171
+ 20433 30184
= 30185 29742
+ 16578 29749
+ 17320 29758
= 30187 30188
+ 18649 8
+ 5 18665
= 30190 30191
all 30192
spec 34 16576 3106
spec 30193 19725 30194
spec 30189 112 30195
refl 30183
law 30197
subst 30186 30182 30112 30196 30198
+ 16578 29742
+ 20433 29758
= 30200 30201
spec 30193 29710 30194
spec 30202 30167 30203
subst 30181 30183 30113 30199 30204
refl 30177
law 30206
subst 30180 30176 30113 30205 30207
+ 16578 8
+ 5 29758
= 30209 30210
spec 30193 1 30194
spec 30211 30168 30212
subst 30175 30177 30114 30208 30213
+ 112 29828
+ 16576 30215
+ 127 29831
+ 16578 30217
= 30218 29758
= 30217 1
+ 112 29827
+ 1 30221
+ 127 29830
+ 5 30223
= 30224 8
= 30223 1
+ 112 19725
+ 29710 30227
+ 127 17320
+ 20433 30229
= 30230 29742
= 128 11823
spec 15 112 3106
spec 30232 19725 30233
refl 30228
law 30235
subst 30231 30227 30167 30234 30236
+ 127 29742
+ 20433 128
= 30238 30239
all 11915
spec 34 112 3106
spec 30241 29710 30242
spec 30240 19725 30243
subst 30226 30228 30168 30237 30244
refl 30222
law 30246
subst 30225 30221 30168 30245 30247
spec 30241 1 30242
spec 10623 29827 30249
subst 30220 30222 30169 30248 30250
refl 30216
law 30252
subst 30219 30215 30169 30251 30253
+ 30062 1
+ 16578 128
= 30255 30256
+ 18649 5
+ 30258 1
= 30259 30190
all 30260
spec 23 16576 3106
spec 30261 112 30262
spec 30257 29828 30263
subst 30166 30216 30170 30254 30264
subst 30166 30170 30114 30214 30265
refl 30162
law 30267
subst 30165 30161 30114 30266 30268
+ 30063 1
+ 19217 30255
= 30270 30271
spec 29765 29711 29766
spec 30272 29828 30273
subst 30111 30162 30115 30269 30274
subst 30111 30115 30069 30160 30275
refl 30107
law 30277
subst 30110 30106 30069 30276 30278
+ 30064 1
+ 17 30270
= 30280 30281
spec 8124 29712 8125
spec 30282 29828 30283
subst 30066 30107 30070 30279 30284
subst 30066 30070 29716 30105 30285
+ 29713 28583
+ 30064 29702
= 30288 30280
= 29702 1
* 29821 1
* 29824 5
= 30292 1
* 29820 1
+ 55 30294
* 29823 5
+ 734 30296
= 30297 1
+ 1 30294
+ 5 30296
= 30300 8
= 30296 1
* 19196 1
+ 30303 19733
* 19188 5
+ 30305 17328
= 30306 1
+ 29710 19733
+ 20433 17328
= 30309 29742
refl 30308
law 30311
subst 30310 19733 19725 19738 30312
= 30306 20397
= 30305 1
* 127 19725
* 379 17320
= 30317 1
* 19774 379
* 16576 1
* 5 19733
= 30320 30321
spec 85 127 19730
spec 30322 379 30323
* 19696 379
* 16589 527
= 30326 16569
= 19733 19725
spec 66 127 3106
spec 30328 1 30329
refl 30325
law 30331
subst 30327 19696 19774 30330 30332
= 1 30326
spec 20112 1 20113
spec 19680 379 30335
subst 30334 30325 30316 30336 30332
subst 30318 30325 30319 30333 30337
subst 30318 30319 29710 30324 30338
* 127 19733
* 379 17328
= 30341 19733
refl 30340
law 30343
subst 30342 19733 19725 19738 30344
spec 20605 1 20606
subst 30315 30340 30316 30345 30346
subst 30315 30316 29710 30339 30347
refl 30304
law 30349
subst 30314 30303 29710 30348 30350
subst 30307 30308 29827 30313 30351
* 29823 1
+ 20603 16543
= 30353 30354
* 29970 1
+ 20629 59
= 30356 30357
all 30358
spec 80 19196 3106
spec 30359 379 30360
spec 30355 1 30361
subst 30302 30304 29827 30352 30362
refl 30299
law 30364
subst 30301 30294 29827 30363 30365
+ 1 30296
= 30297 30367
refl 30295
law 30369
subst 30368 55 1 20399 30370
subst 30298 30299 29828 30366 30371
* 29824 1
+ 55 30353
= 30373 30374
spec 18620 29820 18621
spec 30375 1 30376
subst 30293 30295 29828 30372 30377
= 29702 64
subst 30379 2590 29821 30046 29705
subst 30290 30291 29828 30378 30380
refl 30287
law 30382
subst 30289 28583 29828 30381 30383
+ 1 29702
= 29708 30385
= 29699 1
= 29699 11823
= 29698 1
= 29698 70
refl 29695
law 30391
subst 30390 2590 29821 30046 30392
subst 30389 29854 29720 29894 30393
refl 29696
law 30395
subst 30388 29695 29720 30394 30396
subst 30387 29745 29713 29777 30397
+ 29696 28583
refl 30399
law 30400
subst 30386 29696 29713 30398 30401
subst 29709 30287 30061 30384 30402
subst 29709 30061 29716 30286 30403
subst 29709 29716 29689 30060 30404
subst 29701 28583 17 29707 30405
subst 29694 29696 527 29697 30406
mp 29690 29691 30407
intro 30408
mp 29687 3106 30409
intro 30410
gen 30411
mp 29682 3106 30412
intro 30413
dne 30414
mp 29679 3106 30415
intro 30416
gen 30417
mp 480 29675 30418
intro 30419
dne 30420
mp 494 29669 30421
intro 30422
intro 30423
intro 30424
gen 30425
gen 30426
gen 30427
gen 30428
gen 30429
mp 504 29662 30430
intro 30431
+ 21031 17
* 681 30433
+ 112 30434
= 30435 1
* 1 16561
* 112 112
* 17 30438
* 1 30439
+ 17 16561
+ 5 30441
+ 30440 30442
+ 30437 30443
+ 19184 30444
+ 64 30445
* 5 30433
+ 30447 112
* 30448 576
+ 30449 17
= 1 30450
= 30450 1
+ 30440 30441
+ 30437 30453
+ 19184 30454
+ 64 30455
+ 30456 5
* 112 127
* 5 30458
* 127 127
* 112 30460
* 5 30461
+ 112 30458
+ 30462 30463
+ 30459 30464
+ 19230 30465
+ 16559 30466
+ 30467 17
= 30468 1
+ 30455 5
+ 64 30470
+ 30466 17
+ 16559 30472
= 30473 19949
= 30472 1
+ 30454 5
+ 19184 30476
+ 30465 17
+ 19230 30478
= 30479 19259
= 30478 1
+ 30453 5
+ 30437 30482
+ 30464 17
+ 30459 30484
+ 30459 1
= 30485 30486
= 30484 1
+ 30441 5
+ 30440 30489
+ 30463 17
+ 30462 30491
+ 30462 1
= 30492 30493
= 30491 1
+ 5 16561
+ 17 30496
+ 112 25
+ 17 113
= 30498 30499
spec 10624 5 10625
spec 30500 16561 30501
+ 17 19927
+ 30458 17
+ 112 30504
= 30505 113
+ 30458 1
+ 1 30458
= 30507 30508
spec 15 16561 3106
spec 30509 5 30510
refl 30503
law 30512
subst 30506 19927 30496 30511 30513
+ 30463 1
+ 112 30507
= 30515 30516
spec 10644 16561 10645
spec 30517 5 30518
subst 30495 30503 30497 30514 30519
subst 30495 30497 30442 30502 30520
refl 30490
law 30522
subst 30494 30489 30442 30521 30523
+ 30464 1
+ 30462 30515
= 30525 30526
* 379 379
* 127 30528
* 17 30529
+ 30530 5
+ 30531 1
+ 30530 8
= 30532 30533
all 30534
spec 23 30440 3106
spec 30535 30441 30536
spec 30527 5 30537
subst 30488 30490 30443 30524 30538
refl 30483
law 30540
subst 30487 30482 30443 30539 30541
+ 30465 1
+ 30459 30525
= 30543 30544
* 17 19196
+ 30546 5
+ 30547 1
+ 30546 8
= 30548 30549
all 30550
spec 23 30437 3106
spec 30551 30453 30552
spec 30545 5 30553
subst 30481 30483 30444 30542 30554
refl 30477
law 30556
subst 30480 30476 30444 30555 30557
+ 30466 1
+ 19230 30543
= 30559 30560
spec 19635 30454 19636
spec 30561 5 30562
subst 30475 30477 30445 30558 30563
refl 30471
law 30565
subst 30474 30470 30445 30564 30566
+ 30467 1
+ 16559 30559
= 30568 30569
spec 20857 30455 20858
spec 30570 5 30571
subst 30469 30471 30446 30567 30572
= 30450 42
= 30449 1
+ 30437 17
+ 64 30576
* 30577 4067
+ 30459 112
+ 16559 30579
* 30580 29999
= 30581 1
+ 64 19184
+ 30583 30454
+ 16559 19230
+ 30585 1
+ 16559 19259
= 30586 30587
spec 20857 19184 20858
spec 30588 30454 30589
* 64 4067
* 30576 4067
+ 30591 30592
* 16559 29999
* 30579 29999
+ 30594 30595
= 30596 1
+ 30583 30592
+ 30585 30595
= 30599 30586
= 30595 1
+ 30437 30440
+ 30602 30441
+ 30459 30462
+ 30604 1
+ 30459 30493
= 30605 30606
spec 30551 30440 30552
spec 30607 30441 30608
* 30437 4067
* 17 4067
+ 30610 30611
* 30459 29999
* 112 29999
+ 30613 30614
= 30615 1
+ 30602 30611
+ 30604 30614
= 30618 30605
= 30614 1
+ 29866 16561
* 112 51
+ 30622 30458
= 30623 30508
spec 53 17 3106
refl 30621
law 30626
subst 30624 29866 17 30625 30627
* 112 231
+ 30622 253
= 30629 30630
* 127 8
* 127 5
+ 30633 19696
= 30632 30634
all 30635
spec 74 17 3106
spec 30636 51 30637
spec 30631 112 30638
subst 30620 30621 30441 30628 30639
refl 30617
law 30641
subst 30619 30611 30441 30640 30642
+ 1 30614
= 30615 30644
= 30613 1
* 30437 51
* 30437 112
+ 30647 30648
* 30459 51
* 30459 127
+ 30650 30651
= 30652 1
+ 30437 30648
+ 30459 30651
= 30655 30486
= 30651 1
* 16561 112
* 1 30658
* 30458 127
* 5 30660
= 30661 59
* 30458 1
* 112 19696
= 30663 30664
* 30633 1
* 127 59
= 30666 30667
all 30668
spec 86 17 3106
spec 30669 112 30670
spec 30665 112 30671
refl 30659
law 30673
subst 30662 30658 30439 30672 30674
* 30459 1
* 5 30663
= 30676 30677
spec 85 16561 19730
spec 30678 112 30679
subst 30657 30659 30440 30675 30680
refl 30654
law 30682
subst 30656 30648 30440 30681 30683
+ 1 30651
= 30652 30685
spec 53 30437 3106
refl 30649
law 30688
subst 30686 30647 30437 30687 30689
subst 30653 30654 30602 30684 30690
* 30459 231
+ 30650 30676
= 30692 30693
* 30546 8
* 30546 5
* 30546 1
+ 30696 30697
= 30695 30698
all 30699
spec 74 30437 3106
spec 30700 51 30701
spec 30694 112 30702
subst 30646 30649 30602 30691 30703
refl 30612
law 30705
subst 30645 30610 30602 30704 30706
subst 30616 30617 30603 30643 30707
* 30579 1
+ 30676 253
= 30709 30710
* 30547 1
+ 30697 59
= 30712 30713
all 30714
spec 80 30437 3106
spec 30715 17 30716
spec 30711 4067 30717
subst 30601 30612 30603 30708 30718
subst 30601 30603 30454 30609 30719
refl 30598
law 30721
subst 30600 30592 30454 30720 30722
+ 1 30595
= 30596 30724
= 30594 1
* 64 51
+ 30727 19874
* 16559 51
+ 30729 19877
= 30730 1
+ 64 19874
+ 16559 19877
= 30733 19949
refl 30732
law 30735
subst 30734 19874 19184 19919 30736
+ 1 19877
= 30730 30738
spec 53 64 3106
refl 30728
law 30741
subst 30739 30727 64 30740 30742
subst 30731 30732 30583 30737 30743
* 16559 231
+ 30729 19915
= 30745 30746
spec 20820 51 20821
spec 30747 112 30748
subst 30726 30728 30583 30744 30749
refl 30593
law 30751
subst 30725 30591 30583 30750 30752
subst 30597 30598 30584 30723 30753
* 30580 1
+ 19915 30709
= 30755 30756
spec 19931 30576 19932
spec 30757 4067 30758
subst 30582 30593 30584 30754 30759
subst 30582 30584 30456 30590 30760
* 30577 298
* 30580 576
= 30763 30755
= 576 1
spec 30232 51 30233
= 1 30020
= 30020 1
= 30024 193
add0 112
law 30770
refl 10708
law 30772
subst 30769 10707 112 30771 30773
addS 112 0
law 30775
subst 30768 10708 298 30774 30776
refl 10702
law 30778
subst 30767 10702 298 30777 30779
subst 30765 10702 4067 30766 30780
refl 30762
law 30782
subst 30764 298 4067 30781 30783
* 1 576
= 30449 30785
= 30448 1
+ 64 30437
+ 30788 17
+ 16559 30459
+ 30790 1
+ 16559 30486
= 30791 30792
spec 20857 30437 20858
spec 30793 17 30794
= 30448 10698
= 30447 1
* 1 30496
* 5 25
+ 16559 59
= 30799 30800
spec 73 5 29912
spec 30801 16561 30802
= 30447 59
= 30433 1
= 30433 42
= 19696 19774
spec 66 112 3106
spec 30807 17 30808
refl 460
law 30810
subst 30806 363 16561 30809 30811
subst 30805 19927 30496 30511 30812
refl 463
law 30814
subst 30804 460 30496 30813 30815
subst 30797 30798 30788 30803 30816
refl 464
law 30818
subst 30796 463 30788 30817 30819
subst 30787 30789 30577 30795 30820
refl 465
law 30822
subst 30786 464 30577 30821 30823
subst 30575 30762 30578 30784 30824
subst 30575 30578 30456 30761 30825
refl 466
law 30827
subst 30574 465 30456 30826 30828
subst 30452 30457 30446 30573 30829
subst 30451 466 30446 30830 30828
+ 30440 30496
+ 30437 30832
+ 19184 30833
+ 64 30834
+ 17 30835
+ 17 30458
+ 30462 30837
+ 30459 30838
+ 19230 30839
+ 16559 30840
+ 112 30841
= 30842 1
+ 17 30834
+ 64 30844
+ 112 30840
+ 16559 30846
= 30847 19949
= 30846 1
+ 17 30833
+ 19184 30850
+ 112 30839
+ 19230 30852
= 30853 19259
= 30852 1
+ 17 30832
+ 30437 30856
+ 112 30838
+ 30459 30858
= 30859 30486
= 30858 1
+ 30440 30497
+ 112 30837
+ 30462 30863
= 30864 30493
refl 30862
law 30866
subst 30865 30497 30442 30502 30867
+ 112 30493
+ 30462 113
= 30869 30870
spec 10624 30440 10625
spec 30871 30496 30872
subst 30861 30862 30443 30868 30873
refl 30857
law 30875
subst 30860 30856 30443 30874 30876
+ 112 30486
+ 30459 113
= 30878 30879
spec 10624 30437 10625
spec 30880 30832 30881
subst 30855 30857 30444 30877 30882
refl 30851
law 30884
subst 30854 30850 30444 30883 30885
+ 112 19259
+ 19230 113
= 30887 30888
spec 10624 19184 10625
spec 30889 30833 30890
subst 30849 30851 30445 30886 30891
refl 30845
law 30893
subst 30848 30844 30445 30892 30894
+ 112 19949
+ 16559 113
= 30896 30897
spec 10624 64 10625
spec 30898 30834 30899
subst 30843 30845 30446 30895 30900
= 30435 113
= 30434 1
+ 1 16593
+ 51 30904
* 30905 30496
+ 5 19194
+ 51 30907
* 30908 30837
= 30909 1
+ 19184 30602
+ 64 30911
+ 30496 30912
+ 19230 30604
+ 16559 30914
+ 30837 30915
= 30916 1
+ 30440 16561
+ 30437 30918
+ 19184 30919
+ 64 30920
+ 5 30921
+ 30462 30458
+ 30459 30923
+ 19230 30924
+ 16559 30925
+ 17 30926
= 30927 1
+ 5 30920
+ 64 30929
+ 17 30925
+ 16559 30931
= 30932 19949
= 30931 1
+ 5 30919
+ 19184 30935
+ 17 30924
+ 19230 30937
= 30938 19259
= 30937 1
+ 5 30918
+ 30437 30941
+ 17 30923
+ 30459 30943
= 30944 30486
+ 17 30493
+ 30462 25
= 30946 30947
spec 8108 30440 8109
spec 30948 16561 30949
refl 30942
law 30951
subst 30945 30941 30832 30950 30952
+ 17 30486
+ 30459 25
= 30954 30955
spec 8108 30437 8109
spec 30956 30918 30957
subst 30940 30942 30833 30953 30958
refl 30936
law 30960
subst 30939 30935 30833 30959 30961
+ 17 19259
+ 19230 25
= 30963 30964
spec 8108 19184 8109
spec 30965 30919 30966
subst 30934 30936 30834 30962 30967
refl 30930
law 30969
subst 30933 30929 30834 30968 30970
+ 17 19949
+ 16559 25
= 30972 30973
spec 8108 64 8109
spec 30974 30920 30975
subst 30928 30930 30835 30971 30976
+ 16561 30912
+ 5 30978
+ 30458 30915
+ 17 30980
= 30981 25
= 30980 1
+ 16561 30911
+ 64 30984
+ 30458 30914
+ 16559 30986
= 30987 19949
= 30986 1
+ 16561 30602
+ 19184 30990
+ 30458 30604
+ 19230 30992
= 30993 19259
= 30992 1
+ 16561 30440
+ 30437 30996
+ 30458 30462
+ 30459 30998
= 30999 30486
spec 30509 30440 30510
refl 30997
law 31002
subst 31000 30996 30918 31001 31003
+ 30458 30486
+ 30459 30507
= 31005 31006
+ 19196 8
+ 19196 1
+ 5 31009
= 31008 31010
all 31011
spec 34 16561 3106
spec 31012 30437 31013
spec 31007 30440 31014
subst 30995 30997 30919 31004 31015
refl 30991
law 31017
subst 30994 30990 30919 31016 31018
+ 30458 19259
+ 19230 30507
= 31020 31021
spec 31012 19184 31013
spec 31022 30602 31023
subst 30989 30991 30920 31019 31024
refl 30985
law 31026
subst 30988 30984 30920 31025 31027
+ 30458 19949
+ 16559 30507
= 31029 31030
spec 31012 64 31013
spec 31031 30911 31032
subst 30983 30985 30921 31028 31033
refl 30979
law 31035
subst 30982 30978 30921 31034 31036
+ 30837 1
+ 17 30507
= 31038 31039
spec 8124 16561 8125
spec 31040 30912 31041
subst 30917 30979 30922 31037 31042
subst 30917 30922 30835 30977 31043
* 51 30496
* 30904 30496
+ 31045 31046
* 51 30837
* 30907 30837
+ 31048 31049
= 31050 1
+ 30496 31046
+ 30837 31049
= 31053 31038
= 31049 1
+ 19184 30440
+ 30788 31056
+ 19230 30462
+ 30790 31058
= 31059 1
+ 30437 31056
+ 64 31061
+ 30459 31058
+ 16559 31063
= 31064 19949
+ 30459 19259
+ 19230 30486
= 31066 31067
+ 30546 1
+ 5 31069
= 30549 31070
all 31071
spec 34 30437 3106
spec 31072 19184 31073
spec 31068 30440 31074
refl 31062
law 31076
subst 31065 31061 30911 31075 31077
spec 30793 31056 30794
subst 31060 31062 30912 31078 31079
* 16593 30496
+ 30798 31081
* 5 30837
* 19194 30837
+ 31083 31084
= 31085 1
+ 30788 31081
+ 30790 31084
= 31088 30791
= 31084 1
* 16593 5
* 16593 16561
+ 31091 31092
* 19194 17
* 19194 30458
+ 31094 31095
= 31096 1
+ 19184 31092
+ 19230 31095
= 31099 19259
= 31095 1
* 112 16561
* 1 31102
* 127 30458
* 5 31104
= 31105 59
= 31104 1
* 363 112
* 21031 127
= 31109 19774
refl 31108
law 31111
subst 31110 363 16561 30809 31112
= 1 31109
* 21031 1
* 127 253
= 31115 31116
spec 19681 17 19682
spec 31117 112 31118
subst 31114 31108 31102 31119 31112
subst 31107 31108 30658 31113 31120
subst 31107 30658 30439 30672 31121
refl 31103
law 31123
subst 31106 31102 30439 31122 31124
* 19194 1
* 5 19696
= 31126 31127
spec 85 112 19730
spec 31128 16561 31129
subst 31101 31103 30440 31125 31130
refl 31098
law 31132
subst 31100 31092 30440 31131 31133
+ 1 31095
= 31096 31135
= 31094 1
* 1 148
* 5 146
= 31139 59
spec 30807 5 30808
refl 31138
law 31142
subst 31140 148 19183 31141 31143
spec 31128 5 31129
subst 31137 31138 19184 31144 31145
refl 31093
law 31147
subst 31136 31091 19184 31146 31148
subst 31097 31098 31056 31134 31149
* 19194 25
+ 31094 31126
= 31151 31152
* 16554 8
* 16554 5
* 16554 1
+ 31155 31156
= 31154 31157
all 31158
spec 74 16593 3106
spec 31159 5 31160
spec 31153 16561 31161
subst 31090 31093 31056 31150 31162
refl 31087
law 31164
subst 31089 31081 31056 31163 31165
+ 1 31084
= 31085 31167
refl 31082
law 31169
subst 31168 30798 30788 30803 31170
subst 31086 31087 31057 31166 31171
* 30907 1
+ 59 31126
= 31173 31174
spec 79 16593 29937
spec 31175 30496 31176
subst 31055 31082 31057 31172 31177
subst 31055 31057 30912 31080 31178
refl 31052
law 31180
subst 31054 31046 30912 31179 31181
+ 1 31049
= 31050 31183
= 31048 1
* 51 16561
+ 734 31186
* 51 30458
+ 3497 31188
= 31189 1
+ 5 31186
+ 17 31188
= 31192 25
spec 56 16561 3106
refl 31191
law 31195
subst 31193 31186 16561 31194 31196
+ 1 31188
= 31189 31198
refl 31187
law 31200
subst 31199 734 5 20018 31201
subst 31190 31191 30496 31197 31202
* 51 25
+ 3497 55
= 31204 31205
spec 19851 5 19852
spec 31206 16561 31207
subst 31185 31187 30496 31203 31208
refl 31047
law 31210
subst 31184 31045 30496 31209 31211
subst 31051 31052 30913 31182 31212
* 30908 1
+ 55 31173
= 31214 31215
spec 18620 30904 18621
spec 31216 30496 31217
subst 30910 31047 30913 31213 31218
subst 30910 30913 30835 31044 31219
* 30905 460
* 30908 30433
= 31222 31214
refl 31221
law 31224
subst 31223 460 30496 30813 31225
* 1 30433
= 30434 31227
= 681 1
+ 30904 51
+ 30907 51
= 31231 1
+ 51 16593
+ 1 31233
+ 5 231
= 31235 6738
spec 34 1 3106
spec 33 51 31237
spec 31236 16593 31238
+ 16593 51
+ 1 31240
+ 19194 51
+ 5 31242
= 31243 8
+ 19194 1
+ 1 19194
= 31245 31246
spec 15 16593 3106
spec 31247 51 31248
refl 31241
law 31250
subst 31244 31240 31233 31249 31251
+ 30907 1
+ 5 31245
= 31253 31254
spec 22 16593 29814
spec 31255 51 31256
subst 31232 31241 31234 31252 31257
subst 31232 31234 30905 31239 31258
s 30904
= 1 31231
+ 30904 0
s 31262
+ 30907 0
s 31264
= 31265 193
add0 30904
law 31267
refl 31263
law 31269
subst 31266 31262 30904 31268 31270
addS 30904 0
law 31272
subst 31232 31263 31260 31271 31273
refl 31230
law 31275
subst 31261 31230 31260 31274 31276
= 681 193
= 583 1
* 4067 1
* 29999 5
= 31281 1
+ 55 253
+ 734 30633
= 31284 1
+ 1 253
+ 5 30633
= 31287 8
spec 30807 1 30808
refl 31286
law 31290
subst 31288 253 16593 31289 31291
+ 1 30633
= 31284 31293
refl 31283
law 31295
subst 31294 55 1 20399 31296
subst 31285 31286 30904 31292 31297
* 29999 1
+ 55 19696
= 31299 31300
spec 18620 112 18621
spec 31301 1 31302
subst 31282 31283 30904 31298 31303
= 583 64
refl 303
law 31306
subst 31305 298 4067 30781 31307
subst 31279 31280 30904 31304 31308
refl 459
law 31310
subst 31278 303 30904 31309 31311
subst 31229 31260 31230 31277 31312
subst 31229 31230 30905 31259 31313
refl 461
law 31315
subst 31228 459 30905 31314 31316
subst 30903 31221 30906 31226 31317
subst 30903 30906 30835 31220 31318
refl 462
law 31320
subst 30902 461 30835 31319 31321
subst 30436 30836 30446 30901 31322
subst 30436 30446 466 30831 31323
gen 31324
gen 31325
gen 31326
gen 31327
mp 471 30432 31328
intro 31329
imp 438 29275
all 31331
imp 31332 89
all 31333
imp 31334 89
imp 204 31335
all 31336
spec 31336 1 3106
spec 92 1 3106
mp 92 31338 31339
intro 31340
imp 302 29275
all 31342
imp 31343 89
all 31344
imp 31345 89
imp 394 31346
imp 31336 31347
all 31348
imp 1401 449
all 31350
imp 31351 89
all 31352
imp 31353 89
imp 97 31354
ind 31336
* 6 112
s 31357
* 31358 1
* 318 0
s 31360
= 31359 31361
imp 31362 89
all 31363
imp 31364 89
imp 1401 31365
all 31366
spec 31352 0 3106
spec 181 1 3106
imp 97 186
imp 752 31370
all 23962
spec 125 193 3106
spec 31372 0 31373
spec 31371 1 31374
mp 1401 31375 3106
mp 97 31376 14169
mp 180 31369 31377
intro 31378
dne 31379
intro 31380
gen 31381
mp 31367 31368 31382
intro 31383
intro 31384
mp 31355 31356 31385
spec 12313 5 12315
mp 102 31387 12317
mp 394 31388 3106
mp 204 3106 31389
* 13097 17
s 31391
= 29283 31392
imp 31393 89
all 31394
imp 31395 89
imp 15955 31396
all 31397
imp 31398 89
all 31399
imp 31400 89
* 399 5
= 31402 29472
imp 31403 89
all 31404
imp 31405 89
imp 31406 89
all 31407
* 529 5
= 31409 29483
imp 31410 89
all 31411
imp 31412 89
imp 31413 89
all 31414
imp 31415 89
imp 15915 31416
imp 15748 31417
imp 28118 31418
imp 28111 31419
imp 27703 28165
imp 244 31421
all 31422
* 700 5
s 29508
= 31424 31425
imp 31426 89
all 31427
imp 31428 89
imp 31429 89
all 31430
imp 31431 89
imp 394 31432
imp 14262 31433
imp 31423 31434
imp 28161 31435
all 31436
= 231 534
imp 31438 89
all 31439
imp 31440 89
= 59 705
imp 31442 89
all 31443
imp 31444 89
imp 378 31445
imp 244 31446
all 31447
* 789 5
* 5540 1
s 31450
= 31449 31451
imp 31452 89
all 31453
imp 31454 89
imp 31455 89
all 31456
imp 31457 89
imp 394 31458
imp 390 31459
imp 31448 31460
imp 31441 31461
all 31462
all 31463
spec 415 112 3106
spec 31464 17 31465
spec 31437 17 31466
spec 31420 5 31467
mp 374 31468 3106
mp 386 31469 3106
spec 92 17 3106
mp 15696 31470 31471
mp 811 31472 3106
= 7 578
imp 31474 89
all 31475
imp 31476 89
* 29598 17
s 31478
= 29630 31479
imp 31480 89
all 31481
imp 31482 89
imp 31477 31483
all 31484
imp 31485 89
all 31486
imp 31487 89
= 7 844
imp 31489 89
all 31490
imp 31491 89
* 28359 1
* 28390 17
s 31494
= 31493 31495
imp 31496 89
all 31497
imp 31498 89
imp 31492 31499
all 31500
imp 31501 89
all 31502
imp 31503 89
* 127 31479
+ 31505 17
* 29598 31506
s 31507
= 29630 31508
imp 31509 89
all 31510
imp 31511 89
imp 31477 31512
all 31513
* 17 29472
+ 31515 1
spec 31502 31516 3106
* 789 1
= 31518 5
imp 31519 89
all 31520
imp 31521 89
s 29702
* 29331 31523
* 112 31523
+ 31525 5
* 13097 31526
s 31527
= 1 31508
* 29598 1
s 31530
* 127 31531
+ 31532 1
* 29598 31533
s 31534
* 29600 31531
= 31535 31536
* 28390 1
s 31538
* 5 31539
+ 31540 1
* 28390 31541
s 31542
* 28390 5
s 31544
* 31545 31539
= 31543 31546
all 31547
spec 426 13097 3106
spec 31548 112 31549
spec 31537 5 31550
refl 31528
law 31552
subst 31529 31528 31524 31551 31553
imp 11699 89
* 29600 31479
= 29630 31556
imp 31557 89
all 31558
imp 31559 89
* 28390 379
s 31561
= 31518 31562
imp 31563 89
all 31564
imp 31565 89
* 31562 5
= 31518 31567
imp 31568 89
all 31569
imp 31570 89
imp 31566 31571
= 29552 17
imp 31573 89
all 31574
imp 31575 89
= 29552 69
imp 31577 89
all 31578
imp 31579 89
imp 31576 31580
all 31581
* 193 527
s 31583
spec 264 31584 3106
spec 31582 29331 31585
spec 31572 31523 31586
= 7 379
imp 31588 89
all 31589
imp 31590 89
= 31493 31562
imp 31592 89
all 31593
imp 31594 89
imp 29627 31595
spec 31596 1 3106
spec 209 127 29226
spec 267 1 3106
spec 266 127 31599
mp 31477 31600 3106
mp 15035 31598 31601
mp 31555 31602 3106
mp 31591 31597 31603
mp 29634 31587 31604
mp 31560 3106 31605
intro 31606
* 28390 112
s 31608
* 31562 31609
= 31493 31610
imp 31611 89
all 31612
imp 31613 89
subst 6786 1 127 3106 8054
* 844 705
s 31616
* 31617 1
= 31618 5
imp 31619 89
all 31620
imp 31621 89
* 31523 29331
= 1 31556
* 29600 1
* 1 29600
= 31625 31626
spec 66 29331 3106
spec 31627 31523 31628
refl 31524
law 31630
subst 31624 31524 31623 31629 31631
* 24728 1
= 31633 31479
imp 31634 89
all 31635
imp 31636 89
= 31618 31609
imp 31638 89
all 31639
imp 31640 89
* 31609 5
= 31618 31642
imp 31643 89
all 31644
imp 31645 89
imp 31641 31646
* 1000 794
s 31648
* 31649 1
= 31650 17
imp 31651 89
all 31652
imp 31653 89
= 31650 69
imp 31655 89
all 31656
imp 31657 89
imp 31654 31658
all 31659
spec 264 24676 3106
spec 31660 31523 31661
spec 31647 29331 31662
* 24676 17
= 31664 31523
spec 31635 17 3106
mp 31665 31666 3106
intro 31667
mp 31637 31663 31668
subst 31622 31623 31524 31632 31669
subst 31614 127 1 31615 31670
mp 31560 3106 31671
intro 31672
mp 31555 31607 31673
intro 31674
dne 31675
subst 31522 31524 31528 31554 31676
intro 31677
gen 31678
mp 31514 31517 31679
intro 31680
mp 31504 3106 31681
intro 31682
gen 31683
mp 31405 3106 31684
intro 31685
dne 31686
mp 31488 3106 31687
intro 31688
gen 31689
mp 31408 31473 31690
intro 31691
dne 31692
mp 31401 3106 31693
intro 31694
gen 31695
mp 31334 31390 31696
intro 31697
dne 31698
intro 31699
intro 31700
gen 31701
mp 31349 31386 31702
mp 31337 31341 31703
intro 31704
intro 31705
gen 31706
gen 31707
mp 458 31330 31708
intro 31709
s 148
* 17 31711
+ 31712 5
* 112 31713
s 31714
= 31715 1
* 17 17
* 5 31717
* 1 31718
+ 19960 16559
+ 31719 31720
+ 51 31721
s 363
* 31723 31711
= 1 31724
= 31724 1
+ 51 16559
+ 51 19960
* 31727 31728
+ 51 16561
+ 51 19183
* 31730 31731
= 31732 1
+ 31719 16559
+ 31728 31734
* 5 30439
+ 31736 16561
+ 31731 31737
= 31738 1
+ 19960 31734
+ 51 31740
+ 19183 31737
+ 51 31742
= 31743 231
+ 31736 1
+ 19183 31745
+ 19183 1
+ 31736 31747
= 31746 31748
+ 19229 8
+ 19229 1
+ 5 31751
= 31750 31752
all 31753
spec 34 19960 3106
spec 31754 31719 31755
spec 31749 16559 31756
refl 31741
law 31758
subst 31744 31740 31721 31757 31759
+ 31731 1
+ 51 31747
= 31761 31762
spec 6740 19960 6741
spec 31763 31734 31764
subst 31739 31741 31722 31760 31765
* 51 31728
* 16559 31728
+ 31767 31768
* 51 31731
* 16561 31731
+ 31770 31771
= 31772 1
+ 31728 31768
+ 31731 31771
= 31775 31761
= 31771 1
+ 16559 31719
+ 16561 1
+ 1 16561
= 31779 31780
spec 15 16559 3106
spec 31781 31719 31782
* 16559 19960
+ 30729 31784
* 16561 51
* 16561 19183
+ 31786 31787
= 31788 1
+ 16559 31784
+ 16561 31787
= 31791 31779
= 31787 1
* 1 31717
* 5 31794
* 5 30438
* 17 31796
= 31797 1
* 64 31717
spec 19917 31717 19918
* 59 31717
* 69 30438
* 1 30438
= 31802 31803
refl 31801
law 31805
subst 31804 59 64 19963 31806
= 1 31802
spec 84 31717 19968
subst 31808 31801 31795 31809 31806
subst 31798 31801 31799 31807 31810
subst 31798 31799 31719 31800 31811
* 17 19960
* 5 31813
* 112 19183
* 17 31815
= 31816 70
= 31815 1
* 19960 17
* 19183 1
* 5 253
= 31820 31821
spec 85 17 19730
spec 31822 17 31823
* 70 17
* 148 112
= 31826 16593
spec 16616 1 16617
refl 31825
law 31829
subst 31827 70 19960 31828 31830
= 1 31826
spec 30669 1 30670
spec 16584 17 31833
subst 31832 31825 31813 31834 31830
subst 31818 31825 31819 31831 31835
subst 31818 31819 31794 31824 31836
refl 31814
law 31838
subst 31817 31813 31794 31837 31839
spec 16627 19960 16628
subst 31793 31814 31795 31840 31841
subst 31793 31795 31719 31812 31842
refl 31790
law 31844
subst 31792 31784 31719 31843 31845
+ 1 31787
= 31788 31847
spec 53 16559 3106
refl 31785
law 31850
subst 31848 30729 16559 31849 31851
subst 31789 31790 31778 31846 31852
* 16561 231
+ 31786 16625
= 31854 31855
* 30458 8
* 30458 5
+ 31858 30663
= 31857 31859
all 31860
spec 74 16559 3106
spec 31861 51 31862
spec 31856 19960 31863
subst 31777 31785 31778 31853 31864
subst 31777 31778 31734 31783 31865
refl 31774
law 31867
subst 31776 31768 31734 31866 31868
+ 1 31771
= 31772 31870
= 31770 1
* 51 19960
+ 26100 31873
* 51 19183
+ 26100 31875
= 31876 1
+ 51 31873
+ 51 31875
= 31879 231
spec 56 19960 3106
refl 31878
law 31882
subst 31880 31873 19960 31881 31883
+ 1 31875
= 31876 31885
refl 31874
law 31887
subst 31886 26100 51 26196 31888
subst 31877 31878 31728 31884 31889
spec 26248 19960 26249
subst 31872 31874 31728 31890 31891
refl 31769
law 31893
subst 31871 31767 31728 31892 31894
subst 31773 31774 31735 31869 31895
* 31730 1
+ 55 16625
= 31897 31898
spec 18620 16559 18621
spec 31899 31728 31900
subst 31733 31769 31735 31896 31901
subst 31733 31735 31722 31766 31902
* 31727 417
* 31730 31711
= 31905 31897
= 31711 1
+ 19960 51
+ 1 19183
= 31747 31909
spec 15 19960 3106
spec 31910 51 31911
s 19960
+ 19183 51
= 1 31914
= 31914 1
+ 19960 0
s 31917
+ 19183 0
s 31919
= 31920 193
add0 19960
law 31922
refl 31918
law 31924
subst 31921 31917 19960 31923 31925
addS 19960 0
law 31927
subst 31916 31918 31913 31926 31928
refl 31908
law 31930
subst 31915 31908 31913 31929 31931
= 31711 193
refl 417
law 31934
subst 31933 70 19960 31828 31935
subst 31907 31913 31908 31932 31936
subst 31907 31908 31728 31912 31937
refl 31904
law 31939
subst 31906 417 31728 31938 31940
* 1 31711
= 31724 31942
= 31723 1
+ 16559 51
spec 31781 51 31782
s 16559
+ 16561 51
= 1 31948
= 31948 1
+ 16559 0
s 31951
+ 16561 0
s 31953
= 31954 193
add0 16559
law 31956
refl 31952
law 31958
subst 31955 31951 16559 31957 31959
addS 16559 0
law 31961
subst 31950 31952 31947 31960 31962
refl 31945
law 31964
subst 31949 31945 31947 31963 31965
= 31723 193
refl 422
law 31968
subst 31967 69 16559 16618 31969
subst 31944 31947 31945 31966 31970
subst 31944 31945 31727 31946 31971
refl 423
law 31973
subst 31943 422 31727 31972 31974
subst 31726 31904 31729 31941 31975
subst 31726 31729 31722 31903 31976
subst 31725 423 31722 31977 31974
+ 31721 51
+ 19183 16561
+ 31736 31980
+ 31981 51
= 31982 1
+ 51 31720
+ 31719 31984
+ 31736 231
+ 51 31745
= 31986 31987
* 17 30461
+ 31989 8
+ 31989 1
+ 5 31991
= 31990 31992
all 31993
spec 34 31719 3106
spec 31994 51 31995
spec 31988 31720 31996
+ 31720 51
+ 31719 31998
+ 31980 51
+ 31736 32000
= 32001 31745
= 32000 1
+ 19960 31727
+ 19183 231
= 32005 31762
spec 31754 51 31755
spec 32006 16559 32007
+ 19960 31945
+ 19183 31948
= 32010 31747
refl 32009
law 32012
subst 32011 31945 31727 31946 32013
+ 31980 1
+ 19183 31779
= 32015 32016
+ 19229 5
+ 32018 1
= 32019 31750
all 32020
spec 23 19960 3106
spec 32021 16559 32022
spec 32017 51 32023
subst 32003 32009 32004 32014 32024
subst 32003 32004 31984 32008 32025
refl 31999
law 32027
subst 32002 31998 31984 32026 32028
+ 31981 1
+ 31736 32015
= 32030 32031
+ 31989 5
+ 32033 1
= 32034 31990
all 32035
spec 23 31719 3106
spec 32036 31720 32037
spec 32032 51 32038
subst 31983 31999 31985 32029 32039
subst 31983 31985 31722 31997 32040
s 31721
= 1 31982
+ 31721 0
s 32044
+ 31981 0
s 32046
= 32047 193
add0 31721
law 32049
refl 32045
law 32051
subst 32048 32044 31721 32050 32052
addS 31721 0
law 32054
subst 31983 32045 32042 32053 32055
refl 31979
law 32057
subst 32043 31979 32042 32056 32058
= 31715 193
= 31714 1
* 1 16559
+ 32062 5
+ 1 32063
* 17 32064
* 5 16561
+ 32066 17
+ 5 32067
* 112 32068
= 32069 1
* 17 32063
+ 70 32071
* 112 32067
+ 148 32073
= 32074 1
+ 19960 32071
+ 19183 32073
= 32077 31747
= 32073 1
* 17 32062
+ 32080 69
* 112 32066
+ 32082 363
= 32083 1
+ 31719 69
+ 31736 363
= 32086 31745
refl 32085
law 32088
subst 32087 69 16559 16618 32089
+ 1 363
= 32083 32091
= 32082 1
* 17 16559
* 1 32094
* 5 31102
= 32096 59
= 31102 1
* 16559 17
spec 16627 17 16628
* 69 17
= 31108 16593
refl 32101
law 32103
subst 32102 69 16559 16618 32104
= 1 31108
* 363 1
* 112 70
= 32107 32108
spec 30669 5 30670
spec 32109 17 32110
subst 32106 32101 32094 32111 32104
subst 32098 32101 32099 32105 32112
subst 32098 32099 31718 32100 32113
refl 32095
law 32115
subst 32097 32094 31718 32114 32116
* 19960 16559
spec 31822 16559 31823
* 70 16559
* 148 16561
= 32121 30437
refl 32120
law 32123
subst 32122 70 19960 31828 32124
= 1 32121
spec 16584 16559 31833
subst 32126 32120 32080 32127 32124
subst 32093 32120 32118 32125 32128
subst 32093 32118 32095 32119 32129
subst 32093 32095 31719 32117 32130
refl 32081
law 32132
subst 32092 32080 31719 32131 32133
subst 32084 32085 31734 32090 32134
+ 32066 1
* 112 32136
+ 32082 253
= 32137 32138
spec 30636 32062 30637
spec 32139 5 32140
subst 32079 32081 31734 32135 32141
refl 32076
law 32143
subst 32078 32071 31734 32142 32144
+ 1 32073
= 32074 32146
refl 32072
law 32148
subst 32147 70 19960 31828 32149
subst 32075 32076 31740 32145 32150
spec 30636 1 30637
spec 20380 32063 32152
subst 32070 32072 31740 32151 32153
subst 32070 31740 31721 31757 32154
= 31714 253
= 31713 1
+ 32063 1
+ 32067 5
= 32159 1
+ 32062 13
+ 32066 8
+ 5 32136
= 32162 32163
* 17 30458
+ 32165 8
+ 32165 1
+ 5 32167
= 32166 32168
all 32169
spec 34 32062 3106
spec 32170 1 32171
spec 32164 5 32172
+ 32062 8
+ 32066 18
= 32175 32136
refl 32174
law 32177
subst 32176 8 13 11949 32178
+ 32067 1
+ 32066 25
= 32180 32181
+ 32165 5
+ 32183 1
= 32184 32166
all 32185
spec 23 32062 3106
spec 32186 5 32187
spec 32182 1 32188
subst 32160 32174 32161 32179 32189
subst 32160 32161 32064 32173 32190
= 31713 13
= 31712 1
* 5 31728
* 17 31731
= 32195 1
+ 5 32062
spec 8088 32062 8089
* 5 19960
+ 16391 32199
* 17 19183
+ 29866 32201
= 32202 1
+ 5 32199
+ 17 32201
= 32205 25
= 32201 1
* 64 17
spec 19917 17 19918
* 59 17
* 69 112
= 32211 16593
refl 32210
law 32213
subst 32212 59 64 19963 32214
= 1 32211
spec 84 17 19968
subst 32216 32210 32199 32217 32214
subst 32207 32210 32208 32215 32218
subst 32207 32208 32062 32209 32219
refl 32204
law 32221
subst 32206 32199 32062 32220 32222
+ 1 32201
= 32202 32224
refl 32200
law 32226
subst 32225 16391 5 29884 32227
subst 32203 32204 32197 32223 32228
spec 29891 19960 29892
subst 32196 32200 32197 32229 32230
subst 32196 32197 32063 32198 32231
= 31712 70
refl 418
law 32234
subst 32233 417 31728 31938 32235
subst 32193 32194 32063 32232 32236
refl 419
law 32238
subst 32192 418 32063 32237 32239
subst 32157 32158 32064 32191 32240
refl 420
law 32242
subst 32156 419 32064 32241 32243
subst 32061 32065 31721 32155 32244
refl 421
law 32246
subst 32060 420 31721 32245 32247
subst 31716 32042 31979 32059 32248
subst 31716 31979 31722 32041 32249
subst 31716 31722 423 31978 32250
gen 32251
gen 32252
gen 32253
mp 427 31710 32254
intro 32255
* 6221 5
* 24676 1
s 32258
= 32257 32259
imp 32260 89
all 32261
imp 32262 89
imp 32263 89
all 32264
imp 32265 89
= 58 379
imp 32267 89
all 32268
spec 28117 193 3106
spec 235 1 3106
mp 235 32270 32271
imp 650 186
imp 27998 32273
spec 31372 17 31373
spec 32274 112 32275
+ 193 5
= 32277 17
spec 436 5 3106
+ 6 17
= 32280 1
+ 51 13
+ 168 5
= 1 32283
= 32283 1
+ 8063 5
= 32286 1
+ 51 18
= 32288 231
refl 6738
law 32290
subst 32289 8 13 11949 32291
+ 8063 1
= 32293 8103
spec 6740 5 6741
spec 32294 1 32295
subst 32287 6738 32282 32292 32296
= 32283 13
= 168 1
= 1 5447
= 5447 1
s 16142
= 10706 193
refl 32302
law 32304
subst 32303 16142 5 16386 32305
addS 5 0
law 32307
subst 32301 32302 6 32306 32308
refl 5445
law 32310
subst 32300 5445 6 32309 32311
subst 32299 5445 3962 8090 32312
refl 7
law 32314
subst 32298 6 3962 32313 32315
subst 32285 6737 32282 32297 32316
subst 32284 7 32282 32317 32315
+ 231 5
spec 6740 1 6741
spec 6739 5 32320
= 32280 42
= 6 1
spec 15 1 3106
spec 14 51 32324
= 1 5445
= 5445 1
s 6108
= 32302 193
add0 1
law 32330
refl 32328
law 32332
subst 32329 6108 1 32331 32333
addS 1 0
law 32335
subst 32327 32328 193 32334 32336
refl 6125
law 32338
subst 32326 6125 193 32337 32339
subst 32323 6125 231 32325 32340
refl 32277
law 32342
subst 32322 193 231 32341 32343
subst 32281 32319 32282 32321 32344
subst 32281 32282 7 32318 32345
subst 32281 7 17 3106 32346
mp 32278 32279 32347
intro 32348
mp 438 32276 32349
mp 2307 32350 3106
mp 15915 32272 32351
* 6678 5
s 31633
= 32353 32354
imp 32355 89
all 32356
imp 32357 89
imp 32358 89
all 32359
imp 32360 89
* 6221 1
* 6220 6220
* 6220 32363
s 32364
= 32362 32365
imp 32366 89
all 32367
= 231 6220
imp 32369 89
all 32370
imp 32371 89
spec 361 395 3106
spec 17485 379 17486
mp 17475 32374 17488
mp 28161 32375 3106
mp 32372 32373 32376
* 23295 5
s 31618
= 32378 32379
imp 32380 89
all 32381
imp 32382 89
imp 32383 89
all 32384
imp 32385 89
* 576 17
* 576 6677
* 32387 32388
+ 32389 5
* 6678 32390
= 32391 32354
imp 32392 89
all 32393
imp 32394 89
* 298 6220
* 21298 32396
+ 32397 1
spec 32384 32398 3106
* 6221 32398
* 24676 32397
s 32401
= 32400 32402
spec 32393 32397 3106
= 32391 1
* 6221 32397
+ 32406 32362
* 6678 32389
+ 32408 32353
= 32409 1
+ 32406 32365
* 6677 6677
* 6677 32412
s 32413
+ 32408 32414
= 32415 1
* 528 32397
s 32417
+ 32406 32418
* 25197 32389
s 32420
+ 32408 32421
= 32422 1
+ 6221 528
* 32424 32397
s 32425
+ 6678 25197
* 32427 32389
s 32428
* 1 32389
s 32430
= 32429 32431
= 1 24728
= 24728 1
+ 298 168
* 32435 527
s 32436
+ 576 298
* 32438 534
s 32439
= 32440 1
+ 6220 528
s 32442
= 1 32427
+ 6678 1
+ 6677 1
s 32446
= 32445 32447
spec 11 6220 3106
spec 32448 528 32449
refl 32424
law 32451
subst 32444 32424 32443 32450 32452
= 32440 193
* 32438 1
+ 586 303
= 32455 32456
+ 578 5
* 32458 1
+ 17614 59
= 32459 32460
all 32461
spec 80 298 3106
spec 32462 168 32463
spec 32457 527 32464
refl 32437
law 32466
subst 32454 32436 32442 32465 32467
subst 32441 32443 32424 32453 32468
s 17300
= 24728 32470
s 1993
= 1 32438
addS 298 17
law 32474
refl 32435
law 32476
subst 32473 32435 32472 32475 32477
= 578 193
+ 576 112
= 1 32480
refl 1993
law 32482
subst 32481 1993 127 3106 32483
refl 576
law 32485
subst 32479 127 1993 32484 32486
subst 30019 32472 32435 32478 32487
refl 24676
law 32489
subst 32471 576 32435 32488 32490
subst 32434 32437 32424 32469 32491
subst 32433 24676 32424 32492 32490
refl 32426
law 32494
subst 32432 32424 24676 32493 32495
+ 32406 32417
s 32497
+ 32408 32420
s 32499
= 32500 193
= 1 32428
* 32427 1
* 6678 1
* 25197 1
+ 32504 32505
= 32503 32506
+ 23295 5
* 32508 1
* 23295 1
+ 32510 59
= 32509 32511
all 32512
spec 80 6221 3106
spec 32513 528 32514
spec 32507 32397 32515
refl 32425
law 32517
subst 32502 32425 32497 32516 32518
refl 32498
law 32520
subst 32501 32497 32425 32519 32521
addS 32406 32417
law 32523
subst 32423 32498 32426 32522 32524
subst 32423 32426 32402 32496 32525
+ 32408 193
= 32415 32527
= 1 32420
= 32420 1
* 168 21298
* 527 32396
* 32531 32532
* 534 32388
* 1 32534
= 32535 32413
* 298 32387
= 1 32537
= 32537 1
* 298 753
* 576 26667
= 32541 586
refl 32540
law 32543
subst 32542 753 527 3106 32544
+ 32066 19183
+ 16559 32546
+ 5 32547
= 1 32541
= 32541 1
+ 5 16559
* 4067 32551
* 29999 30441
= 32553 1
+ 32551 32546
+ 30441 1
+ 17 31779
= 32556 32557
spec 8124 16559 8125
spec 32558 32546 32559
* 51 32551
* 112 32551
+ 32561 32562
* 51 30441
* 127 30441
+ 32564 32565
= 32566 1
+ 32551 32562
+ 30441 32565
= 32569 32556
= 32565 1
+ 19183 32066
+ 1 19229
= 31751 32573
spec 15 19183 3106
spec 32574 32066 32575
* 112 16559
+ 148 32577
* 127 16561
+ 146 32579
= 32580 1
+ 19183 32577
+ 19229 32579
= 32583 31751
= 32579 1
* 5 363
* 17 21031
= 32587 70
refl 32586
law 32589
subst 32588 363 16561 30809 32590
* 19183 17
* 19229 1
* 17 19696
= 32593 32594
spec 16585 112 16586
spec 32595 17 32596
* 148 17
* 146 112
= 32599 16593
refl 32598
law 32601
subst 32600 148 19183 31141 32602
= 1 32599
* 146 1
* 127 70
= 32605 32606
spec 19681 5 19682
spec 32607 17 32608
subst 32604 32598 32577 32609 32602
subst 32585 32598 32592 32603 32610
subst 32585 32592 32586 32597 32611
subst 32585 32586 32066 32591 32612
refl 32582
law 32614
subst 32584 32577 32066 32613 32615
+ 1 32579
= 32580 32617
refl 32578
law 32619
subst 32618 148 19183 31141 32620
subst 32581 32582 32572 32616 32621
* 127 25
+ 146 19696
= 32623 32624
* 379 8
+ 16589 19733
= 32626 32627
all 32628
spec 74 112 3106
spec 32629 5 32630
spec 32625 16559 32631
subst 32571 32578 32572 32622 32632
subst 32571 32572 32546 32576 32633
refl 32568
law 32635
subst 32570 32562 32546 32634 32636
+ 1 32565
= 32566 32638
= 32564 1
* 51 16559
+ 734 32641
+ 3497 31186
= 32643 1
+ 5 32641
+ 17 31186
= 32646 25
spec 56 16559 3106
refl 32645
law 32649
subst 32647 32641 16559 32648 32650
+ 1 31186
= 32643 32652
refl 32642
law 32654
subst 32653 734 5 20018 32655
subst 32644 32645 32551 32651 32656
spec 31206 16559 31207
subst 32640 32642 32551 32657 32658
refl 32563
law 32660
subst 32639 32561 32551 32659 32661
subst 32567 32568 32555 32637 32662
spec 31301 32551 31302
subst 32554 32563 32555 32663 32664
subst 32554 32555 32548 32560 32665
* 4067 753
* 29999 26667
= 32668 31299
= 26667 1
* 8063 5
* 4067 17
= 32672 1
+ 734 69
+ 3497 363
= 32675 1
+ 5 69
+ 17 363
= 32678 25
refl 32677
law 32680
subst 32679 69 16559 16618 32681
= 32675 32091
refl 32674
law 32684
subst 32683 734 5 20018 32685
subst 32676 32677 32551 32682 32686
= 31280 31283
spec 18620 17 18621
spec 32688 5 32689
subst 32673 32674 32551 32687 32690
= 26667 19960
refl 753
law 32693
subst 32692 168 8063 10721 32694
subst 32670 32671 32551 32691 32695
refl 32667
law 32697
subst 32669 753 32551 32696 32698
* 1 26667
= 32541 32700
subst 32701 298 4067 30781 32544
subst 32550 32667 32552 32699 32702
subst 32550 32552 32548 32666 32703
subst 32549 32540 32548 32704 32544
+ 5 19183
* 8063 32706
+ 17 19229
* 4067 32708
= 32709 1
+ 16559 32066
+ 32706 32711
+ 16561 32165
+ 32708 32713
= 32714 1
+ 19183 32711
+ 5 32716
+ 19229 32713
+ 17 32718
= 32719 25
= 32718 1
+ 16559 32572
+ 19229 32165
+ 16561 32723
= 32724 31779
refl 32722
law 32726
subst 32725 32572 32546 32576 32727
+ 19229 31779
+ 16561 31751
= 32729 32730
+ 19185 8
+ 19185 1
+ 5 32733
= 32732 32734
all 32735
spec 34 19183 3106
spec 32736 16559 32737
spec 32731 32066 32738
subst 32721 32722 32547 32728 32739
refl 32717
law 32741
subst 32720 32716 32547 32740 32742
+ 32708 1
+ 17 31751
= 32744 32745
spec 8124 19183 8125
spec 32746 32711 32747
subst 32715 32717 32548 32743 32748
* 51 32706
* 17 32706
+ 32750 32751
* 51 32708
* 112 32708
+ 32753 32754
= 32755 1
+ 32706 32751
+ 32708 32754
= 32758 32744
= 32754 1
+ 69 32201
* 112 19229
+ 363 32762
= 32763 1
+ 16559 32201
+ 16561 32762
= 32766 31779
= 32762 1
* 16559 112
spec 16627 112 16628
* 363 127
= 32771 19774
refl 32211
law 32773
subst 32772 69 16559 16618 32774
= 1 32771
spec 32109 112 32110
subst 32776 32211 32201 32777 32774
subst 32768 32211 32769 32775 32778
subst 32768 32769 32066 32770 32779
refl 32765
law 32781
subst 32767 32201 32066 32780 32782
+ 1 32762
= 32763 32784
refl 32761
law 32786
subst 32785 69 16559 16618 32787
subst 32764 32765 32711 32783 32788
* 112 25
+ 363 253
= 32790 32791
spec 30636 5 30637
spec 32792 19183 32793
subst 32760 32761 32711 32789 32794
refl 32757
law 32796
subst 32759 32751 32711 32795 32797
+ 1 32754
= 32755 32799
= 32753 1
+ 734 31875
* 51 19229
+ 3497 32803
= 32804 1
+ 5 31875
+ 17 32803
= 32807 25
spec 56 19183 3106
refl 32806
law 32810
subst 32808 31875 19183 32809 32811
+ 1 32803
= 32804 32813
refl 32802
law 32815
subst 32814 734 5 20018 32816
subst 32805 32806 32706 32812 32817
spec 31206 19183 31207
subst 32801 32802 32706 32818 32819
refl 32752
law 32821
subst 32800 32750 32706 32820 32822
subst 32756 32757 32712 32798 32823
spec 32688 32706 32689
subst 32710 32752 32712 32824 32825
subst 32710 32712 32548 32749 32826
* 8063 21298
* 4067 32387
= 32829 31280
= 32387 1
* 4067 5
* 29999 17
= 32833 1
+ 734 148
+ 3497 146
= 32836 1
+ 5 148
+ 17 146
= 32839 25
refl 32838
law 32841
subst 32840 148 19183 31141 32842
+ 1 146
= 32836 32844
refl 32835
law 32846
subst 32845 734 5 20018 32847
subst 32837 32838 32706 32843 32848
spec 31301 5 31302
subst 32834 32835 32706 32849 32850
= 32387 19960
refl 21298
law 32853
subst 32852 298 4067 30781 32854
subst 32831 32832 32706 32851 32855
refl 32828
law 32857
subst 32830 21298 32706 32856 32858
* 1 32387
= 32537 32860
refl 32531
law 32862
subst 32861 168 8063 10721 32863
subst 32539 32828 32707 32859 32864
subst 32539 32707 32548 32827 32865
subst 32539 32548 32540 32705 32866
subst 32539 32540 6220 32545 32867
subst 32538 32531 6220 32868 32863
* 6677 1
= 32870 32413
= 1 32534
= 32534 1
* 527 298
* 32874 6220
* 534 576
* 32876 6677
* 1 6677
= 32877 32878
spec 17314 298 17315
refl 32875
law 32881
subst 32879 32874 6220 32880 32882
= 1 32877
* 32876 1
* 534 586
= 32885 32886
spec 17345 298 17346
spec 32887 6220 32888
subst 32884 32875 32532 32889 32882
subst 32873 32875 32363 32883 32890
refl 32532
law 32892
subst 32872 32532 32363 32891 32893
refl 32364
law 32895
subst 32871 32363 32532 32894 32896
subst 32536 6220 32531 32869 32897
* 32387 1
* 25197 32899
* 32537 16542
= 32900 32901
* 2817 59
* 583 20233
= 32903 32904
all 32905
* 18536 59
* 1044 70
= 32907 32908
all 32909
all 32910
spec 369 168 3106
spec 32911 527 32912
spec 32906 21298 32913
spec 32902 32396 32914
subst 32530 32533 32364 32898 32915
refl 32417
law 32917
subst 32529 32417 32364 32916 32918
refl 32411
law 32920
subst 32528 32364 32417 32919 32921
subst 32416 32419 32402 32526 32922
+ 32408 1
= 32409 32924
refl 32407
law 32926
subst 32925 32362 32365 3106 32927
subst 32410 32411 32402 32923 32928
+ 32389 1
* 6678 32930
+ 32408 32504
= 32931 32932
* 23295 8
+ 32378 32510
= 32934 32935
all 32936
spec 74 6221 3106
spec 32937 32397 32938
spec 32933 1 32939
subst 32405 32407 32402 32929 32940
mp 32403 32404 32941
intro 32942
mp 32395 32399 32943
intro 32944
mp 32386 3106 32945
intro 32946
gen 32947
mp 32368 32377 32948
intro 32949
dne 32950
mp 32361 3106 32951
intro 32952
gen 32953
mp 32269 32352 32954
intro 32955
dne 32956
mp 32266 3106 32957
intro 32958
gen 32959
mp 393 3106 32960
intro 32961
dne 32962
intro 32963
intro 32964
intro 32965
intro 32966
gen 32967
gen 32968
gen 32969
gen 32970
mp 416 32256 32971
intro 32972
* 21031 69
= 32974 1
* 112 83
* 112 69
* 127 32977
= 32978 1
* 112 19916
* 146 148
= 1 32981
spec 32607 70 32608
refl 365
law 32984
subst 32982 365 32980 32983 32985
= 32978 19696
= 32977 1
* 17 148
= 1 32989
= 32989 1
= 32989 70
refl 19916
law 32993
subst 32992 70 19960 31828 32994
subst 32991 32199 32062 32220 32995
subst 32990 19916 32062 32996 32994
* 17 64
= 32577 1
* 1 69
= 32586 59
refl 33000
law 33002
subst 33001 69 16559 16618 33003
* 19960 5
spec 31822 5 31823
* 70 5
= 32598 19960
refl 33007
law 33009
subst 33008 70 19960 31828 33010
= 1 32598
spec 16584 5 31833
subst 33012 33007 32998 33013 33010
subst 32999 33007 33005 33011 33014
subst 32999 33005 33000 33006 33015
subst 32999 33000 32062 33004 33016
= 32977 253
refl 83
law 33019
subst 33018 59 64 19963 33020
subst 32988 32998 32062 33017 33021
subst 32988 32062 19916 32997 33022
refl 32976
law 33024
subst 32987 83 19916 33023 33025
subst 32979 32980 365 32986 33026
spec 31117 59 31118
subst 32975 32976 365 33027 33028
gen 33029
gen 33030
gen 33031
gen 33032
mp 370 32973 33033
intro 33034
spec 352 1 3106
mp 244 33036 3106
* 17 31717
s 33038
= 1954 33039
imp 33040 89
all 33041
imp 33042 89
s 59
* 6 33044
= 33045 356
spec 33041 33044 3106
s 64
* 193 33048
* 1 1
* 1 33050
s 33051
= 33049 33052
subst 8705 5 193 3106 8818
* 6 5
s 33055
* 13286 33056
= 33057 1
+ 33050 33051
+ 33050 33059
+ 33050 33060
+ 1 33061
+ 1 33062
+ 1 33063
+ 51 33064
+ 51 33065
* 193 193
* 193 33067
s 33068
* 6 6
* 6 33070
s 33071
= 1 33072
= 33072 1
+ 33065 51
+ 354 355
+ 354 33076
+ 354 33077
+ 5 33078
+ 5 33079
+ 5 33080
+ 51 33081
+ 33082 51
= 33083 1
+ 33064 51
+ 51 33085
+ 33081 51
+ 51 33087
= 33088 231
= 33087 1
+ 51 33063
+ 1 33091
spec 31236 33063 31238
+ 33063 51
+ 1 33094
+ 33080 51
+ 5 33096
= 33097 8
= 33096 1
+ 51 33062
+ 1 33100
spec 31236 33062 31238
+ 33062 51
+ 1 33103
+ 33079 51
+ 5 33105
= 33106 8
= 33105 1
+ 51 33061
+ 1 33109
spec 31236 33061 31238
+ 33061 51
+ 1 33112
+ 33078 51
+ 5 33114
= 33115 8
= 33114 1
+ 51 33060
+ 33050 33118
+ 354 231
+ 354 1
+ 51 33121
= 33120 33122
+ 31717 8
+ 31717 1
+ 5 33125
= 33124 33126
all 33127
spec 34 33050 3106
spec 33128 51 33129
spec 33123 33060 33130
+ 33060 51
+ 33050 33132
+ 33077 51
+ 354 33134
= 33135 33121
= 33134 1
+ 51 33059
+ 33050 33138
spec 33123 33059 33130
+ 33059 51
+ 33050 33141
+ 33076 51
+ 354 33143
= 33144 33121
= 33143 1
+ 51 33051
+ 33050 33147
spec 33123 33051 33130
+ 33051 51
+ 33050 33150
+ 355 51
+ 354 33152
= 33153 33121
+ 355 1
+ 1 355
= 33155 33156
spec 15 33051 3106
spec 33157 51 33158
refl 33151
law 33160
subst 33154 33150 33147 33159 33161
+ 33076 1
+ 354 33155
= 33163 33164
+ 31717 5
+ 33166 1
= 33167 33124
all 33168
spec 23 33050 3106
spec 33169 33051 33170
spec 33165 51 33171
subst 33146 33151 33148 33162 33172
subst 33146 33148 33138 33149 33173
refl 33142
law 33175
subst 33145 33141 33138 33174 33176
+ 33077 1
+ 354 33163
= 33178 33179
spec 33169 33059 33170
spec 33180 51 33181
subst 33137 33142 33139 33177 33182
subst 33137 33139 33118 33140 33183
refl 33133
law 33185
subst 33136 33132 33118 33184 33186
+ 33078 1
+ 354 33178
= 33188 33189
spec 33169 33060 33170
spec 33190 51 33191
subst 33117 33133 33119 33187 33192
subst 33117 33119 33109 33131 33193
refl 33113
law 33195
subst 33116 33112 33109 33194 33196
+ 33079 1
+ 5 33188
= 33198 33199
spec 22 33061 29814
spec 33200 51 33201
subst 33108 33113 33110 33197 33202
subst 33108 33110 33100 33111 33203
refl 33104
law 33205
subst 33107 33103 33100 33204 33206
+ 33080 1
+ 5 33198
= 33208 33209
spec 22 33062 29814
spec 33210 51 33211
subst 33099 33104 33101 33207 33212
subst 33099 33101 33091 33102 33213
refl 33095
law 33215
subst 33098 33094 33091 33214 33216
+ 33081 1
+ 5 33208
= 33218 33219
spec 22 33063 29814
spec 33220 51 33221
subst 33090 33095 33092 33217 33222
subst 33090 33092 33065 33093 33223
refl 33086
law 33225
subst 33089 33085 33065 33224 33226
+ 33082 1
+ 51 33218
= 33228 33229
spec 6740 33064 6741
spec 33230 51 33231
subst 33084 33086 33066 33227 33232
s 33065
= 1 33083
+ 33065 0
s 33236
+ 33082 0
s 33238
= 33239 193
add0 33065
law 33241
refl 33237
law 33243
subst 33240 33236 33065 33242 33244
addS 33065 0
law 33246
subst 33084 33237 33234 33245 33247
refl 33075
law 33249
subst 33235 33075 33234 33248 33250
= 33072 193
= 33071 1
+ 1 33050
+ 1 33254
+ 51 33255
* 231 33256
+ 5 354
+ 5 33258
+ 51 33259
* 3962 33260
= 33261 1
+ 1 33060
+ 33256 33263
+ 5 33077
+ 33260 33265
= 33266 1
+ 33255 33263
+ 51 33268
+ 33259 33265
+ 51 33270
= 33271 231
= 33270 1
+ 33254 33263
+ 1 33274
+ 33258 33265
+ 5 33276
= 33277 8
= 33276 1
+ 33050 33263
+ 1 33280
+ 354 33265
+ 5 33282
= 33283 8
+ 354 8
+ 5 33121
= 33285 33286
spec 33128 1 33129
spec 33287 33060 33288
refl 33281
law 33290
subst 33284 33280 33062 33289 33291
+ 33258 1
= 33293 33286
spec 22 33050 29814
spec 33294 33263 33295
subst 33279 33281 33063 33292 33296
refl 33275
law 33298
subst 33278 33274 33063 33297 33299
+ 33259 1
+ 5 33293
= 33301 33302
spec 22 33254 29814
spec 33303 33263 33304
subst 33273 33275 33064 33300 33305
refl 33269
law 33307
subst 33272 33268 33064 33306 33308
+ 33260 1
+ 51 33301
= 33310 33311
spec 6740 33255 6741
spec 33312 33263 33313
subst 33267 33269 33065 33309 33314
* 51 33256
* 1 33256
+ 33316 33317
* 51 33260
* 5 33260
+ 33319 33320
= 33321 1
+ 33256 33317
+ 33260 33320
= 33324 33310
= 33320 1
* 1 33255
+ 52 33327
* 5 33259
+ 16391 33329
= 33330 1
+ 1 33327
+ 5 33329
= 33333 8
= 33329 1
* 1 33254
+ 33050 33336
* 5 33258
+ 354 33338
= 33339 33121
* 5 8
+ 354 59
= 33341 33342
spec 73 1 29912
spec 33343 33050 33344
refl 33337
law 33346
subst 33340 33336 33059 33345 33347
spec 33343 33254 33344
subst 33335 33337 33060 33348 33349
refl 33332
law 33351
subst 33334 33327 33060 33350 33352
+ 1 33329
= 33330 33354
refl 33328
law 33356
subst 33355 52 1 16394 33357
subst 33331 33332 33263 33353 33358
spec 29926 33255 29927
subst 33326 33328 33263 33359 33360
refl 33323
law 33362
subst 33325 33317 33263 33361 33363
+ 1 33320
= 33321 33365
= 33319 1
* 51 33255
+ 26100 33368
* 51 33259
+ 26100 33370
= 33371 1
+ 51 33368
+ 51 33370
= 33374 231
= 33370 1
* 51 33254
+ 55 33377
* 51 33258
+ 734 33379
= 33380 1
+ 1 33377
+ 5 33379
= 33383 8
= 33379 1
* 51 33050
+ 55 33386
* 51 354
+ 734 33388
= 33389 1
+ 1 33386
+ 5 33388
= 33392 8
spec 56 33050 3106
refl 33391
law 33395
subst 33393 33386 33050 33394 33396
+ 1 33388
= 33389 33398
refl 33387
law 33400
subst 33399 55 1 20399 33401
subst 33390 33391 33254 33397 33402
spec 19851 1 19852
spec 19850 33050 33404
subst 33385 33387 33254 33403 33405
refl 33382
law 33407
subst 33384 33377 33254 33406 33408
+ 1 33379
= 33380 33410
refl 33378
law 33412
subst 33411 55 1 20399 33413
subst 33381 33382 33255 33409 33414
spec 19850 33254 33404
subst 33376 33378 33255 33415 33416
refl 33373
law 33418
subst 33375 33368 33255 33417 33419
+ 1 33370
= 33371 33421
refl 33369
law 33423
subst 33422 26100 51 26196 33424
subst 33372 33373 33256 33420 33425
spec 26248 33255 26249
subst 33367 33369 33256 33426 33427
refl 33318
law 33429
subst 33366 33316 33256 33428 33430
subst 33322 33323 33264 33364 33431
spec 18620 1 18621
spec 18619 33256 33433
subst 33262 33318 33264 33432 33434
subst 33262 33264 33065 33315 33435
* 231 33067
* 3962 33070
= 33438 18617
= 33070 1
* 231 231
* 3962 3962
= 33442 1
+ 231 33254
spec 6739 33254 32320
* 1 231
+ 26246 33446
* 51 3962
* 5 3962
+ 33448 33449
= 33450 1
+ 231 33446
+ 3962 33449
= 33453 6737
= 33449 1
+ 52 33050
+ 16391 354
+ 1 354
= 33457 33458
refl 33456
law 33460
subst 33459 52 1 16394 33461
spec 29926 1 29927
subst 33455 33456 33254 33462 33463
refl 33452
law 33465
subst 33454 33446 33254 33464 33466
+ 1 33449
= 33450 33468
= 33448 1
+ 26100 734
= 33471 1
+ 51 55
+ 51 734
= 33474 231
refl 33473
law 33476
subst 33475 55 1 20399 33477
+ 1 734
= 33471 33479
refl 26247
law 33481
subst 33480 26100 51 26196 33482
subst 33472 33473 231 33478 33483
spec 26248 1 26249
subst 33470 26247 231 33484 33485
refl 33447
law 33487
subst 33469 26246 231 33486 33488
subst 33451 33452 33444 33467 33489
spec 18619 231 33433
subst 33443 33447 33444 33490 33491
subst 33443 33444 33256 33445 33492
* 231 193
* 3962 6
= 33495 18617
refl 33494
law 33497
subst 33496 193 231 32341 33498
* 1 6
= 33070 33500
refl 33067
law 33502
subst 33501 193 231 32341 33503
subst 33440 33494 33441 33499 33504
subst 33440 33441 33256 33493 33505
refl 33437
law 33507
subst 33439 33067 33256 33506 33508
* 1 33070
= 33071 33510
refl 33068
law 33512
subst 33511 193 231 32341 33513
subst 33253 33437 33257 33509 33514
subst 33253 33257 33065 33436 33515
refl 33069
law 33517
subst 33252 33068 33065 33516 33518
subst 33074 33234 33075 33251 33519
subst 33074 33075 33066 33233 33520
subst 33073 33069 33066 33521 33518
+ 51 33254
* 26223 33523
+ 51 3962
+ 51 33258
* 33525 33526
= 33527 1
+ 1 33263
+ 51 33529
+ 33523 33530
+ 5 33265
+ 51 33532
+ 33526 33533
= 33534 1
+ 33254 33530
+ 51 33536
+ 33258 33533
+ 51 33538
= 33539 231
= 33538 1
+ 33050 33530
+ 1 33542
+ 354 33533
+ 5 33544
= 33545 8
= 33544 1
+ 33050 33529
+ 51 33548
+ 354 33532
+ 51 33550
= 33551 231
= 33550 1
spec 33287 33263 33288
subst 33553 33281 33063 33292 33554
refl 33549
law 33556
subst 33552 33548 33063 33555 33557
spec 33123 33529 33130
subst 33547 33549 33091 33558 33559
refl 33543
law 33561
subst 33546 33542 33091 33560 33562
spec 33294 33530 33295
subst 33541 33543 33092 33563 33564
subst 33541 33092 33065 33093 33565
refl 33537
law 33567
subst 33540 33536 33065 33566 33568
+ 33526 1
+ 51 33293
= 33570 33571
spec 6740 33254 6741
spec 33572 33530 33573
subst 33535 33537 33066 33569 33574
* 51 33523
* 231 33523
+ 33576 33577
* 51 33526
* 3962 33526
+ 33579 33580
= 33581 1
+ 33523 33577
+ 33526 33580
= 33584 33570
= 33580 1
+ 1 33059
+ 33523 33587
+ 5 33076
+ 33526 33589
= 33590 1
+ 33254 33587
+ 51 33592
+ 33258 33589
+ 51 33594
= 33595 231
= 33594 1
+ 33050 33587
+ 1 33598
+ 354 33589
+ 5 33600
= 33601 8
spec 33287 33059 33288
refl 33599
law 33604
subst 33602 33598 33263 33603 33605
spec 33294 33587 33295
subst 33597 33599 33529 33606 33607
refl 33593
law 33609
subst 33596 33592 33529 33608 33610
spec 33572 33587 33573
subst 33591 33593 33530 33611 33612
* 1 33523
+ 33576 33614
* 5 33526
+ 33579 33616
= 33617 1
+ 33523 33614
+ 33526 33616
= 33620 33570
= 33616 1
+ 52 33336
+ 16391 33338
= 33624 1
+ 1 33336
+ 5 33338
= 33627 8
refl 33626
law 33629
subst 33628 33336 33059 33345 33630
+ 1 33338
= 33624 33632
refl 33623
law 33634
subst 33633 52 1 16394 33635
subst 33625 33626 33587 33631 33636
spec 29926 33254 29927
subst 33622 33623 33587 33637 33638
refl 33619
law 33640
subst 33621 33614 33587 33639 33641
+ 1 33616
= 33617 33643
= 33579 1
+ 26100 33377
+ 26100 33379
= 33647 1
+ 51 33377
+ 51 33379
= 33650 231
refl 33649
law 33652
subst 33651 33377 33254 33406 33653
= 33647 33410
refl 33646
law 33656
subst 33655 26100 51 26196 33657
subst 33648 33649 33523 33654 33658
spec 26248 33254 26249
subst 33645 33646 33523 33659 33660
refl 33615
law 33662
subst 33644 33576 33523 33661 33663
subst 33618 33619 33588 33642 33664
spec 18619 33523 33433
subst 33586 33615 33588 33665 33666
subst 33586 33588 33530 33613 33667
refl 33583
law 33669
subst 33585 33577 33530 33668 33670
+ 1 33580
= 33581 33672
refl 33578
law 33674
subst 33673 33576 33523 33661 33675
subst 33582 33583 33531 33671 33676
* 33525 1
+ 55 18617
= 33678 33679
spec 18620 231 18621
spec 33680 33523 33681
subst 33528 33578 33531 33677 33682
subst 33528 33531 33066 33575 33683
* 193 1
s 33685
* 26223 33686
* 33525 33056
= 33688 33678
= 33056 1
+ 33254 51
+ 33258 51
= 33692 1
+ 51 33050
+ 1 33694
spec 31236 33050 31238
+ 33050 51
+ 1 33697
+ 354 51
+ 5 33699
= 33700 8
= 33121 33458
spec 15 33050 3106
spec 33702 51 33703
refl 33698
law 33705
subst 33701 33697 33694 33704 33706
spec 33294 51 33295
subst 33693 33698 33695 33707 33708
subst 33693 33695 33523 33696 33709
s 33254
= 1 33692
+ 33254 0
s 33713
+ 33258 0
s 33715
= 33716 193
add0 33254
law 33718
refl 33714
law 33720
subst 33717 33713 33254 33719 33721
addS 33254 0
law 33723
subst 33693 33714 33711 33722 33724
refl 33691
law 33726
subst 33712 33691 33711 33725 33727
= 33056 193
= 33055 1
* 231 1
* 3962 5
= 33732 1
+ 55 33050
+ 734 354
= 33735 33458
refl 33734
law 33737
subst 33736 55 1 20399 33738
spec 18619 1 33433
subst 33733 33734 33254 33739 33740
= 33055 64
refl 33685
law 33743
subst 33742 193 231 32341 33744
subst 33730 33731 33254 33741 33745
refl 33686
law 33747
subst 33729 33685 33254 33746 33748
subst 33690 33711 33691 33728 33749
subst 33690 33691 33523 33710 33750
refl 33687
law 33752
subst 33689 33686 33523 33751 33753
* 1 33056
= 33057 33755
= 13286 1
+ 231 51
+ 3962 51
= 33759 1
+ 51 6125
+ 51 5445
= 33762 231
refl 33761
law 33764
subst 33763 6125 231 32325 33765
spec 6739 51 32320
subst 33760 33761 26223 33766 33767
s 231
= 1 33759
+ 231 0
s 33771
+ 3962 0
s 33773
= 33774 193
add0 231
law 33776
refl 33772
law 33778
subst 33775 33771 231 33777 33779
addS 231 0
law 33781
subst 33760 33772 33769 33780 33782
refl 33758
law 33784
subst 33770 33758 33769 33783 33785
= 13286 193
refl 11267
law 33788
subst 33787 193 231 32341 33789
subst 33757 33769 33758 33786 33790
subst 33757 33758 26223 33768 33791
* 11267 33686
refl 33793
law 33794
subst 33756 11267 26223 33792 33795
subst 33058 33687 33524 33754 33796
subst 33058 33524 33066 33684 33797
subst 33058 33066 33069 33522 33798
subst 33053 193 5 33054 33799
mp 33046 33047 33800
intro 33801
mp 33043 3106 33802
intro 33803
gen 33804
mp 196 33037 33805
intro 33806
dne 33807
intro 33808
gen 33809
mp 362 33035 33810
intro 33811
spec 16449 1 16450
mp 244 33813 3106
mp 14163 33814 14205
intro 33815
mp 192 14216 33816
intro 33817
gen 33818
mp 353 33812 33819
intro 33820
imp 331 89
all 33822
= 28567 17
imp 33824 89
all 33825
imp 33826 89
imp 33827 89
imp 631 33828
imp 33829 89
imp 33830 89
all 33831
imp 33832 89
* 193 5
spec 315 33834 3106
spec 33833 17 33835
imp 639 89
all 33837
imp 33838 89
spec 33837 1 3106
imp 28574 639
* 396 1
+ 33842 5
= 33843 527
imp 33844 89
all 33845
imp 33846 89
imp 33847 89
imp 5378 33848
imp 33849 89
imp 33850 5387
all 33851
= 324 534
imp 33853 89
all 33854
imp 33855 89
imp 33856 89
imp 322 33857
imp 33858 89
imp 33859 5397
all 33860
all 33861
spec 344 112 3106
spec 33862 17 33863
spec 33852 5 33864
spec 33841 1 33865
mp 331 33866 3106
mp 340 33840 33867
intro 33868
mp 33839 3106 33869
intro 33870
gen 33871
mp 33823 33836 33872
intro 33873
dne 33874
gen 33875
gen 33876
gen 33877
mp 351 33821 33878
intro 33879
mp 330 3106 28693
intro 33881
dne 33882
mp 322 3106 33883
mp 328 3106 3106
intro 33885
intro 33886
mp 330 3106 33887
intro 33888
dne 33889
spec 479 1 3106
= 1 28706
subst 33892 324 127 3106 28714
subst 21261 324 333 28715 33893
mp 334 33891 33894
intro 33895
mp 481 3106 33896
intro 33897
gen 33898
mp 327 33890 33899
intro 33900
dne 33901
mp 337 33884 33902
intro 33903
intro 33904
gen 33905
gen 33906
gen 33907
gen 33908
mp 345 33880 33909
intro 33910
= 304 168
imp 33912 89
all 33913
imp 33914 89
imp 33915 89
imp 302 33916
imp 33917 89
imp 33918 89
all 33919
imp 33920 89
imp 314 33921
all 33922
+ 1954 5
= 33924 0
imp 33925 89
all 33926
imp 33927 89
imp 33928 89
imp 12036 33929
imp 33930 89
imp 33931 89
all 33932
imp 33933 89
ind 314
+ 58 0
= 33936 0
imp 33937 89
all 33938
imp 33939 89
imp 33940 89
imp 235 33941
imp 33942 89
spec 33932 0 3106
mp 235 3106 32271
* 193 0
+ 33946 0
= 33947 0
spec 33938 0 3106
* 6 0
+ 33950 0
= 33951 1
mul0 193
law 33953
add0 33946
law 33955
subst 33952 33946 0 33954 33956
mp 33948 33949 33957
intro 33958
mp 33940 33945 33959
intro 33960
mp 33943 33944 33961
intro 33962
mp 33934 33935 33963
+ 586 5
= 33965 298
imp 33966 89
all 33967
imp 33968 89
imp 33969 89
imp 15955 33970
imp 33971 89
imp 33972 89
all 33973
imp 33974 89
mp 308 3106 3106
intro 33976
intro 33977
mp 310 3106 33978
intro 33979
dne 33980
+ 17614 5
= 33982 576
imp 33983 89
all 33984
imp 33985 89
imp 33986 89
imp 31477 33987
imp 33988 89
imp 33989 89
all 33990
imp 33991 89
= 6 298
imp 33993 89
= 14919 576
imp 33995 89
all 33996
imp 33997 89
+ 586 168
= 33999 298
imp 34000 89
all 34001
imp 34002 89
imp 34003 89
imp 33998 34004
imp 34005 89
spec 33990 6 3106
imp 32299 89
imp 34008 14978
imp 21816 34009
spec 210 6 3106
spec 34010 298 34011
mp 28015 34012 3106
mp 33994 34013 3106
mp 33998 3106 34014
+ 303 6
= 34016 168
spec 34001 1 3106
+ 583 168
= 34019 1
s 304
s 28736
= 34022 193
refl 34021
law 34024
subst 34023 304 17 3106 34025
addS 303 5
law 34027
subst 34020 34021 168 34026 34028
mp 34017 34018 34029
intro 34030
mp 34003 34015 34031
intro 34032
mp 34006 34007 34033
intro 34034
mp 33992 3106 34035
intro 34036
+ 586 0
= 34038 298
imp 34039 89
all 34040
imp 34041 89
imp 34042 89
imp 17479 34043
imp 34044 89
spec 33990 0 3106
spec 235 112 3106
mp 17479 3106 34047
* 298 193
+ 34049 0
= 34050 168
spec 34040 193 3106
+ 29138 0
= 34053 1
+ 303 298
= 28983 1
+ 64 1
+ 64 168
= 34057 34058
= 1 576
= 1 168
refl 6
law 34062
subst 34061 6 298 3106 34063
refl 298
law 34065
subst 34060 298 6 34064 34066
+ 58 6
refl 34068
law 34069
subst 34059 6 298 34067 34070
subst 34056 34016 168 34029 34071
mulS 298 1
law 34073
add0 34049
law 34075
subst 34054 34049 34055 34074 34076
subst 34054 34055 168 34072 34077
mp 34051 34052 34078
intro 34079
mp 34042 34048 34080
intro 34081
mp 34045 34046 34082
intro 34083
mp 33992 3106 34084
intro 34085
mp 33994 34037 34086
intro 34087
dne 34088
mp 33992 3106 34089
intro 34090
gen 34091
mp 307 33981 34092
intro 34093
dne 34094
intro 34095
mp 310 3106 28875
intro 34097
dne 34098
mp 302 34096 34099
mp 33975 3106 34100
intro 34101
gen 34102
mp 313 3106 34103
intro 34104
dne 34105
intro 34106
gen 34107
mp 33923 33964 34108
gen 34109
mp 316 33911 34110
intro 34111
imp 4379 283
imp 244 34113
all 34114
imp 34115 287
imp 34116 89
imp 34117 89
imp 244 34118
imp 34119 89
imp 34120 89
all 34121
imp 34122 89
imp 295 34123
all 34124
imp 4178 283
imp 244 34126
all 34127
imp 34128 200
imp 34129 89
imp 34130 89
imp 244 34131
imp 34132 89
imp 34133 89
all 34134
imp 34135 89
ind 295
= 59 168
imp 34138 89
all 34139
imp 34140 89
imp 4178 34141
imp 244 34142
all 34143
imp 102 89
imp 34144 34145
imp 34146 89
imp 34147 89
imp 235 34148
imp 34149 89
spec 34134 193 3106
spec 181 0 3106
imp 108 244
imp 240 34153
all 34154
spec 125 51 3106
spec 34155 1 34156
spec 34154 0 34157
mp 244 34158 3106
mp 4178 34159 3106
mp 3439 34152 34160
intro 34161
dne 34162
intro 34163
intro 34164
gen 34165
mp 34144 3106 34166
mp 102 34167 12317
intro 34168
mp 34147 33945 34169
intro 34170
mp 34150 34151 34171
intro 34172
mp 34136 34137 34173
= 8 576
imp 34175 89
all 34176
imp 34177 89
imp 34178 283
imp 244 34179
all 34180
imp 650 89
imp 34181 34182
imp 34183 89
imp 34184 89
imp 244 34185
imp 34186 89
imp 34187 89
all 34188
imp 34189 89
* 5 168
= 231 34191
imp 34192 89
all 34193
imp 34194 89
* 17 298
= 59 34196
imp 34197 89
all 34198
imp 34199 89
imp 4379 34200
imp 244 34201
all 34202
= 113 34191
imp 34204 89
all 34205
imp 34206 89
imp 34207 89
imp 34203 34208
imp 34209 89
imp 34210 89
imp 34195 34211
imp 34212 89
spec 34188 33500 3106
= 231 168
imp 34215 89
all 34216
imp 34217 89
spec 251 1 3106
spec 250 6 34219
mp 244 34220 3106
spec 235 5 3106
mp 34218 34221 34222
mp 34195 3106 34223
imp 34061 89
= 70 112
imp 34226 89
all 34227
imp 34228 89
= 70 148
imp 34230 89
all 34231
imp 34232 89
imp 34229 34233
spec 264 1 3106
spec 263 5 34235
spec 34234 168 34236
imp 378 431
imp 244 34238
spec 34239 1 3106
mp 244 34240 3106
spec 266 17 31599
spec 209 168 29226
mp 4379 34243 3106
mp 34225 34244 3106
mp 302 34242 34245
mp 279 34241 34246
mp 283 34237 34247
mp 34200 3106 34248
intro 34249
= 64 34191
spec 34198 5 3106
= 19960 34196
subst 6786 1 168 3106 8054
* 1 298
= 303 34255
spec 66 168 3106
spec 34256 5 34257
subst 34253 168 1 34254 34258
mp 34251 34252 34259
intro 34260
mp 34200 3106 34261
intro 34262
mp 34225 34250 34263
intro 34264
dne 34265
intro 34266
intro 34267
gen 34268
mp 34203 3106 34269
= 8 34191
imp 34271 89
all 34272
imp 34273 89
spec 27811 1 27812
spec 29374 33500 34275
mp 121 34276 3106
spec 274 1 3106
spec 273 6 34278
mp 34218 34279 34222
mp 34274 34277 34280
mp 34207 34270 34281
intro 34282
mp 34210 34224 34283
intro 34284
mp 34213 34214 34285
intro 34286
intro 34287
mp 121 3106 3106
intro 34289
intro 34290
mp 288 3106 34291
intro 34292
dne 34293
mp 121 34288 34294
intro 34295
mp 286 3106 3106
intro 34297
intro 34298
mp 288 3106 34299
intro 34300
dne 34301
mp 286 34296 34302
intro 34303
mp 289 3106 3106
intro 34305
intro 34306
mp 291 3106 34307
intro 34308
dne 34309
mp 289 34304 34310
intro 34311
mp 291 3106 27976
intro 34313
dne 34314
mp 244 34312 34315
intro 34316
mp 292 34317 3106
mp 34190 3106 34318
intro 34319
gen 34320
mp 294 3106 34321
intro 34322
dne 34323
intro 34324
gen 34325
mp 34125 34174 34326
gen 34327
mp 297 34112 34328
intro 34329
+ 29866 1
= 34331 69
imp 34332 89
all 34333
imp 34334 89
= 25 29866
imp 34336 89
all 34337
imp 34338 89
= 113 30622
imp 34340 89
all 34341
imp 34342 89
+ 30622 1
= 34344 5
imp 34345 89
all 34346
imp 34347 89
imp 34348 121
imp 34343 34349
spec 29375 16391 29376
spec 34350 59 34351
= 5 16391
spec 29233 16391 29234
= 1 29866
refl 16391
law 34356
subst 34355 16391 5 29884 34357
mp 34353 34354 34358
mp 34339 34352 34359
= 34344 148
imp 34361 89
all 34362
imp 34363 89
imp 244 34364
imp 15696 34365
= 147 30633
imp 34367 89
all 34368
imp 34369 89
imp 108 34370
imp 15748 34371
all 34372
= 11438 112
imp 34374 89
all 34375
imp 34376 89
+ 16564 1
= 34378 148
imp 34379 89
all 34380
imp 34381 89
imp 108 34382
imp 34377 34383
all 34384
all 34385
spec 157 5 3106
spec 34386 5 34387
spec 34373 51 34388
spec 34366 1 34389
mp 16114 34390 28009
mp 244 34391 3106
mp 34335 34360 34392
intro 34393
gen 34394
gen 34395
mp 275 34330 34396
intro 34397
+ 5447 1
= 34399 5445
imp 34400 89
all 34401
imp 34402 89
= 10642 18
imp 34404 89
all 34405
imp 34406 89
imp 34407 29372
all 34408
spec 166 5 3106
spec 34409 1 34410
spec 164 51 34411
= 169 5445
imp 34413 89
all 34414
imp 34415 89
= 34399 168
imp 34417 89
all 34418
imp 34419 89
+ 10702 1
= 34421 298
imp 34422 89
all 34423
imp 34424 89
= 34421 5
imp 34426 89
all 34427
imp 34428 89
imp 21816 34429
imp 34425 34430
+ 30020 1
= 34432 17
imp 34433 89
all 34434
imp 34435 89
= 34432 5
imp 34437 89
all 34438
imp 34439 89
imp 108 34440
imp 34436 34441
all 34442
spec 125 5445 3106
spec 34443 6 34444
spec 34431 6125 34445
= 5445 6
imp 32301 34429
spec 110 5445 3106
spec 34448 6 34449
subst 34061 6 3962 32313 34063
subst 32301 3962 6 34451 8090
mp 34447 34450 34452
mp 34420 34446 34453
= 7 5445
imp 34455 89
all 34456
imp 34457 89
= 680 168
imp 34459 89
all 34460
imp 34461 89
imp 186 21816
imp 34462 34463
spec 21821 193 21822
spec 34464 6125 34465
mp 173 34466 3106
= 193 6125
imp 32323 186
spec 110 193 3106
spec 34469 6125 34470
subst 32326 6125 231 32325 32339
subst 32323 231 6125 34472 32341
mp 34468 34471 34473
mp 34458 34467 34474
mp 34416 34454 34475
mp 34403 34412 34476
intro 34477
gen 34478
gen 34479
mp 268 34398 34480
intro 34481
= 19696 363
imp 34483 89
all 34484
imp 34485 89
* 112 64
= 34487 69
spec 34484 64 3106
* 127 16559
= 34490 1
* 253 5
* 30633 17
= 34493 19960
refl 34492
law 34495
subst 34494 253 17 3106 34496
= 1 34493
spec 19681 1 19682
spec 30668 5 34499
subst 34498 34492 34487 34500 34496
subst 34491 34492 69 34497 34501
mp 34488 34489 34502
intro 34503
mp 34486 3106 34504
intro 34505
gen 34506
mp 256 3106 34507
intro 34508
dne 34509
intro 34510
gen 34511
gen 34512
gen 34513
mp 265 34482 34514
intro 34515
+ 26100 1
= 34517 69
imp 34518 89
all 34519
imp 34520 89
= 231 26100
imp 34522 89
all 34523
imp 34524 89
= 34517 5
imp 34526 89
all 34527
imp 34528 89
imp 34529 244
imp 34525 34530
spec 34155 26100 34156
spec 34531 59 34532
= 51 26100
= 51 1
imp 34535 244
spec 110 51 3106
spec 34536 26100 34537
= 1 26100
refl 26100
law 34540
subst 34539 26100 51 26196 34541
mp 34534 34538 34542
mp 34525 34533 34543
= 34517 148
imp 34545 89
all 34546
imp 34547 89
imp 244 34548
imp 508 34549
= 29431 30633
imp 34551 89
all 34552
imp 34553 89
imp 108 34554
imp 374 34555
all 34556
spec 29446 5 29447
spec 34557 51 34558
spec 34550 1 34559
mp 240 34560 3106
mp 244 34561 3106
mp 34521 34544 34562
intro 34563
intro 34564
gen 34565
gen 34566
mp 252 34516 34567
intro 34568
imp 97 235
spec 175 0 3106
spec 34570 1 34571
mp 97 34572 14169
gen 34573
mp 236 34569 34574
intro 34575
imp 117 89
= 221 220
* 112 193
= 220 34579
imp 34580 15020
imp 2307 34581
= 34579 221
= 112 5
imp 34583 34584
imp 29372 34585
all 34586
spec 226 5 3106
spec 34587 17 34588
spec 34582 1 34589
imp 34182 378
spec 206 17 3106
spec 34591 5 34592
mp 34577 34593 3106
mp 390 34590 34594
* 112 6
= 1 34596
refl 220
law 34598
subst 34597 220 221 3106 34599
mp 34578 34595 34600
subst 8705 5 17 34601 8818
mp 37 3106 34602
intro 34603
= 34579 220
imp 34605 15018
imp 132 34606
* 127 193
= 34608 221
= 127 5
imp 34609 34610
imp 27808 34611
all 34612
spec 226 17 3106
spec 34613 5 34614
spec 34607 1 34615
mp 117 34616 3106
mp 222 34617 3106
mp 37 3106 34618
intro 34619
mp 34577 34604 34620
intro 34621
dne 34622
intro 34623
gen 34624
gen 34625
gen 34626
mp 230 34576 34627
intro 34628
= 33500 0
= 127 128
= 1 16218
refl 10707
law 34633
subst 34632 10707 112 30771 34634
subst 34631 0 1 14205 34635
subst 13271 113 17 3106 34636
intro 34637
= 34057 0
= 19949 0
imp 34640 191
spec 218 64 3106
spec 34641 1 34642
+ 16559 5
= 34644 1
= 1 34191
mulS 1 5
law 34647
refl 33500
law 34649
subst 34646 33500 34057 34648 34650
subst 34645 33500 0 3106 34651
mp 34639 34643 34652
mp 191 34638 34653
intro 34654
+ 34596 33500
+ 34596 0
= 34656 34657
+ 1 34191
= 34659 6108
= 34191 0
imp 34660 34661
+ 1 34196
= 34663 13
= 34196 5
imp 34664 34665
all 34666
spec 46 33500 3106
spec 34667 0 34668
spec 34662 34596 34669
* 127 168
+ 34671 34191
= 34672 1
* 113 6
* 5890 168
= 34675 1
* 17 6
* 112 168
= 34678 1
+ 34671 0
= 1 34680
add0 34596
law 34682
refl 34657
law 34684
subst 34681 34657 34596 34683 34685
= 1 34671
refl 34596
law 34688
subst 34687 34596 34677 3106 34689
subst 34679 34596 34657 34686 34690
* 1 168
= 34675 34692
refl 34674
law 34694
subst 34693 113 17 3106 34695
subst 34676 34677 34657 34691 34696
+ 19183 112
+ 64 34698
+ 1 34699
= 1 34675
* 10698 3962
+ 5 127
* 34703 8063
= 34704 1
+ 1 64
+ 34706 34698
+ 32551 1
+ 5 19949
= 34708 34709
spec 22 64 29814
spec 34710 34698 34711
* 1 3962
* 112 3962
+ 34713 34714
* 5 8063
* 127 8063
+ 34716 34717
= 34718 1
+ 34706 34714
+ 32551 34717
= 34721 34708
= 34717 1
+ 112 19183
spec 30232 19183 30233
+ 30622 148
* 127 51
+ 34727 146
= 34728 1
+ 112 148
+ 127 146
= 34731 128
refl 34730
law 34733
subst 34732 148 19183 31141 34734
= 34728 32844
spec 53 112 3106
refl 34726
law 34738
subst 34736 30622 112 34737 34739
subst 34729 34730 34724 34735 34740
* 127 231
+ 34727 19696
= 34742 34743
spec 32629 51 32630
spec 34744 5 34745
subst 34723 34726 34724 34741 34746
subst 34723 34724 34698 34725 34747
refl 34720
law 34749
subst 34722 34714 34698 34748 34750
+ 1 34717
= 34718 34752
= 34716 1
+ 52 64
+ 16391 16559
+ 1 16559
= 34756 34757
refl 34755
law 34759
subst 34758 52 1 16394 34760
spec 29926 5 29927
subst 34754 34755 34706 34761 34762
refl 34715
law 34764
subst 34753 34713 34706 34763 34765
subst 34719 34720 34707 34751 34766
* 34703 1
+ 59 19696
= 34768 34769
spec 79 112 29937
spec 34770 3962 34771
subst 34705 34715 34707 34767 34772
subst 34705 34707 34700 34712 34773
* 10698 6
* 34703 168
= 34776 34768
refl 34775
law 34778
subst 34777 6 3962 32313 34779
spec 30232 1 30233
subst 34693 113 10698 34781 34695
subst 34676 34775 34702 34780 34782
subst 34676 34702 34700 34774 34783
subst 34701 34674 34700 34784 34695
+ 34698 34706
+ 19229 127
+ 34787 32551
= 34788 1
+ 64 112
+ 1 34790
+ 19183 34791
+ 16559 127
+ 5 34793
+ 19229 34794
= 34795 1
+ 19183 34790
+ 1 34797
+ 19229 34793
+ 5 34799
= 34800 8
+ 19229 19949
+ 16559 31751
= 34802 34803
spec 32736 64 32737
spec 34804 112 34805
refl 34798
law 34807
subst 34801 34797 34699 34806 34808
spec 32736 1 32737
spec 31753 34790 34810
subst 34796 34798 34700 34809 34811
+ 112 34706
+ 19183 34813
+ 127 32551
+ 19229 34815
= 34816 31751
= 34815 1
+ 112 64
+ 1 34819
+ 127 16559
+ 5 34821
= 34822 8
spec 30232 64 30233
refl 34820
law 34825
subst 34823 34819 34790 34824 34826
spec 10623 64 30249
subst 34818 34820 34791 34827 34828
refl 34814
law 34830
subst 34817 34813 34791 34829 34831
+ 34787 1
+ 19229 128
= 34833 34834
+ 19185 5
+ 34836 1
= 34837 32732
all 34838
spec 23 19183 3106
spec 34839 112 34840
spec 34835 34706 34841
subst 34789 34814 34792 34832 34842
subst 34789 34792 34700 34812 34843
+ 34698 33500
+ 34787 34191
= 34846 34833
= 34191 1
= 34191 59
subst 34849 6 3962 32313 34650
subst 34848 34713 34706 34763 34850
refl 34845
law 34852
subst 34847 33500 34706 34851 34853
= 34672 34659
= 34671 1
= 34671 19696
subst 34857 6 3962 32313 34689
subst 34856 34714 34698 34748 34858
refl 34656
law 34860
subst 34855 34596 34698 34859 34861
subst 34673 34845 34786 34854 34862
subst 34673 34786 34700 34844 34863
subst 34673 34700 34674 34785 34864
subst 34673 34674 34657 34697 34865
mp 34658 34670 34866
mp 34630 34655 34867
mp 15018 3106 34868
intro 34869
gen 34870
mp 116 3106 34871
intro 34872
dne 34873
intro 34874
intro 34875
gen 34876
gen 34877
gen 34878
mp 227 34629 34879
intro 34880
+ 5 193
= 34882 0
= 193 0
imp 34883 34884
imp 217 34885
all 34886
= 6108 0
imp 34888 1495
ind 217
mp 34889 34890 23958
= 9 0
nz 8
law 34893
= 938 1
+ 17 6
= 1 34896
addS 5 1
law 34898
refl 34882
law 34900
subst 34897 34882 9 34899 34901
subst 34895 34882 0 3106 34902
mp 34892 34894 34903
intro 34904
dne 34905
intro 34906
intro 34907
gen 34908
mp 34887 34891 34909
gen 34910
mp 219 34881 34911
intro 34912
spec 26997 1 26998
mp 108 34914 3106
mp 187 34915 3106
mp 186 23964 34916
mp 204 34917 3106
mp 16109 23960 34918
intro 34919
dne 34920
intro 34921
intro 34922
gen 34923
gen 34924
mp 215 34913 34925
intro 34926
spec 2300 1 3106
= 15117 1
= 1 133
refl 135
law 34931
subst 34930 135 17 3106 34932
subst 3348 17 135 34933 3664
= 15117 128
+ 51 10698
+ 112 193
+ 127 6
= 1 34938
= 34938 1
+ 127 3962
= 34941 1
+ 51 5890
= 34943 231
refl 10619
law 34945
subst 34944 113 10698 34781 34946
+ 127 231
+ 51 128
= 34948 34949
spec 30241 51 30242
spec 34950 1 34951
subst 34942 10619 34936 34947 34952
= 34938 128
refl 34937
law 34955
subst 34954 193 231 32341 34956
subst 34940 10618 34936 34953 34957
subst 34939 34937 34936 34958 34956
+ 4067 1
+ 29999 5
= 34961 1
+ 29999 1
= 34963 34949
spec 6740 112 6741
spec 34964 1 34965
subst 34962 10619 34936 34947 34966
= 15117 13
refl 680
law 34969
subst 34968 298 4067 30781 34970
subst 34929 34960 34936 34967 34971
subst 34929 34936 34937 34959 34972
subst 34935 193 5 33054 34973
subst 34929 135 17 34934 34974
mp 2265 34928 34975
intro 34976
mp 2302 3106 34977
intro 34978
gen 34979
mp 196 14217 34980
intro 34981
dne 34982
mp 2268 3106 34983
intro 34984
= 112 113
= 1 10707
refl 10705
law 34988
subst 34987 10705 17 10711 34989
subst 34986 0 1 14205 34990
subst 3376 25 5 3106 34991
mp 37 3106 34992
intro 34993
dne 34994
mp 2268 3106 34995
intro 34996
mp 192 34985 34997
intro 34998
dne 34999
mp 2268 3106 35000
intro 35001
gen 35002
mp 107 3106 35003
intro 35004
dne 35005
intro 35006
intro 35007
gen 35008
gen 35009
mp 211 34927 35010
intro 35011
imp 1908 2583
all 35013
imp 206 35014
all 35015
imp 97 89
imp 35017 4178
all 35018
ind 206
mp 97 3106 14169
intro 35021
dne 35022
intro 35023
gen 35024
mp 35019 35020 35025
spec 175 1 3106
spec 174 17 35027
spec 34591 1 3106
imp 650 25513
spec 175 17 3106
spec 35030 1 35031
mp 121 35032 3106
subst 15026 193 5 33054 35033
mp 2268 3106 35034
intro 35035
mp 287 35029 35036
mp 279 35028 35037
subst 34178 193 5 33054 35038
mp 14116 3106 35039
intro 35040
gen 35041
mp 196 14217 35042
intro 35043
dne 35044
mp 2583 3106 35045
intro 35046
spec 97 6 3106
subst 4379 0 1 14205 35048
mp 2583 3106 35049
intro 35050
mp 192 35047 35051
intro 35052
dne 35053
intro 35054
gen 35055
intro 35056
gen 35057
mp 35016 35026 35058
mp 207 35012 35059
intro 35060
imp 34884 89
= 6 193
imp 35063 89
all 35064
imp 35065 89
imp 35062 35066
imp 198 35067
all 35068
imp 1495 89
= 0 193
imp 35071 89
all 35072
imp 35073 89
imp 35070 35074
ind 198
mp 1495 3106 14172
intro 35077
dne 35078
intro 35079
mp 35075 35076 35080
= 193 193
spec 35064 1 3106
refl 193
law 35084
mp 35082 35083 35085
intro 35086
intro 35087
intro 35088
gen 35089
mp 35069 35081 35090
mp 199 35061 35091
intro 35092
spec 110 1 3106
spec 109 5 35094
subst 8705 5 1 3106 8818
mp 6786 35095 35096
mp 204 23965 35097
mp 16109 23960 35098
intro 35099
intro 35100
gen 35101
gen 35102
mp 190 35093 35103
intro 35104
nz 1
law 35106
= 34882 16142
+ 1 6
= 35109 6108
= 6 0
imp 35110 35111
+ 1 168
= 35113 13
= 168 5
imp 35114 35115
all 35116
spec 46 193 3106
spec 35117 0 35118
spec 35112 5 35119
= 34896 1
= 1 10705
refl 16142
law 35123
subst 35122 16142 5 16386 35124
subst 32285 5 16142 35125 3106
+ 17 3962
= 35127 1
spec 8104 1 8110
subst 35128 6738 32282 32292 35129
= 34896 25
subst 35131 193 231 32341 34901
subst 35121 31235 32282 35130 35132
subst 35121 32282 7 32318 35133
subst 35121 7 16142 35126 35134
mp 35108 35120 35135
mp 34884 35107 35136
mp 89 3106 35137
intro 35138
gen 35139
mp 179 3106 35140
intro 35141
dne 35142
intro 35143
gen 35144
mp 182 35105 35145
intro 35146
spec 34460 1 3106
+ 298 5
= 35149 193
refl 25
law 35151
subst 4831 25 5 3106 35152
subst 8705 5 25 35153 8818
= 35149 1
+ 51 42
s 25
= 1 2635
= 2635 1
+ 42 51
+ 5 112
+ 35161 51
= 35162 1
+ 1 8063
spec 31236 17 31238
+ 1 5447
+ 5 10702
= 35167 8
refl 35166
law 35169
subst 35168 5447 8063 10701 35170
+ 35161 1
= 35172 8106
spec 22 17 29814
spec 35173 51 35174
subst 35163 35166 35164 35171 35175
subst 35163 35164 35156 35165 35176
s 42
= 1 35162
+ 42 0
s 35180
+ 35161 0
s 35182
= 35183 193
add0 42
law 35185
refl 35181
law 35187
subst 35184 35180 42 35186 35188
addS 42 0
law 35190
subst 35163 35181 35178 35189 35191
refl 35160
law 35193
subst 35179 35160 35178 35192 35194
= 2635 193
spec 10699 1 10700
refl 35157
law 35198
subst 35196 25 42 35197 35199
subst 35159 35178 35160 35195 35200
subst 35159 35160 35156 35177 35201
subst 35158 35157 35156 35202 35199
+ 4067 5
= 35204 1
+ 51 135
= 35206 231
refl 8103
law 35208
subst 35207 25 42 35197 35209
= 34960 10619
spec 6740 17 6741
spec 35211 1 35212
subst 35205 8103 35156 35210 35213
= 35149 13
refl 169
law 35216
subst 35215 168 8063 10721 35217
subst 35155 32293 35156 35214 35218
subst 35155 35156 35157 35203 35219
subst 35150 25 5 35154 35220
mp 170 35148 35221
intro 35222
mp 34462 3106 35223
intro 35224
gen 35225
mp 107 3106 35226
intro 35227
dne 35228
intro 35229
gen 35230
gen 35231
mp 176 35147 35232
intro 35233
spec 130 1 3106
+ 113 5
= 35236 18
= 10642 113
= 5890 112
imp 35238 35239
= 27527 8
= 27526 5
imp 35241 35242
all 35243
spec 40 113 3106
spec 35244 17 35245
spec 35240 5 35246
+ 5890 17
= 35248 1
+ 1 35161
+ 133 5
= 1 35251
= 35251 1
+ 17 127
+ 35254 5
= 35255 1
+ 5 10698
spec 32 112 11830
+ 17 5890
= 35259 25
refl 8106
law 35261
subst 35260 113 10698 34781 35262
+ 35254 1
+ 17 128
= 35264 35265
spec 8124 112 8125
spec 35266 1 35267
subst 35256 8106 35257 35263 35268
subst 35256 35257 35250 35258 35269
= 35251 13
spec 30232 5 30233
refl 159
law 35273
subst 35271 135 35161 35272 35274
subst 35253 35172 35250 35270 35275
subst 35252 159 35250 35276 35274
+ 10698 5
+ 34703 17
= 35279 1
+ 1 135
+ 5 133
= 35282 8
refl 35281
law 35284
subst 35283 135 35161 35272 35285
+ 34703 1
= 35287 10622
spec 22 112 29814
spec 35288 5 35289
subst 35280 35281 35250 35286 35290
= 35248 42
refl 35236
law 35293
subst 35292 113 10698 34781 35294
subst 35249 35278 35250 35291 35295
subst 35249 35250 159 35277 35296
subst 35249 159 18 3106 35297
mp 35237 35247 35298
mp 114 35235 35299
intro 35300
mp 132 3106 35301
intro 35302
gen 35303
mp 162 3106 35304
intro 35305
dne 35306
intro 35307
gen 35308
gen 35309
gen 35310
mp 167 35234 35311
intro 35312
+ 19685 1
= 35314 146
imp 35315 89
all 35316
imp 35317 89
+ 19687 1
= 35319 19685
imp 35320 89
all 35321
imp 35322 89
+ 19183 19696
+ 19685 35324
= 35325 146
spec 35321 35324 3106
+ 19229 64
+ 19687 35328
= 35329 16593
= 1 9656
refl 490
law 35332
subst 35331 490 127 3106 35333
subst 21212 127 490 35334 21349
* 9656 5
+ 19229 35336
+ 19687 35337
* 9656 1
= 35338 35339
refl 113
law 35341
subst 8420 113 17 3106 35342
subst 3348 17 113 35343 3664
= 35338 1
+ 19183 19185
+ 19725 35346
+ 64 35347
* 490 113
* 9656 5890
= 1 35350
= 35350 1
* 11822 10698
* 11825 34703
= 35354 1
+ 64 19183
+ 19725 19185
+ 35356 35357
+ 16559 19229
+ 17320 19202
+ 35359 35360
= 35361 1
+ 19183 35357
+ 64 35363
+ 19229 35360
+ 16559 35365
= 35366 19949
+ 19229 29749
+ 17320 31751
= 35368 35369
spec 32736 19725 32737
spec 35370 19185 35371
refl 35364
law 35373
subst 35367 35363 35347 35372 35374
+ 35359 1
= 35376 34803
spec 20857 19183 20858
spec 35377 35357 35378
subst 35362 35364 35348 35375 35379
* 5 10698
* 379 10698
+ 35381 35382
* 17 34703
* 527 34703
+ 35384 35385
= 35386 1
+ 35356 35382
+ 35359 35385
= 35389 35376
= 35385 1
+ 19733 19685
+ 17328 19687
= 35393 1
+ 19725 19685
+ 17320 19687
= 35396 29749
refl 35395
law 35398
subst 35397 19685 19185 19690 35399
+ 1 19687
= 35393 35401
refl 35392
law 35403
subst 35402 19733 19725 19738 35404
subst 35394 35395 35357 35400 35405
* 527 8
+ 17328 16543
= 35407 35408
spec 19813 1 19814
spec 35409 112 35410
subst 35391 35392 35357 35406 35411
refl 35388
law 35413
subst 35390 35382 35357 35412 35414
+ 1 35385
= 35386 35416
= 35384 1
+ 59 19183
+ 69 19229
= 35420 32573
refl 35419
law 35422
subst 35421 59 64 19963 35423
spec 72 112 20383
subst 35418 35419 35356 35424 35425
refl 35383
law 35427
subst 35417 35381 35356 35426 35428
subst 35387 35388 35358 35415 35429
* 11825 1
+ 70 16543
= 35431 35432
spec 19997 379 19998
spec 35433 10698 35434
subst 35355 35383 35358 35430 35435
subst 35355 35358 35348 35380 35436
* 11822 113
* 11825 5890
= 35439 35431
refl 35438
law 35441
subst 35440 113 10698 34781 35442
* 1 5890
= 35350 35444
refl 35349
law 35446
subst 35445 490 11822 11881 35447
subst 35352 35438 35353 35443 35448
subst 35352 35353 35348 35437 35449
subst 35351 35349 35348 35450 35447
+ 19725 19183
+ 64 35452
+ 19185 35453
+ 17320 19229
+ 16559 35455
+ 19202 35456
= 35457 1
+ 19185 35452
+ 64 35459
+ 19202 35455
+ 16559 35461
= 35462 19949
= 35461 1
+ 19185 19183
+ 19725 35465
+ 19202 19229
+ 17320 35467
= 35468 29749
+ 19202 1
+ 1 19202
= 35470 35471
spec 15 19185 3106
spec 35472 19183 35473
refl 35466
law 35475
subst 35469 35465 35346 35474 35476
+ 19202 29749
+ 17320 35470
= 35478 35479
+ 19223 8
+ 19223 1
+ 5 35482
= 35481 35483
all 35484
spec 34 19185 3106
spec 35485 19725 35486
spec 35480 19183 35487
subst 35464 35466 35347 35477 35488
refl 35460
law 35490
subst 35463 35459 35347 35489 35491
+ 19202 19949
+ 16559 35470
= 35493 35494
spec 35485 64 35486
spec 35495 35452 35496
subst 35458 35460 35348 35492 35497
* 490 1
+ 19183 35499
+ 19185 35500
+ 19202 35337
= 35502 35470
= 35337 1
+ 64 19725
+ 19183 35505
+ 16559 17320
+ 19229 35507
= 35508 1
+ 19183 19725
+ 64 35510
+ 19229 17320
+ 16559 35512
= 35513 19949
spec 32574 19725 32575
refl 35511
law 35516
subst 35514 35510 35452 35515 35517
spec 34804 19725 34805
subst 35509 35511 35453 35518 35519
= 35337 31751
= 35336 1
* 11822 1
* 11825 5
= 35524 1
+ 59 19733
+ 69 17328
= 35527 1
+ 64 19733
+ 16559 17328
= 35530 19949
refl 35529
law 35532
subst 35531 19733 19725 19738 35533
= 35527 20397
refl 35526
law 35536
subst 35535 59 64 19963 35537
subst 35528 35529 35505 35534 35538
spec 35433 1 35434
subst 35525 35526 35505 35539 35540
= 35336 64
refl 35499
law 35543
subst 35542 490 11822 11881 35544
subst 35522 35523 35505 35541 35545
refl 35500
law 35547
subst 35521 35499 35505 35546 35548
subst 35504 35506 35453 35520 35549
refl 35501
law 35551
subst 35503 35500 35453 35550 35552
+ 1 35337
= 35338 35554
+ 19685 35500
refl 35556
law 35557
subst 35555 19685 19185 19690 35558
subst 35345 35501 35454 35553 35559
subst 35345 35454 35348 35498 35560
subst 35345 35348 35349 35451 35561
subst 35340 113 17 35344 35562
subst 35330 490 127 35335 35563
mp 35326 35327 35564
intro 35565
mp 35323 3106 35566
intro 35567
gen 35568
mp 116 3106 35569
intro 35570
dne 35571
mp 35318 3106 35572
intro 35573
gen 35574
mp 131 3106 35575
intro 35576
dne 35577
intro 35578
intro 35579
gen 35580
gen 35581
gen 35582
gen 35583
mp 158 35313 35584
intro 35585
+ 1158 1
= 35587 133
imp 35588 89
all 35589
imp 35590 89
+ 11400 1
= 35592 1158
imp 35593 89
all 35594
imp 35595 89
+ 1158 8
= 35597 133
spec 35594 8 3106
+ 11400 18
= 35600 10698
= 35600 10207
= 35600 1
+ 5 22319
+ 1 35604
+ 490 113
+ 9656 5890
= 1 35607
= 35607 1
+ 11822 10698
+ 11825 34703
= 35611 1
+ 1 22319
+ 5 35613
spec 32 22319 11830
+ 379 10698
+ 5 35616
+ 527 34703
+ 17 35618
= 35619 25
= 35618 1
+ 1 1158
+ 5 11400
= 35623 8
spec 11842 112 11843
refl 35622
law 35626
subst 35624 1158 22319 35625 35627
spec 11850 112 11856
subst 35621 35622 35613 35628 35629
refl 35617
law 35631
subst 35620 35616 35613 35630 35632
spec 11864 10698 11865
subst 35612 35617 35614 35633 35634
subst 35612 35614 35605 35615 35635
+ 11822 113
+ 11825 5890
= 35638 11862
refl 35637
law 35640
subst 35639 113 10698 34781 35641
+ 1 5890
= 35607 35643
refl 35606
law 35645
subst 35644 490 11822 11881 35646
subst 35609 35637 35610 35642 35647
subst 35609 35610 35605 35636 35648
subst 35608 35606 35605 35649 35646
+ 22319 13
+ 127 527
+ 35652 11890
= 35653 1
+ 112 11893
+ 127 11895
= 35656 1
+ 112 11822
+ 1 35658
+ 127 11825
+ 5 35660
= 35661 8
+ 127 25
= 35663 35265
spec 30241 5 30242
spec 35664 379 35665
refl 35659
law 35667
subst 35662 35658 35604 35666 35668
spec 10623 11822 30249
subst 35657 35659 35605 35669 35670
+ 112 11919
+ 127 11921
= 35673 128
refl 35672
law 35675
subst 35674 11919 11893 11931 35676
+ 35652 1
+ 127 1275
= 35678 35679
+ 490 1
= 35681 11913
all 35682
spec 23 112 3106
spec 35683 379 35684
spec 35680 13 35685
subst 35654 35672 35655 35677 35686
subst 35654 35655 35605 35671 35687
+ 22319 8
+ 35652 18
= 35690 35678
refl 35689
law 35692
subst 35691 8 13 11949 35693
= 35600 11697
refl 35597
law 35696
subst 35695 1158 22319 35625 35697
subst 35603 35689 35651 35694 35698
subst 35603 35651 35605 35688 35699
subst 35603 35605 35606 35650 35700
subst 35602 113 17 35344 35701
subst 35601 490 127 35335 35702
mp 35598 35599 35703
intro 35704
mp 35596 3106 35705
intro 35706
gen 35707
mp 116 3106 35708
intro 35709
dne 35710
mp 35591 3106 35711
intro 35712
gen 35713
mp 131 3106 35714
intro 35715
dne 35716
intro 35717
intro 35718
gen 35719
gen 35720
gen 35721
gen 35722
mp 145 35586 35723
intro 35724
= 10621 17
spec 34375 8 3106
+ 379 18
= 35728 1
= 35728 13
= 1 27526
subst 35731 5890 112 3106 27643
subst 11699 112 5890 35732 11813
+ 1 34703
+ 27526 5
= 1 35735
= 35735 1
+ 27815 5
= 35738 1
+ 5 11823
spec 32 127 11830
+ 17 490
= 35742 25
refl 10622
law 35744
subst 35743 128 11823 11875 35745
+ 27815 1
= 35747 11904
spec 8124 127 8125
spec 35748 1 35749
subst 35739 10622 35740 35746 35750
subst 35739 35740 35734 35741 35751
= 35735 13
spec 11873 5 11874
refl 10642
law 35755
subst 35753 5890 34703 35754 35756
subst 35737 35287 35734 35752 35757
subst 35736 10642 35734 35758 35756
+ 127 13
+ 379 11890
= 35761 1
+ 5 27526
= 35763 8
refl 35643
law 35765
subst 35764 5890 34703 35754 35766
spec 11915 5 11916
subst 35762 35643 35734 35767 35768
= 35728 11438
refl 10621
law 35771
subst 35770 8 13 11949 35772
subst 35729 35760 35734 35769 35773
subst 35729 35734 10642 35759 35774
subst 35730 5890 112 35733 35775
subst 35729 113 17 35344 35776
mp 35726 35727 35777
intro 35778
mp 34377 3106 35779
intro 35780
gen 35781
mp 116 3106 35782
intro 35783
dne 35784
mp 29372 3106 35785
intro 35786
gen 35787
mp 116 3106 35788
intro 35789
dne 35790
intro 35791
intro 35792
gen 35793
gen 35794
gen 35795
mp 126 35725 35796
intro 35797
= 16142 1
spec 106 0 3106
= 10705 1
subst 35801 5 1 3106 16386
mp 35799 35800 35802
intro 35803
intro 35804
gen 35805
gen 35806
mp 111 35798 35807
intro 35808
= 6125 193
spec 100 51 3106
= 1 6
subst 35812 193 231 32341 35085
subst 32327 231 193 35813 32325
mp 35810 35811 35814
intro 35815
gen 35816
mp 103 35809 35817
intro 35818
spec 95 1 3106
spec 3 1 3106
mp 3 35820 35821
intro 35822
gen 35823
mp 98 35819 35824
intro 35825
= 6108 1
spec 90 0 3106
mp 35827 35828 32331
intro 35829
gen 35830
mp 93 35826 35831
intro 35832
* 69 193
* 17 221
= 35834 35835
imp 84 35836
all 35837
* 1 0
* 5 35839
= 1547 35840
ind 84
* 69 0
= 35843 1
* 5 0
* 17 0
= 35846 70
= 1 35845
mul0 1
law 35849
refl 35839
law 35851
subst 35848 35839 0 35850 35852
refl 35845
law 35854
subst 35847 0 35839 35853 35855
= 1 35846
mul0 5
law 35858
subst 35857 35845 0 35859 35855
subst 14163 35845 35840 35856 35860
mul0 59
law 35862
subst 35844 0 35840 35861 35863
mp 35841 35842 35864
* 363 6
= 35866 1
+ 82 69
* 363 5
+ 35869 363
= 35870 1
+ 83 69
+ 32977 363
= 35873 1
+ 59 5
* 17 35875
+ 69 17
* 112 35877
= 35878 253
= 1 34677
mulS 5 1
law 35881
refl 221
law 35883
subst 35880 221 35875 35882 35884
refl 35876
law 35886
subst 35879 35875 221 35885 35887
= 1 35878
+ 69 1
* 112 35890
+ 32977 253
= 35891 35892
spec 30636 59 30637
spec 35893 5 35894
subst 35889 35876 35872 35895 35887
subst 35874 35876 35835 35888 35896
= 35870 32091
refl 35868
law 35899
subst 35898 82 83 3106 35900
subst 35871 35872 35835 35897 35901
mulS 69 1
law 35903
subst 35867 35868 35835 35902 35904
intro 35905
gen 35906
mp 35838 35865 35907
gen 35908
gen 35909
mp 87 35833 35910
intro 35911
* 5292 5
= 35913 1
* 1 18
* 5 5292
= 35916 1
+ 19960 64
+ 19183 16559
= 35919 1
+ 70 64
+ 148 16559
+ 148 1
= 35922 35923
spec 66 1 3106
spec 65 5 35925
refl 35921
law 35927
subst 35924 64 59 35926 35928
= 35919 34757
spec 65 17 35925
refl 35918
law 35932
subst 35930 19960 70 35931 35933
subst 35920 35921 77 35929 35934
* 5 113
+ 19183 59
= 35936 35937
spec 73 17 29912
spec 35938 5 35939
subst 35917 35918 77 35935 35940
* 5292 1
* 1 5292
= 35942 35943
spec 66 18 3106
spec 35944 1 35945
subst 35914 35915 77 35941 35946
gen 35947
gen 35948
gen 35949
mp 81 35912 35950
intro 35951
* 17 34882
+ 69 220
= 35953 35954
imp 72 35955
all 35956
* 5 6108
+ 59 35845
= 35958 35959
ind 72
* 17 16142
= 35962 1
= 69 1
+ 59 0
+ 69 0
= 35966 35890
refl 35965
law 35968
subst 35967 0 35845 35860 35969
= 1 35966
add0 59
law 35972
subst 35971 35965 59 35973 35969
subst 35964 35965 35959 35970 35974
= 35962 70
refl 35958
law 35977
subst 35976 6108 1 32331 35978
subst 35963 59 35959 35975 35979
mp 35960 35961 35980
* 112 34896
= 35982 1
* 17 9
* 112 938
= 35985 1
+ 68 17
* 112 18
+ 35988 112
= 35989 1
+ 71 17
+ 363 148
+ 35992 112
= 35993 1
+ 70 17
+ 69 35995
+ 148 112
+ 363 35997
+ 363 1
= 35998 35999
mulS 17 1
law 36001
subst 34597 220 35995 36002 34599
refl 35996
law 36004
subst 36000 35995 220 36003 36005
+ 35992 1
+ 363 35923
= 36007 36008
+ 21031 5
+ 36010 1
+ 21031 8
= 36011 36012
all 36013
spec 23 69 3106
spec 36014 70 36015
spec 36009 17 36016
subst 35994 35996 35954 36006 36017
= 35989 10698
refl 35987
law 36020
subst 36019 68 71 3106 36021
subst 35990 35991 35954 36018 36022
mulS 17 8
law 36024
subst 35986 35987 35954 36023 36025
= 35982 253
refl 35953
law 36028
subst 36027 34882 9 34899 36029
subst 35983 35984 35954 36026 36030
intro 36031
gen 36032
mp 35957 35981 36033
gen 36034
gen 36035
mp 75 35952 36036
intro 36037
= 221 33834
imp 65 36039
all 36040
= 35839 48
ind 65
= 35845 1
* 0 5
= 1 36045
spec 49 1 3106
refl 48
law 36048
subst 36046 48 0 36047 36049
subst 36044 0 48 36050 35850
mp 36042 36043 36051
= 34677 1
= 35877 1
+ 64 5
= 1 27013
spec 62 1 3106
spec 61 5 36057
refl 33834
law 36059
subst 36056 33834 36055 36058 36060
= 35877 42
refl 35875
law 36063
subst 36062 59 64 3106 36064
subst 36054 36055 33834 36061 36065
subst 36053 35875 33834 36066 35882
intro 36067
gen 36068
mp 36041 36052 36069
gen 36070
mp 67 36038 36071
intro 36072
* 6 193
+ 221 193
= 36074 36075
imp 61 36076
all 36077
+ 35839 0
= 33946 36079
ind 61
= 33950 1
+ 35845 0
= 1 36083
add0 35839
law 36085
refl 36079
law 36087
subst 36084 36079 35839 36086 36088
subst 14163 35839 36079 36089 35853
subst 36082 0 36079 36090 33954
mp 36080 36081 36091
* 168 6
= 36093 1
+ 753 168
= 36095 1
+ 60 6
+ 69 5
+ 36098 168
= 36099 1
+ 60 5
s 36101
+ 36098 17
s 36103
= 36104 1
+ 35875 1
s 36106
+ 35877 5
s 36108
= 36109 1
+ 35875 193
+ 35877 6
= 36112 35109
refl 36111
law 36114
subst 36113 35875 221 35885 36115
= 1 36112
addS 35875 1
law 36118
subst 36117 36111 36107 36119 36115
subst 36110 36111 36075 36116 36120
= 36104 193
+ 36098 1
+ 35890 5
= 36123 36124
+ 460 1
+ 35999 5
= 36126 36127
all 36128
spec 29 59 3106
spec 36129 1 36130
spec 36125 5 36131
refl 36102
law 36133
subst 36122 36101 36106 36132 36134
subst 36105 36107 36075 36121 36135
addS 60 5
law 36137
subst 36100 36102 36075 36136 36138
= 36095 35113
subst 36140 58 60 3106 34070
subst 36096 36097 36075 36139 36141
mulS 6 1
law 36143
subst 36094 34068 36075 36142 36144
intro 36145
gen 36146
mp 36078 36092 36147
gen 36148
mp 63 36073 36149
intro 36150
* 51 193
= 36152 193
imp 56 36153
all 36154
= 12147 0
ind 56
mp 36156 36157 12214
* 51 6
= 36159 1
+ 55 51
+ 734 51
= 36162 1
+ 55 0
s 36164
+ 734 0
s 36166
= 36167 1
s 55
= 735 193
refl 36169
law 36171
subst 36170 55 1 3106 36172
= 36167 193
add0 55
law 36175
refl 36165
law 36177
subst 36174 36164 55 36176 36178
subst 36168 36169 193 36173 36179
addS 55 0
law 36181
subst 36163 36165 193 36180 36182
mulS 51 1
law 36184
subst 36160 36161 193 36183 36185
intro 36186
gen 36187
mp 36155 36158 36188
mp 57 36151 36189
intro 36190
= 16391 1
+ 35839 1
+ 35845 5
= 36194 1
= 36194 13
refl 36193
law 36197
subst 36196 35839 0 35850 36198
subst 36195 2 1 35821 36199
mulS 1 0
law 36201
subst 36192 36193 1 36200 36202
gen 36203
mp 54 36191 36204
intro 36205
* 0 193
= 36207 0
imp 49 36208
all 36209
* 0 0
= 36211 0
ind 49
mul0 0
law 36214
mp 36212 36213 36215
* 0 6
= 36217 1
+ 48 0
+ 36045 0
= 36220 1
add0 48
law 36222
subst 36221 48 0 3106 36223
mulS 0 1
law 36225
subst 36218 36219 0 36224 36226
intro 36227
gen 36228
mp 36210 36216 36229
mp 50 36206 36230
intro 36231
= 113 25
imp 36233 15018
= 128 8
imp 36235 34610
all 36236
spec 40 17 3106
spec 36237 5 36238
spec 36234 1 36239
= 135 1
= 35161 1
spec 14 5 32324
subst 36242 13 8 36243 3106
subst 36241 42 8 36244 35197
mp 36 36240 36245
intro 36246
gen 36247
gen 36248
gen 36249
mp 47 36232 36250
intro 36251
+ 17 193
= 36253 34882
imp 36254 37
imp 38 36255
all 36256
= 16142 6108
imp 36258 104
ind 38
subst 35801 6108 1 32331 3106
subst 8730 16142 1 36261 35125
intro 36262
mp 36259 36260 36263
= 35157 9
inj 25 8
law 36266
+ 112 6
= 36268 1
subst 36269 34882 9 34899 3106
= 1 36268
addS 17 1
law 36272
refl 36253
law 36274
subst 36271 36253 35157 36273 36275
subst 35159 36253 9 36270 36276
mp 36265 36267 36277
mp 36 3106 36278
intro 36279
intro 36280
gen 36281
mp 36257 36264 36282
gen 36283
gen 36284
mp 41 36252 36285
intro 36286
+ 112 18
= 36288 1
+ 5292 5
= 36290 1
+ 11890 1
+ 17 112
+ 36293 1
= 36294 30499
spec 8124 17 8125
spec 36295 1 36296
= 36290 13
spec 10699 5 10700
refl 19
law 36300
subst 36298 18 11890 36299 36301
subst 36291 36292 31 36297 36302
= 1 36290
+ 5292 1
= 36305 30498
spec 10644 5 10645
spec 36306 1 36307
subst 36304 19 20 36308 36301
subst 36289 19 31 36303 36309
gen 36310
gen 36311
gen 36312
mp 35 36287 36313
intro 36314
+ 17 13
+ 135 17
= 1 36317
spec 10644 1 10645
spec 8123 5 36319
refl 26
law 36321
subst 36318 26 36316 36320 36322
= 36288 113
refl 20
law 36325
subst 36324 8 13 11949 36326
subst 36289 36316 26 36323 36327
subst 36291 20 26 36328 36308
gen 36329
gen 36330
gen 36331
mp 30 36315 36332
intro 36333
+ 18 193
+ 17 34882
= 36335 36336
imp 21 36337
all 36338
+ 8 0
+ 5 6108
= 36340 36341
ind 21
+ 18 0
= 36344 1
= 18 25
= 1 16142
refl 6108
law 36348
subst 36347 6108 1 32331 36349
subst 36346 1 6108 36350 15965
add0 8
law 36352
subst 36345 8 36341 36351 36353
mp 36342 36343 36354
+ 5292 6
= 36356 1
s 19
s 36290
= 36359 1
s 20
s 36288
= 36362 1
+ 17 9
+ 112 938
= 36365 113
refl 36364
law 36367
subst 36366 9 34882 34902 36368
= 1 36365
addS 17 8
law 36371
subst 36370 36364 36361 36372 36368
subst 36363 36364 36336 36369 36373
= 36359 193
refl 36358
law 36376
subst 36375 19 20 3106 36377
subst 36360 36361 36336 36374 36378
addS 18 1
law 36380
subst 36357 36358 36336 36379 36381
intro 36382
gen 36383
mp 36339 36355 36384
gen 36385
gen 36386
mp 24 36334 36387
intro 36388
= 34882 32277
imp 14 36390
all 36391
= 6108 2
ind 14
= 1 3537
refl 2
law 36396
subst 36395 2 1 35821 36397
subst 35799 1 2 36398 32331
mp 36393 36394 36399
s 13
= 1 32280
spec 11 1 3106
spec 10 5 36403
subst 36402 32277 36401 36404 32343
= 938 193
refl 9
law 36407
subst 36406 8 13 3106 36408
subst 34895 36401 32277 36405 36409
subst 35121 9 32277 36410 34899
intro 36411
gen 36412
mp 36392 36400 36413
gen 36414
mp 16 36389 36415
intro 36416
+ 6 193
s 34882
= 36418 36419
imp 10 36420
all 36421
+ 193 0
= 36423 32328
ind 10
+ 6 0
= 36426 1
subst 35063 1 6108 36350 35085
add0 193
law 36429
subst 36427 193 32328 36428 36430
mp 36424 36425 36431
+ 168 6
= 36433 1
s 7
s 32283
= 36436 1
s 9
s 938
= 36439 193
refl 36438
law 36441
subst 36440 9 34882 34902 36442
= 36436 193
refl 36435
law 36445
subst 36444 7 9 3106 36446
subst 36437 36438 36419 36443 36447
addS 6 1
law 36449
subst 36434 36435 36419 36448 36450
intro 36451
gen 36452
mp 36422 36432 36453
gen 36454
mp 12 36417 36455
intro 36456
+ 0 193
= 36458 193
imp 3 36459
all 36460
ind 3
mp 3492 36462 3656
+ 0 6
= 36464 1
s 2
= 3538 193
refl 36466
law 36468
subst 36467 2 1 3106 36469
addS 0 1
law 36471
subst 36465 36466 193 36470 36472
intro 36473
gen 36474
mp 36461 36463 36475
mp 4 36457 36476"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 3
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 2 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 6 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 3 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ n0)) → False)) → False) → (((n4 + n6) = n0) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n6) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n6 + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n6 + n8) = n4) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n5 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 + n7))) → False)) → False) → False)) → False))))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = (Nat.succ n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n1) → False)) → False) → (((n5 + n7) = n0) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n9 : Nat, ((n3 = ((n9 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n7) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n7 + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n7 + n9) = n5) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n7) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n7) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n7) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n6 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n9 : Nat, ((n3 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n8))) → False)) → False) → False)) → False))))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ n0)) → False)) → False) → (((n6 + n8) = n0) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = n8) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n8 + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n8 + n10) = n6) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n6) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n6) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n8) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n8) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n8) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n7 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n9))) → False)) → False) → False)) → False))))))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((n6 + n8) = (Nat.succ n0)) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = n8) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n8 + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n8 + n10) = n6) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n6) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n6) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n8) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n8) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n8) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n7 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n9))) → False)) → False) → False)) → False))))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ (Nat.succ (Nat.succ n0)))) → False)) → False) → (((n6 + n8) = (Nat.succ (Nat.succ n0))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = n8) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n8 + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n8 + n10) = n6) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n6) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n6) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n8) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n8) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n8) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n7 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n9))) → False)) → False) → False)) → False))))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ n0)))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ n0)))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n1 + n2))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ n0))) → (((n4 + n6) = n0) → (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n8 : Nat, (((Nat.succ n4) + n8) = n6)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n6 + n8) = n4)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n6 + n8) = n4) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) → ((∃ n8 : Nat, (((Nat.succ (n5 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 + n7))))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)))))))) → (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = (Nat.succ n0))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = (Nat.succ n0))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n1)) → (((n5 + n7) = n0) → (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n9 : Nat, (n3 = ((n9 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n9 : Nat, (((Nat.succ n5) + n9) = n7)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n7 + n9) = n5)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n7 + n9) = n5) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n7)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n7) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n7) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) → ((∃ n9 : Nat, (((Nat.succ (n6 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n9 : Nat, (n3 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n8))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ n0))) → (((n6 + n8) = n0) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n10 : Nat, (((Nat.succ n6) + n10) = n8)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n8 + n10) = n6)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + n10) = n6) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n6)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n6) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n8)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n8) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n8) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) → ((∃ n10 : Nat, (((Nat.succ (n7 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n9))))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n1)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ (Nat.succ n0)))) → (((n6 + n8) = (Nat.succ n0)) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n10 : Nat, (((Nat.succ n6) + n10) = n8)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n8 + n10) = n6)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + n10) = n6) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n6)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n6) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n8)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n8) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n8) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) → ((∃ n10 : Nat, (((Nat.succ (n7 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n9))))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ (Nat.succ (Nat.succ n0))))) → (((n6 + n8) = (Nat.succ (Nat.succ n0))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n10 : Nat, (((Nat.succ n6) + n10) = n8)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n8 + n10) = n6)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + n10) = n6) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n6)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n6) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n8)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n8) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n8) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) → ((∃ n10 : Nat, (((Nat.succ (n7 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n9))))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ n0)))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ n0)))) * n5))) + n3)))))))) → (n3 = (n1 + n2)))))))))))))) :=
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
