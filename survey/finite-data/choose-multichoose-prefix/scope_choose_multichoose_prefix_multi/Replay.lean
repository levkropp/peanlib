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
* 83 4
s 141
= 140 142
imp 143 10
all 144
imp 145 10
v n5
* 2 142
+ 148 82
= 147 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 146 154
imp 155 10
* 1 4
s 157
= 32 158
imp 159 10
all 160
imp 161 10
* 2 158
+ 163 6
= 147 164
imp 165 10
all 166
imp 167 10
imp 168 10
imp 162 169
imp 170 10
= 3 26
imp 172 10
all 173
imp 174 10
* 1 33
s 176
= 25 177
imp 178 10
all 179
imp 180 10
* 2 177
+ 182 14
= 40 183
imp 184 10
all 185
imp 186 10
imp 187 10
imp 181 188
imp 189 10
+ 0 147
s 191
+ 192 2
= 193 147
imp 194 10
all 195
imp 196 10
= 2 82
imp 197 198
+ 147 2
= 200 191
imp 201 10
all 202
imp 203 10
+ 40 0
+ 26 40
= 205 206
v n11
v n13
+ 208 209
= 25 210
imp 211 10
all 212
imp 213 10
imp 214 120
all 215
all 216
s 147
+ 218 2
v n9
+ 220 208
s 221
* 222 6
s 223
= 219 224
imp 225 10
all 226
imp 227 10
* 2 224
+ 229 147
= 14 230
imp 231 10
all 232
imp 233 10
imp 234 10
imp 228 235
imp 236 10
imp 237 10
imp 217 238
imp 239 10
imp 240 10
imp 100 241
imp 242 10
imp 243 10
all 244
imp 245 10
imp 246 10
all 247
imp 248 10
= 25 209
imp 250 10
all 251
imp 252 10
imp 253 120
all 254
all 255
+ 5 2
s 208
* 258 6
s 259
= 257 260
imp 261 10
all 262
imp 263 10
* 2 260
+ 265 4
= 14 266
imp 267 10
all 268
imp 269 10
imp 270 10
imp 264 271
imp 272 10
imp 273 10
imp 256 274
imp 275 10
imp 276 10
imp 100 277
imp 278 10
imp 279 10
all 280
imp 281 10
imp 282 10
all 283
imp 284 10
= 25 40
imp 286 10
all 287
imp 288 10
imp 289 120
all 290
all 291
s 26
* 293 6
s 294
= 3 295
imp 296 10
all 297
imp 298 10
* 2 295
+ 300 0
= 14 301
imp 302 10
all 303
imp 304 10
imp 305 10
imp 299 306
imp 307 10
imp 308 10
imp 292 309
imp 310 10
imp 311 10
imp 100 312
imp 313 10
imp 314 10
all 315
imp 316 10
imp 317 10
all 318
imp 319 10
* 6 2
* 321 4
= 322 14
imp 323 10
imp 320 324
imp 325 10
imp 326 10
imp 285 327
imp 328 10
imp 329 10
imp 249 330
imp 331 10
imp 332 10
imp 207 333
imp 334 10
imp 335 10
all 336
imp 337 10
imp 338 10
all 339
imp 340 10
imp 341 10
all 342
imp 343 10
imp 344 10
all 345
imp 346 10
imp 204 347
imp 348 10
imp 199 349
imp 350 10
+ 14 6
s 352
+ 353 2
s 1
* 355 33
s 356
= 354 357
imp 358 10
all 359
imp 360 10
* 2 357
+ 362 352
= 40 363
imp 364 10
all 365
imp 366 10
imp 367 10
imp 361 368
imp 369 10
imp 351 370
imp 190 371
imp 175 372
all 373
all 374
all 375
+ 0 14
s 377
+ 378 2
= 379 24
imp 380 10
all 381
imp 382 10
imp 383 198
= 25 377
imp 385 10
all 386
imp 387 10
+ 218 0
+ 26 147
= 389 390
v n10
+ 208 392
= 25 393
imp 394 10
all 395
imp 396 10
imp 397 120
all 398
all 399
+ 220 40
s 401
* 402 6
s 403
= 219 404
imp 405 10
all 406
imp 407 10
* 2 404
+ 409 147
= 14 410
imp 411 10
all 412
imp 413 10
imp 414 10
imp 408 415
imp 416 10
imp 417 10
imp 400 418
imp 419 10
imp 420 10
imp 100 421
imp 422 10
imp 423 10
all 424
imp 425 10
imp 426 10
all 427
imp 428 10
s 392
= 25 430
imp 431 10
all 432
imp 433 10
imp 434 120
all 435
all 436
s 40
s 438
* 439 6
s 440
= 257 441
imp 442 10
all 443
imp 444 10
* 2 441
+ 446 4
= 14 447
imp 448 10
all 449
imp 450 10
imp 451 10
imp 445 452
imp 453 10
imp 454 10
imp 437 455
imp 456 10
imp 457 10
imp 100 458
imp 459 10
imp 460 10
all 461
imp 462 10
imp 463 10
all 464
imp 465 10
imp 466 327
imp 467 10
imp 468 10
imp 429 469
imp 470 10
imp 471 10
imp 391 472
imp 473 10
imp 474 10
all 475
imp 476 10
imp 477 10
all 478
imp 479 10
imp 480 10
all 481
imp 482 10
imp 483 10
all 484
imp 485 10
imp 388 486
imp 487 10
imp 384 488
imp 489 10
imp 376 490
imp 171 491
imp 156 492
all 493
all 494
all 495
all 496
all 497
+ 4 0
s 499
+ 500 2
= 501 4
imp 502 10
all 503
imp 504 10
= 6 82
imp 505 506
+ 4 2
= 508 499
imp 509 10
all 510
imp 511 10
+ 33 0
+ 33 26
= 513 514
v n12
+ 516 208
= 25 517
imp 518 10
all 519
imp 520 10
imp 521 120
all 522
all 523
+ 392 220
s 525
* 526 6
s 527
= 219 528
imp 529 10
all 530
imp 531 10
* 2 528
+ 533 147
= 14 534
imp 535 10
all 536
imp 537 10
imp 538 10
imp 532 539
imp 540 10
imp 541 10
imp 524 542
imp 543 10
imp 544 10
imp 100 545
imp 546 10
imp 547 10
all 548
imp 549 10
imp 550 10
all 551
imp 552 10
= 25 516
imp 554 10
all 555
imp 556 10
imp 557 120
all 558
all 559
* 430 6
s 561
= 257 562
imp 563 10
all 564
imp 565 10
* 2 562
+ 567 4
= 14 568
imp 569 10
all 570
imp 571 10
imp 572 10
imp 566 573
imp 574 10
imp 575 10
imp 560 576
imp 577 10
imp 578 10
imp 100 579
imp 580 10
imp 581 10
all 582
imp 583 10
imp 584 10
all 585
imp 586 10
* 321 147
= 588 14
imp 589 10
imp 320 590
imp 591 10
imp 592 10
imp 587 593
imp 594 10
imp 595 10
imp 553 596
imp 597 10
imp 598 10
imp 515 599
imp 600 10
imp 601 10
all 602
imp 603 10
imp 604 10
all 605
imp 606 10
imp 607 10
all 608
imp 609 10
imp 610 10
all 611
imp 612 10
imp 512 613
imp 614 10
imp 507 615
imp 616 10
= 501 0
imp 618 10
all 619
imp 620 10
imp 621 198
+ 0 2
= 623 499
imp 624 10
all 625
imp 626 10
+ 26 0
= 628 514
= 25 208
imp 630 10
all 631
imp 632 10
imp 633 120
all 634
all 635
s 220
* 637 6
s 638
= 257 639
imp 640 10
all 641
imp 642 10
* 2 639
+ 644 4
= 14 645
imp 646 10
all 647
imp 648 10
imp 649 10
imp 643 650
imp 651 10
imp 652 10
imp 636 653
imp 654 10
imp 655 10
imp 100 656
imp 657 10
imp 658 10
all 659
imp 660 10
imp 661 10
all 662
imp 663 10
imp 664 327
imp 665 10
imp 666 10
imp 553 667
imp 668 10
imp 669 10
imp 629 670
imp 671 10
imp 672 10
all 673
imp 674 10
imp 675 10
all 676
imp 677 10
imp 678 10
all 679
imp 680 10
imp 681 10
all 682
imp 683 10
imp 627 684
imp 685 10
imp 622 686
imp 687 10
= 6 2
imp 688 689
imp 617 690
all 691
all 692
all 693
all 694
imp 695 10
imp 498 696
imp 697 10
imp 698 10
imp 139 699
imp 700 10
imp 701 10
imp 81 702
imp 703 10"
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
= 0 0
imp 186 890
+ 127 112
= 892 379
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 772
all 899
all 900
+ 578 1
s 705
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 379
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 748 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 772
all 935
all 936
s 534
* 938 5
s 939
= 577 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 748 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 705
imp 966 89
all 967
imp 968 89
imp 969 772
all 970
all 971
* 844 5
s 973
= 680 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 748 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 379 112
= 1033 527
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 772
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 379
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 748 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 577 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 748 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 527
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 527 1
= 1104 534
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 772
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 379
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 748 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 772
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 577 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 748 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 705
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 379
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 748 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 577 735
imp 1259 89
all 1260
imp 1261 89
+ 740 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 775 1271
imp 1272 89
imp 1273 89
imp 748 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 680 735
imp 1318 89
all 1319
imp 1320 89
+ 740 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 775 1330
imp 1331 89
imp 1332 89
imp 748 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 680 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 748 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 534
imp 1369 89
all 1370
imp 1371 89
imp 1372 772
all 1373
all 1374
* 578 5
s 1376
= 680 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 748 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 577 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 748 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 298 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 379
imp 1463 89
all 1464
imp 1465 89
+ 534 112
= 1467 705
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 772
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 379
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 748 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 772
all 1508
all 1509
s 894
* 1511 5
s 1512
= 577 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 748 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 379
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 576
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 577 379
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 705
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 772
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 577 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 748 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 578
+ 1643 1
= 1644 576
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 772
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 379
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 748 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 379 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 582 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 244
all 1725
all 1726
= 680 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 390 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 577 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 527 112
= 1771 534
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 379
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 748 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 577 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 748 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 577 298
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 680 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 534
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 772
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 577 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 748 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 298
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 680 576
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 379
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 748 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
* 51 127
s 2043
= 231 2044
imp 2045 89
all 2046
imp 2047 89
* 1 2044
+ 2049 0
= 379 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2048 2055
imp 2056 89
= 680 527
imp 2058 89
all 2059
imp 2060 89
* 298 534
s 2062
= 169 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 17
= 705 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
+ 112 379
s 2077
+ 2078 1
= 2079 379
imp 2080 89
all 2081
imp 2082 89
imp 2083 191
+ 379 1
= 2085 2077
imp 2086 89
all 2087
imp 2088 89
+ 705 112
+ 527 705
= 2090 2091
+ 1035 1119
= 169 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 772
all 2098
all 2099
+ 794 1035
s 2101
* 2102 5
s 2103
= 902 2104
imp 2105 89
all 2106
imp 2107 89
* 1 2104
+ 2109 379
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2108 2115
imp 2116 89
imp 2117 89
imp 2100 2118
imp 2119 89
imp 2120 89
imp 748 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
= 577 1478
imp 2130 89
all 2131
imp 2132 89
+ 1483 127
= 17 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2133 2139
imp 2140 89
imp 2141 89
imp 1475 2142
imp 2143 89
imp 2144 89
imp 748 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 1618
imp 2154 89
imp 2155 89
imp 2129 2156
imp 2157 89
imp 2158 89
imp 2092 2159
imp 2160 89
imp 2161 89
all 2162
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
imp 2089 2173
imp 2174 89
imp 2084 2175
imp 2176 89
s 18
+ 2178 1
s 298
* 2180 534
s 2181
= 2179 2182
imp 2183 89
all 2184
imp 2185 89
* 1 2182
+ 2187 18
= 705 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2186 2193
imp 2194 89
imp 2177 2195
imp 2076 2196
imp 2061 2197
all 2198
all 2199
all 2200
+ 112 17
s 2202
+ 2203 1
= 2204 168
imp 2205 89
all 2206
imp 2207 89
imp 2208 191
= 169 2202
imp 2210 89
all 2211
imp 2212 89
+ 578 112
+ 527 379
= 2214 2215
+ 1035 894
= 169 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 772
all 2222
all 2223
+ 794 705
s 2225
* 2226 5
s 2227
= 902 2228
imp 2229 89
all 2230
imp 2231 89
* 1 2228
+ 2233 379
= 17 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 2241 89
imp 2224 2242
imp 2243 89
imp 2244 89
imp 748 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
= 169 1511
imp 2254 89
all 2255
imp 2256 89
imp 2257 772
all 2258
all 2259
s 903
* 2261 5
s 2262
= 577 2263
imp 2264 89
all 2265
imp 2266 89
* 1 2263
+ 2268 127
= 17 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2267 2274
imp 2275 89
imp 2276 89
imp 2260 2277
imp 2278 89
imp 2279 89
imp 748 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 1618
imp 2289 89
imp 2290 89
imp 2253 2291
imp 2292 89
imp 2293 89
imp 2216 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2213 2308
imp 2309 89
imp 2209 2310
imp 2311 89
imp 2201 2312
imp 639 2313
imp 2057 2314
all 2315
all 2316
all 2317
all 2318
all 2319
= 18 112
= 577 17
imp 2322 89
all 2323
imp 2324 89
imp 2325 191
= 25 127
imp 2327 89
all 2328
imp 2329 89
= 1033 534
imp 1796 1735
imp 2332 89
imp 2333 89
imp 2331 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2330 2348
imp 2349 89
imp 2326 2350
imp 2351 89
imp 1869 2352
imp 2321 2353
all 2354
all 2355
all 2356
all 2357
s 892
+ 2359 1
= 2360 127
imp 2361 89
all 2362
imp 2363 89
imp 2364 1461
= 128 892
imp 2366 89
all 2367
imp 2368 89
+ 534 527
= 1467 2370
+ 1156 1035
= 169 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 772
all 2377
all 2378
+ 894 794
s 2380
* 2381 5
s 2382
= 902 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 379
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2396 89
imp 2379 2397
imp 2398 89
imp 2399 89
imp 748 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 1547
imp 2409 89
imp 2410 89
imp 2371 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2369 2425
imp 2426 89
imp 2365 2427
imp 2428 89
= 2360 112
imp 2430 89
all 2431
imp 2432 89
imp 2433 191
= 113 892
imp 2435 89
all 2436
imp 2437 89
= 1771 2370
imp 2408 1848
imp 2440 89
imp 2441 89
imp 2439 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2438 2456
imp 2457 89
imp 2434 2458
imp 2459 89
imp 2460 104
imp 2429 2461
all 2462
all 2463
all 2464
all 2465
imp 2466 89
imp 2320 2467
imp 2468 89
imp 2469 89
imp 889 2470
imp 2471 89
hyp
mp 731 2473 2473
mp 889 2473 2473
mp 2320 2473 2473
mp 2466 2476 2473
intro 2477
mp 2469 2475 2478
intro 2479
mp 2472 2474 2480
intro 2481
intro 2482
imp 2433 1461
imp 2408 1823
imp 2485 89
imp 2486 89
imp 2439 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2438 2501
imp 2502 89
imp 2484 2503
imp 2504 89
s 1686
+ 2506 1
= 2507 127
imp 2508 89
all 2509
imp 2510 89
= 17 0
imp 2511 2512
= 128 1686
imp 2514 89
all 2515
imp 2516 89
+ 705 534
= 1467 2518
+ 1119 1156
= 169 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 772
all 2525
all 2526
s 2217
* 2528 5
s 2529
= 902 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 379
= 17 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
imp 2543 89
imp 2527 2544
imp 2545 89
imp 2546 89
imp 748 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
* 59 527
= 2556 17
imp 2557 89
imp 999 2558
imp 2559 89
imp 2560 89
imp 1538 2561
imp 2562 89
imp 2563 89
imp 2555 2564
imp 2565 89
imp 2566 89
imp 2519 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2517 2581
imp 2582 89
imp 2513 2583
imp 2584 89
imp 2511 191
imp 1538 1618
imp 2587 89
imp 2588 89
imp 2555 2589
imp 2590 89
imp 2591 89
imp 2519 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2517 2606
imp 2607 89
imp 2586 2608
imp 2609 89
= 17 1
imp 2610 2611
imp 2585 2612
s 2215
+ 2614 1
= 2615 379
imp 2616 89
all 2617
imp 2618 89
imp 2619 1461
= 2085 2215
imp 2621 89
all 2622
imp 2623 89
= 2090 2225
+ 1148 1119
= 169 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 772
all 2631
all 2632
s 2372
* 2634 5
s 2635
= 902 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 379
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 2649 89
imp 2633 2650
imp 2651 89
imp 2652 89
imp 748 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2153 1544
imp 2662 89
imp 2663 89
imp 2661 2664
imp 2665 89
imp 2666 89
imp 2625 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2624 2681
imp 2682 89
imp 2620 2683
imp 2684 89
imp 2619 191
imp 2661 2156
imp 2687 89
imp 2688 89
imp 2625 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2624 2703
imp 2704 89
imp 2686 2705
imp 2706 89
imp 2707 104
imp 2685 2708
all 2709
s 2370
+ 2711 1
= 2712 112
imp 2713 89
all 2714
imp 2715 89
imp 2716 1461
= 113 2370
imp 2718 89
all 2719
imp 2720 89
= 1771 2380
+ 1111 1148
= 169 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 772
all 2728
all 2729
s 2520
* 2731 5
s 2732
= 902 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 379
= 17 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
imp 2746 89
imp 2730 2747
imp 2748 89
imp 2749 89
imp 748 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 1823
imp 2759 89
imp 2760 89
imp 2722 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2721 2775
imp 2776 89
imp 2717 2777
imp 2778 89
imp 2716 191
imp 2758 1848
imp 2781 89
imp 2782 89
imp 2722 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2721 2797
imp 2798 89
imp 2780 2799
imp 2800 89
imp 2801 104
imp 2779 2802
all 2803
all 2804
spec 1874 2202 2473
spec 2805 17 2806
spec 2710 5 2807
spec 2613 1 2808
= 2202 2202
= 892 892
= 2507 379
imp 2812 89
all 2813
imp 2814 89
imp 2815 191
= 2085 1686
imp 2817 89
all 2818
imp 2819 89
= 2090 2518
imp 2555 2156
imp 2822 89
imp 2823 89
imp 2821 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2820 2838
imp 2839 89
imp 2816 2840
imp 2841 89
imp 2842 2610
imp 2811 2843
= 490 1686
= 2615 527
imp 2846 89
all 2847
imp 2848 89
imp 2849 191
= 1104 2215
imp 2851 89
all 2852
imp 2853 89
= 1109 2225
imp 1184 1618
imp 2856 89
imp 2857 89
imp 2661 2858
imp 2859 89
imp 2860 89
imp 2855 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2854 2875
imp 2876 89
imp 2850 2877
imp 2878 89
= 2615 17
imp 2880 89
all 2881
imp 2882 89
imp 2883 191
= 25 2215
imp 2885 89
all 2886
imp 2887 89
= 1033 2225
imp 2661 1735
imp 2890 89
imp 2891 89
imp 2889 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2888 2906
imp 2907 89
imp 2884 2908
imp 2909 89
imp 2879 2910
imp 2845 2911
all 2912
= 18 2215
= 2712 17
imp 2915 89
all 2916
imp 2917 89
imp 2918 191
= 25 2370
imp 2920 89
all 2921
imp 2922 89
= 1033 2380
imp 2758 1735
imp 2925 89
imp 2926 89
imp 2924 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2923 2941
imp 2942 89
imp 2919 2943
imp 2944 89
imp 2801 2945
imp 2914 2946
all 2947
all 2948
spec 2357 2202 2473
spec 2949 112 2950
spec 2913 17 2951
spec 2844 5 2952
refl 2202
law 2954
mp 2810 2953 2955
mp 2429 2956 2473
mp 2505 2809 2957
mp 2460 2958 2473
intro 2959
intro 2960
gen 2961
gen 2962
gen 2963
gen 2964
mp 2466 2483 2965
intro 2966
= 680 940
imp 2968 89
all 2969
imp 2970 89
+ 945 112
= 17 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2971 2977
imp 2978 89
imp 2979 89
imp 937 2980
imp 2981 89
imp 2982 89
imp 748 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
spec 888 112 2473
= 902 112
imp 2995 89
all 2996
imp 2997 89
imp 2998 1461
= 113 379
imp 3000 89
all 3001
imp 3002 89
= 1771 705
imp 1503 1823
imp 3005 89
imp 3006 89
imp 3004 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3003 3021
imp 3022 89
imp 2999 3023
imp 3024 89
+ 844 1
= 3026 127
imp 3027 89
all 3028
imp 3029 89
imp 3030 2512
= 128 527
imp 3032 89
all 3033
imp 3034 89
= 1467 794
= 902 1159
imp 3037 89
all 3038
imp 3039 89
+ 1164 379
= 17 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3040 3046
imp 3047 89
imp 3048 89
imp 1155 3049
imp 3050 89
imp 3051 89
imp 748 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 2564
imp 3061 89
imp 3062 89
imp 3036 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3035 3077
imp 3078 89
imp 3031 3079
imp 3080 89
= 1097 379
imp 3082 89
all 3083
imp 3084 89
= 112 0
imp 3085 3086
= 2085 534
imp 3088 89
all 3089
imp 3090 89
= 2090 894
* 59 534
= 3093 17
imp 3094 89
imp 999 3095
imp 3096 89
imp 3097 89
imp 2153 3098
imp 3099 89
imp 3100 89
imp 1147 3101
imp 3102 89
imp 3103 89
imp 3092 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3091 3118
imp 3119 89
imp 3087 3120
imp 3121 89
* 64 112
= 3123 17
+ 127 379
= 3125 527
+ 379 527
= 3127 534
= 3026 1513
imp 3129 89
all 3130
imp 3131 89
+ 1518 527
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3132 3138
imp 3139 89
imp 3140 89
imp 1510 3141
imp 3142 89
imp 3143 89
imp 748 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
= 680 1045
imp 3153 89
all 3154
imp 3155 89
+ 1050 112
= 17 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3156 3162
imp 3163 89
imp 3164 89
imp 1042 3165
imp 3166 89
imp 3167 89
imp 748 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
= 1095 112
+ 903 1
= 3178 527
imp 3179 89
all 3180
imp 3181 89
imp 3182 1102
= 1104 705
imp 3184 89
all 3185
imp 3186 89
= 1109 1035
v n16
= 169 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 772
all 3194
all 3195
s 1148
* 3197 5
s 3198
= 902 3199
imp 3200 89
all 3201
imp 3202 89
* 1 3199
+ 3204 379
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
imp 3212 89
imp 3196 3213
imp 3214 89
imp 3215 89
imp 748 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 1193
imp 3225 89
imp 3226 89
imp 3188 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3187 3241
imp 3242 89
imp 3183 3243
imp 3244 89
imp 3177 3245
imp 3176 3246
imp 1094 3247
imp 3152 3248
imp 3128 3249
+ 527 534
= 3251 705
= 1097 1478
imp 3253 89
all 3254
imp 3255 89
+ 1483 534
= 17 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3256 3262
imp 3263 89
imp 3264 89
imp 1475 3265
imp 3266 89
imp 3267 89
imp 748 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
= 680 1513
imp 3277 89
all 3278
imp 3279 89
+ 1518 112
= 17 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3280 3286
imp 3287 89
imp 3288 89
imp 1510 3289
imp 3290 89
imp 3291 89
imp 748 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
= 1539 127
+ 1043 1
= 3302 534
imp 3303 89
all 3304
imp 3305 89
= 379 0
imp 3306 3307
+ 534 1
= 3309 794
imp 3310 89
all 3311
imp 3312 89
+ 894 112
= 3314 1156
v n17
= 169 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 772
all 3321
all 3322
s 1111
* 3324 5
s 3325
= 902 3326
imp 3327 89
all 3328
imp 3329 89
* 1 3326
+ 3331 379
= 17 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3330 3337
imp 3338 89
imp 3339 89
imp 3323 3340
imp 3341 89
imp 3342 89
imp 748 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
= 577 1122
imp 3352 89
all 3353
imp 3354 89
+ 1127 127
= 17 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
imp 3363 89
imp 1118 3364
imp 3365 89
imp 3366 89
imp 748 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
* 59 794
= 3376 17
imp 3377 89
imp 999 3378
imp 3379 89
imp 3380 89
imp 3375 3381
imp 3382 89
imp 3383 89
imp 3351 3384
imp 3385 89
imp 3386 89
imp 3315 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3313 3401
imp 3402 89
imp 3308 3403
imp 3404 89
imp 3301 3405
imp 3300 3406
imp 1820 3407
imp 3276 3408
imp 3252 3409
all 3410
+ 534 705
= 3412 794
= 680 1478
imp 3414 89
all 3415
imp 3416 89
+ 1483 112
= 17 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3417 3423
imp 3424 89
imp 3425 89
imp 1475 3426
imp 3427 89
imp 3428 89
imp 748 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
+ 1511 1
= 3438 705
imp 3439 89
all 3440
imp 3441 89
= 527 0
imp 3442 3443
+ 705 1
= 3445 894
imp 3446 89
all 3447
imp 3448 89
+ 1035 112
= 3450 1119
v n18
= 169 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 772
all 3457
all 3458
s 3189
* 3460 5
s 3461
= 902 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 379
= 17 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
imp 3475 89
imp 3459 3476
imp 3477 89
imp 3478 89
imp 748 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
= 577 3199
imp 3488 89
all 3489
imp 3490 89
+ 3204 127
= 17 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3491 3497
imp 3498 89
imp 3499 89
imp 3196 3500
imp 3501 89
imp 3502 89
imp 748 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
* 59 894
= 3512 17
imp 3513 89
imp 999 3514
imp 3515 89
imp 3516 89
imp 3511 3517
imp 3518 89
imp 3519 89
imp 3487 3520
imp 3521 89
imp 3522 89
imp 3451 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3449 3537
imp 3538 89
imp 3444 3539
imp 3540 89
imp 2557 3541
imp 3437 3542
imp 1538 3543
imp 3060 3544
imp 3413 3545
all 3546
all 3547
+ 1476 1
= 3549 794
imp 3550 89
all 3551
imp 3552 89
= 534 0
imp 3553 3554
+ 794 1
= 3556 1035
imp 3557 89
all 3558
imp 3559 89
+ 1156 112
= 3561 1148
v n19
= 169 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 772
all 3568
all 3569
s 3316
* 3571 5
s 3572
= 902 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 379
= 17 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 89
imp 3570 3587
imp 3588 89
imp 3589 89
imp 748 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
= 577 3326
imp 3599 89
all 3600
imp 3601 89
+ 3331 127
= 17 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3602 3608
imp 3609 89
imp 3610 89
imp 3323 3611
imp 3612 89
imp 3613 89
imp 748 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
* 59 1035
= 3623 17
imp 3624 89
imp 999 3625
imp 3626 89
imp 3627 89
imp 3622 3628
imp 3629 89
imp 3630 89
imp 3598 3631
imp 3632 89
imp 3633 89
imp 3562 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3560 3648
imp 3649 89
imp 3555 3650
imp 3651 89
imp 3094 3652
imp 999 3653
imp 2153 3654
imp 1147 3655
imp 3092 3656
all 3657
all 3658
all 3659
+ 1157 1
= 3661 894
imp 3662 89
all 3663
imp 3664 89
imp 3665 1102
+ 894 1
= 3667 1156
imp 3668 89
all 3669
imp 3670 89
+ 1119 112
= 3672 1111
v n20
= 169 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 772
all 3679
all 3680
s 3452
* 3682 5
s 3683
= 902 3684
imp 3685 89
all 3686
imp 3687 89
* 1 3684
+ 3689 379
= 17 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3688 3695
imp 3696 89
imp 3697 89
imp 3681 3698
imp 3699 89
imp 3700 89
imp 748 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
= 577 3462
imp 3710 89
all 3711
imp 3712 89
+ 3467 127
= 17 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
imp 3721 89
imp 3459 3722
imp 3723 89
imp 3724 89
imp 748 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 1190
imp 3734 89
imp 3735 89
imp 3709 3736
imp 3737 89
imp 3738 89
imp 3673 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3671 3753
imp 3754 89
imp 3666 3755
imp 3756 89
imp 1096 3757
imp 999 3758
imp 1184 3759
imp 3224 3760
imp 3188 3761
all 3762
all 3763
all 3764
all 3765
= 1033 1156
+ 1120 1
= 3768 527
imp 3769 89
all 3770
imp 3771 89
imp 3772 1102
= 1104 1119
imp 3774 89
all 3775
imp 3776 89
= 1109 3189
v n21
= 169 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 772
all 3784
all 3785
s 3563
* 3787 5
s 3788
= 902 3789
imp 3790 89
all 3791
imp 3792 89
* 1 3789
+ 3794 379
= 17 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3793 3800
imp 3801 89
imp 3802 89
imp 3786 3803
imp 3804 89
imp 3805 89
imp 748 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 1193
imp 3815 89
imp 3816 89
imp 3778 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3777 3831
imp 3832 89
imp 3773 3833
imp 3834 89
imp 1096 3835
imp 999 3836
imp 1094 3837
imp 3351 3838
imp 3767 3839
all 3840
all 3841
all 3842
all 3843
all 3844
spec 1225 527 2473
spec 3845 127 3846
spec 3766 112 3847
spec 3660 379 3848
spec 3548 17 3849
spec 3411 1 3850
spec 3250 5 3851
= 3127 1
= 1 2215
+ 1 527
= 1104 3855
spec 15 379 2473
spec 3856 127 3857
refl 1686
law 3859
subst 3854 1686 3125 3858 3860
subst 3853 1686 527 2473 3861
mp 3126 3852 3862
mp 1070 3863 2473
mp 2991 3864 2473
mp 1094 3865 2473
* 5 17
* 3867 127
= 3868 1
* 59 112
= 1686 527
imp 1101 3086
imp 1184 3098
imp 3873 89
imp 3874 89
imp 1147 3875
imp 3876 89
imp 3877 89
imp 1110 3878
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
imp 3889 89
all 3890
imp 3891 89
imp 1108 3892
imp 3893 89
imp 3872 3894
imp 3895 89
= 3178 534
imp 3897 89
all 3898
imp 3899 89
imp 3900 1102
= 3309 705
imp 3902 89
all 3903
imp 3904 89
= 3314 1035
imp 3375 1190
imp 3907 89
imp 3908 89
imp 3224 3909
imp 3910 89
imp 3911 89
imp 3906 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3905 3926
imp 3927 89
imp 3901 3928
imp 3929 89
= 2215 534
= 680 905
imp 3932 89
all 3933
imp 3934 89
+ 910 112
= 17 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3935 3941
imp 3942 89
imp 3943 89
imp 901 3944
imp 3945 89
imp 3946 89
imp 748 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
* 70 127
= 3956 112
imp 3955 3957
imp 1070 3958
imp 3152 3959
imp 3931 3960
imp 3930 3961
= 3302 705
imp 3963 89
all 3964
imp 3965 89
imp 3966 3307
= 3445 794
imp 3968 89
all 3969
imp 3970 89
= 3450 1156
imp 3511 3381
imp 3973 89
imp 3974 89
imp 3351 3975
imp 3976 89
imp 3977 89
imp 3972 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3971 3992
imp 3993 89
imp 3967 3994
imp 3995 89
= 2370 705
imp 3176 3301
imp 1538 3998
imp 3276 3999
imp 3997 4000
imp 3996 4001
all 4002
= 3438 794
imp 4004 89
all 4005
imp 4006 89
imp 4007 3443
= 3556 894
imp 4009 89
all 4010
imp 4011 89
= 3561 1119
imp 3622 3517
imp 4014 89
imp 4015 89
imp 3487 4016
imp 4017 89
imp 4018 89
imp 4013 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4012 4033
imp 4034 89
imp 4008 4035
imp 4036 89
= 2518 794
imp 3300 2557
imp 2153 4039
imp 3060 4040
imp 4038 4041
imp 4037 4042
all 4043
all 4044
= 3549 894
imp 4046 89
all 4047
imp 4048 89
imp 4049 3554
= 3667 1035
imp 4051 89
all 4052
imp 4053 89
= 3672 1148
imp 3733 3628
imp 4056 89
imp 4057 89
imp 3598 4058
imp 4059 89
imp 4060 89
imp 4055 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4054 4075
imp 4076 89
imp 4050 4077
imp 4078 89
imp 999 3094
imp 1184 4080
imp 1147 4081
imp 1110 4082
imp 4079 4083
all 4084
all 4085
all 4086
= 3661 1035
imp 4088 89
all 4089
imp 4090 89
imp 4091 1102
+ 1035 1
= 4093 1156
imp 4094 89
all 4095
imp 4096 89
+ 1148 112
= 4098 1111
= 577 3573
imp 4100 89
all 4101
imp 4102 89
+ 3578 127
= 17 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 4103 4109
imp 4110 89
imp 4111 89
imp 3570 4112
imp 4113 89
imp 4114 89
imp 748 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 1190
imp 4124 89
imp 4125 89
imp 3709 4126
imp 4127 89
imp 4128 89
imp 4099 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4097 4143
imp 4144 89
imp 4092 4145
imp 4146 89
imp 3375 1443
imp 3224 4148
imp 3906 4149
imp 4147 4150
all 4151
all 4152
all 4153
all 4154
imp 3351 1444
imp 3767 4156
imp 3835 4157
all 4158
all 4159
all 4160
all 4161
all 4162
spec 1453 527 2473
spec 4163 379 4164
spec 4155 112 4165
spec 4087 127 4166
spec 4045 17 4167
spec 4003 5 4168
spec 3962 1 4169
mp 3896 4170 2473
mp 3871 4171 2473
mp 1070 4172 2473
mp 1094 4173 2473
mp 2991 4174 2473
* 5 112
* 1 4176
* 69 127
= 1 4178
= 4178 1
* 3867 1
* 5 70
= 4181 4182
spec 86 1 2473
spec 85 5 4184
spec 4183 112 4185
* 1 127
= 4178 4187
* 1 17
= 70 4189
spec 66 5 2473
spec 4190 1 4191
refl 3870
law 4193
subst 4188 59 64 4192 4194
subst 4180 3123 4177 4186 4195
subst 4179 3870 4177 4196 4194
subst 3869 4177 3870 4197 4186
subst 3869 3870 17 4175 4198
mp 3124 3866 4199
mp 3122 2473 4200
intro 4201
gen 4202
mp 2993 2994 4203
intro 4204
dne 4205
mp 3081 2473 4206
intro 4207
gen 4208
mp 2993 2994 4209
intro 4210
dne 4211
mp 3025 2473 4212
intro 4213
gen 4214
mp 2993 2994 4215
intro 4216
dne 4217
intro 4218
intro 4219
gen 4220
gen 4221
gen 4222
gen 4223
mp 2358 2967 4224
intro 4225
+ 17 127
s 4227
+ 4228 1
= 4229 576
imp 4230 89
all 4231
imp 4232 89
imp 4233 191
= 577 4227
imp 4235 89
all 4236
imp 4237 89
+ 379 534
= 1578 4239
+ 894 1156
= 169 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 772
all 4246
all 4247
+ 705 894
s 4249
* 4250 5
s 4251
= 902 4252
imp 4253 89
all 4254
imp 4255 89
* 1 4252
+ 4257 379
= 17 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4256 4263
imp 4264 89
imp 4265 89
imp 4248 4266
imp 4267 89
imp 4268 89
imp 748 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 1621
imp 4278 89
imp 4279 89
imp 4240 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4238 4294
imp 4295 89
imp 4234 4296
imp 4297 89
imp 543 4298
all 4299
imp 378 4300
all 4301
* 576 379
s 4303
= 7 4304
imp 4305 89
all 4306
imp 4307 89
* 1 4304
+ 4309 5
= 527 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4308 4315
imp 4316 89
= 2360 298
imp 4318 89
all 4319
imp 4320 89
imp 4321 191
= 680 892
imp 4323 89
all 4324
imp 4325 89
= 1912 2370
imp 2408 1951
imp 4328 89
imp 4329 89
imp 4327 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4326 4344
imp 4345 89
imp 4322 4346
imp 4347 89
imp 4317 4348
= 113 112
imp 4350 89
all 4351
imp 4352 89
spec 4301 17 2473
spec 92 17 2473
mp 4353 4354 4355
spec 4349 1 4356
mp 639 4357 2473
intro 4358
= 7 127
imp 4360 89
all 4361
imp 4362 89
* 756 527
s 4364
= 7 4365
imp 4366 89
all 4367
imp 4368 89
* 1 4365
+ 4370 5
= 534 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 4369 4376
imp 4377 89
+ 168 127
s 4379
+ 4380 1
= 4381 576
imp 4382 89
all 4383
imp 4384 89
imp 4385 191
= 577 4379
imp 4387 89
all 4388
imp 4389 89
+ 578 534
= 1578 4391
+ 1511 1156
= 169 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 772
all 4398
all 4399
+ 903 894
s 4401
* 4402 5
s 4403
= 902 4404
imp 4405 89
all 4406
imp 4407 89
* 1 4404
+ 4409 379
= 17 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4408 4415
imp 4416 89
imp 4417 89
imp 4400 4418
imp 4419 89
imp 4420 89
imp 748 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 1621
imp 4430 89
imp 4431 89
imp 4392 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4390 4446
imp 4447 89
imp 4386 4448
imp 4449 89
imp 4378 4450
all 4451
imp 4363 4452
imp 4301 4453
all 4454
= 2 112
imp 4456 89
all 4457
imp 4458 89
* 51 379
s 4460
= 7 4461
imp 4462 89
all 4463
imp 4464 89
* 1 4461
+ 4466 5
= 527 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 4465 4472
imp 4473 89
s 1233
+ 4475 1
= 4476 298
imp 4477 89
all 4478
imp 4479 89
imp 4480 191
= 680 1233
imp 4482 89
all 4483
imp 4484 89
+ 0 527
= 1912 4486
+ 0 1035
= 169 4488
imp 4489 89
all 4490
imp 4491 89
imp 4492 772
all 4493
all 4494
+ 0 794
s 4496
* 4497 5
s 4498
= 902 4499
imp 4500 89
all 4501
imp 4502 89
* 1 4499
+ 4504 379
= 17 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4503 4510
imp 4511 89
imp 4512 89
imp 4495 4513
imp 4514 89
imp 4515 89
imp 748 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 1951
imp 4525 89
imp 4526 89
imp 4487 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4485 4541
imp 4542 89
imp 4481 4543
imp 4544 89
imp 4474 4545
all 4546
imp 4459 4547
ind 4301
+ 0 127
s 4550
+ 4551 1
= 4552 576
imp 4553 89
all 4554
imp 4555 89
imp 4556 191
= 577 4550
imp 4558 89
all 4559
imp 4560 89
+ 0 534
= 1578 4562
+ 0 1156
= 169 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 772
all 4569
all 4570
+ 0 894
s 4572
* 4573 5
s 4574
= 902 4575
imp 4576 89
all 4577
imp 4578 89
* 1 4575
+ 4580 379
= 17 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4579 4586
imp 4587 89
imp 4588 89
imp 4571 4589
imp 4590 89
imp 4591 89
imp 748 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 1621
imp 4601 89
imp 4602 89
imp 4563 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4561 4617
imp 4618 89
imp 4557 4619
imp 4620 89
= 1 5
= 231 4461
imp 4623 89
all 4624
imp 4625 89
+ 4466 0
= 527 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4626 4632
imp 4633 89
* 51 527
s 4635
= 169 4636
imp 4637 89
all 4638
imp 4639 89
* 1 4636
+ 4641 17
= 534 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4640 4647
imp 4648 89
= 7 4636
imp 4650 89
all 4651
imp 4652 89
+ 4641 5
= 534 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4653 4659
imp 4660 89
imp 4661 104
imp 4649 4662
* 51 534
s 4664
= 169 4665
imp 4666 89
all 4667
imp 4668 89
* 1 4665
+ 4670 17
= 705 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4669 4676
imp 4677 89
= 7 4665
imp 4679 89
all 4680
imp 4681 89
+ 4670 5
= 705 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4682 4688
imp 4689 89
imp 4690 104
imp 4678 4691
all 4692
* 298 705
s 4694
= 169 4695
imp 4696 89
all 4697
imp 4698 89
* 1 4695
+ 4700 17
= 794 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4699 4706
imp 4707 89
= 7 4695
imp 4709 89
all 4710
imp 4711 89
+ 4700 5
= 794 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 104
imp 4708 4721
all 4722
all 4723
= 894 477
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 475 4729
imp 4730 89
= 894 632
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 631 4736
imp 4737 89
imp 4738 104
imp 4731 4739
all 4740
all 4741
all 4742
spec 645 379 2473
spec 4743 127 4744
spec 4724 0 4745
spec 4693 1 4746
spec 4663 0 4747
mp 4474 4748 2473
mp 4634 4749 2473
refl 1
law 4751
subst 4622 1 0 4750 4752
= 7 576
imp 4754 89
all 4755
imp 4756 89
imp 4757 890
= 577 5
imp 4759 89
all 4760
imp 4761 89
= 1578 127
imp 1614 1005
imp 4764 89
imp 4765 89
imp 1258 4766
imp 4767 89
imp 4768 89
imp 4763 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4762 4783
imp 4784 89
imp 4758 4785
imp 4786 89
+ 0 17
= 1 1233
spec 3 17 2473
refl 4788
law 4791
subst 4789 4788 17 4790 4792
= 680 298
imp 4794 89
all 4795
imp 4796 89
imp 4762 890
= 892 534
imp 1796 1008
imp 4800 89
imp 4801 89
imp 4799 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 378 4816
imp 4817 89
imp 4798 4818
imp 4819 89
imp 4762 4820
spec 1031 17 2473
spec 4821 168 4822
spec 92 168 2473
mp 4797 4823 4824
subst 4787 17 4788 4793 4825
subst 4621 0 1 4753 4826
intro 4827
gen 4828
intro 4829
mp 4548 4549 4830
= 7 2063
imp 4832 89
all 4833
imp 4834 89
+ 2068 5
= 705 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4843 89
all 4844
imp 803 89
all 4846
imp 4847 89
= 894 333
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 322 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
all 4858
spec 350 527 2473
spec 4859 379 4860
spec 4848 5 4861
+ 298 379
s 4863
+ 4864 1
= 4865 578
imp 4866 89
all 4867
imp 4868 89
imp 4869 1461
= 902 4863
imp 4871 89
all 4872
imp 4873 89
+ 903 112
+ 844 705
= 4875 4876
+ 1476 1119
= 169 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 772
all 4883
all 4884
+ 1043 1035
s 4886
* 4887 5
s 4888
= 902 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 379
= 17 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
imp 4902 89
imp 4885 4903
imp 4904 89
imp 4905 89
imp 748 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
= 577 1660
imp 4915 89
all 4916
imp 4917 89
+ 1665 127
= 17 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 4918 4924
imp 4925 89
imp 4926 89
imp 1657 4927
imp 4928 89
imp 4929 89
imp 748 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 1544
imp 4939 89
imp 4940 89
imp 4914 4941
imp 4942 89
imp 4943 89
imp 4877 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4874 4958
imp 4959 89
imp 4870 4960
imp 4961 89
+ 127 527
s 4963
+ 4964 1
= 4965 527
imp 4966 89
all 4967
imp 4968 89
imp 4969 191
= 1104 4963
imp 4971 89
all 4972
imp 4973 89
+ 534 794
= 1109 4975
+ 1156 1148
= 169 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 772
all 4982
all 4983
s 4241
* 4985 5
s 4986
= 902 4987
imp 4988 89
all 4989
imp 4990 89
* 1 4987
+ 4992 379
= 17 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4991 4998
imp 4999 89
imp 5000 89
imp 4984 5001
imp 5002 89
imp 5003 89
imp 748 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 2858
imp 5013 89
imp 5014 89
imp 4976 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 4974 5029
imp 5030 89
imp 4970 5031
imp 5032 89
imp 5033 89
all 5034
s 4239
+ 5036 1
= 5037 17
imp 5038 89
all 5039
imp 5040 89
imp 5041 191
= 25 4239
imp 5043 89
all 5044
imp 5045 89
= 1033 4249
+ 1119 1111
= 169 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 772
all 5053
all 5054
s 2093
* 5056 5
s 5057
= 902 5058
imp 5059 89
all 5060
imp 5061 89
* 1 5058
+ 5063 379
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5062 5069
imp 5070 89
imp 5071 89
imp 5055 5072
imp 5073 89
imp 5074 89
imp 748 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 1735
imp 5084 89
imp 5085 89
imp 5047 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5046 5100
imp 5101 89
imp 5042 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
spec 2041 4227 2473
spec 5107 127 5108
+ 576 527
s 5110
+ 5111 1
= 5112 844
imp 5113 89
all 5114
imp 5115 89
imp 5116 2512
= 3026 5110
imp 5118 89
all 5119
imp 5120 89
+ 1043 112
+ 938 794
= 5122 5123
+ 1157 1148
= 169 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 772
all 5130
all 5131
s 4393
* 5133 5
s 5134
= 902 5135
imp 5136 89
all 5137
imp 5138 89
* 1 5135
+ 5140 379
= 17 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5139 5146
imp 5147 89
imp 5148 89
imp 5132 5149
imp 5150 89
imp 5151 89
imp 748 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
= 169 3197
imp 5161 89
all 5162
imp 5163 89
imp 5164 772
all 5165
all 5166
s 1157
* 5168 5
s 5169
= 577 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 127
= 17 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
imp 5183 89
imp 5167 5184
imp 5185 89
imp 5186 89
imp 748 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 2561
imp 5196 89
imp 5197 89
imp 5160 5198
imp 5199 89
imp 5200 89
imp 5124 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5121 5215
imp 5216 89
imp 5117 5217
imp 5218 89
s 4391
+ 5220 1
= 5221 938
imp 5222 89
all 5223
imp 5224 89
imp 5225 191
= 1097 4391
imp 5227 89
all 5228
imp 5229 89
+ 1511 112
= 5231 4401
+ 1120 1111
= 169 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 772
all 5238
all 5239
s 4878
* 5241 5
s 5242
= 902 5243
imp 5244 89
all 5245
imp 5246 89
* 1 5243
+ 5248 379
= 17 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5247 5254
imp 5255 89
imp 5256 89
imp 5240 5257
imp 5258 89
imp 5259 89
imp 748 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
= 169 3324
imp 5269 89
all 5270
imp 5271 89
imp 5272 772
all 5273
all 5274
s 1120
* 5276 5
s 5277
= 577 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 127
= 17 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
imp 5291 89
imp 5275 5292
imp 5293 89
imp 5294 89
imp 748 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 1618
imp 5304 89
imp 5305 89
imp 5268 5306
imp 5307 89
imp 5308 89
imp 5232 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5230 5323
imp 5324 89
imp 5226 5325
imp 5326 89
+ 5 17
= 5328 1
* 855 705
s 5330
= 680 5331
imp 5332 89
all 5333
imp 5334 89
* 1 5331
+ 5336 112
= 794 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5335 5342
imp 5343 89
= 2179 5331
imp 5345 89
all 5346
imp 5347 89
+ 5336 18
= 794 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5348 5354
imp 5355 89
* 1643 794
s 5357
= 2204 5358
imp 5359 89
all 5360
imp 5361 89
* 1 5358
+ 5363 2202
= 894 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5362 5369
imp 5370 89
= 7 5358
imp 5372 89
all 5373
imp 5374 89
+ 5363 5
= 894 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5375 5381
imp 5382 89
= 18 1
imp 5383 5384
imp 5371 5385
s 844
* 5387 894
s 5388
= 169 5389
imp 5390 89
all 5391
imp 5392 89
* 1 5389
+ 5394 17
= 1035 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5393 5400
imp 5401 89
= 7 5389
imp 5403 89
all 5404
imp 5405 89
+ 5394 5
= 1035 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5406 5412
imp 5413 89
imp 5414 104
imp 5402 5415
all 5416
* 298 1035
s 5418
= 169 5419
imp 5420 89
all 5421
imp 5422 89
* 1 5419
+ 5424 17
= 1156 5425
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 5423 5430
imp 5431 89
= 7 5419
imp 5433 89
all 5434
imp 5435 89
+ 5424 5
= 1156 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5436 5442
imp 5443 89
imp 5444 104
imp 5432 5445
all 5446
all 5447
= 1119 477
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 475 5453
imp 5454 89
= 1119 632
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 631 5460
imp 5461 89
imp 5462 104
imp 5455 5463
all 5464
all 5465
all 5466
spec 645 705 2473
spec 5467 534 5468
spec 5448 298 5469
spec 5417 8 5470
spec 5386 17 5471
* 576 705
s 5473
= 169 5474
imp 5475 89
all 5476
imp 5477 89
* 1 5474
+ 5479 17
= 794 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5478 5485
imp 5486 89
= 577 534
imp 5488 89
all 5489
imp 5490 89
= 902 705
imp 5492 89
all 5493
imp 5494 89
* 578 794
s 5496
= 680 5497
imp 5498 89
all 5499
imp 5500 89
* 1 5497
+ 5502 112
= 894 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
= 5037 534
imp 5511 89
all 5512
imp 5513 89
imp 5514 191
= 3309 4239
imp 5516 89
all 5517
imp 5518 89
= 3314 4249
imp 3375 1618
imp 5521 89
imp 5522 89
imp 5083 5523
imp 5524 89
imp 5525 89
imp 5520 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5519 5540
imp 5541 89
imp 5515 5542
imp 5543 89
s 135
+ 5545 1
= 5546 5358
imp 5547 89
all 5548
imp 5549 89
+ 5363 135
= 894 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5544 5558
imp 5510 5559
imp 5495 5560
= 3026 794
imp 5562 89
all 5563
imp 5564 89
* 844 894
s 5566
= 169 5567
imp 5568 89
all 5569
imp 5570 89
* 1 5567
+ 5572 17
= 1035 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5571 5578
imp 5579 89
s 2091
+ 5581 1
= 5582 705
imp 5583 89
all 5584
imp 5585 89
imp 5586 191
= 3445 2091
imp 5588 89
all 5589
imp 5590 89
= 3450 2101
+ 1148 3189
= 169 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 772
all 5598
all 5599
s 4977
* 5601 5
s 5602
= 902 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 379
= 17 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
imp 5616 89
imp 5600 5617
imp 5618 89
imp 5619 89
imp 748 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 3511 1618
imp 5629 89
imp 5630 89
imp 5628 5631
imp 5632 89
imp 5633 89
imp 5592 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5591 5648
imp 5649 89
imp 5587 5650
imp 5651 89
= 2179 5389
imp 5653 89
all 5654
imp 5655 89
+ 5394 18
= 1035 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5656 5662
imp 5663 89
imp 5652 5664
imp 5580 5665
imp 5565 5666
all 5667
= 680 894
imp 5669 89
all 5670
imp 5671 89
+ 112 794
s 5673
+ 5674 1
= 5675 794
imp 5676 89
all 5677
imp 5678 89
imp 5679 191
= 3556 5673
imp 5681 89
all 5682
imp 5683 89
+ 527 1156
= 3561 5685
+ 1035 3316
= 169 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 772
all 5692
all 5693
+ 794 1111
s 5695
* 5696 5
s 5697
= 902 5698
imp 5699 89
all 5700
imp 5701 89
* 1 5698
+ 5703 379
= 17 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5702 5709
imp 5710 89
imp 5711 89
imp 5694 5712
imp 5713 89
imp 5714 89
imp 748 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 3622 1618
imp 5724 89
imp 5725 89
imp 5723 5726
imp 5727 89
imp 5728 89
imp 5686 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5684 5743
imp 5744 89
imp 5680 5745
imp 5746 89
* 2180 1035
s 5748
= 2179 5749
imp 5750 89
all 5751
imp 5752 89
* 1 5749
+ 5754 18
= 1156 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
imp 5747 5762
imp 5432 5763
imp 5672 5764
all 5765
all 5766
spec 5767 112 2473
spec 5668 5 5768
spec 5561 1 5769
mp 5491 5770 2473
mp 5487 5771 2473
mp 5033 5772 2473
mp 5356 5472 5773
mp 5344 5774 2473
= 1 18
= 25 42
spec 15 5 2473
spec 5777 1 5778
refl 8
law 5780
subst 5776 8 13 5779 5781
subst 5329 8 17 5775 5782
= 7 938
imp 5784 89
all 5785
imp 5786 89
= 5328 0
imp 5787 5788
= 1097 5
imp 5790 89
all 5791
imp 5792 89
= 5231 127
* 59 3127
= 5795 17
imp 5796 89
imp 999 5797
imp 5798 89
imp 5799 89
imp 5303 5800
imp 5801 89
imp 5802 89
imp 1258 5803
imp 5804 89
imp 5805 89
imp 5794 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5793 5820
imp 5821 89
imp 5789 5822
imp 5823 89
= 4964 1
+ 51 2077
= 1 5110
= 5110 1
+ 51 112
+ 5829 379
+ 51 127
+ 5831 1
+ 51 128
= 5832 5833
+ 51 5
+ 5835 1
+ 51 8
= 5836 5837
all 5838
spec 23 51 2473
spec 5839 112 5840
spec 5834 379 5841
= 5110 3855
= 576 1
+ 112 51
+ 1 127
= 128 5846
spec 15 112 2473
spec 5847 51 5848
+ 127 51
= 1 5850
= 5850 1
+ 112 0
s 5853
+ 127 0
s 5855
= 5856 193
add0 112
law 5858
refl 5854
law 5860
subst 5857 5853 112 5859 5861
addS 112 0
law 5863
subst 5852 5854 298 5862 5864
refl 5845
law 5866
subst 5851 5845 298 5865 5867
subst 5844 5845 5829 5849 5868
refl 4863
law 5870
subst 5843 298 5829 5869 5871
subst 5828 5830 5826 5842 5872
subst 5827 4863 5826 5873 5871
+ 2077 51
+ 4963 51
= 5876 1
+ 51 379
+ 112 5878
+ 127 231
= 5880 5833
+ 379 8
+ 5 2085
= 5882 5883
all 5884
spec 34 112 2473
spec 5885 51 5886
spec 5881 379 5887
+ 379 51
+ 112 5889
+ 527 51
+ 127 5891
= 5892 128
spec 3856 51 3857
refl 5890
law 5895
subst 5893 5889 5878 5894 5896
+ 4963 1
+ 127 1104
= 5898 5899
+ 490 1
= 5901 5882
all 5902
spec 23 112 2473
spec 5903 379 5904
spec 5900 51 5905
subst 5877 5890 5879 5897 5906
subst 5877 5879 5826 5888 5907
= 1 5876
+ 2077 0
s 5910
+ 4963 0
s 5912
= 5913 193
add0 2077
law 5915
refl 5911
law 5917
subst 5914 5910 2077 5916 5918
addS 2077 0
law 5920
subst 5877 5911 2078 5919 5921
refl 5875
law 5923
subst 5909 5875 2078 5922 5924
subst 5825 5875 5826 5908 5925
subst 5825 5826 4863 5874 5926
= 4965 844
imp 5928 89
all 5929
imp 5930 89
imp 5931 1461
= 3026 4963
imp 5933 89
all 5934
imp 5935 89
= 5122 4975
imp 5195 1544
imp 5938 89
imp 5939 89
imp 5012 5940
imp 5941 89
imp 5942 89
imp 5937 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5936 5957
imp 5958 89
imp 5932 5959
imp 5960 89
imp 5514 1461
imp 3375 1544
imp 5963 89
imp 5964 89
imp 5083 5965
imp 5966 89
imp 5967 89
imp 5520 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5519 5982
imp 5983 89
imp 5962 5984
imp 5985 89
= 5037 938
imp 5987 89
all 5988
imp 5989 89
imp 5990 191
= 1097 4239
imp 5992 89
all 5993
imp 5994 89
= 5231 4249
imp 5083 5306
imp 5997 89
imp 5998 89
imp 5996 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 5995 6013
imp 6014 89
imp 5991 6015
imp 6016 89
s 5036
+ 6018 1
= 6019 938
imp 6020 89
all 6021
imp 6022 89
imp 6023 216
= 1097 5036
imp 6025 89
all 6026
imp 6027 89
= 5231 4250
s 5048
= 169 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 772
all 6035
all 6036
s 5056
* 6038 5
s 6039
= 902 6040
imp 6041 89
all 6042
imp 6043 89
* 1 6040
+ 6045 379
= 17 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6044 6051
imp 6052 89
imp 6053 89
imp 6037 6054
imp 6055 89
imp 6056 89
imp 748 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 5303 1692
imp 6066 89
imp 6067 89
imp 6065 6068
imp 6069 89
imp 6070 89
imp 6029 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6028 6085
imp 6086 89
imp 6024 6087
imp 6088 89
imp 6017 6089
imp 5986 6090
imp 5586 1461
imp 3511 1544
imp 6093 89
imp 6094 89
imp 5628 6095
imp 6096 89
imp 6097 89
imp 5592 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 5591 6112
imp 6113 89
imp 6092 6114
imp 6115 89
= 5582 903
imp 6117 89
all 6118
imp 6119 89
imp 6120 191
= 3178 2091
imp 6122 89
all 6123
imp 6124 89
+ 1476 112
= 6126 2101
= 169 3460
imp 6128 89
all 6129
imp 6130 89
imp 6131 772
all 6132
all 6133
s 3197
* 6135 5
s 6136
= 577 6137
imp 6138 89
all 6139
imp 6140 89
* 1 6137
+ 6142 127
= 17 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6141 6148
imp 6149 89
imp 6150 89
imp 6134 6151
imp 6152 89
imp 6153 89
imp 748 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 1618
imp 6163 89
imp 6164 89
imp 5628 6165
imp 6166 89
imp 6167 89
imp 6127 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6125 6182
imp 6183 89
imp 6121 6184
imp 6185 89
s 5581
+ 6187 1
= 6188 903
imp 6189 89
all 6190
imp 6191 89
imp 6192 216
= 3178 5581
imp 6194 89
all 6195
imp 6196 89
= 6126 2102
s 5593
= 169 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 772
all 6204
all 6205
s 5601
* 6207 5
s 6208
= 902 6209
imp 6210 89
all 6211
imp 6212 89
* 1 6209
+ 6214 379
= 17 6215
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 6213 6220
imp 6221 89
imp 6222 89
imp 6206 6223
imp 6224 89
imp 6225 89
imp 748 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6162 1692
imp 6235 89
imp 6236 89
imp 6234 6237
imp 6238 89
imp 6239 89
imp 6198 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6197 6254
imp 6255 89
imp 6193 6256
imp 6257 89
imp 6186 6258
imp 6116 6259
all 6260
s 4975
+ 6262 1
= 6263 112
imp 6264 89
all 6265
imp 6266 89
imp 6267 1461
= 113 4975
imp 6269 89
all 6270
imp 6271 89
= 1771 4241
+ 1111 3316
= 169 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 772
all 6279
all 6280
* 6030 5
s 6282
= 902 6283
imp 6284 89
all 6285
imp 6286 89
* 1 6283
+ 6288 379
= 17 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6287 6294
imp 6295 89
imp 6296 89
imp 6281 6297
imp 6298 89
imp 6299 89
imp 748 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 1823
imp 6309 89
imp 6310 89
imp 6273 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6272 6325
imp 6326 89
imp 6268 6327
imp 6328 89
= 6263 298
imp 6330 89
all 6331
imp 6332 89
imp 6333 191
= 680 4975
imp 6335 89
all 6336
imp 6337 89
= 1912 4241
imp 6308 1951
imp 6340 89
imp 6341 89
imp 6339 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6338 6356
imp 6357 89
imp 6334 6358
imp 6359 89
s 6262
+ 6361 1
= 6362 298
imp 6363 89
all 6364
imp 6365 89
imp 6366 216
= 680 6262
imp 6368 89
all 6369
imp 6370 89
= 1912 4985
s 6274
= 169 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 772
all 6378
all 6379
s 6030
* 6381 5
s 6382
= 902 6383
imp 6384 89
all 6385
imp 6386 89
* 1 6383
+ 6388 379
= 17 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6387 6394
imp 6395 89
imp 6396 89
imp 6380 6397
imp 6398 89
imp 6399 89
imp 748 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 2010
imp 6409 89
imp 6410 89
imp 6372 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6371 6425
imp 6426 89
imp 6367 6427
imp 6428 89
imp 6360 6429
imp 6329 6430
all 6431
all 6432
spec 2036 2077 2473
spec 6433 379 6434
spec 6261 1 6435
spec 6091 5 6436
mp 5033 6437 2473
= 7 5497
imp 6439 89
all 6440
imp 6441 89
+ 5502 5
= 894 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6442 6448
imp 6449 89
imp 6450 6017
= 128 534
imp 6452 89
all 6453
imp 6454 89
= 128 576
imp 6456 89
all 6457
imp 6458 89
= 2085 578
imp 6460 89
all 6461
imp 6462 89
= 902 5
imp 6464 89
all 6465
imp 6466 89
= 2085 5
imp 6468 89
all 6469
imp 6470 89
imp 6467 6471
imp 6463 6472
= 1104 17
imp 6474 89
all 6475
imp 6476 89
= 1104 5
imp 6478 89
all 6479
imp 6480 89
imp 108 6481
imp 6477 6482
all 6483
spec 125 112 2473
spec 6484 298 6485
spec 6473 527 6486
spec 102 112 2473
mp 6459 6487 6488
mp 5491 6489 2473
mp 6455 2473 6490
spec 6451 5 6491
mp 5487 6492 2473
mp 5961 6438 6493
subst 5824 2078 4863 5927 6494
subst 5327 13 17 5783 6495
mp 5219 2473 6496
intro 6497
gen 6498
mp 5035 5109 6499
intro 6500
dne 6501
mp 4962 2473 6502
intro 6503
gen 6504
mp 4845 4862 6505
intro 6506
dne 6507
intro 6508
gen 6509
intro 6510
intro 6511
gen 6512
mp 4455 4831 6513
mp 4302 4359 6514
intro 6515
intro 6516
intro 6517
gen 6518
gen 6519
gen 6520
gen 6521
gen 6522
mp 2320 4226 6523
intro 6524
+ 2180 1
= 6526 17
imp 6527 89
all 6528
imp 6529 89
imp 6530 191
= 25 298
imp 6532 89
all 6533
imp 6534 89
= 1033 844
= 902 1923
imp 6537 89
all 6538
imp 6539 89
+ 1928 379
= 17 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6540 6546
imp 6547 89
imp 6548 89
imp 1920 6549
imp 6550 89
imp 6551 89
imp 748 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 1735
imp 6561 89
imp 6562 89
imp 6536 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6535 6577
imp 6578 89
imp 6531 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
all 6584
imp 2041 6585
all 6586
imp 240 191
= 25 0
imp 6589 89
all 6590
imp 6591 89
= 1033 0
= 902 735
imp 6594 89
all 6595
imp 6596 89
+ 740 379
= 17 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6597 6603
imp 6604 89
imp 6605 89
imp 775 6606
imp 6607 89
imp 6608 89
imp 748 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 1735
imp 6618 89
imp 6619 89
imp 6593 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6592 6634
imp 6635 89
imp 6588 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
all 6641
ind 2041
imp 244 890
imp 216 89
all 6645
imp 6646 89
= 892 0
imp 6617 1008
imp 6649 89
imp 6650 89
imp 6648 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6647 6665
imp 6666 89
imp 6644 6667
imp 6668 89
spec 6639 0 2473
imp 244 6669
spec 1031 0 2473
spec 6671 1 6672
= 0 1
imp 6674 89
imp 6675 244
imp 97 6676
spec 210 0 2473
spec 6677 1 6678
spec 97 1 2473
mp 97 6679 6680
refl 0
law 6682
subst 191 0 1 2473 6683
mp 191 2473 6684
intro 6685
mp 6675 6681 6686
mp 244 6673 6687
mp 6669 6670 6688
intro 6689
mp 6641 2473 6690
intro 6691
imp 244 1231
imp 6617 1880
imp 6694 89
imp 6695 89
imp 6648 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6647 6710
imp 6711 89
imp 6693 6712
imp 6713 89
spec 6639 51 2473
subst 4622 1 0 2473 4752
spec 1312 0 2473
subst 6714 0 1 6716 6717
mp 6714 6715 6718
intro 6719
mp 6641 2473 6720
intro 6721
mp 192 6692 6722
intro 6723
dne 6724
gen 6725
mp 6642 6643 6726
spec 198 1 2473
mp 192 6728 2473
= 1973 112
imp 6730 89
all 6731
imp 6732 89
imp 6733 191
= 113 576
imp 6735 89
all 6736
imp 6737 89
= 1771 938
imp 2007 1848
imp 6740 89
imp 6741 89
imp 6739 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6738 6756
imp 6757 89
imp 6734 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 2352 89
all 6764
= 902 17
imp 6766 89
all 6767
imp 6768 89
imp 6769 191
= 25 379
imp 6771 89
all 6772
imp 6773 89
= 1033 705
imp 1503 1735
imp 6776 89
imp 6777 89
imp 6775 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6774 6792
imp 6793 89
imp 6770 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
spec 6799 1 2473
= 1644 127
imp 6801 89
all 6802
imp 6803 89
imp 6804 191
= 128 578
imp 6806 89
all 6807
imp 6808 89
= 1467 903
imp 1685 2589
imp 6811 89
imp 6812 89
imp 6810 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6809 6827
imp 6828 89
imp 6805 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
= 902 298
imp 6835 89
all 6836
imp 6837 89
imp 6838 191
= 680 379
imp 6840 89
all 6841
imp 6842 89
= 1912 705
imp 1503 1951
imp 6845 89
imp 6846 89
imp 6844 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6843 6861
imp 6862 89
imp 6839 6863
imp 6864 89
imp 6865 89
all 6866
= 3026 17
imp 6868 89
all 6869
imp 6870 89
imp 6871 191
= 25 527
imp 6873 89
all 6874
imp 6875 89
= 1033 794
imp 3060 1735
imp 6878 89
imp 6879 89
imp 6877 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6876 6894
imp 6895 89
imp 6872 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
spec 6901 6 2473
+ 5387 1
= 6903 379
imp 6904 89
all 6905
imp 6906 89
imp 6907 191
= 2085 844
imp 6909 89
all 6910
imp 6911 89
= 2090 1043
= 902 5170
imp 6914 89
all 6915
imp 6916 89
+ 5175 379
= 17 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6917 6923
imp 6924 89
imp 6925 89
imp 5167 6926
imp 6927 89
imp 6928 89
imp 748 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 2156
imp 6938 89
imp 6939 89
imp 6913 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6912 6954
imp 6955 89
imp 6908 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6804 216
imp 1538 1692
imp 6963 89
imp 6964 89
imp 1685 6965
imp 6966 89
imp 6967 89
imp 6810 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6809 6982
imp 6983 89
imp 6962 6984
imp 6985 89
spec 6959 8 2473
= 6903 5
imp 6988 89
all 6989
imp 6990 89
= 18 0
imp 6991 6992
= 8 844
imp 6994 89
all 6995
imp 6996 89
= 892 1043
* 59 2215
= 6999 17
imp 7000 89
imp 999 7001
imp 7002 89
imp 7003 89
imp 965 7004
imp 7005 89
imp 7006 89
imp 6937 7007
imp 7008 89
imp 7009 89
imp 6998 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 6997 7024
imp 7025 89
imp 6993 7026
imp 7027 89
= 1 127
refl 112
law 7030
subst 7029 112 168 2473 7031
= 3026 576
imp 7033 89
all 7034
imp 7035 89
imp 7036 191
= 577 527
imp 7038 89
all 7039
imp 7040 89
= 1578 794
imp 3060 1621
imp 7043 89
imp 7044 89
imp 7042 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7041 7059
imp 7060 89
imp 7037 7061
imp 7062 89
= 6903 576
imp 7064 89
all 7065
imp 7066 89
imp 7067 6589
= 577 844
imp 7069 89
all 7070
imp 7071 89
= 1578 1043
+ 527 127
* 59 7074
= 7075 17
imp 7076 89
imp 999 7077
imp 7078 89
imp 7079 89
imp 1614 7080
imp 7081 89
imp 7082 89
imp 6937 7083
imp 7084 89
imp 7085 89
imp 7073 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7072 7100
imp 7101 89
imp 7068 7102
imp 7103 89
imp 7063 7104
imp 3081 7105
imp 3085 1461
imp 1147 2664
imp 7108 89
imp 7109 89
imp 3092 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 3091 7124
imp 7125 89
imp 7107 7126
imp 7127 89
= 1097 578
imp 7129 89
all 7130
imp 7131 89
imp 7132 191
= 902 534
imp 7134 89
all 7135
imp 7136 89
= 4875 894
imp 4938 1618
imp 7139 89
imp 7140 89
imp 1147 7141
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7137 7158
imp 7159 89
imp 7133 7160
imp 7161 89
s 938
+ 7163 1
= 7164 578
imp 7165 89
all 7166
imp 7167 89
imp 7168 216
= 902 938
imp 7170 89
all 7171
imp 7172 89
= 4875 1511
= 902 5278
imp 7175 89
all 7176
imp 7177 89
+ 5283 379
= 17 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7178 7184
imp 7185 89
imp 7186 89
imp 5275 7187
imp 7188 89
imp 7189 89
imp 748 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 4938 1692
imp 7199 89
imp 7200 89
imp 7198 7201
imp 7202 89
imp 7203 89
imp 7174 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7173 7218
imp 7219 89
imp 7169 7220
imp 7221 89
imp 7162 7222
imp 7128 7223
all 7224
= 3178 112
imp 7226 89
all 7227
imp 7228 89
imp 7229 1461
= 113 705
imp 7231 89
all 7232
imp 7233 89
= 1771 1035
imp 3224 1823
imp 7236 89
imp 7237 89
imp 7235 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7234 7252
imp 7253 89
imp 7230 7254
imp 7255 89
= 3178 298
imp 7257 89
all 7258
imp 7259 89
imp 7260 191
= 680 705
imp 7262 89
all 7263
imp 7264 89
= 1912 1035
imp 3224 1951
imp 7267 89
imp 7268 89
imp 7266 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7265 7283
imp 7284 89
imp 7261 7285
imp 7286 89
+ 2261 1
= 7288 298
imp 7289 89
all 7290
imp 7291 89
imp 7292 216
= 680 903
imp 7294 89
all 7295
imp 7296 89
= 1912 1476
= 902 6137
imp 7299 89
all 7300
imp 7301 89
+ 6142 379
= 17 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 7302 7308
imp 7309 89
imp 7310 89
imp 6134 7311
imp 7312 89
imp 7313 89
imp 748 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 2010
imp 7323 89
imp 7324 89
imp 7298 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7297 7339
imp 7340 89
imp 7293 7341
imp 7342 89
imp 7287 7343
imp 7256 7344
all 7345
all 7346
spec 2036 127 2473
spec 7347 17 7348
spec 7225 5 7349
spec 7106 1 7350
mp 3025 7351 2473
mp 6865 7352 2473
subst 7028 168 112 7032 7353
mp 6986 6987 7354
intro 7355
mp 6961 2473 7356
intro 7357
gen 7358
mp 6867 6902 7359
intro 7360
dne 7361
mp 6834 2473 7362
intro 7363
gen 7364
mp 6765 6800 7365
intro 7366
dne 7367
mp 6763 2473 7368
intro 7369
gen 7370
mp 196 6729 7371
intro 7372
dne 7373
mp 6584 2473 7374
intro 7375
+ 756 1
= 7377 5
imp 7378 89
all 7379
imp 7380 89
imp 7381 1231
= 8 168
imp 7383 89
all 7384
imp 7385 89
= 892 578
= 902 2263
imp 7388 89
all 7389
imp 7390 89
+ 2268 379
= 17 7392
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
imp 7391 7397
imp 7398 89
imp 7399 89
imp 2260 7400
imp 7401 89
imp 7402 89
imp 748 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 1880
imp 7412 89
imp 7413 89
imp 7387 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7386 7428
imp 7429 89
imp 7382 7430
imp 7431 89
spec 6582 51 2473
= 6526 5
imp 7434 89
all 7435
imp 7436 89
imp 7437 1231
= 8 298
imp 7439 89
all 7440
imp 7441 89
= 892 844
imp 6560 1880
imp 7444 89
imp 7445 89
imp 7443 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7442 7460
imp 7461 89
imp 7438 7462
imp 7463 89
spec 1312 6 2473
subst 7464 0 1 6716 7465
mp 7432 7433 7466
intro 7467
mp 6584 2473 7468
intro 7469
mp 192 7376 7470
intro 7471
dne 7472
gen 7473
intro 7474
gen 7475
mp 6587 6727 7476
mp 2042 6525 7477
intro 7478
imp 1765 89
= 112 17
imp 7481 89
= 17 112
imp 7483 89
= 112 1
imp 7485 89
imp 7486 4762
imp 650 7487
spec 210 17 2473
spec 7488 112 7489
imp 6467 89
= 8 379
imp 7492 89
all 7493
imp 7494 89
imp 7491 7495
spec 1316 112 2473
spec 7496 17 7497
mp 7480 7498 2473
mp 1770 7490 7499
= 1 112
refl 17
law 7502
subst 7501 17 112 2473 7503
mp 7481 2473 7504
intro 7505
mp 7484 7500 7506
imp 1648 6992
imp 1614 7004
imp 7509 89
imp 7510 89
imp 1685 7511
imp 7512 89
imp 7513 89
imp 1650 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 582 7528
imp 7529 89
imp 7508 7530
imp 7531 89
imp 1572 1461
imp 1614 1544
imp 7534 89
imp 7535 89
imp 1503 7536
imp 7537 89
imp 7538 89
imp 1579 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 1577 7553
imp 7554 89
imp 7533 7555
imp 7556 89
imp 1460 2512
imp 1503 2564
imp 7559 89
imp 7560 89
imp 1468 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 1466 7575
imp 7576 89
imp 7558 7577
imp 7578 89
+ 576 5
= 7580 379
= 3026 379
imp 7582 89
all 7583
imp 7584 89
imp 7585 3086
= 2085 527
imp 7587 89
all 7588
imp 7589 89
= 2090 794
imp 3060 3101
imp 7592 89
imp 7593 89
imp 7591 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7590 7608
imp 7609 89
imp 7586 7610
imp 7611 89
= 3026 578
imp 7613 89
all 7614
imp 7615 89
imp 7616 191
= 902 527
imp 7618 89
all 7619
imp 7620 89
= 4875 794
imp 3060 7141
imp 7623 89
imp 7624 89
imp 7622 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7621 7639
imp 7640 89
imp 7617 7641
imp 7642 89
= 6903 578
imp 7644 89
all 7645
imp 7646 89
= 113 0
imp 7647 7648
= 902 844
imp 7650 89
all 7651
imp 7652 89
= 4875 1043
+ 534 127
* 59 7655
= 7656 17
imp 7657 89
imp 999 7658
imp 7659 89
imp 7660 89
imp 4938 7661
imp 7662 89
imp 7663 89
imp 6937 7664
imp 7665 89
imp 7666 89
imp 7654 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7653 7681
imp 7682 89
imp 7649 7683
imp 7684 89
imp 7643 7685
imp 7612 7686
imp 7581 7687
+ 578 17
= 7689 527
imp 1101 1461
imp 1184 1544
imp 7692 89
imp 7693 89
imp 1147 7694
imp 7695 89
imp 7696 89
imp 1110 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 1108 7711
imp 7712 89
imp 7691 7713
imp 7714 89
= 1097 844
imp 7716 89
all 7717
imp 7718 89
imp 7719 191
= 3026 534
imp 7721 89
all 7722
imp 7723 89
= 5122 894
imp 5195 1618
imp 7726 89
imp 7727 89
imp 1147 7728
imp 7729 89
imp 7730 89
imp 7725 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7724 7745
imp 7746 89
imp 7720 7747
imp 7748 89
= 7164 844
imp 7750 89
all 7751
imp 7752 89
imp 7753 216
= 3026 938
imp 7755 89
all 7756
imp 7757 89
= 5122 1511
imp 5195 1692
imp 7760 89
imp 7761 89
imp 7198 7762
imp 7763 89
imp 7764 89
imp 7759 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7758 7779
imp 7780 89
imp 7754 7781
imp 7782 89
imp 7749 7783
imp 7715 7784
imp 7690 7785
all 7786
+ 844 17
= 7788 534
imp 3900 1461
imp 3224 5965
imp 7791 89
imp 7792 89
imp 3906 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 3905 7807
imp 7808 89
imp 7790 7809
imp 7810 89
= 3178 938
imp 7812 89
all 7813
imp 7814 89
imp 7815 191
= 1097 705
imp 7817 89
all 7818
imp 7819 89
= 5231 1035
imp 3224 5306
imp 7822 89
imp 7823 89
imp 7821 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7820 7838
imp 7839 89
imp 7816 7840
imp 7841 89
= 7288 938
imp 7843 89
all 7844
imp 7845 89
imp 7846 216
= 1097 903
imp 7848 89
all 7849
imp 7850 89
= 5231 1476
imp 7322 6068
imp 7853 89
imp 7854 89
imp 7852 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7851 7869
imp 7870 89
imp 7847 7871
imp 7872 89
imp 7842 7873
imp 7811 7874
imp 7789 7875
all 7876
all 7877
= 1455 705
= 3302 127
imp 7880 89
all 7881
imp 7882 89
imp 7883 1461
= 128 794
imp 7885 89
all 7886
imp 7887 89
= 1467 1156
imp 3351 1547
imp 7890 89
imp 7891 89
imp 7889 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7888 7906
imp 7907 89
imp 7884 7908
imp 7909 89
= 3302 576
imp 7911 89
all 7912
imp 7913 89
imp 7914 191
= 577 794
imp 7916 89
all 7917
imp 7918 89
= 1578 1156
imp 3351 1621
imp 7921 89
imp 7922 89
imp 7920 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7919 7937
imp 7938 89
imp 7915 7939
imp 7940 89
+ 1921 1
= 7942 576
imp 7943 89
all 7944
imp 7945 89
imp 7946 216
= 577 1043
imp 7948 89
all 7949
imp 7950 89
= 1578 1157
= 169 3571
imp 7953 89
all 7954
imp 7955 89
imp 7956 772
all 7957
all 7958
s 3324
* 7960 5
s 7961
= 902 7962
imp 7963 89
all 7964
imp 7965 89
* 1 7962
+ 7967 379
= 17 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7966 7973
imp 7974 89
imp 7975 89
imp 7959 7976
imp 7977 89
imp 7978 89
imp 748 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 1695
imp 7988 89
imp 7989 89
imp 7952 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 7951 8004
imp 8005 89
imp 7947 8006
imp 8007 89
imp 7941 8008
imp 7910 8009
imp 7879 8010
all 8011
all 8012
all 8013
spec 1723 127 2473
spec 8014 112 8015
spec 7878 1 8016
spec 7787 17 8017
spec 7688 5 8018
mp 1908 8019 2473
mp 7579 8020 2473
mp 7557 8021 2473
mp 7532 2473 8022
intro 8023
gen 8024
mp 1910 7507 8025
intro 8026
dne 8027
mp 2031 2473 8028
intro 8029
imp 1648 191
imp 1685 1621
imp 8032 89
imp 8033 89
imp 1650 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 582 8048
imp 8049 89
imp 8031 8050
imp 8051 89
= 13 51
= 1 17
= 680 112
imp 8055 89
all 8056
imp 8057 89
imp 8058 1231
= 1771 527
imp 1820 1288
imp 8061 89
imp 8062 89
imp 1070 8063
imp 8064 89
imp 8065 89
imp 8060 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 4353 8080
imp 8081 89
imp 8059 8082
imp 8083 89
imp 8058 1461
imp 1070 1823
imp 8086 89
imp 8087 89
imp 8060 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 4353 8102
imp 8103 89
imp 8085 8104
imp 8105 89
= 577 127
imp 8107 89
all 8108
imp 8109 89
imp 8110 2512
= 128 127
imp 8112 89
all 8113
imp 8114 89
= 1467 534
imp 1796 2564
imp 8117 89
imp 8118 89
imp 8116 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8115 8133
imp 8134 89
imp 8111 8135
imp 8136 89
imp 8110 191
imp 1796 2589
imp 8139 89
imp 8140 89
imp 8116 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8115 8155
imp 8156 89
imp 8138 8157
imp 8158 89
imp 8159 2611
imp 8137 8160
= 902 379
imp 8162 89
all 8163
imp 8164 89
imp 8165 1461
= 2085 379
imp 8167 89
all 8168
imp 8169 89
= 2090 705
imp 1503 2664
imp 8172 89
imp 8173 89
imp 8171 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8170 8188
imp 8189 89
imp 8166 8190
imp 8191 89
imp 8165 191
imp 1503 2156
imp 8194 89
imp 8195 89
imp 8171 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8170 8210
imp 8211 89
imp 8193 8212
imp 8213 89
imp 8214 104
imp 8192 8215
all 8216
= 3026 112
imp 8218 89
all 8219
imp 8220 89
imp 8221 1461
= 113 527
imp 8223 89
all 8224
imp 8225 89
= 1771 794
imp 3060 1823
imp 8228 89
imp 8229 89
imp 8227 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8226 8244
imp 8245 89
imp 8222 8246
imp 8247 89
imp 8221 191
imp 3060 1848
imp 8250 89
imp 8251 89
imp 8227 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8226 8266
imp 8267 89
imp 8249 8268
imp 8269 89
imp 8270 104
imp 8248 8271
all 8272
all 8273
spec 1874 17 2473
spec 8274 17 8275
spec 8217 5 8276
spec 8161 51 8277
imp 4363 2512
= 1467 127
imp 1258 2564
imp 8281 89
imp 8282 89
imp 8280 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 650 8297
imp 8298 89
imp 8279 8299
imp 8300 89
subst 8301 112 17 2473 2473
mp 8106 8278 8302
spec 1901 17 2473
mp 8084 8303 8304
refl 5
law 8306
subst 8054 5 51 8305 8307
= 231 51
imp 1642 191
imp 1572 8310
imp 6898 191
imp 6871 8312
all 8313
spec 1760 112 2473
spec 8314 168 8315
spec 8311 1 8316
subst 7029 112 17 2473 7031
subst 4757 17 112 8318 4824
mp 1906 8317 8319
mp 1972 8320 2473
subst 4622 1 0 8321 4752
add0 51
law 8323
subst 8309 0 1 8322 8324
subst 8053 51 5 8308 8325
subst 5776 8 51 8326 5781
imp 4757 1231
imp 1614 1288
imp 8329 89
imp 8330 89
imp 1258 8331
imp 8332 89
imp 8333 89
imp 4763 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 4762 8348
imp 8349 89
imp 8328 8350
imp 8351 89
= 298 193
refl 168
law 8354
subst 8353 17 112 8318 8355
spec 1901 168 2473
subst 8352 168 298 8356 8357
subst 8052 51 8 8327 8358
mp 2031 2473 8359
intro 8360
mp 7482 8030 8361
intro 8362
dne 8363
mp 2031 2473 8364
intro 8365
= 13 0
imp 1460 191
imp 1503 2589
imp 8369 89
imp 8370 89
imp 1468 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 1466 8385
imp 8386 89
imp 8368 8387
imp 8388 89
imp 8389 191
imp 1460 8390
spec 8314 17 8315
spec 8391 5 8392
mp 1765 8393 2473
mp 1844 8394 2473
subst 8054 5 0 8395 8307
= 2 0
= 113 298
imp 8398 89
all 8399
imp 8400 89
imp 650 6467
imp 1460 8402
= 3026 5
imp 8404 89
all 8405
imp 8406 89
imp 108 8407
imp 6871 8408
all 8409
spec 125 298 2473
spec 8410 17 8411
spec 8403 168 8412
mp 1765 8413 2473
spec 102 17 2473
mp 8401 8414 8415
mp 1906 8317 8416
mp 1972 8417 2473
subst 4622 1 0 8418 4752
add0 0
law 8420
subst 8397 0 1 8419 8421
subst 8367 0 5 8396 8422
subst 5776 8 0 8423 5781
= 1644 5
imp 8425 89
all 8426
imp 8427 89
imp 8428 890
= 8 578
imp 8430 89
all 8431
imp 8432 89
= 892 903
imp 1685 1008
imp 8435 89
imp 8436 89
imp 8434 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8433 8451
imp 8452 89
imp 8429 8453
imp 8454 89
imp 8428 8455
spec 1031 298 2473
spec 8456 168 8457
= 1644 6
imp 8459 89
all 8460
imp 8461 89
imp 6467 8462
spec 175 298 2473
spec 8463 17 8464
mp 1765 8465 2473
mp 1977 8458 8466
subst 8052 0 8 8424 8467
mp 2031 2473 8468
intro 8469
mp 7480 8366 8470
intro 8471
dne 8472
intro 8473
intro 8474
gen 8475
gen 8476
gen 8477
gen 8478
mp 2037 7479 8479
intro 8480
spec 888 1 2473
= 169 17
imp 8483 89
all 8484
imp 8485 89
imp 8486 1231
= 25 17
imp 8488 89
all 8489
imp 8490 89
= 1033 379
imp 1094 1288
imp 8493 89
imp 8494 89
imp 930 8495
imp 8496 89
imp 8497 89
imp 8492 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8491 8512
imp 8513 89
imp 8487 8514
imp 8515 89
* 52 51
= 8517 1
+ 5 0
= 8519 5
+ 17 0
= 8521 17
= 1283 5
imp 8523 8084
imp 1341 8524
imp 1437 8525
imp 1437 8526
imp 8522 8527
= 5853 112
= 902 974
imp 8530 89
all 8531
imp 8532 89
+ 979 379
= 17 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8533 8539
imp 8540 89
imp 8541 89
imp 972 8542
imp 8543 89
imp 8544 89
imp 748 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
= 577 974
imp 8554 89
all 8555
imp 8556 89
+ 979 127
= 17 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8557 8563
imp 8564 89
imp 8565 89
imp 972 8566
imp 8567 89
imp 8568 89
imp 748 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8110 1231
imp 1538 1288
imp 8579 89
imp 8580 89
imp 1796 8581
imp 8582 89
imp 8583 89
imp 8116 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8115 8598
imp 8599 89
imp 8578 8600
imp 8601 89
imp 1284 8602
imp 1341 8603
imp 8577 8604
imp 8553 8605
imp 8529 8606
all 8607
= 5855 127
imp 8165 1231
imp 2153 1288
imp 8611 89
imp 8612 89
imp 1503 8613
imp 8614 89
imp 8615 89
imp 8171 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8170 8630
imp 8631 89
imp 8610 8632
imp 8633 89
imp 1284 8634
imp 1341 8635
imp 965 8636
imp 1258 8637
imp 8609 8638
all 8639
all 8640
= 3026 527
imp 8642 89
all 8643
imp 8644 89
imp 8645 1231
= 1104 527
imp 8647 89
all 8648
imp 8649 89
= 1109 794
imp 1184 1288
imp 8652 89
imp 8653 89
imp 3060 8654
imp 8655 89
imp 8656 89
imp 8651 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8650 8671
imp 8672 89
imp 8646 8673
imp 8674 89
imp 1284 8675
imp 999 8676
imp 1094 8677
imp 930 8678
imp 8492 8679
all 8680
all 8681
all 8682
= 1097 534
imp 8684 89
all 8685
imp 8686 89
imp 8687 1102
= 3309 534
imp 8689 89
all 8690
imp 8691 89
= 3314 894
imp 1147 3909
imp 8694 89
imp 8695 89
imp 8693 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8692 8710
imp 8711 89
imp 8688 8712
imp 8713 89
imp 1096 8714
imp 999 8715
imp 1820 8716
imp 1070 8717
imp 8060 8718
all 8719
all 8720
all 8721
all 8722
imp 1096 3245
imp 999 8724
imp 1094 8725
imp 1796 8726
imp 2331 8727
all 8728
all 8729
all 8730
all 8731
all 8732
spec 1225 5 2473
spec 8733 5 8734
spec 8723 51 8735
spec 8683 0 8736
spec 8641 1 8737
spec 8608 1 8738
spec 8528 51 8739
add0 5
law 8741
mp 8520 8740 8742
mp 843 8743 2473
mp 843 8744 2473
mp 787 8745 2473
* 5 51
* 8747 51
= 8748 1
spec 53 1 2473
= 8748 52
refl 8517
law 8752
subst 8751 52 1 8750 8753
subst 8749 52 1 8750 8754
mp 8518 8746 8755
mp 8516 2473 8756
intro 8757
gen 8758
mp 887 8482 8759
intro 8760
dne 8761
gen 8762
mp 1902 8481 8763
intro 8764
imp 3955 89
all 8766
spec 888 127 2473
= 127 112
imp 999 89
all 8770
spec 888 17 2473
= 379 127
= 69 193
imp 8774 89
all 8775
= 59 0
imp 8777 89
spec 198 59 2473
= 0 59
imp 244 6675
spec 189 0 2473
spec 8781 59 8782
= 231 148
imp 8784 89
all 8785
imp 8786 89
imp 244 8787
imp 508 8788
spec 251 5 2473
spec 8789 1 8790
imp 3300 244
spec 1726 527 2473
spec 8792 5 8793
mp 1820 8794 2473
mp 240 8791 8795
imp 2991 244
spec 1726 112 2473
spec 8797 1 8798
mp 999 8799 2473
mp 244 8796 8800
mp 248 8783 8801
= 1 69
refl 59
law 8804
subst 8803 59 0 2473 8805
mp 8780 8802 8806
intro 8807
mp 8778 8779 8808
= 527 379
* 527 193
* 379 193
= 8811 8812
* 534 193
= 8814 8811
= 534 527
imp 8815 8816
* 705 193
= 8818 221
= 705 5
imp 8819 8820
all 8821
spec 229 527 2473
spec 8822 379 8823
spec 8817 1 8824
* 534 1
* 527 1
= 8826 8827
* 534 363
= 8829 1
* 69 527
* 379 69
* 363 534
= 8833 1
= 127 1
* 69 379
* 363 527
= 8837 1
* 17 379
* 5 8839
* 527 363
= 1 8841
= 8841 1
* 379 3867
* 17 112
* 527 8845
= 8846 1
* 379 17
* 5 8848
* 527 112
* 17 8850
= 8851 70
* 1 527
= 8827 8853
spec 66 379 2473
spec 8854 17 8855
refl 8849
law 8857
subst 8852 8848 8839 8856 8858
* 5 379
* 8860 17
* 17 527
* 8862 1
* 17 8827
= 8863 8864
* 148 1
* 112 59
= 8866 8867
all 8868
spec 86 5 2473
spec 8869 379 8870
spec 8865 17 8871
* 379 5
* 8873 17
* 527 17
* 8875 112
* 1 112
= 8876 8877
spec 8854 5 8855
refl 8874
law 8880
subst 8878 8873 8860 8879 8881
= 1 8876
* 8875 1
* 527 70
= 8884 8885
* 534 5
* 8887 1
* 534 59
= 8888 8889
all 8890
spec 86 379 2473
spec 8891 5 8892
spec 8886 17 8893
subst 8883 8874 8844 8894 8881
subst 8847 8874 8861 8882 8895
subst 8847 8861 8849 8872 8896
subst 8847 8849 8840 8859 8897
= 8841 8827
= 253 8877
spec 66 17 2473
spec 8900 5 8901
refl 8832
law 8903
subst 8899 69 3867 8902 8904
subst 8843 8844 8840 8898 8905
subst 8842 8832 8840 8906 8904
* 3867 379
* 8845 1
* 17 253
= 8909 8910
spec 8869 17 8870
spec 8911 379 8912
= 8837 8853
refl 8836
law 8915
subst 8914 69 3867 8902 8916
subst 8838 8908 8840 8913 8917
subst 8838 8840 8832 8907 8918
= 1 8837
= 3026 1478
imp 8921 89
all 8922
imp 8923 89
+ 1483 527
= 17 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 8924 8930
imp 8931 89
imp 8932 89
imp 1475 8933
imp 8934 89
imp 8935 89
imp 748 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
= 7655 705
+ 705 379
= 8946 794
= 1097 1159
imp 8948 89
all 8949
imp 8950 89
+ 1164 534
= 17 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8951 8957
imp 8958 89
imp 8959 89
imp 1155 8960
imp 8961 89
imp 8962 89
imp 748 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
* 253 527
= 8972 127
imp 3955 8973
imp 8944 8974
imp 8971 8975
imp 8947 8976
imp 4037 8977
+ 794 527
= 8979 894
= 3178 1122
imp 8981 89
all 8982
imp 8983 89
+ 1127 705
= 17 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8984 8990
imp 8991 89
imp 8992 89
imp 1118 8993
imp 8994 89
imp 8995 89
imp 748 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
= 3093 379
imp 3176 9005
imp 1184 9006
imp 9004 9007
imp 8980 9008
imp 4079 9009
all 9010
= 705 0
imp 4091 9012
* 59 1156
= 9014 17
imp 9015 89
imp 999 9016
imp 9017 89
imp 9018 89
imp 4123 9019
imp 9020 89
imp 9021 89
imp 3709 9022
imp 9023 89
imp 9024 89
imp 4099 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 4097 9039
imp 9040 89
imp 9013 9041
imp 9042 89
+ 894 534
= 9044 1035
imp 3300 1186
imp 3375 9046
imp 3224 9047
imp 9045 9048
imp 9043 9049
all 9050
all 9051
= 3768 1156
imp 9053 89
all 9054
imp 9055 89
= 794 0
imp 9056 9057
+ 1156 1
= 9059 1119
imp 9060 89
all 9061
imp 9062 89
+ 1111 112
= 9064 3189
= 577 3684
imp 9066 89
all 9067
imp 9068 89
+ 3689 127
= 17 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9069 9075
imp 9076 89
imp 9077 89
imp 3681 9078
imp 9079 89
imp 9080 89
imp 748 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
* 59 1119
= 9090 17
imp 9091 89
imp 999 9092
imp 9093 89
imp 9094 89
imp 9089 9095
imp 9096 89
imp 9097 89
imp 3814 9098
imp 9099 89
imp 9100 89
imp 9065 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9063 9115
imp 9116 89
imp 9058 9117
imp 9118 89
imp 999 3377
imp 3511 9120
imp 3351 9121
imp 3972 9122
imp 9119 9123
all 9124
all 9125
all 9126
+ 3197 1
= 9128 1119
imp 9129 89
all 9130
imp 9131 89
imp 9132 1102
+ 1119 1
= 9134 1148
imp 9135 89
all 9136
imp 9137 89
+ 3189 112
= 9139 3316
v n22
= 169 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 772
all 9146
all 9147
s 3674
* 9149 5
s 9150
= 902 9151
imp 9152 89
all 9153
imp 9154 89
* 1 9151
+ 9156 379
= 17 9157
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 9155 9162
imp 9163 89
imp 9164 89
imp 9148 9165
imp 9166 89
imp 9167 89
imp 748 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
= 577 3789
imp 9177 89
all 9178
imp 9179 89
+ 3794 127
= 17 9181
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 9180 9186
imp 9187 89
imp 9188 89
imp 3786 9189
imp 9190 89
imp 9191 89
imp 748 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 1190
imp 9201 89
imp 9202 89
imp 9176 9203
imp 9204 89
imp 9205 89
imp 9140 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9138 9220
imp 9221 89
imp 9133 9222
imp 9223 89
imp 3622 1443
imp 3487 9225
imp 4013 9226
imp 9224 9227
all 9228
all 9229
all 9230
all 9231
+ 3324 1
= 9233 527
imp 9234 89
all 9235
imp 9236 89
imp 9237 1102
= 1104 1111
imp 9239 89
all 9240
imp 9241 89
= 1109 3452
v n23
= 169 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 772
all 9249
all 9250
s 3779
* 9252 5
s 9253
= 902 9254
imp 9255 89
all 9256
imp 9257 89
* 1 9254
+ 9259 379
= 17 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 9258 9265
imp 9266 89
imp 9267 89
imp 9251 9268
imp 9269 89
imp 9270 89
imp 748 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 1193
imp 9280 89
imp 9281 89
imp 9243 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9242 9296
imp 9297 89
imp 9238 9298
imp 9299 89
= 1033 1148
imp 3598 1444
imp 9301 9302
imp 9300 9303
all 9304
all 9305
all 9306
all 9307
all 9308
spec 1453 705 2473
spec 9309 534 9310
spec 9232 379 9311
spec 9127 127 9312
spec 9052 112 9313
spec 9011 17 9314
spec 8978 5 9315
mp 3996 9316 2473
mp 8945 9317 2473
mp 8944 9318 2473
mp 1796 9319 2473
mp 965 9320 2473
subst 8920 8836 112 9321 8916
subst 8835 8836 8832 8919 9322
imp 3966 3443
imp 3351 3520
imp 9325 89
imp 9326 89
imp 3972 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 3971 9341
imp 9342 89
imp 9324 9343
imp 9344 89
imp 4007 3554
imp 3487 3631
imp 9347 89
imp 9348 89
imp 4013 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 4012 9363
imp 9364 89
imp 9346 9365
imp 9366 89
* 253 534
= 9368 127
imp 3955 9369
imp 8944 9370
imp 8971 9371
imp 8947 9372
imp 9367 9373
imp 4049 9012
imp 3733 9019
imp 9376 89
imp 9377 89
imp 3598 9378
imp 9379 89
imp 9380 89
imp 4055 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 4054 9395
imp 9396 89
imp 9375 9397
imp 9398 89
= 1185 379
imp 3176 9400
imp 1184 9401
imp 9004 9402
imp 8980 9403
imp 9399 9404
all 9405
imp 4091 9057
imp 4123 9095
imp 9408 89
imp 9409 89
imp 3709 9410
imp 9411 89
imp 9412 89
imp 4099 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 4097 9427
imp 9428 89
imp 9407 9429
imp 9430 89
imp 3300 3377
imp 3375 9432
imp 3224 9433
imp 9045 9434
imp 9431 9435
all 9436
all 9437
= 894 0
imp 9056 9439
* 59 1148
= 9441 17
imp 9442 89
imp 999 9443
imp 9444 89
imp 9445 89
imp 9089 9446
imp 9447 89
imp 9448 89
imp 3814 9449
imp 9450 89
imp 9451 89
imp 9065 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9063 9466
imp 9467 89
imp 9440 9468
imp 9469 89
imp 999 3513
imp 3511 9471
imp 3351 9472
imp 3972 9473
imp 9470 9474
all 9475
all 9476
all 9477
spec 9232 527 9311
spec 9478 127 9479
spec 9438 112 9480
spec 9406 17 9481
spec 9374 5 9482
mp 9345 9483 2473
mp 8945 9484 2473
mp 8944 9485 2473
mp 1796 9486 2473
mp 965 9487 2473
subst 8834 112 8832 9323 9488
* 5 8862
= 1 8833
* 3867 527
spec 8911 527 8912
* 1 534
= 8833 9494
refl 8831
law 9496
subst 9495 69 3867 8902 9497
subst 8834 9492 9490 9493 9498
subst 9491 8831 9490 9499 9497
* 527 3867
* 534 8845
= 9502 1
* 5 8875
* 534 112
* 17 9505
= 9506 70
= 8826 9494
spec 66 527 2473
spec 9508 17 9509
refl 9504
law 9511
subst 9507 8875 8862 9510 9512
* 5 527
* 9514 17
* 17 534
* 9516 1
* 17 8826
= 9517 9518
spec 8869 527 8870
spec 9519 17 9520
* 527 5
* 9522 17
* 534 17
* 9524 112
= 9525 8877
spec 9508 5 9509
refl 9523
law 9528
subst 9526 9522 9514 9527 9529
= 1 9525
* 9524 1
* 534 70
= 9532 9533
* 705 5
* 9535 1
* 705 59
= 9536 9537
all 9538
spec 86 527 2473
spec 9539 5 9540
spec 9534 17 9541
subst 9531 9523 9501 9542 9529
subst 9503 9523 9515 9530 9543
subst 9503 9515 9504 9521 9544
subst 9503 9504 9490 9513 9545
= 8829 8826
* 527 69
refl 9548
law 9549
subst 9547 69 3867 8902 9550
subst 8830 9501 9490 9546 9551
subst 8830 9490 8831 9500 9552
subst 8830 8831 8832 9489 9553
subst 8828 69 193 2473 9554
mp 8813 8825 9555
mp 8810 2473 9556
intro 9557
gen 9558
mp 8776 8809 9559
intro 9560
dne 9561
mp 8773 2473 9562
intro 9563
gen 9564
mp 8771 8772 9565
intro 9566
dne 9567
mp 8769 2473 9568
intro 9569
gen 9570
mp 8767 8768 9571
intro 9572
dne 9573
mp 7481 2473 9574
intro 9575
gen 9576
mp 8767 8768 9577
intro 9578
dne 9579
mp 37 2473 9580
intro 9581
gen 9582
mp 1769 7499 9583
intro 9584
dne 9585
mp 104 2473 9586
intro 9587
spec 8391 1 8392
mp 1765 9589 2473
mp 1869 9590 2473
subst 4622 1 0 9591 4752
subst 2611 0 1 9592 8395
mp 104 2473 9593
intro 9594
mp 7480 9588 9595
intro 9596
dne 9597
intro 9598
intro 9599
gen 9600
gen 9601
gen 9602
gen 9603
mp 1875 8765 9604
intro 9605
mp 1732 2473 2473
intro 9607
intro 9608
mp 1755 2473 9609
intro 9610
dne 9611
mp 1731 9612 2473
intro 9613
intro 9614
gen 9615
gen 9616
gen 9617
mp 1761 9606 9618
intro 9619
imp 1368 244
all 9621
imp 1726 9622
all 9623
imp 1341 244
all 9625
ind 1726
spec 1343 1 2473
mp 1341 9628 2473
subst 4622 1 51 9629 4752
spec 235 0 2473
subst 244 51 1 9630 9631
intro 9632
gen 9633
mp 9626 9627 9634
= 169 938
imp 9636 89
all 9637
imp 9638 89
imp 9639 772
all 9640
all 9641
* 1643 5
s 9643
= 680 9644
imp 9645 89
all 9646
imp 9647 89
* 1 9644
+ 9649 112
= 17 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9648 9655
imp 9656 89
imp 9657 89
imp 9642 9658
imp 9659 89
imp 9660 89
imp 748 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
= 5 303
imp 9670 89
imp 999 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 9669 9676
spec 1412 5 2473
spec 9677 1 9678
mp 1368 9679 2473
subst 8054 5 1403 2473 8307
= 231 298
imp 9682 89
all 9683
imp 9684 89
= 231 576
imp 9686 89
all 9687
imp 9688 89
= 231 583
imp 9690 89
all 9691
imp 9692 89
imp 244 9693
imp 9689 9694
spec 251 168 2473
spec 9695 1 9696
spec 235 17 2473
mp 9685 9697 9698
imp 999 244
spec 9700 1 2473
mp 1402 9701 2473
mp 244 9699 9702
subst 244 1403 5 9681 9703
intro 9704
mp 1404 2473 2473
intro 9706
intro 9707
mp 1406 2473 9708
intro 9709
dne 9710
mp 1404 9705 9711
intro 9712
mp 1402 2473 2473
intro 9714
intro 9715
mp 1406 2473 9716
intro 9717
dne 9718
mp 1402 9713 9719
intro 9720
mp 1407 9721 2473
mp 240 2473 9722
intro 9723
gen 9724
mp 1409 9680 9725
intro 9726
dne 9727
intro 9728
gen 9729
intro 9730
gen 9731
mp 9624 9635 9732
mp 1727 9620 9733
intro 9734
imp 7647 6992
imp 4938 7004
imp 9737 89
imp 9738 89
imp 6937 9739
imp 9740 89
imp 9741 89
imp 7654 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 7653 9756
imp 9757 89
imp 9736 9758
imp 9759 89
= 2202 0
imp 7753 9761
* 59 2370
= 9763 17
imp 9764 89
imp 999 9765
imp 9766 89
imp 9767 89
imp 5195 9768
imp 9769 89
imp 9770 89
imp 7198 9771
imp 9772 89
imp 9773 89
imp 7759 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 7758 9788
imp 9789 89
imp 9762 9790
imp 9791 89
imp 7846 6648
* 59 2518
= 9794 17
imp 9795 89
imp 999 9796
imp 9797 89
imp 9798 89
imp 5303 9799
imp 9800 89
imp 9801 89
imp 7322 9802
imp 9803 89
imp 9804 89
imp 7852 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 7851 9819
imp 9820 89
imp 9793 9821
imp 9822 89
* 578 1
* 973 9824
* 9825 892
* 938 17
= 9826 9827
* 903 112
s 9829
+ 9830 1
= 9831 2263
imp 9832 89
all 9833
imp 9834 89
+ 2268 9829
= 17 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9835 9841
imp 9842 89
imp 9843 89
imp 2260 9844
imp 9845 89
imp 9846 89
imp 748 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
* 1043 127
s 9856
+ 9857 1
= 9858 1923
imp 9859 89
all 9860
imp 9861 89
+ 1928 9856
= 17 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9862 9868
imp 9869 89
imp 9870 89
imp 1920 9871
imp 9872 89
imp 9873 89
imp 748 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
* 1511 379
s 9883
+ 9884 1
= 9885 1589
imp 9886 89
all 9887
imp 9888 89
+ 1594 9883
= 17 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9889 9895
imp 9896 89
imp 9897 89
imp 1586 9898
imp 9899 89
imp 9900 89
imp 748 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
+ 844 578
= 9910 938
+ 938 844
= 9912 903
* 1476 527
s 9914
+ 9915 1
= 9916 1660
imp 9917 89
all 9918
imp 9919 89
+ 1665 9914
= 17 9921
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
imp 9920 9926
imp 9927 89
imp 9928 89
imp 1657 9929
imp 9930 89
imp 9931 89
imp 748 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
= 680 1923
imp 9941 89
all 9942
imp 9943 89
+ 1928 112
= 17 9945
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 9944 9950
imp 9951 89
imp 9952 89
imp 1920 9953
imp 9954 89
imp 9955 89
imp 748 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
* 9827 1
* 9965 1686
= 9966 9829
= 7942 903
imp 9968 89
all 9969
imp 9970 89
= 1686 0
imp 9971 9972
= 3178 1043
imp 9974 89
all 9975
imp 9976 89
= 6126 1157
* 59 2225
= 9979 17
imp 9980 89
imp 999 9981
imp 9982 89
imp 9983 89
imp 6162 9984
imp 9985 89
imp 9986 89
imp 7987 9987
imp 9988 89
imp 9989 89
imp 9978 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 9977 10004
imp 10005 89
imp 9973 10006
imp 10007 89
imp 9967 10008
imp 9964 10009
imp 9909 10010
imp 9940 10011
imp 9913 10012
+ 903 938
= 10014 1043
* 1157 534
s 10016
+ 10017 1
= 10018 5170
imp 10019 89
all 10020
imp 10021 89
+ 5175 10016
= 17 10023
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 10022 10028
imp 10029 89
imp 10030 89
imp 5167 10031
imp 10032 89
imp 10033 89
imp 748 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
= 680 1589
imp 10043 89
all 10044
imp 10045 89
+ 1594 112
= 17 10047
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
imp 10046 10052
imp 10053 89
imp 10054 89
imp 1586 10055
imp 10056 89
imp 10057 89
imp 748 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
= 6999 9856
+ 1587 1
= 10068 1043
imp 10069 89
all 10070
imp 10071 89
= 2215 0
imp 10072 10073
= 3302 1511
imp 10075 89
all 10076
imp 10077 89
+ 1157 112
= 10079 1120
= 169 3682
imp 10081 89
all 10082
imp 10083 89
imp 10084 772
all 10085
all 10086
s 3460
* 10088 5
s 10089
= 902 10090
imp 10091 89
all 10092
imp 10093 89
* 1 10090
+ 10095 379
= 17 10096
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
imp 10094 10101
imp 10102 89
imp 10103 89
imp 10087 10104
imp 10105 89
imp 10106 89
imp 748 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
= 577 7962
imp 10116 89
all 10117
imp 10118 89
+ 7967 127
= 17 10120
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
imp 10119 10125
imp 10126 89
imp 10127 89
imp 7959 10128
imp 10129 89
imp 10130 89
imp 748 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
* 59 2380
= 10140 17
imp 10141 89
imp 999 10142
imp 10143 89
imp 10144 89
imp 10139 10145
imp 10146 89
imp 10147 89
imp 10115 10148
imp 10149 89
imp 10150 89
imp 10080 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10078 10165
imp 10166 89
imp 10074 10167
imp 10168 89
imp 10067 10169
imp 10066 10170
imp 4938 10171
imp 10042 10172
imp 10015 10173
all 10174
+ 1043 903
= 10176 1511
= 680 1660
imp 10178 89
all 10179
imp 10180 89
+ 1665 112
= 17 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 10181 10187
imp 10188 89
imp 10189 89
imp 1657 10190
imp 10191 89
imp 10192 89
imp 748 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
+ 1658 1
= 10202 1511
imp 10203 89
all 10204
imp 10205 89
= 2370 0
imp 10206 10207
= 3438 1476
imp 10209 89
all 10210
imp 10211 89
+ 1120 112
= 10213 3197
= 169 3787
imp 10215 89
all 10216
imp 10217 89
imp 10218 772
all 10219
all 10220
s 3571
* 10222 5
s 10223
= 902 10224
imp 10225 89
all 10226
imp 10227 89
* 1 10224
+ 10229 379
= 17 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10228 10235
imp 10236 89
imp 10237 89
imp 10221 10238
imp 10239 89
imp 10240 89
imp 748 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
= 577 10090
imp 10250 89
all 10251
imp 10252 89
+ 10095 127
= 17 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10253 10259
imp 10260 89
imp 10261 89
imp 10087 10262
imp 10263 89
imp 10264 89
imp 748 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
* 59 2217
= 10274 17
imp 10275 89
imp 999 10276
imp 10277 89
imp 10278 89
imp 10273 10279
imp 10280 89
imp 10281 89
imp 10249 10282
imp 10283 89
imp 10284 89
imp 10214 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10212 10299
imp 10300 89
imp 10208 10301
imp 10302 89
imp 9764 10303
imp 10201 10304
imp 5195 10305
imp 7198 10306
imp 10177 10307
all 10308
all 10309
+ 5168 1
= 10311 1476
imp 10312 89
all 10313
imp 10314 89
= 2518 0
imp 10315 10316
= 3549 1157
imp 10318 89
all 10319
imp 10320 89
+ 3197 112
= 10322 3324
= 169 9149
imp 10324 89
all 10325
imp 10326 89
imp 10327 772
all 10328
all 10329
s 3682
* 10331 5
s 10332
= 902 10333
imp 10334 89
all 10335
imp 10336 89
* 1 10333
+ 10338 379
= 17 10339
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10337 10344
imp 10345 89
imp 10346 89
imp 10330 10347
imp 10348 89
imp 10349 89
imp 748 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
= 577 10224
imp 10359 89
all 10360
imp 10361 89
+ 10229 127
= 17 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10362 10368
imp 10369 89
imp 10370 89
imp 10221 10371
imp 10372 89
imp 10373 89
imp 748 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
* 59 2372
= 10383 17
imp 10384 89
imp 999 10385
imp 10386 89
imp 10387 89
imp 10382 10388
imp 10389 89
imp 10390 89
imp 10358 10391
imp 10392 89
imp 10393 89
imp 10323 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10321 10408
imp 10409 89
imp 10317 10410
imp 10411 89
imp 9795 10412
imp 999 10413
imp 5303 10414
imp 7322 10415
imp 7852 10416
all 10417
all 10418
all 10419
+ 5276 1
= 10421 1157
imp 10422 89
all 10423
imp 10424 89
imp 10425 1102
= 3661 1120
imp 10427 89
all 10428
imp 10429 89
+ 3324 112
= 10431 3460
= 169 9252
imp 10433 89
all 10434
imp 10435 89
imp 10436 772
all 10437
all 10438
s 3787
* 10440 5
s 10441
= 902 10442
imp 10443 89
all 10444
imp 10445 89
* 1 10442
+ 10447 379
= 17 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 10446 10453
imp 10454 89
imp 10455 89
imp 10439 10456
imp 10457 89
imp 10458 89
imp 748 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
= 577 10333
imp 10468 89
all 10469
imp 10470 89
+ 10338 127
= 17 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10471 10477
imp 10478 89
imp 10479 89
imp 10330 10480
imp 10481 89
imp 10482 89
imp 748 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 1190
imp 10492 89
imp 10493 89
imp 10467 10494
imp 10495 89
imp 10496 89
imp 10432 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10430 10511
imp 10512 89
imp 10426 10513
imp 10514 89
imp 1096 10515
imp 999 10516
imp 6162 10517
imp 7987 10518
imp 9978 10519
all 10520
all 10521
all 10522
all 10523
= 1033 1120
+ 6135 1
= 10526 527
imp 10527 89
all 10528
imp 10529 89
imp 10530 1102
= 1104 3197
imp 10532 89
all 10533
imp 10534 89
= 1109 3571
s 9141
= 169 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 772
all 10542
all 10543
s 9149
* 10545 5
s 10546
= 902 10547
imp 10548 89
all 10549
imp 10550 89
* 1 10547
+ 10552 379
= 17 10553
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
imp 10551 10558
imp 10559 89
imp 10560 89
imp 10544 10561
imp 10562 89
imp 10563 89
imp 748 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 10572 1193
imp 10573 89
imp 10574 89
imp 10536 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10535 10589
imp 10590 89
imp 10531 10591
imp 10592 89
imp 1096 10593
imp 999 10594
imp 1094 10595
imp 10115 10596
imp 10525 10597
all 10598
all 10599
all 10600
all 10601
all 10602
spec 1225 938 2473
spec 10603 844 10604
spec 10524 892 10605
spec 10420 578 10606
spec 10310 9827 10607
spec 10175 973 10608
spec 10013 9824 10609
= 9912 1
+ 844 379
s 10612
+ 938 527
s 10614
= 10615 193
refl 10613
law 10617
subst 10616 10612 534 2473 10618
+ 51 3127
+ 51 10620
= 1 10615
= 10615 1
+ 10620 51
+ 51 3251
+ 10625 51
= 10626 1
+ 3127 51
+ 51 10628
+ 3251 51
+ 51 10630
= 10631 231
= 10630 1
+ 51 527
+ 379 10634
+ 527 231
+ 51 1104
= 10636 10637
+ 534 8
+ 5 3309
= 10639 10640
all 10641
spec 34 379 2473
spec 10642 51 10643
spec 10638 527 10644
+ 379 5891
+ 534 51
+ 527 10647
= 10648 1104
+ 1 534
= 3309 10650
spec 15 527 2473
spec 10651 51 10652
refl 10646
law 10654
subst 10649 5891 10634 10653 10655
+ 3251 1
+ 527 3309
= 10657 10658
+ 534 5
+ 10660 1
= 10661 10639
all 10662
spec 23 379 2473
spec 10663 527 10664
spec 10659 51 10665
subst 10633 10646 10635 10656 10666
subst 10633 10635 10620 10645 10667
refl 10629
law 10669
subst 10632 10628 10620 10668 10670
+ 10625 1
+ 51 10657
= 10672 10673
spec 5839 3127 5840
spec 10674 51 10675
subst 10627 10629 10621 10671 10676
s 10620
= 1 10626
+ 10620 0
s 10680
+ 10625 0
s 10682
= 10683 193
add0 10620
law 10685
refl 10681
law 10687
subst 10684 10680 10620 10686 10688
addS 10620 0
law 10690
subst 10627 10681 10678 10689 10691
refl 10624
law 10693
subst 10679 10624 10678 10692 10694
= 10614 1
+ 10634 379
+ 51 534
+ 10698 527
= 10699 1
+ 51 2215
+ 51 2370
= 10702 231
spec 10651 379 10652
refl 10701
law 10705
subst 10703 2215 3127 10704 10706
+ 10698 1
+ 51 3309
= 10708 10709
spec 5839 527 5840
spec 10710 379 10711
subst 10700 10701 10620 10707 10712
= 10614 3855
= 938 1
= 1 10647
= 10647 1
+ 527 0
s 10718
+ 534 0
s 10720
= 10721 193
add0 527
law 10723
refl 10719
law 10725
subst 10722 10718 527 10724 10726
addS 527 0
law 10728
subst 10717 10719 844 10727 10729
refl 5891
law 10731
subst 10716 5891 844 10730 10732
subst 10715 5891 10634 10653 10733
refl 10612
law 10735
subst 10714 844 10634 10734 10736
subst 10696 10697 10620 10713 10737
subst 10616 10612 10620 10738 10618
subst 10623 10678 10624 10695 10739
subst 10623 10624 10621 10677 10740
subst 10622 10613 10621 10741 10618
+ 10634 5878
+ 10698 10634
= 10744 1
+ 527 5878
+ 51 10746
+ 534 10634
+ 51 10748
= 10749 231
= 10748 1
+ 534 231
= 10752 10709
+ 705 8
+ 5 3445
= 10754 10755
all 10756
spec 34 527 2473
spec 10757 51 10758
spec 10753 379 10759
subst 10751 10701 10620 10707 10760
refl 10747
law 10762
subst 10750 10746 10620 10761 10763
spec 10710 5878 10711
subst 10745 10747 10621 10764 10765
+ 10634 578
+ 10698 844
= 10768 10708
= 844 1
= 1 5891
= 5891 1
+ 379 0
s 10773
= 10719 193
add0 379
law 10776
refl 10774
law 10778
subst 10775 10773 379 10777 10779
addS 379 0
law 10781
subst 10772 10774 578 10780 10782
refl 5889
law 10784
subst 10771 5889 578 10783 10785
subst 10770 5889 5878 5894 10786
refl 10767
law 10788
subst 10769 578 5878 10787 10789
+ 1 844
= 9912 10791
refl 9910
law 10793
subst 10792 844 10634 10734 10794
subst 10611 10767 10743 10790 10795
subst 10611 10743 10621 10766 10796
subst 10611 10621 10613 10742 10797
subst 10611 10613 938 10619 10798
mp 9911 10610 10799
* 1476 112
s 10801
+ 10802 1
= 10803 1660
imp 10804 89
all 10805
imp 10806 89
+ 1665 10801
= 17 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
imp 10807 10813
imp 10814 89
imp 10815 89
imp 1657 10816
imp 10817 89
imp 10818 89
imp 748 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 3437 10827
spec 884 534 2473
spec 10828 17 10829
mp 1796 10830 2473
mp 9909 10800 10831
* 1511 112
s 10833
+ 10834 1
= 10835 1589
imp 10836 89
all 10837
imp 10838 89
+ 1594 10833
= 17 10840
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 10839 10845
imp 10846 89
imp 10847 89
imp 1586 10848
imp 10849 89
imp 10850 89
imp 748 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 3300 10859
spec 884 527 2473
spec 10860 5 10861
mp 1820 10862 2473
mp 9882 10832 10863
* 1043 112
s 10865
+ 10866 1
= 10867 1923
imp 10868 89
all 10869
imp 10870 89
+ 1928 10865
= 17 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 10871 10877
imp 10878 89
imp 10879 89
imp 1920 10880
imp 10881 89
imp 10882 89
imp 748 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 3176 10891
spec 884 379 2473
spec 10892 1 10893
mp 3955 10894 2473
mp 9855 10864 10895
* 9827 973
* 10897 1686
= 10898 1
* 5 9824
* 10900 127
* 844 10901
* 973 1
* 10903 112
* 578 10904
+ 10902 10905
* 17 973
* 10907 379
* 938 10908
* 9827 5
* 10910 127
* 844 10911
+ 10909 10912
= 10913 1
* 844 17
* 578 17
+ 10915 10916
* 938 112
* 844 112
+ 10918 10919
* 193 112
= 10920 10921
= 1 705
= 1 10614
subst 10924 10612 534 2473 10736
refl 534
law 10926
subst 10923 534 10612 10925 10927
= 10920 1
+ 8839 8862
+ 17 10930
+ 17 10931
* 10613 17
* 10615 112
= 1 10934
= 10934 1
* 10621 17
+ 51 10625
* 10938 112
= 10939 1
* 51 17
* 10620 17
+ 10941 10942
* 51 112
* 10625 112
+ 10944 10945
= 10946 1
+ 17 10942
+ 112 10945
= 10949 113
= 10945 1
* 3127 17
+ 10941 10952
* 3251 112
+ 10944 10954
= 10955 1
+ 17 10952
+ 112 10954
= 10958 113
= 10954 1
+ 8848 8875
+ 8850 9505
= 10962 1
+ 8839 8875
* 112 527
+ 10965 9505
+ 10965 1
= 10966 10967
refl 10964
law 10969
subst 10968 8875 8862 9510 10970
+ 1 9505
= 10962 10972
refl 10961
law 10974
subst 10973 8848 8839 8856 10975
subst 10963 10964 10930 10971 10976
* 3251 1
+ 8827 8826
= 10978 10979
* 10660 1
+ 8826 59
= 10981 10982
all 10983
spec 80 379 2473
spec 10984 527 10985
spec 10980 17 10986
subst 10960 10961 10930 10977 10987
refl 10957
law 10989
subst 10959 10952 10930 10988 10990
+ 1 10954
= 10955 10992
spec 56 17 2473
refl 10953
law 10995
subst 10993 10941 17 10994 10996
subst 10956 10957 10931 10991 10997
* 10625 1
+ 55 10978
= 10999 11000
* 5835 1
+ 55 59
= 11002 11003
all 11004
spec 80 51 2473
spec 11005 3127 11006
spec 11001 17 11007
subst 10951 10953 10931 10998 11008
refl 10948
law 11010
subst 10950 10942 10931 11009 11011
+ 1 10945
= 10946 11013
refl 10943
law 11015
subst 11014 10941 17 10994 11016
subst 10947 10948 10932 11012 11017
* 10938 1
+ 55 10999
= 11019 11020
spec 11005 10620 11006
spec 11021 17 11022
subst 10940 10943 10932 11018 11023
= 10934 8877
refl 10933
law 11026
subst 11025 10613 10621 10741 11027
subst 10936 10937 10932 11024 11028
subst 10935 10933 10932 11029 11027
+ 17 8862
+ 17 8839
+ 11031 11032
* 112 534
+ 112 11034
+ 112 10965
+ 11035 11036
= 11037 1
+ 8862 11032
+ 17 11039
+ 11034 11036
+ 112 11041
= 11042 113
= 11041 1
+ 8862 8839
+ 17 11045
+ 11034 10965
+ 112 11047
= 11048 113
+ 11034 1
+ 1 11034
= 11050 11051
spec 15 8862 2473
spec 11052 8839 11053
refl 11046
law 11055
subst 11049 11045 10930 11054 11056
+ 11034 113
+ 112 11050
= 11058 11059
* 127 705
+ 11061 8
+ 11061 1
+ 5 11063
= 11062 11064
all 11065
spec 34 8862 2473
spec 11066 17 11067
spec 11060 8839 11068
subst 11044 11046 10931 11057 11069
refl 11040
law 11071
subst 11043 11039 10931 11070 11072
+ 11035 1
= 11074 11059
+ 127 5
+ 11076 1
+ 127 8
= 11077 11078
all 11079
spec 23 17 2473
spec 11080 8862 11081
spec 11075 11032 11082
subst 11038 11040 10932 11073 11083
+ 11031 10916
+ 11035 10919
= 11086 11074
= 10919 1
* 5878 17
* 10634 112
= 11090 1
+ 10941 8848
+ 10944 8850
= 11093 1
+ 17 8848
+ 112 8850
= 11096 113
refl 11095
law 11098
subst 11097 8848 8839 8856 11099
+ 1 8850
= 11093 11101
refl 11092
law 11103
subst 11102 10941 17 10994 11104
subst 11094 11095 11032 11100 11105
* 10634 1
+ 55 8827
= 11107 11108
spec 11005 379 11006
spec 11109 17 11110
subst 11091 11092 11032 11106 11111
= 10919 8877
refl 10916
law 11114
subst 11113 578 5878 10787 11115
subst 11088 11089 11032 11112 11116
refl 11085
law 11118
subst 11087 10916 11032 11117 11119
+ 1 10919
= 10920 11121
= 10918 1
* 10634 17
* 10698 112
= 11125 1
+ 10941 8875
+ 10944 9505
= 11128 1
+ 17 8875
+ 112 9505
= 11131 113
refl 11130
law 11133
subst 11132 8875 8862 9510 11134
= 11128 10972
refl 11127
law 11137
subst 11136 10941 17 10994 11138
subst 11129 11130 11031 11135 11139
* 10698 1
+ 55 8826
= 11141 11142
spec 11005 527 11006
spec 11143 17 11144
subst 11126 11127 11031 11140 11145
= 10918 8877
refl 10915
law 11148
subst 11147 844 10634 10734 11149
subst 11123 11124 11031 11146 11150
refl 10917
law 11152
subst 11122 10915 11031 11151 11153
subst 10929 11085 11033 11120 11154
subst 10929 11033 10932 11084 11155
subst 10929 10932 10933 11030 11156
subst 10922 10612 534 10928 11157
* 938 1
+ 11159 10912
= 11160 10920
= 1 10908
+ 527 578
= 11163 534
+ 534 844
= 11165 705
* 70 379
= 11167 112
imp 9964 11168
imp 1796 11169
imp 8944 11170
imp 11166 11171
imp 3996 11172
+ 705 938
= 11174 794
= 2556 127
imp 10066 11176
imp 2153 11177
imp 8971 11178
imp 11175 11179
imp 4037 11180
all 11181
+ 794 903
= 11183 894
imp 10201 3094
imp 1184 11185
imp 1147 11186
imp 11184 11187
imp 4079 11188
all 11189
all 11190
imp 999 1186
imp 3375 11192
imp 3224 11193
imp 3906 11194
imp 9043 11195
all 11196
all 11197
all 11198
imp 9056 1102
imp 9089 1190
imp 11201 89
imp 11202 89
imp 3814 11203
imp 11204 89
imp 11205 89
imp 9065 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 9063 11220
imp 11221 89
imp 11200 11222
imp 11223 89
imp 3511 1443
imp 3351 11225
imp 3972 11226
imp 11224 11227
all 11228
all 11229
all 11230
all 11231
= 9128 527
imp 11233 89
all 11234
imp 11235 89
imp 11236 1102
= 1104 1148
imp 11238 89
all 11239
imp 11240 89
= 1109 3316
imp 9176 1193
imp 11243 89
imp 11244 89
imp 11242 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 11241 11259
imp 11260 89
imp 11237 11261
imp 11262 89
= 1033 1119
imp 3487 1444
imp 11264 11265
imp 11263 11266
all 11267
all 11268
all 11269
all 11270
all 11271
spec 1453 534 2473
spec 11272 527 11273
spec 11232 127 11274
spec 11199 578 11275
spec 11191 17 11276
spec 11182 5 11277
spec 11173 9824 11278
mp 3930 11279 2473
= 11165 1
subst 10924 10612 10620 10738 10736
= 11165 3309
refl 11163
law 11284
subst 11283 578 5878 10787 11285
subst 11281 10746 10620 10761 11286
subst 11281 10620 10612 11282 11287
subst 11281 10612 534 2473 11288
mp 11164 11280 11289
mp 1796 11290 2473
mp 1820 11291 2473
mp 9855 11292 10895
refl 10901
law 11294
subst 11162 10901 17 11293 11295
* 844 1
+ 10918 11297
= 11298 10920
= 1 10911
= 10612 534
imp 7815 3086
imp 5303 3098
imp 11303 89
imp 11304 89
imp 3224 11305
imp 11306 89
imp 11307 89
imp 7821 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 7820 11322
imp 11323 89
imp 11302 11324
imp 11325 89
= 3302 903
imp 11327 89
all 11328
imp 11329 89
imp 11330 1102
= 3178 794
imp 11332 89
all 11333
imp 11334 89
= 6126 1156
imp 6162 1190
imp 11337 89
imp 11338 89
imp 3351 11339
imp 11340 89
imp 11341 89
imp 11336 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11335 11356
imp 11357 89
imp 11331 11358
imp 11359 89
= 10614 705
* 9965 127
= 11362 112
imp 3176 11363
imp 9909 11364
imp 8944 11365
imp 11361 11366
imp 11360 11367
= 3438 1043
imp 11369 89
all 11370
imp 11371 89
imp 11372 3307
= 3302 894
imp 11374 89
all 11375
imp 11376 89
= 10079 1119
imp 10139 3381
imp 11379 89
imp 11380 89
imp 3487 11381
imp 11382 89
imp 11383 89
imp 11378 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11377 11398
imp 11399 89
imp 11373 11400
imp 11401 89
+ 903 534
= 11403 794
imp 3300 3301
imp 4938 11405
imp 8971 11406
imp 11404 11407
imp 11402 11408
all 11409
= 3549 1511
imp 11411 89
all 11412
imp 11413 89
imp 11414 3443
= 3438 1035
imp 11416 89
all 11417
imp 11418 89
= 10213 1148
imp 10273 3517
imp 11421 89
imp 11422 89
imp 3598 11423
imp 11424 89
imp 11425 89
imp 11420 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11419 11440
imp 11441 89
imp 11415 11442
imp 11443 89
+ 1043 705
= 11445 894
imp 3437 2557
imp 5195 11447
imp 1147 11448
imp 11446 11449
imp 11444 11450
all 11451
all 11452
= 3661 1476
imp 11454 89
all 11455
imp 11456 89
imp 11457 3554
= 3549 1156
imp 11459 89
all 11460
imp 11461 89
= 10322 1111
imp 10382 3628
imp 11464 89
imp 11465 89
imp 3709 11466
imp 11467 89
imp 11468 89
imp 11463 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11462 11483
imp 11484 89
imp 11458 11485
imp 11486 89
imp 5303 4080
imp 3224 11488
imp 7821 11489
imp 11487 11490
all 11491
all 11492
all 11493
= 3768 1157
imp 11495 89
all 11496
imp 11497 89
imp 11498 1102
= 3661 1119
imp 11500 89
all 11501
imp 11502 89
= 10431 3189
imp 3814 10494
imp 11505 89
imp 11506 89
imp 11504 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11503 11521
imp 11522 89
imp 11499 11523
imp 11524 89
imp 6162 1443
imp 3351 11526
imp 11336 11527
imp 11525 11528
all 11529
all 11530
all 11531
all 11532
spec 11272 844 11273
spec 11533 112 11534
spec 11494 379 11535
spec 11453 17 11536
spec 11410 973 11537
spec 11368 1 11538
mp 11326 11539 2473
mp 11301 11540 2473
mp 1796 11541 2473
mp 9882 11542 10863
mp 3955 11543 2473
refl 10904
law 11545
subst 11300 10904 17 11544 11546
subst 11299 17 10904 11547 11153
subst 11161 17 10901 11296 11548
subst 10914 10917 9827 11158 11549
* 112 379
* 5 11551
* 1 11552
* 379 527
* 112 11554
* 5 11555
* 1 11556
* 5 10965
* 1 11558
* 5 127
* 1 11560
* 127 379
* 5 11562
* 1 11563
* 127 11554
* 5 11565
* 1 11566
* 127 527
* 5 11568
* 1 11569
+ 11567 11570
+ 11564 11571
+ 11561 11572
+ 11559 11573
+ 11557 11574
+ 11553 11575
+ 4177 11576
= 1 10913
+ 11557 11559
+ 11553 11579
+ 4177 11580
+ 11573 11581
* 17 11554
* 5 11583
* 527 534
* 379 11585
* 17 11586
* 5 11587
* 379 534
* 17 11589
* 5 11590
+ 11588 11591
+ 11584 11592
+ 8840 11593
* 17 127
* 5 11595
* 17 11568
* 5 11597
* 127 11585
* 17 11599
* 5 11600
* 127 534
* 17 11602
* 5 11603
+ 11601 11604
+ 11598 11605
+ 11596 11606
+ 11594 11607
= 11608 1
+ 11559 11572
+ 11557 11610
+ 11553 11611
+ 4177 11612
+ 11561 11613
+ 11604 11593
+ 11601 11615
+ 11598 11616
+ 11596 11617
+ 8840 11618
= 11619 1
+ 11561 11612
+ 4177 11621
+ 8840 11617
+ 11596 11623
+ 11596 1
= 11624 11625
= 11623 1
+ 11561 11611
+ 11553 11628
+ 8840 11616
+ 11598 11630
+ 11598 1
= 11631 11632
= 11630 1
+ 11561 11610
+ 11557 11635
+ 8840 11615
+ 11601 11637
+ 11601 1
= 11638 11639
+ 11604 1
+ 8840 11641
+ 8840 1
+ 11604 11643
= 11642 11644
* 17 10965
+ 11646 8
+ 11646 1
+ 5 11648
= 11647 11649
all 11650
spec 34 11561 2473
spec 11651 11559 11652
spec 11645 11572 11653
refl 11636
law 11655
subst 11640 11635 11574 11654 11656
+ 8840 11639
+ 11601 11643
= 11658 11659
spec 11651 11557 11652
spec 11660 11610 11661
subst 11634 11636 11575 11657 11662
refl 11629
law 11664
subst 11633 11628 11575 11663 11665
+ 8840 11632
+ 11598 11643
= 11667 11668
spec 11651 11553 11652
spec 11669 11611 11670
subst 11627 11629 11576 11666 11671
refl 11622
law 11673
subst 11626 11621 11576 11672 11674
+ 8840 11625
+ 11596 11643
= 11676 11677
spec 11651 4177 11652
spec 11678 11612 11679
subst 11620 11622 11577 11675 11680
+ 11572 11581
+ 11561 11682
+ 11593 11607
+ 8840 11684
= 11685 11643
= 11684 1
+ 11559 11571
+ 11557 11688
+ 11553 11689
+ 4177 11690
+ 11564 11691
+ 11604 11592
+ 11601 11693
+ 11598 11694
+ 11596 11695
+ 11584 11696
= 11697 1
+ 11564 11690
+ 4177 11699
+ 11584 11695
+ 11596 11701
= 11702 11625
= 11701 1
+ 11564 11689
+ 11553 11705
+ 11584 11694
+ 11598 11707
= 11708 11632
= 11707 1
+ 11564 11688
+ 11557 11711
+ 11584 11693
+ 11601 11713
= 11714 11639
+ 11584 11641
+ 11584 1
+ 11604 11717
= 11716 11718
* 112 11585
* 17 11720
+ 11721 8
+ 11721 1
+ 5 11723
= 11722 11724
all 11725
spec 34 11564 2473
spec 11726 11559 11727
spec 11719 11571 11728
refl 11712
law 11730
subst 11715 11711 11610 11729 11731
+ 11584 11639
+ 11601 11717
= 11733 11734
spec 11726 11557 11727
spec 11735 11688 11736
subst 11710 11712 11611 11732 11737
refl 11706
law 11739
subst 11709 11705 11611 11738 11740
+ 11584 11632
+ 11598 11717
= 11742 11743
spec 11726 11553 11727
spec 11744 11689 11745
subst 11704 11706 11612 11741 11746
refl 11700
law 11748
subst 11703 11699 11612 11747 11749
+ 11584 11625
+ 11596 11717
= 11751 11752
spec 11726 4177 11727
spec 11753 11690 11754
subst 11698 11700 11613 11750 11755
+ 11571 11581
+ 11564 11757
+ 11592 11607
+ 11584 11759
= 11760 11717
= 11759 1
+ 11559 11570
+ 11557 11763
+ 11553 11764
+ 4177 11765
+ 11567 11766
+ 11604 11591
+ 11601 11768
+ 11598 11769
+ 11596 11770
+ 11588 11771
= 11772 1
+ 11567 11765
+ 4177 11774
+ 11588 11770
+ 11596 11776
= 11777 11625
= 11776 1
+ 11567 11764
+ 11553 11780
+ 11588 11769
+ 11598 11782
= 11783 11632
= 11782 1
+ 11567 11763
+ 11557 11786
+ 11588 11768
+ 11601 11788
= 11789 11639
+ 11588 11641
+ 11588 1
+ 11604 11792
= 11791 11793
* 534 705
* 527 11795
* 112 11796
* 17 11797
+ 11798 8
+ 11798 1
+ 5 11800
= 11799 11801
all 11802
spec 34 11567 2473
spec 11803 11559 11804
spec 11794 11570 11805
refl 11787
law 11807
subst 11790 11786 11688 11806 11808
+ 11588 11639
+ 11601 11792
= 11810 11811
spec 11803 11557 11804
spec 11812 11763 11813
subst 11785 11787 11689 11809 11814
refl 11781
law 11816
subst 11784 11780 11689 11815 11817
+ 11588 11632
+ 11598 11792
= 11819 11820
spec 11803 11553 11804
spec 11821 11764 11822
subst 11779 11781 11690 11818 11823
refl 11775
law 11825
subst 11778 11774 11690 11824 11826
+ 11588 11625
+ 11596 11792
= 11828 11829
spec 11803 4177 11804
spec 11830 11765 11831
subst 11773 11775 11691 11827 11832
+ 11570 11581
+ 11567 11834
+ 11591 11607
+ 11588 11836
= 11837 11792
= 11836 1
+ 11570 11580
+ 4177 11840
+ 11591 11606
+ 11596 11842
= 11843 11625
= 11842 1
+ 11570 11579
+ 11553 11846
+ 11591 11605
+ 11598 11848
= 11849 11632
= 11848 1
+ 11570 11559
+ 11557 11852
+ 11591 11604
+ 11601 11854
= 11855 11639
+ 11591 1
+ 1 11591
= 11857 11858
spec 15 11570 2473
spec 11859 11559 11860
refl 11853
law 11862
subst 11856 11852 11763 11861 11863
+ 11591 11639
+ 11601 11857
= 11865 11866
* 527 705
* 112 11868
* 17 11869
+ 11870 8
+ 11870 1
+ 5 11872
= 11871 11873
all 11874
spec 34 11570 2473
spec 11875 11557 11876
spec 11867 11559 11877
subst 11851 11853 11764 11864 11878
refl 11847
law 11880
subst 11850 11846 11764 11879 11881
+ 11591 11632
+ 11598 11857
= 11883 11884
spec 11875 11553 11876
spec 11885 11579 11886
subst 11845 11847 11765 11882 11887
refl 11841
law 11889
subst 11844 11840 11765 11888 11890
+ 11591 11625
+ 11596 11857
= 11892 11893
spec 11875 4177 11876
spec 11894 11580 11895
subst 11839 11841 11766 11891 11896
refl 11835
law 11898
subst 11838 11834 11766 11897 11899
+ 11592 1
+ 11588 11857
= 11901 11902
+ 11798 5
+ 11904 1
= 11905 11799
all 11906
spec 23 11567 2473
spec 11907 11570 11908
spec 11903 11581 11909
subst 11762 11835 11767 11900 11910
subst 11762 11767 11691 11833 11911
refl 11758
law 11913
subst 11761 11757 11691 11912 11914
+ 11593 1
+ 11584 11901
= 11916 11917
+ 11721 5
+ 11919 1
= 11920 11722
all 11921
spec 23 11564 2473
spec 11922 11571 11923
spec 11918 11581 11924
subst 11687 11758 11692 11915 11925
subst 11687 11692 11613 11756 11926
refl 11683
law 11928
subst 11686 11682 11613 11927 11929
+ 11594 1
+ 8840 11916
= 11931 11932
+ 11646 5
+ 11934 1
= 11935 11647
all 11936
spec 23 11561 2473
spec 11937 11572 11938
spec 11933 11581 11939
subst 11609 11683 11614 11930 11940
subst 11609 11614 11577 11681 11941
+ 11573 10905
+ 11594 10912
= 11944 11931
= 10912 1
+ 4177 11559
* 5878 11947
+ 11596 11604
* 10634 11949
= 11950 1
+ 11553 11557
+ 11947 11952
+ 11598 11601
+ 11949 11954
= 11955 1
+ 11559 11952
+ 4177 11957
+ 11604 11954
+ 11596 11959
= 11960 11625
= 11959 1
+ 11559 11557
+ 11553 11963
+ 11604 11601
+ 11598 11965
= 11966 11632
+ 1 11604
= 11641 11968
spec 15 11559 2473
spec 11969 11557 11970
refl 11964
law 11972
subst 11967 11963 11579 11971 11973
+ 11604 11632
+ 11598 11641
= 11975 11976
* 379 705
* 112 11978
* 17 11979
+ 11980 8
+ 11980 1
+ 5 11982
= 11981 11983
all 11984
spec 34 11559 2473
spec 11985 11553 11986
spec 11977 11557 11987
subst 11962 11964 11580 11974 11988
refl 11958
law 11990
subst 11961 11957 11580 11989 11991
+ 11949 1
+ 11596 11641
= 11993 11994
* 17 11551
+ 11996 5
+ 11997 1
+ 11996 8
= 11998 11999
all 12000
spec 23 4177 2473
spec 12001 11559 12002
spec 11995 11952 12003
subst 11956 11958 11581 11992 12004
* 51 11947
* 379 11947
+ 12006 12007
* 51 11949
* 527 11949
+ 12009 12010
= 12011 1
+ 11947 12007
+ 11949 12010
= 12014 11993
= 12010 1
* 379 4177
* 379 11559
+ 12017 12018
* 527 11596
* 527 11604
+ 12020 12021
= 12022 1
+ 11553 12018
+ 11598 12021
= 12025 11632
= 12021 1
* 379 11558
* 1 12028
* 527 11603
* 5 12030
= 12031 59
= 12030 1
* 379 10965
* 5 12034
* 527 11602
* 17 12036
= 12037 70
= 12036 1
* 11551 527
* 11568 1
* 127 8827
= 12041 12042
* 8873 1
* 379 59
= 12044 12045
all 12046
spec 86 112 2473
spec 12047 379 12048
spec 12043 527 12049
* 379 112
* 12051 527
* 527 127
* 12053 534
= 12054 9494
spec 8854 112 8855
refl 12052
law 12057
subst 12055 12051 11551 12056 12058
= 1 12054
* 12053 1
* 127 1
* 527 12062
= 12061 12063
spec 8891 112 8892
spec 12064 527 12065
subst 12060 12052 12034 12066 12058
subst 12039 12052 12040 12059 12067
subst 12039 12040 11555 12050 12068
refl 12035
law 12070
subst 12038 12034 11555 12069 12071
* 8860 10965
spec 8865 10965 8871
* 8873 10965
* 8875 11602
* 1 11602
= 12076 12077
refl 12075
law 12079
subst 12078 8873 8860 8879 12080
= 1 12076
spec 8886 10965 8893
subst 12082 12075 12028 12083 12080
subst 12033 12075 12073 12081 12084
subst 12033 12073 12035 12074 12085
subst 12033 12035 11556 12072 12086
refl 12029
law 12088
subst 12032 12028 11556 12087 12089
* 1 379
* 12091 11558
* 9514 1
* 5 8827
= 12093 12094
spec 85 379 4184
spec 12095 11558 12096
* 379 1
* 12098 11558
* 9522 11603
* 1 11603
= 12100 12101
spec 8854 1 8855
refl 12099
law 12104
subst 12102 12098 12091 12103 12105
= 1 12100
* 9522 1
* 527 59
= 12108 12109
spec 8891 1 8892
spec 12110 11558 12111
subst 12107 12099 12018 12112 12105
subst 12027 12099 12092 12106 12113
subst 12027 12092 12029 12097 12114
subst 12027 12029 11557 12090 12115
refl 12024
law 12117
subst 12026 12018 11557 12116 12118
+ 1 12021
= 12022 12120
= 12020 1
* 379 4176
* 1 12123
* 527 11595
* 5 12125
= 12126 59
= 12125 1
* 5 12051
* 17 12053
= 12130 70
refl 12129
law 12132
subst 12131 12051 11551 12056 12133
* 8860 112
spec 8865 112 8871
* 8873 112
* 8875 127
= 12138 4187
refl 12137
law 12140
subst 12139 8873 8860 8879 12141
= 1 12138
spec 8886 112 8893
subst 12143 12137 12123 12144 12141
subst 12128 12137 12135 12142 12145
subst 12128 12135 12129 12136 12146
subst 12128 12129 11552 12134 12147
refl 12124
law 12149
subst 12127 12123 11552 12148 12150
* 12091 4176
spec 12095 4176 12096
* 12098 4176
* 9522 11595
* 1 11595
= 12155 12156
refl 12154
law 12158
subst 12157 12098 12091 12103 12159
= 1 12155
spec 12110 4176 12111
subst 12161 12154 12017 12162 12159
subst 12122 12154 12152 12160 12163
subst 12122 12152 12124 12153 12164
subst 12122 12124 11553 12151 12165
refl 12019
law 12167
subst 12121 12017 11553 12166 12168
subst 12023 12024 11952 12119 12169
* 527 11625
+ 12020 8827
= 12171 12172
* 534 8
+ 8887 8826
= 12174 12175
all 12176
spec 74 379 2473
spec 12177 4177 12178
spec 12173 11559 12179
subst 12016 12019 11952 12170 12180
refl 12013
law 12182
subst 12015 12007 11952 12181 12183
+ 1 12010
= 12011 12185
= 12009 1
* 51 4177
* 51 11559
+ 12188 12189
* 51 11596
* 51 11604
+ 12191 12192
= 12193 1
+ 4177 12189
+ 11596 12192
= 12196 11625
spec 56 11559 2473
refl 12195
law 12199
subst 12197 12189 11559 12198 12200
+ 1 12192
= 12193 12202
spec 56 4177 2473
refl 12190
law 12205
subst 12203 12188 4177 12204 12206
subst 12194 12195 11947 12201 12207
* 51 11625
+ 12191 55
= 12209 12210
* 51 8
+ 734 55
= 12212 12213
all 12214
spec 74 51 2473
spec 12215 4177 12216
spec 12211 11559 12217
subst 12187 12190 11947 12208 12218
refl 12008
law 12220
subst 12186 12006 11947 12219 12221
subst 12012 12013 11953 12184 12222
spec 11109 11947 11110
subst 11951 12008 11953 12223 12224
subst 11951 11953 11581 12005 12225
* 5878 10904
* 10634 10911
= 12228 11107
= 10911 1
* 1 9514
+ 64 12231
* 12232 112
* 5 9516
+ 3867 12234
* 12235 127
= 12236 1
* 12231 112
+ 3123 12238
* 12234 127
+ 3868 12240
= 12241 1
+ 4177 12238
+ 11596 12240
= 12244 11625
= 12240 1
* 9514 112
* 1 12247
* 9516 127
* 5 12249
= 12250 59
= 12249 1
* 5 8850
* 534 127
* 17 12254
= 12255 70
spec 9508 112 9509
refl 12253
law 12258
subst 12256 8850 10965 12257 12259
spec 9519 112 9520
subst 12252 12253 11558 12260 12261
refl 12248
law 12263
subst 12251 12247 11558 12262 12264
* 12234 1
* 5 9517
= 12266 12267
spec 85 9514 4184
spec 12268 112 12269
subst 12246 12248 11559 12265 12270
refl 12243
law 12272
subst 12245 12238 11559 12271 12273
+ 1 12240
= 12241 12275
refl 12239
law 12277
subst 12276 3123 4177 4186 12278
subst 12242 12243 11947 12274 12279
* 12235 1
+ 4181 12266
= 12281 12282
+ 8845 5
* 12284 1
+ 8909 59
= 12285 12286
all 12287
spec 80 64 2473
spec 12288 12231 12289
spec 12283 112 12290
subst 12237 12239 11947 12280 12291
= 10911 4187
= 10910 1
+ 5 9514
* 12295 1
+ 17 9516
* 12297 5
= 12298 1
+ 59 12093
* 9516 5
+ 69 12301
= 12302 1
+ 64 12093
+ 3867 12301
+ 3867 1
= 12305 12306
= 12301 1
* 5 8853
* 5 534
* 17 12310
= 12311 1
* 64 527
spec 4183 527 4185
* 69 534
= 12315 9494
refl 2556
law 12317
subst 12316 59 64 4192 12318
= 1 12315
spec 8869 1 8870
spec 84 527 12321
subst 12320 2556 12309 12322 12318
subst 12312 2556 12313 12319 12323
subst 12312 12313 12231 12314 12324
* 17 8887
= 12326 70
spec 9508 1 9509
refl 12094
law 12329
subst 12327 8827 8853 12328 12330
spec 9519 1 9520
subst 12308 12094 12309 12331 12332
subst 12308 12309 12231 12325 12333
refl 12304
law 12335
subst 12307 12093 12231 12334 12336
+ 1 12301
= 12302 12338
refl 12300
law 12340
subst 12339 59 64 4192 12341
subst 12303 12304 12232 12337 12342
* 12297 1
+ 70 9517
= 12344 12345
* 135 1
+ 253 59
= 12347 12348
all 12349
spec 80 5 2473
spec 12350 9514 12351
spec 12346 1 12352
subst 12299 12300 12232 12343 12353
= 10910 64
= 9827 1
* 10634 5
* 10698 17
= 12358 1
+ 734 9522
+ 10941 9524
= 12361 1
+ 5 9522
+ 17 9524
= 12364 25
refl 12363
law 12366
subst 12365 9522 9514 9527 12367
+ 1 9524
= 12361 12369
spec 56 5 2473
refl 12360
law 12372
subst 12370 734 5 12371 12373
subst 12362 12363 12295 12368 12374
spec 11143 5 11144
subst 12359 12360 12295 12375 12376
= 9827 4189
refl 973
law 12379
subst 12378 844 10634 10734 12380
subst 12356 12357 12295 12377 12381
refl 10903
law 12383
subst 12355 973 12295 12382 12384
subst 12294 12296 12232 12354 12385
subst 12293 10903 12232 12386 11546
subst 12230 12233 11947 12292 12387
refl 12227
law 12389
subst 12229 10904 11947 12388 12390
* 1 10911
= 10912 12392
refl 10905
law 12394
subst 12393 578 5878 10787 12395
subst 11946 12227 11948 12391 12396
subst 11946 11948 11581 12226 12397
refl 11943
law 12399
subst 11945 10905 11581 12398 12400
+ 1 10912
= 10913 12402
= 10909 1
+ 11561 11564
* 10634 12405
+ 8840 11584
* 10698 12407
= 12408 1
+ 12405 11571
+ 12407 1
+ 8840 11717
= 12411 12412
spec 11937 11564 11938
spec 12413 11571 12414
* 51 12405
* 527 12405
+ 12416 12417
* 51 12407
* 534 12407
+ 12419 12420
= 12421 1
+ 12405 12417
+ 12407 12420
= 12424 12411
= 12420 1
+ 11570 11567
spec 11859 11567 11860
* 527 11561
* 527 11564
+ 12429 12430
* 534 8840
* 534 11584
+ 12432 12433
= 12434 1
+ 11570 12430
+ 11591 12433
= 12437 11857
= 12433 1
* 527 11563
* 1 12440
* 534 11583
* 5 12442
= 12443 59
= 12442 1
* 527 11562
* 5 12446
* 534 11554
* 17 12448
= 12449 70
= 12448 1
* 527 379
* 127 12452
* 534 527
* 379 12454
= 12455 12098
spec 9508 379 9509
refl 12453
law 12458
subst 12456 12452 11554 12457 12459
* 11568 379
* 11589 1
* 379 8826
= 12462 12463
all 12110
spec 86 127 2473
spec 12465 527 12466
spec 12464 379 12467
* 12053 379
* 534 379
* 12470 527
= 12471 8853
spec 9508 127 9509
refl 12469
law 12474
subst 12472 12053 11568 12473 12475
= 1 12471
* 12470 1
* 534 12098
= 12478 12479
spec 9539 127 9540
spec 12480 379 12481
subst 12477 12469 12446 12482 12475
subst 12451 12469 12461 12476 12483
subst 12451 12461 12453 12468 12484
subst 12451 12453 11565 12460 12485
refl 12447
law 12487
subst 12450 12446 11565 12486 12488
* 9514 11562
spec 9519 11562 9520
* 9522 11562
* 9524 11554
* 1 11554
= 12493 12494
refl 12492
law 12496
subst 12495 9522 9514 9527 12497
= 1 12493
spec 9534 11562 9541
subst 12499 12492 12440 12500 12497
subst 12445 12492 12490 12498 12501
subst 12445 12490 12447 12491 12502
subst 12445 12447 11566 12489 12503
refl 12441
law 12505
subst 12444 12440 11566 12504 12506
* 8853 11563
* 12310 1
* 5 8826
= 12509 12510
spec 85 527 4184
spec 12511 11563 12512
* 8827 11563
* 8887 11583
* 1 11583
= 12515 12516
refl 12514
law 12518
subst 12517 8827 8853 12328 12519
= 1 12515
spec 9539 1 9540
spec 8890 11563 12522
subst 12521 12514 12430 12523 12519
subst 12439 12514 12508 12520 12524
subst 12439 12508 12441 12513 12525
subst 12439 12441 11567 12507 12526
refl 12436
law 12528
subst 12438 12430 11567 12527 12529
+ 1 12433
= 12434 12531
= 12432 1
* 527 11560
* 1 12534
* 534 8839
* 5 12536
= 12537 59
= 12536 1
* 5 12053
* 17 12470
= 12541 70
refl 12540
law 12543
subst 12542 12053 11568 12473 12544
* 9514 127
spec 9519 127 9520
* 9522 127
* 9524 379
= 12549 12091
refl 12548
law 12551
subst 12550 9522 9514 9527 12552
= 1 12549
spec 9534 127 9541
subst 12554 12548 12534 12555 12552
subst 12539 12548 12546 12553 12556
subst 12539 12546 12540 12547 12557
subst 12539 12540 11569 12545 12558
refl 12535
law 12560
subst 12538 12534 11569 12559 12561
* 8853 11560
spec 12511 11560 12512
* 8827 11560
* 8887 8839
* 1 8839
= 12566 12567
refl 12565
law 12569
subst 12568 8827 8853 12328 12570
= 1 12566
spec 8890 11560 12522
subst 12572 12565 12429 12573 12570
subst 12533 12565 12563 12571 12574
subst 12533 12563 12535 12564 12575
subst 12533 12535 11570 12562 12576
refl 12431
law 12578
subst 12532 12429 11570 12577 12579
subst 12435 12436 12427 12530 12580
* 534 11643
+ 12432 8826
= 12582 12583
* 705 8
* 705 1
+ 9535 12586
= 12585 12587
all 12588
spec 74 527 2473
spec 12589 11561 12590
spec 12584 11564 12591
subst 12426 12431 12427 12581 12592
subst 12426 12427 11571 12428 12593
refl 12423
law 12595
subst 12425 12417 11571 12594 12596
+ 1 12420
= 12421 12598
= 12419 1
* 51 11561
* 51 11564
+ 12601 12602
* 51 8840
* 51 11584
+ 12604 12605
= 12606 1
+ 11561 12602
+ 8840 12605
= 12609 11643
spec 56 11564 2473
refl 12608
law 12612
subst 12610 12602 11564 12611 12613
+ 1 12605
= 12606 12615
spec 56 11561 2473
refl 12603
law 12618
subst 12616 12601 11561 12617 12619
subst 12607 12608 12405 12614 12620
* 51 11643
+ 12604 55
= 12622 12623
spec 12215 11561 12216
spec 12624 11564 12625
subst 12600 12603 12405 12621 12626
refl 12418
law 12628
subst 12599 12416 12405 12627 12629
subst 12422 12423 12410 12597 12630
spec 11143 12405 11144
subst 12409 12418 12410 12631 12632
subst 12409 12410 11573 12415 12633
* 10634 10901
* 10698 10908
= 12636 11141
= 10908 1
* 1 8860
+ 64 12639
* 12640 127
+ 3867 9490
* 12642 379
= 12643 1
* 64 127
* 12639 127
+ 12645 12646
* 9490 379
+ 8908 12648
= 12649 1
+ 11561 12646
+ 8840 12648
= 12652 11643
= 12648 1
* 8860 127
* 1 12655
* 8862 379
* 5 12657
= 12658 59
= 12657 1
* 379 127
* 5 12661
* 17 12452
= 12663 70
spec 8854 127 8855
refl 12662
law 12666
subst 12664 12661 11562 12665 12667
spec 8865 127 8871
subst 12660 12662 11563 12668 12669
refl 12656
law 12671
subst 12659 12655 11563 12670 12672
* 9490 1
* 5 8863
= 12674 12675
spec 85 8860 4184
spec 12676 127 12677
subst 12654 12656 11564 12673 12678
refl 12651
law 12680
subst 12653 12646 11564 12679 12681
+ 1 12648
= 12649 12683
spec 4183 127 4185
refl 12647
law 12686
subst 12684 12645 11561 12685 12687
subst 12650 12651 12405 12682 12688
* 12642 1
+ 4181 12674
= 12690 12691
spec 12288 12639 12289
spec 12692 127 12693
subst 12644 12647 12405 12689 12694
= 10908 12091
= 10907 1
+ 1 12091
* 5 12698
* 17 12295
= 12700 1
* 5 12091
+ 59 12702
* 17 9514
+ 69 12704
= 12705 1
+ 64 12702
+ 3867 12704
= 12708 12306
= 12704 1
* 64 379
spec 4183 379 4185
= 8831 8853
refl 1539
law 12714
subst 12713 59 64 4192 12715
= 1 8831
spec 84 379 12321
subst 12717 1539 12702 12718 12715
subst 12710 1539 12711 12716 12719
subst 12710 12711 12639 12712 12720
refl 12707
law 12722
subst 12709 12702 12639 12721 12723
+ 1 12704
= 12705 12725
refl 12703
law 12727
subst 12726 59 64 4192 12728
subst 12706 12707 12640 12724 12729
* 112 8
+ 148 253
= 12731 12732
all 12733
spec 74 5 2473
spec 12734 1 12735
spec 72 12091 12736
subst 12701 12703 12640 12730 12737
= 10907 70
= 973 1
* 5878 1
= 12357 1
+ 55 12098
= 12360 1
+ 1 12098
= 12363 8
refl 12745
law 12747
subst 12746 12098 12091 12103 12748
+ 1 9522
= 12360 12750
spec 56 1 2473
refl 12743
law 12753
subst 12751 55 1 12752 12754
subst 12744 12745 12698 12749 12755
spec 11109 1 11110
subst 12742 12743 12698 12756 12757
= 973 64
refl 9824
law 12760
subst 12759 578 5878 10787 12761
subst 12740 12741 12698 12758 12762
refl 10900
law 12764
subst 12739 9824 12698 12763 12765
subst 12697 12699 12640 12738 12766
subst 12696 10900 12640 12767 11295
subst 12638 12641 12405 12695 12768
refl 12635
law 12770
subst 12637 10901 12405 12769 12771
* 1 10908
= 10909 12773
refl 10902
law 12775
subst 12774 844 10634 10734 12776
subst 12404 12635 12406 12772 12777
subst 12404 12406 11573 12634 12778
refl 10906
law 12780
subst 12403 10902 11573 12779 12781
subst 10914 11943 11582 12401 12782
subst 10914 11582 11577 11942 12783
subst 11578 10906 11577 12784 12781
* 5 11554
* 1 12786
+ 12787 12231
+ 12639 12788
+ 64 12789
+ 112 127
* 12790 12791
* 17 11585
* 5 12793
+ 12794 12234
+ 9490 12795
+ 3867 12796
* 12797 3125
= 12798 1
+ 4177 11561
+ 12800 11612
+ 11596 8840
+ 12802 11617
= 12803 1
+ 12802 1
= 12805 11677
spec 12001 11561 12002
spec 12806 11612 12807
subst 12804 11622 11577 11675 12808
* 64 12791
* 12789 12791
+ 12810 12811
* 3867 3125
* 12796 3125
+ 12813 12814
= 12815 1
+ 12800 12811
+ 12802 12814
= 12818 12805
= 12814 1
+ 11553 11564
+ 12821 11689
+ 11598 11584
+ 12823 11694
= 12824 1
+ 12823 1
= 12826 11743
* 112 11589
* 17 12828
+ 12829 5
+ 12830 1
+ 12829 8
= 12831 12832
all 12833
spec 23 11553 2473
spec 12834 11564 12835
spec 12827 11689 12836
subst 12825 11706 11612 11741 12837
* 12639 12791
* 12788 12791
+ 12839 12840
* 9490 3125
* 12795 3125
+ 12842 12843
= 12844 1
+ 12821 12840
+ 12823 12843
= 12847 12826
= 12843 1
+ 11557 11567
+ 12850 11763
+ 11601 11588
+ 12852 11768
= 12853 1
+ 12852 1
= 12855 11811
* 379 11795
* 112 12857
* 17 12858
+ 12859 5
+ 12860 1
+ 12859 8
= 12861 12862
all 12863
spec 23 11557 2473
spec 12864 11567 12865
spec 12856 11763 12866
subst 12854 11787 11689 11809 12867
* 12787 12791
* 12231 12791
+ 12869 12870
* 12794 3125
* 12234 3125
+ 12872 12873
= 12874 1
+ 12850 12870
+ 12852 12873
= 12877 12855
= 12873 1
* 12231 127
+ 12238 12880
* 12234 379
+ 12240 12882
= 12883 1
+ 11559 12880
+ 11604 12882
= 12886 11641
= 12882 1
* 1 12546
* 9516 379
* 5 12890
= 12891 59
= 12890 1
subst 12893 12540 11569 12545 12547
refl 12889
law 12895
subst 12892 12546 11569 12894 12896
spec 12268 127 12269
subst 12888 12889 11570 12897 12898
refl 12885
law 12900
subst 12887 12880 11570 12899 12901
+ 1 12882
= 12883 12903
refl 12881
law 12905
subst 12904 12238 11559 12271 12906
subst 12884 12885 11763 12902 12907
* 12234 128
+ 12240 12266
= 12909 12910
* 112 705
* 17 12912
* 12913 8
* 12913 5
* 12913 1
+ 12915 12916
= 12914 12917
all 12918
spec 74 12231 2473
spec 12919 112 12920
spec 12911 127 12921
subst 12879 12881 11763 12908 12922
refl 12876
law 12924
subst 12878 12870 11763 12923 12925
+ 1 12873
= 12874 12927
= 12872 1
* 12787 112
* 12787 127
+ 12930 12931
* 12794 127
* 12794 379
+ 12933 12934
= 12935 1
+ 11557 12931
+ 11601 12934
= 12938 11639
= 12934 1
* 12786 127
* 1 12941
* 12793 379
* 5 12943
= 12944 59
= 12943 1
* 11554 127
* 5 12947
* 11585 379
* 17 12949
= 12950 70
= 12949 1
* 379 11568
* 527 11589
= 12954 1
* 11562 527
* 11554 1
* 379 8827
= 12957 12958
spec 12465 379 12466
spec 12959 527 12960
* 12661 527
* 12452 534
= 12963 9494
refl 12962
law 12965
subst 12964 12661 11562 12665 12966
= 1 12963
* 12452 1
* 527 12098
= 12969 12970
spec 8891 127 8892
spec 12971 527 12972
subst 12968 12962 12953 12973 12966
subst 12955 12962 12956 12967 12974
subst 12955 12956 11565 12961 12975
* 379 12053
* 527 12470
= 12978 8827
refl 12977
law 12980
subst 12979 12053 11568 12473 12981
* 11585 1
* 527 8826
= 12983 12984
spec 8891 527 8892
spec 12985 127 12986
subst 12952 12977 12953 12982 12987
subst 12952 12953 11565 12976 12988
refl 12948
law 12990
subst 12951 12947 11565 12989 12991
* 12793 1
* 17 12983
= 12993 12994
spec 8869 11554 8870
spec 12995 127 12996
subst 12946 12948 11566 12992 12997
refl 12942
law 12999
subst 12945 12941 11566 12998 13000
* 12794 1
* 5 12993
= 13002 13003
spec 85 12786 4184
spec 13004 127 13005
subst 12940 12942 11567 13001 13006
refl 12937
law 13008
subst 12939 12931 11567 13007 13009
+ 1 12934
= 12935 13011
= 12933 1
* 12786 112
* 1 13014
* 12793 127
* 5 13016
= 13017 59
= 13016 1
* 11554 112
* 5 13020
* 11585 127
* 17 13022
= 13023 70
= 13022 1
* 379 8850
* 527 12254
= 13027 8827
refl 13026
law 13029
subst 13028 8850 10965 12257 13030
spec 12985 112 12986
subst 13025 13026 12034 13031 13032
subst 13025 12034 11555 12069 13033
refl 13021
law 13035
subst 13024 13020 11555 13034 13036
spec 12995 112 12996
subst 13019 13021 11556 13037 13038
refl 13015
law 13040
subst 13018 13014 11556 13039 13041
spec 13004 112 13005
subst 13013 13015 11557 13042 13043
refl 12932
law 13045
subst 13012 12930 11557 13044 13046
subst 12936 12937 12850 13010 13047
* 12794 128
+ 12933 13002
= 13049 13050
* 112 11795
* 17 13052
* 13053 8
* 13053 5
* 13053 1
+ 13055 13056
= 13054 13057
all 13058
spec 74 12787 2473
spec 13059 112 13060
spec 13051 127 13061
subst 12929 12932 12850 13048 13062
refl 12871
law 13064
subst 12928 12869 12850 13063 13065
subst 12875 12876 12851 12926 13066
* 12795 1
+ 13002 12266
= 13068 13069
+ 13053 5
* 13071 1
+ 13056 59
= 13072 13073
all 13074
spec 80 12787 2473
spec 13075 12231 13076
spec 13070 12791 13077
subst 12849 12871 12851 13067 13078
subst 12849 12851 11689 12868 13079
refl 12846
law 13081
subst 12848 12840 11689 13080 13082
+ 1 12843
= 12844 13084
= 12842 1
* 12639 112
+ 13087 12646
* 9490 127
+ 13089 12648
= 13090 1
+ 11553 12646
+ 11598 12648
= 13093 11632
refl 13092
law 13095
subst 13094 12646 11564 12679 13096
= 13090 12683
= 13089 1
* 1 12135
* 8862 127
* 5 13101
= 13102 59
= 13101 1
subst 13104 12129 11552 12134 12136
refl 13100
law 13106
subst 13103 12135 11552 13105 13107
spec 12676 112 12677
subst 13099 13100 11553 13108 13109
refl 13088
law 13111
subst 13098 13087 11553 13110 13112
subst 13091 13092 12821 13097 13113
* 9490 128
+ 13089 12674
= 13115 13116
* 17 11034
* 13118 8
* 13118 5
* 13118 1
+ 13120 13121
= 13119 13122
all 13123
spec 74 12639 2473
spec 13124 112 13125
spec 13117 127 13126
subst 13086 13088 12821 13114 13127
refl 12841
law 13129
subst 13085 12839 12821 13128 13130
subst 12845 12846 12822 13083 13131
* 12796 1
+ 12674 13068
= 13133 13134
+ 13118 5
* 13136 1
+ 13121 59
= 13137 13138
all 13139
spec 80 12639 2473
spec 13140 12788 13141
spec 13135 12791 13142
subst 12820 12841 12822 13132 13143
subst 12820 12822 11612 12838 13144
refl 12817
law 13146
subst 12819 12811 11612 13145 13147
+ 1 12814
= 12815 13149
= 12813 1
+ 3123 12645
+ 3868 8908
= 13153 1
+ 4177 12645
+ 11596 8908
= 13156 11625
refl 13155
law 13158
subst 13157 12645 11561 12685 13159
+ 1 8908
= 13153 13161
refl 13152
law 13163
subst 13162 3123 4177 4186 13164
subst 13154 13155 12800 13160 13165
* 3867 128
+ 3868 4181
= 13167 13168
* 8845 8
* 8845 5
+ 13171 8909
= 13170 13172
all 13173
spec 74 64 2473
spec 13174 112 13175
spec 13169 127 13176
subst 13151 13152 12800 13166 13177
refl 12812
law 13179
subst 13150 12810 12800 13178 13180
subst 12816 12817 12801 13148 13181
* 12797 1
+ 4181 13133
= 13183 13184
spec 12288 12789 12289
spec 13185 12791 13186
subst 12799 12812 12801 13182 13187
subst 12799 12801 11577 12809 13188
* 12790 892
* 12797 1686
= 13191 13183
+ 1 379
= 2085 13193
spec 15 127 2473
spec 13194 112 13195
refl 13190
law 13197
subst 13192 892 12791 13196 13198
* 1 1686
= 10898 13200
= 10897 1
* 12295 12698
* 12297 12295
= 13204 1
+ 12640 12788
+ 12642 1
+ 9490 1
+ 3867 13208
= 13207 13209
+ 12284 1
+ 8845 8
= 13211 13212
all 13213
spec 23 64 2473
spec 13214 12639 13215
spec 13210 12788 13216
* 9514 12698
+ 12699 13218
* 9516 12295
+ 12700 13220
= 13221 1
+ 12640 13218
+ 12642 13220
= 13224 13207
= 13220 1
+ 12231 12787
+ 12234 1
+ 1 12234
= 13228 13229
spec 15 12231 2473
spec 13230 12787 13231
* 9514 12091
+ 12093 13233
* 9516 9514
+ 12301 13235
= 13236 1
+ 12231 13233
+ 12234 13235
= 13239 13228
= 13235 1
* 5 12494
* 5 11585
* 17 13243
= 13244 1
* 64 11554
spec 4183 11554 4185
* 59 11554
* 69 11585
* 1 11585
= 13249 13250
refl 13248
law 13252
subst 13251 59 64 4192 13253
= 1 13249
spec 84 11554 12321
subst 13255 13248 13242 13256 13253
subst 13245 13248 13246 13254 13257
subst 13245 13246 12787 13247 13258
* 527 12091
* 5 13260
* 534 9514
* 17 13262
= 13263 70
= 13262 1
* 1 12452
* 5 12454
= 13267 59
refl 13266
law 13269
subst 13268 12452 11554 12457 13270
* 8853 379
spec 12511 379 12512
* 8827 379
* 8887 527
= 13275 8853
refl 13274
law 13277
subst 13276 8827 8853 12328 13278
= 1 13275
spec 8890 379 12522
subst 13280 13274 13260 13281 13278
subst 13265 13274 13272 13279 13282
subst 13265 13272 13266 13273 13283
subst 13265 13266 12494 13271 13284
refl 13261
law 13286
subst 13264 13260 12494 13285 13287
spec 9519 12091 9520
subst 13241 13261 13242 13288 13289
subst 13241 13242 12787 13259 13290
refl 13238
law 13292
subst 13240 13233 12787 13291 13293
+ 1 13235
= 13236 13295
refl 13234
law 13297
subst 13296 12093 12231 12334 13298
subst 13237 13238 13227 13294 13299
* 9516 8
+ 12301 9517
= 13301 13302
* 12912 8
* 12912 5
* 12912 1
+ 13305 13306
= 13304 13307
all 13308
spec 74 9514 2473
spec 13309 1 13310
spec 13303 12091 13311
subst 13226 13234 13227 13300 13312
subst 13226 13227 12788 13232 13313
refl 13223
law 13315
subst 13225 13218 12788 13314 13316
+ 1 13220
= 13221 13318
refl 13219
law 13320
subst 13319 12699 12640 12738 13321
subst 13222 13223 13206 13317 13322
spec 12346 12698 12352
subst 13205 13219 13206 13323 13324
subst 13205 13206 12790 13217 13325
* 12295 9824
* 12297 973
= 13328 12344
refl 13327
law 13330
subst 13329 9824 12698 12763 13331
* 1 973
= 10897 13333
refl 9825
law 13335
subst 13334 973 12295 12382 13336
subst 13202 13327 13203 13332 13337
subst 13202 13203 12790 13326 13338
refl 9826
law 13340
subst 13201 9825 12790 13339 13341
subst 10899 13190 12792 13199 13342
subst 10899 12792 11577 13189 13343
subst 10899 11577 10906 12785 13344
subst 10899 10906 9827 11550 13345
mp 9828 10896 13346
mp 9823 2473 13347
intro 13348
gen 13349
mp 8767 8768 13350
intro 13351
dne 13352
mp 9792 2473 13353
intro 13354
gen 13355
mp 8767 8768 13356
intro 13357
dne 13358
mp 9760 2473 13359
intro 13360
gen 13361
mp 8767 8768 13362
intro 13363
dne 13364
intro 13365
intro 13366
intro 13367
gen 13368
gen 13369
gen 13370
gen 13371
gen 13372
mp 1724 9735 13373
intro 13374
mp 1211 2473 2473
intro 13376
intro 13377
mp 1213 2473 13378
intro 13379
dne 13380
spec 1106 112 2473
mp 1034 13382 2473
intro 13383
mp 1108 13381 13384
= 8836 112
= 8837 127
* 127 112
* 13388 534
= 13389 379
* 12661 705
= 13391 527
* 12452 794
= 13393 1
= 1 534
= 3302 1122
imp 13396 89
all 13397
imp 13398 89
+ 1127 794
= 17 13400
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
imp 13399 13405
imp 13406 89
imp 13407 89
imp 1118 13408
imp 13409 89
imp 13410 89
imp 748 13411
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
= 3438 3199
imp 13420 89
all 13421
imp 13422 89
+ 3204 894
= 17 13424
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 13423 13429
imp 13430 89
imp 13431 89
imp 3196 13432
imp 13433 89
imp 13434 89
imp 748 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
= 680 3199
imp 13444 89
all 13445
imp 13446 89
+ 3204 112
= 17 13448
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 13447 13453
imp 13454 89
imp 13455 89
imp 3196 13456
imp 13457 89
imp 13458 89
imp 748 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
= 534 1
imp 13467 13468
imp 13443 13469
= 680 3326
imp 13471 89
all 13472
imp 13473 89
+ 3331 112
= 17 13475
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
imp 13474 13480
imp 13481 89
imp 13482 89
imp 3323 13483
imp 13484 89
imp 13485 89
imp 748 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 104
imp 3622 13495
all 13496
spec 1441 894 2473
spec 13497 527 13498
spec 13470 17 13499
mp 13419 13500 2473
mp 1147 13501 2473
refl 527
law 13503
subst 13395 527 17 13502 13504
* 12091 794
= 13506 112
= 1 527
= 3178 1159
imp 13509 89
all 13510
imp 13511 89
+ 1164 705
= 17 13513
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 13512 13518
imp 13519 89
imp 13520 89
imp 1155 13521
imp 13522 89
imp 13523 89
imp 748 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
= 680 1122
imp 13533 89
all 13534
imp 13535 89
+ 1127 112
= 17 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
imp 13536 13542
imp 13543 89
imp 13544 89
imp 1118 13545
imp 13546 89
imp 13547 89
imp 748 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
= 527 1
imp 13556 13557
imp 13419 13558
imp 13467 104
imp 3511 13560
all 13561
spec 1441 794 2473
spec 13562 379 13563
spec 13559 5 13564
mp 13532 13565 2473
mp 1184 13566 2473
refl 379
law 13568
subst 13508 379 5 13567 13569
* 70 794
= 13571 112
= 1 379
= 1097 1513
imp 13574 89
all 13575
imp 13576 89
+ 1518 534
= 17 13578
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
imp 13577 13583
imp 13584 89
imp 13585 89
imp 1510 13586
imp 13587 89
imp 13588 89
imp 748 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
= 3178 1478
imp 13598 89
all 13599
imp 13600 89
+ 1483 705
= 17 13602
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 13601 13607
imp 13608 89
imp 13609 89
imp 1475 13610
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
= 379 1
imp 3437 13622
imp 13621 13623
= 680 1159
imp 13625 89
all 13626
imp 13627 89
+ 1164 112
= 17 13629
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 13628 13634
imp 13635 89
imp 13636 89
imp 1155 13637
imp 13638 89
imp 13639 89
imp 748 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 13648 104
imp 1184 13649
all 13650
spec 1441 534 2473
spec 13651 127 13652
spec 13624 1 13653
mp 13597 13654 2473
imp 526 772
all 13656
all 13657
* 298 5
s 13659
= 577 13660
imp 13661 89
all 13662
imp 13663 89
* 1 13660
+ 13665 127
= 17 13666
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 13664 13671
imp 13672 89
imp 13673 89
imp 13658 13674
imp 13675 89
imp 13676 89
imp 748 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
+ 794 534
= 1109 13686
+ 1 705
= 5846 13688
= 127 705
imp 13689 13690
= 13193 13
= 379 5
imp 13692 13693
all 13694
spec 46 112 2473
spec 13695 534 13696
spec 13691 794 13697
+ 894 127
= 13699 1
+ 894 705
= 1 13701
refl 13686
law 13703
subst 13702 13686 894 2473 13704
subst 13700 894 13686 13705 2473
mp 13687 13698 13706
subst 13685 112 534 13707 2473
mp 3300 13655 13708
refl 127
law 13710
subst 13573 127 1 13709 13711
subst 13572 1 127 13712 2473
subst 13507 5 379 13570 13713
subst 13394 17 527 13505 13714
intro 13715
mp 1186 2473 2473
intro 13717
intro 13718
mp 1188 2473 13719
intro 13720
dne 13721
mp 1186 13716 13722
intro 13723
mp 999 2473 2473
intro 13725
intro 13726
mp 1188 2473 13727
intro 13728
dne 13729
mp 999 13724 13730
intro 13731
mp 1189 2473 2473
intro 13733
intro 13734
mp 1191 2473 13735
intro 13736
dne 13737
mp 1189 13732 13738
intro 13739
mp 1184 2473 2473
intro 13741
intro 13742
mp 1191 2473 13743
intro 13744
dne 13745
mp 1184 13740 13746
intro 13747
mp 1192 2473 2473
intro 13749
intro 13750
mp 1194 2473 13751
intro 13752
dne 13753
mp 1192 13748 13754
intro 13755
mp 1147 2473 2473
intro 13757
intro 13758
mp 1194 2473 13759
intro 13760
dne 13761
mp 1147 13756 13762
intro 13763
mp 1195 2473 2473
intro 13765
intro 13766
mp 1197 2473 13767
intro 13768
dne 13769
mp 1195 13764 13770
intro 13771
mp 1110 2473 2473
intro 13773
intro 13774
mp 1197 2473 13775
intro 13776
dne 13777
mp 1110 13772 13778
intro 13779
mp 1198 13780 2473
mp 13392 2473 13781
intro 13782
gen 13783
mp 1200 2473 13784
intro 13785
dne 13786
mp 13390 2473 13787
intro 13788
gen 13789
mp 1203 2473 13790
intro 13791
dne 13792
mp 13387 2473 13793
intro 13794
gen 13795
mp 1206 2473 13796
intro 13797
dne 13798
mp 13386 2473 13799
intro 13800
gen 13801
mp 1209 13385 13802
intro 13803
dne 13804
intro 13805
intro 13806
intro 13807
intro 13808
intro 13809
gen 13810
gen 13811
gen 13812
gen 13813
gen 13814
gen 13815
gen 13816
mp 1454 13375 13817
intro 13818
= 577 9644
imp 13820 89
all 13821
imp 13822 89
+ 9649 127
= 17 13824
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 13823 13829
imp 13830 89
imp 13831 89
imp 9642 13832
imp 13833 89
imp 13834 89
imp 748 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 9669 104
imp 13843 13844
all 13845
all 13846
imp 1441 13847
all 13848
imp 1341 104
imp 1282 13850
all 13851
all 13852
ind 1441
spec 1343 5 2473
mp 1282 13855 2473
subst 2611 51 1 9630 13856
intro 13857
intro 13858
gen 13859
gen 13860
mp 13853 13854 13861
= 17 303
imp 13863 89
imp 999 13864
imp 13865 89
imp 13866 89
all 13867
= 169 903
imp 13869 89
all 13870
imp 13871 89
imp 13872 772
all 13873
all 13874
* 5387 5
s 13876
= 680 13877
imp 13878 89
all 13879
imp 13880 89
* 1 13877
+ 13882 112
= 17 13883
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 13881 13888
imp 13889 89
imp 13890 89
imp 13875 13891
imp 13892 89
imp 13893 89
imp 748 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
= 5 586
imp 13903 89
imp 2991 13904
imp 13905 89
imp 13906 89
all 13907
imp 13908 89
imp 13902 13909
spec 1412 17 2473
spec 13910 5 13911
mp 13843 13912 2473
= 17 586
imp 13914 89
imp 2991 13915
imp 13916 89
imp 13917 89
all 13918
= 577 13877
imp 13920 89
all 13921
imp 13922 89
+ 13882 127
= 17 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13923 13929
imp 13930 89
imp 13931 89
imp 13875 13932
imp 13933 89
imp 13934 89
imp 748 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
= 169 1043
imp 13944 89
all 13945
imp 13946 89
imp 13947 772
all 13948
all 13949
* 7163 5
s 13951
= 680 13952
imp 13953 89
all 13954
imp 13955 89
* 1 13952
+ 13957 112
= 17 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13956 13963
imp 13964 89
imp 13965 89
imp 13950 13966
imp 13967 89
imp 13968 89
imp 748 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
= 5 9824
imp 13978 89
imp 3955 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13977 13984
spec 1412 112 2473
spec 13985 5 13986
mp 13943 13987 2473
= 10916 1
mp 13914 2473 2473
intro 13990
intro 13991
mp 13916 2473 13992
intro 13993
dne 13994
subst 7501 17 586 13995 7503
= 10916 9824
imp 3955 2611
imp 930 13998
imp 3176 104
imp 1820 14000
all 14001
spec 14002 5 2473
spec 13999 1 14003
= 112 583
imp 14005 89
imp 965 14006
mp 965 2473 2473
intro 14008
intro 14009
mp 14007 2473 14010
intro 14011
dne 14012
mp 965 14004 14013
mp 2991 2473 2473
intro 14015
intro 14016
mp 13916 2473 14017
intro 14018
dne 14019
mp 2991 14014 14020
refl 583
law 14022
subst 13997 5 1 14021 14023
subst 13989 586 17 13996 14024
mp 14005 2473 2473
intro 14026
intro 14027
mp 14007 2473 14028
intro 14029
dne 14030
subst 8835 583 17 14025 14031
mp 7481 2473 14032
intro 14033
gen 14034
mp 13919 13988 14035
intro 14036
dne 14037
mp 37 2473 14038
intro 14039
gen 14040
mp 13868 13913 14041
intro 14042
dne 14043
intro 14044
intro 14045
gen 14046
gen 14047
intro 14048
gen 14049
mp 13849 13862 14050
mp 1442 13819 14051
intro 14052
imp 13868 89
= 112 586
imp 14055 89
imp 2991 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
s 10916
= 7 14062
imp 14063 89
all 14064
imp 14065 89
* 1 14062
+ 14067 5
= 112 14068
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 14066 14073
imp 14074 89
imp 14075 89
all 14076
= 379 333
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 322 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
all 14087
spec 350 5 2473
spec 14088 1 14089
spec 348 112 14090
= 127 9824
imp 14092 89
imp 3955 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
spec 14096 1 2473
= 127 741
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 739 14104
imp 14105 89
= 527 333
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 322 14111
imp 14112 89
= 527 764
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
imp 762 14118
imp 14119 89
imp 14113 14120
imp 969 14121
all 14122
all 14123
= 169 974
imp 14125 89
all 14126
imp 14127 89
+ 979 17
= 127 14129
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 14128 14134
imp 14135 89
imp 14136 89
imp 14124 14137
imp 14138 89
imp 14139 89
imp 14106 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
spec 2989 17 2473
s 10941
= 733 14147
imp 14148 89
all 14149
imp 14150 89
* 1 14147
+ 14152 51
= 112 14153
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 14151 14158
imp 14159 89
* 756 127
s 14161
= 755 14162
imp 14163 89
all 14164
imp 14165 89
* 1 14162
+ 14167 753
= 379 14168
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
imp 14166 14173
imp 14174 89
imp 818 14175
imp 1372 14176
all 14177
all 14178
imp 14179 14076
imp 14180 89
imp 14181 89
imp 14160 14182
imp 14183 89
spec 14143 5 2473
mp 14160 2473 2473
= 7 399
imp 14187 89
all 14188
imp 14189 89
* 1 399
+ 14191 5
= 527 14192
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 14190 14197
imp 14198 89
+ 13660 1
* 2180 379
s 14201
= 14200 14202
imp 14203 89
all 14204
imp 14205 89
* 1 14202
+ 14207 13659
= 527 14208
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
imp 14206 14213
imp 14214 89
imp 14199 14215
imp 7297 14216
= 755 4365
imp 14218 89
all 14219
imp 14220 89
+ 4370 753
= 534 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 14221 14227
imp 14228 89
imp 543 14229
imp 13947 14230
all 14231
spec 14232 5 2473
spec 14217 1 14233
= 3309 938
imp 14235 89
all 14236
imp 14237 89
= 3445 5
imp 14239 89
all 14240
imp 14241 89
= 680 5
imp 14243 89
all 14244
imp 14245 89
imp 14242 14246
imp 7265 14247
imp 108 4762
imp 2325 14249
all 14250
spec 125 6 2473
spec 14251 527 14252
spec 14248 844 14253
mp 1372 14254 2473
spec 102 527 2473
mp 14238 14255 14256
mp 9639 14234 14257
mp 818 14258 2473
intro 14259
intro 14260
gen 14261
gen 14262
mp 14179 2473 14263
mp 14075 14264 2473
intro 14265
mp 14181 14186 14266
intro 14267
mp 14184 14185 14268
intro 14269
mp 14145 14146 14270
intro 14271
mp 2991 2473 14272
+ 1377 1
* 1643 17
s 14275
= 14274 14276
imp 14277 89
all 14278
imp 14279 89
* 1 14276
+ 14281 1376
= 112 14282
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 14280 14287
imp 14288 89
= 577 14276
imp 14290 89
all 14291
imp 14292 89
+ 14281 127
= 112 14294
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
imp 14293 14299
imp 14300 89
* 5387 112
s 14302
= 902 14303
imp 14304 89
all 14305
imp 14306 89
* 1 14303
+ 14308 379
= 127 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14307 14314
imp 14315 89
= 7 14303
imp 14317 89
all 14318
imp 14319 89
+ 14308 5
= 127 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14320 14326
imp 14327 89
imp 14328 8835
imp 14316 14329
* 7163 127
s 14331
= 169 14332
imp 14333 89
all 14334
imp 14335 89
* 1 14332
+ 14337 17
= 379 14338
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 14336 14343
imp 14344 89
= 7 14332
imp 14346 89
all 14347
imp 14348 89
+ 14337 5
= 379 14350
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 14349 14355
imp 14356 89
imp 14357 104
imp 14345 14358
all 14359
= 169 399
imp 14361 89
all 14362
imp 14363 89
+ 14191 17
= 527 14365
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 14364 14370
imp 14371 89
imp 14199 104
imp 14372 14373
all 14374
all 14375
= 534 477
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 475 14381
imp 14382 89
= 534 632
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
imp 631 14388
imp 14389 89
imp 14390 104
imp 14383 14391
all 14392
all 14393
all 14394
spec 645 17 2473
spec 14395 5 14396
spec 14376 576 14397
spec 14360 112 14398
spec 14330 586 14399
mp 14301 14400 2473
= 902 578
imp 14402 89
all 14403
imp 14404 89
= 3026 844
imp 14406 89
all 14407
imp 14408 89
s 10919
= 7 14410
imp 14411 89
all 14412
imp 14413 89
* 1 14410
+ 14415 5
= 127 14416
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 14414 14421
imp 14422 89
+ 974 1
= 14424 14303
imp 14425 89
all 14426
imp 14427 89
+ 14308 973
= 127 14429
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
imp 14428 14434
imp 14435 89
imp 14423 14436
imp 14409 14437
imp 9639 14176
all 14439
spec 14440 127 2473
spec 14438 1 14441
spec 92 576 2473
mp 14405 14442 14443
mp 14075 14444 2473
mp 14289 14401 14445
mp 14055 14273 14446
intro 14447
mp 14058 14099 14448
intro 14449
mp 14098 2473 14450
intro 14451
gen 14452
mp 14077 14091 14453
intro 14454
dne 14455
intro 14456
mp 1356 2473 2473
intro 14458
intro 14459
mp 1358 2473 14460
intro 14461
dne 14462
mp 1356 14457 14463
intro 14464
mp 851 2473 2473
intro 14466
intro 14467
mp 1358 2473 14468
intro 14469
dne 14470
mp 851 14465 14471
intro 14472
mp 1359 2473 2473
intro 14474
intro 14475
mp 1361 2473 14476
intro 14477
dne 14478
mp 1359 14473 14479
intro 14480
mp 748 2473 2473
intro 14482
intro 14483
mp 1361 2473 14484
intro 14485
dne 14486
mp 748 14481 14487
intro 14488
mp 1362 14489 2473
mp 14061 2473 14490
intro 14491
gen 14492
mp 1364 2473 14493
intro 14494
dne 14495
mp 14054 2473 14496
intro 14497
gen 14498
mp 1367 2473 14499
intro 14500
dne 14501
intro 14502
gen 14503
gen 14504
mp 1413 14053 14505
intro 14506
= 5 51
= 17 51
= 577 14147
imp 14510 89
all 14511
imp 14512 89
+ 14152 127
= 112 14514
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
imp 14513 14519
imp 14520 89
= 7 14147
imp 14522 89
all 14523
imp 14524 89
+ 14152 5
= 112 14526
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
imp 14525 14531
imp 14532 89
imp 14533 7485
imp 14521 14534
s 10944
= 169 14536
imp 14537 89
all 14538
imp 14539 89
* 1 14536
+ 14541 17
= 127 14542
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
imp 14540 14547
imp 14548 89
= 7 14536
imp 14550 89
all 14551
imp 14552 89
+ 14541 5
= 127 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 14553 14559
imp 14560 89
imp 14561 104
imp 14549 14562
all 14563
= 527 477
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 475 14569
imp 14570 89
= 527 632
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 631 14576
imp 14577 89
imp 14578 104
imp 14571 14579
all 14580
all 14581
all 14582
spec 645 5 2473
spec 14583 1 14584
spec 643 0 14585
spec 14564 17 14586
spec 14535 51 14587
mp 1329 14588 2473
mp 748 14589 2473
intro 14590
mp 1329 2473 2473
intro 14592
intro 14593
mp 1331 2473 14594
intro 14595
dne 14596
mp 1329 14591 14597
intro 14598
mp 775 2473 2473
intro 14600
intro 14601
mp 1331 2473 14602
intro 14603
dne 14604
mp 775 14599 14605
intro 14606
mp 1332 2473 2473
intro 14608
intro 14609
mp 1334 2473 14610
intro 14611
dne 14612
mp 1332 14607 14613
intro 14614
mp 1334 2473 14484
intro 14616
dne 14617
mp 748 14615 14618
intro 14619
mp 1335 14620 2473
mp 14509 2473 14621
intro 14622
gen 14623
mp 1337 2473 14624
intro 14625
dne 14626
mp 14508 2473 14627
intro 14628
gen 14629
mp 1340 2473 14630
intro 14631
dne 14632
intro 14633
gen 14634
mp 1344 14507 14635
intro 14636
imp 204 89
spec 574 1 2473
spec 573 5 14639
mp 14638 14640 2473
mp 186 2473 14641
intro 14642
dne 14643
intro 14644
gen 14645
gen 14646
mp 1317 14637 14647
intro 14648
imp 752 1231
= 2 17
imp 14651 89
all 14652
imp 14653 89
= 1233 379
imp 930 1291
imp 14656 89
imp 14657 89
imp 14655 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14654 14672
imp 14673 89
imp 14650 14674
imp 14675 89
* 55 51
= 14677 1
+ 0 5
= 14679 5
= 4788 17
= 14677 5
= 680 0
imp 14683 89
all 14684
imp 14685 89
imp 14686 1231
= 1233 527
imp 1070 1291
imp 14689 89
imp 14690 89
imp 14688 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 4459 14705
imp 14706 89
imp 14687 14707
imp 14708 89
imp 14682 14709
imp 1402 14710
imp 787 14711
imp 1437 14712
imp 14681 14713
= 1233 112
= 577 0
imp 14716 89
all 14717
imp 14718 89
imp 14719 1231
= 2 127
imp 14721 89
all 14722
imp 14723 89
= 1233 534
imp 1796 1291
imp 14726 89
imp 14727 89
imp 14725 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 14724 14742
imp 14743 89
imp 14720 14744
imp 14745 89
imp 1284 14746
imp 999 14747
imp 1282 14748
imp 8553 14749
imp 14715 14750
all 14751
= 4550 127
= 902 0
imp 14754 89
all 14755
imp 14756 89
imp 14757 1231
= 2 379
imp 14759 89
all 14760
imp 14761 89
= 1233 705
imp 1503 1291
imp 14764 89
imp 14765 89
imp 14763 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14762 14780
imp 14781 89
imp 14758 14782
imp 14783 89
imp 1284 14784
imp 2991 14785
imp 1282 14786
imp 1258 14787
imp 14753 14788
all 14789
all 14790
= 3026 0
imp 14792 89
all 14793
imp 14794 89
imp 14795 1231
= 2 527
imp 14797 89
all 14798
imp 14799 89
= 1233 794
imp 3060 1291
imp 14802 89
imp 14803 89
imp 14801 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
imp 14800 14818
imp 14819 89
imp 14796 14820
imp 14821 89
imp 1284 14822
imp 999 14823
imp 1282 14824
imp 930 14825
imp 14655 14826
all 14827
all 14828
all 14829
= 1097 0
imp 14831 89
all 14832
imp 14833 89
imp 14834 1102
= 2 534
imp 14836 89
all 14837
imp 14838 89
= 1233 894
imp 1282 1190
imp 14841 89
imp 14842 89
imp 1147 14843
imp 14844 89
imp 14845 89
imp 14840 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 14839 14860
imp 14861 89
imp 14835 14862
imp 14863 89
imp 1096 14864
imp 999 14865
imp 1282 14866
imp 1070 14867
imp 14688 14868
all 14869
all 14870
all 14871
all 14872
spec 8733 0 8734
spec 14873 51 14874
spec 14830 5 14875
spec 14791 1 14876
spec 14752 51 14877
spec 14714 1 14878
spec 3 5 2473
mp 14680 14879 14880
mp 843 14881 2473
mp 787 14882 2473
mp 843 14883 2473
* 734 51
= 14885 1
= 14885 52
refl 14677
law 14888
subst 14887 55 1 12752 14889
subst 14886 52 1 8750 14890
mp 14678 14884 14891
mp 14676 2473 14892
intro 14893
gen 14894
mp 887 8482 14895
intro 14896
dne 14897
gen 14898
mp 1313 14649 14899
intro 14900
spec 181 527 2473
= 3309 5
imp 14903 89
all 14904
imp 14905 89
= 3178 5
imp 14907 89
all 14908
imp 14909 89
imp 14906 14910
imp 3900 14911
= 3302 17
imp 14913 89
all 14914
imp 14915 89
= 3302 5
imp 14917 89
all 14918
imp 14919 89
imp 108 14920
imp 14916 14921
all 14922
spec 125 844 2473
spec 14923 379 14924
spec 14912 527 14925
mp 1101 14926 2473
mp 1108 14927 13384
mp 8687 14902 14928
intro 14929
dne 14930
intro 14931
mp 1103 2473 14932
+ 705 527
= 14934 794
imp 3176 3095
imp 14936 89
imp 14937 89
imp 2153 14938
imp 14939 89
imp 14940 89
imp 3060 14941
imp 14942 89
imp 14943 89
imp 14935 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
spec 1208 112 2473
+ 534 379
= 14957 705
imp 11176 89
imp 3955 14959
imp 14960 89
imp 14961 89
imp 1538 14962
imp 14963 89
imp 14964 89
imp 3276 14965
imp 14966 89
imp 14967 89
imp 14958 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
spec 14953 17 2473
= 7074 534
imp 11168 89
imp 2991 14979
imp 14980 89
imp 14981 89
imp 1070 14982
imp 14983 89
imp 14984 89
imp 3152 14985
imp 14986 89
imp 14987 89
imp 14978 14988
imp 14989 89
imp 14990 89
all 14991
imp 14992 89
spec 14974 5 2473
spec 14991 1 2473
mp 1034 2473 2473
mp 1070 2473 2473
mp 1094 2473 2473
mp 1096 13725 2473
intro 14999
mp 1617 14998 15000
intro 15001
mp 1734 14997 15002
intro 15003
mp 1737 14996 15004
intro 15005
mp 1740 14995 15006
intro 15007
mp 14993 14994 15008
intro 15009
mp 14976 14977 15010
intro 15011
mp 14955 14956 15012
intro 15013
intro 15014
mp 1211 14933 15015
intro 15016
intro 15017
intro 15018
intro 15019
intro 15020
intro 15021
gen 15022
gen 15023
gen 15024
gen 15025
gen 15026
gen 15027
gen 15028
mp 1226 14901 15029
intro 15030
intro 6683
mp 891 2473 15032
spec 181 5 2473
imp 108 14246
imp 1731 15035
spec 14251 1 14252
spec 15036 5 15037
mp 186 15038 2473
mp 204 15039 2473
mp 8486 15034 15040
intro 15041
dne 15042
intro 15043
mp 1026 15033 15044
intro 15045
intro 15046
gen 15047
gen 15048
mp 1032 15031 15049
intro 15050
imp 1368 89
all 15052
imp 15053 89
imp 888 15054
all 15055
imp 1341 89
all 15057
imp 15058 89
ind 888
spec 15057 51 2473
mp 787 15061 2473
intro 15062
mp 15059 15060 15063
imp 9669 89
all 15065
imp 15066 89
spec 15065 58 2473
* 578 112
s 15069
+ 15070 1
= 15071 9644
imp 15072 89
all 15073
imp 15074 89
+ 9649 15069
= 17 15076
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 15075 15081
imp 15082 89
imp 15083 89
imp 9642 15084
imp 15085 89
imp 15086 89
imp 748 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 1402 15095
spec 884 5 2473
spec 15096 1 15097
mp 843 15098 2473
mp 882 15068 15099
intro 15100
mp 15067 2473 15101
intro 15102
gen 15103
mp 887 2473 15104
intro 15105
dne 15106
intro 15107
gen 15108
mp 15056 15064 15109
mp 889 15051 15110
intro 15111
* 578 127
s 15113
+ 15114 1
= 15115 9644
imp 15116 89
all 15117
imp 15118 89
+ 9649 15113
= 17 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15119 15125
imp 15126 89
imp 15127 89
imp 9642 15128
imp 15129 89
imp 15130 89
imp 748 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
* 844 379
s 15140
+ 15141 1
= 15142 13877
imp 15143 89
all 15144
imp 15145 89
+ 13882 15140
= 17 15147
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 15146 15152
imp 15153 89
imp 15154 89
imp 13875 15155
imp 15156 89
imp 15157 89
imp 748 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
= 7 396
imp 15167 89
all 15168
imp 15169 89
* 1 396
+ 15171 5
= 527 15172
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
imp 15170 15177
imp 15178 89
imp 15179 340
imp 13872 15180
all 15181
all 15182
imp 15183 89
imp 15154 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
all 15190
imp 543 340
imp 13947 15192
all 15193
all 15194
imp 15195 89
imp 13965 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
* 298 17
= 794 707
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
imp 704 15210
imp 15211 89
imp 15212 340
imp 698 15213
all 15214
all 15215
imp 15216 89
imp 694 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
all 15225
all 15226
spec 730 5 2473
spec 15227 1 15228
spec 728 298 15229
spec 15204 15205 15230
* 938 527
s 15232
+ 15233 1
= 15234 13952
imp 15235 89
all 15236
imp 15237 89
+ 13957 15232
= 17 15239
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
imp 15238 15244
imp 15245 89
imp 15246 89
imp 13950 15247
imp 15248 89
imp 15249 89
imp 748 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
* 903 534
s 15259
+ 15260 1
= 15261 2263
imp 15262 89
all 15263
imp 15264 89
+ 2268 15259
= 17 15266
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
imp 15265 15271
imp 15272 89
imp 15273 89
imp 2260 15274
imp 15275 89
imp 15276 89
imp 748 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
= 112 741
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
imp 739 15290
imp 15291 89
= 379 764
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
imp 762 15297
imp 15298 89
imp 14084 15299
imp 13947 15300
all 15301
all 15302
= 112 15239
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 15238 15308
imp 15309 89
imp 15310 89
imp 15303 15311
imp 15312 89
imp 15313 89
imp 15292 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
spec 15283 5 2473
spec 15317 1 2473
= 733 14536
imp 15322 89
all 15323
imp 15324 89
+ 14541 51
= 127 15326
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 15325 15331
imp 15332 89
= 231 844
imp 15334 89
all 15335
imp 15336 89
= 231 938
imp 15338 89
all 15339
imp 15340 89
= 7 2044
imp 15342 89
all 15343
imp 15344 89
+ 2049 5
= 379 15346
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 15345 15351
imp 15352 89
imp 15353 14533
imp 15341 15354
spec 15182 0 2473
spec 15355 51 15356
spec 235 379 2473
mp 15337 15357 15358
mp 15333 15359 2473
mp 748 2473 15360
= 5 534
imp 15362 89
* 756 379
s 15364
= 755 15365
imp 15366 89
all 15367
imp 15368 89
* 1 15365
+ 15370 753
= 527 15371
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
imp 15369 15376
imp 15377 89
= 7377 903
imp 15379 89
all 15380
imp 15381 89
= 6526 1043
imp 15383 89
all 15384
imp 15385 89
* 2180 527
s 15387
= 7 15388
imp 15389 89
all 15390
imp 15391 89
* 1 15388
+ 15393 5
= 534 15394
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
imp 15392 15399
imp 15400 89
* 2180 127
s 15402
= 7 15403
imp 15404 89
all 15405
imp 15406 89
* 1 15403
+ 15408 5
= 379 15409
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 15407 15414
imp 15415 89
imp 15401 15416
imp 15386 15417
imp 714 15179
imp 2257 15419
all 15420
spec 15421 6 2473
spec 15418 58 15422
= 6526 6
imp 15424 89
all 15425
imp 15426 89
imp 14246 15427
spec 175 6 2473
spec 15428 534 15429
mp 969 15430 2473
mp 15382 15423 15431
= 680 794
imp 15433 89
all 15434
imp 15435 89
* 298 527
s 15437
= 7 15438
imp 15439 89
all 15440
imp 15441 89
* 1 15438
+ 15443 5
= 534 15444
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
imp 15442 15449
imp 15450 89
= 14200 15388
imp 15452 89
all 15453
imp 15454 89
+ 15393 13659
= 534 15456
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
imp 15455 15461
imp 15462 89
imp 15451 15463
imp 15436 15464
* 756 534
s 15466
= 755 15467
imp 15468 89
all 15469
imp 15470 89
* 1 15467
+ 15472 753
= 705 15473
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 15471 15478
imp 15479 89
imp 714 15480
imp 898 15481
all 15482
spec 15483 5 2473
spec 15465 1 15484
mp 969 15485 2473
all 15421
imp 1917 804
all 15488
all 15489
= 680 1043
imp 15491 89
all 15492
imp 15493 89
imp 639 15451
imp 15494 15495
imp 15490 15496
* 168 794
s 15498
= 7 15499
imp 15500 89
all 15501
imp 15502 89
* 1 15499
+ 15504 5
= 894 15505
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
imp 15503 15510
imp 15511 89
imp 15512 714
imp 1583 15513
all 15514
all 15515
imp 15179 714
imp 2257 15517
imp 15516 15518
all 15519
* 168 894
s 15521
= 7 15522
imp 15523 89
all 15524
imp 15525 89
* 1 15522
+ 15527 5
= 1035 15528
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15526 15533
imp 15534 89
imp 15535 803
imp 526 15536
all 15537
all 15538
imp 543 803
imp 811 15540
imp 15539 15541
all 15542
all 15543
* 168 1035
s 15545
= 7 15546
imp 15547 89
all 15548
imp 15549 89
* 1 15546
+ 15551 5
= 1156 15552
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 15550 15557
imp 15558 89
= 894 536
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 533 15564
imp 15565 89
imp 15559 15566
imp 526 15567
all 15568
all 15569
= 705 658
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
imp 656 15575
imp 15576 89
imp 15577 15512
imp 811 15578
imp 15570 15579
all 15580
all 15581
all 15582
* 168 1156
s 15584
= 7 15585
imp 15586 89
all 15587
imp 15588 89
* 1 15585
+ 15590 5
= 1119 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 15589 15596
imp 15597 89
imp 15598 543
imp 526 15599
all 15600
all 15601
imp 818 15535
imp 811 15603
imp 15602 15604
all 15605
all 15606
all 15607
all 15608
= 1148 796
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 793 15614
imp 15615 89
imp 15616 543
imp 526 15617
all 15618
all 15619
= 1156 536
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 533 15625
imp 15626 89
imp 818 15627
imp 811 15628
imp 15620 15629
all 15630
all 15631
all 15632
all 15633
all 15634
spec 827 379 2473
spec 15635 127 15636
spec 15609 112 15637
spec 15583 17 15638
spec 15544 938 15639
spec 15520 5 15640
spec 15497 1 15641
mp 15487 15642 2473
mp 13872 15643 2473
mp 340 15644 2473
mp 15179 15486 15645
mp 15378 15432 15646
intro 15647
= 25 705
imp 15649 89
all 15650
imp 15651 89
imp 2611 89
imp 15653 14246
imp 121 15654
spec 210 5 2473
spec 15655 534 15656
= 680 6
imp 15658 89
all 15659
imp 15660 89
imp 15661 121
spec 267 5 2473
spec 15662 534 15663
mp 13872 15664 2473
mp 15652 15657 15665
mp 15363 15666 2473
mp 969 15648 15667
mp 771 2473 15668
intro 15669
* 6 17
s 15671
+ 15672 1
s 6
* 15674 127
s 15675
= 15673 15676
imp 15677 89
all 15678
imp 15679 89
* 1 15676
+ 15681 15671
= 379 15682
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
imp 15680 15687
imp 15688 89
subst 8054 5 534 2473 8307
+ 1045 1
* 1921 127
s 15692
= 15691 15693
imp 15694 89
all 15695
imp 15696 89
* 1 15693
+ 15698 1044
= 379 15699
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
imp 15697 15704
imp 15705 89
= 7 9830
imp 15707 89
all 15708
imp 15709 89
* 1 9830
+ 15711 5
= 127 15712
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
imp 15710 15717
imp 15718 89
= 1097 9830
imp 15720 89
all 15721
imp 15722 89
+ 15711 534
= 127 15724
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 15723 15729
imp 15730 89
= 3178 9857
imp 15732 89
all 15733
imp 15734 89
* 1 9857
+ 15736 705
= 379 15737
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 15735 15742
imp 15743 89
= 7 9857
imp 15745 89
all 15746
imp 15747 89
+ 15736 5
= 379 15749
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 15748 15754
imp 15755 89
imp 15756 13468
imp 15744 15757
= 169 9884
imp 15759 89
all 15760
imp 15761 89
* 1 9884
+ 15763 17
= 527 15764
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
imp 15762 15769
imp 15770 89
= 7 9884
imp 15772 89
all 15773
imp 15774 89
+ 15763 5
= 527 15776
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
imp 15775 15781
imp 15782 89
imp 15783 104
imp 15771 15784
all 15785
= 169 15438
imp 15787 89
all 15788
imp 15789 89
+ 15443 17
= 534 15791
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
imp 15790 15796
imp 15797 89
imp 15451 104
imp 15798 15799
all 15800
all 15801
= 705 477
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 475 15807
imp 15808 89
= 705 632
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
imp 631 15814
imp 15815 89
imp 15816 104
imp 15809 15817
all 15818
all 15819
all 15820
spec 645 112 2473
spec 15821 17 15822
spec 15802 534 15823
spec 15786 527 15824
spec 15758 1 15825
* 903 379
s 15827
= 1097 15828
imp 15829 89
all 15830
imp 15831 89
* 1 15828
+ 15833 534
= 527 15834
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 15832 15839
imp 15840 89
= 3178 903
imp 15842 89
all 15843
imp 15844 89
= 3302 1043
imp 15846 89
all 15847
imp 15848 89
* 1043 527
s 15850
= 7 15851
imp 15852 89
all 15853
imp 15854 89
* 1 15851
+ 15856 5
= 534 15857
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
imp 15855 15862
imp 15863 89
imp 15864 15756
imp 15849 15865
spec 15421 534 2473
spec 15866 527 15867
spec 92 938 2473
mp 15845 15868 15869
mp 15841 15870 2473
mp 15731 15826 15871
= 169 440
imp 15873 89
all 15874
imp 15875 89
* 1 440
+ 15877 17
= 379 15878
imp 15879 89
all 15880
imp 15881 89
imp 15882 89
imp 15876 15883
imp 15884 89
subst 15885 5 534 2473 2473
mp 15719 15872 15886
subst 15706 527 1 15887 2473
subst 15689 534 5 15690 15888
mp 771 2473 15889
intro 15890
mp 15363 15670 15891
intro 15892
dne 15893
intro 15894
intro 15895
gen 15896
gen 15897
mp 13875 2473 15898
mp 15154 15899 2473
intro 15900
mp 15157 15361 15901
intro 15902
mp 15160 15321 15903
intro 15904
mp 15319 15320 15905
intro 15906
intro 15907
mp 15183 2473 2473
intro 15909
intro 15910
mp 15185 2473 15911
intro 15912
dne 15913
mp 15183 15908 15914
intro 15915
mp 15154 2473 2473
intro 15917
intro 15918
mp 15185 2473 15919
intro 15920
dne 15921
mp 15154 15916 15922
intro 15923
mp 15186 15924 2473
mp 15285 2473 15925
intro 15926
gen 15927
mp 15188 2473 15928
intro 15929
dne 15930
mp 15258 2473 15931
intro 15932
gen 15933
mp 15191 15231 15934
intro 15935
dne 15936
intro 15937
mp 694 2473 2473
intro 15939
intro 15940
mp 833 2473 15941
intro 15942
dne 15943
mp 694 15938 15944
intro 15945
mp 831 2473 2473
intro 15947
intro 15948
mp 833 2473 15949
intro 15950
dne 15951
mp 831 15946 15952
intro 15953
mp 834 2473 2473
intro 15955
intro 15956
mp 836 2473 15957
intro 15958
dne 15959
mp 834 15954 15960
intro 15961
mp 836 2473 14484
intro 15963
dne 15964
mp 748 15962 15965
intro 15966
mp 837 15967 2473
mp 15166 2473 15968
intro 15969
gen 15970
mp 839 2473 15971
intro 15972
dne 15973
mp 15139 2473 15974
intro 15975
gen 15976
mp 842 2473 15977
intro 15978
dne 15979
intro 15980
gen 15981
gen 15982
mp 885 15112 15983
intro 15984
= 7 5474
imp 15986 89
all 15987
imp 15988 89
+ 5479 5
= 794 15990
imp 15991 89
all 15992
imp 15993 89
imp 15994 89
imp 15989 15995
imp 15996 89
* 576 527
s 15998
= 169 15999
imp 16000 89
all 16001
imp 16002 89
* 1 15999
+ 16004 17
= 534 16005
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
imp 16003 16010
imp 16011 89
= 7 15999
imp 16013 89
all 16014
imp 16015 89
+ 16004 5
= 534 16017
imp 16018 89
all 16019
imp 16020 89
imp 16021 89
imp 16016 16022
imp 16023 89
imp 16024 104
imp 16012 16025
* 578 534
s 16027
= 169 16028
imp 16029 89
all 16030
imp 16031 89
* 1 16028
+ 16033 17
= 705 16034
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
imp 16032 16039
imp 16040 89
= 7 16028
imp 16042 89
all 16043
imp 16044 89
+ 16033 5
= 705 16046
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
imp 16045 16051
imp 16052 89
imp 16053 104
imp 16041 16054
all 16055
spec 4724 17 4745
spec 16056 1 16057
spec 16026 5 16058
imp 15997 16024
imp 1577 16060
imp 698 15513
all 16062
spec 16063 17 2473
spec 16061 1 16064
mp 1911 16065 2473
mp 4843 16066 2473
mp 14199 16059 16067
mp 14372 16068 2473
subst 15997 1 5 16069 2473
mp 2076 2473 16070
intro 16071
gen 16072
mp 4845 4862 16073
intro 16074
dne 16075
intro 16076
intro 16077
intro 16078
gen 16079
gen 16080
gen 16081
gen 16082
gen 16083
gen 16084
gen 16085
mp 828 15985 16086
intro 16087
= 51 741
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
imp 739 16093
imp 16094 89
= 51 333
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 322 16100
imp 16101 89
= 51 764
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
imp 762 16107
imp 16108 89
imp 16102 16109
imp 752 16110
all 16111
all 16112
imp 16095 89
imp 16113 16114
imp 16115 89
imp 16116 89
imp 16095 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
spec 785 51 2473
* 51 51
s 16124
= 733 16125
imp 16126 89
all 16127
imp 16128 89
* 1 16125
+ 16130 51
= 51 16131
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
imp 16129 16136
imp 16137 89
* 168 51
s 16139
= 7 16140
imp 16141 89
all 16142
imp 16143 89
* 1 16140
+ 16145 5
= 51 16146
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
imp 16144 16151
imp 16152 89
* 756 51
s 16154
= 755 16155
imp 16156 89
all 16157
imp 16158 89
* 1 16155
+ 16160 753
= 51 16161
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 16159 16166
imp 16167 89
imp 16153 16168
imp 752 16169
all 16170
all 16171
imp 16138 89
imp 16172 16173
imp 16174 89
imp 16175 89
imp 16138 16176
imp 16177 89
spec 16120 51 2473
+ 732 0
= 16180 16125
spec 16127 0 2473
= 16180 1
+ 51 51
= 1 16125
= 16125 1
= 1 16184
= 16184 1
+ 51 0
s 16189
= 16190 193
refl 16190
law 16192
subst 16191 16189 51 8324 16193
addS 51 0
law 16195
subst 16188 16190 732 16194 16196
refl 16184
law 16198
subst 16187 16184 732 16197 16199
= 16125 193
spec 56 51 2473
refl 16125
law 16203
subst 16201 16124 51 16202 16204
subst 16186 732 16184 16200 16205
subst 16185 16125 16184 16206 16204
+ 16184 0
add0 16184
law 16209
+ 1 0
= 16180 16211
refl 16180
law 16213
subst 16212 732 16184 16200 16214
subst 16183 16208 16184 16210 16215
subst 16183 16184 16125 16207 16216
mp 16181 16182 16217
intro 16218
mp 16129 2473 16219
* 0 16125
+ 16221 51
= 51 16222
spec 16133 0 2473
= 1 16222
= 16222 1
+ 0 51
spec 3 51 2473
+ 1 51
= 16222 16229
= 16221 1
* 0 16184
spec 49 16184 2473
= 16221 48
refl 16221
law 16235
subst 16234 16125 16184 16206 16236
subst 16231 16232 0 16233 16237
refl 16222
law 16239
subst 16230 16221 0 16238 16240
subst 16226 16227 51 16228 16241
subst 16225 16222 51 16242 16240
mp 16223 16224 16243
intro 16244
mp 16135 16220 16245
intro 16246
mp 16138 2473 16247
imp 97 14246
imp 14686 16249
spec 14251 0 14252
spec 16250 5 16251
mp 752 16252 2473
spec 97 5 2473
mp 14654 16253 16254
mp 8486 15034 16255
intro 16256
dne 16257
intro 16258
intro 16259
gen 16260
gen 16261
mp 16172 2473 16262
mp 16138 16263 16247
intro 16264
mp 16175 16248 16265
intro 16266
mp 16178 16179 16267
intro 16268
mp 16122 16123 16269
intro 16270
mp 787 16088 16271
intro 16272
imp 378 283
imp 244 16274
all 16275
+ 379 17
+ 16277 1
= 16278 5
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
imp 16276 16283
imp 16284 89
imp 16285 89
imp 244 16286
imp 16287 89
imp 16288 89
all 16289
+ 1771 1
= 16291 5
imp 16292 89
all 16293
imp 16294 89
imp 16295 89
imp 286 16296
imp 16297 89
imp 16298 89
imp 244 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
spec 296 113 2473
spec 16304 5 16305
imp 803 340
imp 1372 16307
all 16308
all 16309
imp 16310 89
imp 1425 16311
imp 16312 89
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 714 665
imp 698 16320
all 16321
all 16322
imp 16323 89
all 16324
imp 7495 283
imp 244 16326
all 16327
imp 803 665
imp 1372 16329
all 16330
all 16331
imp 16332 89
all 16333
imp 16334 89
imp 6481 16335
imp 16328 16336
imp 244 16337
imp 15512 665
imp 526 16339
all 16340
all 16341
imp 16342 89
all 16343
imp 16344 89
imp 14906 16345
imp 286 16346
imp 244 16347
all 16348
= 1035 536
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
imp 533 16354
imp 16355 89
imp 16356 665
imp 526 16357
all 16358
all 16359
imp 16360 89
all 16361
imp 16362 89
imp 14242 16363
imp 286 16364
imp 244 16365
all 16366
all 16367
spec 678 127 2473
spec 16368 112 16369
spec 16349 17 16370
spec 16338 1 16371
mp 244 16372 2473
mp 16276 16373 2473
= 2085 16277
imp 16375 89
all 16376
imp 16377 89
= 1104 1771
imp 16379 89
all 16380
imp 16381 89
imp 16295 6481
imp 16382 16383
= 3309 17
imp 16385 89
all 16386
imp 16387 89
imp 108 14906
imp 16388 16389
all 16390
spec 125 127 2473
spec 16391 11076 16392
spec 16384 1 16393
= 11076 11076
spec 16376 5 2473
refl 11076
law 16397
mp 16395 16396 16398
intro 16399
mp 16378 16394 16400
mp 16282 16401 2473
mp 6471 16374 16402
imp 15512 340
imp 969 16404
all 16405
all 16406
imp 16407 89
imp 8541 16408
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
= 577 15070
imp 16417 89
all 16418
imp 16419 89
* 1 15070
+ 16421 127
= 5 16422
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
imp 16420 16427
imp 16428 89
= 127 15172
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 15170 16434
imp 16435 89
= 112 15172
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 15170 16441
imp 16442 89
imp 16436 16443
imp 1372 16444
all 16445
all 16446
imp 16447 89
imp 16429 16448
imp 16449 89
imp 16450 89
all 16451
imp 7495 431
imp 244 16453
all 16454
= 8 527
imp 16456 89
all 16457
imp 16458 89
imp 16459 512
imp 244 16460
all 16461
* 844 127
s 16463
= 169 16464
imp 16465 89
all 16466
imp 16467 89
* 1 16464
+ 16469 17
= 5 16470
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
imp 16468 16475
imp 16476 89
= 379 536
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
imp 533 16482
imp 16483 89
imp 16484 550
imp 969 16485
all 16486
all 16487
imp 16488 89
imp 16477 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
imp 279 16494
imp 16462 16495
imp 508 16496
imp 279 383
imp 244 16498
all 16499
= 5 14365
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
imp 14364 16505
imp 16506 89
= 527 707
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
imp 704 16512
imp 16513 89
= 112 707
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
imp 704 16519
imp 16520 89
imp 16514 16521
imp 526 16522
all 16523
all 16524
imp 16525 89
imp 16507 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 378 16531
imp 16500 16532
imp 374 16533
all 16534
spec 566 1 2473
spec 565 5 16536
spec 16535 112 16537
spec 16497 17 16538
mp 240 16539 2473
mp 16455 16540 2473
= 16291 17
imp 16542 89
all 16543
imp 16544 89
= 113 1771
imp 16546 89
all 16547
imp 16548 89
= 128 7655
imp 16550 89
all 16551
imp 16552 89
+ 7655 1
= 16554 5
imp 16555 89
all 16556
imp 16557 89
imp 16558 650
imp 16553 16559
= 2085 17
imp 16561 89
all 16562
imp 16563 89
imp 108 6471
imp 16564 16565
all 16566
spec 125 17 2473
spec 16567 16277 16568
spec 16560 5 16569
+ 17 379
= 16571 16277
spec 16547 379 2473
+ 1 112
= 113 16574
spec 15 17 2473
spec 16575 379 16576
mp 16572 16573 16577
intro 16578
mp 16549 16570 16579
mp 16545 16580 2473
mp 117 16541 16581
= 3026 940
imp 16583 89
all 16584
imp 16585 89
+ 945 527
= 17 16587
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
imp 16586 16592
imp 16593 89
imp 15535 340
imp 934 16595
all 16596
all 16597
imp 16598 89
imp 16594 16599
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
spec 16605 1 2473
imp 803 16443
imp 1372 16609
all 16610
all 16611
imp 16612 89
imp 16429 16613
imp 16614 89
spec 16411 17 2473
mp 16429 2473 2473
= 379 15444
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
imp 15442 16622
imp 16623 89
= 127 15444
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
imp 15442 16629
imp 16630 89
imp 16624 16631
imp 7265 16632
= 379 707
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
imp 704 16638
imp 16639 89
imp 16514 16640
imp 934 16641
all 16642
spec 16643 5 2473
spec 16633 1 16644
mp 1372 16645 2473
* 298 794
s 16647
= 7 16648
imp 16649 89
all 16650
imp 16651 89
* 1 16648
+ 16653 5
= 894 16654
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
imp 16652 16659
imp 16660 89
imp 16661 16624
imp 7265 16662
imp 15535 16514
imp 934 16664
all 16665
spec 16666 5 2473
spec 16663 1 16667
mp 1372 16668 2473
mp 803 16669 2473
mp 16436 16646 16670
intro 16671
intro 16672
gen 16673
gen 16674
mp 16612 16617 16675
intro 16676
mp 16615 16616 16677
intro 16678
mp 16413 16608 16679
intro 16680
intro 16681
mp 16447 2473 2473
intro 16683
intro 16684
mp 16449 2473 16685
intro 16686
dne 16687
mp 16447 16682 16688
intro 16689
intro 16617
intro 16691
mp 16449 2473 16692
intro 16693
dne 16694
mp 16429 16690 16695
intro 16696
mp 16450 16697 2473
mp 16607 2473 16698
intro 16699
gen 16700
mp 16452 16582 16701
intro 16702
dne 16703
mp 16416 2473 16704
intro 16705
gen 16706
mp 16325 16403 16707
intro 16708
dne 16709
intro 16710
mp 16282 2473 2473
intro 16712
intro 16713
mp 16284 2473 16714
intro 16715
dne 16716
mp 16282 16711 16717
intro 16718
mp 16276 2473 2473
intro 16720
intro 16721
mp 16284 2473 16722
intro 16723
dne 16724
mp 16276 16719 16725
intro 16726
mp 16285 2473 2473
intro 16728
intro 16729
mp 16287 2473 16730
intro 16731
dne 16732
mp 16285 16727 16733
intro 16734
mp 244 2473 2473
intro 16736
intro 16737
mp 16287 2473 16738
intro 16739
dne 16740
mp 244 16735 16741
intro 16742
mp 16288 16743 2473
mp 16319 2473 16744
intro 16745
gen 16746
mp 16290 16306 16747
intro 16748
dne 16749
gen 16750
gen 16751
gen 16752
gen 16753
mp 731 16273 16754
intro 16755
= 169 127
imp 16757 89
all 16758
imp 16759 89
imp 714 16443
imp 16760 16761
all 16762
all 16763
imp 16764 89
all 16765
imp 16766 89
imp 279 16767
all 16768
spec 16768 5 2473
spec 92 5 2473
mp 8491 16770 16771
intro 16772
= 169 576
imp 16774 89
all 16775
imp 16776 89
imp 16777 16761
all 16778
all 16779
imp 16780 89
all 16781
imp 16782 89
imp 438 16783
imp 16768 16784
all 16785
imp 752 666
all 16787
all 16788
imp 16789 89
all 16790
imp 16791 89
imp 14654 16792
ind 16768
= 0 333
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
imp 322 16799
imp 16800 89
imp 15179 16801
imp 752 16802
all 16803
all 16804
spec 16790 0 2473
mp 16805 16806 16262
intro 16807
intro 16808
mp 16793 16794 16809
mp 279 2473 2473
= 169 578
imp 16812 89
all 16813
imp 16814 89
imp 803 550
imp 16815 16816
all 16817
all 16818
imp 16819 89
all 16820
imp 16821 89
imp 15451 89
all 16823
imp 714 89
all 16825
imp 16826 89
= 794 333
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 322 16832
imp 16833 89
imp 16834 89
all 16835
imp 16836 89
all 16837
spec 350 379 2473
spec 16838 127 16839
spec 16827 5 16840
imp 15512 16521
imp 848 16842
all 16843
all 16844
imp 16845 89
all 16846
imp 16847 89
= 169 4304
imp 16849 89
all 16850
imp 16851 89
+ 4309 17
= 5 16853
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
imp 16852 16858
imp 16859 89
imp 16640 16521
imp 698 16861
all 16862
all 16863
imp 16864 89
imp 16860 16865
imp 16866 89
imp 16867 89
all 16868
= 231 379
imp 16870 89
all 16871
imp 16872 89
= 59 527
imp 16874 89
all 16875
imp 16876 89
imp 7495 16877
imp 244 16878
all 16879
* 578 527
s 16881
= 169 16882
imp 16883 89
all 16884
imp 16885 89
* 1 16882
+ 16887 17
= 5 16888
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
imp 16886 16893
imp 16894 89
= 527 796
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 793 16900
imp 16901 89
= 112 796
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
imp 793 16907
imp 16908 89
imp 16902 16909
imp 1372 16910
all 16911
all 16912
imp 16913 89
imp 16895 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
imp 7495 16919
imp 16880 16920
imp 16873 16921
= 231 527
imp 16923 89
all 16924
imp 16925 89
= 59 534
imp 16927 89
all 16928
imp 16929 89
imp 279 16930
imp 244 16931
all 16932
= 5 2069
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
imp 2067 16938
imp 16939 89
= 534 15505
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
imp 15503 16945
imp 16946 89
= 112 15505
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
imp 15503 16952
imp 16953 89
imp 16947 16954
imp 526 16955
all 16956
all 16957
imp 16958 89
imp 16940 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16459 16964
imp 16933 16965
imp 16926 16966
all 16967
= 705 536
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 533 16973
imp 16974 89
imp 16975 550
imp 526 16976
all 16977
all 16978
imp 16979 89
imp 522 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 279 16985
imp 515 16986
imp 508 16987
all 16988
all 16989
spec 566 5 2473
spec 16990 112 16991
spec 16968 17 16992
spec 16922 1 16993
mp 374 16994 2473
= 8 534
imp 16996 89
all 16997
imp 16998 89
imp 16999 16877
imp 244 17000
spec 17001 1 2473
mp 244 17002 2473
imp 6471 108
imp 6774 17004
spec 125 1 2473
spec 124 112 17006
spec 17005 379 17007
mp 378 17008 2473
mp 3035 17009 2473
mp 16459 17003 17010
intro 17011
intro 17012
gen 17013
mp 386 16995 17014
= 3309 127
imp 17016 89
all 17017
imp 17018 89
imp 14242 108
imp 15652 17020
spec 124 527 17006
spec 17021 112 17022
* 576 534
s 17024
= 7 17025
imp 17026 89
all 17027
imp 17028 89
* 1 17025
+ 17030 5
= 705 17031
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
imp 17029 17036
imp 17037 89
= 8 705
imp 17039 89
all 17040
imp 17041 89
imp 17038 17042
= 8 794
imp 17044 89
all 17045
imp 17046 89
imp 803 17047
all 17048
= 8 894
imp 17050 89
all 17051
imp 17052 89
imp 4855 17053
all 17054
all 17055
spec 571 527 2473
spec 17056 379 17057
spec 17049 17 17058
spec 17043 1 17059
mp 15451 17060 2473
mp 16999 17023 17061
mp 17019 17062 2473
mp 378 17015 17063
imp 15535 16909
imp 9639 17065
all 17066
all 17067
imp 17068 89
all 17069
imp 17070 89
spec 17069 1 2473
= 5 379
imp 17073 89
= 680 534
imp 17075 89
all 17076
imp 17077 89
= 527 4713
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
imp 4712 17083
imp 17084 89
= 127 4713
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
imp 4712 17090
imp 17091 89
imp 17085 17092
imp 17078 17093
= 379 15505
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
imp 15503 17099
imp 17100 89
imp 16947 17101
imp 969 17102
all 17103
spec 17104 5 2473
spec 17094 1 17105
mp 698 17106 2473
* 298 894
s 17108
= 7 17109
imp 17110 89
all 17111
imp 17112 89
* 1 17109
+ 17114 5
= 1035 17115
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
imp 17113 17120
imp 17121 89
imp 17122 17085
imp 17078 17123
imp 15559 16947
imp 969 17125
all 17126
spec 17127 5 2473
spec 17124 1 17128
mp 698 17129 2473
mp 15512 17130 2473
mp 16640 17107 17131
intro 17132
spec 15655 379 15656
spec 15662 379 15663
mp 848 17135 2473
mp 6876 17134 17136
mp 17074 17137 2473
mp 698 17133 17138
mp 16521 2473 17139
intro 17140
* 6 705
s 17142
= 169 17143
imp 17144 89
all 17145
imp 17146 89
* 1 17143
+ 17148 17
= 127 17149
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
imp 17147 17154
imp 17155 89
subst 8054 5 379 2473 8307
* 844 794
s 17158
= 7 17159
imp 17160 89
all 17161
imp 17162 89
* 1 17159
+ 17164 5
= 894 17165
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
imp 17163 17170
imp 17171 89
* 938 705
s 17173
= 7 17174
imp 17175 89
all 17176
imp 17177 89
* 1 17174
+ 17179 5
= 127 17180
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 17178 17185
imp 17186 89
= 577 17159
imp 17188 89
all 17189
imp 17190 89
+ 17164 127
= 894 17192
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 17191 17197
imp 17198 89
* 938 894
s 17200
= 902 17201
imp 17202 89
all 17203
imp 17204 89
* 1 17201
+ 17206 379
= 1035 17207
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
imp 17205 17212
imp 17213 89
= 7 17201
imp 17215 89
all 17216
imp 17217 89
+ 17206 5
= 1035 17219
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
imp 17218 17224
imp 17225 89
imp 17226 8835
imp 17214 17227
* 903 1035
s 17229
= 169 17230
imp 17231 89
all 17232
imp 17233 89
* 1 17230
+ 17235 17
= 1156 17236
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
imp 17234 17241
imp 17242 89
= 7 17230
imp 17244 89
all 17245
imp 17246 89
+ 17235 5
= 1156 17248
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
imp 17247 17253
imp 17254 89
imp 17255 104
imp 17243 17256
all 17257
* 298 1156
s 17259
= 169 17260
imp 17261 89
all 17262
imp 17263 89
* 1 17260
+ 17265 17
= 1119 17266
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
imp 17264 17271
imp 17272 89
= 7 17260
imp 17274 89
all 17275
imp 17276 89
+ 17265 5
= 1119 17278
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
imp 17277 17283
imp 17284 89
imp 17285 104
imp 17273 17286
all 17287
all 17288
= 1148 477
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
imp 475 17294
imp 17295 89
= 1148 632
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 631 17301
imp 17302 89
imp 17303 104
imp 17296 17304
all 17305
all 17306
all 17307
spec 645 794 2473
spec 17308 705 17309
spec 17289 379 17310
spec 17258 112 17311
spec 17228 1 17312
mp 17199 17313 2473
mp 17172 17314 2473
subst 17187 112 1 17315 2473
intro 17316
* 6 894
s 17318
= 169 17319
imp 17320 89
all 17321
imp 17322 89
* 1 17319
+ 17324 17
= 1035 17325
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 17323 17330
imp 17331 89
subst 13508 379 5 17157 13569
subst 17332 5 379 17333 2473
mp 17172 17317 17334
subst 17156 379 5 17157 17335
mp 16521 2473 17336
intro 17337
mp 17074 17141 17338
intro 17339
dne 17340
intro 17341
intro 17342
gen 17343
gen 17344
mp 16845 17072 17345
intro 17346
intro 17347
mp 16864 2473 2473
intro 17349
intro 17350
mp 16866 2473 17351
intro 17352
dne 17353
mp 16864 17348 17354
intro 17355
mp 16860 2473 2473
intro 17357
intro 17358
mp 16866 2473 17359
intro 17360
dne 17361
mp 16860 17356 17362
intro 17363
mp 16867 17364 2473
mp 17071 2473 17365
intro 17366
gen 17367
mp 16869 17064 17368
intro 17369
dne 17370
mp 16848 2473 17371
intro 17372
gen 17373
mp 16824 16841 17374
intro 17375
dne 17376
mp 16822 2473 17377
intro 17378
gen 17379
mp 16766 16811 17380
intro 17381
dne 17382
intro 17383
= 25 168
imp 17385 89
all 17386
imp 17387 89
imp 186 108
imp 17388 17389
spec 124 193 17006
spec 17390 17 17391
spec 102 1 2473
mp 102 17392 17393
mp 438 17394 2473
mp 279 17384 17395
intro 17396
intro 17397
gen 17398
mp 16786 16810 17399
mp 16769 16773 17400
intro 17401
intro 17402
intro 17403
gen 17404
gen 17405
gen 17406
gen 17407
mp 679 16756 17408
intro 17409
+ 485 5
= 17411 379
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
imp 631 17416
imp 17417 89
+ 485 17
= 17419 379
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
imp 475 17424
imp 17425 89
= 680 4304
imp 17427 89
all 17428
imp 17429 89
* 4304 1
+ 17431 112
= 17432 527
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 17430 17437
imp 17438 89
+ 17431 5
= 17440 527
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
imp 4308 17445
imp 17446 89
imp 17447 2611
imp 17439 17448
* 16882 1
+ 17450 17
= 17451 534
imp 17452 89
all 17453
imp 17454 89
imp 17455 89
imp 16886 17456
imp 17457 89
= 7 16882
imp 17459 89
all 17460
imp 17461 89
+ 17450 5
= 17463 534
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
imp 17462 17468
imp 17469 89
imp 17470 104
imp 17458 17471
all 17472
= 602 705
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
imp 601 17478
imp 17479 89
= 304 705
imp 17481 89
all 17482
imp 17483 89
imp 17484 89
imp 302 17485
imp 17486 89
imp 17487 104
imp 17480 17488
all 17489
all 17490
spec 621 127 2473
spec 17491 317 17492
spec 17473 5 17493
spec 17449 1 17494
imp 4317 17447
* 529 1
+ 17497 5
= 17498 534
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
imp 533 17503
imp 17504 89
imp 543 17505
all 17506
= 705 333
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
imp 322 17512
imp 17513 89
= 324 705
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
imp 322 17519
imp 17520 89
imp 17514 17521
all 17522
all 17523
spec 626 127 2473
spec 17524 112 17525
spec 17507 17 17526
spec 17496 5 17527
mp 484 17528 2473
mp 17426 17495 17529
spec 17496 1 17527
mp 639 17531 2473
mp 17418 17530 17532
intro 17533
intro 17534
gen 17535
gen 17536
gen 17537
gen 17538
gen 17539
mp 646 17410 17540
intro 17541
mp 322 2473 2473
intro 17543
intro 17544
mp 339 2473 17545
intro 17546
dne 17547
mp 322 2473 17548
mp 337 2473 2473
intro 17550
intro 17551
mp 339 2473 17552
intro 17553
dne 17554
spec 17421 1 2473
* 443 5
+ 17557 17
= 17558 1
subst 13573 127 333 2473 13711
= 17558 42
= 485 476
spec 66 318 2473
spec 17562 1 17563
refl 324
law 17565
subst 17561 323 332 17564 17566
subst 17559 333 127 17560 17567
mp 325 17556 17568
intro 17569
mp 17423 2473 17570
intro 17571
gen 17572
mp 336 17555 17573
intro 17574
dne 17575
mp 328 17549 17576
intro 17577
intro 17578
gen 17579
gen 17580
gen 17581
gen 17582
mp 627 17542 17583
intro 17584
imp 588 89
all 17586
+ 583 17
= 584 17588
= 5846 16574
imp 17590 8769
spec 13695 17 13696
spec 17591 583 17592
+ 10916 127
= 17594 1
+ 9824 112
+ 10916 112
= 17596 17597
imp 279 2611
imp 121 17599
spec 214 5 2473
spec 17600 1 17601
= 680 578
imp 17603 89
all 17604
imp 17605 89
+ 1376 112
= 17607 527
+ 9824 127
= 17609 527
imp 17610 204
imp 17608 17611
imp 7072 17612
+ 973 127
= 17614 534
+ 11297 379
= 17616 534
imp 17617 204
imp 17615 17618
imp 7173 17619
all 17620
= 3026 903
imp 17622 89
all 17623
imp 17624 89
+ 939 379
= 17626 705
+ 11159 17
= 17628 705
imp 17629 204
imp 17627 17630
imp 17625 17631
all 17632
all 17633
+ 904 112
= 17635 794
* 903 1
+ 17637 17
= 17638 794
imp 17639 204
imp 17636 17640
imp 7951 17641
all 17642
all 17643
all 17644
= 584 894
= 587 894
imp 17647 204
imp 17646 17648
imp 582 17649
all 17650
all 17651
all 17652
all 17653
spec 596 379 2473
spec 17654 127 17655
spec 17645 17 17656
spec 17634 112 17657
spec 17621 1 17658
spec 17613 5 17659
mp 17606 17660 2473
mp 588 17661 2473
mp 585 17662 2473
mp 108 17602 17663
= 17594 527
= 17596 527
imp 17666 279
imp 17665 17667
imp 7653 17668
+ 973 379
= 17670 534
+ 11297 127
= 17672 534
imp 17673 204
imp 17671 17674
imp 7758 17675
all 17676
+ 939 527
= 17678 705
imp 17679 17630
imp 7851 17680
all 17681
all 17682
spec 17645 112 17656
spec 17683 17 17684
spec 17677 5 17685
spec 17669 1 17686
mp 582 17687 2473
mp 585 17688 2473
mp 588 17689 2473
mp 204 17664 17690
subst 8054 5 1 17691 8307
subst 4622 1 5 17692 4752
refl 17588
law 17694
subst 17598 5 1 17693 17695
= 1 17607
refl 587
law 17698
subst 17697 587 379 2473 17699
subst 13557 587 17588 17696 17700
subst 17595 379 17588 17701 2473
mp 17589 17593 17702
mp 7481 2473 17703
intro 17704
gen 17705
mp 17587 2473 17706
intro 17707
dne 17708
mp 37 2473 17709
intro 17710
gen 17711
mp 605 2473 17712
intro 17713
dne 17714
intro 17715
mp 613 2473 2473
intro 17717
intro 17718
mp 615 2473 17719
intro 17720
dne 17721
mp 613 17716 17722
intro 17723
mp 302 2473 2473
intro 17725
intro 17726
mp 615 2473 17727
intro 17728
dne 17729
mp 302 17724 17730
intro 17731
mp 616 17732 2473
intro 17733
mp 606 2473 2473
intro 17735
intro 17736
mp 608 2473 17737
intro 17738
dne 17739
mp 606 17734 17740
intro 17741
mp 601 2473 2473
intro 17743
intro 17744
mp 608 2473 17745
intro 17746
dne 17747
mp 601 17742 17748
intro 17749
mp 609 17750 2473
intro 17751
intro 17752
gen 17753
gen 17754
gen 17755
gen 17756
mp 622 17585 17757
intro 17758
s 17594
+ 17760 1
= 17761 17594
imp 17762 89
all 17763
imp 17764 89
spec 181 584 2473
+ 17607 1
= 17767 17594
imp 17768 89
all 17769
imp 17770 89
= 17761 17607
imp 17772 89
all 17773
imp 17774 89
+ 10919 379
s 17776
+ 17777 1
+ 10915 127
= 17778 17779
imp 17780 89
all 17781
imp 17782 89
+ 17779 1
= 17784 5
imp 17785 89
all 17786
imp 17787 89
= 17778 5
imp 17789 89
all 17790
imp 17791 89
imp 17788 17792
imp 17783 17793
* 938 127
+ 17795 527
s 17796
+ 17797 1
= 17798 17
imp 17799 89
all 17800
imp 17801 89
= 17798 5
imp 17803 89
all 17804
imp 17805 89
imp 108 17806
imp 17802 17807
all 17808
s 584
spec 125 17810 2473
spec 17809 587 17811
spec 17794 584 17812
+ 10916 578
+ 17814 1
= 17815 17607
imp 17816 89
all 17817
imp 17818 89
= 17761 17814
imp 17820 89
all 17821
imp 17822 89
+ 10919 844
= 17778 17824
imp 17825 89
all 17826
imp 17827 89
+ 17824 1
= 17829 5
imp 17830 89
all 17831
imp 17832 89
imp 17833 17792
imp 17828 17834
+ 583 576
spec 17809 17836 17811
spec 17835 587 17837
+ 10916 576
+ 17839 1
= 17840 17814
imp 17841 89
all 17842
imp 17843 89
= 17761 17839
imp 17845 89
all 17846
imp 17847 89
+ 10919 578
= 17778 17849
imp 17850 89
all 17851
imp 17852 89
+ 17849 1
= 17854 5
imp 17855 89
all 17856
imp 17857 89
imp 17858 17792
imp 17853 17859
+ 583 298
spec 17809 17861 17811
spec 17860 17836 17862
= 17810 17861
= 17760 1
imp 17865 17792
spec 110 17810 2473
spec 17866 17861 17867
= 1 17839
addS 583 112
law 17870
refl 17861
law 17872
subst 17869 17861 17810 17871 17873
mp 17864 17868 17874
mp 17848 17863 17875
+ 10916 1
= 17877 10916
imp 17878 89
all 17879
imp 17880 89
+ 10919 1
= 17882 10919
imp 17883 89
all 17884
imp 17885 89
+ 10919 5
= 17854 17887
imp 17888 89
all 17889
imp 17890 89
imp 6467 17891
imp 17886 17892
+ 17795 1
= 17894 17795
imp 17895 89
all 17896
imp 17897 89
+ 17795 17
+ 17899 1
+ 17795 5
= 17900 17901
imp 17902 89
all 17903
imp 17904 89
imp 108 17905
imp 17898 17906
all 17907
+ 15827 1
= 17909 112
imp 17910 89
all 17911
imp 17912 89
+ 15827 17
+ 17914 1
= 17915 135
imp 17916 89
all 17917
imp 17918 89
imp 108 17919
imp 17913 17920
all 17921
all 17922
spec 144 583 2473
spec 17923 583 17924
spec 17908 298 17925
spec 17893 576 17926
spec 92 583 2473
mp 17881 17927 17928
mp 582 17929 2473
mp 17844 17876 17930
mp 17823 17838 17931
+ 1376 1
= 17933 17607
imp 17934 89
all 17935
imp 17936 89
= 17815 1376
imp 17938 89
all 17939
imp 17940 89
= 17829 10915
imp 17942 89
all 17943
imp 17944 89
+ 10915 1
= 17946 5
imp 17947 89
all 17948
imp 17949 89
imp 17950 17833
imp 17945 17951
+ 17795 938
+ 17953 1
= 17954 17
imp 17955 89
all 17956
imp 17957 89
= 17954 5
imp 17959 89
all 17960
imp 17961 89
imp 108 17962
imp 17958 17963
all 17964
spec 125 17836 2473
spec 17965 586 17966
spec 17952 587 17967
* 578 168
+ 17969 1
= 17970 1376
imp 17971 89
all 17972
imp 17973 89
= 17815 17969
imp 17975 89
all 17976
imp 17977 89
* 844 298
= 17829 17979
imp 17980 89
all 17981
imp 17982 89
+ 17979 1
= 17984 5
imp 17985 89
all 17986
imp 17987 89
imp 17988 17833
imp 17983 17989
* 576 6
spec 17965 17991 17966
spec 17990 586 17992
= 17836 17991
= 17814 1
imp 17995 17833
spec 110 17836 2473
spec 17996 17991 17997
= 1 17969
mulS 576 5
law 18000
refl 17991
law 18002
subst 17999 17991 17836 18001 18003
mp 17994 17998 18004
mp 17978 17993 18005
= 17984 973
imp 18007 89
all 18008
imp 18009 89
imp 14246 18010
imp 14409 18011
= 1097 938
imp 18013 89
all 18014
imp 18015 89
+ 9827 1
= 18017 939
imp 18018 89
all 18019
imp 18020 89
imp 108 18021
imp 18016 18022
all 18023
* 903 17
+ 18025 1
= 18026 148
imp 18027 89
all 18028
imp 18029 89
imp 108 18030
imp 7229 18031
all 18032
all 18033
spec 157 576 2473
spec 18034 576 18035
spec 18024 6 18036
spec 18012 1 18037
mp 14405 18038 14443
mp 186 18039 2473
mp 17974 18006 18040
mp 17941 17968 18041
= 587 587
spec 17935 17 2473
mp 18043 18044 17699
intro 18045
mp 17937 18042 18046
mp 17819 17932 18047
mp 17775 17813 18048
= 587 584
= 17607 1
imp 18051 17788
spec 110 587 2473
spec 18052 584 18053
= 1 17594
refl 584
law 18056
subst 18055 584 379 2473 18057
subst 18051 379 584 18058 2473
mp 18050 18054 18059
mp 17771 18049 18060
mp 17765 17766 18061
intro 18062
mp 186 18063 14641
intro 18064
dne 18065
intro 18066
intro 18067
intro 18068
gen 18069
gen 18070
gen 18071
gen 18072
gen 18073
gen 18074
mp 597 17759 18075
intro 18076
imp 4622 89
spec 210 1 2473
spec 209 5 18079
imp 287 279
spec 206 5 2473
spec 18081 1 18082
mp 200 18083 2473
mp 204 18080 18084
imp 2611 121
spec 110 5 2473
spec 18086 1 18087
subst 4622 1 5 2473 4752
mp 104 18088 18089
mp 108 2473 18090
intro 18091
mp 18078 18085 18092
intro 18093
gen 18094
gen 18095
mp 575 18077 18096
intro 18097
+ 5 332
= 18099 127
spec 6772 332 2473
* 5 443
+ 17 18102
= 18103 1
spec 5777 332 5778
subst 18104 333 127 17560 18105
mp 18100 18101 18106
intro 18107
mp 6774 2473 18108
intro 18109
gen 18110
mp 336 17555 18111
intro 18112
dne 18113
intro 18114
gen 18115
gen 18116
gen 18117
gen 18118
mp 572 18098 18119
intro 18120
* 6 379
s 18122
* 18123 1
* 4304 17
s 18125
= 18124 18126
imp 18127 89
all 18128
imp 18129 89
imp 4363 18130
all 18131
imp 18132 89
all 18133
imp 204 383
imp 244 18135
all 18136
* 6 527
s 18138
* 18139 1
* 15438 17
s 18141
= 18140 18142
imp 18143 89
all 18144
imp 18145 89
imp 438 18146
all 18147
imp 18148 89
all 18149
imp 18150 89
imp 18137 18151
imp 374 18152
spec 457 17 2473
spec 18153 5 18154
mp 508 18155 2473
mp 515 18156 2473
+ 4309 112
= 5 18158
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
imp 17430 18163
imp 18164 89
imp 714 16521
imp 698 18166
all 18167
all 18168
imp 18169 89
imp 18165 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
s 17557
* 442 379
+ 18177 17
* 18176 18178
+ 379 18179
= 18180 477
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
imp 475 18185
imp 18186 89
* 16882 112
s 18188
* 16881 534
+ 18190 127
* 18189 18191
+ 534 18192
= 18193 536
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
imp 533 18198
imp 18199 89
imp 543 18200
imp 526 18201
all 18202
all 18203
imp 18204 89
imp 18187 18205
imp 18206 89
s 323
* 317 127
+ 18209 5
* 18208 18210
+ 127 18211
spec 18173 18212 2473
= 25 442
imp 18214 89
all 18215
imp 18216 89
imp 121 15661
spec 175 5 2473
spec 18218 317 18219
= 128 442
imp 18221 89
all 18222
imp 18223 89
imp 6471 121
imp 3003 18225
= 128 17
imp 18227 89
all 18228
imp 18229 89
imp 108 650
imp 18230 18231
all 18232
spec 125 5 2473
spec 18233 112 18234
spec 18226 317 18235
mp 2330 18236 2473
+ 2043 1
= 18238 442
imp 18239 89
all 18240
imp 18241 89
= 128 2043
imp 18243 89
all 18244
imp 18245 89
= 2085 4460
imp 18247 89
all 18248
imp 18249 89
+ 4460 1
= 18251 5
imp 18252 89
all 18253
imp 18254 89
imp 18255 6471
imp 18250 18256
spec 6484 10944 6485
spec 18257 317 18258
= 112 10944
imp 8835 6471
spec 110 112 2473
spec 18261 10944 18262
= 1 2043
spec 56 112 2473
refl 10944
law 18266
subst 18264 10944 112 18265 18267
mp 18260 18263 18268
mp 18246 18259 18269
= 18251 583
imp 18271 89
all 18272
imp 18273 89
imp 6471 18274
imp 9689 18275
= 231 578
imp 18277 89
all 18278
imp 18279 89
+ 10941 1
= 18281 1376
imp 18282 89
all 18283
imp 18284 89
imp 108 18285
imp 18280 18286
all 18287
= 18281 148
imp 18289 89
all 18290
imp 18291 89
imp 108 18292
imp 508 18293
all 18294
all 18295
spec 157 51 2473
spec 18296 168 18297
spec 18288 112 18298
spec 18276 112 18299
mp 9685 18300 9698
spec 92 112 2473
mp 8115 18301 18302
mp 18242 18270 18303
mp 18224 18237 18304
mp 18217 18220 18305
mp 475 2473 18306
* 1 18210
+ 18308 127
* 18309 318
+ 18310 5
= 18212 18311
spec 18182 18309 2473
s 485
* 18314 18178
+ 379 18315
* 1 18178
+ 18317 379
* 18318 443
+ 18319 17
= 18316 18320
s 17431
* 4303 527
+ 18323 5
* 18322 18324
+ 527 18325
* 1 18324
+ 18327 527
* 18328 4304
+ 18329 5
= 18326 18330
all 18331
s 17450
* 16881 17
+ 18334 5
* 18333 18335
+ 17 18336
* 1 18335
+ 18338 17
* 18339 16882
+ 18340 5
= 18337 18341
all 18342
all 18343
spec 470 317 2473
spec 18344 127 18345
spec 18332 5 18346
spec 18321 1 18347
mp 18312 18313 18348
intro 18349
mp 18184 18307 18350
intro 18351
mp 18187 2473 18352
= 17497 18192
imp 18354 89
all 18355
imp 18356 89
* 2063 1
= 18358 5
imp 18359 89
all 18360
imp 18361 89
+ 705 5
= 18363 2069
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
imp 2067 18368
imp 18369 89
imp 18362 18370
imp 2076 18371
+ 18323 112
* 18126 18373
* 5474 1
= 18375 5
imp 18376 89
all 18377
imp 18378 89
+ 794 5
= 18380 5480
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
imp 5478 18385
imp 18386 89
imp 18379 18387
imp 5487 18388
all 18389
= 169 16648
imp 18391 89
all 18392
imp 18393 89
+ 16653 17
= 894 18395
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
imp 18394 18400
imp 18401 89
* 16648 1
= 18403 5
imp 18404 89
all 18405
imp 18406 89
+ 894 5
= 18408 18395
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
imp 18394 18413
imp 18414 89
imp 18407 18415
imp 18402 18416
all 18417
all 18418
= 1035 477
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
imp 475 18424
imp 18425 89
+ 1035 5
= 18427 477
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
imp 475 18432
imp 18433 89
imp 489 18434
imp 18426 18435
all 18436
all 18437
all 18438
spec 503 527 2473
spec 18439 379 18440
spec 18419 5 18441
spec 18390 1 18442
spec 18372 18374 18443
mp 543 18444 2473
= 17497 18189
imp 18446 89
all 18447
imp 18448 89
* 844 534
s 18450
* 18451 127
s 18452
= 18358 18453
imp 18454 89
all 18455
imp 18456 89
* 18453 5
= 18358 18458
imp 18459 89
all 18460
imp 18461 89
imp 18457 18462
= 18375 17
imp 18464 89
all 18465
imp 18466 89
= 18375 69
imp 18468 89
all 18469
imp 18470 89
imp 18467 18471
all 18472
spec 264 18123 2473
spec 18473 18126 18474
spec 18463 18373 18475
= 7 527
imp 18477 89
all 18478
imp 18479 89
* 6 534
s 18481
* 18482 1
= 18483 18453
imp 18484 89
all 18485
imp 18486 89
imp 18480 18487
spec 18488 5 2473
mp 526 18489 2473
mp 18449 18476 18490
mp 18357 18445 18491
intro 18492
intro 18493
gen 18494
gen 18495
mp 18204 18353 18496
intro 18497
mp 18207 18213 18498
intro 18499
mp 18175 2473 18500
intro 18501
gen 18502
mp 18134 18157 18503
intro 18504
dne 18505
intro 18506
intro 18507
intro 18508
gen 18509
gen 18510
gen 18511
gen 18512
mp 567 18121 18513
intro 18514
mp 475 2473 2473
intro 18516
intro 18517
mp 483 2473 18518
intro 18519
dne 18520
mp 475 2473 18521
mp 481 2473 2473
intro 18523
intro 18524
mp 483 2473 18525
intro 18526
dne 18527
+ 527 17
= 18529 18158
imp 18530 89
all 18531
imp 18532 89
= 17431 17
imp 18534 89
all 18535
+ 16887 127
= 1467 18537
imp 18538 89
all 18539
imp 18540 89
* 8 4304
+ 18542 112
= 18529 18543
spec 18539 8 2473
* 18 16882
+ 18546 127
= 16574 18547
* 5 4304
+ 18549 112
subst 13395 527 18550 2473 13504
* 17 16882
+ 18552 127
+ 18553 1
= 18554 18547
* 16882 5
= 1 18556
refl 17431
law 18558
subst 18557 17431 17 2473 18559
subst 7501 17 17431 18560 7503
+ 18553 18556
= 18562 1
* 1 11562
+ 8860 112
+ 11563 18565
+ 5 18566
+ 12091 18567
+ 18564 18568
+ 1 18569
= 1 18547
= 18547 1
+ 11563 8860
+ 5 18573
+ 12091 18574
+ 18564 18575
+ 1 18576
+ 18577 112
+ 11583 8862
+ 17 18579
+ 9514 18580
+ 12786 18581
+ 5 18582
+ 18583 127
= 18584 1
+ 18576 112
+ 1 18586
+ 18582 127
+ 5 18588
= 18589 8
= 18588 1
+ 18575 112
+ 18564 18592
+ 18581 127
+ 12786 18594
+ 12786 1
= 18595 18596
= 18594 1
+ 18574 112
+ 12091 18599
+ 18580 127
+ 9514 18601
+ 9514 1
= 18602 18603
= 18601 1
+ 18573 112
+ 5 18606
+ 18579 127
+ 17 18608
= 18609 25
+ 18579 1
+ 8862 1
+ 11583 18612
= 18611 18613
+ 11720 5
+ 18615 1
+ 11720 8
= 18616 18617
all 18618
spec 23 11563 2473
spec 18619 8860 18620
spec 18614 112 18621
refl 18607
law 18623
subst 18610 18606 18566 18622 18624
+ 18580 1
+ 17 18611
= 18626 18627
+ 112 8
= 159 18629
all 18630
spec 23 5 2473
spec 18631 18573 18632
spec 18628 112 18633
subst 18605 18607 18567 18625 18634
refl 18600
law 18636
subst 18604 18599 18567 18635 18637
+ 18581 1
+ 9514 18626
= 18639 18640
+ 9516 5
+ 18642 1
+ 9516 8
= 18643 18644
all 18645
spec 23 12091 2473
spec 18646 18574 18647
spec 18641 112 18648
subst 18598 18600 18568 18638 18649
refl 18593
law 18651
subst 18597 18592 18568 18650 18652
+ 18582 1
+ 12786 18639
= 18654 18655
+ 12793 5
+ 18657 1
+ 12793 8
= 18658 18659
all 18660
spec 23 18564 2473
spec 18661 18575 18662
spec 18656 112 18663
subst 18591 18593 18569 18653 18664
refl 18587
law 18666
subst 18590 18586 18569 18665 18667
+ 18583 1
+ 5 18654
= 18669 18670
spec 23 1 2473
spec 22 18576 18672
spec 18671 112 18673
subst 18585 18587 18570 18668 18674
= 18547 5846
= 18546 1
+ 11562 379
+ 51 18678
* 13 18679
+ 11554 527
+ 51 18681
* 5328 18682
= 18683 1
+ 18564 12091
+ 1 18685
+ 18686 18574
+ 12786 9514
+ 5 18688
+ 18689 18580
= 18690 1
+ 18685 18574
+ 1 18692
+ 18688 18580
+ 5 18694
= 18695 8
+ 18688 1
+ 12786 18603
= 18697 18698
spec 18661 12091 18662
spec 18699 18574 18700
refl 18693
law 18702
subst 18696 18692 18576 18701 18703
+ 18689 1
+ 5 18697
= 18705 18706
spec 22 18685 18672
spec 18707 18574 18708
subst 18691 18693 18577 18704 18709
* 1 18679
* 5 18679
+ 18711 18712
* 5 18682
* 17 18682
+ 18714 18715
= 18716 1
+ 18686 18712
+ 18689 18715
= 18719 18705
= 18715 1
* 5 18678
+ 8747 18722
* 17 51
* 17 18681
+ 18724 18725
= 18726 1
+ 5 18722
+ 17 18725
= 18729 25
+ 11554 1
* 17 18731
+ 11583 70
= 18732 18733
spec 12734 11562 12735
spec 18734 379 18735
refl 18728
law 18737
subst 18730 18722 18573 18736 18738
+ 1 18725
= 18726 18740
spec 53 5 2473
refl 18723
law 18743
subst 18741 8747 5 18742 18744
subst 18727 18728 18574 18739 18745
* 17 231
+ 18724 70
= 18747 18748
spec 12734 51 12735
spec 18749 18678 18750
subst 18721 18723 18574 18746 18751
refl 18718
law 18753
subst 18720 18712 18574 18752 18754
+ 1 18715
= 18716 18756
= 18714 1
* 1 18678
+ 52 18759
* 5 18681
+ 8747 18761
= 18762 1
+ 1 18759
+ 5 18761
= 18765 8
* 5 18731
+ 12786 59
= 18767 18768
spec 74 1 2473
spec 73 11562 18770
spec 18769 379 18771
refl 18764
law 18773
subst 18766 18759 18685 18772 18774
+ 1 18761
= 18762 18776
refl 18760
law 18778
subst 18777 52 1 8750 18779
subst 18763 18764 18686 18775 18780
* 5 231
+ 8747 59
= 18782 18783
spec 73 51 18770
spec 18784 18678 18785
subst 18758 18760 18686 18781 18786
refl 18713
law 18788
subst 18757 18711 18686 18787 18789
subst 18717 18718 18687 18755 18790
* 5328 1
+ 59 70
= 18792 18793
spec 80 1 2473
spec 79 5 18795
spec 18794 18679 18796
subst 18684 18713 18687 18791 18797
subst 18684 18687 18577 18710 18798
* 13 4304
* 5328 16882
= 18801 18792
= 16882 1
+ 18678 51
+ 18681 51
= 18805 1
+ 11562 5878
+ 11554 231
+ 51 18731
= 18808 18809
+ 11585 8
+ 11585 1
+ 5 18812
= 18811 18813
all 18814
spec 34 11562 2473
spec 18815 51 18816
spec 18810 379 18817
+ 11562 5889
+ 11554 5891
= 18820 18731
refl 18819
law 18822
subst 18821 5889 5878 5894 18823
+ 18681 1
+ 11554 1104
= 18825 18826
+ 11585 5
+ 18828 1
= 18829 18811
all 18830
spec 23 11562 2473
spec 18831 379 18832
spec 18827 51 18833
subst 18806 18819 18807 18824 18834
subst 18806 18807 18679 18818 18835
s 18678
= 1 18805
+ 18678 0
s 18839
+ 18681 0
s 18841
= 18842 193
add0 18678
law 18844
refl 18840
law 18846
subst 18843 18839 18678 18845 18847
addS 18678 0
law 18849
subst 18806 18840 18837 18848 18850
refl 18804
law 18852
subst 18838 18804 18837 18851 18853
= 16882 193
= 16881 1
* 5831 379
* 5878 527
= 18858 1
+ 379 11562
spec 3856 11562 3857
+ 4460 11562
+ 4635 11554
+ 1 11554
= 18863 18864
spec 56 379 2473
refl 18862
law 18867
subst 18865 4460 379 18866 18868
= 12741 12743
spec 11005 127 11006
spec 18870 379 18871
subst 18859 18862 18860 18869 18872
subst 18859 18860 18678 18861 18873
= 16881 8853
= 578 1
spec 13194 51 13195
= 1 5889
= 5889 1
= 10774 193
add0 127
law 18881
refl 5856
law 18883
subst 18880 5855 127 18882 18884
addS 127 0
law 18886
subst 18879 5856 576 18885 18887
refl 5850
law 18889
subst 18878 5850 576 18888 18890
subst 18876 5850 5831 18877 18891
refl 4303
law 18893
subst 18875 576 5831 18892 18894
subst 18856 18857 18678 18874 18895
refl 4304
law 18897
subst 18855 4303 18678 18896 18898
subst 18803 18837 18804 18854 18899
subst 18803 18804 18679 18836 18900
refl 18800
law 18902
subst 18802 4304 18679 18901 18903
= 18546 16887
refl 18542
law 18906
subst 18905 8 13 5779 18907
subst 18677 18800 18680 18904 18908
subst 18677 18680 18577 18799 18909
refl 18543
law 18911
subst 18676 18542 18577 18910 18912
subst 18572 18578 18570 18675 18913
subst 18571 18543 18570 18914 18912
+ 18567 18686
+ 8862 127
+ 11583 18917
+ 17 18918
+ 18919 18689
= 18920 1
+ 12091 18566
+ 18564 18922
+ 1 18923
+ 5 18924
+ 9514 18918
+ 12786 18926
+ 5 18927
+ 17 18928
= 18929 1
+ 5 18923
+ 1 18931
+ 17 18927
+ 5 18933
= 18934 8
= 18933 1
+ 5 18922
+ 18564 18937
+ 17 18926
+ 12786 18939
= 18940 18596
+ 17 18603
+ 9514 25
= 18942 18943
+ 5 113
= 18629 18945
all 18946
spec 34 5 2473
spec 18947 12091 18948
spec 18944 18566 18949
refl 18938
law 18951
subst 18941 18937 18568 18950 18952
+ 17 18596
+ 12786 25
= 18954 18955
spec 18947 18564 18948
spec 18956 18922 18957
subst 18936 18938 18569 18953 18958
refl 18932
law 18960
subst 18935 18931 18569 18959 18961
spec 18947 1 18948
spec 32 18923 18963
subst 18930 18932 18570 18962 18964
+ 18566 18686
+ 5 18966
+ 18918 18689
+ 17 18968
= 18969 25
= 18968 1
+ 12091 18565
+ 18564 18972
+ 1 18973
+ 11563 18974
+ 9514 18917
+ 12786 18976
+ 5 18977
+ 11583 18978
= 18979 1
+ 11563 18973
+ 1 18981
+ 11583 18977
+ 5 18983
= 18984 8
= 18983 1
+ 11563 18972
+ 18564 18987
+ 11583 18976
+ 12786 18989
= 18990 18596
+ 11583 18603
+ 11583 1
+ 9514 18993
= 18992 18994
+ 11720 1
+ 5 18996
= 18617 18997
all 18998
spec 34 11563 2473
spec 18999 12091 19000
spec 18995 18565 19001
refl 18988
law 19003
subst 18991 18987 18922 19002 19004
+ 11583 18596
+ 12786 18993
= 19006 19007
spec 18999 18564 19000
spec 19008 18972 19009
subst 18986 18988 18923 19005 19010
refl 18982
law 19012
subst 18985 18981 18923 19011 19013
+ 11583 8
+ 5 18993
= 19015 19016
spec 18999 1 19000
spec 19017 18973 19018
subst 18980 18982 18924 19014 19019
+ 18565 18686
+ 11563 19021
+ 18917 18689
+ 11583 19023
= 19024 18993
= 19023 1
+ 12091 112
+ 18564 19027
+ 1 19028
+ 8860 19029
+ 9514 127
+ 12786 19031
+ 5 19032
+ 8862 19033
= 19034 1
+ 8860 19028
+ 1 19036
+ 8862 19032
+ 5 19038
= 19039 8
= 19038 1
+ 8860 19027
+ 18564 19042
+ 8862 19031
+ 12786 19044
= 19045 18596
+ 8862 18603
+ 9514 18612
= 19047 19048
+ 11034 8
+ 5 11050
= 19050 19051
all 19052
spec 34 8860 2473
spec 19053 12091 19054
spec 19049 112 19055
refl 19043
law 19057
subst 19046 19042 18972 19056 19058
+ 8862 18596
+ 12786 18612
= 19060 19061
spec 19053 18564 19054
spec 19062 19027 19063
subst 19041 19043 18973 19059 19064
refl 19037
law 19066
subst 19040 19036 18973 19065 19067
+ 8862 8
+ 5 18612
= 19069 19070
spec 19053 1 19054
spec 19071 19028 19072
subst 19035 19037 18974 19068 19073
+ 112 18686
+ 8860 19075
+ 127 18689
+ 8862 19077
= 19078 18612
= 19077 1
+ 112 18685
+ 1 19081
+ 127 18688
+ 5 19083
= 19084 8
= 19083 1
+ 112 12091
+ 18564 19087
+ 127 9514
+ 12786 19089
= 19090 18596
spec 5847 12091 5848
refl 19088
law 19093
subst 19091 19087 19027 19092 19094
+ 127 18596
+ 12786 128
= 19096 19097
spec 5885 18564 5886
spec 19098 12091 19099
subst 19086 19088 19028 19095 19100
refl 19082
law 19102
subst 19085 19081 19028 19101 19103
+ 5 128
= 11078 19105
spec 5885 1 5886
spec 19106 18685 19107
subst 19080 19082 19029 19104 19108
refl 19076
law 19110
subst 19079 19075 19029 19109 19111
+ 18917 1
+ 8862 128
= 19113 19114
+ 11034 5
+ 19116 1
= 19117 19050
all 19118
spec 23 8860 2473
spec 19119 112 19120
spec 19115 18686 19121
subst 19026 19076 19030 19112 19122
subst 19026 19030 18974 19074 19123
refl 19022
law 19125
subst 19025 19021 18974 19124 19126
+ 18918 1
+ 11583 19113
= 19128 19129
spec 18619 18565 18620
spec 19130 18686 19131
subst 18971 19022 18975 19127 19132
subst 18971 18975 18924 19020 19133
refl 18967
law 19135
subst 18970 18966 18924 19134 19136
+ 18919 1
+ 17 19128
= 19138 19139
spec 18631 18566 18632
spec 19140 18686 19141
subst 18921 18967 18925 19137 19142
subst 18921 18925 18570 18965 19143
+ 18567 17431
+ 18919 18556
= 19146 19138
= 18556 1
* 18679 1
* 18682 5
= 19150 1
* 18678 1
+ 55 19152
* 18681 5
+ 734 19154
= 19155 1
+ 1 19152
+ 5 19154
= 19158 8
= 19154 1
* 11562 1
+ 19161 12098
* 11554 5
+ 19163 9522
= 19164 1
+ 18564 12098
+ 12786 9522
= 19167 18596
refl 19166
law 19169
subst 19168 12098 12091 12103 19170
= 19164 12750
= 19163 1
* 127 12091
* 379 9514
= 19175 1
* 4187 379
* 8860 1
* 5 12098
= 19178 19179
spec 85 127 4184
spec 19180 379 19181
* 12062 379
* 8873 527
= 19184 8853
= 12098 12091
spec 66 127 2473
spec 19186 1 19187
refl 19183
law 19189
subst 19185 12062 4187 19188 19190
= 1 19184
spec 12465 1 12466
spec 12046 379 19193
subst 19192 19183 19174 19194 19190
subst 19176 19183 19177 19191 19195
subst 19176 19177 18564 19182 19196
* 127 12098
* 379 9522
= 19199 12098
refl 19198
law 19201
subst 19200 12098 12091 12103 19202
spec 12959 1 12960
subst 19173 19198 19174 19203 19204
subst 19173 19174 18564 19197 19205
refl 19162
law 19207
subst 19172 19161 18564 19206 19208
subst 19165 19166 18685 19171 19209
* 18681 1
+ 12957 8827
= 19211 19212
* 18828 1
+ 12983 59
= 19214 19215
all 19216
spec 80 11562 2473
spec 19217 379 19218
spec 19213 1 19219
subst 19160 19162 18685 19210 19220
refl 19157
law 19222
subst 19159 19152 18685 19221 19223
+ 1 19154
= 19155 19225
refl 19153
law 19227
subst 19226 55 1 12752 19228
subst 19156 19157 18686 19224 19229
* 18682 1
+ 55 19211
= 19231 19232
spec 11005 18678 11006
spec 19233 1 19234
subst 19151 19153 18686 19230 19235
= 18556 64
subst 19237 4304 18679 18901 18559
subst 19148 19149 18686 19236 19238
refl 19145
law 19240
subst 19147 17431 18686 19239 19241
+ 1 18556
= 18562 19243
= 18553 1
= 18553 5846
= 18552 1
= 18552 70
refl 18549
law 19249
subst 19248 4304 18679 18901 19250
subst 19247 18712 18574 18752 19251
refl 18550
law 19253
subst 19246 18549 18574 19252 19254
subst 19245 18599 18567 18635 19255
+ 18550 17431
refl 19257
law 19258
subst 19244 18550 18567 19256 19259
subst 18563 19145 18916 19242 19260
subst 18563 18916 18570 19144 19261
subst 18563 18570 18543 18915 19262
subst 18555 17431 17 18561 19263
subst 18548 18550 527 18551 19264
mp 18544 18545 19265
intro 19266
mp 18541 2473 19267
intro 19268
gen 19269
mp 18536 2473 19270
intro 19271
dne 19272
mp 18533 2473 19273
intro 19274
gen 19275
mp 480 18528 19276
intro 19277
dne 19278
mp 494 18522 19279
intro 19280
intro 19281
intro 19282
gen 19283
gen 19284
gen 19285
gen 19286
gen 19287
mp 504 18515 19288
intro 19289
+ 13388 17
* 681 19291
+ 112 19292
= 19293 1
* 1 8845
* 112 112
* 17 19296
* 1 19297
+ 17 8845
+ 5 19299
+ 19298 19300
+ 19295 19301
+ 4177 19302
+ 64 19303
* 5 19291
+ 19305 112
* 19306 576
+ 19307 17
= 1 19308
= 19308 1
+ 19298 19299
+ 19295 19311
+ 4177 19312
+ 64 19313
+ 19314 5
* 112 127
* 5 19316
* 127 127
* 112 19318
* 5 19319
+ 112 19316
+ 19320 19321
+ 19317 19322
+ 11596 19323
+ 3867 19324
+ 19325 17
= 19326 1
+ 19313 5
+ 64 19328
+ 19324 17
+ 3867 19330
= 19331 12306
= 19330 1
+ 19312 5
+ 4177 19334
+ 19323 17
+ 11596 19336
= 19337 11625
= 19336 1
+ 19311 5
+ 19295 19340
+ 19322 17
+ 19317 19342
+ 19317 1
= 19343 19344
= 19342 1
+ 19299 5
+ 19298 19347
+ 19321 17
+ 19320 19349
+ 19320 1
= 19350 19351
= 19349 1
+ 5 8845
+ 17 19354
+ 112 25
+ 17 113
= 19356 19357
all 19106
spec 34 17 2473
spec 19359 5 19360
spec 19358 8845 19361
+ 17 12284
+ 19316 17
+ 112 19364
= 19365 113
+ 19316 1
+ 1 19316
= 19367 19368
spec 15 8845 2473
spec 19369 5 19370
refl 19363
law 19372
subst 19366 12284 19354 19371 19373
+ 19321 1
+ 112 19367
= 19375 19376
spec 11080 8845 11081
spec 19377 5 19378
subst 19353 19363 19355 19374 19379
subst 19353 19355 19300 19362 19380
refl 19348
law 19382
subst 19352 19347 19300 19381 19383
+ 19322 1
+ 19320 19375
= 19385 19386
* 379 379
* 127 19388
* 17 19389
+ 19390 5
+ 19391 1
+ 19390 8
= 19392 19393
all 19394
spec 23 19298 2473
spec 19395 19299 19396
spec 19387 5 19397
subst 19346 19348 19301 19384 19398
refl 19341
law 19400
subst 19345 19340 19301 19399 19401
+ 19323 1
+ 19317 19385
= 19403 19404
* 17 11562
+ 19406 5
+ 19407 1
+ 19406 8
= 19408 19409
all 19410
spec 23 19295 2473
spec 19411 19311 19412
spec 19405 5 19413
subst 19339 19341 19302 19402 19414
refl 19335
law 19416
subst 19338 19334 19302 19415 19417
+ 19324 1
+ 11596 19403
= 19419 19420
spec 12001 19312 12002
spec 19421 5 19422
subst 19333 19335 19303 19418 19423
refl 19329
law 19425
subst 19332 19328 19303 19424 19426
+ 19325 1
+ 3867 19419
= 19428 19429
spec 13214 19313 13215
spec 19430 5 19431
subst 19327 19329 19304 19427 19432
= 19308 42
= 19307 1
+ 19295 17
+ 64 19436
* 19437 5829
+ 19317 112
+ 3867 19439
* 19440 5831
= 19441 1
+ 64 4177
+ 19443 19312
+ 3867 11596
+ 19445 1
+ 3867 11625
= 19446 19447
spec 13214 4177 13215
spec 19448 19312 19449
* 64 5829
* 19436 5829
+ 19451 19452
* 3867 5831
* 19439 5831
+ 19454 19455
= 19456 1
+ 19443 19452
+ 19445 19455
= 19459 19446
= 19455 1
+ 19295 19298
+ 19462 19299
+ 19317 19320
+ 19464 1
+ 19317 19351
= 19465 19466
spec 19411 19298 19412
spec 19467 19299 19468
* 19295 5829
* 17 5829
+ 19470 19471
* 19317 5831
* 112 5831
+ 19473 19474
= 19475 1
+ 19462 19471
+ 19464 19474
= 19478 19465
= 19474 1
+ 18724 8845
* 112 51
+ 19482 19316
= 19483 19368
spec 53 17 2473
refl 19481
law 19486
subst 19484 18724 17 19485 19487
* 112 231
+ 19482 253
= 19489 19490
* 127 8
* 127 5
+ 19493 12062
= 19492 19494
all 19495
spec 74 17 2473
spec 19496 51 19497
spec 19491 112 19498
subst 19480 19481 19299 19488 19499
refl 19477
law 19501
subst 19479 19471 19299 19500 19502
+ 1 19474
= 19475 19504
= 19473 1
* 19295 51
* 19295 112
+ 19507 19508
* 19317 51
* 19317 127
+ 19510 19511
= 19512 1
+ 19295 19508
+ 19317 19511
= 19515 19344
= 19511 1
* 8845 112
* 1 19518
* 19316 127
* 5 19520
= 19521 59
* 19316 1
* 112 12062
= 19523 19524
* 19493 1
* 127 59
= 19526 19527
all 19528
spec 86 17 2473
spec 19529 112 19530
spec 19525 112 19531
refl 19519
law 19533
subst 19522 19518 19297 19532 19534
* 19317 1
* 5 19523
= 19536 19537
spec 85 8845 4184
spec 19538 112 19539
subst 19517 19519 19298 19535 19540
refl 19514
law 19542
subst 19516 19508 19298 19541 19543
+ 1 19511
= 19512 19545
spec 53 19295 2473
refl 19509
law 19548
subst 19546 19507 19295 19547 19549
subst 19513 19514 19462 19544 19550
* 19317 231
+ 19510 19536
= 19552 19553
* 19406 8
* 19406 5
* 19406 1
+ 19556 19557
= 19555 19558
all 19559
spec 74 19295 2473
spec 19560 51 19561
spec 19554 112 19562
subst 19506 19509 19462 19551 19563
refl 19472
law 19565
subst 19505 19470 19462 19564 19566
subst 19476 19477 19463 19503 19567
* 19439 1
+ 19536 253
= 19569 19570
* 19407 1
+ 19557 59
= 19572 19573
all 19574
spec 80 19295 2473
spec 19575 17 19576
spec 19571 5829 19577
subst 19461 19472 19463 19568 19578
subst 19461 19463 19312 19469 19579
refl 19458
law 19581
subst 19460 19452 19312 19580 19582
+ 1 19455
= 19456 19584
= 19454 1
* 64 51
+ 19587 3123
* 3867 51
+ 19589 3868
= 19590 1
+ 64 3123
+ 3867 3868
= 19593 12306
refl 19592
law 19595
subst 19594 3123 4177 4186 19596
+ 1 3868
= 19590 19598
spec 53 64 2473
refl 19588
law 19601
subst 19599 19587 64 19600 19602
subst 19591 19592 19443 19597 19603
* 3867 231
+ 19589 4181
= 19605 19606
spec 13174 51 13175
spec 19607 112 19608
subst 19586 19588 19443 19604 19609
refl 19453
law 19611
subst 19585 19451 19443 19610 19612
subst 19457 19458 19444 19583 19613
* 19440 1
+ 4181 19569
= 19615 19616
spec 12288 19436 12289
spec 19617 5829 19618
subst 19442 19453 19444 19614 19619
subst 19442 19444 19314 19450 19620
* 19437 298
* 19440 576
= 19623 19615
refl 19622
law 19625
subst 19624 298 5829 5869 19626
* 1 576
= 19307 19628
= 19306 1
+ 64 19295
+ 19631 17
+ 3867 19317
+ 19633 1
+ 3867 19344
= 19634 19635
spec 13214 19295 13215
spec 19636 17 19637
= 19306 16574
= 19305 1
* 1 19354
* 5 25
+ 3867 59
= 19642 19643
spec 73 5 18770
spec 19644 8845 19645
= 19305 59
= 19291 1
= 19291 42
= 12062 4187
spec 66 112 2473
spec 19650 17 19651
refl 460
law 19653
subst 19649 363 8845 19652 19654
subst 19648 12284 19354 19371 19655
refl 463
law 19657
subst 19647 460 19354 19656 19658
subst 19640 19641 19631 19646 19659
refl 464
law 19661
subst 19639 463 19631 19660 19662
subst 19630 19632 19437 19638 19663
refl 465
law 19665
subst 19629 464 19437 19664 19666
subst 19435 19622 19438 19627 19667
subst 19435 19438 19314 19621 19668
refl 466
law 19670
subst 19434 465 19314 19669 19671
subst 19310 19315 19304 19433 19672
subst 19309 466 19304 19673 19671
+ 19298 19354
+ 19295 19675
+ 4177 19676
+ 64 19677
+ 17 19678
+ 17 19316
+ 19320 19680
+ 19317 19681
+ 11596 19682
+ 3867 19683
+ 112 19684
= 19685 1
+ 17 19677
+ 64 19687
+ 112 19683
+ 3867 19689
= 19690 12306
= 19689 1
+ 17 19676
+ 4177 19693
+ 112 19682
+ 11596 19695
= 19696 11625
= 19695 1
+ 17 19675
+ 19295 19699
+ 112 19681
+ 19317 19701
= 19702 19344
= 19701 1
+ 19298 19355
+ 112 19680
+ 19320 19706
= 19707 19351
refl 19705
law 19709
subst 19708 19355 19300 19362 19710
+ 112 19351
+ 19320 113
= 19712 19713
spec 19359 19298 19360
spec 19714 19354 19715
subst 19704 19705 19301 19711 19716
refl 19700
law 19718
subst 19703 19699 19301 19717 19719
+ 112 19344
+ 19317 113
= 19721 19722
spec 19359 19295 19360
spec 19723 19675 19724
subst 19698 19700 19302 19720 19725
refl 19694
law 19727
subst 19697 19693 19302 19726 19728
+ 112 11625
+ 11596 113
= 19730 19731
spec 19359 4177 19360
spec 19732 19676 19733
subst 19692 19694 19303 19729 19734
refl 19688
law 19736
subst 19691 19687 19303 19735 19737
+ 112 12306
+ 3867 113
= 19739 19740
spec 19359 64 19360
spec 19741 19677 19742
subst 19686 19688 19304 19738 19743
= 19293 113
= 19292 1
+ 1 8877
+ 51 19747
* 19748 19354
+ 5 11560
+ 51 19750
* 19751 19680
= 19752 1
+ 4177 19462
+ 64 19754
+ 19354 19755
+ 11596 19464
+ 3867 19757
+ 19680 19758
= 19759 1
+ 19298 8845
+ 19295 19761
+ 4177 19762
+ 64 19763
+ 5 19764
+ 19320 19316
+ 19317 19766
+ 11596 19767
+ 3867 19768
+ 17 19769
= 19770 1
+ 5 19763
+ 64 19772
+ 17 19768
+ 3867 19774
= 19775 12306
= 19774 1
+ 5 19762
+ 4177 19778
+ 17 19767
+ 11596 19780
= 19781 11625
= 19780 1
+ 5 19761
+ 19295 19784
+ 17 19766
+ 19317 19786
= 19787 19344
+ 17 19351
+ 19320 25
= 19789 19790
spec 18947 19298 18948
spec 19791 8845 19792
refl 19785
law 19794
subst 19788 19784 19675 19793 19795
+ 17 19344
+ 19317 25
= 19797 19798
spec 18947 19295 18948
spec 19799 19761 19800
subst 19783 19785 19676 19796 19801
refl 19779
law 19803
subst 19782 19778 19676 19802 19804
+ 17 11625
+ 11596 25
= 19806 19807
spec 18947 4177 18948
spec 19808 19762 19809
subst 19777 19779 19677 19805 19810
refl 19773
law 19812
subst 19776 19772 19677 19811 19813
+ 17 12306
+ 3867 25
= 19815 19816
spec 18947 64 18948
spec 19817 19763 19818
subst 19771 19773 19678 19814 19819
+ 8845 19755
+ 5 19821
+ 19316 19758
+ 17 19823
= 19824 25
= 19823 1
+ 8845 19754
+ 64 19827
+ 19316 19757
+ 3867 19829
= 19830 12306
= 19829 1
+ 8845 19462
+ 4177 19833
+ 19316 19464
+ 11596 19835
= 19836 11625
= 19835 1
+ 8845 19298
+ 19295 19839
+ 19316 19320
+ 19317 19841
= 19842 19344
spec 19369 19298 19370
refl 19840
law 19845
subst 19843 19839 19761 19844 19846
+ 19316 19344
+ 19317 19367
= 19848 19849
+ 11562 8
+ 11562 1
+ 5 19852
= 19851 19853
all 19854
spec 34 8845 2473
spec 19855 19295 19856
spec 19850 19298 19857
subst 19838 19840 19762 19847 19858
refl 19834
law 19860
subst 19837 19833 19762 19859 19861
+ 19316 11625
+ 11596 19367
= 19863 19864
spec 19855 4177 19856
spec 19865 19462 19866
subst 19832 19834 19763 19862 19867
refl 19828
law 19869
subst 19831 19827 19763 19868 19870
+ 19316 12306
+ 3867 19367
= 19872 19873
spec 19855 64 19856
spec 19874 19754 19875
subst 19826 19828 19764 19871 19876
refl 19822
law 19878
subst 19825 19821 19764 19877 19879
+ 19680 1
+ 17 19367
= 19881 19882
spec 18631 8845 18632
spec 19883 19755 19884
subst 19760 19822 19765 19880 19885
subst 19760 19765 19678 19820 19886
* 51 19354
* 19747 19354
+ 19888 19889
* 51 19680
* 19750 19680
+ 19891 19892
= 19893 1
+ 19354 19889
+ 19680 19892
= 19896 19881
= 19892 1
+ 4177 19298
+ 19631 19899
+ 11596 19320
+ 19633 19901
= 19902 1
+ 19295 19899
+ 64 19904
+ 19317 19901
+ 3867 19906
= 19907 12306
+ 19317 11625
+ 11596 19344
= 19909 19910
+ 19406 1
+ 5 19912
= 19409 19913
all 19914
spec 34 19295 2473
spec 19915 4177 19916
spec 19911 19298 19917
refl 19905
law 19919
subst 19908 19904 19754 19918 19920
spec 19636 19899 19637
subst 19903 19905 19755 19921 19922
* 8877 19354
+ 19641 19924
* 5 19680
* 11560 19680
+ 19926 19927
= 19928 1
+ 19631 19924
+ 19633 19927
= 19931 19634
= 19927 1
* 8877 5
* 8877 8845
+ 19934 19935
* 11560 17
* 11560 19316
+ 19937 19938
= 19939 1
+ 4177 19935
+ 11596 19938
= 19942 11625
= 19938 1
* 112 8845
* 1 19945
* 127 19316
* 5 19947
= 19948 59
= 19947 1
* 363 112
* 13388 127
= 19952 4187
refl 19951
law 19954
subst 19953 363 8845 19652 19955
= 1 19952
* 13388 1
* 127 253
= 19958 19959
spec 12047 17 12048
spec 19960 112 19961
subst 19957 19951 19945 19962 19955
subst 19950 19951 19518 19956 19963
subst 19950 19518 19297 19532 19964
refl 19946
law 19966
subst 19949 19945 19297 19965 19967
* 11560 1
* 5 12062
= 19969 19970
spec 85 112 4184
spec 19971 8845 19972
subst 19944 19946 19298 19968 19973
refl 19941
law 19975
subst 19943 19935 19298 19974 19976
+ 1 19938
= 19939 19978
= 19937 1
* 1 148
* 5 146
= 19982 59
spec 19650 5 19651
refl 19981
law 19985
subst 19983 148 4176 19984 19986
spec 19971 5 19972
subst 19980 19981 4177 19987 19988
refl 19936
law 19990
subst 19979 19934 4177 19989 19991
subst 19940 19941 19899 19977 19992
* 11560 25
+ 19937 19969
= 19994 19995
* 8839 8
* 8839 5
* 8839 1
+ 19998 19999
= 19997 20000
all 20001
spec 74 8877 2473
spec 20002 5 20003
spec 19996 8845 20004
subst 19933 19936 19899 19993 20005
refl 19930
law 20007
subst 19932 19924 19899 20006 20008
+ 1 19927
= 19928 20010
refl 19925
law 20012
subst 20011 19641 19631 19646 20013
subst 19929 19930 19900 20009 20014
* 19750 1
+ 59 19969
= 20016 20017
spec 79 8877 18795
spec 20018 19354 20019
subst 19898 19925 19900 20015 20020
subst 19898 19900 19755 19923 20021
refl 19895
law 20023
subst 19897 19889 19755 20022 20024
+ 1 19892
= 19893 20026
= 19891 1
* 51 8845
+ 734 20029
* 51 19316
+ 10941 20031
= 20032 1
+ 5 20029
+ 17 20031
= 20035 25
spec 56 8845 2473
refl 20034
law 20038
subst 20036 20029 8845 20037 20039
+ 1 20031
= 20032 20041
refl 20030
law 20043
subst 20042 734 5 12371 20044
subst 20033 20034 19354 20040 20045
* 51 25
+ 10941 55
= 20047 20048
spec 12215 5 12216
spec 20049 8845 20050
subst 20028 20030 19354 20046 20051
refl 19890
law 20053
subst 20027 19888 19354 20052 20054
subst 19894 19895 19756 20025 20055
* 19751 1
+ 55 20016
= 20057 20058
spec 11005 19747 11006
spec 20059 19354 20060
subst 19753 19890 19756 20056 20061
subst 19753 19756 19678 19887 20062
* 19748 460
* 19751 19291
= 20065 20057
refl 20064
law 20067
subst 20066 460 19354 19656 20068
* 1 19291
= 19292 20070
= 681 1
+ 19747 51
+ 19750 51
= 20074 1
+ 51 8877
+ 1 20076
+ 5 231
= 20078 5837
spec 34 1 2473
spec 33 51 20080
spec 20079 8877 20081
+ 8877 51
+ 1 20083
+ 11560 51
+ 5 20085
= 20086 8
+ 11560 1
+ 1 11560
= 20088 20089
spec 15 8877 2473
spec 20090 51 20091
refl 20084
law 20093
subst 20087 20083 20076 20092 20094
+ 19750 1
+ 5 20088
= 20096 20097
spec 22 8877 18672
spec 20098 51 20099
subst 20075 20084 20077 20095 20100
subst 20075 20077 19748 20082 20101
s 19747
= 1 20074
+ 19747 0
s 20105
+ 19750 0
s 20107
= 20108 193
add0 19747
law 20110
refl 20106
law 20112
subst 20109 20105 19747 20111 20113
addS 19747 0
law 20115
subst 20075 20106 20103 20114 20116
refl 20073
law 20118
subst 20104 20073 20103 20117 20119
= 681 193
= 583 1
* 5829 1
* 5831 5
= 20124 1
+ 55 253
+ 734 19493
= 20127 1
+ 1 253
+ 5 19493
= 20130 8
spec 19650 1 19651
refl 20129
law 20133
subst 20131 253 8877 20132 20134
+ 1 19493
= 20127 20136
refl 20126
law 20138
subst 20137 55 1 12752 20139
subst 20128 20129 19747 20135 20140
* 5831 1
+ 55 12062
= 20142 20143
spec 11005 112 11006
spec 20144 1 20145
subst 20125 20126 19747 20141 20146
= 583 64
refl 303
law 20149
subst 20148 298 5829 5869 20150
subst 20122 20123 19747 20147 20151
refl 459
law 20153
subst 20121 303 19747 20152 20154
subst 20072 20103 20073 20120 20155
subst 20072 20073 19748 20102 20156
refl 461
law 20158
subst 20071 459 19748 20157 20159
subst 19746 20064 19749 20069 20160
subst 19746 19749 19678 20063 20161
refl 462
law 20163
subst 19745 461 19678 20162 20164
subst 19294 19679 19304 19744 20165
subst 19294 19304 466 19674 20166
gen 20167
gen 20168
gen 20169
gen 20170
mp 471 19290 20171
intro 20172
imp 438 18130
all 20174
imp 20175 89
all 20176
imp 20177 89
imp 204 20178
all 20179
spec 20179 1 2473
spec 92 1 2473
mp 92 20181 20182
intro 20183
imp 302 18130
all 20185
imp 20186 89
all 20187
imp 20188 89
imp 394 20189
imp 20179 20190
all 20191
imp 1230 449
all 20193
imp 20194 89
all 20195
imp 20196 89
imp 97 20197
ind 20179
* 6 112
s 20200
* 20201 1
* 318 0
s 20203
= 20202 20204
imp 20205 89
all 20206
imp 20207 89
imp 1230 20208
all 20209
spec 20195 0 2473
spec 181 1 2473
imp 97 186
imp 752 20213
all 15036
spec 125 193 2473
spec 20215 0 20216
spec 20214 1 20217
mp 1230 20218 2473
mp 97 20219 6680
mp 180 20212 20220
intro 20221
dne 20222
intro 20223
gen 20224
mp 20210 20211 20225
intro 20226
intro 20227
mp 20198 20199 20228
spec 17390 5 17391
mp 102 20230 17393
mp 394 20231 2473
mp 204 2473 20232
* 16882 17
s 20234
= 18140 20235
imp 20236 89
all 20237
imp 20238 89
imp 4757 20239
all 20240
imp 20241 89
all 20242
imp 20243 89
* 399 5
= 20245 18322
imp 20246 89
all 20247
imp 20248 89
imp 20249 89
all 20250
* 529 5
= 20252 18333
imp 20253 89
all 20254
imp 20255 89
imp 20256 89
all 20257
imp 20258 89
imp 4363 20259
imp 8115 20260
imp 16880 20261
imp 16873 20262
imp 16459 16930
imp 244 20264
all 20265
* 700 5
s 18358
= 20267 20268
imp 20269 89
all 20270
imp 20271 89
imp 20272 89
all 20273
imp 20274 89
imp 394 20275
imp 6774 20276
imp 20266 20277
imp 16926 20278
all 20279
= 231 534
imp 20281 89
all 20282
imp 20283 89
= 59 705
imp 20285 89
all 20286
imp 20287 89
imp 378 20288
imp 244 20289
all 20290
* 789 5
* 4695 1
s 20293
= 20292 20294
imp 20295 89
all 20296
imp 20297 89
imp 20298 89
all 20299
imp 20300 89
imp 394 20301
imp 390 20302
imp 20291 20303
imp 20284 20304
all 20305
all 20306
spec 415 112 2473
spec 20307 17 20308
spec 20280 17 20309
spec 20263 5 20310
mp 374 20311 2473
mp 386 20312 2473
mp 4353 20313 4355
mp 811 20314 2473
= 7 578
imp 20316 89
all 20317
imp 20318 89
* 18451 17
s 20320
= 18483 20321
imp 20322 89
all 20323
imp 20324 89
imp 20319 20325
all 20326
imp 20327 89
all 20328
imp 20329 89
= 7 844
imp 20331 89
all 20332
imp 20333 89
* 17143 1
* 17174 17
s 20336
= 20335 20337
imp 20338 89
all 20339
imp 20340 89
imp 20334 20341
all 20342
imp 20343 89
all 20344
imp 20345 89
* 127 20321
+ 20347 17
* 18451 20348
s 20349
= 18483 20350
imp 20351 89
all 20352
imp 20353 89
imp 20319 20354
all 20355
* 17 18322
+ 20357 1
spec 20344 20358 2473
* 789 1
= 20360 5
imp 20361 89
all 20362
imp 20363 89
s 18556
* 18189 20365
* 112 20365
+ 20367 5
* 16882 20368
s 20369
= 1 20350
* 18451 1
s 20372
* 127 20373
+ 20374 1
* 18451 20375
s 20376
* 18453 20373
= 20377 20378
* 17174 1
s 20380
* 5 20381
+ 20382 1
* 17174 20383
s 20384
* 17174 5
s 20386
* 20387 20381
= 20385 20388
all 20389
spec 426 16882 2473
spec 20390 112 20391
spec 20379 5 20392
refl 20370
law 20394
subst 20371 20370 20366 20393 20395
imp 7029 89
* 18453 20321
= 18483 20398
imp 20399 89
all 20400
imp 20401 89
* 17174 379
s 20403
= 20360 20404
imp 20405 89
all 20406
imp 20407 89
* 20404 5
= 20360 20409
imp 20410 89
all 20411
imp 20412 89
imp 20408 20413
= 18403 17
imp 20415 89
all 20416
imp 20417 89
= 18403 69
imp 20419 89
all 20420
imp 20421 89
imp 20418 20422
all 20423
* 193 527
s 20425
spec 264 20426 2473
spec 20424 18189 20427
spec 20414 20365 20428
= 7 379
imp 20430 89
all 20431
imp 20432 89
= 20335 20404
imp 20434 89
all 20435
imp 20436 89
imp 18480 20437
spec 20438 1 2473
spec 209 127 18079
spec 267 1 2473
spec 266 127 20441
mp 20319 20442 2473
mp 7495 20440 20443
mp 20397 20444 2473
mp 20433 20439 20445
mp 18487 20429 20446
mp 20402 2473 20447
intro 20448
* 17174 112
s 20450
* 20404 20451
= 20335 20452
imp 20453 89
all 20454
imp 20455 89
subst 4622 1 127 2473 4752
* 844 705
s 20458
* 20459 1
= 20460 5
imp 20461 89
all 20462
imp 20463 89
* 20365 18189
= 1 20398
* 18453 1
* 1 18453
= 20467 20468
spec 66 18189 2473
spec 20469 20365 20470
refl 20366
law 20472
subst 20466 20366 20465 20471 20473
* 16028 1
= 20475 20321
imp 20476 89
all 20477
imp 20478 89
= 20460 20451
imp 20480 89
all 20481
imp 20482 89
* 20451 5
= 20460 20484
imp 20485 89
all 20486
imp 20487 89
imp 20483 20488
* 938 794
s 20490
* 20491 1
= 20492 17
imp 20493 89
all 20494
imp 20495 89
= 20492 69
imp 20497 89
all 20498
imp 20499 89
imp 20496 20500
all 20501
spec 264 15999 2473
spec 20502 20365 20503
spec 20489 18189 20504
* 15999 17
= 20506 20365
spec 20477 17 2473
mp 20507 20508 2473
intro 20509
mp 20479 20505 20510
subst 20464 20465 20366 20474 20511
subst 20456 127 1 20457 20512
mp 20402 2473 20513
intro 20514
mp 20397 20449 20515
intro 20516
dne 20517
subst 20364 20366 20370 20396 20518
intro 20519
gen 20520
mp 20356 20359 20521
intro 20522
mp 20346 2473 20523
intro 20524
gen 20525
mp 20248 2473 20526
intro 20527
dne 20528
mp 20330 2473 20529
intro 20530
gen 20531
mp 20251 20315 20532
intro 20533
dne 20534
mp 20244 2473 20535
intro 20536
gen 20537
mp 20177 20233 20538
intro 20539
dne 20540
intro 20541
intro 20542
gen 20543
mp 20192 20229 20544
mp 20180 20184 20545
intro 20546
intro 20547
gen 20548
gen 20549
mp 458 20173 20550
intro 20551
s 148
* 17 20553
+ 20554 5
* 112 20555
s 20556
= 20557 1
* 17 17
* 5 20559
* 1 20560
+ 4189 3867
+ 20561 20562
+ 51 20563
s 363
* 20565 20553
= 1 20566
= 20566 1
+ 51 3867
+ 51 4189
* 20569 20570
+ 51 8845
+ 51 4176
* 20572 20573
= 20574 1
+ 20561 3867
+ 20570 20576
* 5 19297
+ 20578 8845
+ 20573 20579
= 20580 1
+ 4189 20576
+ 51 20582
+ 4176 20579
+ 51 20584
= 20585 231
+ 20578 1
+ 4176 20587
+ 4176 1
+ 20578 20589
= 20588 20590
+ 11595 8
+ 11595 1
+ 5 20593
= 20592 20594
all 20595
spec 34 4189 2473
spec 20596 20561 20597
spec 20591 3867 20598
refl 20583
law 20600
subst 20586 20582 20563 20599 20601
+ 20573 1
+ 51 20589
= 20603 20604
spec 5839 4189 5840
spec 20605 20576 20606
subst 20581 20583 20564 20602 20607
* 51 20570
* 3867 20570
+ 20609 20610
* 51 20573
* 8845 20573
+ 20612 20613
= 20614 1
+ 20570 20610
+ 20573 20613
= 20617 20603
= 20613 1
+ 3867 20561
+ 8845 1
+ 1 8845
= 20621 20622
spec 15 3867 2473
spec 20623 20561 20624
* 3867 4189
+ 19589 20626
* 8845 51
* 8845 4176
+ 20628 20629
= 20630 1
+ 3867 20626
+ 8845 20629
= 20633 20621
= 20629 1
* 1 20559
* 5 20636
* 5 19296
* 17 20638
= 20639 1
* 64 20559
spec 4183 20559 4185
* 59 20559
* 69 19296
* 1 19296
= 20644 20645
refl 20643
law 20647
subst 20646 59 64 4192 20648
= 1 20644
spec 84 20559 12321
subst 20650 20643 20637 20651 20648
subst 20640 20643 20641 20649 20652
subst 20640 20641 20561 20642 20653
* 17 4189
* 5 20655
* 112 4176
* 17 20657
= 20658 70
= 20657 1
* 4189 17
* 4176 1
* 5 253
= 20662 20663
spec 85 17 4184
spec 20664 17 20665
* 70 17
* 148 112
= 20668 8877
spec 8900 1 8901
refl 20667
law 20671
subst 20669 70 4189 20670 20672
= 1 20668
spec 19529 1 19530
spec 8868 17 20675
subst 20674 20667 20655 20676 20672
subst 20660 20667 20661 20673 20677
subst 20660 20661 20636 20666 20678
refl 20656
law 20680
subst 20659 20655 20636 20679 20681
spec 8911 4189 8912
subst 20635 20656 20637 20682 20683
subst 20635 20637 20561 20654 20684
refl 20632
law 20686
subst 20634 20626 20561 20685 20687
+ 1 20629
= 20630 20689
spec 53 3867 2473
refl 20627
law 20692
subst 20690 19589 3867 20691 20693
subst 20631 20632 20620 20688 20694
* 8845 231
+ 20628 8909
= 20696 20697
* 19316 8
* 19316 5
+ 20700 19523
= 20699 20701
all 20702
spec 74 3867 2473
spec 20703 51 20704
spec 20698 4189 20705
subst 20619 20627 20620 20695 20706
subst 20619 20620 20576 20625 20707
refl 20616
law 20709
subst 20618 20610 20576 20708 20710
+ 1 20613
= 20614 20712
= 20612 1
* 51 4189
+ 16124 20715
* 51 4176
+ 16124 20717
= 20718 1
+ 51 20715
+ 51 20717
= 20721 231
spec 56 4189 2473
refl 20720
law 20724
subst 20722 20715 4189 20723 20725
+ 1 20717
= 20718 20727
refl 20716
law 20729
subst 20728 16124 51 16202 20730
subst 20719 20720 20570 20726 20731
* 51 231
+ 16124 55
= 20733 20734
spec 12215 51 12216
spec 20735 4189 20736
subst 20714 20716 20570 20732 20737
refl 20611
law 20739
subst 20713 20609 20570 20738 20740
subst 20615 20616 20577 20711 20741
* 20572 1
+ 55 8909
= 20743 20744
spec 11005 3867 11006
spec 20745 20570 20746
subst 20575 20611 20577 20742 20747
subst 20575 20577 20564 20608 20748
* 20569 417
* 20572 20553
= 20751 20743
= 20553 1
+ 4189 51
+ 1 4176
= 20589 20755
spec 15 4189 2473
spec 20756 51 20757
s 4189
+ 4176 51
= 1 20760
= 20760 1
+ 4189 0
s 20763
+ 4176 0
s 20765
= 20766 193
add0 4189
law 20768
refl 20764
law 20770
subst 20767 20763 4189 20769 20771
addS 4189 0
law 20773
subst 20762 20764 20759 20772 20774
refl 20754
law 20776
subst 20761 20754 20759 20775 20777
= 20553 193
refl 417
law 20780
subst 20779 70 4189 20670 20781
subst 20753 20759 20754 20778 20782
subst 20753 20754 20570 20758 20783
refl 20750
law 20785
subst 20752 417 20570 20784 20786
* 1 20553
= 20566 20788
= 20565 1
+ 3867 51
spec 20623 51 20624
s 3867
+ 8845 51
= 1 20794
= 20794 1
+ 3867 0
s 20797
+ 8845 0
s 20799
= 20800 193
add0 3867
law 20802
refl 20798
law 20804
subst 20801 20797 3867 20803 20805
addS 3867 0
law 20807
subst 20796 20798 20793 20806 20808
refl 20791
law 20810
subst 20795 20791 20793 20809 20811
= 20565 193
refl 422
law 20814
subst 20813 69 3867 8902 20815
subst 20790 20793 20791 20812 20816
subst 20790 20791 20569 20792 20817
refl 423
law 20819
subst 20789 422 20569 20818 20820
subst 20568 20750 20571 20787 20821
subst 20568 20571 20564 20749 20822
subst 20567 423 20564 20823 20820
+ 20563 51
+ 4176 8845
+ 20578 20826
+ 20827 51
= 20828 1
+ 51 20562
+ 20561 20830
+ 20578 231
+ 51 20587
= 20832 20833
* 17 19319
+ 20835 8
+ 20835 1
+ 5 20837
= 20836 20838
all 20839
spec 34 20561 2473
spec 20840 51 20841
spec 20834 20562 20842
+ 20562 51
+ 20561 20844
+ 20826 51
+ 20578 20846
= 20847 20587
= 20846 1
+ 4189 20569
+ 4176 231
= 20851 20604
spec 20596 51 20597
spec 20852 3867 20853
+ 4189 20791
+ 4176 20794
= 20856 20589
refl 20855
law 20858
subst 20857 20791 20569 20792 20859
+ 20826 1
+ 4176 20621
= 20861 20862
+ 11595 5
+ 20864 1
= 20865 20592
all 20866
spec 23 4189 2473
spec 20867 3867 20868
spec 20863 51 20869
subst 20849 20855 20850 20860 20870
subst 20849 20850 20830 20854 20871
refl 20845
law 20873
subst 20848 20844 20830 20872 20874
+ 20827 1
+ 20578 20861
= 20876 20877
+ 20835 5
+ 20879 1
= 20880 20836
all 20881
spec 23 20561 2473
spec 20882 20562 20883
spec 20878 51 20884
subst 20829 20845 20831 20875 20885
subst 20829 20831 20564 20843 20886
s 20563
= 1 20828
+ 20563 0
s 20890
+ 20827 0
s 20892
= 20893 193
add0 20563
law 20895
refl 20891
law 20897
subst 20894 20890 20563 20896 20898
addS 20563 0
law 20900
subst 20829 20891 20888 20899 20901
refl 20825
law 20903
subst 20889 20825 20888 20902 20904
= 20557 193
= 20556 1
* 1 3867
+ 20908 5
+ 1 20909
* 17 20910
* 5 8845
+ 20912 17
+ 5 20913
* 112 20914
= 20915 1
* 17 20909
+ 70 20917
* 112 20913
+ 148 20919
= 20920 1
+ 4189 20917
+ 4176 20919
= 20923 20589
= 20919 1
* 17 20908
+ 20926 69
* 112 20912
+ 20928 363
= 20929 1
+ 20561 69
+ 20578 363
= 20932 20587
refl 20931
law 20934
subst 20933 69 3867 8902 20935
+ 1 363
= 20929 20937
= 20928 1
* 17 3867
* 1 20940
* 5 19945
= 20942 59
= 19945 1
* 3867 17
spec 8911 17 8912
* 69 17
= 19951 8877
refl 20947
law 20949
subst 20948 69 3867 8902 20950
= 1 19951
* 363 1
* 112 70
= 20953 20954
spec 19529 5 19530
spec 20955 17 20956
subst 20952 20947 20940 20957 20950
subst 20944 20947 20945 20951 20958
subst 20944 20945 20560 20946 20959
refl 20941
law 20961
subst 20943 20940 20560 20960 20962
* 4189 3867
spec 20664 3867 20665
* 70 3867
* 148 8845
= 20967 19295
refl 20966
law 20969
subst 20968 70 4189 20670 20970
= 1 20967
spec 8868 3867 20675
subst 20972 20966 20926 20973 20970
subst 20939 20966 20964 20971 20974
subst 20939 20964 20941 20965 20975
subst 20939 20941 20561 20963 20976
refl 20927
law 20978
subst 20938 20926 20561 20977 20979
subst 20930 20931 20576 20936 20980
+ 20912 1
* 112 20982
+ 20928 253
= 20983 20984
spec 19496 20908 19497
spec 20985 5 20986
subst 20925 20927 20576 20981 20987
refl 20922
law 20989
subst 20924 20917 20576 20988 20990
+ 1 20919
= 20920 20992
refl 20918
law 20994
subst 20993 70 4189 20670 20995
subst 20921 20922 20582 20991 20996
spec 19496 1 19497
spec 12733 20909 20998
subst 20916 20918 20582 20997 20999
subst 20916 20582 20563 20599 21000
= 20556 253
= 20555 1
+ 20909 1
+ 20913 5
= 21005 1
+ 20908 13
+ 20912 8
+ 5 20982
= 21008 21009
* 17 19316
+ 21011 8
+ 21011 1
+ 5 21013
= 21012 21014
all 21015
spec 34 20908 2473
spec 21016 1 21017
spec 21010 5 21018
+ 20908 8
+ 20912 18
= 21021 20982
refl 21020
law 21023
subst 21022 8 13 5779 21024
+ 20913 1
+ 20912 25
= 21026 21027
+ 21011 5
+ 21029 1
= 21030 21012
all 21031
spec 23 20908 2473
spec 21032 5 21033
spec 21028 1 21034
subst 21006 21020 21007 21025 21035
subst 21006 21007 20910 21019 21036
= 20555 13
= 20554 1
* 5 20570
* 17 20573
= 21041 1
+ 5 20908
spec 5777 20908 5778
* 5 4189
+ 8747 21045
* 17 4176
+ 18724 21047
= 21048 1
+ 5 21045
+ 17 21047
= 21051 25
= 21047 1
* 64 17
spec 4183 17 4185
* 59 17
* 69 112
= 21057 8877
refl 21056
law 21059
subst 21058 59 64 4192 21060
= 1 21057
spec 84 17 12321
subst 21062 21056 21045 21063 21060
subst 21053 21056 21054 21061 21064
subst 21053 21054 20908 21055 21065
refl 21050
law 21067
subst 21052 21045 20908 21066 21068
+ 1 21047
= 21048 21070
refl 21046
law 21072
subst 21071 8747 5 18742 21073
subst 21049 21050 21043 21069 21074
spec 18749 4189 18750
subst 21042 21046 21043 21075 21076
subst 21042 21043 20909 21044 21077
= 20554 70
refl 418
law 21080
subst 21079 417 20570 20784 21081
subst 21039 21040 20909 21078 21082
refl 419
law 21084
subst 21038 418 20909 21083 21085
subst 21003 21004 20910 21037 21086
refl 420
law 21088
subst 21002 419 20910 21087 21089
subst 20907 20911 20563 21001 21090
refl 421
law 21092
subst 20906 420 20563 21091 21093
subst 20558 20888 20825 20905 21094
subst 20558 20825 20564 20887 21095
subst 20558 20564 423 20824 21096
gen 21097
gen 21098
gen 21099
mp 427 20552 21100
intro 21101
* 15438 5
* 15999 1
s 21104
= 21103 21105
imp 21106 89
all 21107
imp 21108 89
imp 21109 89
all 21110
imp 21111 89
= 58 379
imp 21113 89
all 21114
spec 16879 193 2473
spec 235 1 2473
mp 235 21116 21117
imp 650 186
imp 16760 21119
spec 20215 17 20216
spec 21120 112 21121
+ 193 5
= 21123 17
spec 436 5 2473
+ 6 17
= 21126 1
+ 51 13
+ 168 5
= 1 21129
= 21129 1
+ 51 17
+ 21132 5
= 21133 1
+ 51 18
= 21135 231
refl 5837
law 21137
subst 21136 8 13 5779 21138
+ 21132 1
+ 51 25
= 21140 21141
spec 5839 5 5840
spec 21142 1 21143
subst 21134 5837 21128 21139 21144
= 21129 13
= 168 1
+ 5 51
spec 5777 51 5778
+ 17 51
= 1 21150
= 21150 1
s 8519
s 8521
= 21154 193
refl 21153
law 21156
subst 21155 8519 5 8742 21157
addS 5 0
law 21159
subst 21152 21153 6 21158 21160
refl 21148
law 21162
subst 21151 21148 6 21161 21163
subst 21147 21148 5835 21149 21164
refl 7
law 21166
subst 21146 6 5835 21165 21167
subst 21131 5836 21128 21145 21168
subst 21130 7 21128 21169 21167
+ 231 5
spec 5839 1 5840
spec 5838 5 21172
= 21126 42
= 6 1
spec 15 1 2473
spec 14 51 21176
= 1 21148
= 21148 1
s 16211
= 21153 193
add0 1
law 21182
refl 21180
law 21184
subst 21181 16211 1 21183 21185
addS 1 0
law 21187
subst 21179 21180 193 21186 21188
refl 16229
law 21190
subst 21178 16229 193 21189 21191
subst 21175 16229 231 21177 21192
refl 21123
law 21194
subst 21174 193 231 21193 21195
subst 21127 21171 21128 21173 21196
subst 21127 21128 7 21170 21197
subst 21127 7 17 2473 21198
mp 21124 21125 21199
intro 21200
mp 438 21122 21201
mp 1770 21202 2473
mp 4363 21118 21203
* 17025 5
s 20475
= 21205 21206
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
all 21211
imp 21212 89
* 15438 1
* 15437 15437
* 15437 21215
s 21216
= 21214 21217
imp 21218 89
all 21219
= 231 15437
imp 21221 89
all 21222
imp 21223 89
spec 361 395 2473
spec 9695 379 9696
mp 9685 21226 9698
mp 16926 21227 2473
mp 21224 21225 21228
* 578 705
s 21230
* 21231 5
s 20460
= 21232 21233
imp 21234 89
all 21235
imp 21236 89
imp 21237 89
all 21238
imp 21239 89
* 576 17
* 576 17024
* 21241 21242
+ 21243 5
* 17025 21244
= 21245 21206
imp 21246 89
all 21247
imp 21248 89
* 298 15437
* 13659 21250
+ 21251 1
spec 21238 21252 2473
* 15438 21252
* 15999 21251
s 21255
= 21254 21256
spec 21247 21251 2473
= 21245 1
* 15438 21251
+ 21260 21214
* 17025 21243
+ 21262 21205
= 21263 1
+ 21260 21217
* 17024 17024
* 17024 21266
s 21267
+ 21262 21268
= 21269 1
* 528 21251
s 21271
+ 21260 21272
* 2062 21243
s 21274
+ 21262 21275
= 21276 1
+ 15438 528
* 21278 21251
s 21279
+ 17025 2062
* 21281 21243
s 21282
* 1 21243
s 21284
= 21283 21285
= 1 16028
= 16028 1
+ 298 168
* 21289 527
s 21290
+ 576 298
* 21292 534
s 21293
= 21294 1
+ 15437 528
s 21296
= 1 21281
+ 17025 1
+ 17024 1
s 21300
= 21299 21301
spec 11 15437 2473
spec 21302 528 21303
refl 21278
law 21305
subst 21298 21278 21297 21304 21306
= 21294 193
* 21292 1
+ 586 303
= 21309 21310
+ 578 5
* 21312 1
+ 9824 59
= 21313 21314
all 21315
spec 80 298 2473
spec 21316 168 21317
spec 21311 527 21318
refl 21291
law 21320
subst 21308 21290 21296 21319 21321
subst 21295 21297 21278 21307 21322
s 9494
= 16028 21324
s 1455
= 1 21292
addS 298 17
law 21328
refl 21289
law 21330
subst 21327 21289 21326 21329 21331
= 578 193
+ 576 112
= 1 21334
refl 1455
law 21336
subst 21335 1455 127 2473 21337
refl 576
law 21339
subst 21333 127 1455 21338 21340
subst 18876 21326 21289 21332 21341
refl 15999
law 21343
subst 21325 576 21289 21342 21344
subst 21288 21291 21278 21323 21345
subst 21287 15999 21278 21346 21344
refl 21280
law 21348
subst 21286 21278 15999 21347 21349
+ 21260 21271
s 21351
+ 21262 21274
s 21353
= 21354 193
= 1 21282
* 21281 1
* 17025 1
* 2062 1
+ 21358 21359
= 21357 21360
+ 21231 5
* 21362 1
* 21231 1
+ 21364 59
= 21363 21365
all 21366
spec 80 15438 2473
spec 21367 528 21368
spec 21361 21251 21369
refl 21279
law 21371
subst 21356 21279 21351 21370 21372
refl 21352
law 21374
subst 21355 21351 21279 21373 21375
addS 21260 21271
law 21377
subst 21277 21352 21280 21376 21378
subst 21277 21280 21256 21350 21379
+ 21262 193
= 21269 21381
= 1 21274
= 21274 1
* 168 13659
* 527 21250
* 21385 21386
* 534 21242
* 1 21388
= 21389 21267
* 298 21241
= 1 21391
= 21391 1
* 298 753
* 576 15205
= 21395 586
refl 21394
law 21397
subst 21396 753 527 2473 21398
+ 20912 4176
+ 3867 21400
+ 5 21401
= 1 21395
= 21395 1
+ 5 3867
* 5829 21405
* 5831 19299
= 21407 1
+ 21405 21400
+ 19299 1
+ 17 20621
= 21410 21411
spec 18631 3867 18632
spec 21412 21400 21413
* 51 21405
* 112 21405
+ 21415 21416
* 51 19299
* 127 19299
+ 21418 21419
= 21420 1
+ 21405 21416
+ 19299 21419
= 21423 21410
= 21419 1
+ 4176 20912
+ 1 11595
= 20593 21427
spec 15 4176 2473
spec 21428 20912 21429
* 112 3867
+ 148 21431
* 127 8845
+ 146 21433
= 21434 1
+ 4176 21431
+ 11595 21433
= 21437 20593
= 21433 1
* 5 363
* 17 13388
= 21441 70
refl 21440
law 21443
subst 21442 363 8845 19652 21444
* 4176 17
* 11595 1
* 17 12062
= 21447 21448
spec 8869 112 8870
spec 21449 17 21450
* 148 17
* 146 112
= 21453 8877
refl 21452
law 21455
subst 21454 148 4176 19984 21456
= 1 21453
* 146 1
* 127 70
= 21459 21460
spec 12047 5 12048
spec 21461 17 21462
subst 21458 21452 21431 21463 21456
subst 21439 21452 21446 21457 21464
subst 21439 21446 21440 21451 21465
subst 21439 21440 20912 21445 21466
refl 21436
law 21468
subst 21438 21431 20912 21467 21469
+ 1 21433
= 21434 21471
refl 21432
law 21473
subst 21472 148 4176 19984 21474
subst 21435 21436 21426 21470 21475
* 127 25
+ 146 12062
= 21477 21478
* 379 8
+ 8873 12098
= 21480 21481
all 21482
spec 74 112 2473
spec 21483 5 21484
spec 21479 3867 21485
subst 21425 21432 21426 21476 21486
subst 21425 21426 21400 21430 21487
refl 21422
law 21489
subst 21424 21416 21400 21488 21490
+ 1 21419
= 21420 21492
= 21418 1
* 51 3867
+ 734 21495
+ 10941 20029
= 21497 1
+ 5 21495
+ 17 20029
= 21500 25
spec 56 3867 2473
refl 21499
law 21503
subst 21501 21495 3867 21502 21504
+ 1 20029
= 21497 21506
refl 21496
law 21508
subst 21507 734 5 12371 21509
subst 21498 21499 21405 21505 21510
spec 20049 3867 20050
subst 21494 21496 21405 21511 21512
refl 21417
law 21514
subst 21493 21415 21405 21513 21515
subst 21421 21422 21409 21491 21516
spec 20144 21405 20145
subst 21408 21417 21409 21517 21518
subst 21408 21409 21402 21414 21519
* 5829 753
* 5831 15205
= 21522 20142
= 15205 1
* 21132 5
* 5829 17
= 21526 1
+ 734 69
+ 10941 363
= 21529 1
+ 5 69
+ 17 363
= 21532 25
refl 21531
law 21534
subst 21533 69 3867 8902 21535
= 21529 20937
refl 21528
law 21538
subst 21537 734 5 12371 21539
subst 21530 21531 21405 21536 21540
= 20123 20126
spec 11005 17 11006
spec 21542 5 21543
subst 21527 21528 21405 21541 21544
= 15205 4189
= 298 1
spec 16575 51 16576
= 1 5845
= 5845 1
= 5854 193
add0 17
law 21552
refl 21154
law 21554
subst 21551 8521 17 21553 21555
addS 17 0
law 21557
subst 21550 21154 168 21556 21558
refl 21150
law 21560
subst 21549 21150 168 21559 21561
subst 21547 21150 21132 21548 21562
refl 753
law 21564
subst 21546 168 21132 21563 21565
subst 21524 21525 21405 21545 21566
refl 21521
law 21568
subst 21523 753 21405 21567 21569
* 1 15205
= 21395 21571
subst 21572 298 5829 5869 21398
subst 21404 21521 21406 21570 21573
subst 21404 21406 21402 21520 21574
subst 21403 21394 21402 21575 21398
+ 5 4176
* 21132 21577
+ 17 11595
* 5829 21579
= 21580 1
+ 3867 20912
+ 21577 21582
+ 8845 21011
+ 21579 21584
= 21585 1
+ 4176 21582
+ 5 21587
+ 11595 21584
+ 17 21589
= 21590 25
= 21589 1
+ 3867 21426
+ 11595 21011
+ 8845 21594
= 21595 20621
refl 21593
law 21597
subst 21596 21426 21400 21430 21598
+ 11595 20621
+ 8845 20593
= 21600 21601
+ 11551 8
+ 11551 1
+ 5 21604
= 21603 21605
all 21606
spec 34 4176 2473
spec 21607 3867 21608
spec 21602 20912 21609
subst 21592 21593 21401 21599 21610
refl 21588
law 21612
subst 21591 21587 21401 21611 21613
+ 21579 1
+ 17 20593
= 21615 21616
spec 18631 4176 18632
spec 21617 21582 21618
subst 21586 21588 21402 21614 21619
* 51 21577
* 17 21577
+ 21621 21622
* 51 21579
* 112 21579
+ 21624 21625
= 21626 1
+ 21577 21622
+ 21579 21625
= 21629 21615
= 21625 1
+ 69 21047
* 112 11595
+ 363 21633
= 21634 1
+ 3867 21047
+ 8845 21633
= 21637 20621
= 21633 1
* 3867 112
spec 8911 112 8912
* 363 127
= 21642 4187
refl 21057
law 21644
subst 21643 69 3867 8902 21645
= 1 21642
spec 20955 112 20956
subst 21647 21057 21047 21648 21645
subst 21639 21057 21640 21646 21649
subst 21639 21640 20912 21641 21650
refl 21636
law 21652
subst 21638 21047 20912 21651 21653
+ 1 21633
= 21634 21655
refl 21632
law 21657
subst 21656 69 3867 8902 21658
subst 21635 21636 21582 21654 21659
* 112 25
+ 363 253
= 21661 21662
spec 19496 5 19497
spec 21663 4176 21664
subst 21631 21632 21582 21660 21665
refl 21628
law 21667
subst 21630 21622 21582 21666 21668
+ 1 21625
= 21626 21670
= 21624 1
+ 734 20717
* 51 11595
+ 10941 21674
= 21675 1
+ 5 20717
+ 17 21674
= 21678 25
spec 56 4176 2473
refl 21677
law 21681
subst 21679 20717 4176 21680 21682
+ 1 21674
= 21675 21684
refl 21673
law 21686
subst 21685 734 5 12371 21687
subst 21676 21677 21577 21683 21688
spec 20049 4176 20050
subst 21672 21673 21577 21689 21690
refl 21623
law 21692
subst 21671 21621 21577 21691 21693
subst 21627 21628 21583 21669 21694
spec 21542 21577 21543
subst 21581 21623 21583 21695 21696
subst 21581 21583 21402 21620 21697
* 21132 13659
* 5829 21241
= 21700 20123
= 21241 1
* 5829 5
* 5831 17
= 21704 1
+ 734 148
+ 10941 146
= 21707 1
+ 5 148
+ 17 146
= 21710 25
refl 21709
law 21712
subst 21711 148 4176 19984 21713
+ 1 146
= 21707 21715
refl 21706
law 21717
subst 21716 734 5 12371 21718
subst 21708 21709 21577 21714 21719
spec 20144 5 20145
subst 21705 21706 21577 21720 21721
= 21241 4189
refl 13659
law 21724
subst 21723 298 5829 5869 21725
subst 21702 21703 21577 21722 21726
refl 21699
law 21728
subst 21701 13659 21577 21727 21729
* 1 21241
= 21391 21731
refl 21385
law 21733
subst 21732 168 21132 21563 21734
subst 21393 21699 21578 21730 21735
subst 21393 21578 21402 21698 21736
subst 21393 21402 21394 21576 21737
subst 21393 21394 15437 21399 21738
subst 21392 21385 15437 21739 21734
* 17024 1
= 21741 21267
= 1 21388
= 21388 1
* 527 298
* 21745 15437
* 534 576
* 21747 17024
* 1 17024
= 21748 21749
spec 9508 298 9509
refl 21746
law 21752
subst 21750 21745 15437 21751 21753
= 1 21748
* 21747 1
* 534 586
= 21756 21757
spec 9539 298 9540
spec 21758 15437 21759
subst 21755 21746 21386 21760 21753
subst 21744 21746 21215 21754 21761
refl 21386
law 21763
subst 21743 21386 21215 21762 21764
refl 21216
law 21766
subst 21742 21215 21386 21765 21767
subst 21390 15437 21385 21740 21768
* 21241 1
* 2062 21770
* 21391 8826
= 21771 21772
* 5473 59
* 583 12586
= 21774 21775
all 21776
* 10916 59
* 1376 70
= 21778 21779
all 21780
all 21781
spec 369 168 2473
spec 21782 527 21783
spec 21777 13659 21784
spec 21773 21250 21785
subst 21384 21387 21216 21769 21786
refl 21271
law 21788
subst 21383 21271 21216 21787 21789
refl 21265
law 21791
subst 21382 21216 21271 21790 21792
subst 21270 21273 21256 21380 21793
+ 21262 1
= 21263 21795
refl 21261
law 21797
subst 21796 21214 21217 2473 21798
subst 21264 21265 21256 21794 21799
+ 21243 1
* 17025 21801
+ 21262 21358
= 21802 21803
* 21231 8
+ 21232 21364
= 21805 21806
all 21807
spec 74 15438 2473
spec 21808 21251 21809
spec 21804 1 21810
subst 21259 21261 21256 21800 21811
mp 21257 21258 21812
intro 21813
mp 21249 21253 21814
intro 21815
mp 21240 2473 21816
intro 21817
gen 21818
mp 21220 21229 21819
intro 21820
dne 21821
mp 21213 2473 21822
intro 21823
gen 21824
mp 21115 21204 21825
intro 21826
dne 21827
mp 21112 2473 21828
intro 21829
gen 21830
mp 393 2473 21831
intro 21832
dne 21833
intro 21834
intro 21835
intro 21836
intro 21837
gen 21838
gen 21839
gen 21840
gen 21841
mp 416 21102 21842
intro 21843
* 13388 69
= 21845 1
* 112 83
* 112 69
* 127 21848
= 21849 1
* 112 4182
* 146 148
= 1 21852
spec 21461 70 21462
refl 365
law 21855
subst 21853 365 21851 21854 21856
= 21849 12062
= 21848 1
* 17 148
= 1 21860
= 21860 1
= 21860 70
refl 4182
law 21864
subst 21863 70 4189 20670 21865
subst 21862 21045 20908 21066 21866
subst 21861 4182 20908 21867 21865
* 17 64
= 21431 1
* 1 69
= 21440 59
refl 21871
law 21873
subst 21872 69 3867 8902 21874
* 4189 5
spec 20664 5 20665
* 70 5
= 21452 4189
refl 21878
law 21880
subst 21879 70 4189 20670 21881
= 1 21452
spec 8868 5 20675
subst 21883 21878 21869 21884 21881
subst 21870 21878 21876 21882 21885
subst 21870 21876 21871 21877 21886
subst 21870 21871 20908 21875 21887
= 21848 253
refl 83
law 21890
subst 21889 59 64 4192 21891
subst 21859 21869 20908 21888 21892
subst 21859 20908 4182 21868 21893
refl 21847
law 21895
subst 21858 83 4182 21894 21896
subst 21850 21851 365 21857 21897
spec 19960 59 19961
subst 21846 21847 365 21898 21899
gen 21900
gen 21901
gen 21902
gen 21903
mp 370 21844 21904
intro 21905
spec 352 1 2473
mp 244 21907 2473
* 17 20559
s 21909
= 1403 21910
imp 21911 89
all 21912
imp 21913 89
s 59
* 6 21915
= 21916 356
spec 21912 21915 2473
s 64
* 193 21919
* 1 1
* 1 21921
s 21922
= 21920 21923
subst 8054 5 193 2473 8307
* 6 5
s 21926
* 15674 21927
= 21928 1
+ 21921 21922
+ 21921 21930
+ 21921 21931
+ 1 21932
+ 1 21933
+ 1 21934
+ 51 21935
+ 51 21936
* 193 193
* 193 21938
s 21939
* 6 6
* 6 21941
s 21942
= 1 21943
= 21943 1
+ 21936 51
+ 354 355
+ 354 21947
+ 354 21948
+ 5 21949
+ 5 21950
+ 5 21951
+ 51 21952
+ 21953 51
= 21954 1
+ 21935 51
+ 51 21956
+ 21952 51
+ 51 21958
= 21959 231
= 21958 1
+ 51 21934
+ 1 21962
spec 20079 21934 20081
+ 21934 51
+ 1 21965
+ 21951 51
+ 5 21967
= 21968 8
= 21967 1
+ 51 21933
+ 1 21971
spec 20079 21933 20081
+ 21933 51
+ 1 21974
+ 21950 51
+ 5 21976
= 21977 8
= 21976 1
+ 51 21932
+ 1 21980
spec 20079 21932 20081
+ 21932 51
+ 1 21983
+ 21949 51
+ 5 21985
= 21986 8
= 21985 1
+ 51 21931
+ 21921 21989
+ 354 231
+ 354 1
+ 51 21992
= 21991 21993
+ 20559 8
+ 20559 1
+ 5 21996
= 21995 21997
all 21998
spec 34 21921 2473
spec 21999 51 22000
spec 21994 21931 22001
+ 21931 51
+ 21921 22003
+ 21948 51
+ 354 22005
= 22006 21992
= 22005 1
+ 51 21930
+ 21921 22009
spec 21994 21930 22001
+ 21930 51
+ 21921 22012
+ 21947 51
+ 354 22014
= 22015 21992
= 22014 1
+ 51 21922
+ 21921 22018
spec 21994 21922 22001
+ 21922 51
+ 21921 22021
+ 355 51
+ 354 22023
= 22024 21992
+ 355 1
+ 1 355
= 22026 22027
spec 15 21922 2473
spec 22028 51 22029
refl 22022
law 22031
subst 22025 22021 22018 22030 22032
+ 21947 1
+ 354 22026
= 22034 22035
+ 20559 5
+ 22037 1
= 22038 21995
all 22039
spec 23 21921 2473
spec 22040 21922 22041
spec 22036 51 22042
subst 22017 22022 22019 22033 22043
subst 22017 22019 22009 22020 22044
refl 22013
law 22046
subst 22016 22012 22009 22045 22047
+ 21948 1
+ 354 22034
= 22049 22050
spec 22040 21930 22041
spec 22051 51 22052
subst 22008 22013 22010 22048 22053
subst 22008 22010 21989 22011 22054
refl 22004
law 22056
subst 22007 22003 21989 22055 22057
+ 21949 1
+ 354 22049
= 22059 22060
spec 22040 21931 22041
spec 22061 51 22062
subst 21988 22004 21990 22058 22063
subst 21988 21990 21980 22002 22064
refl 21984
law 22066
subst 21987 21983 21980 22065 22067
+ 21950 1
+ 5 22059
= 22069 22070
spec 22 21932 18672
spec 22071 51 22072
subst 21979 21984 21981 22068 22073
subst 21979 21981 21971 21982 22074
refl 21975
law 22076
subst 21978 21974 21971 22075 22077
+ 21951 1
+ 5 22069
= 22079 22080
spec 22 21933 18672
spec 22081 51 22082
subst 21970 21975 21972 22078 22083
subst 21970 21972 21962 21973 22084
refl 21966
law 22086
subst 21969 21965 21962 22085 22087
+ 21952 1
+ 5 22079
= 22089 22090
spec 22 21934 18672
spec 22091 51 22092
subst 21961 21966 21963 22088 22093
subst 21961 21963 21936 21964 22094
refl 21957
law 22096
subst 21960 21956 21936 22095 22097
+ 21953 1
+ 51 22089
= 22099 22100
spec 5839 21935 5840
spec 22101 51 22102
subst 21955 21957 21937 22098 22103
s 21936
= 1 21954
+ 21936 0
s 22107
+ 21953 0
s 22109
= 22110 193
add0 21936
law 22112
refl 22108
law 22114
subst 22111 22107 21936 22113 22115
addS 21936 0
law 22117
subst 21955 22108 22105 22116 22118
refl 21946
law 22120
subst 22106 21946 22105 22119 22121
= 21943 193
= 21942 1
+ 1 21921
+ 1 22125
+ 51 22126
* 231 22127
+ 5 354
+ 5 22129
+ 51 22130
* 5835 22131
= 22132 1
+ 1 21931
+ 22127 22134
+ 5 21948
+ 22131 22136
= 22137 1
+ 22126 22134
+ 51 22139
+ 22130 22136
+ 51 22141
= 22142 231
= 22141 1
+ 22125 22134
+ 1 22145
+ 22129 22136
+ 5 22147
= 22148 8
= 22147 1
+ 21921 22134
+ 1 22151
+ 354 22136
+ 5 22153
= 22154 8
+ 354 8
+ 5 21992
= 22156 22157
spec 21999 1 22000
spec 22158 21931 22159
refl 22152
law 22161
subst 22155 22151 21933 22160 22162
+ 22129 1
= 22164 22157
spec 22 21921 18672
spec 22165 22134 22166
subst 22150 22152 21934 22163 22167
refl 22146
law 22169
subst 22149 22145 21934 22168 22170
+ 22130 1
+ 5 22164
= 22172 22173
spec 22 22125 18672
spec 22174 22134 22175
subst 22144 22146 21935 22171 22176
refl 22140
law 22178
subst 22143 22139 21935 22177 22179
+ 22131 1
+ 51 22172
= 22181 22182
spec 5839 22126 5840
spec 22183 22134 22184
subst 22138 22140 21936 22180 22185
* 51 22127
* 1 22127
+ 22187 22188
* 51 22131
* 5 22131
+ 22190 22191
= 22192 1
+ 22127 22188
+ 22131 22191
= 22195 22181
= 22191 1
* 1 22126
+ 52 22198
* 5 22130
+ 8747 22200
= 22201 1
+ 1 22198
+ 5 22200
= 22204 8
= 22200 1
* 1 22125
+ 21921 22207
* 5 22129
+ 354 22209
= 22210 21992
* 5 8
+ 354 59
= 22212 22213
spec 73 1 18770
spec 22214 21921 22215
refl 22208
law 22217
subst 22211 22207 21930 22216 22218
spec 22214 22125 22215
subst 22206 22208 21931 22219 22220
refl 22203
law 22222
subst 22205 22198 21931 22221 22223
+ 1 22200
= 22201 22225
refl 22199
law 22227
subst 22226 52 1 8750 22228
subst 22202 22203 22134 22224 22229
spec 18784 22126 18785
subst 22197 22199 22134 22230 22231
refl 22194
law 22233
subst 22196 22188 22134 22232 22234
+ 1 22191
= 22192 22236
= 22190 1
* 51 22126
+ 16124 22239
* 51 22130
+ 16124 22241
= 22242 1
+ 51 22239
+ 51 22241
= 22245 231
= 22241 1
* 51 22125
+ 55 22248
* 51 22129
+ 734 22250
= 22251 1
+ 1 22248
+ 5 22250
= 22254 8
= 22250 1
* 51 21921
+ 55 22257
* 51 354
+ 734 22259
= 22260 1
+ 1 22257
+ 5 22259
= 22263 8
spec 56 21921 2473
refl 22262
law 22266
subst 22264 22257 21921 22265 22267
+ 1 22259
= 22260 22269
refl 22258
law 22271
subst 22270 55 1 12752 22272
subst 22261 22262 22125 22268 22273
spec 12215 1 12216
spec 12214 21921 22275
subst 22256 22258 22125 22274 22276
refl 22253
law 22278
subst 22255 22248 22125 22277 22279
+ 1 22250
= 22251 22281
refl 22249
law 22283
subst 22282 55 1 12752 22284
subst 22252 22253 22126 22280 22285
spec 12214 22125 22275
subst 22247 22249 22126 22286 22287
refl 22244
law 22289
subst 22246 22239 22126 22288 22290
+ 1 22241
= 22242 22292
refl 22240
law 22294
subst 22293 16124 51 16202 22295
subst 22243 22244 22127 22291 22296
spec 20735 22126 20736
subst 22238 22240 22127 22297 22298
refl 22189
law 22300
subst 22237 22187 22127 22299 22301
subst 22193 22194 22135 22235 22302
spec 11005 1 11006
spec 11004 22127 22304
subst 22133 22189 22135 22303 22305
subst 22133 22135 21936 22186 22306
* 231 21938
* 5835 21941
= 22309 11002
= 21941 1
* 231 231
* 5835 5835
= 22313 1
+ 231 22125
spec 5838 22125 21172
* 1 231
+ 20733 22317
* 51 5835
* 5 5835
+ 22319 22320
= 22321 1
+ 231 22317
+ 5835 22320
= 22324 5836
= 22320 1
+ 52 21921
+ 8747 354
+ 1 354
= 22328 22329
refl 22327
law 22331
subst 22330 52 1 8750 22332
spec 18784 1 18785
subst 22326 22327 22125 22333 22334
refl 22323
law 22336
subst 22325 22317 22125 22335 22337
+ 1 22320
= 22321 22339
= 22319 1
+ 16124 734
= 22342 1
+ 51 55
+ 51 734
= 22345 231
refl 22344
law 22347
subst 22346 55 1 12752 22348
+ 1 734
= 22342 22350
refl 20734
law 22352
subst 22351 16124 51 16202 22353
subst 22343 22344 231 22349 22354
spec 20735 1 20736
subst 22341 20734 231 22355 22356
refl 22318
law 22358
subst 22340 20733 231 22357 22359
subst 22322 22323 22315 22338 22360
spec 11004 231 22304
subst 22314 22318 22315 22361 22362
subst 22314 22315 22127 22316 22363
* 231 193
* 5835 6
= 22366 11002
refl 22365
law 22368
subst 22367 193 231 21193 22369
* 1 6
= 21941 22371
refl 21938
law 22373
subst 22372 193 231 21193 22374
subst 22311 22365 22312 22370 22375
subst 22311 22312 22127 22364 22376
refl 22308
law 22378
subst 22310 21938 22127 22377 22379
* 1 21941
= 21942 22381
refl 21939
law 22383
subst 22382 193 231 21193 22384
subst 22124 22308 22128 22380 22385
subst 22124 22128 21936 22307 22386
refl 21940
law 22388
subst 22123 21939 21936 22387 22389
subst 21945 22105 21946 22122 22390
subst 21945 21946 21937 22104 22391
subst 21944 21940 21937 22392 22389
+ 51 231
+ 51 22125
* 22394 22395
+ 51 5835
+ 51 22129
* 22397 22398
= 22399 1
+ 1 22134
+ 51 22401
+ 22395 22402
+ 5 22136
+ 51 22404
+ 22398 22405
= 22406 1
+ 22125 22402
+ 51 22408
+ 22129 22405
+ 51 22410
= 22411 231
= 22410 1
+ 21921 22402
+ 1 22414
+ 354 22405
+ 5 22416
= 22417 8
= 22416 1
+ 21921 22401
+ 51 22420
+ 354 22404
+ 51 22422
= 22423 231
= 22422 1
spec 22158 22134 22159
subst 22425 22152 21934 22163 22426
refl 22421
law 22428
subst 22424 22420 21934 22427 22429
spec 21994 22401 22001
subst 22419 22421 21962 22430 22431
refl 22415
law 22433
subst 22418 22414 21962 22432 22434
spec 22165 22402 22166
subst 22413 22415 21963 22435 22436
subst 22413 21963 21936 21964 22437
refl 22409
law 22439
subst 22412 22408 21936 22438 22440
+ 22398 1
+ 51 22164
= 22442 22443
spec 5839 22125 5840
spec 22444 22402 22445
subst 22407 22409 21937 22441 22446
* 51 22395
* 231 22395
+ 22448 22449
* 51 22398
* 5835 22398
+ 22451 22452
= 22453 1
+ 22395 22449
+ 22398 22452
= 22456 22442
= 22452 1
+ 1 21930
+ 22395 22459
+ 5 21947
+ 22398 22461
= 22462 1
+ 22125 22459
+ 51 22464
+ 22129 22461
+ 51 22466
= 22467 231
= 22466 1
+ 21921 22459
+ 1 22470
+ 354 22461
+ 5 22472
= 22473 8
spec 22158 21930 22159
refl 22471
law 22476
subst 22474 22470 22134 22475 22477
spec 22165 22459 22166
subst 22469 22471 22401 22478 22479
refl 22465
law 22481
subst 22468 22464 22401 22480 22482
spec 22444 22459 22445
subst 22463 22465 22402 22483 22484
* 1 22395
+ 22448 22486
* 5 22398
+ 22451 22488
= 22489 1
+ 22395 22486
+ 22398 22488
= 22492 22442
= 22488 1
+ 52 22207
+ 8747 22209
= 22496 1
+ 1 22207
+ 5 22209
= 22499 8
refl 22498
law 22501
subst 22500 22207 21930 22216 22502
+ 1 22209
= 22496 22504
refl 22495
law 22506
subst 22505 52 1 8750 22507
subst 22497 22498 22459 22503 22508
spec 18784 22125 18785
subst 22494 22495 22459 22509 22510
refl 22491
law 22512
subst 22493 22486 22459 22511 22513
+ 1 22488
= 22489 22515
= 22451 1
+ 16124 22248
+ 16124 22250
= 22519 1
+ 51 22248
+ 51 22250
= 22522 231
refl 22521
law 22524
subst 22523 22248 22125 22277 22525
= 22519 22281
refl 22518
law 22528
subst 22527 16124 51 16202 22529
subst 22520 22521 22395 22526 22530
spec 20735 22125 20736
subst 22517 22518 22395 22531 22532
refl 22487
law 22534
subst 22516 22448 22395 22533 22535
subst 22490 22491 22460 22514 22536
spec 11004 22395 22304
subst 22458 22487 22460 22537 22538
subst 22458 22460 22402 22485 22539
refl 22455
law 22541
subst 22457 22449 22402 22540 22542
+ 1 22452
= 22453 22544
refl 22450
law 22546
subst 22545 22448 22395 22533 22547
subst 22454 22455 22403 22543 22548
* 22397 1
+ 55 11002
= 22550 22551
spec 11005 231 11006
spec 22552 22395 22553
subst 22400 22450 22403 22549 22554
subst 22400 22403 21937 22447 22555
* 193 1
s 22557
* 22394 22558
* 22397 21927
= 22560 22550
= 21927 1
+ 22125 51
+ 22129 51
= 22564 1
+ 51 21921
+ 1 22566
spec 20079 21921 20081
+ 21921 51
+ 1 22569
+ 354 51
+ 5 22571
= 22572 8
= 21992 22329
spec 15 21921 2473
spec 22574 51 22575
refl 22570
law 22577
subst 22573 22569 22566 22576 22578
spec 22165 51 22166
subst 22565 22570 22567 22579 22580
subst 22565 22567 22395 22568 22581
s 22125
= 1 22564
+ 22125 0
s 22585
+ 22129 0
s 22587
= 22588 193
add0 22125
law 22590
refl 22586
law 22592
subst 22589 22585 22125 22591 22593
addS 22125 0
law 22595
subst 22565 22586 22583 22594 22596
refl 22563
law 22598
subst 22584 22563 22583 22597 22599
= 21927 193
= 21926 1
* 231 1
* 5835 5
= 22604 1
+ 55 21921
+ 734 354
= 22607 22329
refl 22606
law 22609
subst 22608 55 1 12752 22610
spec 11004 1 22304
subst 22605 22606 22125 22611 22612
= 21926 64
refl 22557
law 22615
subst 22614 193 231 21193 22616
subst 22602 22603 22125 22613 22617
refl 22558
law 22619
subst 22601 22557 22125 22618 22620
subst 22562 22583 22563 22600 22621
subst 22562 22563 22395 22582 22622
refl 22559
law 22624
subst 22561 22558 22395 22623 22625
* 1 21927
= 21928 22627
s 193
= 15674 1
+ 231 51
+ 5835 51
= 22632 1
+ 51 16229
+ 51 21148
= 22635 231
refl 22634
law 22637
subst 22636 16229 231 21177 22638
spec 5838 51 21172
subst 22633 22634 22394 22639 22640
s 231
= 1 22632
+ 231 0
s 22644
+ 5835 0
s 22646
= 22647 193
add0 231
law 22649
refl 22645
law 22651
subst 22648 22644 231 22650 22652
addS 231 0
law 22654
subst 22633 22645 22642 22653 22655
refl 22631
law 22657
subst 22643 22631 22642 22656 22658
= 15674 193
refl 22629
law 22661
subst 22660 193 231 21193 22662
subst 22630 22642 22631 22659 22663
subst 22630 22631 22394 22641 22664
* 22629 22558
refl 22666
law 22667
subst 22628 22629 22394 22665 22668
subst 21929 22559 22396 22626 22669
subst 21929 22396 21937 22556 22670
subst 21929 21937 21940 22393 22671
subst 21924 193 5 21925 22672
mp 21917 21918 22673
intro 22674
mp 21914 2473 22675
intro 22676
gen 22677
mp 196 21908 22678
intro 22679
dne 22680
intro 22681
gen 22682
mp 362 21906 22683
intro 22684
spec 8781 1 8782
mp 244 22686 2473
mp 6674 22687 6716
intro 22688
mp 192 6728 22689
intro 22690
gen 22691
mp 353 22685 22692
intro 22693
imp 331 89
all 22695
= 17411 17
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 631 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
* 193 5
spec 315 22707 2473
spec 22706 17 22708
imp 639 89
all 22710
imp 22711 89
spec 22710 1 2473
imp 17418 639
* 396 1
+ 22715 5
= 22716 527
imp 22717 89
all 22718
imp 22719 89
imp 22720 89
imp 15170 22721
imp 22722 89
imp 22723 15179
all 22724
= 324 534
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
imp 322 22730
imp 22731 89
= 534 333
imp 22733 89
all 22734
imp 22735 89
imp 22736 89
imp 322 22737
imp 22738 89
imp 22732 22739
all 22740
all 22741
spec 344 112 2473
spec 22742 17 22743
spec 22725 5 22744
spec 22714 1 22745
mp 331 22746 2473
mp 340 22713 22747
intro 22748
mp 22712 2473 22749
intro 22750
gen 22751
mp 22696 22709 22752
intro 22753
dne 22754
gen 22755
gen 22756
gen 22757
mp 351 22694 22758
intro 22759
mp 330 2473 17545
intro 22761
dne 22762
mp 322 2473 22763
mp 328 2473 2473
intro 22765
intro 22766
mp 330 2473 22767
intro 22768
dne 22769
spec 479 1 2473
= 1 17558
subst 22772 324 127 2473 17566
subst 13622 324 333 17567 22773
mp 334 22771 22774
intro 22775
mp 481 2473 22776
intro 22777
gen 22778
mp 327 22770 22779
intro 22780
dne 22781
mp 337 22764 22782
intro 22783
intro 22784
gen 22785
gen 22786
gen 22787
gen 22788
mp 345 22760 22789
intro 22790
= 304 168
imp 22792 89
all 22793
imp 22794 89
imp 22795 89
imp 302 22796
imp 22797 89
imp 22798 89
all 22799
imp 22800 89
imp 314 22801
all 22802
= 7 168
imp 22804 89
all 22805
imp 22806 89
+ 1403 5
= 22808 0
imp 22809 89
all 22810
imp 22811 89
imp 22812 89
imp 22807 22813
imp 22814 89
imp 22815 89
all 22816
imp 22817 89
ind 314
+ 58 0
= 22820 0
imp 22821 89
all 22822
imp 22823 89
imp 22824 89
imp 235 22825
imp 22826 89
spec 22816 0 2473
mp 235 2473 21117
* 193 0
+ 22830 0
= 22831 0
spec 22822 0 2473
* 6 0
+ 22834 0
= 22835 1
mul0 193
law 22837
add0 22830
law 22839
subst 22836 22830 0 22838 22840
mp 22832 22833 22841
intro 22842
mp 22824 22829 22843
intro 22844
mp 22827 22828 22845
intro 22846
mp 22818 22819 22847
+ 586 5
= 22849 298
imp 22850 89
all 22851
imp 22852 89
imp 22853 89
imp 4757 22854
imp 22855 89
imp 22856 89
all 22857
imp 22858 89
mp 308 2473 2473
intro 22860
intro 22861
mp 310 2473 22862
intro 22863
dne 22864
+ 9824 5
= 22866 576
imp 22867 89
all 22868
imp 22869 89
imp 22870 89
imp 20319 22871
imp 22872 89
imp 22873 89
all 22874
imp 22875 89
= 6 298
imp 22877 89
= 7377 576
imp 22879 89
all 22880
imp 22881 89
+ 586 168
= 22883 298
imp 22884 89
all 22885
imp 22886 89
imp 22887 89
imp 22882 22888
imp 22889 89
spec 22874 6 2473
imp 21147 89
imp 22892 7437
imp 14246 22893
spec 210 6 2473
spec 22894 298 22895
mp 16777 22896 2473
mp 22878 22897 2473
mp 22882 2473 22898
+ 303 6
= 22900 168
spec 22885 1 2473
+ 583 168
= 22903 1
s 304
s 17588
= 22906 193
refl 22905
law 22908
subst 22907 304 17 2473 22909
addS 303 5
law 22911
subst 22904 22905 168 22910 22912
mp 22901 22902 22913
intro 22914
mp 22887 22899 22915
intro 22916
mp 22890 22891 22917
intro 22918
mp 22876 2473 22919
intro 22920
+ 586 0
= 22922 298
imp 22923 89
all 22924
imp 22925 89
imp 22926 89
imp 9689 22927
imp 22928 89
spec 22874 0 2473
spec 235 112 2473
mp 9689 2473 22931
* 298 193
+ 22933 0
= 22934 168
spec 22924 193 2473
+ 17991 0
= 22937 1
+ 303 298
= 17836 1
+ 64 1
+ 64 168
= 22941 22942
= 1 576
= 1 168
refl 6
law 22946
subst 22945 6 298 2473 22947
refl 298
law 22949
subst 22944 298 6 22948 22950
+ 58 6
refl 22952
law 22953
subst 22943 6 298 22951 22954
subst 22940 22900 168 22913 22955
mulS 298 1
law 22957
add0 22933
law 22959
subst 22938 22933 22939 22958 22960
subst 22938 22939 168 22956 22961
mp 22935 22936 22962
intro 22963
mp 22926 22932 22964
intro 22965
mp 22929 22930 22966
intro 22967
mp 22876 2473 22968
intro 22969
mp 22878 22921 22970
intro 22971
dne 22972
mp 22876 2473 22973
intro 22974
gen 22975
mp 307 22865 22976
intro 22977
dne 22978
intro 22979
mp 310 2473 17727
intro 22981
dne 22982
mp 302 22980 22983
mp 22859 2473 22984
intro 22985
gen 22986
mp 313 2473 22987
intro 22988
dne 22989
intro 22990
gen 22991
mp 22803 22848 22992
gen 22993
mp 316 22791 22994
intro 22995
imp 7442 283
imp 244 22997
all 22998
imp 22999 287
imp 23000 89
imp 23001 89
imp 244 23002
imp 23003 89
imp 23004 89
all 23005
imp 23006 89
imp 295 23007
all 23008
imp 6647 283
imp 244 23010
all 23011
imp 23012 200
imp 23013 89
imp 23014 89
imp 244 23015
imp 23016 89
imp 23017 89
all 23018
imp 23019 89
ind 295
= 59 168
imp 23022 89
all 23023
imp 23024 89
imp 6647 23025
imp 244 23026
all 23027
imp 102 89
imp 23028 23029
imp 23030 89
imp 23031 89
imp 235 23032
imp 23033 89
spec 23018 193 2473
= 231 0
imp 23036 89
all 23037
imp 23038 89
spec 181 0 2473
imp 108 244
imp 240 23041
all 23042
spec 125 51 2473
spec 23043 1 23044
spec 23042 0 23045
mp 244 23046 2473
mp 6647 23047 2473
mp 23039 23040 23048
intro 23049
dne 23050
intro 23051
intro 23052
gen 23053
mp 23028 2473 23054
mp 102 23055 17393
intro 23056
mp 23031 22829 23057
intro 23058
mp 23034 23035 23059
intro 23060
mp 23020 23021 23061
= 8 576
imp 23063 89
all 23064
imp 23065 89
imp 23066 283
imp 244 23067
all 23068
imp 650 89
imp 23069 23070
imp 23071 89
imp 23072 89
imp 244 23073
imp 23074 89
imp 23075 89
all 23076
imp 23077 89
* 5 168
= 231 23079
imp 23080 89
all 23081
imp 23082 89
* 17 298
= 59 23084
imp 23085 89
all 23086
imp 23087 89
imp 7442 23088
imp 244 23089
all 23090
= 113 23079
imp 23092 89
all 23093
imp 23094 89
imp 23095 89
imp 23091 23096
imp 23097 89
imp 23098 89
imp 23083 23099
imp 23100 89
spec 23076 22371 2473
= 231 168
imp 23103 89
all 23104
imp 23105 89
spec 251 1 2473
spec 250 6 23107
mp 244 23108 2473
spec 235 5 2473
mp 23106 23109 23110
mp 23083 2473 23111
imp 22945 89
= 70 112
imp 23114 89
all 23115
imp 23116 89
= 70 148
imp 23118 89
all 23119
imp 23120 89
imp 23117 23121
spec 264 1 2473
spec 263 5 23123
spec 23122 168 23124
imp 378 431
imp 244 23126
spec 23127 1 2473
mp 244 23128 2473
spec 266 17 20441
spec 209 168 18079
mp 7442 23131 2473
mp 23113 23132 2473
mp 302 23130 23133
mp 279 23129 23134
mp 283 23125 23135
mp 23088 2473 23136
intro 23137
= 64 23079
spec 23086 5 2473
= 4189 23084
subst 4622 1 168 2473 4752
* 1 298
= 303 23143
spec 66 168 2473
spec 23144 5 23145
subst 23141 168 1 23142 23146
mp 23139 23140 23147
intro 23148
mp 23088 2473 23149
intro 23150
mp 23113 23138 23151
intro 23152
dne 23153
intro 23154
intro 23155
gen 23156
mp 23091 2473 23157
= 8 23079
imp 23159 89
all 23160
imp 23161 89
spec 16567 1 16568
spec 18232 22371 23163
mp 121 23164 2473
spec 274 1 2473
spec 273 6 23166
mp 23106 23167 23110
mp 23162 23165 23168
mp 23095 23158 23169
intro 23170
mp 23098 23112 23171
intro 23172
mp 23101 23102 23173
intro 23174
intro 23175
mp 121 2473 2473
intro 23177
intro 23178
mp 288 2473 23179
intro 23180
dne 23181
mp 121 23176 23182
intro 23183
mp 286 2473 2473
intro 23185
intro 23186
mp 288 2473 23187
intro 23188
dne 23189
mp 286 23184 23190
intro 23191
mp 289 2473 2473
intro 23193
intro 23194
mp 291 2473 23195
intro 23196
dne 23197
mp 289 23192 23198
intro 23199
mp 291 2473 16738
intro 23201
dne 23202
mp 244 23200 23203
intro 23204
mp 292 23205 2473
mp 23078 2473 23206
intro 23207
gen 23208
mp 294 2473 23209
intro 23210
dne 23211
intro 23212
gen 23213
mp 23009 23062 23214
gen 23215
mp 297 22996 23216
intro 23217
+ 18724 1
= 23219 69
imp 23220 89
all 23221
imp 23222 89
= 25 18724
imp 23224 89
all 23225
imp 23226 89
= 113 19482
imp 23228 89
all 23229
imp 23230 89
+ 19482 1
= 23232 5
imp 23233 89
all 23234
imp 23235 89
imp 23236 121
imp 23231 23237
spec 18233 8747 18234
spec 23238 59 23239
= 5 8747
spec 18086 8747 18087
= 1 18724
refl 8747
law 23244
subst 23243 8747 5 18742 23245
mp 23241 23242 23246
mp 23227 23240 23247
= 23232 148
imp 23249 89
all 23250
imp 23251 89
imp 244 23252
imp 4353 23253
= 147 19493
imp 23255 89
all 23256
imp 23257 89
imp 108 23258
imp 8115 23259
all 23260
= 2085 112
imp 23262 89
all 23263
imp 23264 89
+ 8848 1
= 23266 148
imp 23267 89
all 23268
imp 23269 89
imp 108 23270
imp 23265 23271
all 23272
all 23273
spec 157 5 2473
spec 23274 5 23275
spec 23261 51 23276
spec 23254 1 23277
mp 8491 23278 16771
mp 244 23279 2473
mp 23223 23248 23280
intro 23281
gen 23282
gen 23283
mp 275 23218 23284
intro 23285
+ 21150 1
= 23287 21148
imp 23288 89
all 23289
imp 23290 89
= 11077 18
imp 23292 89
all 23293
imp 23294 89
imp 23295 18230
all 23296
spec 166 5 2473
spec 23297 1 23298
spec 164 51 23299
= 169 21148
imp 23301 89
all 23302
imp 23303 89
= 23287 168
imp 23305 89
all 23306
imp 23307 89
+ 5845 1
= 23309 298
imp 23310 89
all 23311
imp 23312 89
= 23309 5
imp 23314 89
all 23315
imp 23316 89
imp 14246 23317
imp 23313 23318
+ 5850 1
= 23320 17
imp 23321 89
all 23322
imp 23323 89
= 23320 5
imp 23325 89
all 23326
imp 23327 89
imp 108 23328
imp 23324 23329
all 23330
spec 125 21148 2473
spec 23331 6 23332
spec 23319 16229 23333
= 21148 6
imp 21152 23317
spec 110 21148 2473
spec 23336 6 23337
subst 22945 6 5835 21165 22947
subst 21152 5835 6 23339 21149
mp 23335 23338 23340
mp 23308 23334 23341
= 7 21148
imp 23343 89
all 23344
imp 23345 89
= 680 168
imp 23347 89
all 23348
imp 23349 89
imp 186 14246
imp 23350 23351
spec 14251 193 14252
spec 23352 16229 23353
mp 173 23354 2473
= 193 16229
imp 21175 186
spec 110 193 2473
spec 23357 16229 23358
subst 21178 16229 231 21177 21191
subst 21175 231 16229 23360 21193
mp 23356 23359 23361
mp 23346 23355 23362
mp 23304 23342 23363
mp 23291 23300 23364
intro 23365
gen 23366
gen 23367
mp 268 23286 23368
intro 23369
= 12062 363
imp 23371 89
all 23372
imp 23373 89
* 112 64
= 23375 69
spec 23372 64 2473
* 127 3867
= 23378 1
* 253 5
* 19493 17
= 23381 4189
refl 23380
law 23383
subst 23382 253 17 2473 23384
= 1 23381
spec 12047 1 12048
spec 19528 5 23387
subst 23386 23380 23375 23388 23384
subst 23379 23380 69 23385 23389
mp 23376 23377 23390
intro 23391
mp 23374 2473 23392
intro 23393
gen 23394
mp 256 2473 23395
intro 23396
dne 23397
intro 23398
gen 23399
gen 23400
gen 23401
mp 265 23370 23402
intro 23403
+ 16124 1
= 23405 69
imp 23406 89
all 23407
imp 23408 89
= 231 16124
imp 23410 89
all 23411
imp 23412 89
= 23405 5
imp 23414 89
all 23415
imp 23416 89
imp 23417 244
imp 23413 23418
spec 23043 16124 23044
spec 23419 59 23420
= 51 16124
= 51 1
imp 23423 244
spec 110 51 2473
spec 23424 16124 23425
= 1 16124
refl 16124
law 23428
subst 23427 16124 51 16202 23429
mp 23422 23426 23430
mp 23413 23421 23431
= 23405 148
imp 23433 89
all 23434
imp 23435 89
imp 244 23436
imp 508 23437
= 18281 19493
imp 23439 89
all 23440
imp 23441 89
imp 108 23442
imp 374 23443
all 23444
spec 18296 5 18297
spec 23445 51 23446
spec 23438 1 23447
mp 240 23448 2473
mp 244 23449 2473
mp 23409 23432 23450
intro 23451
intro 23452
gen 23453
gen 23454
mp 252 23404 23455
intro 23456
imp 97 235
spec 175 0 2473
spec 23458 1 23459
mp 97 23460 6680
gen 23461
mp 236 23457 23462
intro 23463
imp 117 89
= 221 220
* 112 193
= 220 23467
imp 23468 7483
imp 1770 23469
= 23467 221
= 112 5
imp 23471 23472
imp 18230 23473
all 23474
spec 226 5 2473
spec 23475 17 23476
spec 23470 1 23477
imp 23070 378
spec 206 17 2473
spec 23479 5 23480
mp 23465 23481 2473
mp 390 23478 23482
* 112 6
= 1 23484
refl 220
law 23486
subst 23485 220 221 2473 23487
mp 23466 23483 23488
subst 8054 5 17 23489 8307
mp 37 2473 23490
intro 23491
= 23467 220
imp 23493 7481
imp 132 23494
* 127 193
= 23496 221
= 127 5
imp 23497 23498
imp 16564 23499
all 23500
spec 226 17 2473
spec 23501 5 23502
spec 23495 1 23503
mp 117 23504 2473
mp 222 23505 2473
mp 37 2473 23506
intro 23507
mp 23465 23492 23508
intro 23509
dne 23510
intro 23511
gen 23512
gen 23513
gen 23514
mp 230 23464 23515
intro 23516
= 22371 0
= 127 128
= 1 5855
refl 5853
law 23521
subst 23520 5853 112 5859 23522
subst 23519 0 1 6716 23523
subst 8835 113 17 2473 23524
intro 23525
= 22941 0
= 12306 0
imp 23528 191
spec 218 64 2473
spec 23529 1 23530
+ 3867 5
= 23532 1
= 1 23079
mulS 1 5
law 23535
refl 22371
law 23537
subst 23534 22371 22941 23536 23538
subst 23533 22371 0 2473 23539
mp 23527 23531 23540
mp 191 23526 23541
intro 23542
+ 23484 22371
+ 23484 0
= 23544 23545
+ 1 23079
= 23547 16211
= 23079 0
imp 23548 23549
+ 1 23084
= 23551 13
= 23084 5
imp 23552 23553
all 23554
spec 46 22371 2473
spec 23555 0 23556
spec 23550 23484 23557
* 127 168
+ 23559 23079
= 23560 1
* 113 6
* 11076 168
= 23563 1
* 17 6
* 112 168
= 23566 1
+ 23559 0
= 1 23568
add0 23484
law 23570
refl 23545
law 23572
subst 23569 23545 23484 23571 23573
= 1 23559
refl 23484
law 23576
subst 23575 23484 23565 2473 23577
subst 23567 23484 23545 23574 23578
* 1 168
= 23563 23580
refl 23562
law 23582
subst 23581 113 17 2473 23583
subst 23564 23565 23545 23579 23584
+ 4176 112
+ 64 23586
+ 1 23587
= 1 23563
* 16574 5835
+ 5 127
* 23591 21132
= 23592 1
+ 1 64
+ 23594 23586
+ 21405 1
+ 5 12306
= 23596 23597
spec 22 64 18672
spec 23598 23586 23599
* 1 5835
* 112 5835
+ 23601 23602
* 5 21132
* 127 21132
+ 23604 23605
= 23606 1
+ 23594 23602
+ 21405 23605
= 23609 23596
= 23605 1
+ 112 4176
spec 5847 4176 5848
+ 19482 148
* 127 51
+ 23615 146
= 23616 1
+ 112 148
+ 127 146
= 23619 128
refl 23618
law 23621
subst 23620 148 4176 19984 23622
= 23616 21715
spec 53 112 2473
refl 23614
law 23626
subst 23624 19482 112 23625 23627
subst 23617 23618 23612 23623 23628
* 127 231
+ 23615 12062
= 23630 23631
spec 21483 51 21484
spec 23632 5 23633
subst 23611 23614 23612 23629 23634
subst 23611 23612 23586 23613 23635
refl 23608
law 23637
subst 23610 23602 23586 23636 23638
+ 1 23605
= 23606 23640
= 23604 1
+ 52 64
+ 8747 3867
+ 1 3867
= 23644 23645
refl 23643
law 23647
subst 23646 52 1 8750 23648
spec 18784 5 18785
subst 23642 23643 23594 23649 23650
refl 23603
law 23652
subst 23641 23601 23594 23651 23653
subst 23607 23608 23595 23639 23654
* 23591 1
+ 59 12062
= 23656 23657
spec 79 112 18795
spec 23658 5835 23659
subst 23593 23603 23595 23655 23660
subst 23593 23595 23588 23600 23661
* 16574 6
* 23591 168
= 23664 23656
refl 23663
law 23666
subst 23665 6 5835 21165 23667
spec 5847 1 5848
subst 23581 113 16574 23669 23583
subst 23564 23663 23590 23668 23670
subst 23564 23590 23588 23662 23671
subst 23589 23562 23588 23672 23583
+ 23586 23594
+ 11595 127
+ 23675 21405
= 23676 1
+ 64 112
+ 1 23678
+ 4176 23679
+ 3867 127
+ 5 23681
+ 11595 23682
= 23683 1
+ 4176 23678
+ 1 23685
+ 11595 23681
+ 5 23687
= 23688 8
+ 11595 12306
+ 3867 20593
= 23690 23691
spec 21607 64 21608
spec 23692 112 23693
refl 23686
law 23695
subst 23689 23685 23587 23694 23696
spec 21607 1 21608
spec 20595 23678 23698
subst 23684 23686 23588 23697 23699
+ 112 23594
+ 4176 23701
+ 127 21405
+ 11595 23703
= 23704 20593
= 23703 1
+ 112 64
+ 1 23707
+ 127 3867
+ 5 23709
= 23710 8
spec 5847 64 5848
refl 23708
law 23713
subst 23711 23707 23678 23712 23714
spec 19106 64 19107
subst 23706 23708 23679 23715 23716
refl 23702
law 23718
subst 23705 23701 23679 23717 23719
+ 23675 1
+ 11595 128
= 23721 23722
+ 11551 5
+ 23724 1
= 23725 21603
all 23726
spec 23 4176 2473
spec 23727 112 23728
spec 23723 23594 23729
subst 23677 23702 23680 23720 23730
subst 23677 23680 23588 23700 23731
+ 23586 22371
+ 23675 23079
= 23734 23721
= 23079 1
= 23079 59
subst 23737 6 5835 21165 23538
subst 23736 23601 23594 23651 23738
refl 23733
law 23740
subst 23735 22371 23594 23739 23741
= 23560 23547
= 23559 1
= 23559 12062
subst 23745 6 5835 21165 23577
subst 23744 23602 23586 23636 23746
refl 23544
law 23748
subst 23743 23484 23586 23747 23749
subst 23561 23733 23674 23742 23750
subst 23561 23674 23588 23732 23751
subst 23561 23588 23562 23673 23752
subst 23561 23562 23545 23585 23753
mp 23546 23558 23754
mp 23518 23543 23755
mp 7481 2473 23756
intro 23757
gen 23758
mp 116 2473 23759
intro 23760
dne 23761
intro 23762
intro 23763
gen 23764
gen 23765
gen 23766
mp 227 23517 23767
intro 23768
+ 5 193
= 23770 0
= 193 0
imp 23771 23772
imp 217 23773
all 23774
= 16211 0
imp 23776 890
ind 217
mp 23777 23778 15032
= 9 0
nz 8
law 23781
= 2178 1
+ 17 6
= 1 23784
addS 5 1
law 23786
refl 23770
law 23788
subst 23785 23770 9 23787 23789
subst 23783 23770 0 2473 23790
mp 23780 23782 23791
intro 23792
dne 23793
intro 23794
intro 23795
gen 23796
mp 23775 23779 23797
gen 23798
mp 219 23769 23799
intro 23800
spec 15655 1 15656
mp 108 23802 2473
mp 187 23803 2473
mp 186 15038 23804
mp 204 23805 2473
mp 8486 15034 23806
intro 23807
dne 23808
intro 23809
intro 23810
gen 23811
gen 23812
mp 215 23801 23813
intro 23814
spec 1763 1 2473
= 7580 1
= 1 133
refl 135
law 23819
subst 23818 135 17 2473 23820
subst 7501 17 135 23821 7503
= 7580 128
+ 51 16574
+ 112 193
+ 127 6
= 1 23826
= 23826 1
+ 112 231
+ 127 5835
= 23830 1
+ 51 113
+ 51 11076
= 23833 231
refl 23832
law 23835
subst 23834 113 16574 23669 23836
spec 5881 1 5887
subst 23831 23832 23824 23837 23838
= 23826 128
refl 23825
law 23841
subst 23840 193 231 21193 23842
subst 23828 23829 23824 23839 23843
subst 23827 23825 23824 23844 23842
+ 5829 1
+ 5831 5
= 23847 1
spec 5834 1 5841
subst 23848 23832 23824 23837 23849
= 7580 13
refl 680
law 23852
subst 23851 298 5829 5869 23853
subst 23817 23846 23824 23850 23854
subst 23817 23824 23825 23845 23855
subst 23823 193 5 21925 23856
subst 23817 135 17 23822 23857
mp 1728 23816 23858
intro 23859
mp 1765 2473 23860
intro 23861
gen 23862
mp 196 6729 23863
intro 23864
dne 23865
mp 1731 2473 23866
intro 23867
= 112 113
= 1 5853
refl 8521
law 23871
subst 23870 8521 17 21553 23872
subst 23869 0 1 6716 23873
subst 7485 25 5 2473 23874
mp 37 2473 23875
intro 23876
dne 23877
mp 1731 2473 23878
intro 23879
mp 192 23868 23880
intro 23881
dne 23882
mp 1731 2473 23883
intro 23884
gen 23885
mp 107 2473 23886
intro 23887
dne 23888
intro 23889
intro 23890
gen 23891
gen 23892
mp 211 23815 23893
intro 23894
imp 1314 7386
all 23896
imp 206 23897
all 23898
imp 97 89
imp 23900 6647
all 23901
ind 206
mp 97 2473 6680
intro 23904
dne 23905
intro 23906
gen 23907
mp 23902 23903 23908
spec 175 1 2473
spec 174 17 23910
spec 23479 1 2473
= 577 6
imp 23913 89
all 23914
imp 23915 89
imp 650 23916
spec 175 17 2473
spec 23917 1 23918
mp 121 23919 2473
subst 4762 193 5 21925 23920
mp 1731 2473 23921
intro 23922
mp 287 23912 23923
mp 279 23911 23924
subst 23066 193 5 21925 23925
mp 6535 2473 23926
intro 23927
gen 23928
mp 196 6729 23929
intro 23930
dne 23931
mp 7386 2473 23932
intro 23933
spec 97 6 2473
subst 7442 0 1 6716 23935
mp 7386 2473 23936
intro 23937
mp 192 23934 23938
intro 23939
dne 23940
intro 23941
gen 23942
intro 23943
gen 23944
mp 23899 23909 23945
mp 207 23895 23946
intro 23947
imp 23772 89
= 6 193
imp 23950 89
all 23951
imp 23952 89
imp 23949 23953
imp 198 23954
all 23955
imp 890 89
= 0 193
imp 23958 89
all 23959
imp 23960 89
imp 23957 23961
ind 198
mp 890 2473 6683
intro 23964
dne 23965
intro 23966
mp 23962 23963 23967
= 193 193
spec 23951 1 2473
refl 193
law 23971
mp 23969 23970 23972
intro 23973
intro 23974
intro 23975
gen 23976
mp 23956 23968 23977
mp 199 23948 23978
intro 23979
spec 110 1 2473
spec 109 5 23981
subst 8054 5 1 2473 8307
mp 4622 23982 23983
mp 204 15039 23984
mp 8486 15034 23985
intro 23986
intro 23987
gen 23988
gen 23989
mp 190 23980 23990
intro 23991
nz 1
law 23993
= 23770 8519
+ 1 6
= 23996 16211
= 6 0
imp 23997 23998
+ 1 168
= 24000 13
= 168 5
imp 24001 24002
all 24003
spec 46 193 2473
spec 24004 0 24005
spec 23999 5 24006
= 23784 1
= 1 8521
refl 8519
law 24010
subst 24009 8519 5 8742 24011
subst 21131 5 8519 24012 2473
+ 17 5835
= 24014 1
+ 17 231
= 24016 21141
spec 18947 51 18948
spec 24017 1 24018
subst 24015 5837 21128 21139 24019
= 23784 25
subst 24021 193 231 21193 23789
subst 24008 20078 21128 24020 24022
subst 24008 21128 7 21170 24023
subst 24008 7 8519 24013 24024
mp 23995 24007 24025
mp 23772 23994 24026
mp 89 2473 24027
intro 24028
gen 24029
mp 179 2473 24030
intro 24031
dne 24032
intro 24033
gen 24034
mp 182 23992 24035
intro 24036
spec 23348 1 2473
+ 298 5
= 24039 193
= 1 135
refl 25
law 24042
subst 24041 25 5 2473 24043
subst 8054 5 25 24044 8307
= 24039 1
+ 51 42
s 25
= 1 5545
= 5545 1
+ 42 51
+ 5 112
+ 24052 51
= 24053 1
+ 1 21132
spec 20079 17 20081
+ 1 21150
+ 5 5845
= 24058 8
refl 24057
law 24060
subst 24059 21150 21132 21548 24061
+ 24052 1
= 24063 18945
spec 22 17 18672
spec 24064 51 24065
subst 24054 24057 24055 24062 24066
subst 24054 24055 24047 24056 24067
s 42
= 1 24053
+ 42 0
s 24071
+ 24052 0
s 24073
= 24074 193
add0 42
law 24076
refl 24072
law 24078
subst 24075 24071 42 24077 24079
addS 42 0
law 24081
subst 24054 24072 24069 24080 24082
refl 24051
law 24084
subst 24070 24051 24069 24083 24085
= 5545 193
spec 16575 1 16576
refl 24048
law 24089
subst 24087 25 42 24088 24090
subst 24050 24069 24051 24086 24091
subst 24050 24051 24047 24068 24092
subst 24049 24048 24047 24093 24090
+ 5829 5
= 24095 1
+ 51 135
= 24097 231
refl 21141
law 24099
subst 24098 25 42 24088 24100
= 23846 23832
spec 5839 17 5840
spec 24102 1 24103
subst 24096 21141 24047 24101 24104
= 24039 13
refl 169
law 24107
subst 24106 168 21132 21563 24108
subst 24046 21140 24047 24105 24109
subst 24046 24047 24048 24094 24110
subst 24040 25 5 24045 24111
mp 170 24038 24112
intro 24113
mp 23350 2473 24114
intro 24115
gen 24116
mp 107 2473 24117
intro 24118
dne 24119
intro 24120
gen 24121
gen 24122
mp 176 24037 24123
intro 24124
spec 130 1 2473
+ 113 5
= 24127 18
= 11077 113
= 11076 112
imp 24129 24130
= 16278 8
= 16277 5
imp 24132 24133
all 24134
spec 40 113 2473
spec 24135 17 24136
spec 24131 5 24137
+ 11076 17
= 24139 1
+ 1 24052
+ 133 5
= 1 24142
= 24142 1
+ 4227 5
= 24145 1
+ 5 16574
spec 32 112 18963
+ 17 11076
= 24149 25
refl 18945
law 24151
subst 24150 113 16574 23669 24152
+ 4227 1
+ 17 128
= 24154 24155
spec 18631 112 18632
spec 24156 1 24157
subst 24146 18945 24147 24153 24158
subst 24146 24147 24141 24148 24159
= 24142 13
spec 5847 5 5848
refl 159
law 24163
subst 24161 135 24052 24162 24164
subst 24144 24063 24141 24160 24165
subst 24143 159 24141 24166 24164
+ 16574 5
+ 23591 17
= 24169 1
+ 1 135
+ 5 133
= 24172 8
refl 24171
law 24174
subst 24173 135 24052 24162 24175
+ 23591 1
= 24177 19105
spec 22 112 18672
spec 24178 5 24179
subst 24170 24171 24141 24176 24180
= 24139 42
refl 24127
law 24183
subst 24182 113 16574 23669 24184
subst 24140 24168 24141 24181 24185
subst 24140 24141 159 24167 24186
subst 24140 159 18 2473 24187
mp 24128 24138 24188
mp 114 24126 24189
intro 24190
mp 132 2473 24191
intro 24192
gen 24193
mp 162 2473 24194
intro 24195
dne 24196
intro 24197
gen 24198
gen 24199
gen 24200
mp 167 24125 24201
intro 24202
+ 12051 1
= 24204 146
imp 24205 89
all 24206
imp 24207 89
+ 12053 1
= 24209 12051
imp 24210 89
all 24211
imp 24212 89
+ 4176 12062
+ 12051 24214
= 24215 146
spec 24211 24214 2473
+ 11595 64
+ 12053 24218
= 24219 8877
= 1 18529
refl 490
law 24222
subst 24221 490 127 2473 24223
subst 13573 127 490 24224 13711
* 18529 5
+ 11595 24226
+ 12053 24227
* 18529 1
= 24228 24229
= 1 11076
refl 113
law 24232
subst 24231 113 17 2473 24233
subst 7501 17 113 24234 7503
= 24228 1
+ 4176 11551
+ 12091 24237
+ 64 24238
* 490 113
* 18529 11076
= 1 24241
= 24241 1
+ 5 379
* 24244 16574
+ 17 527
* 24246 23591
= 24247 1
+ 64 4176
+ 12091 11551
+ 24249 24250
+ 3867 11595
+ 9514 11568
+ 24252 24253
= 24254 1
+ 4176 24250
+ 64 24256
+ 11595 24253
+ 3867 24258
= 24259 12306
+ 11595 18603
+ 9514 20593
= 24261 24262
spec 21607 12091 21608
spec 24263 11551 24264
refl 24257
law 24266
subst 24260 24256 24238 24265 24267
+ 24252 1
= 24269 23691
spec 13214 4176 13215
spec 24270 24250 24271
subst 24255 24257 24239 24268 24272
* 5 16574
* 379 16574
+ 24274 24275
* 17 23591
* 527 23591
+ 24277 24278
= 24279 1
+ 24249 24275
+ 24252 24278
= 24282 24269
= 24278 1
+ 12098 12051
+ 9522 12053
= 24286 1
+ 12091 12051
+ 9514 12053
= 24289 18603
refl 24288
law 24291
subst 24290 12051 11551 12056 24292
+ 1 12053
= 24286 24294
refl 24285
law 24296
subst 24295 12098 12091 12103 24297
subst 24287 24288 24250 24293 24298
* 527 8
+ 9522 8827
= 24300 24301
spec 12177 1 12178
spec 24302 112 24303
subst 24284 24285 24250 24299 24304
refl 24281
law 24306
subst 24283 24275 24250 24305 24307
+ 1 24278
= 24279 24309
= 24277 1
+ 59 4176
+ 69 11595
= 24313 21427
refl 24312
law 24315
subst 24314 59 64 4192 24316
spec 72 112 12736
subst 24311 24312 24249 24317 24318
refl 24276
law 24320
subst 24310 24274 24249 24319 24321
subst 24280 24281 24251 24308 24322
* 24246 1
+ 70 8827
= 24324 24325
spec 12350 379 12351
spec 24326 16574 24327
subst 24248 24276 24251 24323 24328
subst 24248 24251 24239 24273 24329
* 24244 113
* 24246 11076
= 24332 24324
refl 24331
law 24334
subst 24333 113 16574 23669 24335
* 1 11076
= 24241 24337
spec 3856 5 3857
refl 24240
law 24340
subst 24338 490 24244 24339 24341
subst 24243 24331 24245 24336 24342
subst 24243 24245 24239 24330 24343
subst 24242 24240 24239 24344 24341
+ 12091 4176
+ 64 24346
+ 11551 24347
+ 9514 11595
+ 3867 24349
+ 11568 24350
= 24351 1
+ 11551 24346
+ 64 24353
+ 11568 24349
+ 3867 24355
= 24356 12306
= 24355 1
+ 11551 4176
+ 12091 24359
+ 11568 11595
+ 9514 24361
= 24362 18603
+ 11568 1
+ 1 11568
= 24364 24365
spec 15 11551 2473
spec 24366 4176 24367
refl 24360
law 24369
subst 24363 24359 24237 24368 24370
+ 11568 18603
+ 9514 24364
= 24372 24373
+ 11589 8
+ 11589 1
+ 5 24376
= 24375 24377
all 24378
spec 34 11551 2473
spec 24379 12091 24380
spec 24374 4176 24381
subst 24358 24360 24238 24371 24382
refl 24354
law 24384
subst 24357 24353 24238 24383 24385
+ 11568 12306
+ 3867 24364
= 24387 24388
spec 24379 64 24380
spec 24389 24346 24390
subst 24352 24354 24239 24386 24391
* 490 1
+ 4176 24393
+ 11551 24394
+ 11568 24227
= 24396 24364
= 24227 1
+ 64 12091
+ 4176 24399
+ 3867 9514
+ 11595 24401
= 24402 1
+ 4176 12091
+ 64 24404
+ 11595 9514
+ 3867 24406
= 24407 12306
spec 21428 12091 21429
refl 24405
law 24410
subst 24408 24404 24346 24409 24411
spec 23692 12091 23693
subst 24403 24405 24347 24412 24413
= 24227 20593
= 24226 1
* 24244 1
* 24246 5
= 24418 1
+ 59 12098
+ 69 9522
= 24421 1
+ 64 12098
+ 3867 9522
= 24424 12306
refl 24423
law 24426
subst 24425 12098 12091 12103 24427
= 24421 12750
refl 24420
law 24430
subst 24429 59 64 4192 24431
subst 24422 24423 24399 24428 24432
spec 24326 1 24327
subst 24419 24420 24399 24433 24434
= 24226 64
refl 24393
law 24437
subst 24436 490 24244 24339 24438
subst 24416 24417 24399 24435 24439
refl 24394
law 24441
subst 24415 24393 24399 24440 24442
subst 24398 24400 24347 24414 24443
refl 24395
law 24445
subst 24397 24394 24347 24444 24446
+ 1 24227
= 24228 24448
+ 12051 24394
refl 24450
law 24451
subst 24449 12051 11551 12056 24452
subst 24236 24395 24348 24447 24453
subst 24236 24348 24239 24392 24454
subst 24236 24239 24240 24345 24455
subst 24230 113 17 24235 24456
subst 24220 490 127 24225 24457
mp 24216 24217 24458
intro 24459
mp 24213 2473 24460
intro 24461
gen 24462
mp 116 2473 24463
intro 24464
dne 24465
mp 24208 2473 24466
intro 24467
gen 24468
mp 131 2473 24469
intro 24470
dne 24471
intro 24472
intro 24473
gen 24474
gen 24475
gen 24476
gen 24477
mp 158 24203 24478
intro 24479
+ 1033 1
= 24481 133
imp 24482 89
all 24483
imp 24484 89
+ 7074 1
= 24486 1033
imp 24487 89
all 24488
imp 24489 89
+ 1033 8
= 24491 133
spec 24488 8 2473
+ 7074 18
= 24494 16574
+ 18529 1
= 24494 24496
= 24494 1
+ 5 2077
+ 1 24499
+ 490 113
+ 18529 11076
= 1 24502
= 24502 1
+ 24244 16574
+ 24246 23591
= 24506 1
+ 1 2077
+ 5 24508
spec 32 2077 18963
+ 379 16574
+ 5 24511
+ 527 23591
+ 17 24513
= 24514 25
= 24513 1
+ 1 1033
+ 5 7074
= 24518 8
spec 3856 112 3857
refl 24517
law 24521
subst 24519 1033 2077 24520 24522
+ 527 8
+ 5 1104
= 24524 24525
spec 10642 1 10643
spec 24526 112 24527
subst 24516 24517 24508 24523 24528
refl 24512
law 24530
subst 24515 24511 24508 24529 24531
+ 24246 1
+ 17 1104
= 24533 24534
spec 18631 379 18632
spec 24535 16574 24536
subst 24507 24512 24509 24532 24537
subst 24507 24509 24500 24510 24538
+ 24244 113
+ 24246 11076
= 24541 24533
refl 24540
law 24543
subst 24542 113 16574 23669 24544
+ 1 11076
= 24502 24546
refl 24501
law 24548
subst 24547 490 24244 24339 24549
subst 24504 24540 24505 24545 24550
subst 24504 24505 24500 24539 24551
subst 24503 24501 24500 24552 24549
+ 2077 13
+ 4963 5328
= 24555 1
+ 1 24244
+ 112 24557
+ 5 24246
+ 127 24559
= 24560 1
+ 112 24244
+ 1 24562
+ 127 24246
+ 5 24564
= 24565 8
+ 127 25
= 24567 24155
spec 5885 5 5886
spec 24568 379 24569
refl 24563
law 24571
subst 24566 24562 24499 24570 24572
spec 19106 24244 19107
subst 24561 24563 24500 24573 24574
+ 379 13
+ 112 24576
+ 527 5328
+ 127 24578
= 24579 128
= 24578 1
+ 1 490
+ 5 18529
= 24583 8
refl 24582
law 24585
subst 24584 490 24244 24339 24586
spec 24526 5 24527
subst 24581 24582 24557 24587 24588
refl 24577
law 24590
subst 24580 24576 24557 24589 24591
spec 5900 13 5905
subst 24556 24577 24558 24592 24593
subst 24556 24558 24500 24575 24594
+ 2077 8
+ 4963 18
= 24597 5898
refl 24596
law 24599
subst 24598 8 13 5779 24600
+ 1 18
= 24494 24602
refl 24491
law 24604
subst 24603 1033 2077 24520 24605
subst 24498 24596 24554 24601 24606
subst 24498 24554 24500 24595 24607
subst 24498 24500 24501 24553 24608
subst 24497 113 17 24235 24609
subst 24495 490 127 24225 24610
mp 24492 24493 24611
intro 24612
mp 24490 2473 24613
intro 24614
gen 24615
mp 116 2473 24616
intro 24617
dne 24618
mp 24485 2473 24619
intro 24620
gen 24621
mp 131 2473 24622
intro 24623
dne 24624
intro 24625
intro 24626
gen 24627
gen 24628
gen 24629
gen 24630
mp 145 24480 24631
intro 24632
= 11078 17
spec 23263 8 2473
+ 379 18
= 24636 1
= 24636 13
= 1 16277
subst 24639 11076 112 2473 16398
subst 7029 112 11076 24640 7031
+ 1 23591
+ 16277 5
= 1 24643
= 24643 1
+ 16571 5
= 24646 1
+ 5 5846
spec 32 127 18963
+ 17 490
= 24650 25
spec 13194 1 13195
refl 19105
law 24653
subst 24651 128 5846 24652 24654
+ 16571 1
+ 17 2085
= 24656 24657
spec 18631 127 18632
spec 24658 1 24659
subst 24647 19105 24648 24655 24660
subst 24647 24648 24642 24649 24661
= 24643 13
spec 13194 5 13195
refl 11077
law 24665
subst 24663 11076 23591 24664 24666
subst 24645 24177 24642 24662 24667
subst 24644 11077 24642 24668 24666
+ 127 13
+ 379 5328
= 24671 1
+ 5 16277
= 24673 8
refl 24546
law 24675
subst 24674 11076 23591 24664 24676
all 24526
spec 34 127 2473
spec 24678 1 24679
spec 5884 5 24680
subst 24672 24546 24642 24677 24681
= 24636 2085
refl 11078
law 24684
subst 24683 8 13 5779 24685
subst 24637 24670 24642 24682 24686
subst 24637 24642 11077 24669 24687
subst 24638 11076 112 24641 24688
subst 24637 113 17 24235 24689
mp 24634 24635 24690
intro 24691
mp 23265 2473 24692
intro 24693
gen 24694
mp 116 2473 24695
intro 24696
dne 24697
mp 18230 2473 24698
intro 24699
gen 24700
mp 116 2473 24701
intro 24702
dne 24703
intro 24704
intro 24705
gen 24706
gen 24707
gen 24708
mp 126 24633 24709
intro 24710
= 8519 1
spec 106 0 2473
= 8521 1
subst 24714 5 1 2473 8742
mp 24712 24713 24715
intro 24716
intro 24717
gen 24718
gen 24719
mp 111 24711 24720
intro 24721
= 16229 193
spec 100 51 2473
= 1 6
subst 24725 193 231 21193 23972
subst 21179 231 193 24726 21177
mp 24723 24724 24727
intro 24728
gen 24729
mp 103 24722 24730
intro 24731
spec 95 1 2473
spec 3 1 2473
mp 3 24733 24734
intro 24735
gen 24736
mp 98 24732 24737
intro 24738
= 16211 1
spec 90 0 2473
mp 24740 24741 21183
intro 24742
gen 24743
mp 93 24739 24744
intro 24745
* 69 193
* 17 221
= 24747 24748
imp 84 24749
all 24750
* 1 0
* 5 24752
= 1000 24753
ind 84
* 69 0
= 24756 1
* 5 0
* 17 0
= 24759 70
= 1 24758
mul0 1
law 24762
refl 24752
law 24764
subst 24761 24752 0 24763 24765
refl 24758
law 24767
subst 24760 0 24752 24766 24768
= 1 24759
mul0 5
law 24771
subst 24770 24758 0 24772 24768
subst 6674 24758 24753 24769 24773
mul0 59
law 24775
subst 24757 0 24753 24774 24776
mp 24754 24755 24777
* 363 6
= 24779 1
+ 82 69
* 363 5
+ 24782 363
= 24783 1
+ 83 69
+ 21848 363
= 24786 1
+ 59 5
* 17 24788
+ 69 17
* 112 24790
= 24791 253
= 1 23565
mulS 5 1
law 24794
refl 221
law 24796
subst 24793 221 24788 24795 24797
refl 24789
law 24799
subst 24792 24788 221 24798 24800
= 1 24791
+ 69 1
* 112 24803
+ 21848 253
= 24804 24805
spec 19496 59 19497
spec 24806 5 24807
subst 24802 24789 24785 24808 24800
subst 24787 24789 24748 24801 24809
= 24783 20937
refl 24781
law 24812
subst 24811 82 83 2473 24813
subst 24784 24785 24748 24810 24814
mulS 69 1
law 24816
subst 24780 24781 24748 24815 24817
intro 24818
gen 24819
mp 24751 24778 24820
gen 24821
gen 24822
mp 87 24746 24823
intro 24824
* 2202 5
= 24826 1
* 1 18
* 5 2202
= 24829 1
+ 4189 64
+ 4176 3867
= 24832 1
+ 70 64
+ 148 3867
+ 148 1
= 24835 24836
spec 66 1 2473
spec 65 5 24838
refl 24834
law 24840
subst 24837 64 59 24839 24841
= 24832 23645
spec 65 17 24838
refl 24831
law 24845
subst 24843 4189 70 24844 24846
subst 24833 24834 77 24842 24847
* 5 113
+ 4176 59
= 24849 24850
spec 73 17 18770
spec 24851 5 24852
subst 24830 24831 77 24848 24853
* 2202 1
* 1 2202
= 24855 24856
spec 66 18 2473
spec 24857 1 24858
subst 24827 24828 77 24854 24859
gen 24860
gen 24861
gen 24862
mp 81 24825 24863
intro 24864
* 17 23770
+ 69 220
= 24866 24867
imp 72 24868
all 24869
* 5 16211
+ 59 24758
= 24871 24872
ind 72
* 17 8519
= 24875 1
= 69 1
+ 59 0
+ 69 0
= 24879 24803
refl 24878
law 24881
subst 24880 0 24758 24773 24882
= 1 24879
add0 59
law 24885
subst 24884 24878 59 24886 24882
subst 24877 24878 24872 24883 24887
= 24875 70
refl 24871
law 24890
subst 24889 16211 1 21183 24891
subst 24876 59 24872 24888 24892
mp 24873 24874 24893
* 112 23784
= 24895 1
* 17 9
* 112 2178
= 24898 1
+ 68 17
* 112 18
+ 24901 112
= 24902 1
+ 71 17
+ 363 148
+ 24905 112
= 24906 1
+ 70 17
+ 69 24908
+ 148 112
+ 363 24910
+ 363 1
= 24911 24912
mulS 17 1
law 24914
subst 23485 220 24908 24915 23487
refl 24909
law 24917
subst 24913 24908 220 24916 24918
+ 24905 1
+ 363 24836
= 24920 24921
+ 13388 5
+ 24923 1
+ 13388 8
= 24924 24925
all 24926
spec 23 69 2473
spec 24927 70 24928
spec 24922 17 24929
subst 24907 24909 24867 24919 24930
= 24902 16574
refl 24900
law 24933
subst 24932 68 71 2473 24934
subst 24903 24904 24867 24931 24935
mulS 17 8
law 24937
subst 24899 24900 24867 24936 24938
= 24895 253
refl 24866
law 24941
subst 24940 23770 9 23787 24942
subst 24896 24897 24867 24939 24943
intro 24944
gen 24945
mp 24870 24894 24946
gen 24947
gen 24948
mp 75 24865 24949
intro 24950
= 221 22707
imp 65 24952
all 24953
= 24752 48
ind 65
= 24758 1
* 0 5
= 1 24958
spec 49 1 2473
refl 48
law 24961
subst 24959 48 0 24960 24962
subst 24957 0 48 24963 24763
mp 24955 24956 24964
= 23565 1
= 24790 1
+ 64 5
= 1 15671
spec 62 1 2473
spec 61 5 24970
refl 22707
law 24972
subst 24969 22707 24968 24971 24973
= 24790 42
refl 24788
law 24976
subst 24975 59 64 2473 24977
subst 24967 24968 22707 24974 24978
subst 24966 24788 22707 24979 24795
intro 24980
gen 24981
mp 24954 24965 24982
gen 24983
mp 67 24951 24984
intro 24985
* 6 193
+ 221 193
= 24987 24988
imp 61 24989
all 24990
+ 24752 0
= 22830 24992
ind 61
= 22834 1
+ 24758 0
= 1 24996
add0 24752
law 24998
refl 24992
law 25000
subst 24997 24992 24752 24999 25001
subst 6674 24752 24992 25002 24766
subst 24995 0 24992 25003 22838
mp 24993 24994 25004
* 168 6
= 25006 1
+ 753 168
= 25008 1
+ 60 6
+ 69 5
+ 25011 168
= 25012 1
+ 60 5
s 25014
+ 25011 17
s 25016
= 25017 1
+ 24788 1
s 25019
+ 24790 5
s 25021
= 25022 1
+ 24788 193
+ 24790 6
= 25025 23996
refl 25024
law 25027
subst 25026 24788 221 24798 25028
= 1 25025
addS 24788 1
law 25031
subst 25030 25024 25020 25032 25028
subst 25023 25024 24988 25029 25033
= 25017 193
+ 25011 1
+ 24803 5
= 25036 25037
+ 460 1
+ 24912 5
= 25039 25040
all 25041
spec 29 59 2473
spec 25042 1 25043
spec 25038 5 25044
refl 25015
law 25046
subst 25035 25014 25019 25045 25047
subst 25018 25020 24988 25034 25048
addS 60 5
law 25050
subst 25013 25015 24988 25049 25051
= 25008 24000
subst 25053 58 60 2473 22954
subst 25009 25010 24988 25052 25054
mulS 6 1
law 25056
subst 25007 22952 24988 25055 25057
intro 25058
gen 25059
mp 24991 25005 25060
gen 25061
mp 63 24986 25062
intro 25063
* 51 193
= 25065 193
imp 56 25066
all 25067
* 51 0
= 25069 0
ind 56
mul0 51
law 25072
mp 25070 25071 25073
* 51 6
= 25075 1
+ 55 51
+ 734 51
= 25078 1
+ 55 0
s 25080
+ 734 0
s 25082
= 25083 1
s 55
= 735 193
refl 25085
law 25087
subst 25086 55 1 2473 25088
= 25083 193
add0 55
law 25091
refl 25081
law 25093
subst 25090 25080 55 25092 25094
subst 25084 25085 193 25089 25095
addS 55 0
law 25097
subst 25079 25081 193 25096 25098
mulS 51 1
law 25100
subst 25076 25077 193 25099 25101
intro 25102
gen 25103
mp 25068 25074 25104
mp 57 25064 25105
intro 25106
= 8747 1
+ 24752 1
+ 24758 5
= 25110 1
= 25110 13
refl 25109
law 25113
subst 25112 24752 0 24763 25114
subst 25111 2 1 24734 25115
mulS 1 0
law 25117
subst 25108 25109 1 25116 25118
gen 25119
mp 54 25107 25120
intro 25121
* 0 193
= 25123 0
imp 49 25124
all 25125
* 0 0
= 25127 0
ind 49
mul0 0
law 25130
mp 25128 25129 25131
* 0 6
= 25133 1
+ 48 0
+ 24958 0
= 25136 1
add0 48
law 25138
subst 25137 48 0 2473 25139
mulS 0 1
law 25141
subst 25134 25135 0 25140 25142
intro 25143
gen 25144
mp 25126 25132 25145
mp 50 25122 25146
intro 25147
= 113 25
imp 25149 7481
= 128 8
imp 25151 23498
all 25152
spec 40 17 2473
spec 25153 5 25154
spec 25150 1 25155
= 135 1
= 24052 1
spec 14 5 21176
subst 25158 13 8 25159 2473
subst 25157 42 8 25160 24088
mp 36 25156 25161
intro 25162
gen 25163
gen 25164
gen 25165
mp 47 25148 25166
intro 25167
+ 17 193
= 25169 23770
imp 25170 37
imp 38 25171
all 25172
= 8519 16211
imp 25174 104
ind 38
subst 24714 16211 1 21183 2473
subst 2611 8519 1 25177 24012
intro 25178
mp 25175 25176 25179
= 24048 9
inj 25 8
law 25182
+ 112 6
= 25184 1
subst 25185 23770 9 23787 2473
= 1 25184
addS 17 1
law 25188
refl 25169
law 25190
subst 25187 25169 24048 25189 25191
subst 24050 25169 9 25186 25192
mp 25181 25183 25193
mp 36 2473 25194
intro 25195
intro 25196
gen 25197
mp 25173 25180 25198
gen 25199
gen 25200
mp 41 25168 25201
intro 25202
+ 112 18
= 25204 1
+ 2202 5
= 25206 1
+ 5328 1
+ 17 112
+ 25209 1
= 25210 19357
spec 18631 17 18632
spec 25211 1 25212
= 25206 13
spec 16575 5 16576
refl 19
law 25216
subst 25214 18 5328 25215 25217
subst 25207 25208 31 25213 25218
= 1 25206
+ 2202 1
= 25221 19356
spec 11080 5 11081
spec 25222 1 25223
subst 25220 19 20 25224 25217
subst 25205 19 31 25219 25225
gen 25226
gen 25227
gen 25228
mp 35 25203 25229
intro 25230
+ 17 13
+ 135 17
= 1 25233
spec 11080 1 11081
spec 18630 5 25235
refl 26
law 25237
subst 25234 26 25232 25236 25238
= 25204 113
refl 20
law 25241
subst 25240 8 13 5779 25242
subst 25205 25232 26 25239 25243
subst 25207 20 26 25244 25224
gen 25245
gen 25246
gen 25247
mp 30 25231 25248
intro 25249
+ 18 193
+ 17 23770
= 25251 25252
imp 21 25253
all 25254
+ 8 0
+ 5 16211
= 25256 25257
ind 21
+ 18 0
= 25260 1
= 18 25
= 1 8519
refl 16211
law 25264
subst 25263 16211 1 21183 25265
subst 25262 1 16211 25266 5781
add0 8
law 25268
subst 25261 8 25257 25267 25269
mp 25258 25259 25270
+ 2202 6
= 25272 1
s 19
s 25206
= 25275 1
s 20
s 25204
= 25278 1
+ 17 9
+ 112 2178
= 25281 113
refl 25280
law 25283
subst 25282 9 23770 23790 25284
= 1 25281
addS 17 8
law 25287
subst 25286 25280 25277 25288 25284
subst 25279 25280 25252 25285 25289
= 25275 193
refl 25274
law 25292
subst 25291 19 20 2473 25293
subst 25276 25277 25252 25290 25294
addS 18 1
law 25296
subst 25273 25274 25252 25295 25297
intro 25298
gen 25299
mp 25255 25271 25300
gen 25301
gen 25302
mp 24 25250 25303
intro 25304
= 23770 21123
imp 14 25306
all 25307
= 16211 2
ind 14
= 1 14679
refl 2
law 25312
subst 25311 2 1 24734 25313
subst 24712 1 2 25314 21183
mp 25309 25310 25315
s 13
= 1 21126
spec 11 1 2473
spec 10 5 25319
subst 25318 21123 25317 25320 21195
= 2178 193
refl 9
law 25323
subst 25322 8 13 2473 25324
subst 23783 25317 21123 25321 25325
subst 24008 9 21123 25326 23787
intro 25327
gen 25328
mp 25308 25316 25329
gen 25330
mp 16 25305 25331
intro 25332
+ 6 193
s 23770
= 25334 25335
imp 10 25336
all 25337
+ 193 0
= 25339 21180
ind 10
+ 6 0
= 25342 1
subst 23950 1 16211 25266 23972
add0 193
law 25345
subst 25343 193 21180 25344 25346
mp 25340 25341 25347
+ 168 6
= 25349 1
s 7
s 21129
= 25352 1
s 9
s 2178
= 25355 193
refl 25354
law 25357
subst 25356 9 23770 23790 25358
= 25352 193
refl 25351
law 25361
subst 25360 7 9 2473 25362
subst 25353 25354 25335 25359 25363
addS 6 1
law 25365
subst 25350 25351 25335 25364 25366
intro 25367
gen 25368
mp 25338 25348 25369
gen 25370
mp 12 25333 25371
intro 25372
+ 0 193
= 25374 193
imp 3 25375
all 25376
+ 0 0
= 25378 0
ind 3
mp 25379 25380 8421
+ 0 6
= 25382 1
s 2
s 14679
= 25385 193
refl 25384
law 25387
subst 25386 2 1 2473 25388
addS 0 1
law 25390
subst 25383 25384 193 25389 25391
intro 25392
gen 25393
mp 25377 25381 25394
mp 4 25373 25395"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 2 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ (n5 + n3)) + n8) = n3) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n3 + n8) = (n5 + n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n3 + n8) = (n5 + n3)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (n5 + n3)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (n5 + n3)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (n5 + n3)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ (n2 + n3)) + n5) = (Nat.succ n3)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n2 + n3)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n3) + n5) = (n2 + n3)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n2 + n3)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n2 + n3)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n2 + n3)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n3)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (n0 + n1)) + n4) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n0 + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n0 + n4) = (n0 + n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (n0 + n1)) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = (n0 + n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → ((((∃ n8 : Nat, (((Nat.succ (n5 + n3)) + n8) = n3)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n3 + n8) = (n5 + n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n3 + n8) = (n5 + n3)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (n5 + n3))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (n5 + n3)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (n5 + n3)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n7))))))))))) → (((∃ n5 : Nat, (((Nat.succ (n2 + n3)) + n5) = (Nat.succ n3))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n2 + n3))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n3) + n5) = (n2 + n3)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n2 + n3))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n2 + n3)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n2 + n3)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n3))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (n0 + n1)) + n4) = n0)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (n0 + n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n4) = (n0 + n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ (n0 + n1)) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (n0 + n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = (n0 + n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3)))))))))) :=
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
