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
v n5
s 153
+ 154 2
v n9
s 156
= 155 157
imp 158 10
all 159
imp 160 10
+ 4 0
= 162 40
* 154 26
s 164
= 3 165
imp 166 10
all 167
imp 168 10
* 2 165
+ 170 0
= 33 171
imp 172 10
all 173
imp 174 10
imp 175 10
imp 169 176
imp 177 10
v n10
s 179
+ 180 2
= 181 153
imp 182 10
all 183
imp 184 10
= 6 82
imp 185 186
+ 153 2
= 188 179
imp 189 10
all 190
imp 191 10
+ 40 0
v n13
= 193 194
v n18
= 25 196
imp 197 10
all 198
imp 199 10
imp 200 120
all 201
all 202
v n16
s 204
* 205 6
s 206
= 155 207
imp 208 10
all 209
imp 210 10
* 2 207
+ 212 153
= 14 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 211 218
imp 219 10
imp 220 10
imp 203 221
imp 222 10
imp 223 10
imp 100 224
imp 225 10
imp 226 10
all 227
imp 228 10
imp 229 10
all 230
imp 231 10
= 25 194
imp 233 10
all 234
imp 235 10
imp 236 120
all 237
all 238
+ 5 2
v n11
s 241
* 242 6
s 243
= 240 244
imp 245 10
all 246
imp 247 10
* 2 244
+ 249 4
= 14 250
imp 251 10
all 252
imp 253 10
imp 254 10
imp 248 255
imp 256 10
imp 257 10
imp 239 258
imp 259 10
imp 260 10
imp 100 261
imp 262 10
imp 263 10
all 264
imp 265 10
imp 266 10
all 267
imp 268 10
= 25 40
imp 270 10
all 271
imp 272 10
imp 273 120
all 274
all 275
s 26
* 277 6
s 278
= 3 279
imp 280 10
all 281
imp 282 10
* 2 279
+ 284 0
= 14 285
imp 286 10
all 287
imp 288 10
imp 289 10
imp 283 290
imp 291 10
imp 292 10
imp 276 293
imp 294 10
imp 295 10
imp 100 296
imp 297 10
imp 298 10
all 299
imp 300 10
imp 301 10
all 302
imp 303 10
* 6 2
* 305 153
= 306 14
imp 307 10
imp 304 308
imp 309 10
imp 310 10
imp 269 311
imp 312 10
imp 313 10
imp 232 314
imp 315 10
imp 316 10
imp 195 317
imp 318 10
imp 319 10
all 320
imp 321 10
imp 322 10
all 323
imp 324 10
imp 325 10
all 326
imp 327 10
imp 328 10
all 329
imp 330 10
imp 192 331
imp 332 10
imp 187 333
imp 334 10
+ 242 2
= 336 4
imp 337 10
all 338
imp 339 10
= 2 82
imp 340 341
+ 4 2
= 343 241
imp 344 10
all 345
imp 346 10
+ 33 0
v n14
= 348 349
v n19
= 25 351
imp 352 10
all 353
imp 354 10
imp 355 120
all 356
all 357
v n17
s 359
* 360 6
s 361
= 155 362
imp 363 10
all 364
imp 365 10
* 2 362
+ 367 153
= 14 368
imp 369 10
all 370
imp 371 10
imp 372 10
imp 366 373
imp 374 10
imp 375 10
imp 358 376
imp 377 10
imp 378 10
imp 100 379
imp 380 10
imp 381 10
all 382
imp 383 10
imp 384 10
all 385
imp 386 10
v n12
= 25 388
imp 389 10
all 390
imp 391 10
imp 392 120
all 393
all 394
* 180 6
s 396
= 240 397
imp 398 10
all 399
imp 400 10
* 2 397
+ 402 4
= 14 403
imp 404 10
all 405
imp 406 10
imp 407 10
imp 401 408
imp 409 10
imp 410 10
imp 395 411
imp 412 10
imp 413 10
imp 100 414
imp 415 10
imp 416 10
all 417
imp 418 10
imp 419 10
all 420
imp 421 10
* 305 4
= 423 14
imp 424 10
imp 304 425
imp 426 10
imp 427 10
imp 422 428
imp 429 10
imp 430 10
imp 387 431
imp 432 10
imp 433 10
imp 350 434
imp 435 10
imp 436 10
all 437
imp 438 10
imp 439 10
all 440
imp 441 10
imp 442 10
all 443
imp 444 10
imp 445 10
all 446
imp 447 10
imp 347 448
imp 449 10
imp 342 450
imp 451 10
* 14 6
+ 0 453
s 454
+ 455 2
s 154
* 457 26
s 458
= 456 459
imp 460 10
all 461
imp 462 10
* 2 459
+ 464 454
= 33 465
imp 466 10
all 467
imp 468 10
imp 469 10
imp 463 470
imp 471 10
imp 452 472
imp 335 473
imp 178 474
imp 163 475
imp 161 476
all 477
all 478
all 479
all 480
all 481
s 5
* 483 6
s 484
= 3 485
imp 486 10
all 487
imp 488 10
* 2 485
+ 490 0
= 14 491
imp 492 10
all 493
imp 494 10
imp 495 10
imp 489 496
imp 497 10
imp 498 10
imp 482 499
imp 500 10
imp 501 10
imp 152 502
imp 503 10
imp 504 10
all 505
imp 506 10
imp 507 10
all 508
imp 509 10
+ 0 4
s 511
+ 512 2
= 513 14
imp 514 10
all 515
imp 516 10
imp 517 341
+ 14 2
= 519 511
imp 520 10
all 521
imp 522 10
+ 153 0
+ 26 33
= 524 525
+ 241 388
= 25 527
imp 528 10
all 529
imp 530 10
imp 531 120
all 532
all 533
+ 156 179
s 535
* 536 6
s 537
= 155 538
imp 539 10
all 540
imp 541 10
* 2 538
+ 543 153
= 14 544
imp 545 10
all 546
imp 547 10
imp 548 10
imp 542 549
imp 550 10
imp 551 10
imp 534 552
imp 553 10
imp 554 10
imp 100 555
imp 556 10
imp 557 10
all 558
imp 559 10
imp 560 10
all 561
imp 562 10
= 25 179
imp 564 10
all 565
imp 566 10
imp 567 120
all 568
all 569
s 40
* 571 6
s 572
= 240 573
imp 574 10
all 575
imp 576 10
* 2 573
+ 578 4
= 14 579
imp 580 10
all 581
imp 582 10
imp 583 10
imp 577 584
imp 585 10
imp 586 10
imp 570 587
imp 588 10
imp 589 10
imp 100 590
imp 591 10
imp 592 10
all 593
imp 594 10
imp 595 10
all 596
imp 597 10
imp 598 428
imp 599 10
imp 600 10
imp 563 601
imp 602 10
imp 603 10
imp 526 604
imp 605 10
imp 606 10
all 607
imp 608 10
imp 609 10
all 610
imp 611 10
imp 612 10
all 613
imp 614 10
imp 615 10
all 616
imp 617 10
imp 523 618
imp 619 10
imp 518 620
imp 621 10
imp 510 622
all 623
all 624
all 625
all 626
+ 6 2
= 628 24
imp 629 10
all 630
imp 631 10
= 155 156
imp 633 10
all 634
imp 635 10
= 162 156
s 388
+ 638 2
= 639 153
imp 640 10
all 641
imp 642 10
imp 643 186
= 188 388
imp 645 10
all 646
imp 647 10
v n15
= 193 649
v n20
= 25 651
imp 652 10
all 653
imp 654 10
imp 655 120
all 656
all 657
s 196
* 659 6
s 660
= 155 661
imp 662 10
all 663
imp 664 10
* 2 661
+ 666 153
= 14 667
imp 668 10
all 669
imp 670 10
imp 671 10
imp 665 672
imp 673 10
imp 674 10
imp 658 675
imp 676 10
imp 677 10
imp 100 678
imp 679 10
imp 680 10
all 681
imp 682 10
imp 683 10
all 684
imp 685 10
imp 686 314
imp 687 10
imp 688 10
imp 650 689
imp 690 10
imp 691 10
all 692
imp 693 10
imp 694 10
all 695
imp 696 10
imp 697 10
all 698
imp 699 10
imp 700 10
all 701
imp 702 10
imp 648 703
imp 704 10
imp 644 705
imp 706 10
imp 707 473
imp 178 708
imp 637 709
imp 636 710
all 711
all 712
all 713
all 714
all 715
imp 716 124
imp 717 10
imp 718 10
imp 152 719
imp 720 10
imp 721 10
all 722
imp 723 10
imp 724 10
all 725
imp 726 10
imp 727 10
all 728
imp 729 10
imp 632 730
all 731
all 732
all 733
all 734
= 155 242
imp 736 10
all 737
imp 738 10
= 162 179
s 194
+ 741 2
= 742 153
imp 743 10
all 744
imp 745 10
imp 746 186
= 188 194
imp 748 10
all 749
imp 750 10
= 193 204
v n21
= 25 753
imp 754 10
all 755
imp 756 10
imp 757 120
all 758
all 759
s 351
* 761 6
s 762
= 155 763
imp 764 10
all 765
imp 766 10
* 2 763
+ 768 153
= 14 769
imp 770 10
all 771
imp 772 10
imp 773 10
imp 767 774
imp 775 10
imp 776 10
imp 760 777
imp 778 10
imp 779 10
imp 100 780
imp 781 10
imp 782 10
all 783
imp 784 10
imp 785 10
all 786
imp 787 10
imp 788 314
imp 789 10
imp 790 10
imp 752 791
imp 792 10
imp 793 10
all 794
imp 795 10
imp 796 10
all 797
imp 798 10
imp 799 10
all 800
imp 801 10
imp 802 10
all 803
imp 804 10
imp 751 805
imp 806 10
imp 747 807
imp 808 10
= 639 4
imp 810 10
all 811
imp 812 10
imp 813 341
= 343 388
imp 815 10
all 816
imp 817 10
= 348 649
imp 686 431
imp 820 10
imp 821 10
imp 819 822
imp 823 10
imp 824 10
all 825
imp 826 10
imp 827 10
all 828
imp 829 10
imp 830 10
all 831
imp 832 10
imp 833 10
all 834
imp 835 10
imp 818 836
imp 837 10
imp 814 838
imp 839 10
imp 840 472
imp 809 841
imp 178 842
imp 740 843
imp 739 844
all 845
all 846
all 847
all 848
all 849
s 277
* 851 6
s 852
= 155 853
imp 854 10
all 855
imp 856 10
* 2 853
+ 858 153
= 14 859
imp 860 10
all 861
imp 862 10
imp 863 10
imp 857 864
imp 865 10
imp 866 10
imp 850 867
imp 868 10
imp 869 10
imp 152 870
imp 871 10
imp 872 10
all 873
imp 874 10
imp 875 10
all 876
imp 877 10
s 242
= 155 879
imp 880 10
all 881
imp 882 10
= 162 180
imp 884 843
imp 883 885
all 886
all 887
all 888
all 889
all 890
s 851
* 892 6
s 893
= 240 894
imp 895 10
all 896
imp 897 10
* 2 894
+ 899 4
= 14 900
imp 901 10
all 902
imp 903 10
imp 904 10
imp 898 905
imp 906 10
imp 907 10
imp 891 908
imp 909 10
imp 910 10
imp 152 911
imp 912 10
imp 913 10
all 914
imp 915 10
imp 916 10
all 917
imp 918 10
s 741
+ 920 2
= 921 153
imp 922 10
all 923
imp 924 10
imp 925 186
= 188 741
imp 927 10
all 928
imp 929 10
= 193 205
s 753
= 25 932
imp 933 10
all 934
imp 935 10
imp 936 120
all 937
all 938
s 761
* 940 6
s 941
= 155 942
imp 943 10
all 944
imp 945 10
* 2 942
+ 947 153
= 14 948
imp 949 10
all 950
imp 951 10
imp 952 10
imp 946 953
imp 954 10
imp 955 10
imp 939 956
imp 957 10
imp 958 10
imp 100 959
imp 960 10
imp 961 10
all 962
imp 963 10
imp 964 10
all 965
imp 966 10
imp 967 314
imp 968 10
imp 969 10
imp 931 970
imp 971 10
imp 972 10
all 973
imp 974 10
imp 975 10
all 976
imp 977 10
imp 978 10
all 979
imp 980 10
imp 981 10
all 982
imp 983 10
imp 930 984
imp 985 10
imp 926 986
imp 987 10
imp 988 841
imp 178 989
imp 884 990
imp 883 991
all 992
all 993
all 994
all 995
all 996
= 3 894
imp 998 10
all 999
imp 1000 10
+ 899 0
= 14 1002
imp 1003 10
all 1004
imp 1005 10
imp 1006 10
imp 1001 1007
imp 1008 10
imp 1009 10
imp 997 1010
imp 1011 10
imp 1012 10
imp 152 1013
imp 1014 10
imp 1015 10
all 1016
imp 1017 10
imp 1018 10
all 1019
imp 1020 10
+ 14 6
= 2 1022
imp 1021 1023
imp 919 1024
imp 878 1025
all 1026
all 1027
all 1028
all 1029
all 1030
all 1031
s 162
+ 1033 2
= 1034 4
imp 1035 10
all 1036
imp 1037 10
imp 1038 186
= 343 162
imp 1040 10
all 1041
imp 1042 10
+ 33 26
= 348 1044
+ 388 241
= 25 1046
imp 1047 10
all 1048
imp 1049 10
imp 1050 120
all 1051
all 1052
+ 179 156
s 1054
* 1055 6
s 1056
= 155 1057
imp 1058 10
all 1059
imp 1060 10
* 2 1057
+ 1062 153
= 14 1063
imp 1064 10
all 1065
imp 1066 10
imp 1067 10
imp 1061 1068
imp 1069 10
imp 1070 10
imp 1053 1071
imp 1072 10
imp 1073 10
imp 100 1074
imp 1075 10
imp 1076 10
all 1077
imp 1078 10
imp 1079 10
all 1080
imp 1081 10
imp 422 311
imp 1083 10
imp 1084 10
imp 1082 1085
imp 1086 10
imp 1087 10
imp 1045 1088
imp 1089 10
imp 1090 10
all 1091
imp 1092 10
imp 1093 10
all 1094
imp 1095 10
imp 1096 10
all 1097
imp 1098 10
imp 1099 10
all 1100
imp 1101 10
imp 1043 1102
imp 1103 10
imp 1039 1104
imp 1105 10
= 1034 0
imp 1107 10
all 1108
imp 1109 10
imp 1110 341
+ 0 2
= 1112 162
imp 1113 10
all 1114
imp 1115 10
+ 26 0
= 1117 1044
= 25 241
imp 1119 10
all 1120
imp 1121 10
imp 1122 120
all 1123
all 1124
* 157 6
s 1126
= 240 1127
imp 1128 10
all 1129
imp 1130 10
* 2 1127
+ 1132 4
= 14 1133
imp 1134 10
all 1135
imp 1136 10
imp 1137 10
imp 1131 1138
imp 1139 10
imp 1140 10
imp 1125 1141
imp 1142 10
imp 1143 10
imp 100 1144
imp 1145 10
imp 1146 10
all 1147
imp 1148 10
imp 1149 10
all 1150
imp 1151 10
imp 1152 428
imp 1153 10
imp 1154 10
imp 1082 1155
imp 1156 10
imp 1157 10
imp 1118 1158
imp 1159 10
imp 1160 10
all 1161
imp 1162 10
imp 1163 10
all 1164
imp 1165 10
imp 1166 10
all 1167
imp 1168 10
imp 1169 10
all 1170
imp 1171 10
imp 1116 1172
imp 1173 10
imp 1111 1174
imp 1175 10
= 6 2
imp 1176 1177
imp 1106 1178
all 1179
all 1180
all 1181
all 1182
imp 1183 10
imp 1032 1184
imp 1185 10
imp 1186 10
imp 735 1187
imp 1188 10
imp 1189 10
imp 627 1190
imp 1191 10
imp 1192 10
imp 139 1193
imp 1194 10
imp 1195 10
imp 81 1196
imp 1197 10"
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
* 51 112
s 2043
= 231 2044
imp 2045 89
all 2046
imp 2047 89
* 1 2044
+ 2049 0
= 127 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2048 2055
imp 2056 89
= 902 1511
imp 2058 89
all 2059
imp 2060 89
= 892 794
* 578 705
s 2063
= 680 2064
imp 2065 89
all 2066
imp 2067 89
* 1 2064
+ 2069 112
= 794 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2068 2075
imp 2076 89
= 231 379
imp 2078 89
all 2079
imp 2080 89
imp 2081 1461
+ 379 1
= 2083 0
imp 2084 89
all 2085
imp 2086 89
+ 705 112
= 2088 0
= 902 735
imp 2090 89
all 2091
imp 2092 89
+ 740 379
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
imp 2101 89
imp 775 2102
imp 2103 89
imp 2104 89
imp 748 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
= 577 1478
imp 2114 89
all 2115
imp 2116 89
+ 1483 127
= 17 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
imp 2125 89
imp 1475 2126
imp 2127 89
imp 2128 89
imp 748 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 1544
imp 2138 89
imp 2139 89
imp 2113 2140
imp 2141 89
imp 2142 89
imp 2089 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2087 2157
imp 2158 89
imp 2082 2159
imp 2160 89
+ 1476 1
= 2162 127
imp 2163 89
all 2164
imp 2165 89
imp 2166 191
= 128 1035
imp 2168 89
all 2169
imp 2170 89
= 1467 1148
v n19
= 169 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 772
all 2178
all 2179
v n17
s 2181
* 2182 5
s 2183
= 902 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 379
= 17 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
imp 2197 89
imp 2180 2198
imp 2199 89
imp 2200 89
imp 748 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 1538 1618
imp 2210 89
imp 2211 89
imp 2209 2212
imp 2213 89
imp 2214 89
imp 2172 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2171 2229
imp 2230 89
imp 2167 2231
imp 2232 89
+ 112 69
s 2234
+ 2235 1
* 1643 705
s 2237
= 2236 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 2234
= 794 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
imp 2233 2251
imp 2161 2252
imp 2077 2253
imp 2062 2254
imp 2061 2255
all 2256
all 2257
all 2258
all 2259
all 2260
+ 844 1
= 2262 379
imp 2263 89
all 2264
imp 2265 89
imp 2266 1461
= 2083 527
imp 2268 89
all 2269
imp 2270 89
= 2088 794
= 902 1159
imp 2273 89
all 2274
imp 2275 89
+ 1164 379
= 17 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2276 2282
imp 2283 89
imp 2284 89
imp 1155 2285
imp 2286 89
imp 2287 89
imp 748 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 2140
imp 2297 89
imp 2298 89
imp 2272 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2271 2313
imp 2314 89
imp 2267 2315
imp 2316 89
* 1643 112
s 2318
= 7 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 5
= 127 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
= 1 5
imp 2332 2333
imp 2317 2334
imp 2261 2335
imp 2057 2336
all 2337
all 2338
all 2339
all 2340
all 2341
all 2342
= 8 168
imp 2344 89
all 2345
imp 2346 89
= 231 735
imp 2348 89
all 2349
imp 2350 89
+ 740 0
= 17 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
= 902 794
imp 2360 89
all 2361
imp 2362 89
* 578 527
s 2364
= 680 2365
imp 2366 89
all 2367
imp 2368 89
* 1 2365
+ 2370 112
= 534 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2369 2376
imp 2377 89
+ 1157 1
= 2379 379
imp 2380 89
all 2381
imp 2382 89
imp 2383 1461
= 2083 1156
imp 2385 89
all 2386
imp 2387 89
= 2088 1111
v n20
= 169 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 772
all 2395
all 2396
v n18
s 2398
* 2399 5
s 2400
= 902 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 379
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 89
imp 2397 2415
imp 2416 89
imp 2417 89
imp 748 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 2140
imp 2427 89
imp 2428 89
imp 2389 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2388 2443
imp 2444 89
imp 2384 2445
imp 2446 89
* 1643 527
s 2448
= 2236 2449
imp 2450 89
all 2451
imp 2452 89
* 1 2449
+ 2454 2234
= 534 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2453 2460
imp 2461 89
imp 2233 2462
imp 2447 2463
imp 2378 2464
imp 2062 2465
imp 2363 2466
all 2467
all 2468
all 2469
all 2470
all 2471
imp 2472 832
imp 2473 89
imp 2474 89
imp 2359 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2347 2486
all 2487
all 2488
all 2489
all 2490
* 51 705
s 2492
= 231 2493
imp 2494 89
all 2495
imp 2496 89
* 1 2493
+ 2498 0
= 794 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2497 2504
imp 2505 89
* 51 527
s 2507
= 231 2508
imp 2509 89
all 2510
imp 2511 89
* 1 2508
+ 2513 0
= 534 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2512 2519
imp 2520 89
* 51 127
s 2522
= 231 2523
imp 2524 89
all 2525
imp 2526 89
* 1 2523
+ 2528 0
= 379 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 2527 2534
imp 2535 89
s 1111
= 902 2537
imp 2538 89
all 2539
imp 2540 89
= 892 1148
* 578 1119
s 2543
= 680 2544
imp 2545 89
all 2546
imp 2547 89
* 1 2544
+ 2549 112
= 1148 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2548 2555
imp 2556 89
+ 2182 1
= 2558 379
imp 2559 89
all 2560
imp 2561 89
imp 2562 1461
= 2083 2181
imp 2564 89
all 2565
imp 2566 89
= 2088 2390
v n25
= 169 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 772
all 2574
all 2575
v n23
s 2577
* 2578 5
s 2579
= 902 2580
imp 2581 89
all 2582
imp 2583 89
* 1 2580
+ 2585 379
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2584 2591
imp 2592 89
imp 2593 89
imp 2576 2594
imp 2595 89
imp 2596 89
imp 748 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 2140
imp 2606 89
imp 2607 89
imp 2568 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2567 2622
imp 2623 89
imp 2563 2624
imp 2625 89
v n16
s 2627
+ 2628 1
= 2629 127
imp 2630 89
all 2631
imp 2632 89
imp 2633 191
= 128 2627
imp 2635 89
all 2636
imp 2637 89
= 1467 2173
v n24
= 169 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 772
all 2645
all 2646
v n22
s 2648
* 2649 5
s 2650
= 902 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 379
= 17 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
imp 2664 89
imp 2647 2665
imp 2666 89
imp 2667 89
imp 748 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 2212
imp 2677 89
imp 2678 89
imp 2639 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2638 2693
imp 2694 89
imp 2634 2695
imp 2696 89
* 1643 1119
s 2698
= 2236 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 2234
= 1148 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
imp 2697 2712
imp 2626 2713
imp 2557 2714
imp 2542 2715
imp 2541 2716
all 2717
all 2718
all 2719
all 2720
all 2721
s 2537
= 902 2723
imp 2724 89
all 2725
imp 2726 89
s 1148
= 892 2728
* 578 1035
s 2730
= 680 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 112
= 1156 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
* 1643 1035
s 2745
= 2236 2746
imp 2747 89
all 2748
imp 2749 89
* 1 2746
+ 2751 2234
= 1156 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2750 2757
imp 2758 89
imp 2697 2759
imp 2626 2760
imp 2744 2761
imp 2729 2762
imp 2727 2763
all 2764
all 2765
all 2766
all 2767
all 2768
* 578 794
s 2770
= 680 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 112
= 894 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
s 2182
+ 2785 1
= 2786 379
imp 2787 89
all 2788
imp 2789 89
imp 2790 1461
= 2083 2182
imp 2792 89
all 2793
imp 2794 89
s 2390
= 2088 2796
s 2569
= 169 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 772
all 2803
all 2804
s 2578
* 2806 5
s 2807
= 902 2808
imp 2809 89
all 2810
imp 2811 89
* 1 2808
+ 2813 379
= 17 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2812 2819
imp 2820 89
imp 2821 89
imp 2805 2822
imp 2823 89
imp 2824 89
imp 748 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 2140
imp 2834 89
imp 2835 89
imp 2797 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2795 2850
imp 2851 89
imp 2791 2852
imp 2853 89
* 1643 794
s 2855
= 2236 2856
imp 2857 89
all 2858
imp 2859 89
* 1 2856
+ 2861 2234
= 894 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2860 2867
imp 2868 89
imp 2697 2869
imp 2854 2870
imp 2784 2871
imp 2729 2872
imp 2727 2873
all 2874
all 2875
all 2876
all 2877
all 2878
* 1587 705
s 2880
= 680 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 112
= 794 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
s 1587
* 2895 527
s 2896
= 169 2897
imp 2898 89
all 2899
imp 2900 89
* 1 2897
+ 2902 17
= 534 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2901 2908
imp 2909 89
* 2895 127
s 2911
= 7 2912
imp 2913 89
all 2914
imp 2915 89
* 1 2912
+ 2917 5
= 379 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2916 2923
imp 2924 89
= 1 18
imp 2925 2926
imp 2910 2927
imp 2894 2928
imp 2879 2929
imp 2769 2930
imp 2722 2931
imp 2536 2932
imp 2521 2933
imp 2506 2934
all 2935
all 2936
all 2937
all 2938
all 2939
all 2940
all 2941
all 2942
all 2943
all 2944
all 2945
all 2946
= 902 1476
imp 2948 89
all 2949
imp 2950 89
= 892 894
+ 1120 1
= 2953 379
imp 2954 89
all 2955
imp 2956 89
imp 2957 1461
= 2083 1119
imp 2959 89
all 2960
imp 2961 89
= 2088 2627
v n21
= 169 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 772
all 2969
all 2970
s 2173
* 2972 5
s 2973
= 902 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 379
= 17 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
imp 2987 89
imp 2971 2988
imp 2989 89
imp 2990 89
imp 748 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 2140
imp 3000 89
imp 3001 89
imp 2963 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 2962 3016
imp 3017 89
imp 2958 3018
imp 3019 89
= 2379 127
imp 3021 89
all 3022
imp 3023 89
imp 3024 191
= 128 1156
imp 3026 89
all 3027
imp 3028 89
= 1467 1111
imp 2426 2212
imp 3031 89
imp 3032 89
imp 3030 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3029 3047
imp 3048 89
imp 3025 3049
imp 3050 89
imp 3051 2462
imp 3020 3052
imp 2378 3053
imp 2952 3054
imp 2951 3055
all 3056
all 3057
all 3058
all 3059
all 3060
s 844
* 3062 5
s 3063
= 902 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 379
= 17 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3068 3075
imp 3076 89
imp 3077 89
imp 3061 3078
imp 3079 89
imp 3080 89
imp 2359 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
= 902 1658
imp 3090 89
all 3091
imp 3092 89
= 892 1511
imp 3094 3054
imp 3093 3095
all 3096
all 3097
all 3098
all 3099
all 3100
s 3062
* 3102 5
s 3103
= 577 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 127
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 3101 3118
imp 3119 89
imp 3120 89
imp 2359 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
s 1120
+ 3130 1
= 3131 379
imp 3132 89
all 3133
imp 3134 89
imp 3135 1461
= 2083 1120
imp 3137 89
all 3138
imp 3139 89
= 2088 2628
s 2964
= 169 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 772
all 3147
all 3148
s 2972
* 3150 5
s 3151
= 902 3152
imp 3153 89
all 3154
imp 3155 89
* 1 3152
+ 3157 379
= 17 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3156 3163
imp 3164 89
imp 3165 89
imp 3149 3166
imp 3167 89
imp 3168 89
imp 748 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 2140
imp 3178 89
imp 3179 89
imp 3141 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3140 3194
imp 3195 89
imp 3136 3196
imp 3197 89
imp 3198 3052
imp 2378 3199
imp 3094 3200
imp 3093 3201
all 3202
all 3203
all 3204
all 3205
all 3206
= 680 3104
imp 3208 89
all 3209
imp 3210 89
+ 3109 112
= 17 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3211 3217
imp 3218 89
imp 3219 89
imp 3207 3220
imp 3221 89
imp 3222 89
imp 2359 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 2926
imp 3129 3232
imp 3089 3233
all 3234
all 3235
all 3236
all 3237
all 3238
all 3239
= 902 1043
imp 3241 89
all 3242
imp 3243 89
= 892 705
+ 1511 1
= 3246 379
imp 3247 89
all 3248
imp 3249 89
imp 3250 1461
= 2083 894
imp 3252 89
all 3253
imp 3254 89
= 2088 1119
= 169 2398
imp 3257 89
all 3258
imp 3259 89
imp 3260 772
all 3261
all 3262
* 2628 5
s 3264
= 902 3265
imp 3266 89
all 3267
imp 3268 89
* 1 3265
+ 3270 379
= 17 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3269 3276
imp 3277 89
imp 3278 89
imp 3263 3279
imp 3280 89
imp 3281 89
imp 748 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 2140
imp 3291 89
imp 3292 89
imp 3256 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3255 3307
imp 3308 89
imp 3251 3309
imp 3310 89
imp 3311 2463
imp 2378 3312
imp 3245 3313
imp 3244 3314
all 3315
all 3316
all 3317
all 3318
all 3319
imp 3320 1357
imp 3321 89
imp 3322 89
imp 2359 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
+ 112 127
s 3332
+ 3333 1
= 3334 17
imp 3335 89
all 3336
imp 3337 89
imp 3338 191
= 25 3332
imp 3340 89
all 3341
imp 3342 89
+ 527 534
= 1033 3344
+ 1035 1156
= 169 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 772
all 3351
all 3352
+ 794 894
s 3354
* 3355 5
s 3356
= 902 3357
imp 3358 89
all 3359
imp 3360 89
* 1 3357
+ 3362 379
= 17 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3361 3368
imp 3369 89
imp 3370 89
imp 3353 3371
imp 3372 89
imp 3373 89
imp 748 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 1735
imp 3383 89
imp 3384 89
imp 3345 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3343 3399
imp 3400 89
imp 3339 3401
imp 3402 89
imp 3331 3403
all 3404
all 3405
all 3406
all 3407
= 18 112
= 577 17
imp 3410 89
all 3411
imp 3412 89
imp 3413 191
= 25 127
imp 3415 89
all 3416
imp 3417 89
= 1033 534
imp 1796 1735
imp 3420 89
imp 3421 89
imp 3419 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3418 3436
imp 3437 89
imp 3414 3438
imp 3439 89
imp 1869 3440
imp 3409 3441
all 3442
all 3443
all 3444
all 3445
s 892
+ 3447 1
= 3448 127
imp 3449 89
all 3450
imp 3451 89
imp 3452 1461
= 128 892
imp 3454 89
all 3455
imp 3456 89
+ 534 527
= 1467 3458
+ 1156 1035
= 169 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 772
all 3465
all 3466
+ 894 794
s 3468
* 3469 5
s 3470
= 902 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 379
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
imp 3484 89
imp 3467 3485
imp 3486 89
imp 3487 89
imp 748 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 1547
imp 3497 89
imp 3498 89
imp 3459 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3457 3513
imp 3514 89
imp 3453 3515
imp 3516 89
= 3448 112
imp 3518 89
all 3519
imp 3520 89
imp 3521 191
= 113 892
imp 3523 89
all 3524
imp 3525 89
= 1771 3458
imp 3496 1848
imp 3528 89
imp 3529 89
imp 3527 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3526 3544
imp 3545 89
imp 3522 3546
imp 3547 89
imp 3548 104
imp 3517 3549
all 3550
all 3551
all 3552
all 3553
imp 3554 89
imp 3240 3555
imp 3556 89
imp 3557 89
imp 2491 3558
imp 3559 89
imp 3560 89
imp 3408 3561
imp 3562 89
imp 3563 89
imp 889 3564
imp 3565 89
hyp
mp 731 3567 3567
mp 889 3567 3567
mp 3408 3567 3567
mp 2491 3567 3567
mp 3240 3567 3567
mp 3554 3572 3567
intro 3573
mp 3557 3571 3574
intro 3575
mp 3560 3570 3576
intro 3577
mp 3563 3569 3578
intro 3579
mp 3566 3568 3580
intro 3581
intro 3582
imp 3521 1461
imp 3496 1823
imp 3585 89
imp 3586 89
imp 3527 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3526 3601
imp 3602 89
imp 3584 3603
imp 3604 89
s 1686
+ 3606 1
= 3607 127
imp 3608 89
all 3609
imp 3610 89
= 17 0
imp 3611 3612
= 128 1686
imp 3614 89
all 3615
imp 3616 89
+ 705 534
= 1467 3618
+ 1119 1156
= 169 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 772
all 3625
all 3626
+ 1035 894
s 3628
* 3629 5
s 3630
= 902 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 379
= 17 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
imp 3644 89
imp 3627 3645
imp 3646 89
imp 3647 89
imp 748 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
* 59 527
= 3657 17
imp 3658 89
imp 999 3659
imp 3660 89
imp 3661 89
imp 1538 3662
imp 3663 89
imp 3664 89
imp 3656 3665
imp 3666 89
imp 3667 89
imp 3619 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3617 3682
imp 3683 89
imp 3613 3684
imp 3685 89
imp 3611 191
imp 3656 2212
imp 3688 89
imp 3689 89
imp 3619 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3617 3704
imp 3705 89
imp 3687 3706
imp 3707 89
= 17 1
imp 3708 3709
imp 3686 3710
+ 527 379
s 3712
+ 3713 1
= 3714 379
imp 3715 89
all 3716
imp 3717 89
imp 3718 1461
= 2083 3712
imp 3720 89
all 3721
imp 3722 89
+ 794 705
= 2088 3724
+ 1148 1119
= 169 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 772
all 3731
all 3732
s 3460
* 3734 5
s 3735
= 902 3736
imp 3737 89
all 3738
imp 3739 89
* 1 3736
+ 3741 379
= 17 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3740 3747
imp 3748 89
imp 3749 89
imp 3733 3750
imp 3751 89
imp 3752 89
imp 748 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 2140
imp 3762 89
imp 3763 89
imp 3725 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3723 3778
imp 3779 89
imp 3719 3780
imp 3781 89
imp 3718 191
imp 2137 1618
imp 3784 89
imp 3785 89
imp 3761 3786
imp 3787 89
imp 3788 89
imp 3725 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3723 3803
imp 3804 89
imp 3783 3805
imp 3806 89
imp 3807 104
imp 3782 3808
all 3809
s 3458
+ 3811 1
= 3812 112
imp 3813 89
all 3814
imp 3815 89
imp 3816 1461
= 113 3458
imp 3818 89
all 3819
imp 3820 89
= 1771 3468
+ 1111 1148
= 169 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 772
all 3828
all 3829
s 3620
* 3831 5
s 3832
= 902 3833
imp 3834 89
all 3835
imp 3836 89
* 1 3833
+ 3838 379
= 17 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3837 3844
imp 3845 89
imp 3846 89
imp 3830 3847
imp 3848 89
imp 3849 89
imp 748 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 1823
imp 3859 89
imp 3860 89
imp 3822 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3821 3875
imp 3876 89
imp 3817 3877
imp 3878 89
imp 3816 191
imp 3858 1848
imp 3881 89
imp 3882 89
imp 3822 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3821 3897
imp 3898 89
imp 3880 3899
imp 3900 89
imp 3901 104
imp 3879 3902
all 3903
all 3904
+ 112 17
spec 1874 3906 3567
spec 3905 17 3907
spec 3810 5 3908
spec 3711 1 3909
= 3906 3906
= 892 892
= 3607 379
imp 3913 89
all 3914
imp 3915 89
imp 3916 191
= 2083 1686
imp 3918 89
all 3919
imp 3920 89
= 2088 3618
imp 3656 3786
imp 3923 89
imp 3924 89
imp 3922 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3921 3939
imp 3940 89
imp 3917 3941
imp 3942 89
imp 3943 3708
imp 3912 3944
= 490 1686
= 3714 527
imp 3947 89
all 3948
imp 3949 89
imp 3950 191
= 1104 3712
imp 3952 89
all 3953
imp 3954 89
= 1109 3724
imp 1184 1618
imp 3957 89
imp 3958 89
imp 3761 3959
imp 3960 89
imp 3961 89
imp 3956 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3955 3976
imp 3977 89
imp 3951 3978
imp 3979 89
= 3714 17
imp 3981 89
all 3982
imp 3983 89
imp 3984 191
= 25 3712
imp 3986 89
all 3987
imp 3988 89
= 1033 3724
imp 3761 1735
imp 3991 89
imp 3992 89
imp 3990 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 3989 4007
imp 4008 89
imp 3985 4009
imp 4010 89
imp 3980 4011
imp 3946 4012
all 4013
= 18 3712
= 3812 17
imp 4016 89
all 4017
imp 4018 89
imp 4019 191
= 25 3458
imp 4021 89
all 4022
imp 4023 89
= 1033 3468
imp 3858 1735
imp 4026 89
imp 4027 89
imp 4025 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4024 4042
imp 4043 89
imp 4020 4044
imp 4045 89
imp 3901 4046
imp 4015 4047
all 4048
all 4049
spec 3445 3906 3567
spec 4050 112 4051
spec 4014 17 4052
spec 3945 5 4053
refl 3906
law 4055
mp 3911 4054 4056
mp 3517 4057 3567
mp 3605 3910 4058
mp 3548 4059 3567
intro 4060
intro 4061
gen 4062
gen 4063
gen 4064
gen 4065
mp 3554 3583 4066
intro 4067
= 680 940
imp 4069 89
all 4070
imp 4071 89
+ 945 112
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 4080 89
imp 937 4081
imp 4082 89
imp 4083 89
imp 748 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
spec 888 112 3567
= 902 112
imp 4096 89
all 4097
imp 4098 89
imp 4099 1461
= 113 379
imp 4101 89
all 4102
imp 4103 89
= 1771 705
imp 1503 1823
imp 4106 89
imp 4107 89
imp 4105 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4104 4122
imp 4123 89
imp 4100 4124
imp 4125 89
= 2262 127
imp 4127 89
all 4128
imp 4129 89
imp 4130 3612
= 128 527
imp 4132 89
all 4133
imp 4134 89
= 1467 794
imp 2296 3665
imp 4137 89
imp 4138 89
imp 4136 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4135 4153
imp 4154 89
imp 4131 4155
imp 4156 89
= 1097 379
imp 4158 89
all 4159
imp 4160 89
= 112 0
imp 4161 4162
= 2083 534
imp 4164 89
all 4165
imp 4166 89
= 2088 894
* 59 534
= 4169 17
imp 4170 89
imp 999 4171
imp 4172 89
imp 4173 89
imp 2137 4174
imp 4175 89
imp 4176 89
imp 1147 4177
imp 4178 89
imp 4179 89
imp 4168 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4167 4194
imp 4195 89
imp 4163 4196
imp 4197 89
* 64 112
= 4199 17
+ 127 379
= 4201 527
+ 379 527
= 4203 534
= 2262 1513
imp 4205 89
all 4206
imp 4207 89
+ 1518 527
= 17 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
imp 4216 89
imp 1510 4217
imp 4218 89
imp 4219 89
imp 748 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
= 680 1045
imp 4229 89
all 4230
imp 4231 89
+ 1050 112
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 89
imp 1042 4241
imp 4242 89
imp 4243 89
imp 748 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
= 1095 112
+ 903 1
= 4254 527
imp 4255 89
all 4256
imp 4257 89
imp 4258 1102
= 1104 705
imp 4260 89
all 4261
imp 4262 89
= 1109 1035
= 169 2627
imp 4265 89
all 4266
imp 4267 89
imp 4268 772
all 4269
all 4270
* 2728 5
s 4272
= 902 4273
imp 4274 89
all 4275
imp 4276 89
* 1 4273
+ 4278 379
= 17 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4277 4284
imp 4285 89
imp 4286 89
imp 4271 4287
imp 4288 89
imp 4289 89
imp 748 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 1193
imp 4299 89
imp 4300 89
imp 4264 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4263 4315
imp 4316 89
imp 4259 4317
imp 4318 89
imp 4253 4319
imp 4252 4320
imp 1094 4321
imp 4228 4322
imp 4204 4323
= 3344 705
= 1097 1478
imp 4326 89
all 4327
imp 4328 89
+ 1483 534
= 17 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 4337 89
imp 1475 4338
imp 4339 89
imp 4340 89
imp 748 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
= 680 1513
imp 4350 89
all 4351
imp 4352 89
+ 1518 112
= 17 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4353 4359
imp 4360 89
imp 4361 89
imp 1510 4362
imp 4363 89
imp 4364 89
imp 748 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
= 1539 127
+ 1043 1
= 4375 534
imp 4376 89
all 4377
imp 4378 89
= 379 0
imp 4379 4380
+ 534 1
= 4382 794
imp 4383 89
all 4384
imp 4385 89
+ 894 112
= 4387 1156
= 169 2181
imp 4389 89
all 4390
imp 4391 89
imp 4392 772
all 4393
all 4394
* 2537 5
s 4396
= 902 4397
imp 4398 89
all 4399
imp 4400 89
* 1 4397
+ 4402 379
= 17 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4401 4408
imp 4409 89
imp 4410 89
imp 4395 4411
imp 4412 89
imp 4413 89
imp 748 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
= 577 1122
imp 4423 89
all 4424
imp 4425 89
+ 1127 127
= 17 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
imp 4434 89
imp 1118 4435
imp 4436 89
imp 4437 89
imp 748 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
* 59 794
= 4447 17
imp 4448 89
imp 999 4449
imp 4450 89
imp 4451 89
imp 4446 4452
imp 4453 89
imp 4454 89
imp 4422 4455
imp 4456 89
imp 4457 89
imp 4388 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4386 4472
imp 4473 89
imp 4381 4474
imp 4475 89
imp 4374 4476
imp 4373 4477
imp 1820 4478
imp 4349 4479
imp 4325 4480
all 4481
+ 534 705
= 4483 794
= 680 1478
imp 4485 89
all 4486
imp 4487 89
+ 1483 112
= 17 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4488 4494
imp 4495 89
imp 4496 89
imp 1475 4497
imp 4498 89
imp 4499 89
imp 748 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
= 3246 705
imp 4509 89
all 4510
imp 4511 89
= 527 0
imp 4512 4513
+ 705 1
= 4515 894
imp 4516 89
all 4517
imp 4518 89
+ 1035 112
= 4520 1119
= 577 4273
imp 4522 89
all 4523
imp 4524 89
+ 4278 127
= 17 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4525 4531
imp 4532 89
imp 4533 89
imp 4271 4534
imp 4535 89
imp 4536 89
imp 748 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
* 59 894
= 4546 17
imp 4547 89
imp 999 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
imp 4553 89
imp 3290 4554
imp 4555 89
imp 4556 89
imp 4521 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4519 4571
imp 4572 89
imp 4514 4573
imp 4574 89
imp 3658 4575
imp 4508 4576
imp 1538 4577
imp 2296 4578
imp 4484 4579
all 4580
all 4581
= 2162 794
imp 4583 89
all 4584
imp 4585 89
= 534 0
imp 4586 4587
+ 794 1
= 4589 1035
imp 4590 89
all 4591
imp 4592 89
+ 1156 112
= 4594 1148
= 577 4397
imp 4596 89
all 4597
imp 4598 89
+ 4402 127
= 17 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4599 4605
imp 4606 89
imp 4607 89
imp 4395 4608
imp 4609 89
imp 4610 89
imp 748 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
* 59 1035
= 4620 17
imp 4621 89
imp 999 4622
imp 4623 89
imp 4624 89
imp 4619 4625
imp 4626 89
imp 4627 89
imp 2209 4628
imp 4629 89
imp 4630 89
imp 4595 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4593 4645
imp 4646 89
imp 4588 4647
imp 4648 89
imp 4170 4649
imp 999 4650
imp 2137 4651
imp 1147 4652
imp 4168 4653
all 4654
all 4655
all 4656
= 2379 894
imp 4658 89
all 4659
imp 4660 89
imp 4661 1102
+ 894 1
= 4663 1156
imp 4664 89
all 4665
imp 4666 89
+ 1119 112
= 4668 1111
= 577 3265
imp 4670 89
all 4671
imp 4672 89
+ 3270 127
= 17 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4673 4679
imp 4680 89
imp 4681 89
imp 3263 4682
imp 4683 89
imp 4684 89
imp 748 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 1190
imp 4694 89
imp 4695 89
imp 2426 4696
imp 4697 89
imp 4698 89
imp 4669 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4667 4713
imp 4714 89
imp 4662 4715
imp 4716 89
imp 1096 4717
imp 999 4718
imp 1184 4719
imp 4298 4720
imp 4264 4721
all 4722
all 4723
all 4724
all 4725
= 1033 1156
= 2953 527
imp 4728 89
all 4729
imp 4730 89
imp 4731 1102
= 1104 1119
imp 4733 89
all 4734
imp 4735 89
= 1109 2627
imp 2999 1193
imp 4738 89
imp 4739 89
imp 4737 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4736 4754
imp 4755 89
imp 4732 4756
imp 4757 89
imp 1096 4758
imp 999 4759
imp 1094 4760
imp 4422 4761
imp 4727 4762
all 4763
all 4764
all 4765
all 4766
all 4767
spec 1225 527 3567
spec 4768 127 4769
spec 4726 112 4770
spec 4657 379 4771
spec 4582 17 4772
spec 4482 1 4773
spec 4324 5 4774
= 4203 1
= 1 3712
+ 1 527
= 1104 4778
spec 15 379 3567
spec 4779 127 4780
refl 1686
law 4782
subst 4777 1686 4201 4781 4783
subst 4776 1686 527 3567 4784
mp 4202 4775 4785
mp 1070 4786 3567
mp 4092 4787 3567
mp 1094 4788 3567
* 5 17
* 4790 127
= 4791 1
* 59 112
= 1686 527
imp 1101 4162
imp 1184 4174
imp 4796 89
imp 4797 89
imp 1147 4798
imp 4799 89
imp 4800 89
imp 1110 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 1108 4815
imp 4816 89
imp 4795 4817
imp 4818 89
= 4254 534
imp 4820 89
all 4821
imp 4822 89
imp 4823 1102
= 4382 705
imp 4825 89
all 4826
imp 4827 89
= 4387 1035
imp 4446 1190
imp 4830 89
imp 4831 89
imp 4298 4832
imp 4833 89
imp 4834 89
imp 4829 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4828 4849
imp 4850 89
imp 4824 4851
imp 4852 89
= 3712 534
= 680 905
imp 4855 89
all 4856
imp 4857 89
+ 910 112
= 17 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4858 4864
imp 4865 89
imp 4866 89
imp 901 4867
imp 4868 89
imp 4869 89
imp 748 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
* 70 127
= 4879 112
imp 4878 4880
imp 1070 4881
imp 4228 4882
imp 4854 4883
imp 4853 4884
= 4375 705
imp 4886 89
all 4887
imp 4888 89
imp 4889 4380
= 4515 794
imp 4891 89
all 4892
imp 4893 89
= 4520 1156
imp 4545 4452
imp 4896 89
imp 4897 89
imp 4422 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4894 4915
imp 4916 89
imp 4890 4917
imp 4918 89
= 3458 705
imp 4252 4374
imp 1538 4921
imp 4349 4922
imp 4920 4923
imp 4919 4924
all 4925
= 3246 794
imp 4927 89
all 4928
imp 4929 89
imp 4930 4513
= 4589 894
imp 4932 89
all 4933
imp 4934 89
= 4594 1119
imp 4619 4551
imp 4937 89
imp 4938 89
imp 3290 4939
imp 4940 89
imp 4941 89
imp 4936 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4935 4956
imp 4957 89
imp 4931 4958
imp 4959 89
= 3618 794
imp 4373 3658
imp 2137 4962
imp 2296 4963
imp 4961 4964
imp 4960 4965
all 4966
all 4967
= 2162 894
imp 4969 89
all 4970
imp 4971 89
imp 4972 4587
= 4663 1035
imp 4974 89
all 4975
imp 4976 89
= 4668 1148
imp 4693 4625
imp 4979 89
imp 4980 89
imp 2209 4981
imp 4982 89
imp 4983 89
imp 4978 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4977 4998
imp 4999 89
imp 4973 5000
imp 5001 89
imp 999 4170
imp 1184 5003
imp 1147 5004
imp 1110 5005
imp 5002 5006
all 5007
all 5008
all 5009
= 2379 1035
imp 5011 89
all 5012
imp 5013 89
imp 5014 1102
+ 1035 1
= 5016 1156
imp 5017 89
all 5018
imp 5019 89
+ 1148 112
= 5021 1111
= 577 2184
imp 5023 89
all 5024
imp 5025 89
+ 2189 127
= 17 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5026 5032
imp 5033 89
imp 5034 89
imp 2180 5035
imp 5036 89
imp 5037 89
imp 748 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 1190
imp 5047 89
imp 5048 89
imp 2426 5049
imp 5050 89
imp 5051 89
imp 5022 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5020 5066
imp 5067 89
imp 5015 5068
imp 5069 89
imp 4446 1443
imp 4298 5071
imp 4829 5072
imp 5070 5073
all 5074
all 5075
all 5076
all 5077
imp 4422 1444
imp 4727 5079
imp 4758 5080
all 5081
all 5082
all 5083
all 5084
all 5085
spec 1453 527 3567
spec 5086 379 5087
spec 5078 112 5088
spec 5010 127 5089
spec 4968 17 5090
spec 4926 5 5091
spec 4885 1 5092
mp 4819 5093 3567
mp 4794 5094 3567
mp 1070 5095 3567
mp 1094 5096 3567
mp 4092 5097 3567
* 5 112
* 1 5099
* 69 127
= 1 5101
= 5101 1
* 4790 1
* 5 70
= 5104 5105
spec 86 1 3567
spec 85 5 5107
spec 5106 112 5108
* 1 127
= 5101 5110
* 1 17
= 70 5112
spec 66 5 3567
spec 5113 1 5114
refl 4793
law 5116
subst 5111 59 64 5115 5117
subst 5103 4199 5100 5109 5118
subst 5102 4793 5100 5119 5117
subst 4792 5100 4793 5120 5109
subst 4792 4793 17 5098 5121
mp 4200 4789 5122
mp 4198 3567 5123
intro 5124
gen 5125
mp 4094 4095 5126
intro 5127
dne 5128
mp 4157 3567 5129
intro 5130
gen 5131
mp 4094 4095 5132
intro 5133
dne 5134
mp 4126 3567 5135
intro 5136
gen 5137
mp 4094 4095 5138
intro 5139
dne 5140
intro 5141
intro 5142
gen 5143
gen 5144
gen 5145
gen 5146
mp 3446 4068 5147
intro 5148
+ 1587 1
= 5150 379
imp 5151 89
all 5152
imp 5153 89
imp 5154 1461
= 2083 1511
imp 5156 89
all 5157
imp 5158 89
= 2088 1120
= 169 2399
imp 5161 89
all 5162
imp 5163 89
imp 5164 772
all 5165
all 5166
s 2628
* 5168 5
s 5169
= 902 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 379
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
imp 5195 2140
imp 5196 89
imp 5197 89
imp 5160 5198
imp 5199 89
imp 5200 89
all 5201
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
imp 5159 5212
imp 5213 89
imp 5155 5214
imp 5215 89
imp 5216 2463
imp 2378 5217
imp 3245 5218
imp 3244 5219
all 5220
all 5221
all 5222
all 5223
all 5224
imp 5225 1357
imp 5226 89
imp 5227 89
imp 2359 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
+ 298 127
s 5237
+ 5238 1
= 5239 17
imp 5240 89
all 5241
imp 5242 89
imp 5243 191
= 25 5237
imp 5245 89
all 5246
imp 5247 89
+ 844 534
= 1033 5249
+ 1476 1156
= 169 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 772
all 5256
all 5257
+ 1043 894
s 5259
* 5260 5
s 5261
= 902 5262
imp 5263 89
all 5264
imp 5265 89
* 1 5262
+ 5267 379
= 17 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5266 5273
imp 5274 89
imp 5275 89
imp 5258 5276
imp 5277 89
imp 5278 89
imp 748 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 1735
imp 5288 89
imp 5289 89
imp 5250 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5248 5304
imp 5305 89
imp 5244 5306
imp 5307 89
imp 5236 5308
all 5309
all 5310
imp 3406 5311
all 5312
= 3246 127
imp 5314 89
all 5315
imp 5316 89
imp 5317 191
= 128 894
imp 5319 89
all 5320
imp 5321 89
= 1467 1119
imp 3290 2212
imp 5324 89
imp 5325 89
imp 5323 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5322 5340
imp 5341 89
imp 5318 5342
imp 5343 89
imp 5344 2462
imp 2161 5345
imp 2378 5346
imp 3245 5347
imp 3244 5348
all 5349
all 5350
all 5351
all 5352
all 5353
imp 5354 1357
imp 5355 89
imp 5356 89
imp 2359 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
s 1233
+ 5366 1
= 5367 17
imp 5368 89
all 5369
imp 5370 89
imp 5371 191
= 25 1233
imp 5373 89
all 5374
imp 5375 89
+ 0 527
= 1033 5377
+ 0 1035
= 169 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 772
all 5384
all 5385
+ 0 794
s 5387
* 5388 5
s 5389
= 902 5390
imp 5391 89
all 5392
imp 5393 89
* 1 5390
+ 5395 379
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
imp 5403 89
imp 5386 5404
imp 5405 89
imp 5406 89
imp 748 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 1735
imp 5416 89
imp 5417 89
imp 5378 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5376 5432
imp 5433 89
imp 5372 5434
imp 5435 89
imp 5365 5436
all 5437
all 5438
ind 3406
+ 0 127
s 5441
+ 5442 1
= 5443 112
imp 5444 89
all 5445
imp 5446 89
imp 5447 1461
= 113 5441
imp 5449 89
all 5450
imp 5451 89
+ 0 534
= 1771 5453
+ 0 1156
= 169 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 772
all 5460
all 5461
+ 0 894
s 5463
* 5464 5
s 5465
= 902 5466
imp 5467 89
all 5468
imp 5469 89
* 1 5466
+ 5471 379
= 17 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5470 5477
imp 5478 89
imp 5479 89
imp 5462 5480
imp 5481 89
imp 5482 89
imp 748 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 1823
imp 5492 89
imp 5493 89
imp 5454 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5452 5508
imp 5509 89
imp 5448 5510
imp 5511 89
+ 0 379
s 5513
+ 5514 1
= 5515 127
imp 5516 89
all 5517
imp 5518 89
imp 5519 3612
= 128 5513
imp 5521 89
all 5522
imp 5523 89
+ 0 705
= 1467 5525
+ 0 1119
= 169 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 772
all 5532
all 5533
s 5379
* 5535 5
s 5536
= 902 5537
imp 5538 89
all 5539
imp 5540 89
* 1 5537
+ 5542 379
= 17 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5541 5548
imp 5549 89
imp 5550 89
imp 5534 5551
imp 5552 89
imp 5553 89
imp 748 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 3665
imp 5563 89
imp 5564 89
imp 5526 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5524 5579
imp 5580 89
imp 5520 5581
imp 5582 89
imp 2266 191
imp 2296 3786
imp 5585 89
imp 5586 89
imp 2272 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 2271 5601
imp 5602 89
imp 5584 5603
imp 5604 89
imp 5605 89
all 5606
= 1097 17
imp 5608 89
all 5609
imp 5610 89
imp 5611 191
= 25 534
imp 5613 89
all 5614
imp 5615 89
= 1033 894
imp 1147 1735
imp 5618 89
imp 5619 89
imp 5617 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5616 5634
imp 5635 89
imp 5612 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
spec 2041 127 3567
spec 5641 112 5642
s 5377
+ 5644 1
= 5645 379
imp 5646 89
all 5647
imp 5648 89
imp 5649 4162
= 2083 5377
imp 5651 89
all 5652
imp 5653 89
= 2088 5387
+ 0 1148
= 169 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 772
all 5661
all 5662
s 5455
* 5664 5
s 5665
= 902 5666
imp 5667 89
all 5668
imp 5669 89
* 1 5666
+ 5671 379
= 17 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5670 5677
imp 5678 89
imp 5679 89
imp 5663 5680
imp 5681 89
imp 5682 89
imp 748 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 4177
imp 5692 89
imp 5693 89
imp 5655 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5654 5708
imp 5709 89
imp 5650 5710
imp 5711 89
= 7 527
imp 5713 89
all 5714
imp 5715 89
imp 5716 1102
= 1104 5
imp 5718 89
all 5719
imp 5720 89
= 1109 127
imp 1258 1193
imp 5723 89
imp 5724 89
imp 5722 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5721 5739
imp 5740 89
imp 5717 5741
imp 5742 89
= 1 5377
spec 3 379 3567
refl 5513
law 5746
subst 5744 5513 379 5745 5747
imp 1101 191
imp 1147 3959
imp 5750 89
imp 5751 89
imp 1110 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 1108 5766
imp 5767 89
imp 5749 5768
imp 5769 89
= 1 127
* 1643 17
s 5772
= 577 5773
imp 5774 89
all 5775
imp 5776 89
* 1 5773
+ 5778 127
= 112 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5777 5784
imp 5785 89
* 578 534
s 5787
= 680 5788
imp 5789 89
all 5790
imp 5791 89
* 1 5788
+ 5793 112
= 705 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5792 5799
imp 5800 89
* 1643 534
s 5802
= 2236 5803
imp 5804 89
all 5805
imp 5806 89
* 1 5803
+ 5808 2234
= 705 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5807 5814
imp 5815 89
imp 2233 5816
imp 2161 5817
imp 5801 5818
imp 2062 5819
imp 2061 5820
all 5821
all 5822
all 5823
all 5824
all 5825
* 51 17
s 5827
= 231 5828
imp 5829 89
all 5830
imp 5831 89
* 1 5828
+ 5833 0
= 112 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5832 5839
imp 5840 89
imp 3051 2251
imp 2161 5842
imp 2077 5843
imp 2952 5844
imp 2951 5845
all 5846
all 5847
all 5848
all 5849
all 5850
imp 1101 1461
imp 1184 1544
imp 5853 89
imp 5854 89
imp 1147 5855
imp 5856 89
imp 5857 89
imp 1110 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 1108 5872
imp 5873 89
imp 5852 5874
imp 5875 89
* 3062 112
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
imp 5891 2333
imp 5876 5892
imp 5851 5893
imp 2057 5894
= 902 1157
imp 5896 89
all 5897
imp 5898 89
= 892 1035
= 2953 127
imp 5901 89
all 5902
imp 5903 89
imp 5904 191
= 128 1119
imp 5906 89
all 5907
imp 5908 89
= 1467 2627
imp 2999 2212
imp 5911 89
imp 5912 89
imp 5910 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5909 5927
imp 5928 89
imp 5905 5929
imp 5930 89
imp 5931 2869
imp 2161 5932
imp 2784 5933
imp 5900 5934
imp 5899 5935
all 5936
all 5937
all 5938
all 5939
all 5940
imp 4823 1461
imp 4446 1544
imp 5943 89
imp 5944 89
imp 4298 5945
imp 5946 89
imp 5947 89
imp 4829 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 4828 5962
imp 5963 89
imp 5942 5964
imp 5965 89
s 938
* 5967 127
s 5968
= 7 5969
imp 5970 89
all 5971
imp 5972 89
* 1 5969
+ 5974 5
= 379 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 5973 5980
imp 5981 89
imp 5982 2333
imp 5966 5983
imp 5941 5984
imp 2536 5985
all 5986
= 527 2050
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 2048 5992
imp 5993 89
= 902 1120
imp 5995 89
all 5996
imp 5997 89
= 892 1156
= 1035 2070
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 2068 6004
imp 6005 89
+ 2728 1
= 6007 127
imp 6008 89
all 6009
imp 6010 89
imp 6011 191
= 128 1148
imp 6013 89
all 6014
imp 6015 89
= 1467 2181
= 169 2648
imp 6018 89
all 6019
imp 6020 89
imp 6021 772
all 6022
all 6023
* 2796 5
s 6025
= 902 6026
imp 6027 89
all 6028
imp 6029 89
* 1 6026
+ 6031 379
= 17 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6030 6037
imp 6038 89
imp 6039 89
imp 6024 6040
imp 6041 89
imp 6042 89
imp 748 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 2212
imp 6052 89
imp 6053 89
imp 6017 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6016 6068
imp 6069 89
imp 6012 6070
imp 6071 89
= 1035 2244
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 2242 6077
imp 6078 89
imp 6072 6079
imp 2161 6080
imp 6006 6081
imp 5999 6082
imp 5998 6083
all 6084
all 6085
all 6086
all 6087
all 6088
imp 4889 1461
imp 4545 1544
imp 6091 89
imp 6092 89
imp 4422 6093
imp 6094 89
imp 6095 89
imp 4895 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 4894 6110
imp 6111 89
imp 6090 6112
imp 6113 89
s 903
* 6115 112
s 6116
= 7 6117
imp 6118 89
all 6119
imp 6120 89
* 1 6117
+ 6122 5
= 527 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6121 6128
imp 6129 89
imp 6130 2333
imp 6114 6131
imp 6089 6132
imp 5994 6133
all 6134
all 6135
= 902 2728
imp 6137 89
all 6138
imp 6139 89
= 892 1119
+ 2537 1
= 6142 127
imp 6143 89
all 6144
imp 6145 89
imp 6146 191
= 128 1111
imp 6148 89
all 6149
imp 6150 89
= 1467 2398
= 169 2577
imp 6153 89
all 6154
imp 6155 89
imp 6156 772
all 6157
all 6158
* 3142 5
s 6160
= 902 6161
imp 6162 89
all 6163
imp 6164 89
* 1 6161
+ 6166 379
= 17 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
imp 6174 89
imp 6159 6175
imp 6176 89
imp 6177 89
imp 748 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 2212
imp 6187 89
imp 6188 89
imp 6152 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6151 6203
imp 6204 89
imp 6147 6205
imp 6206 89
imp 6207 2251
imp 2161 6208
imp 2077 6209
imp 6141 6210
imp 6140 6211
all 6212
all 6213
all 6214
all 6215
all 6216
imp 4930 1461
imp 4619 1544
imp 6219 89
imp 6220 89
imp 3290 6221
imp 6222 89
imp 6223 89
imp 4936 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 4935 6238
imp 6239 89
imp 6218 6240
imp 6241 89
* 1921 112
s 6243
= 7 6244
imp 6245 89
all 6246
imp 6247 89
* 1 6244
+ 6249 5
= 127 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6248 6255
imp 6256 89
imp 6257 2333
imp 6242 6258
imp 6217 6259
imp 2057 6260
all 6261
all 6262
all 6263
imp 2697 2251
imp 2161 6265
imp 2077 6266
imp 2062 6267
imp 2061 6268
all 6269
all 6270
all 6271
all 6272
all 6273
= 2162 379
imp 6275 89
all 6276
imp 6277 89
imp 6278 1461
= 2083 1035
imp 6280 89
all 6281
imp 6282 89
= 2088 1148
imp 2209 2140
imp 6285 89
imp 6286 89
imp 6284 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6283 6301
imp 6302 89
imp 6279 6303
imp 6304 89
imp 6305 2334
imp 6274 6306
imp 2057 6307
all 6308
all 6309
all 6310
all 6311
spec 2342 379 3567
spec 6312 127 6313
spec 6264 17 6314
spec 6136 5 6315
spec 5987 1 6316
spec 5895 112 6317
mp 5841 6318 3567
mp 5826 6319 3567
mp 5605 6320 3567
mp 5786 6321 3567
refl 112
law 6323
subst 5771 112 1 6322 6324
subst 5770 1 112 6325 3567
subst 5743 379 5513 5748 6326
mp 5712 3567 6327
intro 6328
gen 6329
mp 5607 5643 6330
intro 6331
dne 6332
intro 6333
mp 1356 3567 3567
intro 6335
intro 6336
mp 5355 3567 6337
intro 6338
dne 6339
mp 1356 6334 6340
intro 6341
mp 5354 3567 3567
intro 6343
intro 6344
mp 5355 3567 6345
intro 6346
dne 6347
mp 5354 6342 6348
intro 6349
mp 5356 3567 3567
intro 6351
intro 6352
mp 5358 3567 6353
intro 6354
dne 6355
mp 5356 6350 6356
intro 6357
mp 2359 3567 3567
intro 6359
intro 6360
mp 5358 3567 6361
intro 6362
dne 6363
mp 2359 6358 6364
intro 6365
mp 5359 6366 3567
mp 5583 3567 6367
intro 6368
gen 6369
mp 5361 3567 6370
intro 6371
dne 6372
mp 5512 3567 6373
intro 6374
gen 6375
mp 5364 3567 6376
intro 6377
dne 6378
intro 6379
gen 6380
gen 6381
mp 5439 5440 6382
imp 1461 89
= 17 193
imp 6385 89
all 6386
spec 198 5 3567
mp 6384 6388 3567
+ 576 379
s 6390
+ 6391 1
= 6392 112
imp 6393 89
all 6394
imp 6395 89
imp 6396 1461
= 113 6390
imp 6398 89
all 6399
imp 6400 89
+ 938 705
= 1771 6402
+ 1157 1119
= 169 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 772
all 6409
all 6410
+ 1511 1035
s 6412
* 6413 5
s 6414
= 902 6415
imp 6416 89
all 6417
imp 6418 89
* 1 6415
+ 6420 379
= 17 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 6419 6426
imp 6427 89
imp 6428 89
imp 6411 6429
imp 6430 89
imp 6431 89
imp 748 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 1823
imp 6441 89
imp 6442 89
imp 6403 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6401 6457
imp 6458 89
imp 6397 6459
imp 6460 89
imp 5931 2462
imp 2447 6462
imp 2378 6463
imp 3245 6464
imp 3244 6465
all 6466
all 6467
all 6468
all 6469
all 6470
imp 6471 1357
imp 6472 89
imp 6473 89
imp 2359 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
= 7 6
imp 6485 89
all 6486
imp 6487 89
imp 6072 2462
imp 3020 6489
imp 2378 6490
imp 2062 6491
imp 2363 6492
all 6493
all 6494
all 6495
all 6496
all 6497
imp 6498 832
imp 6499 89
imp 6500 89
imp 2359 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 2347 6512
= 6007 379
imp 6514 89
all 6515
imp 6516 89
imp 6517 1461
= 2083 1148
imp 6519 89
all 6520
imp 6521 89
= 2088 2181
imp 6051 2140
imp 6524 89
imp 6525 89
imp 6523 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6522 6540
imp 6541 89
imp 6518 6542
imp 6543 89
imp 6207 2462
imp 6544 6545
imp 2378 6546
imp 2062 6547
imp 2363 6548
all 6549
all 6550
all 6551
all 6552
all 6553
imp 6554 832
imp 6555 89
imp 6556 89
imp 2359 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 2347 6568
all 6569
= 6142 379
imp 6571 89
all 6572
imp 6573 89
imp 6574 1461
= 2083 1111
imp 6576 89
all 6577
imp 6578 89
= 2088 2398
imp 6186 2140
imp 6581 89
imp 6582 89
imp 6580 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6579 6597
imp 6598 89
imp 6575 6599
imp 6600 89
imp 6601 2463
imp 2378 6602
imp 2062 6603
imp 2363 6604
all 6605
all 6606
all 6607
all 6608
all 6609
imp 6610 832
imp 6611 89
imp 6612 89
imp 2359 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 2347 6624
all 6625
all 6626
spec 2490 112 3567
spec 6627 127 6628
spec 6570 1 6629
spec 6513 193 6630
spec 92 193 3567
mp 6488 6631 6632
+ 578 527
s 6634
+ 6635 1
= 6636 127
imp 6637 89
all 6638
imp 6639 89
imp 6640 3612
= 128 6634
imp 6642 89
all 6643
imp 6644 89
+ 903 794
= 1467 6646
+ 1120 1148
= 169 6648
imp 6649 89
all 6650
imp 6651 89
imp 6652 772
all 6653
all 6654
s 5251
* 6656 5
s 6657
= 902 6658
imp 6659 89
all 6660
imp 6661 89
* 1 6658
+ 6663 379
= 17 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6662 6669
imp 6670 89
imp 6671 89
imp 6655 6672
imp 6673 89
imp 6674 89
imp 748 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 3665
imp 6684 89
imp 6685 89
imp 6647 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6645 6700
imp 6701 89
imp 6641 6702
imp 6703 89
= 902 1587
imp 6705 89
all 6706
imp 6707 89
= 892 1043
imp 6709 6491
imp 6708 6710
all 6711
all 6712
all 6713
all 6714
all 6715
s 1643
* 6717 5
s 6718
= 680 6719
imp 6720 89
all 6721
imp 6722 89
* 1 6719
+ 6724 112
= 17 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6723 6730
imp 6731 89
imp 6732 89
imp 6716 6733
imp 6734 89
imp 6735 89
imp 2359 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
+ 756 1
= 6747 756
imp 6748 89
all 6749
imp 6750 89
s 298
= 8 6752
imp 6753 89
all 6754
imp 6755 89
imp 3094 6547
imp 2363 6757
all 6758
all 6759
all 6760
all 6761
all 6762
imp 6763 832
imp 6764 89
imp 6765 89
imp 2359 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6756 6777
s 6
imp 2697 2462
imp 6601 6780
imp 2378 6781
imp 2062 6782
imp 2363 6783
all 6784
all 6785
all 6786
all 6787
all 6788
imp 6789 832
imp 6790 89
imp 6791 89
imp 2359 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 2347 6803
all 6804
= 2629 379
imp 6806 89
all 6807
imp 6808 89
imp 6809 1461
= 2083 2627
imp 6811 89
all 6812
imp 6813 89
= 2088 2173
imp 2676 2140
imp 6816 89
imp 6817 89
imp 6815 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6814 6832
imp 6833 89
imp 6810 6834
imp 6835 89
imp 6836 2463
imp 2378 6837
imp 2062 6838
imp 2363 6839
all 6840
all 6841
all 6842
all 6843
all 6844
imp 6845 832
imp 6846 89
imp 6847 89
imp 2359 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 2347 6859
all 6860
all 6861
spec 2490 127 3567
spec 6862 379 6863
spec 6805 6 6864
spec 6778 6779 6865
spec 92 6779 3567
mp 6751 6866 6867
s 5249
+ 6869 1
= 6870 379
imp 6871 89
all 6872
imp 6873 89
imp 6874 4162
= 2083 5249
imp 6876 89
all 6877
imp 6878 89
= 2088 5259
+ 2728 1111
= 169 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 772
all 6886
all 6887
s 6404
* 6889 5
s 6890
= 902 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 379
= 17 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
imp 6904 89
imp 6888 6905
imp 6906 89
imp 6907 89
imp 748 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 4177
imp 6917 89
imp 6918 89
imp 6880 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6879 6933
imp 6934 89
imp 6875 6935
imp 6936 89
s 6402
+ 6938 1
= 6939 5
imp 6940 89
all 6941
imp 6942 89
imp 6943 1102
= 8 6402
imp 6945 89
all 6946
imp 6947 89
= 892 6412
+ 2537 2627
= 169 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 772
all 6955
all 6956
s 6648
* 6958 5
s 6959
= 902 6960
imp 6961 89
all 6962
imp 6963 89
* 1 6960
+ 6965 379
= 17 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6964 6971
imp 6972 89
imp 6973 89
imp 6957 6974
imp 6975 89
imp 6976 89
imp 748 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 965 1190
imp 6986 89
imp 6987 89
imp 6985 6988
imp 6989 89
imp 6990 89
imp 6949 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 6948 7005
imp 7006 89
imp 6944 7007
imp 7008 89
= 1 379
refl 127
law 7011
subst 7010 127 168 3567 7012
= 7 576
imp 7014 89
all 7015
imp 7016 89
imp 7017 1102
= 577 5
imp 7019 89
all 7020
imp 7021 89
= 1578 127
imp 1614 1190
imp 7024 89
imp 7025 89
imp 1258 7026
imp 7027 89
imp 7028 89
imp 7023 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7022 7043
imp 7044 89
imp 7018 7045
imp 7046 89
s 4203
s 3344
= 7049 1
+ 51 4203
= 1 5249
= 5249 1
+ 51 379
+ 7054 527
+ 51 527
+ 7056 1
+ 51 1104
= 7057 7058
+ 51 5
+ 7060 1
+ 51 8
= 7061 7062
all 7063
spec 23 51 3567
spec 7064 379 7065
spec 7059 527 7066
+ 1 534
= 5249 7068
= 844 1
+ 379 51
spec 4779 51 4780
+ 527 51
= 1 7073
= 7073 1
+ 379 0
s 7076
+ 527 0
s 7078
= 7079 193
add0 379
law 7081
refl 7077
law 7083
subst 7080 7076 379 7082 7084
addS 379 0
law 7086
subst 7075 7077 578 7085 7087
refl 7071
law 7089
subst 7074 7071 578 7088 7090
subst 7070 7071 7054 7072 7091
refl 6634
law 7093
subst 7069 578 7054 7092 7094
subst 7053 7055 7051 7067 7095
subst 7052 6634 7051 7096 7094
+ 4203 51
+ 3344 51
= 7099 1
+ 379 7056
+ 527 231
= 7102 7058
+ 534 8
+ 5 4382
= 7104 7105
all 7106
spec 34 379 3567
spec 7107 51 7108
spec 7103 527 7109
+ 379 7073
+ 534 51
+ 527 7112
= 7113 1104
= 4382 7068
spec 15 527 3567
spec 7115 51 7116
refl 7111
law 7118
subst 7114 7073 7056 7117 7119
+ 3344 1
+ 527 4382
= 7121 7122
+ 534 5
+ 7124 1
= 7125 7104
all 7126
spec 23 379 3567
spec 7127 527 7128
spec 7123 51 7129
subst 7100 7111 7101 7120 7130
subst 7100 7101 7051 7110 7131
= 1 7099
+ 4203 0
s 7134
+ 3344 0
s 7136
= 7137 193
add0 4203
law 7139
refl 7135
law 7141
subst 7138 7134 4203 7140 7142
addS 4203 0
law 7144
subst 7100 7135 7048 7143 7145
refl 7098
law 7147
subst 7133 7098 7048 7146 7148
subst 7050 7098 7051 7132 7149
subst 7050 7051 6634 7097 7150
s 4483
s 7152
+ 7153 1
= 7154 576
imp 7155 89
all 7156
imp 7157 89
imp 7158 191
= 577 7152
imp 7160 89
all 7161
imp 7162 89
+ 894 1035
s 7164
= 1578 7165
+ 1111 2627
s 7167
= 169 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 772
all 7173
all 7174
+ 1119 1148
s 7176
s 7177
* 7178 5
s 7179
= 902 7180
imp 7181 89
all 7182
imp 7183 89
* 1 7180
+ 7185 379
= 17 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7184 7191
imp 7192 89
imp 7193 89
imp 7175 7194
imp 7195 89
imp 7196 89
imp 748 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 1621
imp 7206 89
imp 7207 89
imp 7166 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7163 7222
imp 7223 89
imp 7159 7224
imp 7225 89
imp 3198 6489
imp 2378 7227
imp 6709 7228
imp 6708 7229
all 7230
all 7231
all 7232
all 7233
all 7234
= 2262 6719
imp 7236 89
all 7237
imp 7238 89
+ 6724 527
= 17 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7239 7245
imp 7246 89
imp 7247 89
imp 7235 7248
imp 7249 89
imp 7250 89
imp 2359 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 2061 6492
all 7260
all 7261
all 7262
all 7263
all 7264
* 1643 5
s 7266
= 577 7267
imp 7268 89
all 7269
imp 7270 89
* 1 7267
+ 7272 127
= 17 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7271 7278
imp 7279 89
imp 7280 89
imp 7265 7281
imp 7282 89
imp 7283 89
imp 2359 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 2952 6547
imp 2951 7293
all 7294
all 7295
all 7296
all 7297
all 7298
imp 7299 3078
imp 7300 89
imp 7301 89
imp 2359 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 3093 6757
all 7311
all 7312
all 7313
all 7314
all 7315
imp 7316 3118
imp 7317 89
imp 7318 89
imp 2359 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
s 2728
+ 7328 1
= 7329 379
imp 7330 89
all 7331
imp 7332 89
imp 7333 1461
= 2083 2728
imp 7335 89
all 7336
imp 7337 89
= 2088 2182
= 169 2649
imp 7340 89
all 7341
imp 7342 89
imp 7343 772
all 7344
all 7345
s 2796
* 7347 5
s 7348
= 902 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 379
= 17 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
imp 7362 89
imp 7346 7363
imp 7364 89
imp 7365 89
imp 748 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 7374 2140
imp 7375 89
imp 7376 89
imp 7339 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7338 7391
imp 7392 89
imp 7334 7393
imp 7394 89
imp 7395 6545
imp 2378 7396
imp 3094 7397
imp 3093 7398
all 7399
all 7400
all 7401
all 7402
all 7403
imp 7404 3220
imp 7405 89
imp 7406 89
imp 2359 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 2926
imp 7327 7416
imp 7310 7417
imp 5900 6782
imp 5899 7419
all 7420
all 7421
all 7422
all 7423
all 7424
* 5967 5
s 7426
= 2262 7427
imp 7428 89
all 7429
imp 7430 89
* 1 7427
+ 7432 527
= 17 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7431 7438
imp 7439 89
imp 7440 89
imp 7425 7441
imp 7442 89
imp 7443 89
imp 2359 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
s 1157
= 902 7453
imp 7454 89
all 7455
imp 7456 89
= 892 1476
imp 7458 6782
imp 7457 7459
all 7460
all 7461
all 7462
all 7463
all 7464
s 5967
* 7466 5
s 7467
= 577 7468
imp 7469 89
all 7470
imp 7471 89
* 1 7468
+ 7473 127
= 17 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 7472 7479
imp 7480 89
imp 7481 89
imp 7465 7482
imp 7483 89
imp 7484 89
imp 2359 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
+ 2723 1
= 7494 379
imp 7495 89
all 7496
imp 7497 89
imp 7498 1461
= 2083 2537
imp 7500 89
all 7501
imp 7502 89
= 2088 2399
= 169 2578
imp 7505 89
all 7506
imp 7507 89
imp 7508 772
all 7509
all 7510
s 3142
* 7512 5
s 7513
= 902 7514
imp 7515 89
all 7516
imp 7517 89
* 1 7514
+ 7519 379
= 17 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7518 7525
imp 7526 89
imp 7527 89
imp 7511 7528
imp 7529 89
imp 7530 89
imp 748 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 2140
imp 7540 89
imp 7541 89
imp 7504 7542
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
imp 7553 89
all 7554
imp 7555 89
imp 7503 7556
imp 7557 89
imp 7499 7558
imp 7559 89
imp 7560 6780
imp 2378 7561
imp 7458 7562
imp 7457 7563
all 7564
all 7565
all 7566
all 7567
all 7568
= 680 7468
imp 7570 89
all 7571
imp 7572 89
+ 7473 112
= 17 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7573 7579
imp 7580 89
imp 7581 89
imp 7569 7582
imp 7583 89
imp 7584 89
imp 2359 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
= 1 135
imp 7593 7594
imp 7493 7595
imp 7452 7596
all 7597
= 2558 127
imp 7599 89
all 7600
imp 7601 89
imp 7602 191
= 128 2181
imp 7604 89
all 7605
imp 7606 89
= 1467 2390
imp 2605 2212
imp 7609 89
imp 7610 89
imp 7608 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7607 7625
imp 7626 89
imp 7603 7627
imp 7628 89
imp 7629 2462
imp 6836 7630
imp 2378 7631
imp 5999 7632
imp 5998 7633
all 7634
all 7635
all 7636
all 7637
all 7638
* 6115 5
s 7640
= 902 7641
imp 7642 89
all 7643
imp 7644 89
* 1 7641
+ 7646 379
= 17 7647
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 7645 7652
imp 7653 89
imp 7654 89
imp 7639 7655
imp 7656 89
imp 7657 89
imp 2359 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
= 902 3130
imp 7667 89
all 7668
imp 7669 89
= 892 1157
imp 7671 7632
imp 7670 7672
all 7673
all 7674
all 7675
all 7676
all 7677
s 6115
* 7679 5
s 7680
= 577 7681
imp 7682 89
all 7683
imp 7684 89
* 1 7681
+ 7686 127
= 17 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7685 7692
imp 7693 89
imp 7694 89
imp 7678 7695
imp 7696 89
imp 7697 89
imp 2359 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
+ 5168 1
= 7707 379
imp 7708 89
all 7709
imp 7710 89
imp 7711 1461
= 2083 2628
imp 7713 89
all 7714
imp 7715 89
= 2088 2972
s 2640
= 169 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 772
all 7723
all 7724
s 2649
* 7726 5
s 7727
= 902 7728
imp 7729 89
all 7730
imp 7731 89
* 1 7728
+ 7733 379
= 17 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7732 7739
imp 7740 89
imp 7741 89
imp 7725 7742
imp 7743 89
imp 7744 89
imp 748 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 2140
imp 7754 89
imp 7755 89
imp 7717 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7716 7770
imp 7771 89
imp 7712 7772
imp 7773 89
imp 7774 7630
imp 2378 7775
imp 7671 7776
imp 7670 7777
all 7778
all 7779
all 7780
all 7781
all 7782
= 680 7681
imp 7784 89
all 7785
imp 7786 89
+ 7686 112
= 17 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7787 7793
imp 7794 89
imp 7795 89
imp 7783 7796
imp 7797 89
imp 7798 89
imp 2359 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 2926
imp 7706 7808
imp 7666 7809
all 7810
all 7811
+ 2399 1
= 7813 127
imp 7814 89
all 7815
imp 7816 89
imp 7817 191
= 128 2398
imp 7819 89
all 7820
imp 7821 89
= 1467 2964
v n26
= 169 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 772
all 7829
all 7830
* 7718 5
s 7832
= 902 7833
imp 7834 89
all 7835
imp 7836 89
* 1 7833
+ 7838 379
= 17 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7837 7844
imp 7845 89
imp 7846 89
imp 7831 7847
imp 7848 89
imp 7849 89
imp 748 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 2212
imp 7859 89
imp 7860 89
imp 7823 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7822 7875
imp 7876 89
imp 7818 7877
imp 7878 89
imp 7879 2462
imp 2626 7880
imp 2378 7881
imp 2952 7882
imp 2951 7883
all 7884
all 7885
all 7886
all 7887
all 7888
imp 7889 3078
imp 7890 89
imp 7891 89
imp 2359 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 3094 7882
imp 3093 7901
all 7902
all 7903
all 7904
all 7905
all 7906
imp 7907 3118
imp 7908 89
imp 7909 89
imp 2359 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 2854 7880
imp 2378 7919
imp 3094 7920
imp 3093 7921
all 7922
all 7923
all 7924
all 7925
all 7926
imp 7927 3220
imp 7928 89
imp 7929 89
imp 2359 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 2926
imp 7918 7939
imp 7900 7940
all 7941
all 7942
all 7943
= 7813 379
imp 7945 89
all 7946
imp 7947 89
imp 7948 1461
= 2083 2398
imp 7950 89
all 7951
imp 7952 89
= 2088 2964
imp 7858 2140
imp 7955 89
imp 7956 89
imp 7954 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7953 7971
imp 7972 89
imp 7949 7973
imp 7974 89
imp 7975 3052
imp 2378 7976
imp 2952 7977
imp 2951 7978
all 7979
all 7980
all 7981
all 7982
all 7983
imp 7984 3078
imp 7985 89
imp 7986 89
imp 2359 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 3094 7977
imp 3093 7996
all 7997
all 7998
all 7999
all 8000
all 8001
imp 8002 3118
imp 8003 89
imp 8004 89
imp 2359 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
s 2399
+ 8014 1
= 8015 379
imp 8016 89
all 8017
imp 8018 89
imp 8019 1461
= 2083 2399
imp 8021 89
all 8022
imp 8023 89
= 2088 3142
s 7824
= 169 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 772
all 8031
all 8032
s 7718
* 8034 5
s 8035
= 902 8036
imp 8037 89
all 8038
imp 8039 89
* 1 8036
+ 8041 379
= 17 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8040 8047
imp 8048 89
imp 8049 89
imp 8033 8050
imp 8051 89
imp 8052 89
imp 748 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 2140
imp 8062 89
imp 8063 89
imp 8025 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8024 8078
imp 8079 89
imp 8020 8080
imp 8081 89
imp 8082 3052
imp 2378 8083
imp 3094 8084
imp 3093 8085
all 8086
all 8087
all 8088
all 8089
all 8090
imp 8091 3220
imp 8092 89
imp 8093 89
imp 2359 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 2926
imp 8013 8103
imp 7995 8104
all 8105
all 8106
all 8107
all 8108
spec 3239 379 3567
spec 8109 527 8110
spec 7944 17 8111
spec 7812 5 8112
spec 7598 1 8113
spec 7418 112 8114
mp 7292 8115 3567
mp 6744 8116 3567
= 902 903
imp 8118 89
all 8119
imp 8120 89
= 892 534
imp 8122 7397
imp 8121 8123
all 8124
all 8125
all 8126
all 8127
all 8128
* 6752 5
s 8130
= 1097 8131
imp 8132 89
all 8133
imp 8134 89
* 1 8131
+ 8136 534
= 17 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8135 8142
imp 8143 89
imp 8144 89
imp 8129 8145
imp 8146 89
imp 8147 89
imp 2359 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
subst 8156 127 168 3567 3567
mp 7259 8117 8157
subst 5771 112 8 8158 6324
+ 7049 1
= 8160 298
imp 8161 89
all 8162
imp 8163 89
imp 8164 191
= 680 3344
imp 8166 89
all 8167
imp 8168 89
= 1912 3354
+ 1148 1111
= 169 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 772
all 8176
all 8177
+ 1156 1119
s 8179
* 8180 5
s 8181
= 902 8182
imp 8183 89
all 8184
imp 8185 89
* 1 8182
+ 8187 379
= 17 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8186 8193
imp 8194 89
imp 8195 89
imp 8178 8196
imp 8197 89
imp 8198 89
imp 748 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 1951
imp 8208 89
imp 8209 89
imp 8170 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8169 8224
imp 8225 89
imp 8165 8226
imp 8227 89
= 8160 112
imp 8229 89
all 8230
imp 8231 89
imp 8232 1461
= 113 3344
imp 8234 89
all 8235
imp 8236 89
= 1771 3354
imp 8207 1823
imp 8239 89
imp 8240 89
imp 8238 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8237 8255
imp 8256 89
imp 8233 8257
imp 8258 89
+ 7152 1
= 8260 127
imp 8261 89
all 8262
imp 8263 89
imp 8264 3612
= 128 4483
imp 8266 89
all 8267
imp 8268 89
= 1467 7164
= 169 7167
imp 8271 89
all 8272
imp 8273 89
imp 8274 772
all 8275
all 8276
* 7177 5
s 8278
= 902 8279
imp 8280 89
all 8281
imp 8282 89
* 1 8279
+ 8284 379
= 17 8285
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
imp 8283 8290
imp 8291 89
imp 8292 89
imp 8277 8293
imp 8294 89
imp 8295 89
imp 748 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 3665
imp 8305 89
imp 8306 89
imp 8270 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8269 8321
imp 8322 89
imp 8265 8323
imp 8324 89
= 8260 576
imp 8326 89
all 8327
imp 8328 89
imp 8329 191
= 577 4483
imp 8331 89
all 8332
imp 8333 89
= 1578 7164
imp 8304 1621
imp 8336 89
imp 8337 89
imp 8335 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8334 8352
imp 8353 89
imp 8330 8354
imp 8355 89
= 25 0
imp 7158 8357
+ 527 127
* 59 8359
= 8360 17
imp 8361 89
imp 999 8362
imp 8363 89
imp 8364 89
imp 1614 8365
imp 8366 89
imp 8367 89
imp 7205 8368
imp 8369 89
imp 8370 89
imp 7166 8371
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
imp 7163 8385
imp 8386 89
imp 8358 8387
imp 8388 89
imp 8356 8389
imp 8325 8390
+ 705 794
s 8392
+ 8393 1
= 8394 379
imp 8395 89
all 8396
imp 8397 89
imp 8398 1461
= 2083 8392
imp 8400 89
all 8401
imp 8402 89
= 2088 3346
+ 2627 2181
= 169 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 772
all 8410
all 8411
s 8171
* 8413 5
s 8414
= 902 8415
imp 8416 89
all 8417
imp 8418 89
* 1 8415
+ 8420 379
= 17 8421
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 8419 8426
imp 8427 89
imp 8428 89
imp 8412 8429
imp 8430 89
imp 8431 89
imp 748 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 2140
imp 8441 89
imp 8442 89
imp 8404 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8403 8457
imp 8458 89
imp 8399 8459
imp 8460 89
= 8394 578
imp 8462 89
all 8463
imp 8464 89
imp 8465 191
= 902 8392
imp 8467 89
all 8468
imp 8469 89
+ 903 112
= 8471 3346
= 577 1660
imp 8473 89
all 8474
imp 8475 89
+ 1665 127
= 17 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8476 8482
imp 8483 89
imp 8484 89
imp 1657 8485
imp 8486 89
imp 8487 89
imp 748 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 1618
imp 8497 89
imp 8498 89
imp 8440 8499
imp 8500 89
imp 8501 89
imp 8472 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8470 8516
imp 8517 89
imp 8466 8518
imp 8519 89
s 8393
+ 8521 1
= 8522 578
imp 8523 89
all 8524
imp 8525 89
imp 8526 216
= 902 8393
imp 8528 89
all 8529
imp 8530 89
s 3346
= 8471 8532
s 8405
= 169 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 772
all 8539
all 8540
s 8413
* 8542 5
s 8543
= 902 8544
imp 8545 89
all 8546
imp 8547 89
* 1 8544
+ 8549 379
= 17 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8548 8555
imp 8556 89
imp 8557 89
imp 8541 8558
imp 8559 89
imp 8560 89
imp 748 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8496 1692
imp 8570 89
imp 8571 89
imp 8569 8572
imp 8573 89
imp 8574 89
imp 8533 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8531 8589
imp 8590 89
imp 8527 8591
imp 8592 89
imp 8520 8593
imp 8461 8594
all 8595
+ 3355 1
= 8597 112
imp 8598 89
all 8599
imp 8600 89
imp 8601 1461
= 113 3354
imp 8603 89
all 8604
imp 8605 89
= 1771 8179
+ 2181 2398
= 169 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 772
all 8613
all 8614
* 7168 5
s 8616
= 902 8617
imp 8618 89
all 8619
imp 8620 89
* 1 8617
+ 8622 379
= 17 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8621 8628
imp 8629 89
imp 8630 89
imp 8615 8631
imp 8632 89
imp 8633 89
imp 748 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 1823
imp 8643 89
imp 8644 89
imp 8607 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8606 8659
imp 8660 89
imp 8602 8661
imp 8662 89
= 8597 298
imp 8664 89
all 8665
imp 8666 89
imp 8667 191
= 680 3354
imp 8669 89
all 8670
imp 8671 89
= 1912 8179
imp 8642 1951
imp 8674 89
imp 8675 89
imp 8673 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8672 8690
imp 8691 89
imp 8668 8692
imp 8693 89
s 3355
+ 8695 1
= 8696 298
imp 8697 89
all 8698
imp 8699 89
imp 8700 216
= 680 3355
imp 8702 89
all 8703
imp 8704 89
= 1912 8180
s 8608
= 169 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 772
all 8712
all 8713
s 7168
* 8715 5
s 8716
= 902 8717
imp 8718 89
all 8719
imp 8720 89
* 1 8717
+ 8722 379
= 17 8723
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
imp 8721 8728
imp 8729 89
imp 8730 89
imp 8714 8731
imp 8732 89
imp 8733 89
imp 748 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 2010
imp 8743 89
imp 8744 89
imp 8706 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8705 8759
imp 8760 89
imp 8701 8761
imp 8762 89
imp 8694 8763
imp 8663 8764
all 8765
all 8766
spec 2036 4203 3567
spec 8767 17 8768
spec 8596 5 8769
spec 8391 1 8770
= 680 3064
imp 8772 89
all 8773
imp 8774 89
+ 3069 112
= 17 8776
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 8775 8781
imp 8782 89
imp 8783 89
imp 7299 8784
imp 8785 89
imp 8786 89
imp 2359 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8264 191
imp 8304 2212
imp 8797 89
imp 8798 89
imp 8270 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8269 8813
imp 8814 89
imp 8796 8815
imp 8816 89
imp 8795 8817
imp 3245 6782
imp 3244 8819
all 8820
all 8821
all 8822
all 8823
all 8824
imp 8825 1357
imp 8826 89
imp 8827 89
imp 2359 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
= 8394 17
imp 8837 89
all 8838
imp 8839 89
imp 8840 191
= 25 8392
imp 8842 89
all 8843
imp 8844 89
= 1033 3346
imp 8440 1735
imp 8847 89
imp 8848 89
imp 8846 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8845 8863
imp 8864 89
imp 8841 8865
imp 8866 89
imp 8836 8867
all 8868
spec 8869 17 3567
spec 8818 5 8870
mp 7292 8871 3567
mp 8259 8771 8872
imp 7316 3220
imp 8874 89
imp 8875 89
imp 2359 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 8356
spec 8869 168 3567
spec 8885 1 8886
mp 6744 8887 3567
mp 8228 8873 8888
subst 7226 8 112 8159 8889
subst 7047 7048 6634 7151 8890
subst 7009 168 127 7013 8891
mp 6937 3567 8892
intro 8893
gen 8894
mp 6746 6868 8895
intro 8896
dne 8897
mp 6704 3567 8898
intro 8899
gen 8900
mp 6484 6633 8901
intro 8902
dne 8903
mp 6461 3567 8904
intro 8905
gen 8906
mp 6387 6389 8907
intro 8908
dne 8909
mp 5308 3567 8910
intro 8911
= 902 51
imp 8913 89
all 8914
imp 8915 89
= 892 0
imp 8917 5218
imp 8916 8918
all 8919
all 8920
all 8921
all 8922
all 8923
* 732 5
s 8925
= 680 8926
imp 8927 89
all 8928
imp 8929 89
* 1 8926
+ 8931 112
= 17 8932
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 8930 8937
imp 8938 89
imp 8939 89
imp 8924 8940
imp 8941 89
imp 8942 89
imp 2359 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
= 6392 5
imp 8952 89
all 8953
imp 8954 89
imp 8955 1461
= 8 6390
imp 8957 89
all 8958
imp 8959 89
= 892 6402
imp 965 1544
imp 8962 89
imp 8963 89
imp 6440 8964
imp 8965 89
imp 8966 89
imp 8961 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8960 8981
imp 8982 89
imp 8956 8983
imp 8984 89
= 1 17
refl 5
law 8987
subst 8986 5 0 3567 8988
= 6392 0
imp 8990 89
all 8991
imp 8992 89
imp 8993 1461
= 2 6390
imp 8995 89
all 8996
imp 8997 89
= 1233 6402
imp 1282 1544
imp 9000 89
imp 9001 89
imp 6440 9002
imp 9003 89
imp 9004 89
imp 8999 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 8998 9019
imp 9020 89
imp 8994 9021
imp 9022 89
= 6636 0
imp 9024 89
all 9025
imp 9026 89
imp 9027 3612
= 2 6634
imp 9029 89
all 9030
imp 9031 89
= 1233 6646
imp 1282 3662
imp 9034 89
imp 9035 89
imp 6683 9036
imp 9037 89
imp 9038 89
imp 9033 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9032 9053
imp 9054 89
imp 9028 9055
imp 9056 89
= 6870 0
imp 9058 89
all 9059
imp 9060 89
imp 9061 191
= 2 5249
imp 9063 89
all 9064
imp 9065 89
= 1233 5259
imp 1282 1618
imp 9068 89
imp 9069 89
imp 6916 9070
imp 9071 89
imp 9072 89
imp 9067 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9066 9087
imp 9088 89
imp 9062 9089
imp 9090 89
= 1 112
= 733 8926
imp 9093 89
all 9094
imp 9095 89
+ 8931 51
= 17 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9096 9102
imp 9103 89
* 732 17
s 9105
= 577 9106
imp 9107 89
all 9108
imp 9109 89
* 1 9106
+ 9111 127
= 112 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 9110 9117
imp 9118 89
= 7 9106
imp 9120 89
all 9121
imp 9122 89
+ 9111 5
= 112 9124
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 9123 9129
imp 9130 89
= 112 1
imp 9131 9132
imp 9119 9133
* 732 112
s 9135
= 169 9136
imp 9137 89
all 9138
imp 9139 89
* 1 9136
+ 9141 17
= 127 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 9140 9147
imp 9148 89
= 7 9136
imp 9150 89
all 9151
imp 9152 89
+ 9141 5
= 127 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 9153 9159
imp 9160 89
imp 9161 104
imp 9149 9162
all 9163
= 527 477
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 475 9169
imp 9170 89
= 527 632
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
imp 631 9176
imp 9177 89
imp 9178 104
imp 9171 9179
all 9180
all 9181
all 9182
spec 645 5 3567
spec 9183 1 9184
spec 643 51 9185
spec 9164 17 9186
spec 9134 51 9187
mp 8939 9188 3567
* 51 51
+ 0 9190
= 9191 1
+ 0 51
spec 3 51 3567
= 9191 2
spec 56 51 3567
refl 9191
law 9197
subst 9195 9190 51 9196 9198
subst 9192 9193 51 9194 9199
= 2262 0
imp 9201 89
all 9202
imp 9203 89
imp 9204 1231
= 2 527
imp 9206 89
all 9207
imp 9208 89
= 1233 794
imp 2296 1291
imp 9211 89
imp 9212 89
imp 9210 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9209 9227
imp 9228 89
imp 9205 9229
imp 9230 89
= 1644 0
imp 9232 89
all 9233
imp 9234 89
imp 9235 1231
= 2 578
imp 9237 89
all 9238
imp 9239 89
= 1233 903
imp 1685 1291
imp 9242 89
imp 9243 89
imp 9241 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9240 9258
imp 9259 89
imp 9236 9260
imp 9261 89
+ 0 0
= 9263 0
= 231 51
imp 9265 89
all 9266
imp 9267 89
+ 3062 1
= 9269 0
imp 9270 89
all 9271
imp 9272 89
imp 9273 1231
= 2 844
imp 9275 89
all 9276
imp 9277 89
= 1233 1043
= 169 2728
imp 9280 89
all 9281
imp 9282 89
imp 9283 772
all 9284
all 9285
* 7453 5
s 9287
= 902 9288
imp 9289 89
all 9290
imp 9291 89
* 1 9288
+ 9293 379
= 17 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 9292 9299
imp 9300 89
imp 9301 89
imp 9286 9302
imp 9303 89
imp 9304 89
imp 748 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 1291
imp 9314 89
imp 9315 89
imp 9279 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9278 9330
imp 9331 89
imp 9274 9332
imp 9333 89
= 1097 0
imp 9335 89
all 9336
imp 9337 89
imp 9338 191
= 2 534
imp 9340 89
all 9341
imp 9342 89
= 1233 894
imp 1147 9070
imp 9345 89
imp 9346 89
imp 9344 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9343 9361
imp 9362 89
imp 9339 9363
imp 9364 89
+ 0 734
s 9366
+ 9367 1
= 9368 9106
imp 9369 89
all 9370
imp 9371 89
+ 9111 9366
= 112 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 9372 9378
imp 9379 89
imp 9365 9380
imp 9334 9381
imp 5841 9382
imp 9264 9383
imp 9268 9384
+ 5967 1
= 9386 0
imp 9387 89
all 9388
imp 9389 89
imp 9390 1461
= 2 938
imp 9392 89
all 9393
imp 9394 89
= 1233 1511
= 169 2537
imp 9397 89
all 9398
imp 9399 89
imp 9400 772
all 9401
all 9402
* 3130 5
s 9404
= 902 9405
imp 9406 89
all 9407
imp 9408 89
* 1 9405
+ 9410 379
= 17 9411
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 9409 9416
imp 9417 89
imp 9418 89
imp 9403 9419
imp 9420 89
imp 9421 89
imp 748 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 9002
imp 9431 89
imp 9432 89
imp 9396 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9395 9447
imp 9448 89
imp 9391 9449
imp 9450 89
= 4254 0
imp 9452 89
all 9453
imp 9454 89
imp 9455 191
= 2 705
imp 9457 89
all 9458
imp 9459 89
= 1233 1035
imp 4298 9070
imp 9462 89
imp 9463 89
imp 9461 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9460 9478
imp 9479 89
imp 9456 9480
imp 9481 89
+ 0 69
s 9483
+ 9484 1
= 9485 9136
imp 9486 89
all 9487
imp 9488 89
+ 9141 9483
= 127 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9489 9495
imp 9496 89
imp 9482 9497
imp 9451 9498
imp 2057 9499
imp 9264 9500
imp 9268 9501
all 9502
= 680 2523
imp 9504 89
all 9505
imp 9506 89
+ 2528 112
= 379 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9507 9513
imp 9514 89
+ 6115 1
= 9516 0
imp 9517 89
all 9518
imp 9519 89
imp 9520 1461
= 2 903
imp 9522 89
all 9523
imp 9524 89
= 1233 1476
= 169 2628
imp 9527 89
all 9528
imp 9529 89
imp 9530 772
all 9531
all 9532
* 7328 5
s 9534
= 902 9535
imp 9536 89
all 9537
imp 9538 89
* 1 9535
+ 9540 379
= 17 9541
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 9539 9546
imp 9547 89
imp 9548 89
imp 9533 9549
imp 9550 89
imp 9551 89
imp 748 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 9002
imp 9561 89
imp 9562 89
imp 9526 9563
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
imp 9525 9577
imp 9578 89
imp 9521 9579
imp 9580 89
= 4375 0
imp 9582 89
all 9583
imp 9584 89
imp 9585 191
= 2 794
imp 9587 89
all 9588
imp 9589 89
= 1233 1156
imp 4422 9070
imp 9592 89
imp 9593 89
imp 9591 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9590 9608
imp 9609 89
imp 9586 9610
imp 9611 89
* 732 127
s 9613
= 2236 9614
imp 9615 89
all 9616
imp 9617 89
* 1 9614
+ 9619 2234
= 379 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9618 9625
imp 9626 89
imp 9612 9627
imp 9581 9628
imp 9515 9629
imp 9264 9630
imp 9268 9631
all 9632
all 9633
= 1233 0
* 51 379
s 9636
= 680 9637
imp 9638 89
all 9639
imp 9640 89
* 1 9637
+ 9642 112
= 527 9643
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 9641 9648
imp 9649 89
+ 1921 1
= 9651 0
imp 9652 89
all 9653
imp 9654 89
imp 9655 1461
= 2 1043
imp 9657 89
all 9658
imp 9659 89
= 1233 1157
= 169 2182
imp 9662 89
all 9663
imp 9664 89
imp 9665 772
all 9666
all 9667
* 2723 5
s 9669
= 902 9670
imp 9671 89
all 9672
imp 9673 89
* 1 9670
+ 9675 379
= 17 9676
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
imp 9674 9681
imp 9682 89
imp 9683 89
imp 9668 9684
imp 9685 89
imp 9686 89
imp 748 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 9002
imp 9696 89
imp 9697 89
imp 9661 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9660 9712
imp 9713 89
imp 9656 9714
imp 9715 89
* 732 379
s 9717
= 2236 9718
imp 9719 89
all 9720
imp 9721 89
* 1 9718
+ 9723 2234
= 527 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9722 9729
imp 9730 89
imp 5344 9731
imp 9716 9732
imp 9650 9733
imp 9635 9734
imp 9268 9735
all 9736
all 9737
all 9738
spec 8923 0 3567
spec 9739 0 9740
spec 9634 0 9741
spec 9503 51 9742
spec 9385 51 9743
spec 92 51 3567
mp 9268 9744 9745
add0 0
law 9747
mp 9264 9746 9748
mp 2359 9749 3567
spec 1312 576 3567
mp 9262 9750 9751
spec 1312 379 3567
mp 9231 9752 9753
subst 9131 9191 51 9200 9754
mp 9104 9189 9755
refl 17
law 9757
subst 9092 17 51 9756 9758
spec 1312 6390 3567
subst 9091 51 17 9759 9760
intro 9761
mp 8939 3567 3567
intro 9763
intro 9764
mp 8941 3567 9765
intro 9766
dne 9767
mp 8939 9762 9768
intro 9769
mp 8924 3567 3567
intro 9771
intro 9772
mp 8941 3567 9773
intro 9774
dne 9775
mp 8924 9770 9776
intro 9777
mp 8942 3567 3567
intro 9779
intro 9780
mp 8944 3567 9781
intro 9782
dne 9783
mp 8942 9778 9784
intro 9785
mp 8944 3567 6361
intro 9787
dne 9788
mp 2359 9786 9789
intro 9790
mp 8945 9791 3567
mp 9057 3567 9792
intro 9793
gen 9794
mp 8947 3567 9795
intro 9796
dne 9797
mp 9023 3567 9798
intro 9799
gen 9800
mp 8950 3567 9801
intro 9802
dne 9803
subst 8985 0 5 8989 9804
intro 9805
+ 1658 1
= 9807 379
imp 9808 89
all 9809
imp 9810 89
imp 9811 1461
= 2083 1476
imp 9813 89
all 9814
imp 9815 89
= 2088 2728
= 169 2972
imp 9818 89
all 9819
imp 9820 89
imp 9821 772
all 9822
all 9823
* 2785 5
s 9825
= 902 9826
imp 9827 89
all 9828
imp 9829 89
* 1 9826
+ 9831 379
= 17 9832
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
imp 9830 9837
imp 9838 89
imp 9839 89
imp 9824 9840
imp 9841 89
imp 9842 89
imp 748 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 2140
imp 9852 89
imp 9853 89
imp 9817 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9816 9868
imp 9869 89
imp 9812 9870
imp 9871 89
imp 9872 3052
imp 2378 9873
imp 8122 9874
imp 8121 9875
all 9876
all 9877
all 9878
all 9879
all 9880
= 577 8131
imp 9882 89
all 9883
imp 9884 89
+ 8136 127
= 17 9886
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 9885 9891
imp 9892 89
imp 9893 89
imp 9881 9894
imp 9895 89
imp 9896 89
imp 2359 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
subst 9905 5 0 3567 3567
mp 8951 9806 9906
mp 5308 3567 9907
intro 9908
mp 6384 8912 9909
intro 9910
dne 9911
intro 9912
gen 9913
gen 9914
intro 9915
gen 9916
mp 5313 6383 9917
gen 9918
mp 3408 5149 9919
intro 9920
= 5 3906
= 17 892
imp 6601 6489
imp 2378 9924
imp 7671 9925
imp 7670 9926
all 9927
all 9928
all 9929
all 9930
all 9931
= 2262 7681
imp 9933 89
all 9934
imp 9935 89
+ 7686 527
= 17 9937
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
imp 9936 9942
imp 9943 89
imp 9944 89
imp 9932 9945
imp 9946 89
imp 9947 89
imp 2359 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
= 112 1686
= 127 3712
imp 2854 6780
imp 2378 9958
imp 2729 9959
imp 2727 9960
all 9961
all 9962
all 9963
all 9964
all 9965
* 2895 5
s 9967
= 1097 9968
imp 9969 89
all 9970
imp 9971 89
* 1 9968
+ 9973 534
= 17 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 9972 9979
imp 9980 89
imp 9981 89
imp 9966 9982
imp 9983 89
imp 9984 89
imp 2359 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
all 9991
= 379 3458
= 527 3618
* 2895 112
s 9995
= 4254 9996
imp 9997 89
all 9998
imp 9999 89
* 1 9996
+ 10001 705
= 127 10002
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 10000 10007
imp 10008 89
* 1587 379
s 10010
= 4375 10011
imp 10012 89
all 10013
imp 10014 89
* 1 10011
+ 10016 794
= 527 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10015 10022
imp 10023 89
imp 2626 6265
imp 2077 10025
imp 2729 10026
imp 2727 10027
all 10028
all 10029
all 10030
all 10031
all 10032
* 578 894
s 10034
= 680 10035
imp 10036 89
all 10037
imp 10038 89
* 1 10035
+ 10040 112
= 1035 10041
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
imp 10039 10046
imp 10047 89
* 1643 894
s 10049
= 2236 10050
imp 10051 89
all 10052
imp 10053 89
* 1 10050
+ 10055 2234
= 1035 10056
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10054 10061
imp 10062 89
imp 2697 10063
imp 2626 10064
imp 10048 10065
imp 2542 10066
imp 2541 10067
all 10068
all 10069
all 10070
all 10071
all 10072
= 231 9637
imp 10074 89
all 10075
imp 10076 89
+ 9642 0
= 527 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10077 10083
imp 10084 89
= 902 2628
imp 10086 89
all 10087
imp 10088 89
= 892 1111
imp 7629 2759
imp 7975 10091
imp 2744 10092
imp 10090 10093
imp 10089 10094
all 10095
all 10096
all 10097
all 10098
all 10099
= 902 5168
imp 10101 89
all 10102
imp 10103 89
= 892 2537
imp 7629 2869
imp 7975 10106
imp 2784 10107
imp 10105 10108
imp 10104 10109
all 10110
all 10111
all 10112
all 10113
all 10114
imp 7629 5816
imp 8082 10116
imp 5801 10117
imp 10105 10118
imp 10104 10119
all 10120
all 10121
all 10122
all 10123
all 10124
* 1658 527
s 10126
= 3246 10127
imp 10128 89
all 10129
imp 10130 89
* 1 10127
+ 10132 894
= 534 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10131 10138
imp 10139 89
s 1658
* 10141 127
s 10142
= 4375 10143
imp 10144 89
all 10145
imp 10146 89
* 1 10143
+ 10148 794
= 379 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 10147 10154
imp 10155 89
* 10141 17
s 10157
= 7 10158
imp 10159 89
all 10160
imp 10161 89
* 1 10158
+ 10163 5
= 112 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10162 10169
imp 10170 89
= 1 3724
imp 10171 10172
imp 10156 10173
imp 10140 10174
imp 10125 10175
imp 10115 10176
imp 10100 10177
imp 5841 10178
imp 2536 10179
imp 2521 10180
* 51 534
s 10182
= 231 10183
imp 10184 89
all 10185
imp 10186 89
* 1 10183
+ 10188 0
= 705 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 10187 10194
imp 10195 89
= 902 2182
imp 10197 89
all 10198
imp 10199 89
= 892 2627
* 578 1156
s 10202
= 680 10203
imp 10204 89
all 10205
imp 10206 89
* 1 10203
+ 10208 112
= 1119 10209
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10207 10214
imp 10215 89
+ 2972 1
= 10217 379
imp 10218 89
all 10219
imp 10220 89
imp 10221 1461
= 2083 2173
imp 10223 89
all 10224
imp 10225 89
= 2088 2648
v n27
= 169 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 772
all 10233
all 10234
* 2798 5
s 10236
= 902 10237
imp 10238 89
all 10239
imp 10240 89
* 1 10237
+ 10242 379
= 17 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10241 10248
imp 10249 89
imp 10250 89
imp 10235 10251
imp 10252 89
imp 10253 89
imp 748 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 2140
imp 10263 89
imp 10264 89
imp 10227 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10226 10279
imp 10280 89
imp 10222 10281
imp 10282 89
* 1643 1156
s 10284
= 2236 10285
imp 10286 89
all 10287
imp 10288 89
* 1 10285
+ 10290 2234
= 1119 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 10289 10296
imp 10297 89
imp 7879 10298
imp 10283 10299
imp 10216 10300
imp 10201 10301
imp 10200 10302
all 10303
all 10304
all 10305
all 10306
all 10307
= 902 2785
imp 10309 89
all 10310
imp 10311 89
= 892 2628
imp 7879 10063
imp 10283 10314
imp 10048 10315
imp 10313 10316
imp 10312 10317
all 10318
all 10319
all 10320
all 10321
all 10322
+ 3150 1
= 10324 379
imp 10325 89
all 10326
imp 10327 89
imp 10328 1461
= 2083 2972
imp 10330 89
all 10331
imp 10332 89
= 2088 2649
s 10228
= 169 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 772
all 10340
all 10341
s 2798
* 10343 5
s 10344
= 902 10345
imp 10346 89
all 10347
imp 10348 89
* 1 10345
+ 10350 379
= 17 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 10349 10356
imp 10357 89
imp 10358 89
imp 10342 10359
imp 10360 89
imp 10361 89
imp 748 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 10370 2140
imp 10371 89
imp 10372 89
imp 10334 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10333 10387
imp 10388 89
imp 10329 10389
imp 10390 89
imp 7879 2251
imp 10391 10392
imp 2077 10393
imp 10313 10394
imp 10312 10395
all 10396
all 10397
all 10398
all 10399
all 10400
* 7453 534
s 10402
= 2162 10403
imp 10404 89
all 10405
imp 10406 89
* 1 10403
+ 10408 1035
= 705 10409
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 10407 10414
imp 10415 89
s 7453
* 10417 379
s 10418
= 169 10419
imp 10420 89
all 10421
imp 10422 89
* 1 10419
+ 10424 17
= 527 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 10423 10430
imp 10431 89
* 10417 112
s 10433
= 7 10434
imp 10435 89
all 10436
imp 10437 89
* 1 10434
+ 10439 5
= 127 10440
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 10438 10445
imp 10446 89
+ 894 5
= 1 10448
imp 10447 10449
imp 10432 10450
imp 10416 10451
imp 10401 10452
imp 10323 10453
imp 10308 10454
imp 2057 10455
imp 10085 10456
imp 10196 10457
all 10458
= 902 2399
imp 10460 89
all 10461
imp 10462 89
= 892 2181
+ 2796 1
= 10465 379
imp 10466 89
all 10467
imp 10468 89
imp 10469 1461
= 2083 2390
imp 10471 89
all 10472
imp 10473 89
= 2088 2577
v n28
= 169 10476
imp 10477 89
all 10478
imp 10479 89
imp 10480 772
all 10481
all 10482
* 8026 5
s 10484
= 902 10485
imp 10486 89
all 10487
imp 10488 89
* 1 10485
+ 10490 379
= 17 10491
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 10489 10496
imp 10497 89
imp 10498 89
imp 10483 10499
imp 10500 89
imp 10501 89
imp 748 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 2140
imp 10511 89
imp 10512 89
imp 10475 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10474 10527
imp 10528 89
imp 10470 10529
imp 10530 89
= 10217 127
imp 10532 89
all 10533
imp 10534 89
imp 10535 191
= 128 2173
imp 10537 89
all 10538
imp 10539 89
= 1467 2648
imp 10262 2212
imp 10542 89
imp 10543 89
imp 10541 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10540 10558
imp 10559 89
imp 10536 10560
imp 10561 89
imp 10562 2712
imp 10531 10563
imp 2557 10564
imp 10464 10565
imp 10463 10566
all 10567
all 10568
all 10569
all 10570
all 10571
= 902 8014
imp 10573 89
all 10574
imp 10575 89
= 892 2182
imp 10562 2759
imp 10531 10578
imp 2744 10579
imp 10577 10580
imp 10576 10581
all 10582
all 10583
all 10584
all 10585
all 10586
+ 7347 1
= 10588 379
imp 10589 89
all 10590
imp 10591 89
imp 10592 1461
= 2083 2796
imp 10594 89
all 10595
imp 10596 89
= 2088 2578
s 10476
= 169 10599
imp 10600 89
all 10601
imp 10602 89
imp 10603 772
all 10604
all 10605
s 8026
* 10607 5
s 10608
= 902 10609
imp 10610 89
all 10611
imp 10612 89
* 1 10609
+ 10614 379
= 17 10615
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10613 10620
imp 10621 89
imp 10622 89
imp 10606 10623
imp 10624 89
imp 10625 89
imp 748 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 2140
imp 10635 89
imp 10636 89
imp 10598 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10597 10651
imp 10652 89
imp 10593 10653
imp 10654 89
imp 10562 2869
imp 10655 10656
imp 2784 10657
imp 10577 10658
imp 10576 10659
all 10660
all 10661
all 10662
all 10663
all 10664
* 3130 705
s 10666
= 680 10667
imp 10668 89
all 10669
imp 10670 89
* 1 10667
+ 10672 112
= 794 10673
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 10671 10678
imp 10679 89
s 3130
* 10681 527
s 10682
= 169 10683
imp 10684 89
all 10685
imp 10686 89
* 1 10683
+ 10688 17
= 534 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 10687 10694
imp 10695 89
* 10681 127
s 10697
= 7 10698
imp 10699 89
all 10700
imp 10701 89
* 1 10698
+ 10703 5
= 379 10704
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 10702 10709
imp 10710 89
imp 10711 2926
imp 10696 10712
imp 10680 10713
imp 10665 10714
imp 10587 10715
imp 10572 10716
imp 2536 10717
imp 2521 10718
imp 2506 10719
all 10720
all 10721
* 51 794
s 10723
= 231 10724
imp 10725 89
all 10726
imp 10727 89
* 1 10724
+ 10729 0
= 894 10730
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 10728 10735
imp 10736 89
= 527 2529
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 2527 10742
imp 10743 89
= 902 2972
imp 10745 89
all 10746
imp 10747 89
= 892 2398
* 578 1148
s 10750
= 680 10751
imp 10752 89
all 10753
imp 10754 89
* 1 10751
+ 10756 112
= 1111 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 10755 10762
imp 10763 89
+ 3142 1
= 10765 379
imp 10766 89
all 10767
imp 10768 89
imp 10769 1461
= 2083 2964
imp 10771 89
all 10772
imp 10773 89
= 2088 2640
v n29
= 169 10776
imp 10777 89
all 10778
imp 10779 89
imp 10780 772
all 10781
all 10782
* 10335 5
s 10784
= 902 10785
imp 10786 89
all 10787
imp 10788 89
* 1 10785
+ 10790 379
= 17 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10789 10796
imp 10797 89
imp 10798 89
imp 10783 10799
imp 10800 89
imp 10801 89
imp 748 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 10810 2140
imp 10811 89
imp 10812 89
imp 10775 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10774 10827
imp 10828 89
imp 10770 10829
imp 10830 89
= 10465 127
imp 10832 89
all 10833
imp 10834 89
imp 10835 191
= 128 2390
imp 10837 89
all 10838
imp 10839 89
= 1467 2577
imp 10510 2212
imp 10842 89
imp 10843 89
imp 10841 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10840 10858
imp 10859 89
imp 10836 10860
imp 10861 89
* 1643 1148
s 10863
= 2236 10864
imp 10865 89
all 10866
imp 10867 89
* 1 10864
+ 10869 2234
= 1111 10870
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
imp 10868 10875
imp 10876 89
imp 10862 10877
imp 10831 10878
imp 10764 10879
imp 10749 10880
imp 10748 10881
all 10882
all 10883
all 10884
all 10885
all 10886
= 902 3150
imp 10888 89
all 10889
imp 10890 89
= 892 2399
imp 10862 10298
imp 10831 10893
imp 10216 10894
imp 10892 10895
imp 10891 10896
all 10897
all 10898
all 10899
all 10900
all 10901
= 1035 2777
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 2775 10907
imp 10908 89
+ 7512 1
= 10910 379
imp 10911 89
all 10912
imp 10913 89
imp 10914 1461
= 2083 3142
imp 10916 89
all 10917
imp 10918 89
= 2088 7718
s 10776
= 169 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 772
all 10926
all 10927
s 10335
* 10929 5
s 10930
= 902 10931
imp 10932 89
all 10933
imp 10934 89
* 1 10931
+ 10936 379
= 17 10937
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 10935 10942
imp 10943 89
imp 10944 89
imp 10928 10945
imp 10946 89
imp 10947 89
imp 748 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 2140
imp 10957 89
imp 10958 89
imp 10920 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10919 10973
imp 10974 89
imp 10915 10975
imp 10976 89
= 1035 2862
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
imp 2860 10982
imp 10983 89
imp 10862 10984
imp 10977 10985
imp 10909 10986
imp 10892 10987
imp 10891 10988
all 10989
all 10990
all 10991
all 10992
all 10993
* 7328 794
s 10995
= 680 10996
imp 10997 89
all 10998
imp 10999 89
* 1 10996
+ 11001 112
= 894 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
imp 11000 11007
imp 11008 89
s 7328
* 11010 534
s 11011
= 169 11012
imp 11013 89
all 11014
imp 11015 89
* 1 11012
+ 11017 17
= 705 11018
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
imp 11016 11023
imp 11024 89
* 11010 127
s 11026
= 7 11027
imp 11028 89
all 11029
imp 11030 89
* 1 11027
+ 11032 5
= 527 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11031 11038
imp 11039 89
imp 11040 2926
imp 11025 11041
imp 11009 11042
imp 10994 11043
imp 10902 11044
imp 10887 11045
imp 10744 11046
imp 10196 11047
imp 10737 11048
all 11049
all 11050
all 11051
* 51 894
s 11053
= 231 11054
imp 11055 89
all 11056
imp 11057 89
* 1 11054
+ 11059 0
= 1035 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 11058 11065
imp 11066 89
= 902 2796
imp 11068 89
all 11069
imp 11070 89
= 892 2173
* 578 1111
s 11073
= 680 11074
imp 11075 89
all 11076
imp 11077 89
* 1 11074
+ 11079 112
= 2627 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 11078 11085
imp 11086 89
+ 2649 1
= 11088 379
imp 11089 89
all 11090
imp 11091 89
imp 11092 1461
= 2083 2648
imp 11094 89
all 11095
imp 11096 89
= 2088 2569
v n30
= 169 11099
imp 11100 89
all 11101
imp 11102 89
imp 11103 772
all 11104
all 11105
* 10599 5
s 11107
= 902 11108
imp 11109 89
all 11110
imp 11111 89
* 1 11108
+ 11113 379
= 17 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11112 11119
imp 11120 89
imp 11121 89
imp 11106 11122
imp 11123 89
imp 11124 89
imp 748 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 2140
imp 11134 89
imp 11135 89
imp 11098 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11097 11150
imp 11151 89
imp 11093 11152
imp 11153 89
= 10765 127
imp 11155 89
all 11156
imp 11157 89
imp 11158 191
= 128 2964
imp 11160 89
all 11161
imp 11162 89
= 1467 2640
imp 10810 2212
imp 11165 89
imp 11166 89
imp 11164 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11163 11181
imp 11182 89
imp 11159 11183
imp 11184 89
* 1643 1111
s 11186
= 2236 11187
imp 11188 89
all 11189
imp 11190 89
* 1 11187
+ 11192 2234
= 2627 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11191 11198
imp 11199 89
imp 11185 11200
imp 11154 11201
imp 11087 11202
imp 11072 11203
imp 11071 11204
all 11205
all 11206
all 11207
all 11208
all 11209
= 902 7347
imp 11211 89
all 11212
imp 11213 89
= 892 2972
imp 11185 2712
imp 11154 11216
imp 2557 11217
imp 11215 11218
imp 11214 11219
all 11220
all 11221
all 11222
all 11223
all 11224
+ 7726 1
= 11226 379
imp 11227 89
all 11228
imp 11229 89
imp 11230 1461
= 2083 2649
imp 11232 89
all 11233
imp 11234 89
= 2088 2798
s 11099
= 169 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 772
all 11242
all 11243
s 10599
* 11245 5
s 11246
= 902 11247
imp 11248 89
all 11249
imp 11250 89
* 1 11247
+ 11252 379
= 17 11253
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 11251 11258
imp 11259 89
imp 11260 89
imp 11244 11261
imp 11262 89
imp 11263 89
imp 748 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 2140
imp 11273 89
imp 11274 89
imp 11236 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11235 11289
imp 11290 89
imp 11231 11291
imp 11292 89
imp 11185 2869
imp 11293 11294
imp 2784 11295
imp 11215 11296
imp 11214 11297
all 11298
all 11299
all 11300
all 11301
all 11302
* 2723 894
s 11304
= 680 11305
imp 11306 89
all 11307
imp 11308 89
* 1 11305
+ 11310 112
= 1035 11311
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
imp 11309 11316
imp 11317 89
s 2723
* 11319 705
s 11320
= 169 11321
imp 11322 89
all 11323
imp 11324 89
* 1 11321
+ 11326 17
= 794 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11325 11332
imp 11333 89
* 11319 127
s 11335
= 7 11336
imp 11337 89
all 11338
imp 11339 89
* 1 11336
+ 11341 5
= 379 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11340 11347
imp 11348 89
imp 11349 2926
imp 11334 11350
imp 11318 11351
imp 11303 11352
imp 11225 11353
imp 11210 11354
imp 2536 11355
imp 2506 11356
imp 11067 11357
all 11358
all 11359
all 11360
all 11361
* 51 1035
s 11363
= 231 11364
imp 11365 89
all 11366
imp 11367 89
* 1 11364
+ 11369 0
= 1156 11370
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
imp 11368 11375
imp 11376 89
= 894 2514
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 2512 11382
imp 11383 89
= 902 3142
imp 11385 89
all 11386
imp 11387 89
= 892 2390
* 578 2627
s 11390
= 680 11391
imp 11392 89
all 11393
imp 11394 89
* 1 11391
+ 11396 112
= 2181 11397
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
imp 11395 11402
imp 11403 89
+ 2578 1
= 11405 379
imp 11406 89
all 11407
imp 11408 89
imp 11409 1461
= 2083 2577
imp 11411 89
all 11412
imp 11413 89
= 2088 7824
v n31
= 169 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 772
all 11421
all 11422
* 10921 5
s 11424
= 902 11425
imp 11426 89
all 11427
imp 11428 89
* 1 11425
+ 11430 379
= 17 11431
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 11429 11436
imp 11437 89
imp 11438 89
imp 11423 11439
imp 11440 89
imp 11441 89
imp 748 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 2140
imp 11451 89
imp 11452 89
imp 11415 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11414 11467
imp 11468 89
imp 11410 11469
imp 11470 89
= 11088 127
imp 11472 89
all 11473
imp 11474 89
imp 11475 191
= 128 2648
imp 11477 89
all 11478
imp 11479 89
= 1467 2569
imp 11133 2212
imp 11482 89
imp 11483 89
imp 11481 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11480 11498
imp 11499 89
imp 11476 11500
imp 11501 89
* 1643 2627
s 11503
= 2236 11504
imp 11505 89
all 11506
imp 11507 89
* 1 11504
+ 11509 2234
= 2181 11510
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
imp 11508 11515
imp 11516 89
imp 11502 11517
imp 11471 11518
imp 11404 11519
imp 11389 11520
imp 11388 11521
all 11522
all 11523
all 11524
all 11525
all 11526
= 902 7512
imp 11528 89
all 11529
imp 11530 89
= 892 2796
= 1111 2737
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
imp 2735 11537
imp 11538 89
= 1111 2752
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 2750 11544
imp 11545 89
imp 11502 11546
imp 11471 11547
imp 11539 11548
imp 11532 11549
imp 11531 11550
all 11551
all 11552
all 11553
all 11554
all 11555
+ 2806 1
= 11557 379
imp 11558 89
all 11559
imp 11560 89
imp 11561 1461
= 2083 2578
imp 11563 89
all 11564
imp 11565 89
= 2088 8026
s 11416
= 169 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 772
all 11573
all 11574
s 10921
* 11576 5
s 11577
= 902 11578
imp 11579 89
all 11580
imp 11581 89
* 1 11578
+ 11583 379
= 17 11584
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
imp 11582 11589
imp 11590 89
imp 11591 89
imp 11575 11592
imp 11593 89
imp 11594 89
imp 748 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 11603 2140
imp 11604 89
imp 11605 89
imp 11567 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11566 11620
imp 11621 89
imp 11562 11622
imp 11623 89
imp 11502 2869
imp 11624 11625
imp 2784 11626
imp 11532 11627
imp 11531 11628
all 11629
all 11630
all 11631
all 11632
all 11633
* 5168 1035
s 11635
= 680 11636
imp 11637 89
all 11638
imp 11639 89
* 1 11636
+ 11641 112
= 1156 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11640 11647
imp 11648 89
s 5168
* 11650 527
s 11651
= 169 11652
imp 11653 89
all 11654
imp 11655 89
* 1 11652
+ 11657 17
= 894 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 11656 11663
imp 11664 89
* 11650 127
s 11666
= 7 11667
imp 11668 89
all 11669
imp 11670 89
* 1 11667
+ 11672 5
= 379 11673
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
imp 11671 11678
imp 11679 89
imp 11680 2926
imp 11665 11681
imp 11649 11682
imp 11634 11683
imp 11556 11684
imp 11527 11685
imp 2536 11686
imp 11384 11687
imp 11377 11688
all 11689
all 11690
all 11691
all 11692
all 11693
* 51 1156
s 11695
= 231 11696
imp 11697 89
all 11698
imp 11699 89
* 1 11696
+ 11701 0
= 1119 11702
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 11700 11707
imp 11708 89
= 902 2649
imp 11710 89
all 11711
imp 11712 89
= 892 2964
* 578 2181
s 11715
= 680 11716
imp 11717 89
all 11718
imp 11719 89
* 1 11716
+ 11721 112
= 2398 11722
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 11720 11727
imp 11728 89
+ 7718 1
= 11730 379
imp 11731 89
all 11732
imp 11733 89
imp 11734 1461
= 2083 2640
imp 11736 89
all 11737
imp 11738 89
= 2088 10228
v n32
= 169 11741
imp 11742 89
all 11743
imp 11744 89
imp 11745 772
all 11746
all 11747
* 11237 5
s 11749
= 902 11750
imp 11751 89
all 11752
imp 11753 89
* 1 11750
+ 11755 379
= 17 11756
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 11754 11761
imp 11762 89
imp 11763 89
imp 11748 11764
imp 11765 89
imp 11766 89
imp 748 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 2140
imp 11776 89
imp 11777 89
imp 11740 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11739 11792
imp 11793 89
imp 11735 11794
imp 11795 89
= 11405 127
imp 11797 89
all 11798
imp 11799 89
imp 11800 191
= 128 2577
imp 11802 89
all 11803
imp 11804 89
= 1467 7824
imp 11450 2212
imp 11807 89
imp 11808 89
imp 11806 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11805 11823
imp 11824 89
imp 11801 11825
imp 11826 89
* 1643 2181
s 11828
= 2236 11829
imp 11830 89
all 11831
imp 11832 89
* 1 11829
+ 11834 2234
= 2398 11835
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 11833 11840
imp 11841 89
imp 11827 11842
imp 11796 11843
imp 11729 11844
imp 11714 11845
imp 11713 11846
all 11847
all 11848
all 11849
all 11850
all 11851
= 902 7726
imp 11853 89
all 11854
imp 11855 89
= 892 3142
imp 11827 2759
imp 11796 11858
imp 2744 11859
imp 11857 11860
imp 11856 11861
all 11862
all 11863
all 11864
all 11865
all 11866
+ 8034 1
= 11868 379
imp 11869 89
all 11870
imp 11871 89
imp 11872 1461
= 2083 7718
imp 11874 89
all 11875
imp 11876 89
= 2088 10335
s 11741
= 169 11879
imp 11880 89
all 11881
imp 11882 89
imp 11883 772
all 11884
all 11885
s 11237
* 11887 5
s 11888
= 902 11889
imp 11890 89
all 11891
imp 11892 89
* 1 11889
+ 11894 379
= 17 11895
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
imp 11893 11900
imp 11901 89
imp 11902 89
imp 11886 11903
imp 11904 89
imp 11905 89
imp 748 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11914 2140
imp 11915 89
imp 11916 89
imp 11878 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11877 11931
imp 11932 89
imp 11873 11933
imp 11934 89
imp 11827 2869
imp 11935 11936
imp 2784 11937
imp 11857 11938
imp 11856 11939
all 11940
all 11941
all 11942
all 11943
all 11944
* 2785 1156
s 11946
= 680 11947
imp 11948 89
all 11949
imp 11950 89
* 1 11947
+ 11952 112
= 1119 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11951 11958
imp 11959 89
s 2785
* 11961 527
s 11962
= 169 11963
imp 11964 89
all 11965
imp 11966 89
* 1 11963
+ 11968 17
= 534 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11967 11974
imp 11975 89
* 11961 127
s 11977
= 7 11978
imp 11979 89
all 11980
imp 11981 89
* 1 11978
+ 11983 5
= 379 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11982 11989
imp 11990 89
imp 11991 2926
imp 11976 11992
imp 11960 11993
imp 11945 11994
imp 11867 11995
imp 11852 11996
imp 2536 11997
imp 2521 11998
imp 11709 11999
all 12000
all 12001
all 12002
all 12003
all 12004
all 12005
= 1148 2499
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 2497 12011
imp 12012 89
= 902 2578
imp 12014 89
all 12015
imp 12016 89
= 892 2648
= 2173 2550
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 2548 12023
imp 12024 89
+ 2798 1
= 12026 379
imp 12027 89
all 12028
imp 12029 89
imp 12030 1461
= 2083 2569
imp 12032 89
all 12033
imp 12034 89
= 2088 10476
v n33
= 169 12037
imp 12038 89
all 12039
imp 12040 89
imp 12041 772
all 12042
all 12043
* 11568 5
s 12045
= 902 12046
imp 12047 89
all 12048
imp 12049 89
* 1 12046
+ 12051 379
= 17 12052
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
imp 12050 12057
imp 12058 89
imp 12059 89
imp 12044 12060
imp 12061 89
imp 12062 89
imp 748 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 2140
imp 12072 89
imp 12073 89
imp 12036 12074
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
imp 12085 89
all 12086
imp 12087 89
imp 12035 12088
imp 12089 89
imp 12031 12090
imp 12091 89
= 11730 127
imp 12093 89
all 12094
imp 12095 89
imp 12096 191
= 128 2640
imp 12098 89
all 12099
imp 12100 89
= 1467 10228
imp 11775 2212
imp 12103 89
imp 12104 89
imp 12102 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12101 12119
imp 12120 89
imp 12097 12121
imp 12122 89
= 2173 2705
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 2703 12128
imp 12129 89
imp 12123 12130
imp 12092 12131
imp 12025 12132
imp 12018 12133
imp 12017 12134
all 12135
all 12136
all 12137
all 12138
all 12139
= 902 2806
imp 12141 89
all 12142
imp 12143 89
= 892 2649
imp 12123 2759
imp 12092 12146
imp 2744 12147
imp 12145 12148
imp 12144 12149
all 12150
all 12151
all 12152
all 12153
all 12154
+ 10343 1
= 12156 379
imp 12157 89
all 12158
imp 12159 89
imp 12160 1461
= 2083 2798
imp 12162 89
all 12163
imp 12164 89
= 2088 10599
s 12037
= 169 12167
imp 12168 89
all 12169
imp 12170 89
imp 12171 772
all 12172
all 12173
s 11568
* 12175 5
s 12176
= 902 12177
imp 12178 89
all 12179
imp 12180 89
* 1 12177
+ 12182 379
= 17 12183
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 12181 12188
imp 12189 89
imp 12190 89
imp 12174 12191
imp 12192 89
imp 12193 89
imp 748 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 2140
imp 12203 89
imp 12204 89
imp 12166 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12165 12219
imp 12220 89
imp 12161 12221
imp 12222 89
imp 12123 2869
imp 12223 12224
imp 2784 12225
imp 12145 12226
imp 12144 12227
all 12228
all 12229
all 12230
all 12231
all 12232
* 8014 705
s 12234
= 680 12235
imp 12236 89
all 12237
imp 12238 89
* 1 12235
+ 12240 112
= 1148 12241
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 12239 12246
imp 12247 89
s 8014
* 12249 527
s 12250
= 169 12251
imp 12252 89
all 12253
imp 12254 89
* 1 12251
+ 12256 17
= 534 12257
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
imp 12255 12262
imp 12263 89
* 12249 127
s 12265
= 7 12266
imp 12267 89
all 12268
imp 12269 89
* 1 12266
+ 12271 5
= 379 12272
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 12270 12277
imp 12278 89
imp 12279 2926
imp 12264 12280
imp 12248 12281
imp 12233 12282
imp 12155 12283
imp 12140 12284
imp 2536 12285
imp 2521 12286
imp 12013 12287
all 12288
all 12289
all 12290
all 12291
all 12292
all 12293
all 12294
= 902 7718
imp 12296 89
all 12297
imp 12298 89
= 892 2577
+ 8026 1
= 12301 379
imp 12302 89
all 12303
imp 12304 89
imp 12305 1461
= 2083 7824
imp 12307 89
all 12308
imp 12309 89
= 2088 10776
v n34
= 169 12312
imp 12313 89
all 12314
imp 12315 89
imp 12316 772
all 12317
all 12318
* 11879 5
s 12320
= 902 12321
imp 12322 89
all 12323
imp 12324 89
* 1 12321
+ 12326 379
= 17 12327
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 12325 12332
imp 12333 89
imp 12334 89
imp 12319 12335
imp 12336 89
imp 12337 89
imp 748 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 12346 2140
imp 12347 89
imp 12348 89
imp 12311 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
imp 12310 12363
imp 12364 89
imp 12306 12365
imp 12366 89
= 12026 127
imp 12368 89
all 12369
imp 12370 89
imp 12371 191
= 128 2569
imp 12373 89
all 12374
imp 12375 89
= 1467 10476
imp 12071 2212
imp 12378 89
imp 12379 89
imp 12377 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12376 12394
imp 12395 89
imp 12372 12396
imp 12397 89
imp 12398 2712
imp 12367 12399
imp 2557 12400
imp 12300 12401
imp 12299 12402
all 12403
all 12404
all 12405
all 12406
all 12407
= 902 8034
imp 12409 89
all 12410
imp 12411 89
= 892 2578
imp 12398 2759
imp 12367 12414
imp 2744 12415
imp 12413 12416
imp 12412 12417
all 12418
all 12419
all 12420
all 12421
all 12422
+ 10607 1
= 12424 379
imp 12425 89
all 12426
imp 12427 89
imp 12428 1461
= 2083 8026
imp 12430 89
all 12431
imp 12432 89
= 2088 10921
s 12312
= 169 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 772
all 12440
all 12441
s 11879
* 12443 5
s 12444
= 902 12445
imp 12446 89
all 12447
imp 12448 89
* 1 12445
+ 12450 379
= 17 12451
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 12449 12456
imp 12457 89
imp 12458 89
imp 12442 12459
imp 12460 89
imp 12461 89
imp 748 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 2140
imp 12471 89
imp 12472 89
imp 12434 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12433 12487
imp 12488 89
imp 12429 12489
imp 12490 89
imp 12398 2869
imp 12491 12492
imp 2784 12493
imp 12413 12494
imp 12412 12495
all 12496
all 12497
all 12498
all 12499
all 12500
* 3150 705
s 12502
= 680 12503
imp 12504 89
all 12505
imp 12506 89
* 1 12503
+ 12508 112
= 794 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 12507 12514
imp 12515 89
s 3150
* 12517 527
s 12518
= 169 12519
imp 12520 89
all 12521
imp 12522 89
* 1 12519
+ 12524 17
= 534 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 12523 12530
imp 12531 89
* 12517 127
s 12533
= 7 12534
imp 12535 89
all 12536
imp 12537 89
* 1 12534
+ 12539 5
= 379 12540
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
imp 12538 12545
imp 12546 89
imp 12547 2926
imp 12532 12548
imp 12516 12549
imp 12501 12550
imp 12423 12551
imp 12408 12552
imp 2536 12553
imp 2521 12554
imp 2506 12555
all 12556
all 12557
all 12558
all 12559
all 12560
all 12561
all 12562
all 12563
+ 10335 1
= 12565 379
imp 12566 89
all 12567
imp 12568 89
imp 12569 1461
= 2083 10228
imp 12571 89
all 12572
imp 12573 89
= 2088 11099
v n35
= 169 12576
imp 12577 89
all 12578
imp 12579 89
imp 12580 772
all 12581
all 12582
* 12167 5
s 12584
= 902 12585
imp 12586 89
all 12587
imp 12588 89
* 1 12585
+ 12590 379
= 17 12591
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
imp 12589 12596
imp 12597 89
imp 12598 89
imp 12583 12599
imp 12600 89
imp 12601 89
imp 748 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 2140
imp 12611 89
imp 12612 89
imp 12575 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12574 12627
imp 12628 89
imp 12570 12629
imp 12630 89
= 12301 127
imp 12632 89
all 12633
imp 12634 89
imp 12635 191
= 128 7824
imp 12637 89
all 12638
imp 12639 89
= 1467 10776
imp 12346 2212
imp 12642 89
imp 12643 89
imp 12641 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12640 12658
imp 12659 89
imp 12636 12660
imp 12661 89
imp 12662 2712
imp 12631 12663
imp 2557 12664
imp 2542 12665
imp 2541 12666
all 12667
all 12668
all 12669
all 12670
all 12671
imp 12662 2759
imp 12631 12673
imp 2744 12674
imp 2729 12675
imp 2727 12676
all 12677
all 12678
all 12679
all 12680
all 12681
+ 10929 1
= 12683 379
imp 12684 89
all 12685
imp 12686 89
imp 12687 1461
= 2083 10335
imp 12689 89
all 12690
imp 12691 89
= 2088 11237
s 12576
= 169 12694
imp 12695 89
all 12696
imp 12697 89
imp 12698 772
all 12699
all 12700
s 12167
* 12702 5
s 12703
= 902 12704
imp 12705 89
all 12706
imp 12707 89
* 1 12704
+ 12709 379
= 17 12710
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 12708 12715
imp 12716 89
imp 12717 89
imp 12701 12718
imp 12719 89
imp 12720 89
imp 748 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 2140
imp 12730 89
imp 12731 89
imp 12693 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12692 12746
imp 12747 89
imp 12688 12748
imp 12749 89
imp 12662 2869
imp 12750 12751
imp 2784 12752
imp 2729 12753
imp 2727 12754
all 12755
all 12756
all 12757
all 12758
all 12759
imp 12760 2929
imp 12682 12761
imp 12672 12762
imp 2536 12763
imp 2521 12764
imp 2506 12765
all 12766
all 12767
all 12768
all 12769
all 12770
all 12771
all 12772
all 12773
all 12774
+ 10599 1
= 12776 379
imp 12777 89
all 12778
imp 12779 89
imp 12780 1461
= 2083 10476
imp 12782 89
all 12783
imp 12784 89
= 2088 11416
v n36
= 169 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 772
all 12792
all 12793
* 12435 5
s 12795
= 902 12796
imp 12797 89
all 12798
imp 12799 89
* 1 12796
+ 12801 379
= 17 12802
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
imp 12800 12807
imp 12808 89
imp 12809 89
imp 12794 12810
imp 12811 89
imp 12812 89
imp 748 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 2140
imp 12822 89
imp 12823 89
imp 12786 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12785 12838
imp 12839 89
imp 12781 12840
imp 12841 89
imp 12842 2713
imp 2557 12843
imp 2542 12844
imp 2541 12845
all 12846
all 12847
all 12848
all 12849
all 12850
imp 12842 2760
imp 2744 12852
imp 2729 12853
imp 2727 12854
all 12855
all 12856
all 12857
all 12858
all 12859
+ 11245 1
= 12861 379
imp 12862 89
all 12863
imp 12864 89
imp 12865 1461
= 2083 10599
imp 12867 89
all 12868
imp 12869 89
= 2088 11568
s 12787
= 169 12872
imp 12873 89
all 12874
imp 12875 89
imp 12876 772
all 12877
all 12878
s 12435
* 12880 5
s 12881
= 902 12882
imp 12883 89
all 12884
imp 12885 89
* 1 12882
+ 12887 379
= 17 12888
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12886 12893
imp 12894 89
imp 12895 89
imp 12879 12896
imp 12897 89
imp 12898 89
imp 748 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 2140
imp 12908 89
imp 12909 89
imp 12871 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12870 12924
imp 12925 89
imp 12866 12926
imp 12927 89
imp 12928 2870
imp 2784 12929
imp 2729 12930
imp 2727 12931
all 12932
all 12933
all 12934
all 12935
all 12936
imp 12937 2929
imp 12860 12938
imp 12851 12939
imp 2536 12940
imp 2521 12941
imp 2506 12942
all 12943
all 12944
all 12945
all 12946
all 12947
all 12948
all 12949
all 12950
all 12951
all 12952
spec 2946 1035 3567
spec 12953 894 12954
spec 12775 794 12955
spec 12564 379 12956
spec 12295 127 12957
spec 12006 112 12958
spec 11694 17 12959
spec 11362 5 12960
spec 11052 1 12961
spec 10722 705 12962
spec 10459 534 12963
spec 10181 527 12964
mp 10085 12965 3567
mp 2057 12966 3567
mp 2359 12967 3567
mp 10073 12968 3567
mp 10033 12969 3567
mp 9966 12970 3567
mp 10024 12971 3567
mp 10009 12972 3567
mp 9981 12973 3567
intro 12974
mp 9981 3567 3567
intro 12976
intro 12977
mp 9983 3567 12978
intro 12979
dne 12980
mp 9981 12975 12981
intro 12982
mp 9966 3567 3567
intro 12984
intro 12985
mp 9983 3567 12986
intro 12987
dne 12988
mp 9966 12983 12989
intro 12990
mp 9984 3567 3567
intro 12992
intro 12993
mp 9986 3567 12994
intro 12995
dne 12996
mp 9984 12991 12997
intro 12998
mp 9986 3567 6361
intro 13000
dne 13001
mp 2359 12999 13002
intro 13003
mp 9987 13004 3567
mp 9994 3567 13005
intro 13006
gen 13007
mp 9989 3567 13008
intro 13009
dne 13010
mp 9993 3567 13011
intro 13012
gen 13013
mp 9992 3567 13014
intro 13015
dne 13016
intro 13017
mp 9944 3567 3567
intro 13019
intro 13020
mp 9946 3567 13021
intro 13022
dne 13023
mp 9944 13018 13024
intro 13025
mp 9932 3567 3567
intro 13027
intro 13028
mp 9946 3567 13029
intro 13030
dne 13031
mp 9932 13026 13032
intro 13033
mp 9947 3567 3567
intro 13035
intro 13036
mp 9949 3567 13037
intro 13038
dne 13039
mp 9947 13034 13040
intro 13041
mp 9949 3567 6361
intro 13043
dne 13044
mp 2359 13042 13045
intro 13046
mp 9950 13047 3567
mp 9957 3567 13048
intro 13049
gen 13050
mp 9952 3567 13051
intro 13052
dne 13053
mp 9956 3567 13054
intro 13055
gen 13056
mp 9955 3567 13057
intro 13058
dne 13059
intro 13060
mp 3077 3567 3567
intro 13062
intro 13063
mp 3079 3567 13064
intro 13065
dne 13066
mp 3077 13061 13067
intro 13068
mp 3061 3567 3567
intro 13070
intro 13071
mp 3079 3567 13072
intro 13073
dne 13074
mp 3061 13069 13075
intro 13076
mp 3080 3567 3567
intro 13078
intro 13079
mp 3082 3567 13080
intro 13081
dne 13082
mp 3080 13077 13083
intro 13084
mp 3082 3567 6361
intro 13086
dne 13087
mp 2359 13085 13088
intro 13089
mp 3083 13090 3567
mp 9923 3567 13091
intro 13092
gen 13093
mp 3085 3567 13094
intro 13095
dne 13096
mp 9922 3567 13097
intro 13098
gen 13099
mp 3088 3567 13100
intro 13101
dne 13102
intro 13103
intro 13104
intro 13105
gen 13106
gen 13107
gen 13108
gen 13109
gen 13110
gen 13111
mp 3240 9921 13112
intro 13113
= 8 1476
imp 13115 89
all 13116
imp 13117 89
* 576 1156
s 13119
= 680 13120
imp 13121 89
all 13122
imp 13123 89
* 1 13120
+ 13125 112
= 1119 13126
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 13124 13131
imp 13132 89
* 855 894
s 13134
= 169 13135
imp 13136 89
all 13137
imp 13138 89
* 1 13135
+ 13140 17
= 1035 13141
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 13139 13146
imp 13147 89
* 855 705
s 13149
= 7 13150
imp 13151 89
all 13152
imp 13153 89
* 1 13150
+ 13155 5
= 794 13156
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
imp 13154 13161
imp 13162 89
imp 13163 2926
imp 13148 13164
imp 13133 13165
all 13166
all 13167
all 13168
imp 13118 13169
all 13170
* 1658 794
s 13172
= 577 13173
imp 13174 89
all 13175
imp 13176 89
* 1 13173
+ 13178 127
= 894 13179
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
imp 13177 13184
imp 13185 89
* 10141 534
s 13187
= 680 13188
imp 13189 89
all 13190
imp 13191 89
* 1 13188
+ 13193 112
= 705 13194
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 13192 13199
imp 13200 89
* 10141 379
s 13202
= 7 13203
imp 13204 89
all 13205
imp 13206 89
* 1 13203
+ 13208 5
= 527 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13207 13214
imp 13215 89
= 1 3906
imp 13216 13217
imp 13201 13218
imp 13186 13219
* 7453 894
s 13221
= 902 13222
imp 13223 89
all 13224
imp 13225 89
* 1 13222
+ 13227 379
= 1035 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 13226 13233
imp 13234 89
* 10417 705
s 13236
= 169 13237
imp 13238 89
all 13239
imp 13240 89
* 1 13237
+ 13242 17
= 794 13243
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
imp 13241 13248
imp 13249 89
* 10417 527
s 13251
= 7 13252
imp 13253 89
all 13254
imp 13255 89
* 1 13252
+ 13257 5
= 534 13258
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
imp 13256 13263
imp 13264 89
+ 127 5
= 1 13266
imp 13265 13267
imp 13250 13268
imp 13235 13269
all 13270
* 3130 1035
s 13272
= 680 13273
imp 13274 89
all 13275
imp 13276 89
* 1 13273
+ 13278 112
= 1156 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 13277 13284
imp 13285 89
* 10681 794
s 13287
= 169 13288
imp 13289 89
all 13290
imp 13291 89
* 1 13288
+ 13293 17
= 894 13294
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13292 13299
imp 13300 89
* 10681 534
s 13302
= 7 13303
imp 13304 89
all 13305
imp 13306 89
* 1 13303
+ 13308 5
= 705 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 13307 13314
imp 13315 89
imp 13316 2926
imp 13301 13317
imp 13286 13318
all 13319
all 13320
= 3246 1511
imp 13322 89
all 13323
imp 13324 89
spec 13170 1043 3567
spec 92 1043 3567
mp 13325 13326 13327
spec 13321 17 13328
spec 13271 5 13329
spec 13220 1 13330
mp 2894 13331 3567
mp 2910 13332 3567
mp 2925 13333 3567
intro 13334
= 7 1476
imp 13336 89
all 13337
imp 13338 89
* 855 1156
s 13340
= 680 13341
imp 13342 89
all 13343
imp 13344 89
* 1 13341
+ 13346 112
= 1119 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 13345 13352
imp 13353 89
s 855
* 13355 894
s 13356
= 169 13357
imp 13358 89
all 13359
imp 13360 89
* 1 13357
+ 13362 17
= 1035 13363
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
imp 13361 13368
imp 13369 89
* 13355 705
s 13371
= 7 13372
imp 13373 89
all 13374
imp 13375 89
* 1 13372
+ 13377 5
= 794 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 13376 13383
imp 13384 89
imp 13385 2926
imp 13370 13386
imp 13354 13387
all 13388
all 13389
all 13390
imp 13339 13391
imp 13170 13392
all 13393
= 2 1511
imp 13395 89
all 13396
imp 13397 89
= 680 11364
imp 13399 89
all 13400
imp 13401 89
+ 11369 112
= 1156 13403
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
imp 13402 13408
imp 13409 89
* 732 794
s 13411
= 169 13412
imp 13413 89
all 13414
imp 13415 89
* 1 13412
+ 13417 17
= 894 13418
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
imp 13416 13423
imp 13424 89
* 732 534
s 13426
= 7 13427
imp 13428 89
all 13429
imp 13430 89
* 1 13427
+ 13432 5
= 705 13433
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
imp 13431 13438
imp 13439 89
imp 13440 2926
imp 13425 13441
imp 13410 13442
all 13443
all 13444
all 13445
imp 13398 13446
ind 13170
= 6142 2728
imp 13449 89
all 13450
imp 13451 89
imp 13452 191
= 6007 1111
imp 13454 89
all 13455
imp 13456 89
+ 2182 112
= 13458 2398
= 577 7349
imp 13460 89
all 13461
imp 13462 89
+ 7354 127
= 17 13464
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 13463 13469
imp 13470 89
imp 13471 89
imp 7346 13472
imp 13473 89
imp 13474 89
imp 748 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 13483 1618
imp 13484 89
imp 13485 89
imp 6186 13486
imp 13487 89
imp 13488 89
imp 13459 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13457 13503
imp 13504 89
imp 13453 13505
imp 13506 89
imp 13507 89
all 13508
= 2629 17
imp 13510 89
all 13511
imp 13512 89
imp 13513 191
= 25 2627
imp 13515 89
all 13516
imp 13517 89
= 1033 2173
imp 2676 1735
imp 13520 89
imp 13521 89
imp 13519 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13518 13536
imp 13537 89
imp 13514 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
spec 2041 1119 3567
spec 13543 1157 13544
+ 1 112
= 17 13546
= 577 11696
imp 13548 89
all 13549
imp 13550 89
+ 11701 127
= 1119 13552
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 13551 13557
imp 13558 89
* 51 1119
s 13560
= 902 13561
imp 13562 89
all 13563
imp 13564 89
* 1 13561
+ 13566 379
= 1148 13567
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
imp 13565 13572
imp 13573 89
= 7 13561
imp 13575 89
all 13576
imp 13577 89
+ 13566 5
= 1148 13579
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 13578 13584
imp 13585 89
= 127 1
imp 13586 13587
imp 13574 13588
* 51 1148
s 13590
= 169 13591
imp 13592 89
all 13593
imp 13594 89
* 1 13591
+ 13596 17
= 1111 13597
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 13595 13602
imp 13603 89
= 7 13591
imp 13605 89
all 13606
imp 13607 89
+ 13596 5
= 1111 13609
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 13608 13614
imp 13615 89
imp 13616 104
imp 13604 13617
all 13618
* 298 1111
s 13620
= 169 13621
imp 13622 89
all 13623
imp 13624 89
* 1 13621
+ 13626 17
= 2627 13627
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
imp 13625 13632
imp 13633 89
= 7 13621
imp 13635 89
all 13636
imp 13637 89
+ 13626 5
= 2627 13639
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
imp 13638 13644
imp 13645 89
imp 13646 104
imp 13634 13647
all 13648
all 13649
= 2181 477
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
imp 475 13655
imp 13656 89
= 2181 632
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 631 13662
imp 13663 89
imp 13664 104
imp 13657 13665
all 13666
all 13667
all 13668
spec 645 1156 3567
spec 13669 1035 13670
spec 13650 0 13671
spec 13619 112 13672
spec 13589 0 13673
mp 13559 13674 3567
mp 11709 13675 3567
subst 5771 112 0 13676 6324
= 17 2
* 732 894
s 13679
= 7 13680
imp 13681 89
all 13682
imp 13683 89
* 1 13680
+ 13685 5
= 1035 13686
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 13684 13691
imp 13692 89
= 680 13680
imp 13694 89
all 13695
imp 13696 89
+ 13685 112
= 1035 13698
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
imp 13697 13703
imp 13704 89
* 732 1035
s 13706
= 577 13707
imp 13708 89
all 13709
imp 13710 89
* 1 13707
+ 13712 127
= 1156 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13711 13718
imp 13719 89
= 7 13707
imp 13721 89
all 13722
imp 13723 89
+ 13712 5
= 1156 13725
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
imp 13724 13730
imp 13731 89
imp 13732 9132
imp 13720 13733
* 732 1156
s 13735
= 169 13736
imp 13737 89
all 13738
imp 13739 89
* 1 13736
+ 13741 17
= 1119 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 13740 13747
imp 13748 89
= 7 13736
imp 13750 89
all 13751
imp 13752 89
+ 13741 5
= 1119 13754
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
imp 13753 13759
imp 13760 89
imp 13761 104
imp 13749 13762
all 13763
* 298 1119
s 13765
= 169 13766
imp 13767 89
all 13768
imp 13769 89
* 1 13766
+ 13771 17
= 1148 13772
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 13770 13777
imp 13778 89
= 7 13766
imp 13780 89
all 13781
imp 13782 89
+ 13771 5
= 1148 13784
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 13783 13789
imp 13790 89
imp 13791 104
imp 13779 13792
all 13793
all 13794
= 1111 477
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 475 13800
imp 13801 89
= 1111 632
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
imp 631 13807
imp 13808 89
imp 13809 104
imp 13802 13810
all 13811
all 13812
all 13813
spec 645 894 3567
spec 13814 794 13815
spec 13795 51 13816
spec 13764 17 13817
spec 13734 1 13818
mp 13705 13819 3567
+ 0 55
= 9366 1
spec 3 1 3567
= 9366 2
spec 56 1 3567
refl 13821
law 13826
subst 13824 55 1 13825 13827
subst 13822 2 1 13823 13828
= 2629 0
imp 13830 89
all 13831
imp 13832 89
imp 13833 1231
= 2 2627
imp 13835 89
all 13836
imp 13837 89
= 1233 2173
imp 2676 1291
imp 13840 89
imp 13841 89
imp 13839 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 13838 13856
imp 13857 89
imp 13834 13858
imp 13859 89
+ 0 1120
= 13861 1120
= 231 7328
imp 13863 89
all 13864
imp 13865 89
= 231 2723
imp 13867 89
all 13868
imp 13869 89
+ 0 2728
= 13871 2728
= 2558 0
imp 13873 89
all 13874
imp 13875 89
imp 13876 1231
= 2 2181
imp 13878 89
all 13879
imp 13880 89
= 1233 2390
imp 2605 1291
imp 13883 89
imp 13884 89
imp 13882 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13881 13899
imp 13900 89
imp 13877 13901
imp 13902 89
= 2629 2537
imp 13904 89
all 13905
imp 13906 89
imp 13907 191
= 6142 2627
imp 13909 89
all 13910
imp 13911 89
+ 2399 112
= 13913 2173
= 577 7514
imp 13915 89
all 13916
imp 13917 89
+ 7519 127
= 17 13919
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
imp 13918 13924
imp 13925 89
imp 13926 89
imp 7511 13927
imp 13928 89
imp 13929 89
imp 748 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 13938 1618
imp 13939 89
imp 13940 89
imp 2676 13941
imp 13942 89
imp 13943 89
imp 13914 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 13912 13958
imp 13959 89
imp 13908 13960
imp 13961 89
= 9368 13707
imp 13963 89
all 13964
imp 13965 89
+ 13712 9366
= 1156 13967
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 13966 13972
imp 13973 89
imp 13962 13974
imp 13903 13975
imp 11377 13976
imp 13872 13977
imp 13870 13978
= 231 5168
imp 13980 89
all 13981
imp 13982 89
+ 0 2537
= 13984 2537
= 7813 0
imp 13986 89
all 13987
imp 13988 89
imp 13989 1461
= 2 2398
imp 13991 89
all 13992
imp 13993 89
= 1233 2964
imp 7858 9002
imp 13996 89
imp 13997 89
imp 13995 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 13994 14012
imp 14013 89
imp 13990 14014
imp 14015 89
= 2558 2628
imp 14017 89
all 14018
imp 14019 89
imp 14020 191
= 2629 2181
imp 14022 89
all 14023
imp 14024 89
+ 2972 112
= 14026 2390
= 577 7728
imp 14028 89
all 14029
imp 14030 89
+ 7733 127
= 17 14032
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 14031 14037
imp 14038 89
imp 14039 89
imp 7725 14040
imp 14041 89
imp 14042 89
imp 748 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
imp 14051 1618
imp 14052 89
imp 14053 89
imp 2605 14054
imp 14055 89
imp 14056 89
imp 14027 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
imp 14025 14071
imp 14072 89
imp 14021 14073
imp 14074 89
= 9485 13736
imp 14076 89
all 14077
imp 14078 89
+ 13741 9483
= 1119 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14079 14085
imp 14086 89
imp 14075 14087
imp 14016 14088
imp 11709 14089
imp 13985 14090
imp 13983 14091
all 14092
= 231 2785
imp 14094 89
all 14095
imp 14096 89
+ 0 2628
= 14098 2628
= 680 13561
imp 14100 89
all 14101
imp 14102 89
+ 13566 112
= 1148 14104
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
imp 14103 14109
imp 14110 89
= 10217 0
imp 14112 89
all 14113
imp 14114 89
imp 14115 1461
= 2 2173
imp 14117 89
all 14118
imp 14119 89
= 1233 2648
imp 10262 9002
imp 14122 89
imp 14123 89
imp 14121 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14120 14138
imp 14139 89
imp 14116 14140
imp 14141 89
= 7813 2182
imp 14143 89
all 14144
imp 14145 89
imp 14146 191
= 2558 2398
imp 14148 89
all 14149
imp 14150 89
+ 2796 112
= 14152 2964
= 577 2808
imp 14154 89
all 14155
imp 14156 89
+ 2813 127
= 17 14158
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 14157 14163
imp 14164 89
imp 14165 89
imp 2805 14166
imp 14167 89
imp 14168 89
imp 748 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 14177 1618
imp 14178 89
imp 14179 89
imp 7858 14180
imp 14181 89
imp 14182 89
imp 14153 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14151 14197
imp 14198 89
imp 14147 14199
imp 14200 89
* 732 1119
s 14202
= 2236 14203
imp 14204 89
all 14205
imp 14206 89
* 1 14203
+ 14208 2234
= 1148 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 14207 14214
imp 14215 89
imp 14201 14216
imp 14142 14217
imp 14111 14218
imp 14099 14219
imp 14097 14220
all 14221
all 14222
= 231 8014
imp 14224 89
all 14225
imp 14226 89
= 1233 2182
= 680 13591
imp 14229 89
all 14230
imp 14231 89
+ 13596 112
= 1111 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 14232 14238
imp 14239 89
= 10465 0
imp 14241 89
all 14242
imp 14243 89
imp 14244 1461
= 2 2390
imp 14246 89
all 14247
imp 14248 89
= 1233 2577
imp 10510 9002
imp 14251 89
imp 14252 89
imp 14250 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 14249 14267
imp 14268 89
imp 14245 14269
imp 14270 89
* 732 1148
s 14272
= 2236 14273
imp 14274 89
all 14275
imp 14276 89
* 1 14273
+ 14278 2234
= 1111 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14277 14284
imp 14285 89
imp 10562 14286
imp 14271 14287
imp 14240 14288
imp 14228 14289
imp 14227 14290
all 14291
all 14292
all 14293
imp 10862 11200
imp 10831 14295
imp 11087 14296
imp 10892 14297
imp 10891 14298
all 14299
all 14300
all 14301
all 14302
spec 14303 0 3567
spec 14294 1120 14304
spec 14223 0 14305
spec 14093 51 14306
spec 13979 1 14307
spec 235 1120 3567
mp 13866 14308 14309
= 13871 1
+ 51 1119
= 1 2728
= 2728 1
+ 1119 51
+ 1148 1
+ 1 1148
= 14316 14317
spec 15 1119 3567
spec 14318 51 14319
+ 1148 51
= 1 14321
= 14321 1
+ 1119 0
s 14324
+ 1148 0
s 14326
= 14327 193
add0 1119
law 14329
refl 14325
law 14331
subst 14328 14324 1119 14330 14332
addS 1119 0
law 14334
subst 14323 14325 1120 14333 14335
refl 14315
law 14337
subst 14322 14315 1120 14336 14338
subst 14314 14315 14312 14320 14339
refl 1120
law 14341
subst 14313 1120 14312 14340 14342
+ 0 14312
spec 3 14312 3567
= 13871 2
refl 13861
law 14347
subst 14346 1120 14312 14340 14348
subst 14311 14344 14312 14345 14349
subst 14311 14312 1120 14343 14350
mp 13862 14310 14351
mp 11067 14352 3567
spec 1312 1111 3567
mp 13860 14353 14354
mp 13507 14355 3567
subst 13732 13821 1 13829 14356
mp 13693 13820 14357
subst 9092 17 1 14358 9758
+ 0 5
= 1 14360
* 732 705
s 14362
= 7 14363
imp 14364 89
all 14365
imp 14366 89
* 1 14363
+ 14368 5
= 794 14369
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
imp 14367 14374
imp 14375 89
= 169 14363
imp 14377 89
all 14378
imp 14379 89
+ 14368 17
= 794 14381
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 14380 14386
imp 14387 89
= 680 13412
imp 14389 89
all 14390
imp 14391 89
+ 13417 112
= 894 14393
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 14392 14398
imp 14399 89
= 7 13412
imp 14401 89
all 14402
imp 14403 89
+ 13417 5
= 894 14405
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 14404 14410
imp 14411 89
imp 14412 3709
imp 14400 14413
= 169 13680
imp 14415 89
all 14416
imp 14417 89
+ 13685 17
= 1035 14419
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
imp 14418 14424
imp 14425 89
imp 13693 104
imp 14426 14427
all 14428
* 298 1035
s 14430
= 169 14431
imp 14432 89
all 14433
imp 14434 89
* 1 14431
+ 14436 17
= 1156 14437
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 14435 14442
imp 14443 89
= 7 14431
imp 14445 89
all 14446
imp 14447 89
+ 14436 5
= 1156 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 14448 14454
imp 14455 89
imp 14456 104
imp 14444 14457
all 14458
all 14459
= 1119 477
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 475 14465
imp 14466 89
= 1119 632
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 631 14472
imp 14473 89
imp 14474 104
imp 14467 14475
all 14476
all 14477
all 14478
spec 645 705 3567
spec 14479 534 14480
spec 14460 51 14481
spec 14429 5 14482
spec 14414 1 14483
mp 14388 14484 3567
= 7707 0
imp 14486 89
all 14487
imp 14488 89
imp 14489 1231
= 2 2628
imp 14491 89
all 14492
imp 14493 89
= 1233 2972
imp 7753 1291
imp 14496 89
imp 14497 89
imp 14495 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
imp 14494 14512
imp 14513 89
imp 14490 14514
imp 14515 89
= 2786 0
imp 14517 89
all 14518
imp 14519 89
imp 14520 1231
= 2 2182
imp 14522 89
all 14523
imp 14524 89
= 1233 2796
imp 2833 1291
imp 14527 89
imp 14528 89
imp 14526 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 14525 14543
imp 14544 89
imp 14521 14545
imp 14546 89
= 9368 13412
imp 14548 89
all 14549
imp 14550 89
+ 13417 9366
= 894 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14551 14557
imp 14558 89
imp 13962 14559
imp 14547 14560
imp 10737 14561
imp 13872 14562
imp 13870 14563
= 8015 0
imp 14565 89
all 14566
imp 14567 89
imp 14568 1461
= 2 2399
imp 14570 89
all 14571
imp 14572 89
= 1233 3142
imp 8061 9002
imp 14575 89
imp 14576 89
imp 14574 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
imp 14573 14591
imp 14592 89
imp 14569 14593
imp 14594 89
= 9485 13680
imp 14596 89
all 14597
imp 14598 89
+ 13685 9483
= 1035 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 14599 14605
imp 14606 89
imp 14075 14607
imp 14595 14608
imp 11067 14609
imp 13985 14610
imp 13983 14611
all 14612
= 10324 0
imp 14614 89
all 14615
imp 14616 89
imp 14617 1461
= 2 2972
imp 14619 89
all 14620
imp 14621 89
= 1233 2649
imp 10370 9002
imp 14624 89
imp 14625 89
imp 14623 14626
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
imp 14637 89
all 14638
imp 14639 89
imp 14622 14640
imp 14641 89
imp 14618 14642
imp 14643 89
= 2236 13707
imp 14645 89
all 14646
imp 14647 89
+ 13712 2234
= 1156 14649
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
imp 14648 14654
imp 14655 89
imp 14201 14656
imp 14644 14657
imp 13410 14658
imp 14099 14659
imp 14097 14660
all 14661
all 14662
= 680 11696
imp 14664 89
all 14665
imp 14666 89
+ 11701 112
= 1119 14668
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
imp 14667 14673
imp 14674 89
= 10588 0
imp 14676 89
all 14677
imp 14678 89
imp 14679 1461
= 2 2796
imp 14681 89
all 14682
imp 14683 89
= 1233 2578
imp 10634 9002
imp 14686 89
imp 14687 89
imp 14685 14688
imp 14689 89
imp 14690 89
all 14691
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
imp 14684 14702
imp 14703 89
imp 14680 14704
imp 14705 89
= 2236 13736
imp 14707 89
all 14708
imp 14709 89
+ 13741 2234
= 1119 14711
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 14710 14716
imp 14717 89
imp 10562 14718
imp 14706 14719
imp 14675 14720
imp 14228 14721
imp 14227 14722
all 14723
all 14724
all 14725
imp 10862 2712
imp 10977 14727
imp 2557 14728
imp 10892 14729
imp 10891 14730
all 14731
all 14732
all 14733
all 14734
spec 14735 0 3567
spec 14726 1120 14736
spec 14663 0 14737
spec 14613 51 14738
spec 14564 1 14739
mp 13866 14740 14309
mp 13862 14741 14351
mp 2506 14742 3567
spec 1312 2537 3567
mp 14516 14743 14744
mp 13507 14745 3567
subst 14412 13821 1 13829 14746
mp 14376 14485 14747
subst 8986 5 1 14748 8988
refl 2
law 14750
subst 14361 2 1 13823 14751
subst 14361 1 5 14749 14752
subst 13678 1 17 14359 14753
subst 13547 0 112 13677 14754
mp 9922 3567 14755
intro 14756
gen 14757
mp 13509 13545 14758
intro 14759
dne 14760
intro 14761
intro 14762
intro 14763
gen 14764
gen 14765
gen 14766
intro 14767
mp 13447 13448 14768
= 7 2544
imp 14770 89
all 14771
imp 14772 89
+ 2549 5
= 1148 14774
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 14773 14779
imp 14780 89
imp 14781 89
all 14782
* 168 1148
s 14784
= 7 14785
imp 14786 89
all 14787
imp 14788 89
* 1 14785
+ 14790 5
= 1111 14791
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
imp 14789 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
= 2627 333
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
imp 322 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
all 14811
spec 350 1156 3567
spec 14812 1035 14813
spec 14801 112 14814
* 3062 1156
s 14816
= 7 14817
imp 14818 89
all 14819
imp 14820 89
* 1 14817
+ 14822 5
= 1119 14823
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 14821 14828
imp 14829 89
imp 14830 89
all 14831
* 168 1119
s 14833
= 7 14834
imp 14835 89
all 14836
imp 14837 89
* 1 14834
+ 14839 5
= 1148 14840
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 14838 14845
imp 14846 89
imp 14847 89
all 14848
imp 14849 89
= 1111 333
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 322 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
all 14860
spec 350 1035 3567
spec 14861 894 14862
spec 14850 576 14863
* 5967 1035
s 14865
= 7 14866
imp 14867 89
all 14868
imp 14869 89
* 1 14866
+ 14871 5
= 1156 14872
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
imp 14870 14877
imp 14878 89
imp 14879 89
all 14880
* 168 1156
s 14882
= 7 14883
imp 14884 89
all 14885
imp 14886 89
* 1 14883
+ 14888 5
= 1119 14889
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 14887 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
= 1148 333
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 322 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
all 14909
spec 350 894 3567
spec 14910 794 14911
spec 14899 578 14912
= 4382 2181
imp 14914 89
all 14915
= 1097 2182
imp 14917 89
all 14918
imp 14919 89
= 4254 6
imp 14921 89
all 14922
imp 14923 89
= 4515 5
imp 14925 89
all 14926
imp 14927 89
imp 14924 14928
spec 267 527 3567
spec 14929 2627 14930
mp 14920 14931 3567
= 10765 794
imp 14933 89
all 14934
imp 14935 89
imp 14936 191
= 4589 2964
imp 14938 89
all 14939
imp 14940 89
= 4594 2640
imp 4619 1618
imp 14943 89
imp 14944 89
imp 10810 14945
imp 14946 89
imp 14947 89
imp 14942 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 14941 14962
imp 14963 89
imp 14937 14964
imp 14965 89
imp 14966 89
all 14967
= 11088 17
imp 14969 89
all 14970
imp 14971 89
imp 14972 191
= 25 2648
imp 14974 89
all 14975
imp 14976 89
= 1033 2569
imp 11133 1735
imp 14979 89
imp 14980 89
imp 14978 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 14977 14995
imp 14996 89
imp 14973 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
spec 2041 2173 3567
spec 15002 534 15003
= 11088 1511
imp 15005 89
all 15006
imp 15007 89
imp 15008 191
= 3246 2648
imp 15010 89
all 15011
imp 15012 89
+ 1120 112
= 15014 2569
= 577 5170
imp 15016 89
all 15017
imp 15018 89
+ 5175 127
= 17 15020
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
imp 15019 15025
imp 15026 89
imp 15027 89
imp 5167 15028
imp 15029 89
imp 15030 89
imp 748 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 1618
imp 15040 89
imp 15041 89
imp 11133 15042
imp 15043 89
imp 15044 89
imp 15015 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15013 15059
imp 15060 89
imp 15009 15061
imp 15062 89
imp 15063 89
all 15064
= 11405 17
imp 15066 89
all 15067
imp 15068 89
imp 15069 191
= 25 2577
imp 15071 89
all 15072
imp 15073 89
= 1033 7824
imp 11450 1735
imp 15076 89
imp 15077 89
imp 15075 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15074 15092
imp 15093 89
imp 15070 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
spec 2041 2390 3567
spec 15099 903 15100
imp 11502 89
all 15102
spec 15099 17 15100
= 534 3724
+ 1 794
= 705 15106
+ 527 70
= 1 894
+ 534 148
s 15110
+ 15111 1
* 1658 2173
s 15113
= 15112 15114
imp 15115 89
all 15116
imp 15117 89
* 1 15114
+ 15119 15110
= 2390 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15118 15125
imp 15126 89
= 3246 15114
imp 15128 89
all 15129
imp 15130 89
+ 15119 894
= 2390 15132
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
imp 15131 15137
imp 15138 89
* 7453 2390
s 15140
= 2162 15141
imp 15142 89
all 15143
imp 15144 89
* 1 15141
+ 15146 1035
= 2964 15147
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 15145 15152
imp 15153 89
= 7 15141
imp 15155 89
all 15156
imp 15157 89
+ 15146 5
= 2964 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 15158 15164
imp 15165 89
= 894 1
imp 15166 15167
imp 15154 15168
* 3130 2964
s 15170
= 169 15171
imp 15172 89
all 15173
imp 15174 89
* 1 15171
+ 15176 17
= 2648 15177
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 15175 15182
imp 15183 89
= 7 15171
imp 15185 89
all 15186
imp 15187 89
+ 15176 5
= 2648 15189
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
imp 15188 15194
imp 15195 89
imp 15196 104
imp 15184 15197
all 15198
* 298 2648
s 15200
= 169 15201
imp 15202 89
all 15203
imp 15204 89
* 1 15201
+ 15206 17
= 2577 15207
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 15205 15212
imp 15213 89
= 7 15201
imp 15215 89
all 15216
imp 15217 89
+ 15206 5
= 2577 15219
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 15218 15224
imp 15225 89
imp 15226 104
imp 15214 15227
all 15228
all 15229
= 2640 477
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
imp 475 15235
imp 15236 89
= 2640 632
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 631 15242
imp 15243 89
imp 15244 104
imp 15237 15245
all 15246
all 15247
all 15248
spec 645 2173 3567
spec 15249 2398 15250
spec 15230 1511 15251
spec 15199 794 15252
spec 15169 15108 15253
mp 15139 15254 3567
= 11405 1035
imp 15256 89
all 15257
imp 15258 89
imp 15259 3612
= 5016 2577
imp 15261 89
all 15262
imp 15263 89
= 5021 7824
imp 5046 3662
imp 15266 89
imp 15267 89
imp 11450 15268
imp 15269 89
imp 15270 89
imp 15265 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 15264 15285
imp 15286 89
imp 15260 15287
imp 15288 89
* 1476 2173
s 15290
= 1097 15291
imp 15292 89
all 15293
imp 15294 89
* 1 15291
+ 15296 534
= 2390 15297
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
imp 15295 15302
imp 15303 89
= 4387 2390
= 2162 3142
imp 15306 89
all 15307
imp 15308 89
= 2379 2649
imp 15310 89
all 15311
imp 15312 89
+ 1035 127
= 15314 2964
* 1157 2390
s 15316
= 4254 15317
imp 15318 89
all 15319
imp 15320 89
* 1 15317
+ 15322 705
= 2964 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 15321 15328
imp 15329 89
= 11730 1156
imp 15331 89
all 15332
imp 15333 89
imp 15334 4162
+ 1156 1
= 15336 2640
imp 15337 89
all 15338
imp 15339 89
+ 1111 112
= 15341 10228
= 577 2401
imp 15343 89
all 15344
imp 15345 89
+ 2406 127
= 17 15347
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
imp 15346 15352
imp 15353 89
imp 15354 89
imp 2397 15355
imp 15356 89
imp 15357 89
imp 748 15358
imp 15359 89
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
all 15364
imp 15365 89
imp 15366 4174
imp 15367 89
imp 15368 89
imp 11775 15369
imp 15370 89
imp 15371 89
imp 15342 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15340 15386
imp 15387 89
imp 15335 15388
imp 15389 89
imp 11409 191
imp 11450 3786
imp 15392 89
imp 15393 89
imp 11415 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 11414 15408
imp 15409 89
imp 15391 15410
imp 15411 89
* 127 5
+ 705 15413
s 15414
+ 15415 1
= 15416 15141
imp 15417 89
all 15418
imp 15419 89
+ 15146 15414
= 2964 15421
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 15420 15426
imp 15427 89
imp 15412 15428
imp 15390 15429
imp 15330 15430
imp 15315 15431
imp 15313 15432
= 2953 2578
imp 15434 89
all 15435
imp 15436 89
+ 1156 379
= 15438 2648
* 1120 2964
s 15440
= 4375 15441
imp 15442 89
all 15443
imp 15444 89
* 1 15441
+ 15446 794
= 2648 15447
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
imp 15445 15452
imp 15453 89
= 12026 1119
imp 15455 89
all 15456
imp 15457 89
imp 15458 1461
+ 1119 1
= 15460 2569
imp 15461 89
all 15462
imp 15463 89
+ 2627 112
= 15465 10476
= 577 2974
imp 15467 89
all 15468
imp 15469 89
+ 2979 127
= 17 15471
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
imp 15470 15476
imp 15477 89
imp 15478 89
imp 2971 15479
imp 15480 89
imp 15481 89
imp 748 15482
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 15490 1544
imp 15491 89
imp 15492 89
imp 12071 15493
imp 15494 89
imp 15495 89
imp 15466 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15464 15510
imp 15511 89
imp 15459 15512
imp 15513 89
= 11730 527
imp 15515 89
all 15516
imp 15517 89
imp 15518 191
= 1104 2640
imp 15520 89
all 15521
imp 15522 89
= 1109 10228
imp 11775 3959
imp 15525 89
imp 15526 89
imp 15524 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15523 15541
imp 15542 89
imp 15519 15543
imp 15544 89
+ 794 69
s 15546
+ 15547 1
= 15548 15171
imp 15549 89
all 15550
imp 15551 89
+ 15176 15546
= 2648 15553
imp 15554 89
all 15555
imp 15556 89
imp 15557 89
imp 15552 15558
imp 15559 89
imp 15545 15560
imp 15514 15561
imp 15454 15562
imp 15439 15563
imp 15437 15564
all 15565
= 6007 7718
imp 15567 89
all 15568
imp 15569 89
+ 1119 527
= 15571 2577
* 2728 2648
s 15573
= 680 15574
imp 15575 89
all 15576
imp 15577 89
* 1 15574
+ 15579 112
= 2577 15580
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
imp 15578 15585
imp 15586 89
= 12301 1148
imp 15588 89
all 15589
imp 15590 89
imp 15591 1461
= 14316 7824
imp 15593 89
all 15594
imp 15595 89
+ 2181 112
= 15597 10776
= 577 6026
imp 15599 89
all 15600
imp 15601 89
+ 6031 127
= 17 15603
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
imp 15602 15608
imp 15609 89
imp 15610 89
imp 6024 15611
imp 15612 89
imp 15613 89
imp 748 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
imp 15622 1544
imp 15623 89
imp 15624 89
imp 12346 15625
imp 15626 89
imp 15627 89
imp 15598 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
imp 15596 15642
imp 15643 89
imp 15592 15644
imp 15645 89
= 12026 534
imp 15647 89
all 15648
imp 15649 89
imp 15650 191
= 4382 2569
imp 15652 89
all 15653
imp 15654 89
= 4387 10476
imp 4446 1618
imp 15657 89
imp 15658 89
imp 12071 15659
imp 15660 89
imp 15661 89
imp 15656 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 15655 15676
imp 15677 89
imp 15651 15678
imp 15679 89
* 7328 2648
s 15681
= 2236 15682
imp 15683 89
all 15684
imp 15685 89
* 1 15682
+ 15687 2234
= 2577 15688
imp 15689 89
all 15690
imp 15691 89
imp 15692 89
imp 15686 15693
imp 15694 89
imp 15680 15695
imp 15646 15696
imp 15587 15697
imp 15572 15698
imp 15570 15699
all 15700
all 15701
= 6142 2798
imp 15703 89
all 15704
imp 15705 89
= 5021 2640
* 2537 2577
s 15708
= 680 15709
imp 15710 89
all 15711
imp 15712 89
* 1 15709
+ 15714 112
= 2640 15715
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
imp 15713 15720
imp 15721 89
= 12565 1111
imp 15723 89
all 15724
imp 15725 89
imp 15726 1461
+ 1111 1
= 15728 10228
imp 15729 89
all 15730
imp 15731 89
+ 2398 112
= 15733 11099
= 577 6161
imp 15735 89
all 15736
imp 15737 89
+ 6166 127
= 17 15739
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
imp 15738 15744
imp 15745 89
imp 15746 89
imp 6159 15747
imp 15748 89
imp 15749 89
imp 748 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 15758 1544
imp 15759 89
imp 15760 89
imp 12610 15761
imp 15762 89
imp 15763 89
imp 15734 15764
imp 15765 89
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 15732 15778
imp 15779 89
imp 15727 15780
imp 15781 89
* 2723 2577
s 15783
= 2236 15784
imp 15785 89
all 15786
imp 15787 89
* 1 15784
+ 15789 2234
= 2640 15790
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15788 15795
imp 15796 89
imp 12662 15797
imp 15782 15798
imp 15722 15799
imp 15707 15800
imp 15706 15801
all 15802
all 15803
all 15804
= 902 8026
imp 15806 89
all 15807
imp 15808 89
= 892 2569
* 578 2640
s 15811
= 680 15812
imp 15813 89
all 15814
imp 15815 89
* 1 15812
+ 15817 112
= 2569 15818
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 15816 15823
imp 15824 89
= 12565 127
imp 15826 89
all 15827
imp 15828 89
imp 15829 191
= 128 10228
imp 15831 89
all 15832
imp 15833 89
= 1467 11099
imp 12610 2212
imp 15836 89
imp 15837 89
imp 15835 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 15834 15852
imp 15853 89
imp 15830 15854
imp 15855 89
* 1643 2640
s 15857
= 2236 15858
imp 15859 89
all 15860
imp 15861 89
* 1 15858
+ 15863 2234
= 2569 15864
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 15862 15869
imp 15870 89
imp 15856 15871
imp 12842 15872
imp 15825 15873
imp 15810 15874
imp 15809 15875
all 15876
all 15877
all 15878
all 15879
spec 15880 894 3567
spec 15805 112 15881
spec 15702 527 15882
spec 15566 17 15883
spec 15433 1 15884
= 5016 2964
imp 15886 89
all 15887
imp 15888 89
= 15336 5
imp 15890 89
all 15891
imp 15892 89
= 2379 6
imp 15894 89
all 15895
imp 15896 89
imp 15893 15897
spec 175 894 3567
spec 15898 2390 15899
imp 15897 15893
spec 267 894 3567
spec 15901 2390 15902
mp 15309 15903 3567
mp 15889 15900 15904
mp 15309 15885 15905
mp 15305 15906 3567
mp 15304 15907 3567
mp 15289 15908 3567
mp 11502 15909 3567
mp 15127 15255 15910
refl 794
law 15912
subst 15109 794 15108 15911 15913
+ 15110 1
= 705 15915
+ 379 59
= 1 794
+ 527 69
s 15919
+ 15920 1
* 10141 2181
s 15922
= 15921 15923
imp 15924 89
all 15925
imp 15926 89
* 1 15923
+ 15928 15919
= 2398 15929
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 15927 15934
imp 15935 89
= 4375 15923
imp 15937 89
all 15938
imp 15939 89
+ 15928 794
= 2398 15941
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
imp 15940 15946
imp 15947 89
* 10417 2398
s 15949
= 3246 15950
imp 15951 89
all 15952
imp 15953 89
* 1 15950
+ 15955 894
= 2173 15956
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 15954 15961
imp 15962 89
= 7 15950
imp 15964 89
all 15965
imp 15966 89
+ 15955 5
= 2173 15968
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
imp 15967 15973
imp 15974 89
= 794 1
imp 15975 15976
imp 15963 15977
* 10681 2173
s 15979
= 169 15980
imp 15981 89
all 15982
imp 15983 89
* 1 15980
+ 15985 17
= 2390 15986
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
imp 15984 15991
imp 15992 89
= 7 15980
imp 15994 89
all 15995
imp 15996 89
+ 15985 5
= 2390 15998
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 15997 16003
imp 16004 89
imp 16005 104
imp 15993 16006
all 16007
* 298 2390
s 16009
= 169 16010
imp 16011 89
all 16012
imp 16013 89
* 1 16010
+ 16015 17
= 2964 16016
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
imp 16014 16021
imp 16022 89
= 7 16010
imp 16024 89
all 16025
imp 16026 89
+ 16015 5
= 2964 16028
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
imp 16027 16033
imp 16034 89
imp 16035 104
imp 16023 16036
all 16037
all 16038
= 2648 477
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
imp 475 16044
imp 16045 89
= 2648 632
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
imp 631 16051
imp 16052 89
imp 16053 104
imp 16046 16054
all 16055
all 16056
all 16057
spec 645 2181 3567
spec 16058 2627 16059
spec 16039 1587 16060
spec 16008 705 16061
spec 15978 15917 16062
mp 15948 16063 3567
= 11405 1476
imp 16065 89
all 16066
imp 16067 89
imp 16068 1461
= 2162 2577
imp 16070 89
all 16071
imp 16072 89
+ 2728 112
= 16074 7824
= 577 9826
imp 16076 89
all 16077
imp 16078 89
+ 9831 127
= 17 16080
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 16079 16085
imp 16086 89
imp 16087 89
imp 9824 16088
imp 16089 89
imp 16090 89
imp 748 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 16099 1544
imp 16100 89
imp 16101 89
imp 11450 16102
imp 16103 89
imp 16104 89
imp 16075 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 16073 16119
imp 16120 89
imp 16069 16121
imp 16122 89
* 1658 2181
s 16124
= 2262 16125
imp 16126 89
all 16127
imp 16128 89
* 1 16125
+ 16130 527
= 2398 16131
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
imp 16129 16136
imp 16137 89
+ 1511 112
= 16139 2796
= 9807 7512
imp 16141 89
all 16142
imp 16143 89
+ 7453 1
= 16145 7726
imp 16146 89
all 16147
imp 16148 89
+ 1476 127
= 16150 3142
* 7453 2398
s 16152
= 1097 16153
imp 16154 89
all 16155
imp 16156 89
* 1 16153
+ 16158 534
= 2173 16159
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 16157 16164
imp 16165 89
= 11730 1157
imp 16167 89
all 16168
imp 16169 89
imp 16170 3612
= 2379 2640
imp 16172 89
all 16173
imp 16174 89
+ 2537 112
= 16176 10228
= 169 2796
imp 16178 89
all 16179
imp 16180 89
imp 16181 772
all 16182
all 16183
* 8014 5
s 16185
= 577 16186
imp 16187 89
all 16188
imp 16189 89
* 1 16186
+ 16191 127
= 17 16192
imp 16193 89
all 16194
imp 16195 89
imp 16196 89
imp 16190 16197
imp 16198 89
imp 16199 89
imp 16184 16200
imp 16201 89
imp 16202 89
imp 748 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 16211 3662
imp 16212 89
imp 16213 89
imp 11775 16214
imp 16215 89
imp 16216 89
imp 16177 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
all 16229
imp 16230 89
imp 16175 16231
imp 16232 89
imp 16171 16233
imp 16234 89
= 15112 15950
imp 16236 89
all 16237
imp 16238 89
+ 15955 15110
= 2173 16240
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 16239 16245
imp 16246 89
imp 15412 16247
imp 16235 16248
imp 16166 16249
imp 16151 16250
imp 16149 16251
= 3131 2806
imp 16253 89
all 16254
imp 16255 89
+ 1157 379
= 16257 2649
* 3130 2173
s 16259
= 4254 16260
imp 16261 89
all 16262
imp 16263 89
* 1 16260
+ 16265 705
= 2390 16266
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 16264 16271
imp 16272 89
= 12026 1120
imp 16274 89
all 16275
imp 16276 89
imp 16277 1461
= 2953 2569
imp 16279 89
all 16280
imp 16281 89
+ 2628 112
= 16283 10476
= 577 3152
imp 16285 89
all 16286
imp 16287 89
+ 3157 127
= 17 16289
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
imp 16288 16294
imp 16295 89
imp 16296 89
imp 3149 16297
imp 16298 89
imp 16299 89
imp 748 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16308 1544
imp 16309 89
imp 16310 89
imp 12071 16311
imp 16312 89
imp 16313 89
imp 16284 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
imp 16282 16328
imp 16329 89
imp 16278 16330
imp 16331 89
+ 705 69
s 16333
+ 16334 1
= 16335 15980
imp 16336 89
all 16337
imp 16338 89
+ 15985 16333
= 2390 16340
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
imp 16339 16345
imp 16346 89
imp 15545 16347
imp 16332 16348
imp 16273 16349
imp 16258 16350
imp 16256 16351
all 16352
= 7329 8034
imp 16354 89
all 16355
imp 16356 89
+ 1120 527
= 16358 2578
* 7328 2390
s 16360
= 680 16361
imp 16362 89
all 16363
imp 16364 89
* 1 16361
+ 16366 112
= 2964 16367
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
imp 16365 16372
imp 16373 89
= 12301 2728
imp 16375 89
all 16376
imp 16377 89
imp 16378 1461
= 6007 7824
imp 16380 89
all 16381
imp 16382 89
= 13458 10776
imp 13483 1544
imp 16385 89
imp 16386 89
imp 12346 16387
imp 16388 89
imp 16389 89
imp 16384 16390
imp 16391 89
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
imp 16401 89
all 16402
imp 16403 89
imp 16383 16404
imp 16405 89
imp 16379 16406
imp 16407 89
* 11010 2390
s 16409
= 2236 16410
imp 16411 89
all 16412
imp 16413 89
* 1 16410
+ 16415 2234
= 2964 16416
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
imp 16414 16421
imp 16422 89
imp 15680 16423
imp 16408 16424
imp 16374 16425
imp 16359 16426
imp 16357 16427
all 16428
all 16429
= 7494 10343
imp 16431 89
all 16432
imp 16433 89
= 16074 7718
* 2723 2964
s 16436
= 680 16437
imp 16438 89
all 16439
imp 16440 89
* 1 16437
+ 16442 112
= 2648 16443
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
imp 16441 16448
imp 16449 89
= 12565 2537
imp 16451 89
all 16452
imp 16453 89
imp 16454 1461
= 6142 10228
imp 16456 89
all 16457
imp 16458 89
= 13913 11099
imp 13938 1544
imp 16461 89
imp 16462 89
imp 12610 16463
imp 16464 89
imp 16465 89
imp 16460 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16459 16480
imp 16481 89
imp 16455 16482
imp 16483 89
* 11319 2964
s 16485
= 2236 16486
imp 16487 89
all 16488
imp 16489 89
* 1 16486
+ 16491 2234
= 2648 16492
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
imp 16490 16497
imp 16498 89
imp 12662 16499
imp 16484 16500
imp 16450 16501
imp 16435 16502
imp 16434 16503
all 16504
all 16505
all 16506
= 902 10607
imp 16508 89
all 16509
imp 16510 89
= 892 2798
* 578 2648
s 16513
= 680 16514
imp 16515 89
all 16516
imp 16517 89
* 1 16514
+ 16519 112
= 2577 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 16518 16525
imp 16526 89
* 1643 2648
s 16528
= 2236 16529
imp 16530 89
all 16531
imp 16532 89
* 1 16529
+ 16534 2234
= 2577 16535
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
imp 16533 16540
imp 16541 89
imp 15856 16542
imp 12842 16543
imp 16527 16544
imp 16512 16545
imp 16511 16546
all 16547
all 16548
all 16549
all 16550
spec 16551 1511 3567
spec 16507 112 16552
spec 16430 379 16553
spec 16353 5 16554
spec 16252 1 16555
= 2379 5
imp 16557 89
all 16558
imp 16559 89
= 16145 6
imp 16561 89
all 16562
imp 16563 89
imp 16560 16564
spec 175 1511 3567
spec 16565 2796 16566
mp 15309 16567 15905
mp 16144 16556 16568
= 16150 193
= 1 2964
= 1 15314
refl 4387
law 16573
subst 16572 4387 2390 3567 16574
refl 2390
law 16576
subst 16571 2390 4387 16575 16577
= 16150 1
+ 112 894
+ 51 16580
s 4387
s 15314
= 1 16583
= 16583 1
+ 16580 51
+ 127 1035
+ 16587 51
= 16588 1
+ 51 894
+ 112 16590
+ 127 231
+ 51 128
= 16592 16593
+ 379 8
+ 5 2083
= 16595 16596
all 16597
spec 34 112 3567
spec 16598 51 16599
spec 16594 894 16600
+ 894 51
+ 112 16602
+ 1035 51
+ 127 16604
= 16605 128
+ 1 1035
= 5016 16607
spec 15 894 3567
spec 16608 51 16609
refl 16603
law 16611
subst 16606 16602 16590 16610 16612
+ 16587 1
+ 127 5016
= 16614 16615
+ 490 1
= 16617 16595
all 16618
spec 23 112 3567
spec 16619 894 16620
spec 16616 51 16621
subst 16589 16603 16591 16613 16622
subst 16589 16591 16581 16601 16623
s 16580
= 1 16588
+ 16580 0
s 16627
+ 16587 0
s 16629
= 16630 193
add0 16580
law 16632
refl 16628
law 16634
subst 16631 16627 16580 16633 16635
addS 16580 0
law 16637
subst 16589 16628 16625 16636 16638
refl 16586
law 16640
subst 16626 16586 16625 16639 16641
= 16583 193
spec 16608 112 16609
refl 16582
law 16645
subst 16643 4387 16580 16644 16646
subst 16585 16625 16586 16642 16647
subst 16585 16586 16581 16624 16648
subst 16584 16582 16581 16649 16646
+ 16590 112
+ 51 1035
+ 16652 127
= 16653 1
+ 51 4387
+ 51 15314
= 16656 231
refl 16655
law 16658
subst 16657 4387 16580 16644 16659
+ 16652 1
+ 51 5016
= 16661 16662
spec 7064 894 7065
spec 16663 112 16664
subst 16654 16655 16581 16660 16665
+ 1 127
= 16150 16667
= 1476 1
= 1 16604
= 16604 1
+ 894 0
s 16672
+ 1035 0
s 16674
= 16675 193
add0 894
law 16677
refl 16673
law 16679
subst 16676 16672 894 16678 16680
addS 894 0
law 16682
subst 16671 16673 1511 16681 16683
refl 16602
law 16685
subst 16670 16602 1511 16684 16686
subst 16669 16602 16590 16610 16687
refl 16139
law 16689
subst 16668 1511 16590 16688 16690
subst 16579 16651 16581 16666 16691
subst 16579 16581 16582 16650 16692
subst 16570 4387 2390 16578 16693
mp 16140 16569 16694
mp 16138 16695 3567
mp 16123 16696 3567
mp 11502 16697 3567
mp 15936 16064 16698
refl 705
law 16700
subst 15918 705 15917 16699 16701
+ 15110 15919
= 1 16703
+ 127 76
= 1 705
* 3906 5
+ 379 16707
s 16708
+ 16709 1
* 10141 1111
s 16711
= 16710 16712
imp 16713 89
all 16714
imp 16715 89
* 1 16712
+ 16717 16708
= 2627 16718
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
imp 16716 16723
imp 16724 89
= 4254 16712
imp 16726 89
all 16727
imp 16728 89
+ 16717 705
= 2627 16730
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
imp 16729 16735
imp 16736 89
* 10417 2627
s 16738
= 4375 16739
imp 16740 89
all 16741
imp 16742 89
* 1 16739
+ 16744 794
= 2181 16745
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
imp 16743 16750
imp 16751 89
= 7 16739
imp 16753 89
all 16754
imp 16755 89
+ 16744 5
= 2181 16757
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
imp 16756 16762
imp 16763 89
= 705 1
imp 16764 16765
imp 16752 16766
* 10681 2181
s 16768
= 169 16769
imp 16770 89
all 16771
imp 16772 89
* 1 16769
+ 16774 17
= 2398 16775
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
imp 16773 16780
imp 16781 89
= 7 16769
imp 16783 89
all 16784
imp 16785 89
+ 16774 5
= 2398 16787
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 16786 16792
imp 16793 89
imp 16794 104
imp 16782 16795
all 16796
* 298 2398
s 16798
= 169 16799
imp 16800 89
all 16801
imp 16802 89
* 1 16799
+ 16804 17
= 2173 16805
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 16803 16810
imp 16811 89
= 7 16799
imp 16813 89
all 16814
imp 16815 89
+ 16804 5
= 2173 16817
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
imp 16816 16822
imp 16823 89
imp 16824 104
imp 16812 16825
all 16826
all 16827
= 2390 477
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 475 16833
imp 16834 89
= 2390 632
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
imp 631 16840
imp 16841 89
imp 16842 104
imp 16835 16843
all 16844
all 16845
all 16846
spec 645 1111 3567
spec 16847 1148 16848
spec 16828 1587 16849
spec 16797 534 16850
spec 16767 16705 16851
mp 16737 16852 3567
= 11557 1476
imp 16854 89
all 16855
imp 16856 89
= 18 0
imp 16857 16858
= 2162 2578
imp 16860 89
all 16861
imp 16862 89
= 16074 8026
* 59 3712
= 16865 17
imp 16866 89
imp 999 16867
imp 16868 89
imp 16869 89
imp 16099 16870
imp 16871 89
imp 16872 89
imp 11603 16873
imp 16874 89
imp 16875 89
imp 16864 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 16863 16890
imp 16891 89
imp 16859 16892
imp 16893 89
* 1658 1111
s 16895
= 902 16896
imp 16897 89
all 16898
imp 16899 89
* 1 16896
+ 16901 379
= 2627 16902
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
imp 16900 16907
imp 16908 89
* 7453 2627
s 16910
= 2262 16911
imp 16912 89
all 16913
imp 16914 89
* 1 16911
+ 16916 527
= 2181 16917
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
imp 16915 16922
imp 16923 89
= 11868 1157
imp 16925 89
all 16926
imp 16927 89
= 3906 0
imp 16928 16929
= 2379 7718
imp 16931 89
all 16932
imp 16933 89
= 16176 10335
* 59 3458
= 16936 17
imp 16937 89
imp 999 16938
imp 16939 89
imp 16940 89
imp 16211 16941
imp 16942 89
imp 16943 89
imp 11914 16944
imp 16945 89
imp 16946 89
imp 16935 16947
imp 16948 89
imp 16949 89
all 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
imp 16934 16961
imp 16962 89
imp 16930 16963
imp 16964 89
* 892 5
+ 527 16966
s 16967
+ 16968 1
= 16969 16739
imp 16970 89
all 16971
imp 16972 89
+ 16744 16967
= 2181 16974
imp 16975 89
all 16976
imp 16977 89
imp 16978 89
imp 16973 16979
imp 16980 89
imp 15412 16981
imp 16965 16982
imp 16924 16983
imp 16151 16984
imp 16149 16985
* 3130 2181
s 16987
= 1097 16988
imp 16989 89
all 16990
imp 16991 89
* 1 16988
+ 16993 534
= 2398 16994
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
imp 16992 16999
imp 17000 89
= 12156 1120
imp 17002 89
all 17003
imp 17004 89
imp 17005 1461
= 2953 2798
imp 17007 89
all 17008
imp 17009 89
= 16283 10599
imp 12202 16311
imp 17012 89
imp 17013 89
imp 17011 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 17010 17028
imp 17029 89
imp 17006 17030
imp 17031 89
+ 534 69
s 17033
+ 17034 1
= 17035 16769
imp 17036 89
all 17037
imp 17038 89
+ 16774 17033
= 2398 17040
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 17039 17045
imp 17046 89
imp 15545 17047
imp 17032 17048
imp 17001 17049
imp 16258 17050
imp 16256 17051
all 17052
* 7328 2398
s 17054
= 680 17055
imp 17056 89
all 17057
imp 17058 89
* 1 17055
+ 17060 112
= 2173 17061
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
imp 17059 17066
imp 17067 89
= 12424 2728
imp 17069 89
all 17070
imp 17071 89
imp 17072 1461
= 6007 8026
imp 17074 89
all 17075
imp 17076 89
= 13458 10921
imp 12470 16387
imp 17079 89
imp 17080 89
imp 17078 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 17077 17095
imp 17096 89
imp 17073 17097
imp 17098 89
* 11010 2398
s 17100
= 2236 17101
imp 17102 89
all 17103
imp 17104 89
* 1 17101
+ 17106 2234
= 2173 17107
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
imp 17105 17112
imp 17113 89
imp 15680 17114
imp 17099 17115
imp 17068 17116
imp 16359 17117
imp 16357 17118
all 17119
all 17120
* 2723 2173
s 17122
= 680 17123
imp 17124 89
all 17125
imp 17126 89
* 1 17123
+ 17128 112
= 2390 17129
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
imp 17127 17134
imp 17135 89
= 12683 2537
imp 17137 89
all 17138
imp 17139 89
imp 17140 1461
= 6142 10335
imp 17142 89
all 17143
imp 17144 89
= 13913 11237
imp 12729 16463
imp 17147 89
imp 17148 89
imp 17146 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 17145 17163
imp 17164 89
imp 17141 17165
imp 17166 89
* 11319 2173
s 17168
= 2236 17169
imp 17170 89
all 17171
imp 17172 89
* 1 17169
+ 17174 2234
= 2390 17175
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
imp 17173 17180
imp 17181 89
imp 12662 17182
imp 17167 17183
imp 17136 17184
imp 16435 17185
imp 16434 17186
all 17187
all 17188
all 17189
* 578 2390
s 17191
= 680 17192
imp 17193 89
all 17194
imp 17195 89
* 1 17192
+ 17197 112
= 2964 17198
imp 17199 89
all 17200
imp 17201 89
imp 17202 89
imp 17196 17203
imp 17204 89
* 1643 2390
s 17206
= 2236 17207
imp 17208 89
all 17209
imp 17210 89
* 1 17207
+ 17212 2234
= 2964 17213
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
imp 17211 17218
imp 17219 89
imp 15856 17220
imp 12928 17221
imp 17205 17222
imp 16512 17223
imp 16511 17224
all 17225
all 17226
all 17227
all 17228
spec 17229 1511 3567
spec 17190 112 17230
spec 17121 127 17231
spec 17053 18 17232
spec 16986 1 17233
mp 16144 17234 16568
mp 16140 17235 16694
mp 16909 17236 3567
imp 16170 191
imp 16211 1618
imp 17239 89
imp 17240 89
imp 11775 17241
imp 17242 89
imp 17243 89
imp 16177 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 16175 17258
imp 17259 89
imp 17238 17260
imp 17261 89
= 113 0
imp 16928 17263
+ 534 127
* 59 17265
= 17266 17
imp 17267 89
imp 999 17268
imp 17269 89
imp 17270 89
imp 16211 17271
imp 17272 89
imp 17273 89
imp 11914 17274
imp 17275 89
imp 17276 89
imp 16935 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 16934 17291
imp 17292 89
imp 17264 17293
imp 17294 89
imp 17262 17295
imp 15390 17296
imp 16277 191
imp 16308 1618
imp 17299 89
imp 17300 89
imp 12071 17301
imp 17302 89
imp 17303 89
imp 16284 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
all 17316
imp 17317 89
imp 16282 17318
imp 17319 89
imp 17298 17320
imp 17321 89
imp 17005 216
imp 16308 1692
imp 17324 89
imp 17325 89
imp 12202 17326
imp 17327 89
imp 17328 89
imp 17011 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 17010 17343
imp 17344 89
imp 17323 17345
imp 17346 89
imp 17322 17347
imp 15514 17348
all 17349
= 12301 112
imp 17351 89
all 17352
imp 17353 89
imp 17354 1461
= 113 7824
imp 17356 89
all 17357
imp 17358 89
= 1771 10776
imp 12346 1823
imp 17361 89
imp 17362 89
imp 17360 17363
imp 17364 89
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 17359 17377
imp 17378 89
imp 17355 17379
imp 17380 89
= 12301 298
imp 17382 89
all 17383
imp 17384 89
imp 17385 191
= 680 7824
imp 17387 89
all 17388
imp 17389 89
= 1912 10776
imp 12346 1951
imp 17392 89
imp 17393 89
imp 17391 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
imp 17390 17408
imp 17409 89
imp 17386 17410
imp 17411 89
= 12424 298
imp 17413 89
all 17414
imp 17415 89
imp 17416 216
= 680 8026
imp 17418 89
all 17419
imp 17420 89
= 1912 10921
imp 12470 2010
imp 17423 89
imp 17424 89
imp 17422 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 17421 17439
imp 17440 89
imp 17417 17441
imp 17442 89
imp 17412 17443
imp 17381 17444
all 17445
all 17446
spec 2036 2648 3567
spec 17447 894 17448
spec 17350 17 17449
spec 17297 5 17450
mp 15289 17451 3567
mp 16123 17452 3567
mp 16894 17237 17453
mp 11502 17454 3567
mp 16725 16853 17455
refl 534
law 17457
subst 16706 534 16705 17456 17458
+ 1 16707
= 17460 16703
= 7 16911
imp 17462 89
all 17463
imp 17464 89
+ 16916 5
= 2181 17466
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
imp 17465 17471
imp 17472 89
= 1 3458
imp 17473 17474
imp 16166 17475
imp 15330 17476
= 169 16260
imp 17478 89
all 17479
imp 17480 89
+ 16265 17
= 2390 17482
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
imp 17481 17487
imp 17488 89
= 7 16988
imp 17490 89
all 17491
imp 17492 89
+ 16993 5
= 2398 17494
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
imp 17493 17499
imp 17500 89
+ 705 5
= 1 17502
imp 17501 17503
imp 17489 17504
imp 15454 17505
all 17506
= 169 16361
imp 17508 89
all 17509
imp 17510 89
+ 16366 17
= 2964 17512
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
imp 17511 17517
imp 17518 89
= 7 17055
imp 17520 89
all 17521
imp 17522 89
+ 17060 5
= 2173 17524
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
imp 17523 17529
imp 17530 89
imp 17531 2926
imp 17519 17532
imp 15587 17533
all 17534
all 17535
= 5016 3142
imp 17537 89
all 17538
imp 17539 89
= 5016 1476
imp 17541 89
all 17542
imp 17543 89
= 15336 1157
imp 17545 89
all 17546
imp 17547 89
imp 16560 15893
imp 17548 17549
= 15460 17
imp 17551 89
all 17552
imp 17553 89
= 15460 5
imp 17555 89
all 17556
imp 17557 89
imp 108 17558
imp 17554 17559
all 17560
spec 125 894 3567
spec 17561 1511 17562
spec 17550 2796 17563
spec 102 894 3567
mp 17544 17564 17565
mp 15309 17566 3567
mp 17540 3567 17567
spec 17536 527 17568
spec 17507 379 17569
spec 17477 127 17570
mp 15304 17571 3567
mp 16138 17572 3567
mp 16909 17573 3567
subst 7010 127 3712 17574 7012
+ 3458 16707
= 17576 1
+ 5112 4203
+ 64 17578
+ 15108 15917
= 16703 1
+ 5112 527
+ 64 379
+ 17582 17583
+ 5099 534
+ 4790 527
+ 17585 17586
= 17587 1
+ 64 4203
+ 5112 17589
+ 4790 1
+ 5099 17591
+ 5099 1
+ 4790 17593
= 17592 17594
* 17 127
+ 17596 8
+ 17596 1
+ 5 17598
= 17597 17599
all 17600
spec 34 5112 3567
spec 17601 64 17602
spec 17595 4203 17603
+ 527 17583
+ 5112 17605
+ 534 17586
+ 5099 17607
= 17608 17593
= 17607 1
+ 64 3712
+ 4790 3458
= 17612 17591
spec 7115 379 7116
refl 17611
law 17615
subst 17613 3712 4203 17614 17616
+ 534 17591
+ 4790 4382
= 17618 17619
+ 705 8
+ 5 4515
= 17621 17622
all 17623
spec 34 527 3567
spec 17624 64 17625
spec 17620 379 17626
subst 17610 17611 17589 17617 17627
refl 17606
law 17629
subst 17609 17605 17589 17628 17630
+ 17585 1
+ 5099 4382
= 17632 17633
+ 17596 5
+ 17635 1
= 17636 17597
all 17637
spec 23 5112 3567
spec 17638 527 17639
spec 17634 17583 17640
subst 17588 17606 17590 17631 17641
subst 17588 17590 17579 17604 17642
+ 17582 15917
+ 17585 15919
= 17645 17632
= 15919 1
+ 379 64
spec 4779 64 4780
= 15919 1104
refl 15917
law 17651
subst 17650 59 64 5115 17652
subst 17647 17648 17583 17649 17653
refl 17644
law 17655
subst 17646 15917 17583 17654 17656
+ 1 15919
= 16703 17658
= 15110 1
+ 527 5112
spec 7115 5112 7116
= 15110 4382
* 1 112
= 253 17664
spec 66 17 3567
spec 17665 1 17666
refl 15108
law 17668
subst 17663 70 5112 17667 17669
subst 17660 17661 17582 17662 17670
refl 17580
law 17672
subst 17659 15108 17582 17671 17673
subst 17581 17644 17584 17657 17674
subst 17581 17584 17579 17643 17675
subst 16704 17580 17579 17676 17673
+ 64 5112
+ 4203 17678
+ 4790 5099
+ 3344 17680
= 17681 1
+ 64 17582
+ 379 17683
+ 4790 17585
+ 527 17685
= 17686 1
+ 379 17582
+ 64 17688
+ 527 17585
+ 4790 17690
= 17691 17591
+ 527 17593
+ 5099 1104
= 17693 17694
spec 7107 5112 7108
spec 17695 527 17696
refl 17689
law 17698
subst 17692 17688 17578 17697 17699
+ 527 17591
+ 4790 1104
= 17701 17702
spec 7107 64 7108
spec 17703 17582 17704
subst 17687 17689 17579 17700 17705
+ 527 17678
+ 379 17707
+ 534 17680
+ 527 17709
= 17710 1104
= 17709 1
+ 64 17661
+ 534 5099
+ 4790 17714
= 17715 17591
refl 17713
law 17717
subst 17716 17661 17582 17662 17718
spec 17620 5112 17626
subst 17712 17713 17683 17719 17720
refl 17708
law 17722
subst 17711 17707 17683 17721 17723
spec 7123 17678 7129
subst 17682 17708 17684 17724 17725
subst 17682 17684 17579 17706 17726
+ 4203 76
+ 3344 16707
= 17729 7121
= 16707 1
+ 5 17
* 17732 1
+ 17 112
* 17734 5
= 17735 1
+ 59 70
+ 69 148
= 17738 1
+ 64 70
+ 4790 148
= 17741 17591
refl 17740
law 17743
subst 17742 70 5112 17667 17744
+ 1 148
= 17738 17746
refl 17737
law 17748
subst 17747 59 64 5115 17749
subst 17739 17740 17678 17745 17750
* 17734 1
+ 70 253
= 17752 17753
* 135 1
+ 253 59
= 17755 17756
all 17757
spec 80 5 3567
spec 17758 17 17759
spec 17754 1 17760
subst 17736 17737 17678 17751 17761
= 16707 64
= 113 13546
spec 15 17 3567
spec 17764 5 17765
refl 76
law 17767
subst 17763 18 17732 17766 17768
subst 17731 17733 17678 17762 17769
refl 17728
law 17771
subst 17730 76 17678 17770 17772
= 17576 17460
+ 3712 76
refl 17775
law 17776
subst 17774 3712 4203 17614 17777
subst 17577 17728 17679 17773 17778
subst 17577 17679 17579 17727 17779
subst 17577 17579 17580 17677 17780
subst 17461 3712 127 17575 17781
subst 16704 16705 534 17459 17782
subst 15916 15917 705 16702 17783
subst 15107 15108 794 15914 17784
mp 15105 3567 17785
intro 17786
gen 17787
mp 15103 15104 17788
intro 17789
dne 17790
mp 9994 3567 17791
intro 17792
gen 17793
mp 15065 15101 17794
intro 17795
dne 17796
mp 9993 3567 17797
intro 17798
gen 17799
mp 14968 15004 17800
intro 17801
dne 17802
mp 9957 3567 17803
intro 17804
gen 17805
mp 14916 14932 17806
intro 17807
dne 17808
mp 9956 3567 17809
intro 17810
gen 17811
mp 14881 14913 17812
intro 17813
dne 17814
mp 9923 3567 17815
intro 17816
gen 17817
mp 14832 14864 17818
intro 17819
dne 17820
mp 9922 3567 17821
intro 17822
gen 17823
mp 14783 14815 17824
intro 17825
dne 17826
intro 17827
intro 17828
intro 17829
gen 17830
gen 17831
gen 17832
intro 17833
intro 17834
gen 17835
mp 13394 14769 17836
mp 13171 13335 17837
intro 17838
intro 17839
intro 17840
intro 17841
intro 17842
intro 17843
intro 17844
intro 17845
intro 17846
gen 17847
gen 17848
gen 17849
gen 17850
gen 17851
gen 17852
gen 17853
gen 17854
gen 17855
gen 17856
gen 17857
gen 17858
mp 2947 13114 17859
intro 17860
= 7 168
imp 17862 89
all 17863
imp 17864 89
imp 3244 2466
all 17866
all 17867
all 17868
all 17869
all 17870
imp 17871 1357
imp 17872 89
imp 17873 89
imp 2359 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
imp 17865 17885
imp 2487 17886
all 17887
= 2 6
imp 17889 89
all 17890
imp 17891 89
= 902 0
imp 17893 89
all 17894
imp 17895 89
imp 6305 5345
imp 2378 17897
imp 3245 17898
imp 17896 17899
all 17900
all 17901
all 17902
all 17903
all 17904
imp 17905 1330
imp 17906 89
imp 17907 89
imp 2359 17908
imp 17909 89
imp 17910 89
all 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
imp 17892 17919
ind 2487
= 4375 127
imp 17922 89
all 17923
imp 17924 89
imp 17925 191
= 128 794
imp 17927 89
all 17928
imp 17929 89
= 1467 1156
imp 4422 2212
imp 17932 89
imp 17933 89
imp 17931 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
imp 17930 17948
imp 17949 89
imp 17926 17950
imp 17951 89
imp 17952 2462
imp 3311 17953
imp 2378 17954
imp 8122 17955
imp 17896 17956
all 17957
all 17958
all 17959
all 17960
all 17961
imp 2359 89
imp 17962 17963
imp 17964 89
imp 17965 89
imp 2359 17966
imp 17967 89
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
spec 17917 0 3567
= 0 2352
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
imp 2351 17980
imp 17981 89
= 892 527
= 0 2371
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
imp 2369 17988
imp 17989 89
= 4375 379
imp 17991 89
all 17992
imp 17993 89
imp 17994 1461
= 2083 794
imp 17996 89
all 17997
imp 17998 89
= 2088 1156
imp 4422 2140
imp 18001 89
imp 18002 89
imp 18000 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
imp 17999 18017
imp 18018 89
imp 17995 18019
imp 18020 89
= 4254 127
imp 18022 89
all 18023
imp 18024 89
imp 18025 191
= 128 705
imp 18027 89
all 18028
imp 18029 89
= 1467 1035
imp 4298 2212
imp 18032 89
imp 18033 89
imp 18031 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18030 18048
imp 18049 89
imp 18026 18050
imp 18051 89
= 0 2455
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
imp 2453 18057
imp 18058 89
imp 18052 18059
imp 18021 18060
imp 17990 18061
imp 17983 18062
imp 17896 18063
all 18064
all 18065
all 18066
all 18067
all 18068
imp 17982 89
imp 18069 18070
imp 18071 89
imp 18072 89
imp 17982 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
spec 17972 0 3567
* 51 0
s 18080
= 231 18081
imp 18082 89
all 18083
imp 18084 89
* 1 18081
+ 18086 0
= 0 18087
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
imp 18085 18092
imp 18093 89
* 578 0
s 18095
= 680 18096
imp 18097 89
all 18098
imp 18099 89
* 1 18096
+ 18101 112
= 0 18102
imp 18103 89
all 18104
imp 18105 89
imp 18106 89
imp 18100 18107
imp 18108 89
= 4254 379
imp 18110 89
all 18111
imp 18112 89
imp 18113 1461
= 2083 705
imp 18115 89
all 18116
imp 18117 89
= 2088 1035
imp 4298 2140
imp 18120 89
imp 18121 89
imp 18119 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 18118 18136
imp 18137 89
imp 18114 18138
imp 18139 89
= 1097 127
imp 18141 89
all 18142
imp 18143 89
imp 18144 191
= 128 534
imp 18146 89
all 18147
imp 18148 89
= 1467 894
imp 1147 2212
imp 18151 89
imp 18152 89
imp 18150 18153
imp 18154 89
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 18149 18167
imp 18168 89
imp 18145 18169
imp 18170 89
* 1643 0
s 18172
= 2236 18173
imp 18174 89
all 18175
imp 18176 89
* 1 18173
+ 18178 2234
= 0 18179
imp 18180 89
all 18181
imp 18182 89
imp 18183 89
imp 18177 18184
imp 18185 89
imp 18171 18186
imp 18140 18187
imp 18109 18188
imp 893 18189
imp 17896 18190
all 18191
all 18192
all 18193
all 18194
all 18195
imp 18094 89
imp 18196 18197
imp 18198 89
imp 18199 89
imp 18094 18200
imp 18201 89
spec 18076 0 3567
+ 51 0
= 18204 18081
spec 18083 0 3567
= 18204 1
= 1 18081
= 18081 193
mul0 51
law 18210
refl 18081
law 18212
subst 18209 18080 0 18211 18213
subst 18208 18081 51 18214 18213
add0 51
law 18216
subst 18207 51 18081 18215 18217
mp 18205 18206 18218
intro 18219
mp 18085 3567 18220
* 0 18081
+ 18222 0
= 0 18223
spec 18089 0 3567
= 1 18223
= 18223 1
+ 1 0
= 18223 18228
= 18222 1
* 0 51
spec 49 51 3567
= 18222 48
refl 18222
law 18234
subst 18233 18081 51 18214 18235
subst 18230 18231 0 18232 18236
refl 18223
law 18238
subst 18229 18222 0 18237 18239
subst 18227 9263 0 9748 18240
subst 18226 18223 0 18241 18239
mp 18224 18225 18242
intro 18243
mp 18091 18221 18244
intro 18245
mp 18094 3567 18246
= 902 379
imp 18248 89
all 18249
imp 18250 89
spec 181 127 3567
= 2 379
imp 18253 89
all 18254
imp 18255 89
= 2262 5
imp 18257 89
all 18258
imp 18259 89
imp 97 18260
imp 9204 18261
= 1097 5
imp 18263 89
all 18264
imp 18265 89
imp 108 18266
imp 5611 18267
all 18268
spec 125 576 3567
spec 18269 0 18270
spec 18262 127 18271
mp 17896 18272 3567
spec 97 127 3567
mp 18256 18273 18274
mp 18251 18252 18275
intro 18276
dne 18277
intro 18278
intro 18279
intro 18280
intro 18281
intro 18282
gen 18283
gen 18284
gen 18285
gen 18286
gen 18287
mp 18196 3567 18288
mp 18094 18289 18246
intro 18290
mp 18199 18247 18291
intro 18292
mp 18202 18203 18293
intro 18294
mp 18078 18079 18295
intro 18296
mp 17974 17975 18297
intro 18298
intro 18299
mp 17920 17921 18300
= 25 168
imp 18302 89
all 18303
imp 18304 89
imp 186 108
imp 18305 18306
spec 125 1 3567
spec 124 193 18308
spec 18307 6 18309
spec 102 1 3567
mp 102 18310 18311
mp 17865 18312 3567
mp 2347 3567 18313
imp 2061 3055
all 18315
all 18316
all 18317
all 18318
all 18319
= 680 7267
imp 18321 89
all 18322
imp 18323 89
+ 7272 112
= 17 18325
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
imp 18324 18330
imp 18331 89
imp 18332 89
imp 18320 18333
imp 18334 89
imp 18335 89
imp 2359 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 6544 6462
imp 2378 18348
imp 5900 18349
imp 2951 18350
all 18351
all 18352
all 18353
all 18354
all 18355
imp 18356 8784
imp 18357 89
imp 18358 89
imp 2359 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 5999 9925
imp 5899 18371
all 18372
all 18373
all 18374
all 18375
all 18376
= 680 7427
imp 18378 89
all 18379
imp 18380 89
+ 7432 112
= 17 18382
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
imp 18381 18387
imp 18388 89
imp 18389 89
imp 18377 18390
imp 18391 89
imp 18392 89
imp 2359 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
all 18402
imp 18403 89
= 902 6
imp 18405 89
all 18406
imp 18407 89
= 2083 5
imp 18409 89
all 18410
imp 18411 89
imp 18408 18412
spec 267 112 3567
spec 18413 127 18414
mp 582 18415 3567
imp 6836 6545
imp 2378 18417
imp 6141 18418
imp 5998 18419
all 18420
all 18421
all 18422
all 18423
all 18424
= 680 7641
imp 18426 89
all 18427
imp 18428 89
+ 7646 112
= 17 18430
imp 18431 89
all 18432
imp 18433 89
imp 18434 89
imp 18429 18435
imp 18436 89
imp 18437 89
imp 18425 18438
imp 18439 89
imp 18440 89
imp 2359 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
= 4375 527
imp 18453 89
all 18454
imp 18455 89
imp 18456 191
= 1104 794
imp 18458 89
all 18459
imp 18460 89
= 1109 1156
imp 4422 3959
imp 18463 89
imp 18464 89
imp 18462 18465
imp 18466 89
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 18461 18479
imp 18480 89
imp 18457 18481
imp 18482 89
imp 18483 89
all 18484
= 3246 17
imp 18486 89
all 18487
imp 18488 89
imp 18489 191
= 25 894
imp 18491 89
all 18492
imp 18493 89
= 1033 1119
imp 3290 1735
imp 18496 89
imp 18497 89
imp 18495 18498
imp 18499 89
imp 18500 89
all 18501
imp 18502 89
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
imp 18494 18512
imp 18513 89
imp 18490 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
spec 2041 534 3567
spec 18519 127 18520
imp 2626 6780
imp 2378 18522
imp 2542 18523
imp 6140 18524
all 18525
all 18526
all 18527
all 18528
all 18529
= 680 1923
imp 18531 89
all 18532
imp 18533 89
+ 1928 112
= 17 18535
imp 18536 89
all 18537
imp 18538 89
imp 18539 89
imp 18534 18540
imp 18541 89
imp 18542 89
imp 18530 18543
imp 18544 89
imp 18545 89
imp 2359 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
= 4375 112
imp 18558 89
all 18559
imp 18560 89
imp 18561 191
= 113 794
imp 18563 89
all 18564
imp 18565 89
= 1771 1156
imp 4422 1848
imp 18568 89
imp 18569 89
imp 18567 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 18566 18584
imp 18585 89
imp 18562 18586
imp 18587 89
imp 18588 89
all 18589
spec 18519 5 18520
imp 7975 7630
imp 2378 18592
imp 10090 18593
imp 2541 18594
all 18595
all 18596
all 18597
all 18598
all 18599
= 680 1589
imp 18601 89
all 18602
imp 18603 89
+ 1594 112
= 17 18605
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
imp 18604 18610
imp 18611 89
imp 18612 89
imp 18600 18613
imp 18614 89
imp 18615 89
imp 2359 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
* 127 112
+ 705 18628
s 18629
+ 18630 1
= 18631 1923
imp 18632 89
all 18633
imp 18634 89
+ 1928 18629
= 17 18636
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
imp 18635 18641
imp 18642 89
imp 803 340
imp 1917 18644
all 18645
all 18646
imp 18647 89
imp 18643 18648
imp 18649 89
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
all 18654
* 168 794
s 18656
= 7 18657
imp 18658 89
all 18659
imp 18660 89
* 1 18657
+ 18662 5
= 894 18663
imp 18664 89
all 18665
imp 18666 89
imp 18667 89
imp 18661 18668
imp 18669 89
imp 18670 340
imp 1583 18671
all 18672
all 18673
imp 18674 89
imp 18612 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
* 168 894
s 18684
= 7 18685
imp 18686 89
all 18687
imp 18688 89
* 1 18685
+ 18690 5
= 1035 18691
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 18689 18696
imp 18697 89
imp 18698 340
imp 698 18699
all 18700
all 18701
imp 18702 89
imp 694 18703
imp 18704 89
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
all 18709
imp 18710 89
all 18711
= 1156 707
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
imp 704 18717
imp 18718 89
imp 18719 340
imp 698 18720
all 18721
all 18722
imp 18723 89
imp 694 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
all 18732
all 18733
spec 730 127 3567
spec 18734 112 18735
spec 18712 844 18736
spec 18683 15917 18737
imp 10283 7880
imp 2378 18739
imp 10201 18740
imp 10089 18741
all 18742
all 18743
all 18744
all 18745
all 18746
= 680 1660
imp 18748 89
all 18749
imp 18750 89
+ 1665 112
= 17 18752
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
imp 18751 18757
imp 18758 89
imp 18759 89
imp 18747 18760
imp 18761 89
imp 18762 89
imp 2359 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
imp 10562 2462
imp 10531 18775
imp 2378 18776
imp 10464 18777
imp 10200 18778
all 18779
all 18780
all 18781
all 18782
all 18783
= 680 9288
imp 18785 89
all 18786
imp 18787 89
+ 9293 112
= 17 18789
imp 18790 89
all 18791
imp 18792 89
imp 18793 89
imp 18788 18794
imp 18795 89
imp 18796 89
imp 18784 18797
imp 18798 89
imp 18799 89
imp 2359 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
all 18806
imp 18807 89
imp 18808 89
all 18809
imp 18810 89
* 527 379
+ 894 18812
s 18813
+ 18814 1
= 18815 1660
imp 18816 89
all 18817
imp 18818 89
+ 1665 18813
= 17 18820
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
imp 18819 18825
imp 18826 89
imp 18827 89
imp 18747 18828
imp 18829 89
imp 18830 89
imp 2359 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
+ 534 363
spec 18809 18840 3567
= 112 2352
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
imp 2351 18846
imp 18847 89
= 705 2371
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
imp 2369 18853
imp 18854 89
= 705 2455
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
imp 2453 18860
imp 18861 89
imp 7629 18862
imp 7975 18863
imp 18855 18864
imp 10090 18865
imp 2541 18866
all 18867
all 18868
all 18869
all 18870
all 18871
* 379 127
+ 794 18873
s 18874
+ 18875 1
= 18876 1589
imp 18877 89
all 18878
imp 18879 89
+ 1594 18874
= 112 18881
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
imp 18880 18886
imp 18887 89
imp 18888 89
imp 18872 18889
imp 18890 89
imp 18891 89
imp 18848 18892
imp 18893 89
imp 18894 89
all 18895
imp 18896 89
spec 18837 5 3567
imp 18643 89
imp 18530 18899
imp 18900 89
imp 18901 89
imp 2359 18902
imp 18903 89
spec 18895 1 3567
= 231 1043
imp 18906 89
all 18907
imp 18908 89
= 231 1511
imp 18910 89
all 18911
imp 18912 89
= 7 10183
imp 18914 89
all 18915
imp 18916 89
+ 10188 5
= 705 18918
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
imp 18917 18923
imp 18924 89
= 7 5828
imp 18926 89
all 18927
imp 18928 89
+ 5833 5
= 112 18930
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
imp 18929 18935
imp 18936 89
imp 18925 18937
imp 18913 18938
spec 18646 0 3567
spec 18939 0 18940
spec 235 705 3567
mp 18909 18941 18942
mp 2521 18943 3567
mp 2359 3567 18944
= 127 1119
imp 18946 89
= 902 1148
imp 18948 89
all 18949
imp 18950 89
= 1644 2728
imp 18952 89
all 18953
imp 18954 89
= 9269 2537
imp 18956 89
all 18957
imp 18958 89
* 3062 534
s 18960
= 7 18961
imp 18962 89
all 18963
imp 18964 89
* 1 18961
+ 18966 5
= 705 18967
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
imp 18965 18972
imp 18973 89
imp 14830 18974
imp 18959 18975
+ 17 59
imp 14847 803
imp 9530 18978
all 18979
spec 18980 576 3567
spec 18976 18977 18981
= 9269 6
imp 18983 89
all 18984
imp 18985 89
imp 18260 18986
spec 175 576 3567
spec 18987 1119 18988
mp 18951 18989 3567
mp 18955 18982 18990
= 2262 1111
imp 18992 89
all 18993
imp 18994 89
= 1686 1111
* 844 1156
s 18997
= 577 18998
imp 18999 89
all 19000
imp 19001 89
* 1 18998
+ 19003 127
= 1119 19004
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
imp 19002 19009
imp 19010 89
= 7813 527
imp 19012 89
all 19013
imp 19014 89
imp 19015 3612
= 1104 2398
imp 19017 89
all 19018
imp 19019 89
= 1109 2964
imp 1184 3662
imp 19022 89
imp 19023 89
imp 7858 19024
imp 19025 89
imp 19026 89
imp 19021 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19020 19041
imp 19042 89
imp 19016 19043
imp 19044 89
imp 2562 191
imp 2605 3786
imp 19047 89
imp 19048 89
imp 2568 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 19054 89
all 19055
imp 19056 89
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
all 19061
imp 19062 89
imp 2567 19063
imp 19064 89
imp 19046 19065
imp 19066 89
+ 127 148
s 19068
+ 19069 1
= 19070 14817
imp 19071 89
all 19072
imp 19073 89
+ 14822 19068
= 1119 19075
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
imp 19074 19080
imp 19081 89
imp 19067 19082
imp 19045 19083
imp 19011 19084
imp 18996 19085
imp 18995 19086
= 1097 2627
imp 19088 89
all 19089
imp 19090 89
= 3712 2627
* 938 1119
s 19093
= 902 19094
imp 19095 89
all 19096
imp 19097 89
* 1 19094
+ 19099 379
= 1148 19100
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
imp 19098 19105
imp 19106 89
= 10217 534
imp 19108 89
all 19109
imp 19110 89
imp 19111 1461
= 4382 2173
imp 19113 89
all 19114
imp 19115 89
= 4387 2648
imp 10262 5945
imp 19118 89
imp 19119 89
imp 19117 19120
imp 19121 89
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
all 19129
imp 19130 89
imp 19131 89
all 19132
imp 19133 89
imp 19116 19134
imp 19135 89
imp 19112 19136
imp 19137 89
imp 19015 191
imp 7858 3959
imp 19140 89
imp 19141 89
imp 19021 19142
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
imp 19153 89
all 19154
imp 19155 89
imp 19020 19156
imp 19157 89
imp 19139 19158
imp 19159 89
+ 379 69
s 19161
+ 19162 1
* 5967 1119
s 19164
= 19163 19165
imp 19166 89
all 19167
imp 19168 89
* 1 19165
+ 19170 19161
= 1148 19171
imp 19172 89
all 19173
imp 19174 89
imp 19175 89
imp 19169 19176
imp 19177 89
imp 19160 19178
imp 19138 19179
imp 19107 19180
imp 19092 19181
imp 19091 19182
all 19183
= 4254 2181
imp 19185 89
all 19186
imp 19187 89
= 3458 2181
* 903 1148
s 19190
= 680 19191
imp 19192 89
all 19193
imp 19194 89
* 1 19191
+ 19196 112
= 1111 19197
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
imp 19195 19202
imp 19203 89
= 10465 705
imp 19205 89
all 19206
imp 19207 89
imp 19208 1461
= 4515 2390
imp 19210 89
all 19211
imp 19212 89
= 4520 2577
imp 10510 6093
imp 19215 89
imp 19216 89
imp 19214 19217
imp 19218 89
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
imp 19213 19231
imp 19232 89
imp 19209 19233
imp 19234 89
imp 19111 191
imp 10262 15659
imp 19237 89
imp 19238 89
imp 19117 19239
imp 19240 89
imp 19241 89
all 19242
imp 19243 89
imp 19244 89
all 19245
imp 19246 89
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
all 19251
imp 19252 89
imp 19116 19253
imp 19254 89
imp 19236 19255
imp 19256 89
* 6115 1148
s 19258
= 2236 19259
imp 19260 89
all 19261
imp 19262 89
* 1 19259
+ 19264 2234
= 1111 19265
imp 19266 89
all 19267
imp 19268 89
imp 19269 89
imp 19263 19270
imp 19271 89
imp 19257 19272
imp 19235 19273
imp 19204 19274
imp 19189 19275
imp 19188 19276
all 19277
all 19278
= 4375 2398
imp 19280 89
all 19281
imp 19282 89
* 1043 1111
s 19284
= 680 19285
imp 19286 89
all 19287
imp 19288 89
* 1 19285
+ 19290 112
= 2627 19291
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
imp 19289 19296
imp 19297 89
imp 14936 1461
imp 10810 6221
imp 19300 89
imp 19301 89
imp 14942 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 14941 19316
imp 19317 89
imp 19299 19318
imp 19319 89
* 1921 1111
s 19321
= 2236 19322
imp 19323 89
all 19324
imp 19325 89
* 1 19322
+ 19327 2234
= 2627 19328
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
imp 19326 19333
imp 19334 89
imp 10862 19335
imp 19320 19336
imp 19298 19337
imp 6580 19338
imp 19283 19339
all 19340
all 19341
all 19342
= 902 2173
imp 19344 89
all 19345
imp 19346 89
imp 11185 11517
imp 11154 19348
imp 11404 19349
imp 11072 19350
imp 19347 19351
all 19352
all 19353
all 19354
all 19355
spec 19356 127 3567
spec 19343 112 19357
spec 19279 17 19358
spec 19184 5 19359
spec 19087 1 19360
mp 18951 19361 3567
mp 2542 19362 3567
all 18980
imp 14798 18670
imp 9665 19365
all 19366
all 19367
= 2262 2537
imp 19369 89
all 19370
imp 19371 89
* 844 534
s 19373
= 7 19374
imp 19375 89
all 19376
imp 19377 89
* 1 19374
+ 19379 5
= 705 19380
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
imp 19378 19385
imp 19386 89
= 7 18998
imp 19388 89
all 19389
imp 19390 89
+ 19003 5
= 1119 19392
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
imp 19391 19397
imp 19398 89
imp 19387 19399
imp 19372 19400
imp 19368 19401
* 168 1111
s 19403
= 7 19404
imp 19405 89
all 19406
imp 19407 89
* 1 19404
+ 19409 5
= 2627 19410
imp 19411 89
all 19412
imp 19413 89
imp 19414 89
imp 19408 19415
imp 19416 89
imp 19417 18698
imp 5164 19418
all 19419
all 19420
imp 803 14847
imp 9530 19422
imp 19421 19423
all 19424
* 168 2627
s 19426
= 7 19427
imp 19428 89
all 19429
imp 19430 89
* 1 19427
+ 19432 5
= 2181 19433
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
imp 19431 19438
imp 19439 89
* 168 1035
s 19441
= 7 19442
imp 19443 89
all 19444
imp 19445 89
* 1 19442
+ 19447 5
= 1156 19448
imp 19449 89
all 19450
imp 19451 89
imp 19452 89
imp 19446 19453
imp 19454 89
imp 19440 19455
imp 526 19456
all 19457
all 19458
imp 18670 14798
imp 811 19460
imp 19459 19461
all 19462
all 19463
* 168 2181
s 19465
= 7 19466
imp 19467 89
all 19468
imp 19469 89
* 1 19466
+ 19471 5
= 2398 19472
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
imp 19470 19477
imp 19478 89
= 1119 536
imp 19480 89
all 19481
imp 19482 89
imp 19483 89
imp 533 19484
imp 19485 89
imp 19479 19486
imp 526 19487
all 19488
all 19489
= 1035 658
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
imp 656 19495
imp 19496 89
imp 19497 19417
imp 811 19498
imp 19490 19499
all 19500
all 19501
all 19502
* 168 2398
s 19504
= 7 19505
imp 19506 89
all 19507
imp 19508 89
* 1 19505
+ 19510 5
= 2173 19511
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
imp 19509 19516
imp 19517 89
imp 19518 543
imp 526 19519
all 19520
all 19521
imp 818 19440
imp 811 19523
imp 19522 19524
all 19525
all 19526
all 19527
all 19528
= 2390 796
imp 19530 89
all 19531
imp 19532 89
imp 19533 89
imp 793 19534
imp 19535 89
imp 19536 543
imp 526 19537
all 19538
all 19539
= 2398 536
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
imp 533 19545
imp 19546 89
imp 818 19547
imp 811 19548
imp 19540 19549
all 19550
all 19551
all 19552
all 19553
all 19554
spec 827 1035 3567
spec 19555 894 19556
spec 19529 527 19557
spec 19503 379 19558
spec 19464 1120 19559
spec 19425 127 19560
spec 19402 17 19561
mp 19364 19562 3567
mp 6140 19563 3567
mp 2378 19564 3567
mp 2744 19363 19565
mp 2626 19566 3567
mp 2697 19567 3567
mp 2759 18991 19568
intro 19569
= 379 1
imp 19571 89
imp 19572 18260
imp 5721 19573
spec 210 127 3567
spec 19574 1119 19575
= 2262 6
imp 19577 89
all 19578
imp 19579 89
imp 19580 5721
spec 267 127 3567
spec 19581 1119 19582
mp 6140 19583 3567
mp 6522 19576 19584
mp 18947 19585 3567
mp 18951 19570 19586
mp 2462 3567 19587
intro 19588
+ 127 363
s 19590
+ 19591 1
* 6779 534
s 19593
= 19592 19594
imp 19595 89
all 19596
imp 19597 89
* 1 19594
+ 19599 19590
= 705 19600
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
imp 19598 19605
imp 19606 89
subst 7010 127 1119 3567 7012
+ 5 363
s 19609
+ 19610 1
* 2723 534
s 19612
= 19611 19613
imp 19614 89
all 19615
imp 19616 89
* 1 19613
+ 19618 19609
= 705 19619
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
imp 19617 19624
imp 19625 89
* 2728 527
s 19627
= 680 19628
imp 19629 89
all 19630
imp 19631 89
* 1 19628
+ 19633 112
= 534 19634
imp 19635 89
all 19636
imp 19637 89
imp 19638 89
imp 19632 19639
imp 19640 89
= 2953 19628
imp 19642 89
all 19643
imp 19644 89
+ 19633 1119
= 534 19646
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
imp 19645 19651
imp 19652 89
* 2537 534
s 19654
= 6007 19655
imp 19656 89
all 19657
imp 19658 89
* 1 19655
+ 19660 1148
= 705 19661
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
imp 19659 19666
imp 19667 89
= 7 19655
imp 19669 89
all 19670
imp 19671 89
+ 19660 5
= 705 19673
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
imp 19672 19678
imp 19679 89
= 1119 1
imp 19680 19681
imp 19668 19682
* 2628 705
s 19684
= 169 19685
imp 19686 89
all 19687
imp 19688 89
* 1 19685
+ 19690 17
= 794 19691
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
imp 19689 19696
imp 19697 89
= 7 19685
imp 19699 89
all 19700
imp 19701 89
+ 19690 5
= 794 19703
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
imp 19702 19708
imp 19709 89
imp 19710 104
imp 19698 19711
all 19712
* 298 794
s 19714
= 169 19715
imp 19716 89
all 19717
imp 19718 89
* 1 19715
+ 19720 17
= 894 19721
imp 19722 89
all 19723
imp 19724 89
imp 19725 89
imp 19719 19726
imp 19727 89
= 7 19715
imp 19729 89
all 19730
imp 19731 89
+ 19720 5
= 894 19733
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
imp 19732 19738
imp 19739 89
imp 19740 104
imp 19728 19741
all 19742
all 19743
= 1035 477
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
imp 475 19749
imp 19750 89
= 1035 632
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
imp 631 19756
imp 19757 89
imp 19758 104
imp 19751 19759
all 19760
all 19761
all 19762
spec 645 527 3567
spec 19763 379 19764
spec 19744 1119 19765
spec 19713 1156 19766
spec 19683 17 19767
* 2728 1035
s 19769
= 2953 19770
imp 19771 89
all 19772
imp 19773 89
* 1 19770
+ 19775 1119
= 1156 19776
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
imp 19774 19781
imp 19782 89
= 6007 2728
imp 19784 89
all 19785
imp 19786 89
= 6142 2537
imp 19788 89
all 19789
imp 19790 89
* 2537 1156
s 19792
= 7 19793
imp 19794 89
all 19795
imp 19796 89
* 1 19793
+ 19798 5
= 1119 19799
imp 19800 89
all 19801
imp 19802 89
imp 19803 89
imp 19797 19804
imp 19805 89
imp 19806 19680
imp 19791 19807
spec 18980 1119 3567
spec 19808 1156 19809
spec 92 1120 3567
mp 19787 19810 19811
mp 19783 19812 3567
mp 19653 19768 19813
* 6 534
s 19815
= 577 19816
imp 19817 89
all 19818
imp 19819 89
* 1 19816
+ 19821 127
= 705 19822
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
imp 19820 19827
imp 19828 89
subst 19829 127 1119 3567 3567
mp 19641 19814 19830
+ 1148 4790
s 19832
+ 19833 1
= 19834 19613
imp 19835 89
all 19836
imp 19837 89
+ 19618 19832
= 705 19839
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
imp 19838 19844
imp 19845 89
= 2558 1148
imp 19847 89
all 19848
imp 19849 89
imp 19850 1461
= 14316 2181
imp 19852 89
all 19853
imp 19854 89
= 15597 2390
imp 2605 15625
imp 19857 89
imp 19858 89
imp 19856 19859
imp 19860 89
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
imp 19855 19873
imp 19874 89
imp 19851 19875
imp 19876 89
= 705 0
imp 19850 19878
* 59 1156
= 19880 17
imp 19881 89
imp 999 19882
imp 19883 89
imp 19884 89
imp 15622 19885
imp 19886 89
imp 19887 89
imp 2605 19888
imp 19889 89
imp 19890 89
imp 19856 19891
imp 19892 89
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
imp 19855 19905
imp 19906 89
imp 19879 19907
imp 19908 89
= 7813 1111
imp 19910 89
all 19911
imp 19912 89
= 794 0
imp 19913 19914
= 15728 2398
imp 19916 89
all 19917
imp 19918 89
= 15733 2964
* 59 1119
= 19921 17
imp 19922 89
imp 999 19923
imp 19924 89
imp 19925 89
imp 15758 19926
imp 19927 89
imp 19928 89
imp 7858 19929
imp 19930 89
imp 19931 89
imp 19920 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
all 19938
imp 19939 89
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
all 19944
imp 19945 89
imp 19919 19946
imp 19947 89
imp 19915 19948
imp 19949 89
imp 19913 191
imp 15758 1618
imp 19952 89
imp 19953 89
imp 7858 19954
imp 19955 89
imp 19956 89
imp 19920 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
all 19966
imp 19967 89
imp 19968 89
all 19969
imp 19970 89
imp 19919 19971
imp 19972 89
imp 19951 19973
imp 19974 89
imp 19975 15976
imp 19950 19976
= 10217 2627
imp 19978 89
all 19979
imp 19980 89
imp 19981 1461
+ 2627 1
= 19983 2173
imp 19984 89
all 19985
imp 19986 89
+ 2173 112
= 19988 2648
= 577 2651
imp 19990 89
all 19991
imp 19992 89
+ 2656 127
= 17 19994
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
imp 19993 19999
imp 20000 89
imp 20001 89
imp 2647 20002
imp 20003 89
imp 20004 89
imp 748 20005
imp 20006 89
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
all 20011
imp 20012 89
imp 20013 1544
imp 20014 89
imp 20015 89
imp 10262 20016
imp 20017 89
imp 20018 89
imp 19989 20019
imp 20020 89
imp 20021 89
all 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
all 20031
imp 20032 89
imp 19987 20033
imp 20034 89
imp 19982 20035
imp 20036 89
imp 19981 191
imp 20013 1618
imp 20039 89
imp 20040 89
imp 10262 20041
imp 20042 89
imp 20043 89
imp 19989 20044
imp 20045 89
imp 20046 89
all 20047
imp 20048 89
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 19987 20058
imp 20059 89
imp 20038 20060
imp 20061 89
imp 20062 104
imp 20037 20063
all 20064
= 10465 112
imp 20066 89
all 20067
imp 20068 89
imp 20069 1461
= 113 2390
imp 20071 89
all 20072
imp 20073 89
= 1771 2577
imp 10510 1823
imp 20076 89
imp 20077 89
imp 20075 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
imp 20083 89
all 20084
imp 20085 89
imp 20086 89
all 20087
imp 20088 89
imp 20089 89
all 20090
imp 20091 89
imp 20074 20092
imp 20093 89
imp 20070 20094
imp 20095 89
imp 20069 191
imp 10510 1848
imp 20098 89
imp 20099 89
imp 20075 20100
imp 20101 89
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
all 20112
imp 20113 89
imp 20074 20114
imp 20115 89
imp 20097 20116
imp 20117 89
imp 20118 104
imp 20096 20119
all 20120
all 20121
spec 1874 2627 3567
spec 20122 1119 20123
spec 20065 705 20124
spec 19977 5 20125
mp 19909 20126 3567
= 7813 5
imp 20128 89
all 20129
imp 20130 89
imp 20131 3612
= 8 2398
imp 20133 89
all 20134
imp 20135 89
imp 965 3662
imp 20137 89
imp 20138 89
imp 7858 20139
imp 20140 89
imp 20141 89
imp 11714 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 20136 20156
imp 20157 89
imp 20132 20158
imp 20159 89
subst 20160 127 1119 3567 3567
mp 19877 20127 20161
* 894 5
+ 1148 20163
s 20164
+ 20165 1
= 20166 19613
imp 20167 89
all 20168
imp 20169 89
+ 19618 20164
= 705 20171
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
imp 20170 20176
imp 20177 89
= 2629 894
imp 20179 89
all 20180
imp 20181 89
imp 20182 191
= 4663 2627
imp 20184 89
all 20185
imp 20186 89
= 4668 2173
imp 4693 1618
imp 20189 89
imp 20190 89
imp 2676 20191
imp 20192 89
imp 20193 89
imp 20188 20194
imp 20195 89
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
all 20200
imp 20201 89
imp 20202 89
all 20203
imp 20204 89
imp 20205 89
all 20206
imp 20207 89
imp 20187 20208
imp 20209 89
imp 20183 20210
imp 20211 89
imp 20182 4587
imp 2676 4981
imp 20214 89
imp 20215 89
imp 20188 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
all 20228
imp 20229 89
imp 20187 20230
imp 20231 89
imp 20213 20232
imp 20233 89
= 2558 1035
imp 20235 89
all 20236
imp 20237 89
imp 20238 19878
= 5016 2181
imp 20240 89
all 20241
imp 20242 89
= 5021 2390
imp 5046 19885
imp 20245 89
imp 20246 89
imp 2605 20247
imp 20248 89
imp 20249 89
imp 20244 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
imp 20261 89
all 20262
imp 20263 89
imp 20243 20264
imp 20265 89
imp 20239 20266
imp 20267 89
imp 20238 191
imp 5046 1618
imp 20270 89
imp 20271 89
imp 2605 20272
imp 20273 89
imp 20274 89
imp 20244 20275
imp 20276 89
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
all 20281
imp 20282 89
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
all 20287
imp 20288 89
imp 20243 20289
imp 20290 89
imp 20269 20291
imp 20292 89
imp 20293 16765
imp 20268 20294
= 7813 1156
imp 20296 89
all 20297
imp 20298 89
imp 20299 1461
= 15336 2398
imp 20301 89
all 20302
imp 20303 89
= 15341 2964
imp 15366 1544
imp 20306 89
imp 20307 89
imp 7858 20308
imp 20309 89
imp 20310 89
imp 20305 20311
imp 20312 89
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
imp 20304 20325
imp 20326 89
imp 20300 20327
imp 20328 89
imp 20299 191
imp 15366 1618
imp 20331 89
imp 20332 89
imp 7858 20333
imp 20334 89
imp 20335 89
imp 20305 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
all 20348
imp 20349 89
imp 20304 20350
imp 20351 89
imp 20330 20352
imp 20353 89
imp 20354 104
imp 20329 20355
all 20356
= 10217 112
imp 20358 89
all 20359
imp 20360 89
imp 20361 1461
= 113 2173
imp 20363 89
all 20364
imp 20365 89
= 1771 2648
imp 10262 1823
imp 20368 89
imp 20369 89
imp 20367 20370
imp 20371 89
imp 20372 89
all 20373
imp 20374 89
imp 20375 89
all 20376
imp 20377 89
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 20366 20384
imp 20385 89
imp 20362 20386
imp 20387 89
imp 20361 191
imp 10262 1848
imp 20390 89
imp 20391 89
imp 20367 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
all 20404
imp 20405 89
imp 20366 20406
imp 20407 89
imp 20389 20408
imp 20409 89
imp 20410 104
imp 20388 20411
all 20412
all 20413
spec 1874 1111 3567
spec 20414 794 20415
spec 20357 534 20416
spec 20295 1 20417
mp 20234 20418 3567
= 2558 5
imp 20420 89
all 20421
imp 20422 89
imp 20423 1461
= 8 2181
imp 20425 89
all 20426
imp 20427 89
imp 2605 8964
imp 20429 89
imp 20430 89
imp 11389 20431
imp 20432 89
imp 20433 89
all 20434
imp 20435 89
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 20428 20445
imp 20446 89
imp 20424 20447
imp 20448 89
+ 1119 794
= 20450 4668
+ 1 894
= 20452 16667
= 894 127
imp 20453 20454
= 16607 13
= 1035 5
imp 20456 20457
all 20458
spec 46 794 3567
spec 20459 112 20460
spec 20455 1119 20461
+ 1148 894
= 20463 1
+ 1148 127
= 1 20465
= 16667 1111
subst 20467 127 1119 3567 3567
refl 4668
law 20469
subst 20466 4668 1148 20468 20470
subst 20464 1148 4668 20471 3567
mp 20451 20462 20472
subst 15109 794 112 20473 15913
subst 20449 112 794 20474 3567
mp 20212 20419 20475
subst 20178 534 1 20476 3567
subst 19846 705 5 20162 20477
subst 19626 1156 17 19831 20478
subst 19607 1119 127 19608 20479
mp 2462 3567 20480
intro 20481
mp 18947 19589 20482
intro 20483
dne 20484
intro 20485
intro 20486
intro 20487
intro 20488
intro 20489
gen 20490
gen 20491
gen 20492
gen 20493
gen 20494
mp 18530 3567 20495
mp 18643 20496 3567
intro 20497
mp 18901 18945 20498
intro 20499
mp 18904 18905 20500
intro 20501
mp 18897 18898 20502
intro 20503
mp 18839 18841 20504
intro 20505
intro 20506
mp 18647 3567 3567
intro 20508
intro 20509
mp 18649 3567 20510
intro 20511
dne 20512
mp 18647 20507 20513
intro 20514
mp 18643 3567 3567
intro 20516
intro 20517
mp 18649 3567 20518
intro 20519
dne 20520
mp 18643 20515 20521
intro 20522
mp 18650 20523 3567
mp 18811 3567 20524
intro 20525
gen 20526
mp 18652 3567 20527
intro 20528
dne 20529
mp 18774 3567 20530
intro 20531
gen 20532
mp 18655 18738 20533
intro 20534
dne 20535
mp 18627 3567 20536
intro 20537
gen 20538
mp 18590 18591 20539
intro 20540
dne 20541
mp 18557 3567 20542
intro 20543
gen 20544
mp 18485 18521 20545
intro 20546
dne 20547
mp 18452 3567 20548
intro 20549
gen 20550
mp 1465 18416 20551
intro 20552
dne 20553
intro 20554
mp 694 3567 3567
intro 20556
intro 20557
mp 2473 3567 20558
intro 20559
dne 20560
mp 694 20555 20561
intro 20562
mp 2472 3567 3567
intro 20564
intro 20565
mp 2473 3567 20566
intro 20567
dne 20568
mp 2472 20563 20569
intro 20570
mp 2474 3567 3567
intro 20572
intro 20573
mp 2476 3567 20574
intro 20575
dne 20576
mp 2474 20571 20577
intro 20578
mp 2476 3567 6361
intro 20580
dne 20581
mp 2359 20579 20582
intro 20583
mp 2477 20584 3567
mp 18404 3567 20585
intro 20586
gen 20587
mp 2479 3567 20588
intro 20589
dne 20590
mp 18370 3567 20591
intro 20592
gen 20593
mp 2482 3567 20594
intro 20595
dne 20596
mp 18347 3567 20597
intro 20598
gen 20599
mp 2485 18314 20600
intro 20601
dne 20602
intro 20603
intro 20604
gen 20605
mp 17888 18301 20606
gen 20607
gen 20608
gen 20609
mp 2491 17861 20610
intro 20611
= 8 527
imp 20613 89
all 20614
imp 20615 89
* 756 379
s 20617
= 7 20618
imp 20619 89
all 20620
imp 20621 89
* 1 20618
+ 20623 5
= 527 20624
imp 20625 89
all 20626
imp 20627 89
imp 20628 89
imp 20622 20629
imp 20630 89
imp 20631 9092
all 20632
imp 20616 20633
all 20634
* 3062 127
s 20636
= 7 20637
imp 20638 89
all 20639
imp 20640 89
* 1 20637
+ 20642 5
= 379 20643
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
imp 20641 20648
imp 20649 89
imp 20650 8986
= 2083 379
imp 20652 89
all 20653
imp 20654 89
spec 20634 127 3567
spec 92 127 3567
mp 20655 20656 20657
spec 20651 1 20658
mp 2332 20659 3567
intro 20660
s 756
* 20662 379
s 20663
= 7 20664
imp 20665 89
all 20666
imp 20667 89
* 1 20664
+ 20669 5
= 527 20670
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
imp 20668 20675
imp 20676 89
imp 20677 9092
all 20678
imp 5716 20679
imp 20634 20680
all 20681
= 7 9614
imp 20683 89
all 20684
imp 20685 89
+ 9619 5
= 379 20687
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
imp 20686 20692
imp 20693 89
imp 20694 8986
all 20695
imp 18256 20696
ind 20634
= 680 9614
imp 20699 89
all 20700
imp 20701 89
+ 9619 112
= 379 20703
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 20702 20708
imp 20709 89
= 169 9718
imp 20711 89
all 20712
imp 20713 89
+ 9723 17
= 527 20715
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 20714 20720
imp 20721 89
= 7 9718
imp 20723 89
all 20724
imp 20725 89
+ 9723 5
= 527 20727
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
imp 20726 20732
imp 20733 89
imp 20734 104
imp 20722 20735
* 732 527
s 20737
= 169 20738
imp 20739 89
all 20740
imp 20741 89
* 1 20738
+ 20743 17
= 534 20744
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
imp 20742 20749
imp 20750 89
= 7 20738
imp 20752 89
all 20753
imp 20754 89
+ 20743 5
= 534 20756
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
imp 20755 20761
imp 20762 89
imp 20763 104
imp 20751 20764
all 20765
* 298 534
s 20767
= 169 20768
imp 20769 89
all 20770
imp 20771 89
* 1 20768
+ 20773 17
= 705 20774
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
imp 20772 20779
imp 20780 89
= 7 20768
imp 20782 89
all 20783
imp 20784 89
+ 20773 5
= 705 20786
imp 20787 89
all 20788
imp 20789 89
imp 20790 89
imp 20785 20791
imp 20792 89
imp 20793 104
imp 20781 20794
all 20795
all 20796
= 794 477
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
imp 475 20802
imp 20803 89
= 794 632
imp 20805 89
all 20806
imp 20807 89
imp 20808 89
imp 631 20809
imp 20810 89
imp 20811 104
imp 20804 20812
all 20813
all 20814
all 20815
spec 645 127 3567
spec 20816 112 20817
spec 20797 51 20818
spec 20766 1 20819
spec 20736 17 20820
mp 20694 20821 3567
+ 0 5827
+ 0 2043
= 20824 1
+ 0 17
spec 3 17 3567
= 20824 2
spec 56 17 3567
refl 20823
law 20830
subst 20828 5827 17 20829 20831
subst 20825 20826 17 20827 20832
imp 1101 3612
imp 1147 19024
imp 20835 89
imp 20836 89
imp 1110 20837
imp 20838 89
imp 20839 89
all 20840
imp 20841 89
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
imp 1108 20851
imp 20852 89
imp 20834 20853
imp 20854 89
= 231 0
imp 20856 89
all 20857
imp 20858 89
imp 20859 1231
= 2 0
imp 20861 89
all 20862
imp 20863 89
imp 2113 1291
imp 20865 89
imp 20866 89
imp 9635 20867
imp 20868 89
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
all 20873
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
imp 20878 89
all 20879
imp 20880 89
imp 20864 20881
imp 20882 89
imp 20860 20883
imp 20884 89
= 5513 379
= 231 844
imp 20887 89
all 20888
imp 20889 89
= 231 938
imp 20891 89
all 20892
imp 20893 89
= 5377 527
imp 4823 191
imp 4298 15659
imp 20897 89
imp 20898 89
imp 4829 20899
imp 20900 89
imp 20901 89
all 20902
imp 20903 89
imp 20904 89
all 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
imp 4828 20913
imp 20914 89
imp 20896 20915
imp 20916 89
= 9368 9718
imp 20918 89
all 20919
imp 20920 89
+ 9723 9366
= 527 20922
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
imp 20921 20927
imp 20928 89
imp 20917 20929
imp 20885 20930
imp 10085 20931
imp 20895 20932
imp 20894 20933
= 231 903
imp 20935 89
all 20936
imp 20937 89
= 5453 534
imp 20859 1461
imp 2113 9002
imp 20941 89
imp 20942 89
imp 9635 20943
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
all 20955
imp 20956 89
imp 20864 20957
imp 20958 89
imp 20940 20959
imp 20960 89
imp 4889 191
imp 4545 1618
imp 20963 89
imp 20964 89
imp 4422 20965
imp 20966 89
imp 20967 89
imp 4895 20968
imp 20969 89
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
imp 4894 20982
imp 20983 89
imp 20962 20984
imp 20985 89
= 9485 20738
imp 20987 89
all 20988
imp 20989 89
+ 20743 9483
= 534 20991
imp 20992 89
all 20993
imp 20994 89
imp 20995 89
imp 20990 20996
imp 20997 89
imp 20986 20998
imp 20961 20999
imp 2521 21000
imp 20939 21001
imp 20938 21002
all 21003
= 5525 705
= 680 10183
imp 21006 89
all 21007
imp 21008 89
+ 10188 112
= 705 21010
imp 21011 89
all 21012
imp 21013 89
imp 21014 89
imp 21009 21015
imp 21016 89
imp 4930 191
imp 3290 14945
imp 21019 89
imp 21020 89
imp 4936 21021
imp 21022 89
imp 21023 89
all 21024
imp 21025 89
imp 21026 89
all 21027
imp 21028 89
imp 21029 89
all 21030
imp 21031 89
imp 21032 89
all 21033
imp 21034 89
imp 4935 21035
imp 21036 89
imp 21018 21037
imp 21038 89
= 2236 13427
imp 21040 89
all 21041
imp 21042 89
+ 13432 2234
= 705 21044
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
imp 21043 21049
imp 21050 89
imp 21039 21051
imp 20961 21052
imp 21017 21053
imp 21005 21054
imp 18909 21055
all 21056
all 21057
= 680 2493
imp 21059 89
all 21060
imp 21061 89
+ 2498 112
= 794 21063
imp 21064 89
all 21065
imp 21066 89
imp 21067 89
imp 21062 21068
imp 21069 89
= 2236 14363
imp 21071 89
all 21072
imp 21073 89
+ 14368 2234
= 794 21075
imp 21076 89
all 21077
imp 21078 89
imp 21079 89
imp 21074 21080
imp 21081 89
imp 2233 21082
imp 20961 21083
imp 21070 21084
imp 9210 21085
imp 18913 21086
all 21087
all 21088
all 21089
imp 3051 2869
imp 2161 21091
imp 2784 21092
imp 2952 21093
imp 2951 21094
all 21095
all 21096
all 21097
all 21098
spec 21099 0 3567
spec 21090 379 21100
spec 21058 0 21101
spec 21004 51 21102
spec 20934 17 21103
spec 235 379 3567
mp 20890 21104 21105
mp 20886 21106 5745
mp 2536 21107 3567
spec 1312 0 3567
mp 20885 21108 21109
mp 20855 21110 3567
subst 20734 20823 17 20833 21111
mp 20710 20822 21112
intro 21113
gen 21114
intro 21115
mp 20697 20698 21116
* 6752 527
s 21118
= 7 21119
imp 21120 89
all 21121
imp 21122 89
* 1 21119
+ 21124 5
= 534 21125
imp 21126 89
all 21127
imp 21128 89
imp 21129 89
imp 21123 21130
imp 21131 89
imp 21132 89
all 21133
imp 714 89
all 21135
imp 21136 89
= 794 333
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
imp 322 21142
imp 21143 89
imp 21144 89
all 21145
imp 21146 89
all 21147
spec 350 379 3567
spec 21148 127 21149
spec 21137 6 21150
= 5 127
= 680 705
imp 21153 89
all 21154
= 17 379
= 2162 17
imp 21157 89
all 21158
imp 21159 89
imp 21160 191
= 25 1035
imp 21162 89
all 21163
imp 21164 89
= 1033 1148
imp 2209 1735
imp 21167 89
imp 21168 89
imp 21166 21169
imp 21170 89
imp 21171 89
all 21172
imp 21173 89
imp 21174 89
all 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
all 21181
imp 21182 89
imp 21165 21183
imp 21184 89
imp 21161 21185
imp 21186 89
imp 21187 89
all 21188
= 2379 17
imp 21190 89
all 21191
imp 21192 89
imp 21193 191
= 25 1156
imp 21195 89
all 21196
imp 21197 89
= 1033 1111
imp 2426 1735
imp 21200 89
imp 21201 89
imp 21199 21202
imp 21203 89
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
all 21211
imp 21212 89
imp 21213 89
all 21214
imp 21215 89
imp 21198 21216
imp 21217 89
imp 21194 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
spec 2041 794 3567
spec 21223 1 21224
= 112 527
+ 17 48
* 0 5
+ 1 21228
= 21229 534
= 680 2238
imp 21231 89
all 21232
imp 21233 89
+ 2243 112
= 794 21235
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
imp 21234 21240
imp 21241 89
* 3062 794
s 21243
= 7 21244
imp 21245 89
all 21246
imp 21247 89
* 1 21244
+ 21249 5
= 894 21250
imp 21251 89
all 21252
imp 21253 89
imp 21254 89
imp 21248 21255
imp 21256 89
= 1 534
imp 21257 21258
= 902 894
imp 21260 89
all 21261
imp 21262 89
= 2083 578
imp 21264 89
all 21265
imp 21266 89
= 1104 844
imp 21268 89
all 21269
imp 21270 89
imp 18260 5721
imp 21271 21272
= 4382 17
imp 21274 89
all 21275
imp 21276 89
= 4382 5
imp 21278 89
all 21279
imp 21280 89
imp 108 21281
imp 21277 21282
all 21283
spec 125 127 3567
spec 21284 576 21285
spec 21273 794 21286
spec 102 127 3567
mp 21267 21287 21288
mp 21263 21289 3567
mp 3255 3567 21290
spec 21259 17 21291
mp 21242 21292 3567
subst 9092 17 527 21293 9758
+ 534 21228
= 21295 1
add0 527
law 21297
= 21295 4382
spec 49 1 3567
+ 527 48
refl 21301
law 21302
subst 21299 48 0 21300 21303
subst 21296 7078 527 21298 21304
subst 21230 527 17 21294 21305
+ 112 21228
s 21307
+ 21308 1
* 6717 705
s 21310
= 21309 21311
imp 21312 89
all 21313
imp 21314 89
* 1 21311
+ 21316 21307
= 794 21317
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
imp 21315 21322
imp 21323 89
= 577 21311
imp 21325 89
all 21326
imp 21327 89
+ 21316 127
= 794 21329
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
imp 21328 21334
imp 21335 89
* 3102 794
s 21337
= 902 21338
imp 21339 89
all 21340
imp 21341 89
* 1 21338
+ 21343 379
= 894 21344
imp 21345 89
all 21346
imp 21347 89
imp 21348 89
imp 21342 21349
imp 21350 89
= 7 21338
imp 21352 89
all 21353
imp 21354 89
+ 21343 5
= 894 21356
imp 21357 89
all 21358
imp 21359 89
imp 21360 89
imp 21355 21361
imp 21362 89
imp 21363 13587
imp 21351 21364
* 7466 894
s 21366
= 169 21367
imp 21368 89
all 21369
imp 21370 89
* 1 21367
+ 21372 17
= 1035 21373
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
imp 21371 21378
imp 21379 89
= 7 21367
imp 21381 89
all 21382
imp 21383 89
+ 21372 5
= 1035 21385
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
imp 21384 21390
imp 21391 89
imp 21392 104
imp 21380 21393
all 21394
spec 14460 855 14481
spec 21395 112 21396
spec 21365 21227 21397
mp 21336 21398 3567
= 231 578
imp 21400 89
all 21401
imp 21402 89
imp 21403 890
= 8471 0
imp 8496 1005
imp 21406 89
imp 21407 89
imp 2113 21408
imp 21409 89
imp 21410 89
imp 21405 21411
imp 21412 89
imp 21413 89
all 21414
imp 21415 89
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
all 21420
imp 21421 89
imp 21422 89
all 21423
imp 21424 89
imp 17896 21425
imp 21426 89
imp 21404 21427
imp 21428 89
+ 576 5
= 21430 794
= 1644 1511
imp 21432 89
all 21433
imp 21434 89
= 9269 1476
imp 21436 89
all 21437
imp 21438 89
+ 578 17
= 21440 894
= 577 21244
imp 21442 89
all 21443
imp 21444 89
+ 21249 127
= 894 21446
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
imp 21445 21451
imp 21452 89
imp 20890 890
+ 1043 112
= 21455 0
= 577 9288
imp 21457 89
all 21458
imp 21459 89
+ 9293 127
= 17 21461
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
imp 21460 21466
imp 21467 89
imp 21468 89
imp 9286 21469
imp 21470 89
imp 21471 89
imp 748 21472
imp 21473 89
imp 21474 89
all 21475
imp 21476 89
imp 21477 89
all 21478
imp 21479 89
imp 21480 1005
imp 21481 89
imp 21482 89
imp 2113 21483
imp 21484 89
imp 21485 89
imp 21456 21486
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
all 21492
imp 21493 89
imp 21494 89
all 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
imp 9204 21500
imp 21501 89
imp 21454 21502
imp 21503 89
= 2379 112
imp 21505 89
all 21506
imp 21507 89
imp 21508 191
= 113 1156
imp 21510 89
all 21511
imp 21512 89
= 1771 1111
imp 2426 1848
imp 21515 89
imp 21516 89
imp 21514 21517
imp 21518 89
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
all 21529
imp 21530 89
imp 21513 21531
imp 21532 89
imp 21509 21533
imp 21534 89
+ 127 21228
s 21536
+ 21537 1
= 21538 21338
imp 21539 89
all 21540
imp 21541 89
+ 21343 21536
= 894 21543
imp 21544 89
all 21545
imp 21546 89
imp 21547 89
imp 21542 21548
imp 21549 89
imp 21535 21550
imp 21504 21551
imp 21453 21552
imp 21441 21553
imp 21439 21554
= 9386 1157
imp 21556 89
all 21557
imp 21558 89
= 1912 1035
* 5967 894
s 21561
= 902 21562
imp 21563 89
all 21564
imp 21565 89
* 1 21562
+ 21567 379
= 1035 21568
imp 21569 89
all 21570
imp 21571 89
imp 21572 89
imp 21566 21573
imp 21574 89
imp 20894 1461
= 16139 0
= 577 9405
imp 21578 89
all 21579
imp 21580 89
+ 9410 127
= 17 21582
imp 21583 89
all 21584
imp 21585 89
imp 21586 89
imp 21581 21587
imp 21588 89
imp 21589 89
imp 9403 21590
imp 21591 89
imp 21592 89
imp 748 21593
imp 21594 89
imp 21595 89
all 21596
imp 21597 89
imp 21598 89
all 21599
imp 21600 89
imp 21601 1544
imp 21602 89
imp 21603 89
imp 2113 21604
imp 21605 89
imp 21606 89
imp 21577 21607
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
imp 21615 89
all 21616
imp 21617 89
imp 21618 89
all 21619
imp 21620 89
imp 9338 21621
imp 21622 89
imp 21576 21623
imp 21624 89
= 19163 21367
imp 21626 89
all 21627
imp 21628 89
+ 21372 19161
= 1035 21630
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
imp 21629 21635
imp 21636 89
imp 5931 21637
imp 21625 21638
imp 21575 21639
imp 21560 21640
imp 21559 21641
all 21642
= 9516 1120
imp 21644 89
all 21645
imp 21646 89
+ 938 127
= 21648 1156
* 6115 1035
s 21650
= 680 21651
imp 21652 89
all 21653
imp 21654 89
* 1 21651
+ 21656 112
= 1156 21657
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
imp 21655 21662
imp 21663 89
imp 20938 1461
+ 1476 112
= 21666 0
= 577 9535
imp 21668 89
all 21669
imp 21670 89
+ 9540 127
= 17 21672
imp 21673 89
all 21674
imp 21675 89
imp 21676 89
imp 21671 21677
imp 21678 89
imp 21679 89
imp 9533 21680
imp 21681 89
imp 21682 89
imp 748 21683
imp 21684 89
imp 21685 89
all 21686
imp 21687 89
imp 21688 89
all 21689
imp 21690 89
imp 21691 1544
imp 21692 89
imp 21693 89
imp 2113 21694
imp 21695 89
imp 21696 89
imp 21667 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
imp 21702 89
all 21703
imp 21704 89
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
all 21709
imp 21710 89
imp 9455 21711
imp 21712 89
imp 21665 21713
imp 21714 89
imp 6517 191
imp 6051 3786
imp 21717 89
imp 21718 89
imp 6523 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
all 21725
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
all 21731
imp 21732 89
imp 6522 21733
imp 21734 89
imp 21716 21735
imp 21736 89
* 7679 1035
s 21738
= 2236 21739
imp 21740 89
all 21741
imp 21742 89
* 1 21739
+ 21744 2234
= 1156 21745
imp 21746 89
all 21747
imp 21748 89
imp 21749 89
imp 21743 21750
imp 21751 89
imp 21737 21752
imp 21715 21753
imp 21664 21754
imp 21649 21755
imp 21647 21756
all 21757
all 21758
= 9651 2728
imp 21760 89
all 21761
imp 21762 89
= 8471 1119
* 1921 1156
s 21765
= 680 21766
imp 21767 89
all 21768
imp 21769 89
* 1 21766
+ 21771 112
= 1119 21772
imp 21773 89
all 21774
imp 21775 89
imp 21776 89
imp 21770 21777
imp 21778 89
imp 18909 1461
+ 1157 112
= 21781 0
= 577 9670
imp 21783 89
all 21784
imp 21785 89
+ 9675 127
= 17 21787
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
imp 21786 21792
imp 21793 89
imp 21794 89
imp 9668 21795
imp 21796 89
imp 21797 89
imp 748 21798
imp 21799 89
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
all 21804
imp 21805 89
imp 21806 1544
imp 21807 89
imp 21808 89
imp 2113 21809
imp 21810 89
imp 21811 89
imp 21782 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 21823 89
all 21824
imp 21825 89
imp 9585 21826
imp 21827 89
imp 21780 21828
imp 21829 89
s 1921
* 21831 1156
s 21832
= 2236 21833
imp 21834 89
all 21835
imp 21836 89
* 1 21833
+ 21838 2234
= 1119 21839
imp 21840 89
all 21841
imp 21842 89
imp 21843 89
imp 21837 21844
imp 21845 89
imp 6207 21846
imp 21830 21847
imp 21779 21848
imp 21764 21849
imp 21763 21850
all 21851
all 21852
all 21853
imp 2161 2713
imp 2557 21855
imp 2542 21856
imp 2541 21857
all 21858
all 21859
all 21860
all 21861
spec 21862 576 3567
spec 21854 5 21863
spec 21759 17 21864
spec 21643 0 21865
spec 21555 1 21866
spec 18987 794 18988
mp 21263 21868 3567
mp 21435 21867 21869
mp 21431 21870 3567
mp 21242 21871 3567
imp 244 890
imp 216 89
all 21874
imp 21875 89
imp 2113 1008
imp 21877 89
imp 21878 89
imp 8917 21879
imp 21880 89
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
all 21888
imp 21889 89
imp 21890 89
all 21891
imp 21892 89
imp 21876 21893
imp 21894 89
imp 21873 21895
imp 21896 89
imp 244 21897
spec 1031 0 3567
spec 21898 576 21899
spec 235 127 3567
mp 21403 21900 21901
mp 21429 21872 21902
mp 21187 21903 3567
mp 21324 21399 21904
subst 13587 21227 527 21306 21905
mp 21226 3567 21906
intro 21907
gen 21908
mp 21189 21225 21909
intro 21910
dne 21911
mp 21156 3567 21912
intro 21913
gen 21914
mp 21155 3567 21915
intro 21916
dne 21917
mp 21152 3567 21918
intro 21919
gen 21920
mp 21134 21151 21921
intro 21922
dne 21923
intro 21924
gen 21925
intro 21926
intro 21927
gen 21928
mp 20682 21117 21929
mp 20635 20661 21930
intro 21931
intro 21932
intro 21933
intro 21934
gen 21935
gen 21936
gen 21937
gen 21938
gen 21939
gen 21940
mp 2343 20612 21941
intro 21942
+ 6752 1
= 21944 17
imp 21945 89
all 21946
imp 21947 89
imp 21948 191
= 25 298
imp 21950 89
all 21951
imp 21952 89
= 1033 844
= 902 1923
imp 21955 89
all 21956
imp 21957 89
+ 1928 379
= 17 21959
imp 21960 89
all 21961
imp 21962 89
imp 21963 89
imp 21958 21964
imp 21965 89
imp 21966 89
imp 1920 21967
imp 21968 89
imp 21969 89
imp 748 21970
imp 21971 89
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
all 21976
imp 21977 89
imp 21978 1735
imp 21979 89
imp 21980 89
imp 21954 21981
imp 21982 89
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
all 21993
imp 21994 89
imp 21953 21995
imp 21996 89
imp 21949 21997
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
all 22002
imp 2041 22003
all 22004
imp 240 191
imp 8357 89
all 22007
imp 22008 89
= 1033 0
imp 2113 1735
imp 22011 89
imp 22012 89
imp 22010 22013
imp 22014 89
imp 22015 89
all 22016
imp 22017 89
imp 22018 89
all 22019
imp 22020 89
imp 22021 89
all 22022
imp 22023 89
imp 22024 89
all 22025
imp 22026 89
imp 22009 22027
imp 22028 89
imp 22006 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
all 22034
ind 2041
spec 22032 0 3567
spec 21898 1 21899
= 0 1
imp 22039 89
imp 22040 244
imp 97 22041
spec 210 0 3567
spec 22042 1 22043
spec 97 1 3567
mp 97 22044 22045
refl 0
law 22047
subst 191 0 1 3567 22048
mp 191 3567 22049
intro 22050
mp 22040 22046 22051
mp 244 22038 22052
mp 21897 22037 22053
intro 22054
mp 22034 3567 22055
intro 22056
imp 244 1231
imp 2113 1880
imp 22059 89
imp 22060 89
imp 8917 22061
imp 22062 89
imp 22063 89
all 22064
imp 22065 89
imp 22066 89
all 22067
imp 22068 89
imp 22069 89
all 22070
imp 22071 89
imp 22072 89
all 22073
imp 22074 89
imp 21876 22075
imp 22076 89
imp 22058 22077
imp 22078 89
spec 22032 51 3567
refl 1
law 22081
subst 2333 1 0 3567 22082
subst 22079 0 1 22083 21109
mp 22079 22080 22084
intro 22085
mp 22034 3567 22086
intro 22087
mp 192 22057 22088
intro 22089
dne 22090
gen 22091
mp 22035 22036 22092
spec 198 1 3567
mp 192 22094 3567
= 1973 112
imp 22096 89
all 22097
imp 22098 89
imp 22099 191
= 113 576
imp 22101 89
all 22102
imp 22103 89
= 1771 938
imp 2007 1848
imp 22106 89
imp 22107 89
imp 22105 22108
imp 22109 89
imp 22110 89
all 22111
imp 22112 89
imp 22113 89
all 22114
imp 22115 89
imp 22116 89
all 22117
imp 22118 89
imp 22119 89
all 22120
imp 22121 89
imp 22104 22122
imp 22123 89
imp 22100 22124
imp 22125 89
imp 22126 89
all 22127
imp 22128 89
imp 3440 89
all 22130
= 902 17
imp 22132 89
all 22133
imp 22134 89
imp 22135 191
= 25 379
imp 22137 89
all 22138
imp 22139 89
= 1033 705
imp 1503 1735
imp 22142 89
imp 22143 89
imp 22141 22144
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
all 22150
imp 22151 89
imp 22152 89
all 22153
imp 22154 89
imp 22155 89
all 22156
imp 22157 89
imp 22140 22158
imp 22159 89
imp 22136 22160
imp 22161 89
imp 22162 89
all 22163
imp 22164 89
spec 22165 1 3567
= 1644 127
imp 22167 89
all 22168
imp 22169 89
imp 22170 191
= 128 578
imp 22172 89
all 22173
imp 22174 89
= 1467 903
imp 1685 2212
imp 22177 89
imp 22178 89
imp 22176 22179
imp 22180 89
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
all 22185
imp 22186 89
imp 22187 89
all 22188
imp 22189 89
imp 22190 89
all 22191
imp 22192 89
imp 22175 22193
imp 22194 89
imp 22171 22195
imp 22196 89
imp 22197 89
all 22198
imp 22199 89
= 902 298
imp 22201 89
all 22202
imp 22203 89
imp 22204 191
= 680 379
imp 22206 89
all 22207
imp 22208 89
= 1912 705
imp 1503 1951
imp 22211 89
imp 22212 89
imp 22210 22213
imp 22214 89
imp 22215 89
all 22216
imp 22217 89
imp 22218 89
all 22219
imp 22220 89
imp 22221 89
all 22222
imp 22223 89
imp 22224 89
all 22225
imp 22226 89
imp 22209 22227
imp 22228 89
imp 22205 22229
imp 22230 89
imp 22231 89
all 22232
= 2262 17
imp 22234 89
all 22235
imp 22236 89
imp 22237 191
= 25 527
imp 22239 89
all 22240
imp 22241 89
= 1033 794
imp 2296 1735
imp 22244 89
imp 22245 89
imp 22243 22246
imp 22247 89
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
imp 22242 22260
imp 22261 89
imp 22238 22262
imp 22263 89
imp 22264 89
all 22265
imp 22266 89
spec 22267 6 3567
= 9269 379
imp 22269 89
all 22270
imp 22271 89
imp 22272 191
= 2083 844
imp 22274 89
all 22275
imp 22276 89
= 2088 1043
imp 9313 3786
imp 22279 89
imp 22280 89
imp 22278 22281
imp 22282 89
imp 22283 89
all 22284
imp 22285 89
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
all 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 22277 22295
imp 22296 89
imp 22273 22297
imp 22298 89
imp 22299 89
all 22300
imp 22301 89
imp 22170 216
imp 1538 1692
imp 22304 89
imp 22305 89
imp 1685 22306
imp 22307 89
imp 22308 89
imp 22176 22309
imp 22310 89
imp 22311 89
all 22312
imp 22313 89
imp 22314 89
all 22315
imp 22316 89
imp 22317 89
all 22318
imp 22319 89
imp 22320 89
all 22321
imp 22322 89
imp 22175 22323
imp 22324 89
imp 22303 22325
imp 22326 89
spec 22300 8 3567
= 9269 5
imp 22329 89
all 22330
imp 22331 89
imp 22332 16858
= 8 844
imp 22334 89
all 22335
imp 22336 89
imp 965 16870
imp 22338 89
imp 22339 89
imp 9313 22340
imp 22341 89
imp 22342 89
imp 6709 22343
imp 22344 89
imp 22345 89
all 22346
imp 22347 89
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 22354 89
all 22355
imp 22356 89
imp 22337 22357
imp 22358 89
imp 22333 22359
imp 22360 89
subst 5771 112 168 3567 6324
= 2262 576
imp 22363 89
all 22364
imp 22365 89
imp 22366 191
= 577 527
imp 22368 89
all 22369
imp 22370 89
= 1578 794
imp 2296 1621
imp 22373 89
imp 22374 89
imp 22372 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
imp 22386 89
all 22387
imp 22388 89
imp 22371 22389
imp 22390 89
imp 22367 22391
imp 22392 89
= 9269 576
imp 22394 89
all 22395
imp 22396 89
imp 22397 8357
= 577 844
imp 22399 89
all 22400
imp 22401 89
= 1578 1043
imp 9313 8368
imp 22404 89
imp 22405 89
imp 22403 22406
imp 22407 89
imp 22408 89
all 22409
imp 22410 89
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22402 22420
imp 22421 89
imp 22398 22422
imp 22423 89
imp 22393 22424
imp 4157 22425
imp 4161 1461
imp 1147 2140
imp 22428 89
imp 22429 89
imp 4168 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
imp 22438 89
all 22439
imp 22440 89
imp 22441 89
all 22442
imp 22443 89
imp 4167 22444
imp 22445 89
imp 22427 22446
imp 22447 89
= 1097 578
imp 22449 89
all 22450
imp 22451 89
imp 22452 191
= 902 534
imp 22454 89
all 22455
imp 22456 89
= 8471 894
imp 1147 8499
imp 22459 89
imp 22460 89
imp 22458 22461
imp 22462 89
imp 22463 89
all 22464
imp 22465 89
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
all 22473
imp 22474 89
imp 22457 22475
imp 22476 89
imp 22453 22477
imp 22478 89
= 9386 578
imp 22480 89
all 22481
imp 22482 89
imp 22483 216
= 902 938
imp 22485 89
all 22486
imp 22487 89
= 8471 1511
imp 9430 8572
imp 22490 89
imp 22491 89
imp 22489 22492
imp 22493 89
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
all 22498
imp 22499 89
imp 22500 89
all 22501
imp 22502 89
imp 22503 89
all 22504
imp 22505 89
imp 22488 22506
imp 22507 89
imp 22484 22508
imp 22509 89
imp 22479 22510
imp 22448 22511
all 22512
= 4254 112
imp 22514 89
all 22515
imp 22516 89
imp 22517 1461
= 113 705
imp 22519 89
all 22520
imp 22521 89
= 1771 1035
imp 4298 1823
imp 22524 89
imp 22525 89
imp 22523 22526
imp 22527 89
imp 22528 89
all 22529
imp 22530 89
imp 22531 89
all 22532
imp 22533 89
imp 22534 89
all 22535
imp 22536 89
imp 22537 89
all 22538
imp 22539 89
imp 22522 22540
imp 22541 89
imp 22518 22542
imp 22543 89
= 4254 298
imp 22545 89
all 22546
imp 22547 89
imp 22548 191
imp 21155 89
imp 4298 1951
imp 22551 89
imp 22552 89
imp 21560 22553
imp 22554 89
imp 22555 89
all 22556
imp 22557 89
imp 22558 89
all 22559
imp 22560 89
imp 22561 89
all 22562
imp 22563 89
imp 22564 89
all 22565
imp 22566 89
imp 22550 22567
imp 22568 89
imp 22549 22569
imp 22570 89
= 9516 298
imp 22572 89
all 22573
imp 22574 89
imp 22575 216
= 680 903
imp 22577 89
all 22578
imp 22579 89
= 1912 1476
imp 9560 2010
imp 22582 89
imp 22583 89
imp 22581 22584
imp 22585 89
imp 22586 89
all 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
all 22593
imp 22594 89
imp 22595 89
all 22596
imp 22597 89
imp 22580 22598
imp 22599 89
imp 22576 22600
imp 22601 89
imp 22571 22602
imp 22544 22603
all 22604
all 22605
spec 2036 127 3567
spec 22606 17 22607
spec 22513 5 22608
spec 22426 1 22609
mp 4126 22610 3567
mp 22231 22611 3567
subst 22361 168 112 22362 22612
mp 22327 22328 22613
intro 22614
mp 22302 3567 22615
intro 22616
gen 22617
mp 22233 22268 22618
intro 22619
dne 22620
mp 22200 3567 22621
intro 22622
gen 22623
mp 22131 22166 22624
intro 22625
dne 22626
mp 22129 3567 22627
intro 22628
gen 22629
mp 196 22095 22630
intro 22631
dne 22632
mp 22002 3567 22633
intro 22634
= 6747 5
imp 22636 89
all 22637
imp 22638 89
imp 22639 1231
= 892 578
= 169 1511
imp 22642 89
all 22643
imp 22644 89
imp 22645 772
all 22646
all 22647
imp 22648 7655
imp 22649 89
imp 22650 89
imp 748 22651
imp 22652 89
imp 22653 89
all 22654
imp 22655 89
imp 22656 89
all 22657
imp 22658 89
imp 22659 1880
imp 22660 89
imp 22661 89
imp 22641 22662
imp 22663 89
imp 22664 89
all 22665
imp 22666 89
imp 22667 89
all 22668
imp 22669 89
imp 22670 89
all 22671
imp 22672 89
imp 22673 89
all 22674
imp 22675 89
imp 2347 22676
imp 22677 89
imp 22640 22678
imp 22679 89
spec 22000 51 3567
= 21944 5
imp 22682 89
all 22683
imp 22684 89
imp 22685 1231
= 8 298
imp 22687 89
all 22688
imp 22689 89
= 892 844
imp 21978 1880
imp 22692 89
imp 22693 89
imp 22691 22694
imp 22695 89
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
imp 22705 89
all 22706
imp 22707 89
imp 22690 22708
imp 22709 89
imp 22686 22710
imp 22711 89
spec 1312 6 3567
subst 22712 0 1 22083 22713
mp 22680 22681 22714
intro 22715
mp 22002 3567 22716
intro 22717
mp 192 22635 22718
intro 22719
dne 22720
gen 22721
intro 22722
gen 22723
mp 22005 22093 22724
mp 2042 21943 22725
intro 22726
imp 1765 89
= 112 17
imp 22729 89
= 17 112
imp 22731 89
imp 9132 89
imp 22733 7022
imp 650 22734
spec 210 17 3567
spec 22735 112 22736
= 902 5
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
= 8 379
imp 22743 89
all 22744
imp 22745 89
imp 22742 22746
spec 1316 112 3567
spec 22747 17 22748
mp 22728 22749 3567
mp 1770 22737 22750
subst 9092 17 112 3567 9758
mp 22729 3567 22752
intro 22753
mp 22732 22751 22754
imp 1648 16858
imp 1614 16870
imp 22757 89
imp 22758 89
imp 1685 22759
imp 22760 89
imp 22761 89
imp 1650 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 22767 89
all 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 22773 89
all 22774
imp 22775 89
imp 582 22776
imp 22777 89
imp 22756 22778
imp 22779 89
imp 1572 1461
imp 1614 1544
imp 22782 89
imp 22783 89
imp 1503 22784
imp 22785 89
imp 22786 89
imp 1579 22787
imp 22788 89
imp 22789 89
all 22790
imp 22791 89
imp 22792 89
all 22793
imp 22794 89
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
all 22799
imp 22800 89
imp 1577 22801
imp 22802 89
imp 22781 22803
imp 22804 89
imp 1460 3612
imp 1503 3665
imp 22807 89
imp 22808 89
imp 1468 22809
imp 22810 89
imp 22811 89
all 22812
imp 22813 89
imp 22814 89
all 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
imp 1466 22823
imp 22824 89
imp 22806 22825
imp 22826 89
= 21430 379
imp 2266 4162
imp 2296 4177
imp 22830 89
imp 22831 89
imp 2272 22832
imp 22833 89
imp 22834 89
all 22835
imp 22836 89
imp 22837 89
all 22838
imp 22839 89
imp 22840 89
all 22841
imp 22842 89
imp 22843 89
all 22844
imp 22845 89
imp 2271 22846
imp 22847 89
imp 22829 22848
imp 22849 89
= 2262 578
imp 22851 89
all 22852
imp 22853 89
imp 22854 191
= 902 527
imp 22856 89
all 22857
imp 22858 89
= 8471 794
imp 2296 8499
imp 22861 89
imp 22862 89
imp 22860 22863
imp 22864 89
imp 22865 89
all 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
imp 22871 89
all 22872
imp 22873 89
imp 22874 89
all 22875
imp 22876 89
imp 22859 22877
imp 22878 89
imp 22855 22879
imp 22880 89
= 9269 578
imp 22882 89
all 22883
imp 22884 89
imp 22885 17263
= 902 844
imp 22887 89
all 22888
imp 22889 89
= 8471 1043
imp 8496 17271
imp 22892 89
imp 22893 89
imp 9313 22894
imp 22895 89
imp 22896 89
imp 22891 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
imp 22908 89
all 22909
imp 22910 89
imp 22890 22911
imp 22912 89
imp 22886 22913
imp 22914 89
imp 22881 22915
imp 22850 22916
imp 22828 22917
= 21440 527
= 1097 844
imp 22920 89
all 22921
imp 22922 89
imp 22923 191
= 2262 534
imp 22925 89
all 22926
imp 22927 89
= 21455 894
imp 21480 1618
imp 22930 89
imp 22931 89
imp 1147 22932
imp 22933 89
imp 22934 89
imp 22929 22935
imp 22936 89
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
all 22941
imp 22942 89
imp 22943 89
all 22944
imp 22945 89
imp 22946 89
all 22947
imp 22948 89
imp 22928 22949
imp 22950 89
imp 22924 22951
imp 22952 89
= 9386 844
imp 22954 89
all 22955
imp 22956 89
imp 22957 216
= 2262 938
imp 22959 89
all 22960
imp 22961 89
= 21455 1511
imp 21480 1692
imp 22964 89
imp 22965 89
imp 9430 22966
imp 22967 89
imp 22968 89
imp 22963 22969
imp 22970 89
imp 22971 89
all 22972
imp 22973 89
imp 22974 89
all 22975
imp 22976 89
imp 22977 89
all 22978
imp 22979 89
imp 22980 89
all 22981
imp 22982 89
imp 22962 22983
imp 22984 89
imp 22958 22985
imp 22986 89
imp 22953 22987
imp 5876 22988
imp 22919 22989
all 22990
+ 844 17
= 22992 534
= 4254 938
imp 22994 89
all 22995
imp 22996 89
imp 22997 191
= 1097 705
imp 22999 89
all 23000
imp 23001 89
= 16139 1035
imp 21601 1618
imp 23004 89
imp 23005 89
imp 4298 23006
imp 23007 89
imp 23008 89
imp 23003 23009
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
imp 23014 89
all 23015
imp 23016 89
imp 23017 89
all 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
imp 23002 23023
imp 23024 89
imp 22998 23025
imp 23026 89
= 9516 938
imp 23028 89
all 23029
imp 23030 89
imp 23031 216
= 1097 903
imp 23033 89
all 23034
imp 23035 89
= 16139 1476
imp 21601 1692
imp 23038 89
imp 23039 89
imp 9560 23040
imp 23041 89
imp 23042 89
imp 23037 23043
imp 23044 89
imp 23045 89
all 23046
imp 23047 89
imp 23048 89
all 23049
imp 23050 89
imp 23051 89
all 23052
imp 23053 89
imp 23054 89
all 23055
imp 23056 89
imp 23036 23057
imp 23058 89
imp 23032 23059
imp 23060 89
imp 23027 23061
imp 5966 23062
imp 22993 23063
all 23064
all 23065
= 1455 705
imp 17925 1461
imp 4422 1547
imp 23069 89
imp 23070 89
imp 17931 23071
imp 23072 89
imp 23073 89
all 23074
imp 23075 89
imp 23076 89
all 23077
imp 23078 89
imp 23079 89
all 23080
imp 23081 89
imp 23082 89
all 23083
imp 23084 89
imp 17930 23085
imp 23086 89
imp 23068 23087
imp 23088 89
= 4375 576
imp 23090 89
all 23091
imp 23092 89
imp 23093 191
= 577 794
imp 23095 89
all 23096
imp 23097 89
= 1578 1156
imp 4422 1621
imp 23100 89
imp 23101 89
imp 23099 23102
imp 23103 89
imp 23104 89
all 23105
imp 23106 89
imp 23107 89
all 23108
imp 23109 89
imp 23110 89
all 23111
imp 23112 89
imp 23113 89
all 23114
imp 23115 89
imp 23098 23116
imp 23117 89
imp 23094 23118
imp 23119 89
= 9651 576
imp 23121 89
all 23122
imp 23123 89
imp 23124 216
= 577 1043
imp 23126 89
all 23127
imp 23128 89
= 1578 1157
imp 9695 1695
imp 23131 89
imp 23132 89
imp 23130 23133
imp 23134 89
imp 23135 89
all 23136
imp 23137 89
imp 23138 89
all 23139
imp 23140 89
imp 23141 89
all 23142
imp 23143 89
imp 23144 89
all 23145
imp 23146 89
imp 23129 23147
imp 23148 89
imp 23125 23149
imp 23150 89
imp 23120 23151
imp 23089 23152
imp 23067 23153
all 23154
all 23155
all 23156
spec 1723 127 3567
spec 23157 112 23158
spec 23066 1 23159
spec 22991 17 23160
spec 22918 5 23161
mp 1908 23162 3567
mp 22827 23163 3567
mp 22805 23164 3567
mp 22780 3567 23165
intro 23166
gen 23167
mp 1910 22755 23168
intro 23169
dne 23170
mp 2031 3567 23171
intro 23172
imp 1648 191
imp 1685 1621
imp 23175 89
imp 23176 89
imp 1650 23177
imp 23178 89
imp 23179 89
all 23180
imp 23181 89
imp 23182 89
all 23183
imp 23184 89
imp 23185 89
all 23186
imp 23187 89
imp 23188 89
all 23189
imp 23190 89
imp 582 23191
imp 23192 89
imp 23174 23193
imp 23194 89
= 13 51
= 680 112
imp 23197 89
all 23198
imp 23199 89
imp 23200 1231
= 113 112
imp 23202 89
all 23203
imp 23204 89
= 1771 527
imp 1820 1288
imp 23207 89
imp 23208 89
imp 1070 23209
imp 23210 89
imp 23211 89
imp 23206 23212
imp 23213 89
imp 23214 89
all 23215
imp 23216 89
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
imp 23223 89
all 23224
imp 23225 89
imp 23205 23226
imp 23227 89
imp 23201 23228
imp 23229 89
imp 23200 1461
imp 1070 1823
imp 23232 89
imp 23233 89
imp 23206 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
imp 23205 23248
imp 23249 89
imp 23231 23250
imp 23251 89
= 577 127
imp 23253 89
all 23254
imp 23255 89
imp 23256 3612
= 128 127
imp 23258 89
all 23259
imp 23260 89
= 1467 534
imp 1796 3665
imp 23263 89
imp 23264 89
imp 23262 23265
imp 23266 89
imp 23267 89
all 23268
imp 23269 89
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
all 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
imp 23261 23279
imp 23280 89
imp 23257 23281
imp 23282 89
imp 23256 191
imp 1796 2212
imp 23285 89
imp 23286 89
imp 23262 23287
imp 23288 89
imp 23289 89
all 23290
imp 23291 89
imp 23292 89
all 23293
imp 23294 89
imp 23295 89
all 23296
imp 23297 89
imp 23298 89
all 23299
imp 23300 89
imp 23261 23301
imp 23302 89
imp 23284 23303
imp 23304 89
imp 23305 3709
imp 23283 23306
imp 18251 1461
= 2088 705
imp 1503 2140
imp 23310 89
imp 23311 89
imp 23309 23312
imp 23313 89
imp 23314 89
all 23315
imp 23316 89
imp 23317 89
all 23318
imp 23319 89
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
all 23324
imp 23325 89
imp 20655 23326
imp 23327 89
imp 23308 23328
imp 23329 89
imp 18251 191
imp 1503 3786
imp 23332 89
imp 23333 89
imp 23309 23334
imp 23335 89
imp 23336 89
all 23337
imp 23338 89
imp 23339 89
all 23340
imp 23341 89
imp 23342 89
all 23343
imp 23344 89
imp 23345 89
all 23346
imp 23347 89
imp 20655 23348
imp 23349 89
imp 23331 23350
imp 23351 89
imp 23352 104
imp 23330 23353
all 23354
= 2262 112
imp 23356 89
all 23357
imp 23358 89
imp 23359 1461
= 113 527
imp 23361 89
all 23362
imp 23363 89
= 1771 794
imp 2296 1823
imp 23366 89
imp 23367 89
imp 23365 23368
imp 23369 89
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
imp 23376 89
all 23377
imp 23378 89
imp 23379 89
all 23380
imp 23381 89
imp 23364 23382
imp 23383 89
imp 23360 23384
imp 23385 89
imp 23359 191
imp 2296 1848
imp 23388 89
imp 23389 89
imp 23365 23390
imp 23391 89
imp 23392 89
all 23393
imp 23394 89
imp 23395 89
all 23396
imp 23397 89
imp 23398 89
all 23399
imp 23400 89
imp 23401 89
all 23402
imp 23403 89
imp 23364 23404
imp 23405 89
imp 23387 23406
imp 23407 89
imp 23408 104
imp 23386 23409
all 23410
all 23411
spec 1874 17 3567
spec 23412 17 23413
spec 23355 5 23414
spec 23307 51 23415
= 7 127
imp 23417 89
all 23418
imp 23419 89
imp 23420 3612
= 1467 127
imp 1258 3665
imp 23423 89
imp 23424 89
imp 23422 23425
imp 23426 89
imp 23427 89
all 23428
imp 23429 89
imp 23430 89
all 23431
imp 23432 89
imp 23433 89
all 23434
imp 23435 89
imp 23436 89
all 23437
imp 23438 89
imp 650 23439
imp 23440 89
imp 23421 23441
imp 23442 89
subst 23443 112 17 3567 3567
mp 23252 23416 23444
spec 1901 17 3567
mp 23230 23445 23446
subst 8986 5 51 23447 8988
imp 1642 191
imp 1572 23449
imp 22264 191
imp 22237 23451
all 23452
spec 1760 112 3567
spec 23453 168 23454
spec 23450 1 23455
subst 5771 112 17 3567 6324
spec 92 168 3567
subst 7017 17 112 23457 23458
mp 1906 23456 23459
mp 1972 23460 3567
subst 2333 1 0 23461 22082
subst 9265 0 1 23462 18217
subst 23196 51 5 23448 23463
refl 8
law 23465
subst 2926 8 51 23464 23466
imp 7017 1231
imp 1614 1288
imp 23469 89
imp 23470 89
imp 1258 23471
imp 23472 89
imp 23473 89
imp 7023 23474
imp 23475 89
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
all 23483
imp 23484 89
imp 23485 89
all 23486
imp 23487 89
imp 7022 23488
imp 23489 89
imp 23468 23490
imp 23491 89
= 298 193
refl 168
law 23494
subst 23493 17 112 23457 23495
spec 1901 168 3567
subst 23492 168 298 23496 23497
subst 23195 51 8 23467 23498
mp 2031 3567 23499
intro 23500
mp 22730 23173 23501
intro 23502
dne 23503
mp 2031 3567 23504
intro 23505
= 13 0
imp 1460 191
imp 1503 2212
imp 23509 89
imp 23510 89
imp 1468 23511
imp 23512 89
imp 23513 89
all 23514
imp 23515 89
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
imp 23522 89
all 23523
imp 23524 89
imp 1466 23525
imp 23526 89
imp 23508 23527
imp 23528 89
imp 23529 191
imp 1460 23530
spec 23453 17 23454
spec 23531 5 23532
mp 1765 23533 3567
mp 1844 23534 3567
subst 8986 5 0 23535 8988
= 113 298
imp 23537 89
all 23538
imp 23539 89
imp 650 22741
imp 1460 23541
imp 108 18260
imp 22237 23543
all 23544
spec 125 298 3567
spec 23545 17 23546
spec 23542 168 23547
mp 1765 23548 3567
spec 102 17 3567
mp 23540 23549 23550
mp 1906 23456 23551
mp 1972 23552 3567
subst 2333 1 0 23553 22082
subst 20861 0 1 23554 9748
subst 23507 0 5 23536 23555
subst 2926 8 0 23556 23466
= 1644 5
imp 23558 89
all 23559
imp 23560 89
imp 23561 890
= 8 578
imp 23563 89
all 23564
imp 23565 89
= 892 903
imp 1685 1008
imp 23568 89
imp 23569 89
imp 23567 23570
imp 23571 89
imp 23572 89
all 23573
imp 23574 89
imp 23575 89
all 23576
imp 23577 89
imp 23578 89
all 23579
imp 23580 89
imp 23581 89
all 23582
imp 23583 89
imp 23566 23584
imp 23585 89
imp 23562 23586
imp 23587 89
imp 23561 23588
spec 1031 298 3567
spec 23589 168 23590
= 1644 6
imp 23592 89
all 23593
imp 23594 89
imp 22741 23595
spec 175 298 3567
spec 23596 17 23597
mp 1765 23598 3567
mp 1977 23591 23599
subst 23195 0 8 23557 23600
mp 2031 3567 23601
intro 23602
mp 22728 23506 23603
intro 23604
dne 23605
intro 23606
intro 23607
gen 23608
gen 23609
gen 23610
gen 23611
mp 2037 22727 23612
intro 23613
spec 888 1 3567
= 169 17
imp 23616 89
all 23617
imp 23618 89
imp 23619 1231
= 25 17
imp 23621 89
all 23622
imp 23623 89
= 1033 379
imp 1094 1288
imp 23626 89
imp 23627 89
imp 930 23628
imp 23629 89
imp 23630 89
imp 23625 23631
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
imp 23624 23645
imp 23646 89
imp 23620 23647
imp 23648 89
* 52 51
= 23650 1
+ 5 0
= 23652 5
+ 17 0
= 23654 17
= 1283 5
imp 23656 23230
imp 1341 23657
imp 1437 23658
imp 1437 23659
imp 23655 23660
+ 112 0
= 23662 112
= 902 974
imp 23664 89
all 23665
imp 23666 89
+ 979 379
= 17 23668
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
imp 23667 23673
imp 23674 89
imp 23675 89
imp 972 23676
imp 23677 89
imp 23678 89
imp 748 23679
imp 23680 89
imp 23681 89
all 23682
imp 23683 89
imp 23684 89
all 23685
imp 23686 89
= 577 974
imp 23688 89
all 23689
imp 23690 89
+ 979 127
= 17 23692
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
imp 23691 23697
imp 23698 89
imp 23699 89
imp 972 23700
imp 23701 89
imp 23702 89
imp 748 23703
imp 23704 89
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
all 23709
imp 23710 89
imp 23256 1231
imp 1538 1288
imp 23713 89
imp 23714 89
imp 1796 23715
imp 23716 89
imp 23717 89
imp 23262 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
all 23727
imp 23728 89
imp 23729 89
all 23730
imp 23731 89
imp 23261 23732
imp 23733 89
imp 23712 23734
imp 23735 89
imp 1284 23736
imp 1341 23737
imp 23711 23738
imp 23687 23739
imp 23663 23740
all 23741
+ 127 0
= 23743 127
imp 18251 1231
imp 2137 1288
imp 23746 89
imp 23747 89
imp 1503 23748
imp 23749 89
imp 23750 89
imp 23309 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
all 23760
imp 23761 89
imp 23762 89
all 23763
imp 23764 89
imp 20655 23765
imp 23766 89
imp 23745 23767
imp 23768 89
imp 1284 23769
imp 1341 23770
imp 965 23771
imp 1258 23772
imp 23744 23773
all 23774
all 23775
= 2262 527
imp 23777 89
all 23778
imp 23779 89
imp 23780 1231
= 1104 527
imp 23782 89
all 23783
imp 23784 89
= 1109 794
imp 1184 1288
imp 23787 89
imp 23788 89
imp 2296 23789
imp 23790 89
imp 23791 89
imp 23786 23792
imp 23793 89
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
all 23798
imp 23799 89
imp 23800 89
all 23801
imp 23802 89
imp 23803 89
all 23804
imp 23805 89
imp 23785 23806
imp 23807 89
imp 23781 23808
imp 23809 89
imp 1284 23810
imp 999 23811
imp 1094 23812
imp 930 23813
imp 23625 23814
all 23815
all 23816
all 23817
= 1097 534
imp 23819 89
all 23820
imp 23821 89
imp 23822 1102
= 4382 534
imp 23824 89
all 23825
imp 23826 89
= 4387 894
imp 1147 4832
imp 23829 89
imp 23830 89
imp 23828 23831
imp 23832 89
imp 23833 89
all 23834
imp 23835 89
imp 23836 89
all 23837
imp 23838 89
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
all 23843
imp 23844 89
imp 23827 23845
imp 23846 89
imp 23823 23847
imp 23848 89
imp 1096 23849
imp 999 23850
imp 1820 23851
imp 1070 23852
imp 23206 23853
all 23854
all 23855
all 23856
all 23857
imp 1096 4319
imp 999 23859
imp 1094 23860
imp 1796 23861
imp 3419 23862
all 23863
all 23864
all 23865
all 23866
all 23867
spec 1225 5 3567
spec 23868 5 23869
spec 23858 51 23870
spec 23818 0 23871
spec 23776 1 23872
spec 23742 1 23873
spec 23661 51 23874
add0 5
law 23876
mp 23653 23875 23877
mp 843 23878 3567
mp 843 23879 3567
mp 787 23880 3567
* 5 51
* 23882 51
= 23883 1
spec 53 1 3567
= 23883 52
refl 23650
law 23887
subst 23886 52 1 23885 23888
subst 23884 52 1 23885 23889
mp 23651 23881 23890
mp 23649 3567 23891
intro 23892
gen 23893
mp 887 23615 23894
intro 23895
dne 23896
gen 23897
mp 1902 23614 23898
intro 23899
imp 4878 89
all 23901
spec 888 127 3567
= 127 112
imp 999 89
all 23905
spec 888 17 3567
= 379 127
= 69 193
imp 23909 89
all 23910
= 59 0
imp 23912 89
spec 198 59 3567
= 0 59
imp 244 22040
spec 189 0 3567
spec 23916 59 23917
= 231 148
imp 23919 89
all 23920
imp 23921 89
imp 244 23922
imp 508 23923
spec 251 5 3567
spec 23924 1 23925
imp 4373 244
spec 1726 527 3567
spec 23927 5 23928
mp 1820 23929 3567
mp 240 23926 23930
imp 4092 244
spec 1726 112 3567
spec 23932 1 23933
mp 999 23934 3567
mp 244 23931 23935
mp 248 23918 23936
= 1 69
refl 59
law 23939
subst 23938 59 0 3567 23940
mp 23915 23937 23941
intro 23942
mp 23913 23914 23943
= 527 379
* 527 193
* 379 193
= 23946 23947
* 534 193
= 23949 23946
= 534 527
imp 23950 23951
* 705 193
= 23953 221
= 705 5
imp 23954 23955
all 23956
spec 229 527 3567
spec 23957 379 23958
spec 23952 1 23959
* 534 1
* 527 1
= 23961 23962
* 534 363
= 23964 1
* 69 527
* 379 69
* 363 534
= 23968 1
* 69 379
* 363 527
= 23971 1
* 17 379
* 5 23973
* 527 363
= 1 23975
= 23975 1
* 379 4790
* 17 112
* 527 23979
= 23980 1
* 379 17
* 5 23982
* 527 112
* 17 23984
= 23985 70
* 1 527
= 23962 23987
spec 66 379 3567
spec 23988 17 23989
refl 23983
law 23991
subst 23986 23982 23973 23990 23992
* 5 379
* 23994 17
* 17 527
* 23996 1
* 17 23962
= 23997 23998
* 148 1
* 112 59
= 24000 24001
all 24002
spec 86 5 3567
spec 24003 379 24004
spec 23999 17 24005
* 379 5
* 24007 17
* 527 17
* 24009 112
= 24010 17664
spec 23988 5 23989
refl 24008
law 24013
subst 24011 24007 23994 24012 24014
= 1 24010
* 24009 1
* 527 70
= 24017 24018
* 534 5
* 24020 1
* 534 59
= 24021 24022
all 24023
spec 86 379 3567
spec 24024 5 24025
spec 24019 17 24026
subst 24016 24008 23978 24027 24014
subst 23981 24008 23995 24015 24028
subst 23981 23995 23983 24006 24029
subst 23981 23983 23974 23993 24030
= 23975 23962
spec 17665 5 17666
refl 23967
law 24034
subst 24032 69 4790 24033 24035
subst 23977 23978 23974 24031 24036
subst 23976 23967 23974 24037 24035
* 4790 379
* 23979 1
* 17 253
= 24040 24041
spec 24003 17 24004
spec 24042 379 24043
= 23971 23987
refl 23970
law 24046
subst 24045 69 4790 24033 24047
subst 23972 24039 23974 24044 24048
subst 23972 23974 23967 24038 24049
= 1 23971
= 2262 1478
imp 24052 89
all 24053
imp 24054 89
+ 1483 527
= 17 24056
imp 24057 89
all 24058
imp 24059 89
imp 24060 89
imp 24055 24061
imp 24062 89
imp 24063 89
imp 1475 24064
imp 24065 89
imp 24066 89
imp 748 24067
imp 24068 89
imp 24069 89
all 24070
imp 24071 89
imp 24072 89
all 24073
imp 24074 89
= 17265 705
+ 705 379
= 24077 794
= 1097 1159
imp 24079 89
all 24080
imp 24081 89
+ 1164 534
= 17 24083
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
imp 24082 24088
imp 24089 89
imp 24090 89
imp 1155 24091
imp 24092 89
imp 24093 89
imp 748 24094
imp 24095 89
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
all 24100
imp 24101 89
* 253 527
= 24103 127
imp 4878 24104
imp 24075 24105
imp 24102 24106
imp 24078 24107
imp 4960 24108
+ 794 527
= 24110 894
= 4254 1122
imp 24112 89
all 24113
imp 24114 89
+ 1127 705
= 17 24116
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
imp 24115 24121
imp 24122 89
imp 24123 89
imp 1118 24124
imp 24125 89
imp 24126 89
imp 748 24127
imp 24128 89
imp 24129 89
all 24130
imp 24131 89
imp 24132 89
all 24133
imp 24134 89
= 4169 379
imp 4252 24136
imp 1184 24137
imp 24135 24138
imp 24111 24139
imp 5002 24140
all 24141
imp 5014 19878
imp 2426 20247
imp 24144 89
imp 24145 89
imp 5022 24146
imp 24147 89
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
all 24152
imp 24153 89
imp 24154 89
all 24155
imp 24156 89
imp 24157 89
all 24158
imp 24159 89
imp 5020 24160
imp 24161 89
imp 24143 24162
imp 24163 89
+ 894 534
= 24165 1035
imp 4373 1186
imp 4446 24167
imp 4298 24168
imp 24166 24169
imp 24164 24170
all 24171
all 24172
= 2953 1156
imp 24174 89
all 24175
imp 24176 89
imp 24177 19914
= 15336 1119
imp 24179 89
all 24180
imp 24181 89
= 15341 2627
imp 15366 19926
imp 24184 89
imp 24185 89
imp 2999 24186
imp 24187 89
imp 24188 89
imp 24183 24189
imp 24190 89
imp 24191 89
all 24192
imp 24193 89
imp 24194 89
all 24195
imp 24196 89
imp 24197 89
all 24198
imp 24199 89
imp 24200 89
all 24201
imp 24202 89
imp 24182 24203
imp 24204 89
imp 24178 24205
imp 24206 89
imp 999 4448
imp 4545 24208
imp 4422 24209
imp 4895 24210
imp 24207 24211
all 24212
all 24213
all 24214
= 6007 1119
imp 24216 89
all 24217
imp 24218 89
imp 24219 1102
= 15460 1148
imp 24221 89
all 24222
imp 24223 89
= 15465 2181
imp 15490 1190
imp 24226 89
imp 24227 89
imp 6051 24228
imp 24229 89
imp 24230 89
imp 24225 24231
imp 24232 89
imp 24233 89
all 24234
imp 24235 89
imp 24236 89
all 24237
imp 24238 89
imp 24239 89
all 24240
imp 24241 89
imp 24242 89
all 24243
imp 24244 89
imp 24224 24245
imp 24246 89
imp 24220 24247
imp 24248 89
imp 4619 1443
imp 3290 24250
imp 4936 24251
imp 24249 24252
all 24253
all 24254
all 24255
all 24256
= 6142 527
imp 24258 89
all 24259
imp 24260 89
imp 24261 1102
= 1104 1111
imp 24263 89
all 24264
imp 24265 89
= 1109 2398
imp 6186 1193
imp 24268 89
imp 24269 89
imp 24267 24270
imp 24271 89
imp 24272 89
all 24273
imp 24274 89
imp 24275 89
all 24276
imp 24277 89
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
all 24282
imp 24283 89
imp 24266 24284
imp 24285 89
imp 24262 24286
imp 24287 89
imp 2209 1444
imp 21166 24289
imp 24288 24290
all 24291
all 24292
all 24293
all 24294
all 24295
spec 1453 705 3567
spec 24296 534 24297
spec 24257 379 24298
spec 24215 127 24299
spec 24173 112 24300
spec 24142 17 24301
spec 24109 5 24302
mp 4919 24303 3567
mp 24076 24304 3567
mp 24075 24305 3567
mp 1796 24306 3567
mp 965 24307 3567
subst 24051 23970 112 24308 24047
subst 13587 23970 23967 24050 24309
imp 4889 4513
imp 4422 4554
imp 24312 89
imp 24313 89
imp 4895 24314
imp 24315 89
imp 24316 89
all 24317
imp 24318 89
imp 24319 89
all 24320
imp 24321 89
imp 24322 89
all 24323
imp 24324 89
imp 24325 89
all 24326
imp 24327 89
imp 4894 24328
imp 24329 89
imp 24311 24330
imp 24331 89
imp 4930 4587
imp 3290 4628
imp 24334 89
imp 24335 89
imp 4936 24336
imp 24337 89
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
all 24345
imp 24346 89
imp 24347 89
all 24348
imp 24349 89
imp 4935 24350
imp 24351 89
imp 24333 24352
imp 24353 89
* 253 534
= 24355 127
imp 4878 24356
imp 24075 24357
imp 24102 24358
imp 24078 24359
imp 24354 24360
imp 4972 19878
imp 4693 19885
imp 24363 89
imp 24364 89
imp 2209 24365
imp 24366 89
imp 24367 89
imp 4978 24368
imp 24369 89
imp 24370 89
all 24371
imp 24372 89
imp 24373 89
all 24374
imp 24375 89
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
all 24380
imp 24381 89
imp 4977 24382
imp 24383 89
imp 24362 24384
imp 24385 89
= 1185 379
imp 4252 24387
imp 1184 24388
imp 24135 24389
imp 24111 24390
imp 24386 24391
all 24392
imp 5014 19914
imp 5046 19926
imp 24395 89
imp 24396 89
imp 2426 24397
imp 24398 89
imp 24399 89
imp 5022 24400
imp 24401 89
imp 24402 89
all 24403
imp 24404 89
imp 24405 89
all 24406
imp 24407 89
imp 24408 89
all 24409
imp 24410 89
imp 24411 89
all 24412
imp 24413 89
imp 5020 24414
imp 24415 89
imp 24394 24416
imp 24417 89
imp 4373 4448
imp 4446 24419
imp 4298 24420
imp 24166 24421
imp 24418 24422
all 24423
all 24424
= 894 0
imp 24177 24426
* 59 1148
= 24428 17
imp 24429 89
imp 999 24430
imp 24431 89
imp 24432 89
imp 15366 24433
imp 24434 89
imp 24435 89
imp 2999 24436
imp 24437 89
imp 24438 89
imp 24183 24439
imp 24440 89
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 24447 89
all 24448
imp 24449 89
imp 24450 89
all 24451
imp 24452 89
imp 24182 24453
imp 24454 89
imp 24427 24455
imp 24456 89
imp 999 4547
imp 4545 24458
imp 4422 24459
imp 4895 24460
imp 24457 24461
all 24462
all 24463
all 24464
spec 24257 527 24298
spec 24465 127 24466
spec 24425 112 24467
spec 24393 17 24468
spec 24361 5 24469
mp 24332 24470 3567
mp 24076 24471 3567
mp 24075 24472 3567
mp 1796 24473 3567
mp 965 24474 3567
subst 23969 112 23967 24310 24475
* 5 23996
= 1 23968
* 4790 527
spec 24042 527 24043
* 1 534
= 23968 24481
refl 23966
law 24483
subst 24482 69 4790 24033 24484
subst 23969 24479 24477 24480 24485
subst 24478 23966 24477 24486 24484
* 527 4790
* 534 23979
= 24489 1
* 5 24009
* 534 112
* 17 24492
= 24493 70
= 23961 24481
spec 66 527 3567
spec 24495 17 24496
refl 24491
law 24498
subst 24494 24009 23996 24497 24499
* 5 527
* 24501 17
* 17 534
* 24503 1
* 17 23961
= 24504 24505
spec 24003 527 24004
spec 24506 17 24507
* 527 5
* 24509 17
* 534 17
* 24511 112
= 24512 17664
spec 24495 5 24496
refl 24510
law 24515
subst 24513 24509 24501 24514 24516
= 1 24512
* 24511 1
* 534 70
= 24519 24520
* 705 5
* 24522 1
* 705 59
= 24523 24524
all 24525
spec 86 527 3567
spec 24526 5 24527
spec 24521 17 24528
subst 24518 24510 24488 24529 24516
subst 24490 24510 24502 24517 24530
subst 24490 24502 24491 24508 24531
subst 24490 24491 24477 24500 24532
= 23964 23961
* 527 69
refl 24535
law 24536
subst 24534 69 4790 24033 24537
subst 23965 24488 24477 24533 24538
subst 23965 24477 23966 24487 24539
subst 23965 23966 23967 24476 24540
subst 23963 69 193 3567 24541
mp 23948 23960 24542
mp 23945 3567 24543
intro 24544
gen 24545
mp 23911 23944 24546
intro 24547
dne 24548
mp 23908 3567 24549
intro 24550
gen 24551
mp 23906 23907 24552
intro 24553
dne 24554
mp 23904 3567 24555
intro 24556
gen 24557
mp 23902 23903 24558
intro 24559
dne 24560
mp 22729 3567 24561
intro 24562
gen 24563
mp 23902 23903 24564
intro 24565
dne 24566
mp 37 3567 24567
intro 24568
gen 24569
mp 1769 22750 24570
intro 24571
dne 24572
mp 104 3567 24573
intro 24574
spec 23531 1 23532
mp 1765 24576 3567
mp 1869 24577 3567
subst 2333 1 0 24578 22082
subst 3709 0 1 24579 23535
mp 104 3567 24580
intro 24581
mp 22728 24575 24582
intro 24583
dne 24584
intro 24585
intro 24586
gen 24587
gen 24588
gen 24589
gen 24590
mp 1875 23900 24591
intro 24592
mp 1732 3567 3567
intro 24594
intro 24595
mp 1755 3567 24596
intro 24597
dne 24598
mp 1731 24599 3567
intro 24600
intro 24601
gen 24602
gen 24603
gen 24604
mp 1761 24593 24605
intro 24606
imp 1368 244
all 24608
imp 1726 24609
all 24610
imp 1341 244
all 24612
ind 1726
spec 1343 1 3567
mp 1341 24615 3567
subst 2333 1 51 24616 22082
spec 235 0 3567
subst 244 51 1 24617 24618
intro 24619
gen 24620
mp 24613 24614 24621
= 169 938
imp 24623 89
all 24624
imp 24625 89
imp 24626 772
all 24627
all 24628
imp 24629 18333
imp 24630 89
imp 24631 89
imp 748 24632
imp 24633 89
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
all 24638
imp 24639 89
= 5 303
imp 24641 89
imp 999 24642
imp 24643 89
imp 24644 89
all 24645
imp 24646 89
imp 24640 24647
spec 1412 5 3567
spec 24648 1 24649
mp 1368 24650 3567
subst 8986 5 1403 3567 8988
= 231 298
imp 24653 89
all 24654
imp 24655 89
= 231 576
imp 24657 89
all 24658
imp 24659 89
= 231 583
imp 24661 89
all 24662
imp 24663 89
imp 244 24664
imp 24660 24665
spec 251 168 3567
spec 24666 1 24667
spec 235 17 3567
mp 24656 24668 24669
imp 999 244
spec 24671 1 3567
mp 1402 24672 3567
mp 244 24670 24673
subst 244 1403 5 24652 24674
intro 24675
mp 1404 3567 3567
intro 24677
intro 24678
mp 1406 3567 24679
intro 24680
dne 24681
mp 1404 24676 24682
intro 24683
mp 1402 3567 3567
intro 24685
intro 24686
mp 1406 3567 24687
intro 24688
dne 24689
mp 1402 24684 24690
intro 24691
mp 1407 24692 3567
mp 240 3567 24693
intro 24694
gen 24695
mp 1409 24651 24696
intro 24697
dne 24698
intro 24699
gen 24700
intro 24701
gen 24702
mp 24611 24622 24703
mp 1727 24607 24704
intro 24705
imp 22885 16858
imp 8496 16870
imp 24708 89
imp 24709 89
imp 9313 24710
imp 24711 89
imp 24712 89
imp 22891 24713
imp 24714 89
imp 24715 89
all 24716
imp 24717 89
imp 24718 89
all 24719
imp 24720 89
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
all 24725
imp 24726 89
imp 22890 24727
imp 24728 89
imp 24707 24729
imp 24730 89
imp 22957 16929
imp 21480 16941
imp 24733 89
imp 24734 89
imp 9430 24735
imp 24736 89
imp 24737 89
imp 22963 24738
imp 24739 89
imp 24740 89
all 24741
imp 24742 89
imp 24743 89
all 24744
imp 24745 89
imp 24746 89
all 24747
imp 24748 89
imp 24749 89
all 24750
imp 24751 89
imp 22962 24752
imp 24753 89
imp 24732 24754
imp 24755 89
imp 23031 8917
* 59 3618
= 24758 17
imp 24759 89
imp 999 24760
imp 24761 89
imp 24762 89
imp 21601 24763
imp 24764 89
imp 24765 89
imp 9560 24766
imp 24767 89
imp 24768 89
imp 23037 24769
imp 24770 89
imp 24771 89
all 24772
imp 24773 89
imp 24774 89
all 24775
imp 24776 89
imp 24777 89
all 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
imp 23036 24783
imp 24784 89
imp 24757 24785
imp 24786 89
* 578 1
* 973 24788
* 24789 892
* 938 17
= 24790 24791
* 903 112
s 24793
+ 24794 1
= 24795 7641
imp 24796 89
all 24797
imp 24798 89
+ 7646 24793
= 17 24800
imp 24801 89
all 24802
imp 24803 89
imp 24804 89
imp 24799 24805
imp 24806 89
imp 24807 89
imp 22648 24808
imp 24809 89
imp 24810 89
imp 748 24811
imp 24812 89
imp 24813 89
all 24814
imp 24815 89
imp 24816 89
all 24817
imp 24818 89
* 1043 127
s 24820
+ 24821 1
= 24822 1923
imp 24823 89
all 24824
imp 24825 89
+ 1928 24820
= 17 24827
imp 24828 89
all 24829
imp 24830 89
imp 24831 89
imp 24826 24832
imp 24833 89
imp 24834 89
imp 1920 24835
imp 24836 89
imp 24837 89
imp 748 24838
imp 24839 89
imp 24840 89
all 24841
imp 24842 89
imp 24843 89
all 24844
imp 24845 89
* 1511 379
s 24847
+ 24848 1
= 24849 1589
imp 24850 89
all 24851
imp 24852 89
+ 1594 24847
= 17 24854
imp 24855 89
all 24856
imp 24857 89
imp 24858 89
imp 24853 24859
imp 24860 89
imp 24861 89
imp 1586 24862
imp 24863 89
imp 24864 89
imp 748 24865
imp 24866 89
imp 24867 89
all 24868
imp 24869 89
imp 24870 89
all 24871
imp 24872 89
+ 844 578
= 24874 938
+ 938 844
= 24876 903
* 1476 527
s 24878
+ 24879 1
= 24880 1660
imp 24881 89
all 24882
imp 24883 89
+ 1665 24878
= 17 24885
imp 24886 89
all 24887
imp 24888 89
imp 24889 89
imp 24884 24890
imp 24891 89
imp 24892 89
imp 1657 24893
imp 24894 89
imp 24895 89
imp 748 24896
imp 24897 89
imp 24898 89
all 24899
imp 24900 89
imp 24901 89
all 24902
imp 24903 89
imp 1920 18543
imp 24905 89
imp 24906 89
imp 748 24907
imp 24908 89
imp 24909 89
all 24910
imp 24911 89
imp 24912 89
all 24913
imp 24914 89
* 24791 1
* 24916 1686
= 24917 24793
= 9651 903
imp 24919 89
all 24920
imp 24921 89
= 1686 0
imp 24922 24923
= 4254 1043
imp 24925 89
all 24926
imp 24927 89
= 21666 1157
* 59 3724
= 24930 17
imp 24931 89
imp 999 24932
imp 24933 89
imp 24934 89
imp 21691 24935
imp 24936 89
imp 24937 89
imp 9695 24938
imp 24939 89
imp 24940 89
imp 24929 24941
imp 24942 89
imp 24943 89
all 24944
imp 24945 89
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
all 24950
imp 24951 89
imp 24952 89
all 24953
imp 24954 89
imp 24928 24955
imp 24956 89
imp 24924 24957
imp 24958 89
imp 24918 24959
imp 24915 24960
imp 24873 24961
imp 24904 24962
imp 24877 24963
+ 903 938
= 24965 1043
* 1157 534
s 24967
+ 24968 1
= 24969 9288
imp 24970 89
all 24971
imp 24972 89
+ 9293 24967
= 17 24974
imp 24975 89
all 24976
imp 24977 89
imp 24978 89
imp 24973 24979
imp 24980 89
imp 24981 89
imp 9286 24982
imp 24983 89
imp 24984 89
imp 748 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
imp 1586 18613
imp 24994 89
imp 24995 89
imp 748 24996
imp 24997 89
imp 24998 89
all 24999
imp 25000 89
imp 25001 89
all 25002
imp 25003 89
= 16865 24820
= 5150 1043
imp 25006 89
all 25007
imp 25008 89
= 3712 0
imp 25009 25010
= 4375 1511
imp 25012 89
all 25013
imp 25014 89
= 21781 1120
* 59 3468
= 25017 17
imp 25018 89
imp 999 25019
imp 25020 89
imp 25021 89
imp 21806 25022
imp 25023 89
imp 25024 89
imp 5195 25025
imp 25026 89
imp 25027 89
imp 25016 25028
imp 25029 89
imp 25030 89
all 25031
imp 25032 89
imp 25033 89
all 25034
imp 25035 89
imp 25036 89
all 25037
imp 25038 89
imp 25039 89
all 25040
imp 25041 89
imp 25015 25042
imp 25043 89
imp 25011 25044
imp 25045 89
imp 25005 25046
imp 25004 25047
imp 8496 25048
imp 24993 25049
imp 24966 25050
all 25051
+ 1043 903
= 25053 1511
imp 1657 18760
imp 25055 89
imp 25056 89
imp 748 25057
imp 25058 89
imp 25059 89
all 25060
imp 25061 89
imp 25062 89
all 25063
imp 25064 89
= 9807 1511
imp 25066 89
all 25067
imp 25068 89
= 3458 0
imp 25069 25070
= 3246 1476
imp 25072 89
all 25073
imp 25074 89
= 15014 2728
* 59 3628
= 25077 17
imp 25078 89
imp 999 25079
imp 25080 89
imp 25081 89
imp 15039 25082
imp 25083 89
imp 25084 89
imp 9851 25085
imp 25086 89
imp 25087 89
imp 25076 25088
imp 25089 89
imp 25090 89
all 25091
imp 25092 89
imp 25093 89
all 25094
imp 25095 89
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
all 25100
imp 25101 89
imp 25075 25102
imp 25103 89
imp 25071 25104
imp 25105 89
imp 16937 25106
imp 25065 25107
imp 21480 25108
imp 9430 25109
imp 25054 25110
all 25111
all 25112
= 16145 1476
imp 25114 89
all 25115
imp 25116 89
= 3618 0
imp 25117 25118
= 2162 1157
imp 25120 89
all 25121
imp 25122 89
= 16074 2537
= 902 16186
imp 25125 89
all 25126
imp 25127 89
+ 16191 379
= 17 25129
imp 25130 89
all 25131
imp 25132 89
imp 25133 89
imp 25128 25134
imp 25135 89
imp 25136 89
imp 16184 25137
imp 25138 89
imp 25139 89
imp 748 25140
imp 25141 89
imp 25142 89
all 25143
imp 25144 89
imp 25145 89
all 25146
imp 25147 89
* 59 3460
= 25149 17
imp 25150 89
imp 999 25151
imp 25152 89
imp 25153 89
imp 16099 25154
imp 25155 89
imp 25156 89
imp 25148 25157
imp 25158 89
imp 25159 89
imp 25124 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
all 25172
imp 25173 89
imp 25123 25174
imp 25175 89
imp 25119 25176
imp 25177 89
imp 24759 25178
imp 999 25179
imp 21601 25180
imp 9560 25181
imp 23037 25182
all 25183
all 25184
all 25185
= 3131 1157
imp 25187 89
all 25188
imp 25189 89
imp 25190 1102
= 2379 1120
imp 25192 89
all 25193
imp 25194 89
= 16176 2628
imp 16211 1190
imp 25197 89
imp 25198 89
imp 3177 25199
imp 25200 89
imp 25201 89
imp 25196 25202
imp 25203 89
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
all 25208
imp 25209 89
imp 25210 89
all 25211
imp 25212 89
imp 25213 89
all 25214
imp 25215 89
imp 25195 25216
imp 25217 89
imp 25191 25218
imp 25219 89
imp 1096 25220
imp 999 25221
imp 21691 25222
imp 9695 25223
imp 24929 25224
all 25225
all 25226
all 25227
all 25228
= 1033 1120
= 7329 527
imp 25231 89
all 25232
imp 25233 89
imp 25234 1102
= 1104 2728
imp 25236 89
all 25237
imp 25238 89
= 1109 2182
imp 7374 1193
imp 25241 89
imp 25242 89
imp 25240 25243
imp 25244 89
imp 25245 89
all 25246
imp 25247 89
imp 25248 89
all 25249
imp 25250 89
imp 25251 89
all 25252
imp 25253 89
imp 25254 89
all 25255
imp 25256 89
imp 25239 25257
imp 25258 89
imp 25235 25259
imp 25260 89
imp 1096 25261
imp 999 25262
imp 1094 25263
imp 5195 25264
imp 25230 25265
all 25266
all 25267
all 25268
all 25269
all 25270
spec 1225 938 3567
spec 25271 844 25272
spec 25229 892 25273
spec 25186 578 25274
spec 25113 24791 25275
spec 25052 973 25276
spec 24964 24788 25277
= 24876 1
+ 844 379
s 25280
+ 938 527
s 25282
= 25283 193
refl 25281
law 25285
subst 25284 25280 534 3567 25286
+ 51 7051
= 1 25283
= 25283 1
+ 7051 51
+ 51 3344
+ 25292 51
= 25293 1
+ 51 7098
+ 51 7099
= 25296 231
refl 25295
law 25298
subst 25297 7098 7051 7132 25299
+ 25292 1
+ 51 7121
= 25301 25302
spec 7064 4203 7065
spec 25303 51 25304
subst 25294 25295 25288 25300 25305
s 7051
= 1 25293
+ 7051 0
s 25309
+ 25292 0
s 25311
= 25312 193
add0 7051
law 25314
refl 25310
law 25316
subst 25313 25309 7051 25315 25317
addS 7051 0
law 25319
subst 25294 25310 25307 25318 25320
refl 25291
law 25322
subst 25308 25291 25307 25321 25323
= 25282 1
+ 7056 379
+ 51 534
+ 25327 527
= 25328 1
+ 51 3712
+ 51 3458
= 25331 231
refl 25330
law 25333
subst 25332 3712 4203 17614 25334
+ 25327 1
+ 51 4382
= 25336 25337
spec 7064 527 7065
spec 25338 379 25339
subst 25329 25330 7051 25335 25340
= 25282 4778
= 938 1
= 1 7112
= 7112 1
+ 534 0
s 25346
= 25347 193
refl 7079
law 25349
subst 25348 7078 527 21298 25350
addS 527 0
law 25352
subst 25345 7079 844 25351 25353
refl 7073
law 25355
subst 25344 7073 844 25354 25356
subst 25343 7073 7056 7117 25357
refl 25280
law 25359
subst 25342 844 7056 25358 25360
subst 25325 25326 7051 25341 25361
subst 25284 25280 7051 25362 25286
subst 25290 25307 25291 25324 25363
subst 25290 25291 25288 25306 25364
subst 25289 25281 25288 25365 25286
+ 7056 7054
+ 25327 7056
= 25368 1
+ 527 7054
+ 51 25370
+ 534 7056
+ 51 25372
= 25373 231
= 25372 1
+ 534 231
= 25376 25337
spec 17624 51 17625
spec 25377 379 25378
subst 25375 25330 7051 25335 25379
refl 25371
law 25381
subst 25374 25370 7051 25380 25382
spec 25338 7054 25339
subst 25369 25371 25288 25383 25384
+ 7056 578
+ 25327 844
= 25387 25336
refl 25386
law 25389
subst 25388 578 7054 7092 25390
+ 1 844
= 24876 25392
refl 24874
law 25394
subst 25393 844 7056 25358 25395
subst 25279 25386 25367 25391 25396
subst 25279 25367 25288 25385 25397
subst 25279 25288 25281 25366 25398
subst 25279 25281 938 25287 25399
mp 24875 25278 25400
* 1476 112
s 25402
+ 25403 1
= 25404 1660
imp 25405 89
all 25406
imp 25407 89
+ 1665 25402
= 17 25409
imp 25410 89
all 25411
imp 25412 89
imp 25413 89
imp 25408 25414
imp 25415 89
imp 25416 89
imp 1657 25417
imp 25418 89
imp 25419 89
imp 748 25420
imp 25421 89
imp 25422 89
all 25423
imp 25424 89
imp 25425 89
all 25426
imp 25427 89
imp 4508 25428
spec 884 534 3567
spec 25429 17 25430
mp 1796 25431 3567
mp 24873 25401 25432
* 1511 112
s 25434
+ 25435 1
= 25436 1589
imp 25437 89
all 25438
imp 25439 89
+ 1594 25434
= 17 25441
imp 25442 89
all 25443
imp 25444 89
imp 25445 89
imp 25440 25446
imp 25447 89
imp 25448 89
imp 1586 25449
imp 25450 89
imp 25451 89
imp 748 25452
imp 25453 89
imp 25454 89
all 25455
imp 25456 89
imp 25457 89
all 25458
imp 25459 89
imp 4373 25460
spec 884 527 3567
spec 25461 5 25462
mp 1820 25463 3567
mp 24846 25433 25464
* 1043 112
s 25466
+ 25467 1
= 25468 1923
imp 25469 89
all 25470
imp 25471 89
+ 1928 25466
= 17 25473
imp 25474 89
all 25475
imp 25476 89
imp 25477 89
imp 25472 25478
imp 25479 89
imp 25480 89
imp 1920 25481
imp 25482 89
imp 25483 89
imp 748 25484
imp 25485 89
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
all 25490
imp 25491 89
imp 4252 25492
spec 884 379 3567
spec 25493 1 25494
mp 4878 25495 3567
mp 24819 25465 25496
* 24791 973
* 25498 1686
= 25499 1
* 5 24788
* 25501 127
* 844 25502
* 973 1
* 25504 112
* 578 25505
+ 25503 25506
* 17 973
* 25508 379
* 938 25509
* 24791 5
* 25511 127
* 844 25512
+ 25510 25513
= 25514 1
* 844 17
* 578 17
+ 25516 25517
* 938 112
* 844 112
+ 25519 25520
* 193 112
= 25521 25522
= 1 25282
subst 25524 25280 534 3567 25360
subst 16706 534 25280 25525 17458
= 25521 1
+ 23973 23996
+ 17 25528
+ 17 25529
* 25281 17
* 25283 112
= 1 25532
= 25532 1
* 25288 17
+ 51 25292
* 25536 112
= 25537 1
* 7051 17
+ 5827 25539
* 25292 112
+ 2043 25541
= 25542 1
+ 17 25539
+ 112 25541
= 25545 113
= 25541 1
* 4203 17
+ 5827 25548
* 3344 112
+ 2043 25550
= 25551 1
+ 17 25548
+ 112 25550
= 25554 113
= 25550 1
+ 23982 24009
+ 23984 24492
= 25558 1
+ 23973 24009
* 112 527
+ 25561 24492
+ 25561 1
= 25562 25563
refl 25560
law 25565
subst 25564 24009 23996 24497 25566
+ 1 24492
= 25558 25568
refl 25557
law 25570
subst 25569 23982 23973 23990 25571
subst 25559 25560 25528 25567 25572
* 3344 1
+ 23962 23961
= 25574 25575
* 7124 1
+ 23961 59
= 25577 25578
all 25579
spec 80 379 3567
spec 25580 527 25581
spec 25576 17 25582
subst 25556 25557 25528 25573 25583
refl 25553
law 25585
subst 25555 25548 25528 25584 25586
+ 1 25550
= 25551 25588
refl 25549
law 25590
subst 25589 5827 17 20829 25591
subst 25552 25553 25529 25587 25592
* 25292 1
+ 55 25574
= 25594 25595
* 7060 1
+ 55 59
= 25597 25598
all 25599
spec 80 51 3567
spec 25600 4203 25601
spec 25596 17 25602
subst 25547 25549 25529 25593 25603
refl 25544
law 25605
subst 25546 25539 25529 25604 25606
+ 1 25541
= 25542 25608
refl 25540
law 25610
subst 25609 5827 17 20829 25611
subst 25543 25544 25530 25607 25612
* 25536 1
+ 55 25594
= 25614 25615
spec 25600 7051 25601
spec 25616 17 25617
subst 25538 25540 25530 25613 25618
= 25532 17664
refl 25531
law 25621
subst 25620 25281 25288 25365 25622
subst 25534 25535 25530 25619 25623
subst 25533 25531 25530 25624 25622
+ 17 23996
+ 17 23973
+ 25626 25627
* 112 534
+ 112 25629
+ 112 25561
+ 25630 25631
= 25632 1
+ 23996 25627
+ 17 25634
+ 25629 25631
+ 112 25636
= 25637 113
= 25636 1
+ 23996 23973
+ 17 25640
+ 25629 25561
+ 112 25642
= 25643 113
+ 25629 1
+ 1 25629
= 25645 25646
spec 15 23996 3567
spec 25647 23973 25648
refl 25641
law 25650
subst 25644 25640 25528 25649 25651
+ 25629 113
+ 112 25645
= 25653 25654
* 127 705
+ 25656 8
+ 25656 1
+ 5 25658
= 25657 25659
all 25660
spec 34 23996 3567
spec 25661 17 25662
spec 25655 23973 25663
subst 25639 25641 25529 25652 25664
refl 25635
law 25666
subst 25638 25634 25529 25665 25667
+ 25630 1
= 25669 25654
+ 13266 1
+ 127 8
= 25671 25672
all 25673
spec 23 17 3567
spec 25674 23996 25675
spec 25670 25627 25676
subst 25633 25635 25530 25668 25677
+ 25626 25517
+ 25630 25520
= 25680 25669
= 25520 1
* 7054 17
* 7056 112
= 25684 1
+ 5827 23982
+ 2043 23984
= 25687 1
+ 17 23982
+ 112 23984
= 25690 113
refl 25689
law 25692
subst 25691 23982 23973 23990 25693
+ 1 23984
= 25687 25695
refl 25686
law 25697
subst 25696 5827 17 20829 25698
subst 25688 25689 25627 25694 25699
* 7056 1
+ 55 23962
= 25701 25702
spec 25600 379 25601
spec 25703 17 25704
subst 25685 25686 25627 25700 25705
= 25520 17664
refl 25517
law 25708
subst 25707 578 7054 7092 25709
subst 25682 25683 25627 25706 25710
refl 25679
law 25712
subst 25681 25517 25627 25711 25713
+ 1 25520
= 25521 25715
= 25519 1
* 7056 17
* 25327 112
= 25719 1
+ 5827 24009
+ 2043 24492
= 25722 1
+ 17 24009
+ 112 24492
= 25725 113
refl 25724
law 25727
subst 25726 24009 23996 24497 25728
= 25722 25568
refl 25721
law 25731
subst 25730 5827 17 20829 25732
subst 25723 25724 25626 25729 25733
* 25327 1
+ 55 23961
= 25735 25736
spec 25600 527 25601
spec 25737 17 25738
subst 25720 25721 25626 25734 25739
= 25519 17664
refl 25516
law 25742
subst 25741 844 7056 25358 25743
subst 25717 25718 25626 25740 25744
refl 25518
law 25746
subst 25716 25516 25626 25745 25747
subst 25527 25679 25628 25714 25748
subst 25527 25628 25530 25678 25749
subst 25527 25530 25531 25625 25750
subst 25523 25280 534 25526 25751
* 938 1
+ 25753 25513
= 25754 25521
= 1 25509
+ 527 578
= 25757 534
+ 534 844
= 25759 705
* 70 379
= 25761 112
imp 24915 25762
imp 1796 25763
imp 24075 25764
imp 25760 25765
imp 4919 25766
+ 705 938
= 25768 794
= 3657 127
imp 25004 25770
imp 2137 25771
imp 24102 25772
imp 25769 25773
imp 4960 25774
all 25775
+ 794 903
= 25777 894
imp 25065 4170
imp 1184 25779
imp 1147 25780
imp 25778 25781
imp 5002 25782
all 25783
all 25784
imp 999 1186
imp 4446 25786
imp 4298 25787
imp 4829 25788
imp 24164 25789
all 25790
all 25791
all 25792
imp 24177 1102
imp 15366 1190
imp 25795 89
imp 25796 89
imp 2999 25797
imp 25798 89
imp 25799 89
imp 24183 25800
imp 25801 89
imp 25802 89
all 25803
imp 25804 89
imp 25805 89
all 25806
imp 25807 89
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
all 25812
imp 25813 89
imp 24182 25814
imp 25815 89
imp 25794 25816
imp 25817 89
imp 4545 1443
imp 4422 25819
imp 4895 25820
imp 25818 25821
all 25822
all 25823
all 25824
all 25825
= 6007 527
imp 25827 89
all 25828
imp 25829 89
imp 25830 1102
= 1104 1148
imp 25832 89
all 25833
imp 25834 89
= 1109 2181
imp 6051 1193
imp 25837 89
imp 25838 89
imp 25836 25839
imp 25840 89
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
all 25845
imp 25846 89
imp 25847 89
all 25848
imp 25849 89
imp 25850 89
all 25851
imp 25852 89
imp 25835 25853
imp 25854 89
imp 25831 25855
imp 25856 89
imp 3290 1444
imp 18495 25858
imp 25857 25859
all 25860
all 25861
all 25862
all 25863
all 25864
spec 1453 534 3567
spec 25865 527 25866
spec 25826 127 25867
spec 25793 578 25868
spec 25785 17 25869
spec 25776 5 25870
spec 25767 24788 25871
mp 4853 25872 3567
= 25759 1
subst 25524 25280 7051 25362 25360
= 25759 4382
refl 25757
law 25877
subst 25876 578 7054 7092 25878
subst 25874 25370 7051 25380 25879
subst 25874 7051 25280 25875 25880
subst 25874 25280 534 3567 25881
mp 25758 25873 25882
mp 1796 25883 3567
mp 1820 25884 3567
mp 24819 25885 25496
refl 25502
law 25887
subst 25756 25502 17 25886 25888
* 844 1
+ 25519 25890
= 25891 25521
= 1 25512
= 25280 534
imp 22997 4162
imp 21601 4174
imp 25896 89
imp 25897 89
imp 4298 25898
imp 25899 89
imp 25900 89
imp 23003 25901
imp 25902 89
imp 25903 89
all 25904
imp 25905 89
imp 25906 89
all 25907
imp 25908 89
imp 25909 89
all 25910
imp 25911 89
imp 25912 89
all 25913
imp 25914 89
imp 23002 25915
imp 25916 89
imp 25895 25917
imp 25918 89
= 4375 903
imp 25920 89
all 25921
imp 25922 89
imp 25923 1102
= 4254 794
imp 25925 89
all 25926
imp 25927 89
= 21666 1156
imp 21691 1190
imp 25930 89
imp 25931 89
imp 4422 25932
imp 25933 89
imp 25934 89
imp 25929 25935
imp 25936 89
imp 25937 89
all 25938
imp 25939 89
imp 25940 89
all 25941
imp 25942 89
imp 25943 89
all 25944
imp 25945 89
imp 25946 89
all 25947
imp 25948 89
imp 25928 25949
imp 25950 89
imp 25924 25951
imp 25952 89
= 25282 705
* 24916 127
= 25955 112
imp 4252 25956
imp 24873 25957
imp 24075 25958
imp 25954 25959
imp 25953 25960
= 3246 1043
imp 25962 89
all 25963
imp 25964 89
imp 25965 4380
= 4375 894
imp 25967 89
all 25968
imp 25969 89
= 21781 1119
imp 21806 4452
imp 25972 89
imp 25973 89
imp 3290 25974
imp 25975 89
imp 25976 89
imp 25971 25977
imp 25978 89
imp 25979 89
all 25980
imp 25981 89
imp 25982 89
all 25983
imp 25984 89
imp 25985 89
all 25986
imp 25987 89
imp 25988 89
all 25989
imp 25990 89
imp 25970 25991
imp 25992 89
imp 25966 25993
imp 25994 89
+ 903 534
= 25996 794
imp 4373 4374
imp 8496 25998
imp 24102 25999
imp 25997 26000
imp 25995 26001
all 26002
= 2162 1511
imp 26004 89
all 26005
imp 26006 89
imp 26007 4513
= 3246 1035
imp 26009 89
all 26010
imp 26011 89
= 15014 1148
imp 15039 4551
imp 26014 89
imp 26015 89
imp 2209 26016
imp 26017 89
imp 26018 89
imp 26013 26019
imp 26020 89
imp 26021 89
all 26022
imp 26023 89
imp 26024 89
all 26025
imp 26026 89
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
all 26031
imp 26032 89
imp 26012 26033
imp 26034 89
imp 26008 26035
imp 26036 89
+ 1043 705
= 26038 894
imp 4508 3658
imp 21480 26040
imp 1147 26041
imp 26039 26042
imp 26037 26043
all 26044
all 26045
= 2379 1476
imp 26047 89
all 26048
imp 26049 89
imp 26050 4587
= 2162 1156
imp 26052 89
all 26053
imp 26054 89
= 16074 1111
imp 16099 4625
imp 26057 89
imp 26058 89
imp 2426 26059
imp 26060 89
imp 26061 89
imp 26056 26062
imp 26063 89
imp 26064 89
all 26065
imp 26066 89
imp 26067 89
all 26068
imp 26069 89
imp 26070 89
all 26071
imp 26072 89
imp 26073 89
all 26074
imp 26075 89
imp 26055 26076
imp 26077 89
imp 26051 26078
imp 26079 89
imp 21601 5003
imp 4298 26081
imp 23003 26082
imp 26080 26083
all 26084
all 26085
all 26086
= 2953 1157
imp 26088 89
all 26089
imp 26090 89
imp 26091 1102
= 2379 1119
imp 26093 89
all 26094
imp 26095 89
= 16176 2627
imp 2999 25199
imp 26098 89
imp 26099 89
imp 26097 26100
imp 26101 89
imp 26102 89
all 26103
imp 26104 89
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
all 26109
imp 26110 89
imp 26111 89
all 26112
imp 26113 89
imp 26096 26114
imp 26115 89
imp 26092 26116
imp 26117 89
imp 21691 1443
imp 4422 26119
imp 25929 26120
imp 26118 26121
all 26122
all 26123
all 26124
all 26125
spec 25865 844 25866
spec 26126 112 26127
spec 26087 379 26128
spec 26046 17 26129
spec 26003 973 26130
spec 25961 1 26131
mp 25919 26132 3567
mp 25894 26133 3567
mp 1796 26134 3567
mp 24846 26135 25464
mp 4878 26136 3567
refl 25505
law 26138
subst 25893 25505 17 26137 26139
subst 25892 17 25505 26140 25747
subst 25755 17 25502 25889 26141
subst 25515 25518 24791 25752 26142
* 112 379
* 5 26144
* 1 26145
* 379 527
* 112 26147
* 5 26148
* 1 26149
* 5 25561
* 1 26151
* 5 127
* 1 26153
* 127 379
* 5 26155
* 1 26156
* 127 26147
* 5 26158
* 1 26159
* 127 527
* 5 26161
* 1 26162
+ 26160 26163
+ 26157 26164
+ 26154 26165
+ 26152 26166
+ 26150 26167
+ 26146 26168
+ 5100 26169
= 1 25514
+ 26150 26152
+ 26146 26172
+ 5100 26173
+ 26166 26174
* 17 26147
* 5 26176
* 527 534
* 379 26178
* 17 26179
* 5 26180
* 379 534
* 17 26182
* 5 26183
+ 26181 26184
+ 26177 26185
+ 23974 26186
* 5 17596
* 17 26161
* 5 26189
* 127 26178
* 17 26191
* 5 26192
* 127 534
* 17 26194
* 5 26195
+ 26193 26196
+ 26190 26197
+ 26188 26198
+ 26187 26199
= 26200 1
+ 26152 26165
+ 26150 26202
+ 26146 26203
+ 5100 26204
+ 26154 26205
+ 26196 26186
+ 26193 26207
+ 26190 26208
+ 26188 26209
+ 23974 26210
= 26211 1
+ 26154 26204
+ 5100 26213
+ 23974 26209
+ 26188 26215
+ 26188 1
= 26216 26217
= 26215 1
+ 26154 26203
+ 26146 26220
+ 23974 26208
+ 26190 26222
+ 26190 1
= 26223 26224
= 26222 1
+ 26154 26202
+ 26150 26227
+ 23974 26207
+ 26193 26229
+ 26193 1
= 26230 26231
+ 26196 1
+ 23974 26233
+ 23974 1
+ 26196 26235
= 26234 26236
* 17 25561
+ 26238 8
+ 26238 1
+ 5 26240
= 26239 26241
all 26242
spec 34 26154 3567
spec 26243 26152 26244
spec 26237 26165 26245
refl 26228
law 26247
subst 26232 26227 26167 26246 26248
+ 23974 26231
+ 26193 26235
= 26250 26251
spec 26243 26150 26244
spec 26252 26202 26253
subst 26226 26228 26168 26249 26254
refl 26221
law 26256
subst 26225 26220 26168 26255 26257
+ 23974 26224
+ 26190 26235
= 26259 26260
spec 26243 26146 26244
spec 26261 26203 26262
subst 26219 26221 26169 26258 26263
refl 26214
law 26265
subst 26218 26213 26169 26264 26266
+ 23974 26217
+ 26188 26235
= 26268 26269
spec 26243 5100 26244
spec 26270 26204 26271
subst 26212 26214 26170 26267 26272
+ 26165 26174
+ 26154 26274
+ 26186 26199
+ 23974 26276
= 26277 26235
= 26276 1
+ 26152 26164
+ 26150 26280
+ 26146 26281
+ 5100 26282
+ 26157 26283
+ 26196 26185
+ 26193 26285
+ 26190 26286
+ 26188 26287
+ 26177 26288
= 26289 1
+ 26157 26282
+ 5100 26291
+ 26177 26287
+ 26188 26293
= 26294 26217
= 26293 1
+ 26157 26281
+ 26146 26297
+ 26177 26286
+ 26190 26299
= 26300 26224
= 26299 1
+ 26157 26280
+ 26150 26303
+ 26177 26285
+ 26193 26305
= 26306 26231
+ 26177 26233
+ 26177 1
+ 26196 26309
= 26308 26310
* 112 26178
* 17 26312
+ 26313 8
+ 26313 1
+ 5 26315
= 26314 26316
all 26317
spec 34 26157 3567
spec 26318 26152 26319
spec 26311 26164 26320
refl 26304
law 26322
subst 26307 26303 26202 26321 26323
+ 26177 26231
+ 26193 26309
= 26325 26326
spec 26318 26150 26319
spec 26327 26280 26328
subst 26302 26304 26203 26324 26329
refl 26298
law 26331
subst 26301 26297 26203 26330 26332
+ 26177 26224
+ 26190 26309
= 26334 26335
spec 26318 26146 26319
spec 26336 26281 26337
subst 26296 26298 26204 26333 26338
refl 26292
law 26340
subst 26295 26291 26204 26339 26341
+ 26177 26217
+ 26188 26309
= 26343 26344
spec 26318 5100 26319
spec 26345 26282 26346
subst 26290 26292 26205 26342 26347
+ 26164 26174
+ 26157 26349
+ 26185 26199
+ 26177 26351
= 26352 26309
= 26351 1
+ 26152 26163
+ 26150 26355
+ 26146 26356
+ 5100 26357
+ 26160 26358
+ 26196 26184
+ 26193 26360
+ 26190 26361
+ 26188 26362
+ 26181 26363
= 26364 1
+ 26160 26357
+ 5100 26366
+ 26181 26362
+ 26188 26368
= 26369 26217
= 26368 1
+ 26160 26356
+ 26146 26372
+ 26181 26361
+ 26190 26374
= 26375 26224
= 26374 1
+ 26160 26355
+ 26150 26378
+ 26181 26360
+ 26193 26380
= 26381 26231
+ 26181 26233
+ 26181 1
+ 26196 26384
= 26383 26385
* 534 705
* 527 26387
* 112 26388
* 17 26389
+ 26390 8
+ 26390 1
+ 5 26392
= 26391 26393
all 26394
spec 34 26160 3567
spec 26395 26152 26396
spec 26386 26163 26397
refl 26379
law 26399
subst 26382 26378 26280 26398 26400
+ 26181 26231
+ 26193 26384
= 26402 26403
spec 26395 26150 26396
spec 26404 26355 26405
subst 26377 26379 26281 26401 26406
refl 26373
law 26408
subst 26376 26372 26281 26407 26409
+ 26181 26224
+ 26190 26384
= 26411 26412
spec 26395 26146 26396
spec 26413 26356 26414
subst 26371 26373 26282 26410 26415
refl 26367
law 26417
subst 26370 26366 26282 26416 26418
+ 26181 26217
+ 26188 26384
= 26420 26421
spec 26395 5100 26396
spec 26422 26357 26423
subst 26365 26367 26283 26419 26424
+ 26163 26174
+ 26160 26426
+ 26184 26199
+ 26181 26428
= 26429 26384
= 26428 1
+ 26163 26173
+ 5100 26432
+ 26184 26198
+ 26188 26434
= 26435 26217
= 26434 1
+ 26163 26172
+ 26146 26438
+ 26184 26197
+ 26190 26440
= 26441 26224
= 26440 1
+ 26163 26152
+ 26150 26444
+ 26184 26196
+ 26193 26446
= 26447 26231
+ 26184 1
+ 1 26184
= 26449 26450
spec 15 26163 3567
spec 26451 26152 26452
refl 26445
law 26454
subst 26448 26444 26355 26453 26455
+ 26184 26231
+ 26193 26449
= 26457 26458
* 527 705
* 112 26460
* 17 26461
+ 26462 8
+ 26462 1
+ 5 26464
= 26463 26465
all 26466
spec 34 26163 3567
spec 26467 26150 26468
spec 26459 26152 26469
subst 26443 26445 26356 26456 26470
refl 26439
law 26472
subst 26442 26438 26356 26471 26473
+ 26184 26224
+ 26190 26449
= 26475 26476
spec 26467 26146 26468
spec 26477 26172 26478
subst 26437 26439 26357 26474 26479
refl 26433
law 26481
subst 26436 26432 26357 26480 26482
+ 26184 26217
+ 26188 26449
= 26484 26485
spec 26467 5100 26468
spec 26486 26173 26487
subst 26431 26433 26358 26483 26488
refl 26427
law 26490
subst 26430 26426 26358 26489 26491
+ 26185 1
+ 26181 26449
= 26493 26494
+ 26390 5
+ 26496 1
= 26497 26391
all 26498
spec 23 26160 3567
spec 26499 26163 26500
spec 26495 26174 26501
subst 26354 26427 26359 26492 26502
subst 26354 26359 26283 26425 26503
refl 26350
law 26505
subst 26353 26349 26283 26504 26506
+ 26186 1
+ 26177 26493
= 26508 26509
+ 26313 5
+ 26511 1
= 26512 26314
all 26513
spec 23 26157 3567
spec 26514 26164 26515
spec 26510 26174 26516
subst 26279 26350 26284 26507 26517
subst 26279 26284 26205 26348 26518
refl 26275
law 26520
subst 26278 26274 26205 26519 26521
+ 26187 1
+ 23974 26508
= 26523 26524
+ 26238 5
+ 26526 1
= 26527 26239
all 26528
spec 23 26154 3567
spec 26529 26165 26530
spec 26525 26174 26531
subst 26201 26275 26206 26522 26532
subst 26201 26206 26170 26273 26533
+ 26166 25506
+ 26187 25513
= 26536 26523
= 25513 1
+ 5100 26152
* 7054 26539
+ 26188 26196
* 7056 26541
= 26542 1
+ 26146 26150
+ 26539 26544
+ 26190 26193
+ 26541 26546
= 26547 1
+ 26152 26544
+ 5100 26549
+ 26196 26546
+ 26188 26551
= 26552 26217
= 26551 1
+ 26152 26150
+ 26146 26555
+ 26196 26193
+ 26190 26557
= 26558 26224
+ 1 26196
= 26233 26560
spec 15 26152 3567
spec 26561 26150 26562
refl 26556
law 26564
subst 26559 26555 26172 26563 26565
+ 26196 26224
+ 26190 26233
= 26567 26568
* 379 705
* 112 26570
* 17 26571
+ 26572 8
+ 26572 1
+ 5 26574
= 26573 26575
all 26576
spec 34 26152 3567
spec 26577 26146 26578
spec 26569 26150 26579
subst 26554 26556 26173 26566 26580
refl 26550
law 26582
subst 26553 26549 26173 26581 26583
+ 26541 1
+ 26188 26233
= 26585 26586
* 17 26144
+ 26588 5
+ 26589 1
+ 26588 8
= 26590 26591
all 26592
spec 23 5100 3567
spec 26593 26152 26594
spec 26587 26544 26595
subst 26548 26550 26174 26584 26596
* 51 26539
* 379 26539
+ 26598 26599
* 51 26541
* 527 26541
+ 26601 26602
= 26603 1
+ 26539 26599
+ 26541 26602
= 26606 26585
= 26602 1
* 379 5100
* 379 26152
+ 26609 26610
* 527 26188
* 527 26196
+ 26612 26613
= 26614 1
+ 26146 26610
+ 26190 26613
= 26617 26224
= 26613 1
* 379 26151
* 1 26620
* 527 26195
* 5 26622
= 26623 59
= 26622 1
* 379 25561
* 5 26626
* 527 26194
* 17 26628
= 26629 70
= 26628 1
* 26144 527
* 26161 1
* 127 23962
= 26633 26634
* 24007 1
* 379 59
= 26636 26637
all 26638
spec 86 112 3567
spec 26639 379 26640
spec 26635 527 26641
* 379 112
* 26643 527
* 527 127
* 26645 534
= 26646 24481
spec 23988 112 23989
refl 26644
law 26649
subst 26647 26643 26144 26648 26650
= 1 26646
* 26645 1
* 127 1
* 527 26654
= 26653 26655
spec 24024 112 24025
spec 26656 527 26657
subst 26652 26644 26626 26658 26650
subst 26631 26644 26632 26651 26659
subst 26631 26632 26148 26642 26660
refl 26627
law 26662
subst 26630 26626 26148 26661 26663
* 23994 25561
spec 23999 25561 24005
* 24007 25561
* 24009 26194
* 1 26194
= 26668 26669
refl 26667
law 26671
subst 26670 24007 23994 24012 26672
= 1 26668
spec 24019 25561 24026
subst 26674 26667 26620 26675 26672
subst 26625 26667 26665 26673 26676
subst 26625 26665 26627 26666 26677
subst 26625 26627 26149 26664 26678
refl 26621
law 26680
subst 26624 26620 26149 26679 26681
* 1 379
* 26683 26151
* 24501 1
* 5 23962
= 26685 26686
spec 85 379 5107
spec 26687 26151 26688
* 379 1
* 26690 26151
* 24509 26195
* 1 26195
= 26692 26693
spec 23988 1 23989
refl 26691
law 26696
subst 26694 26690 26683 26695 26697
= 1 26692
* 24509 1
* 527 59
= 26700 26701
spec 24024 1 24025
spec 26702 26151 26703
subst 26699 26691 26610 26704 26697
subst 26619 26691 26684 26698 26705
subst 26619 26684 26621 26689 26706
subst 26619 26621 26150 26682 26707
refl 26616
law 26709
subst 26618 26610 26150 26708 26710
+ 1 26613
= 26614 26712
= 26612 1
* 379 5099
* 1 26715
* 527 17596
* 5 26717
= 26718 59
= 26717 1
* 5 26643
* 17 26645
= 26722 70
refl 26721
law 26724
subst 26723 26643 26144 26648 26725
* 23994 112
spec 23999 112 24005
* 24007 112
* 24009 127
= 26730 5110
refl 26729
law 26732
subst 26731 24007 23994 24012 26733
= 1 26730
spec 24019 112 24026
subst 26735 26729 26715 26736 26733
subst 26720 26729 26727 26734 26737
subst 26720 26727 26721 26728 26738
subst 26720 26721 26145 26726 26739
refl 26716
law 26741
subst 26719 26715 26145 26740 26742
* 26683 5099
spec 26687 5099 26688
* 26690 5099
* 24509 17596
* 1 17596
= 26747 26748
refl 26746
law 26750
subst 26749 26690 26683 26695 26751
= 1 26747
spec 26702 5099 26703
subst 26753 26746 26609 26754 26751
subst 26714 26746 26744 26752 26755
subst 26714 26744 26716 26745 26756
subst 26714 26716 26146 26743 26757
refl 26611
law 26759
subst 26713 26609 26146 26758 26760
subst 26615 26616 26544 26711 26761
* 527 26217
+ 26612 23962
= 26763 26764
* 534 8
+ 24020 23961
= 26766 26767
all 26768
spec 74 379 3567
spec 26769 5100 26770
spec 26765 26152 26771
subst 26608 26611 26544 26762 26772
refl 26605
law 26774
subst 26607 26599 26544 26773 26775
+ 1 26602
= 26603 26777
= 26601 1
* 51 5100
* 51 26152
+ 26780 26781
* 51 26188
* 51 26196
+ 26783 26784
= 26785 1
+ 5100 26781
+ 26188 26784
= 26788 26217
spec 56 26152 3567
refl 26787
law 26791
subst 26789 26781 26152 26790 26792
+ 1 26784
= 26785 26794
spec 56 5100 3567
refl 26782
law 26797
subst 26795 26780 5100 26796 26798
subst 26786 26787 26539 26793 26799
* 51 26217
+ 26783 55
= 26801 26802
* 51 8
+ 734 55
= 26804 26805
all 26806
spec 74 51 3567
spec 26807 5100 26808
spec 26803 26152 26809
subst 26779 26782 26539 26800 26810
refl 26600
law 26812
subst 26778 26598 26539 26811 26813
subst 26604 26605 26545 26776 26814
spec 25703 26539 25704
subst 26543 26600 26545 26815 26816
subst 26543 26545 26174 26597 26817
* 7054 25505
* 7056 25512
= 26820 25701
= 25512 1
* 1 24501
+ 64 26823
* 26824 112
* 5 24503
+ 4790 26826
* 26827 127
= 26828 1
* 26823 112
+ 4199 26830
* 26826 127
+ 4791 26832
= 26833 1
+ 5100 26830
+ 26188 26832
= 26836 26217
= 26832 1
* 24501 112
* 1 26839
* 24503 127
* 5 26841
= 26842 59
= 26841 1
* 5 23984
* 534 127
* 17 26846
= 26847 70
spec 24495 112 24496
refl 26845
law 26850
subst 26848 23984 25561 26849 26851
spec 24506 112 24507
subst 26844 26845 26151 26852 26853
refl 26840
law 26855
subst 26843 26839 26151 26854 26856
* 26826 1
* 5 24504
= 26858 26859
spec 85 24501 5107
spec 26860 112 26861
subst 26838 26840 26152 26857 26862
refl 26835
law 26864
subst 26837 26830 26152 26863 26865
+ 1 26832
= 26833 26867
refl 26831
law 26869
subst 26868 4199 5100 5109 26870
subst 26834 26835 26539 26866 26871
* 26827 1
+ 5104 26858
= 26873 26874
+ 23979 5
* 26876 1
+ 24040 59
= 26877 26878
all 26879
spec 80 64 3567
spec 26880 26823 26881
spec 26875 112 26882
subst 26829 26831 26539 26872 26883
= 25512 5110
= 25511 1
+ 5 24501
* 26887 1
+ 17 24503
* 26889 5
= 26890 1
+ 59 26685
* 24503 5
+ 69 26893
= 26894 1
+ 64 26685
+ 4790 26893
= 26897 17591
= 26893 1
* 5 23987
* 5 534
* 17 26901
= 26902 1
* 64 527
spec 5106 527 5108
* 69 534
= 26906 24481
refl 3657
law 26908
subst 26907 59 64 5115 26909
= 1 26906
spec 24003 1 24004
spec 84 527 26912
subst 26911 3657 26900 26913 26909
subst 26903 3657 26904 26910 26914
subst 26903 26904 26823 26905 26915
* 17 24020
= 26917 70
spec 24495 1 24496
refl 26686
law 26920
subst 26918 23962 23987 26919 26921
spec 24506 1 24507
subst 26899 26686 26900 26922 26923
subst 26899 26900 26823 26916 26924
refl 26896
law 26926
subst 26898 26685 26823 26925 26927
+ 1 26893
= 26894 26929
refl 26892
law 26931
subst 26930 59 64 5115 26932
subst 26895 26896 26824 26928 26933
* 26889 1
+ 70 24504
= 26935 26936
spec 17758 24501 17759
spec 26937 1 26938
subst 26891 26892 26824 26934 26939
= 25511 64
= 24791 1
* 7056 5
* 25327 17
= 26944 1
+ 734 24509
+ 5827 24511
= 26947 1
+ 5 24509
+ 17 24511
= 26950 25
refl 26949
law 26952
subst 26951 24509 24501 24514 26953
+ 1 24511
= 26947 26955
spec 56 5 3567
refl 26946
law 26958
subst 26956 734 5 26957 26959
subst 26948 26949 26887 26954 26960
spec 25737 5 25738
subst 26945 26946 26887 26961 26962
= 24791 5112
refl 973
law 26965
subst 26964 844 7056 25358 26966
subst 26942 26943 26887 26963 26967
refl 25504
law 26969
subst 26941 973 26887 26968 26970
subst 26886 26888 26824 26940 26971
subst 26885 25504 26824 26972 26139
subst 26822 26825 26539 26884 26973
refl 26819
law 26975
subst 26821 25505 26539 26974 26976
* 1 25512
= 25513 26978
refl 25506
law 26980
subst 26979 578 7054 7092 26981
subst 26538 26819 26540 26977 26982
subst 26538 26540 26174 26818 26983
refl 26535
law 26985
subst 26537 25506 26174 26984 26986
+ 1 25513
= 25514 26988
= 25510 1
+ 26154 26157
* 7056 26991
+ 23974 26177
* 25327 26993
= 26994 1
+ 26991 26164
+ 26993 1
+ 23974 26309
= 26997 26998
spec 26529 26157 26530
spec 26999 26164 27000
* 51 26991
* 527 26991
+ 27002 27003
* 51 26993
* 534 26993
+ 27005 27006
= 27007 1
+ 26991 27003
+ 26993 27006
= 27010 26997
= 27006 1
+ 26163 26160
spec 26451 26160 26452
* 527 26154
* 527 26157
+ 27015 27016
* 534 23974
* 534 26177
+ 27018 27019
= 27020 1
+ 26163 27016
+ 26184 27019
= 27023 26449
= 27019 1
* 527 26156
* 1 27026
* 534 26176
* 5 27028
= 27029 59
= 27028 1
* 527 26155
* 5 27032
* 534 26147
* 17 27034
= 27035 70
= 27034 1
* 127 18812
* 534 527
* 379 27039
= 27040 26690
spec 24495 379 24496
refl 27038
law 27043
subst 27041 18812 26147 27042 27044
* 26161 379
* 26182 1
* 379 23961
= 27047 27048
all 26702
spec 86 127 3567
spec 27050 527 27051
spec 27049 379 27052
* 26645 379
* 534 379
* 27055 527
= 27056 23987
spec 24495 127 24496
refl 27054
law 27059
subst 27057 26645 26161 27058 27060
= 1 27056
* 27055 1
* 534 26690
= 27063 27064
spec 24526 127 24527
spec 27065 379 27066
subst 27062 27054 27032 27067 27060
subst 27037 27054 27046 27061 27068
subst 27037 27046 27038 27053 27069
subst 27037 27038 26158 27045 27070
refl 27033
law 27072
subst 27036 27032 26158 27071 27073
* 24501 26155
spec 24506 26155 24507
* 24509 26155
* 24511 26147
* 1 26147
= 27078 27079
refl 27077
law 27081
subst 27080 24509 24501 24514 27082
= 1 27078
spec 24521 26155 24528
subst 27084 27077 27026 27085 27082
subst 27031 27077 27075 27083 27086
subst 27031 27075 27033 27076 27087
subst 27031 27033 26159 27074 27088
refl 27027
law 27090
subst 27030 27026 26159 27089 27091
* 23987 26156
* 26901 1
* 5 23961
= 27094 27095
spec 85 527 5107
spec 27096 26156 27097
* 23962 26156
* 24020 26176
* 1 26176
= 27100 27101
refl 27099
law 27103
subst 27102 23962 23987 26919 27104
= 1 27100
spec 24526 1 24527
spec 24023 26156 27107
subst 27106 27099 27016 27108 27104
subst 27025 27099 27093 27105 27109
subst 27025 27093 27027 27098 27110
subst 27025 27027 26160 27092 27111
refl 27022
law 27113
subst 27024 27016 26160 27112 27114
+ 1 27019
= 27020 27116
= 27018 1
* 527 26153
* 1 27119
* 534 23973
* 5 27121
= 27122 59
= 27121 1
* 5 26645
* 17 27055
= 27126 70
refl 27125
law 27128
subst 27127 26645 26161 27058 27129
* 24501 127
spec 24506 127 24507
* 24509 127
* 24511 379
= 27134 26683
refl 27133
law 27136
subst 27135 24509 24501 24514 27137
= 1 27134
spec 24521 127 24528
subst 27139 27133 27119 27140 27137
subst 27124 27133 27131 27138 27141
subst 27124 27131 27125 27132 27142
subst 27124 27125 26162 27130 27143
refl 27120
law 27145
subst 27123 27119 26162 27144 27146
* 23987 26153
spec 27096 26153 27097
* 23962 26153
* 24020 23973
* 1 23973
= 27151 27152
refl 27150
law 27154
subst 27153 23962 23987 26919 27155
= 1 27151
spec 24023 26153 27107
subst 27157 27150 27015 27158 27155
subst 27118 27150 27148 27156 27159
subst 27118 27148 27120 27149 27160
subst 27118 27120 26163 27147 27161
refl 27017
law 27163
subst 27117 27015 26163 27162 27164
subst 27021 27022 27013 27115 27165
* 534 26235
+ 27018 23961
= 27167 27168
* 705 8
* 705 1
+ 24522 27171
= 27170 27172
all 27173
spec 74 527 3567
spec 27174 26154 27175
spec 27169 26157 27176
subst 27012 27017 27013 27166 27177
subst 27012 27013 26164 27014 27178
refl 27009
law 27180
subst 27011 27003 26164 27179 27181
+ 1 27006
= 27007 27183
= 27005 1
* 51 26154
* 51 26157
+ 27186 27187
* 51 23974
* 51 26177
+ 27189 27190
= 27191 1
+ 26154 27187
+ 23974 27190
= 27194 26235
spec 56 26157 3567
refl 27193
law 27197
subst 27195 27187 26157 27196 27198
+ 1 27190
= 27191 27200
spec 56 26154 3567
refl 27188
law 27203
subst 27201 27186 26154 27202 27204
subst 27192 27193 26991 27199 27205
* 51 26235
+ 27189 55
= 27207 27208
spec 26807 26154 26808
spec 27209 26157 27210
subst 27185 27188 26991 27206 27211
refl 27004
law 27213
subst 27184 27002 26991 27212 27214
subst 27008 27009 26996 27182 27215
spec 25737 26991 25738
subst 26995 27004 26996 27216 27217
subst 26995 26996 26166 27001 27218
* 7056 25502
* 25327 25509
= 27221 25735
= 25509 1
* 1 23994
+ 64 27224
* 27225 127
+ 4790 24477
* 27227 379
= 27228 1
* 64 127
* 27224 127
+ 27230 27231
* 24477 379
+ 24039 27233
= 27234 1
+ 26154 27231
+ 23974 27233
= 27237 26235
= 27233 1
* 23994 127
* 1 27240
* 23996 379
* 5 27242
= 27243 59
= 27242 1
* 5 18873
* 17 18812
= 27247 70
spec 23988 127 23989
refl 27246
law 27250
subst 27248 18873 26155 27249 27251
spec 23999 127 24005
subst 27245 27246 26156 27252 27253
refl 27241
law 27255
subst 27244 27240 26156 27254 27256
* 24477 1
* 5 23997
= 27258 27259
spec 85 23994 5107
spec 27260 127 27261
subst 27239 27241 26157 27257 27262
refl 27236
law 27264
subst 27238 27231 26157 27263 27265
+ 1 27233
= 27234 27267
spec 5106 127 5108
refl 27232
law 27270
subst 27268 27230 26154 27269 27271
subst 27235 27236 26991 27266 27272
* 27227 1
+ 5104 27258
= 27274 27275
spec 26880 27224 26881
spec 27276 127 27277
subst 27229 27232 26991 27273 27278
= 25509 26683
= 25508 1
+ 1 26683
* 5 27282
* 17 26887
= 27284 1
* 5 26683
+ 59 27286
* 17 24501
+ 69 27288
= 27289 1
+ 64 27286
+ 4790 27288
= 27292 17591
= 27288 1
* 64 379
spec 5106 379 5108
= 23966 23987
refl 1539
law 27298
subst 27297 59 64 5115 27299
= 1 23966
spec 84 379 26912
subst 27301 1539 27286 27302 27299
subst 27294 1539 27295 27300 27303
subst 27294 27295 27224 27296 27304
refl 27291
law 27306
subst 27293 27286 27224 27305 27307
+ 1 27288
= 27289 27309
refl 27287
law 27311
subst 27310 59 64 5115 27312
subst 27290 27291 27225 27308 27313
* 112 8
+ 148 253
= 27315 27316
all 27317
spec 74 5 3567
spec 27318 1 27319
spec 72 26683 27320
subst 27285 27287 27225 27314 27321
= 25508 70
= 973 1
* 7054 1
= 26943 1
+ 55 26690
= 26946 1
+ 1 26690
= 26949 8
refl 27329
law 27331
subst 27330 26690 26683 26695 27332
+ 1 24509
= 26946 27334
refl 27327
law 27336
subst 27335 55 1 13825 27337
subst 27328 27329 27282 27333 27338
spec 25703 1 25704
subst 27326 27327 27282 27339 27340
= 973 64
refl 24788
law 27343
subst 27342 578 7054 7092 27344
subst 27324 27325 27282 27341 27345
refl 25501
law 27347
subst 27323 24788 27282 27346 27348
subst 27281 27283 27225 27322 27349
subst 27280 25501 27225 27350 25888
subst 27223 27226 26991 27279 27351
refl 27220
law 27353
subst 27222 25502 26991 27352 27354
* 1 25509
= 25510 27356
refl 25503
law 27358
subst 27357 844 7056 25358 27359
subst 26990 27220 26992 27355 27360
subst 26990 26992 26166 27219 27361
refl 25507
law 27363
subst 26989 25503 26166 27362 27364
subst 25515 26535 26175 26987 27365
subst 25515 26175 26170 26534 27366
subst 26171 25507 26170 27367 27364
* 5 26147
* 1 27369
+ 27370 26823
+ 27224 27371
+ 64 27372
* 27373 3332
* 17 26178
* 5 27375
+ 27376 26826
+ 24477 27377
+ 4790 27378
* 27379 4201
= 27380 1
+ 5100 26154
+ 27382 26204
+ 26188 23974
+ 27384 26209
= 27385 1
+ 27384 1
= 27387 26269
spec 26593 26154 26594
spec 27388 26204 27389
subst 27386 26214 26170 26267 27390
* 64 3332
* 27372 3332
+ 27392 27393
* 4790 4201
* 27378 4201
+ 27395 27396
= 27397 1
+ 27382 27393
+ 27384 27396
= 27400 27387
= 27396 1
+ 26146 26157
+ 27403 26281
+ 26190 26177
+ 27405 26286
= 27406 1
+ 27405 1
= 27408 26335
* 112 26182
* 17 27410
+ 27411 5
+ 27412 1
+ 27411 8
= 27413 27414
all 27415
spec 23 26146 3567
spec 27416 26157 27417
spec 27409 26281 27418
subst 27407 26298 26204 26333 27419
* 27224 3332
* 27371 3332
+ 27421 27422
* 24477 4201
* 27377 4201
+ 27424 27425
= 27426 1
+ 27403 27422
+ 27405 27425
= 27429 27408
= 27425 1
+ 26150 26160
+ 27432 26355
+ 26193 26181
+ 27434 26360
= 27435 1
+ 27434 1
= 27437 26403
* 379 26387
* 112 27439
* 17 27440
+ 27441 5
+ 27442 1
+ 27441 8
= 27443 27444
all 27445
spec 23 26150 3567
spec 27446 26160 27447
spec 27438 26355 27448
subst 27436 26379 26281 26401 27449
* 27370 3332
* 26823 3332
+ 27451 27452
* 27376 4201
* 26826 4201
+ 27454 27455
= 27456 1
+ 27432 27452
+ 27434 27455
= 27459 27437
= 27455 1
* 26823 127
+ 26830 27462
* 26826 379
+ 26832 27464
= 27465 1
+ 26152 27462
+ 26196 27464
= 27468 26233
= 27464 1
* 1 27131
* 24503 379
* 5 27472
= 27473 59
= 27472 1
subst 27475 27125 26162 27130 27132
refl 27471
law 27477
subst 27474 27131 26162 27476 27478
spec 26860 127 26861
subst 27470 27471 26163 27479 27480
refl 27467
law 27482
subst 27469 27462 26163 27481 27483
+ 1 27464
= 27465 27485
refl 27463
law 27487
subst 27486 26830 26152 26863 27488
subst 27466 27467 26355 27484 27489
* 26826 128
+ 26832 26858
= 27491 27492
* 112 705
* 17 27494
* 27495 8
* 27495 5
* 27495 1
+ 27497 27498
= 27496 27499
all 27500
spec 74 26823 3567
spec 27501 112 27502
spec 27493 127 27503
subst 27461 27463 26355 27490 27504
refl 27458
law 27506
subst 27460 27452 26355 27505 27507
+ 1 27455
= 27456 27509
= 27454 1
* 27370 112
* 27370 127
+ 27512 27513
* 27376 127
* 27376 379
+ 27515 27516
= 27517 1
+ 26150 27513
+ 26193 27516
= 27520 26231
= 27516 1
* 27369 127
* 1 27523
* 27375 379
* 5 27525
= 27526 59
= 27525 1
* 26147 127
* 5 27529
* 26178 379
* 17 27531
= 27532 70
= 27531 1
* 379 26161
* 527 26182
= 27536 1
* 26155 527
* 26147 1
* 379 23962
= 27539 27540
spec 27050 379 27051
spec 27541 527 27542
* 18873 527
* 18812 534
= 27545 24481
refl 27544
law 27547
subst 27546 18873 26155 27249 27548
= 1 27545
* 18812 1
* 527 26690
= 27551 27552
spec 24024 127 24025
spec 27553 527 27554
subst 27550 27544 27535 27555 27548
subst 27537 27544 27538 27549 27556
subst 27537 27538 26158 27543 27557
* 379 26645
* 527 27055
= 27560 23962
refl 27559
law 27562
subst 27561 26645 26161 27058 27563
* 26178 1
* 527 23961
= 27565 27566
spec 24024 527 24025
spec 27567 127 27568
subst 27534 27559 27535 27564 27569
subst 27534 27535 26158 27558 27570
refl 27530
law 27572
subst 27533 27529 26158 27571 27573
* 27375 1
* 17 27565
= 27575 27576
spec 24003 26147 24004
spec 27577 127 27578
subst 27528 27530 26159 27574 27579
refl 27524
law 27581
subst 27527 27523 26159 27580 27582
* 27376 1
* 5 27575
= 27584 27585
spec 85 27369 5107
spec 27586 127 27587
subst 27522 27524 26160 27583 27588
refl 27519
law 27590
subst 27521 27513 26160 27589 27591
+ 1 27516
= 27517 27593
= 27515 1
* 27369 112
* 1 27596
* 27375 127
* 5 27598
= 27599 59
= 27598 1
* 26147 112
* 5 27602
* 26178 127
* 17 27604
= 27605 70
= 27604 1
* 379 23984
* 527 26846
= 27609 23962
refl 27608
law 27611
subst 27610 23984 25561 26849 27612
spec 27567 112 27568
subst 27607 27608 26626 27613 27614
subst 27607 26626 26148 26661 27615
refl 27603
law 27617
subst 27606 27602 26148 27616 27618
spec 27577 112 27578
subst 27601 27603 26149 27619 27620
refl 27597
law 27622
subst 27600 27596 26149 27621 27623
spec 27586 112 27587
subst 27595 27597 26150 27624 27625
refl 27514
law 27627
subst 27594 27512 26150 27626 27628
subst 27518 27519 27432 27592 27629
* 27376 128
+ 27515 27584
= 27631 27632
* 112 26387
* 17 27634
* 27635 8
* 27635 5
* 27635 1
+ 27637 27638
= 27636 27639
all 27640
spec 74 27370 3567
spec 27641 112 27642
spec 27633 127 27643
subst 27511 27514 27432 27630 27644
refl 27453
law 27646
subst 27510 27451 27432 27645 27647
subst 27457 27458 27433 27508 27648
* 27377 1
+ 27584 26858
= 27650 27651
+ 27635 5
* 27653 1
+ 27638 59
= 27654 27655
all 27656
spec 80 27370 3567
spec 27657 26823 27658
spec 27652 3332 27659
subst 27431 27453 27433 27649 27660
subst 27431 27433 26281 27450 27661
refl 27428
law 27663
subst 27430 27422 26281 27662 27664
+ 1 27425
= 27426 27666
= 27424 1
* 27224 112
+ 27669 27231
* 24477 127
+ 27671 27233
= 27672 1
+ 26146 27231
+ 26190 27233
= 27675 26224
refl 27674
law 27677
subst 27676 27231 26157 27263 27678
= 27672 27267
= 27671 1
* 1 26727
* 23996 127
* 5 27683
= 27684 59
= 27683 1
subst 27686 26721 26145 26726 26728
refl 27682
law 27688
subst 27685 26727 26145 27687 27689
spec 27260 112 27261
subst 27681 27682 26146 27690 27691
refl 27670
law 27693
subst 27680 27669 26146 27692 27694
subst 27673 27674 27403 27679 27695
* 24477 128
+ 27671 27258
= 27697 27698
* 17 25629
* 27700 8
* 27700 5
* 27700 1
+ 27702 27703
= 27701 27704
all 27705
spec 74 27224 3567
spec 27706 112 27707
spec 27699 127 27708
subst 27668 27670 27403 27696 27709
refl 27423
law 27711
subst 27667 27421 27403 27710 27712
subst 27427 27428 27404 27665 27713
* 27378 1
+ 27258 27650
= 27715 27716
+ 27700 5
* 27718 1
+ 27703 59
= 27719 27720
all 27721
spec 80 27224 3567
spec 27722 27371 27723
spec 27717 3332 27724
subst 27402 27423 27404 27714 27725
subst 27402 27404 26204 27420 27726
refl 27399
law 27728
subst 27401 27393 26204 27727 27729
+ 1 27396
= 27397 27731
= 27395 1
+ 4199 27230
+ 4791 24039
= 27735 1
+ 5100 27230
+ 26188 24039
= 27738 26217
refl 27737
law 27740
subst 27739 27230 26154 27269 27741
+ 1 24039
= 27735 27743
refl 27734
law 27745
subst 27744 4199 5100 5109 27746
subst 27736 27737 27382 27742 27747
* 4790 128
+ 4791 5104
= 27749 27750
* 23979 8
* 23979 5
+ 27753 24040
= 27752 27754
all 27755
spec 74 64 3567
spec 27756 112 27757
spec 27751 127 27758
subst 27733 27734 27382 27748 27759
refl 27394
law 27761
subst 27732 27392 27382 27760 27762
subst 27398 27399 27383 27730 27763
* 27379 1
+ 5104 27715
= 27765 27766
spec 26880 27372 26881
spec 27767 3332 27768
subst 27381 27394 27383 27764 27769
subst 27381 27383 26170 27391 27770
* 27373 892
* 27379 1686
= 27773 27765
+ 1 379
= 2083 27775
spec 15 127 3567
spec 27776 112 27777
refl 27772
law 27779
subst 27774 892 3332 27778 27780
* 1 1686
= 25499 27782
= 25498 1
* 26887 27282
* 26889 26887
= 27786 1
+ 27225 27371
+ 27227 1
+ 24477 1
+ 4790 27790
= 27789 27791
+ 26876 1
+ 23979 8
= 27793 27794
all 27795
spec 23 64 3567
spec 27796 27224 27797
spec 27792 27371 27798
* 24501 27282
+ 27283 27800
* 24503 26887
+ 27284 27802
= 27803 1
+ 27225 27800
+ 27227 27802
= 27806 27789
= 27802 1
+ 26823 27370
+ 26826 1
+ 1 26826
= 27810 27811
spec 15 26823 3567
spec 27812 27370 27813
* 24501 26683
+ 26685 27815
* 24503 24501
+ 26893 27817
= 27818 1
+ 26823 27815
+ 26826 27817
= 27821 27810
= 27817 1
* 5 27079
* 5 26178
* 17 27825
= 27826 1
* 64 26147
spec 5106 26147 5108
* 59 26147
* 69 26178
* 1 26178
= 27831 27832
refl 27830
law 27834
subst 27833 59 64 5115 27835
= 1 27831
spec 84 26147 26912
subst 27837 27830 27824 27838 27835
subst 27827 27830 27828 27836 27839
subst 27827 27828 27370 27829 27840
* 527 26683
* 5 27842
* 534 24501
* 17 27844
= 27845 70
= 27844 1
* 1 18812
* 5 27039
= 27849 59
refl 27848
law 27851
subst 27850 18812 26147 27042 27852
* 23987 379
spec 27096 379 27097
* 23962 379
* 24020 527
= 27857 23987
refl 27856
law 27859
subst 27858 23962 23987 26919 27860
= 1 27857
spec 24023 379 27107
subst 27862 27856 27842 27863 27860
subst 27847 27856 27854 27861 27864
subst 27847 27854 27848 27855 27865
subst 27847 27848 27079 27853 27866
refl 27843
law 27868
subst 27846 27842 27079 27867 27869
spec 24506 26683 24507
subst 27823 27843 27824 27870 27871
subst 27823 27824 27370 27841 27872
refl 27820
law 27874
subst 27822 27815 27370 27873 27875
+ 1 27817
= 27818 27877
refl 27816
law 27879
subst 27878 26685 26823 26925 27880
subst 27819 27820 27809 27876 27881
* 24503 8
+ 26893 24504
= 27883 27884
* 27494 8
* 27494 5
* 27494 1
+ 27887 27888
= 27886 27889
all 27890
spec 74 24501 3567
spec 27891 1 27892
spec 27885 26683 27893
subst 27808 27816 27809 27882 27894
subst 27808 27809 27371 27814 27895
refl 27805
law 27897
subst 27807 27800 27371 27896 27898
+ 1 27802
= 27803 27900
refl 27801
law 27902
subst 27901 27283 27225 27322 27903
subst 27804 27805 27788 27899 27904
spec 26937 27282 26938
subst 27787 27801 27788 27905 27906
subst 27787 27788 27373 27799 27907
* 26887 24788
* 26889 973
= 27910 26935
refl 27909
law 27912
subst 27911 24788 27282 27346 27913
* 1 973
= 25498 27915
refl 24789
law 27917
subst 27916 973 26887 26968 27918
subst 27784 27909 27785 27914 27919
subst 27784 27785 27373 27908 27920
refl 24790
law 27922
subst 27783 24789 27373 27921 27923
subst 25500 27772 27374 27781 27924
subst 25500 27374 26170 27771 27925
subst 25500 26170 25507 27368 27926
subst 25500 25507 24791 26143 27927
mp 24792 25497 27928
mp 24787 3567 27929
intro 27930
gen 27931
mp 23902 23903 27932
intro 27933
dne 27934
mp 24756 3567 27935
intro 27936
gen 27937
mp 23902 23903 27938
intro 27939
dne 27940
mp 24731 3567 27941
intro 27942
gen 27943
mp 23902 23903 27944
intro 27945
dne 27946
intro 27947
intro 27948
intro 27949
gen 27950
gen 27951
gen 27952
gen 27953
gen 27954
mp 1724 24706 27955
intro 27956
mp 1211 3567 3567
intro 27958
intro 27959
mp 1213 3567 27960
intro 27961
dne 27962
spec 1106 112 3567
mp 1034 27964 3567
intro 27965
mp 1108 27963 27966
= 23970 112
= 23971 127
* 18628 534
= 27970 379
* 18873 705
= 27972 527
* 18812 794
= 27974 1
= 4375 1122
imp 27976 89
all 27977
imp 27978 89
+ 1127 794
= 17 27980
imp 27981 89
all 27982
imp 27983 89
imp 27984 89
imp 27979 27985
imp 27986 89
imp 27987 89
imp 1118 27988
imp 27989 89
imp 27990 89
imp 748 27991
imp 27992 89
imp 27993 89
all 27994
imp 27995 89
imp 27996 89
all 27997
imp 27998 89
= 3246 4273
imp 28000 89
all 28001
imp 28002 89
+ 4278 894
= 17 28004
imp 28005 89
all 28006
imp 28007 89
imp 28008 89
imp 28003 28009
imp 28010 89
imp 28011 89
imp 4271 28012
imp 28013 89
imp 28014 89
imp 748 28015
imp 28016 89
imp 28017 89
all 28018
imp 28019 89
imp 28020 89
all 28021
imp 28022 89
= 680 4273
imp 28024 89
all 28025
imp 28026 89
+ 4278 112
= 17 28028
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
imp 28027 28033
imp 28034 89
imp 28035 89
imp 4271 28036
imp 28037 89
imp 28038 89
imp 748 28039
imp 28040 89
imp 28041 89
all 28042
imp 28043 89
imp 28044 89
all 28045
imp 28046 89
= 534 1
imp 28047 28048
imp 28023 28049
= 680 4397
imp 28051 89
all 28052
imp 28053 89
+ 4402 112
= 17 28055
imp 28056 89
all 28057
imp 28058 89
imp 28059 89
imp 28054 28060
imp 28061 89
imp 28062 89
imp 4395 28063
imp 28064 89
imp 28065 89
imp 748 28066
imp 28067 89
imp 28068 89
all 28069
imp 28070 89
imp 28071 89
all 28072
imp 28073 89
imp 28074 104
imp 4619 28075
all 28076
spec 1441 894 3567
spec 28077 527 28078
spec 28050 17 28079
mp 27999 28080 3567
mp 1147 28081 3567
refl 527
law 28083
subst 21258 527 17 28082 28084
* 26683 794
= 28086 112
= 1 527
= 4254 1159
imp 28089 89
all 28090
imp 28091 89
+ 1164 705
= 17 28093
imp 28094 89
all 28095
imp 28096 89
imp 28097 89
imp 28092 28098
imp 28099 89
imp 28100 89
imp 1155 28101
imp 28102 89
imp 28103 89
imp 748 28104
imp 28105 89
imp 28106 89
all 28107
imp 28108 89
imp 28109 89
all 28110
imp 28111 89
= 680 1122
imp 28113 89
all 28114
imp 28115 89
+ 1127 112
= 17 28117
imp 28118 89
all 28119
imp 28120 89
imp 28121 89
imp 28116 28122
imp 28123 89
imp 28124 89
imp 1118 28125
imp 28126 89
imp 28127 89
imp 748 28128
imp 28129 89
imp 28130 89
all 28131
imp 28132 89
imp 28133 89
all 28134
imp 28135 89
= 527 1
imp 28136 28137
imp 27999 28138
imp 28047 104
imp 4545 28140
all 28141
spec 1441 794 3567
spec 28142 379 28143
spec 28139 5 28144
mp 28112 28145 3567
mp 1184 28146 3567
refl 379
law 28148
subst 28088 379 5 28147 28149
* 70 794
= 28151 112
= 1097 1513
imp 28153 89
all 28154
imp 28155 89
+ 1518 534
= 17 28157
imp 28158 89
all 28159
imp 28160 89
imp 28161 89
imp 28156 28162
imp 28163 89
imp 28164 89
imp 1510 28165
imp 28166 89
imp 28167 89
imp 748 28168
imp 28169 89
imp 28170 89
all 28171
imp 28172 89
imp 28173 89
all 28174
imp 28175 89
= 4254 1478
imp 28177 89
all 28178
imp 28179 89
+ 1483 705
= 17 28181
imp 28182 89
all 28183
imp 28184 89
imp 28185 89
imp 28180 28186
imp 28187 89
imp 28188 89
imp 1475 28189
imp 28190 89
imp 28191 89
imp 748 28192
imp 28193 89
imp 28194 89
all 28195
imp 28196 89
imp 28197 89
all 28198
imp 28199 89
imp 4508 19571
imp 28200 28201
= 680 1159
imp 28203 89
all 28204
imp 28205 89
+ 1164 112
= 17 28207
imp 28208 89
all 28209
imp 28210 89
imp 28211 89
imp 28206 28212
imp 28213 89
imp 28214 89
imp 1155 28215
imp 28216 89
imp 28217 89
imp 748 28218
imp 28219 89
imp 28220 89
all 28221
imp 28222 89
imp 28223 89
all 28224
imp 28225 89
imp 28226 104
imp 1184 28227
all 28228
spec 1441 534 3567
spec 28229 127 28230
spec 28202 1 28231
mp 28176 28232 3567
imp 526 772
all 28234
all 28235
* 298 5
s 28237
= 577 28238
imp 28239 89
all 28240
imp 28241 89
* 1 28238
+ 28243 127
= 17 28244
imp 28245 89
all 28246
imp 28247 89
imp 28248 89
imp 28242 28249
imp 28250 89
imp 28251 89
imp 28236 28252
imp 28253 89
imp 28254 89
imp 748 28255
imp 28256 89
imp 28257 89
all 28258
imp 28259 89
imp 28260 89
all 28261
imp 28262 89
+ 794 534
= 1109 28264
+ 1 705
= 16667 28266
= 127 705
imp 28267 28268
= 27775 13
= 379 5
imp 28270 28271
all 28272
spec 46 112 3567
spec 28273 534 28274
spec 28269 794 28275
+ 894 127
= 28277 1
+ 894 705
= 1 28279
refl 28264
law 28281
subst 28280 28264 894 3567 28282
subst 28278 894 28264 28283 3567
mp 28265 28276 28284
subst 28263 112 534 28285 3567
mp 4373 28233 28286
subst 7010 127 1 28287 7012
subst 28152 1 127 28288 3567
subst 28087 5 379 28150 28289
subst 27975 17 527 28085 28290
intro 28291
mp 1186 3567 3567
intro 28293
intro 28294
mp 1188 3567 28295
intro 28296
dne 28297
mp 1186 28292 28298
intro 28299
mp 999 3567 3567
intro 28301
intro 28302
mp 1188 3567 28303
intro 28304
dne 28305
mp 999 28300 28306
intro 28307
mp 1189 3567 3567
intro 28309
intro 28310
mp 1191 3567 28311
intro 28312
dne 28313
mp 1189 28308 28314
intro 28315
mp 1184 3567 3567
intro 28317
intro 28318
mp 1191 3567 28319
intro 28320
dne 28321
mp 1184 28316 28322
intro 28323
mp 1192 3567 3567
intro 28325
intro 28326
mp 1194 3567 28327
intro 28328
dne 28329
mp 1192 28324 28330
intro 28331
mp 1147 3567 3567
intro 28333
intro 28334
mp 1194 3567 28335
intro 28336
dne 28337
mp 1147 28332 28338
intro 28339
mp 1195 3567 3567
intro 28341
intro 28342
mp 1197 3567 28343
intro 28344
dne 28345
mp 1195 28340 28346
intro 28347
mp 1110 3567 3567
intro 28349
intro 28350
mp 1197 3567 28351
intro 28352
dne 28353
mp 1110 28348 28354
intro 28355
mp 1198 28356 3567
mp 27973 3567 28357
intro 28358
gen 28359
mp 1200 3567 28360
intro 28361
dne 28362
mp 27971 3567 28363
intro 28364
gen 28365
mp 1203 3567 28366
intro 28367
dne 28368
mp 27969 3567 28369
intro 28370
gen 28371
mp 1206 3567 28372
intro 28373
dne 28374
mp 27968 3567 28375
intro 28376
gen 28377
mp 1209 27967 28378
intro 28379
dne 28380
intro 28381
intro 28382
intro 28383
intro 28384
intro 28385
gen 28386
gen 28387
gen 28388
gen 28389
gen 28390
gen 28391
gen 28392
mp 1454 27957 28393
intro 28394
imp 24629 7281
imp 28396 89
imp 28397 89
imp 748 28398
imp 28399 89
imp 28400 89
all 28401
imp 28402 89
imp 28403 89
all 28404
imp 28405 89
imp 24640 104
imp 28406 28407
all 28408
all 28409
imp 1441 28410
all 28411
imp 1341 104
imp 1282 28413
all 28414
all 28415
ind 1441
spec 1343 5 3567
mp 1282 28418 3567
subst 3709 51 1 24617 28419
intro 28420
intro 28421
gen 28422
gen 28423
mp 28416 28417 28424
= 17 303
imp 28426 89
imp 999 28427
imp 28428 89
imp 28429 89
all 28430
= 169 903
imp 28432 89
all 28433
imp 28434 89
imp 28435 772
all 28436
all 28437
imp 28438 8784
imp 28439 89
imp 28440 89
imp 748 28441
imp 28442 89
imp 28443 89
all 28444
imp 28445 89
imp 28446 89
all 28447
imp 28448 89
= 5 586
imp 28450 89
imp 4092 28451
imp 28452 89
imp 28453 89
all 28454
imp 28455 89
imp 28449 28456
spec 1412 17 3567
spec 28457 5 28458
mp 28406 28459 3567
= 17 586
imp 28461 89
imp 4092 28462
imp 28463 89
imp 28464 89
all 28465
= 577 3064
imp 28467 89
all 28468
imp 28469 89
+ 3069 127
= 17 28471
imp 28472 89
all 28473
imp 28474 89
imp 28475 89
imp 28470 28476
imp 28477 89
imp 28478 89
imp 28438 28479
imp 28480 89
imp 28481 89
imp 748 28482
imp 28483 89
imp 28484 89
all 28485
imp 28486 89
imp 28487 89
all 28488
imp 28489 89
= 169 1043
imp 28491 89
all 28492
imp 28493 89
imp 28494 772
all 28495
all 28496
imp 28497 18390
imp 28498 89
imp 28499 89
imp 748 28500
imp 28501 89
imp 28502 89
all 28503
imp 28504 89
imp 28505 89
all 28506
imp 28507 89
= 5 24788
imp 28509 89
imp 4878 28510
imp 28511 89
imp 28512 89
all 28513
imp 28514 89
imp 28508 28515
spec 1412 112 3567
spec 28516 5 28517
mp 28490 28518 3567
= 25517 1
mp 28461 3567 3567
intro 28521
intro 28522
mp 28463 3567 28523
intro 28524
dne 28525
subst 9092 17 586 28526 9758
= 25517 24788
imp 4878 3709
imp 930 28529
imp 4252 104
imp 1820 28531
all 28532
spec 28533 5 3567
spec 28530 1 28534
= 112 583
imp 28536 89
imp 965 28537
mp 965 3567 3567
intro 28539
intro 28540
mp 28538 3567 28541
intro 28542
dne 28543
mp 965 28535 28544
mp 4092 3567 3567
intro 28546
intro 28547
mp 28463 3567 28548
intro 28549
dne 28550
mp 4092 28545 28551
refl 583
law 28553
subst 28528 5 1 28552 28554
subst 28520 586 17 28527 28555
mp 28536 3567 3567
intro 28557
intro 28558
mp 28538 3567 28559
intro 28560
dne 28561
subst 13587 583 17 28556 28562
mp 22729 3567 28563
intro 28564
gen 28565
mp 28466 28519 28566
intro 28567
dne 28568
mp 37 3567 28569
intro 28570
gen 28571
mp 28431 28460 28572
intro 28573
dne 28574
intro 28575
intro 28576
gen 28577
gen 28578
intro 28579
gen 28580
mp 28412 28425 28581
mp 1442 28395 28582
intro 28583
imp 28431 89
= 112 586
imp 28586 89
imp 4092 28587
imp 28588 89
imp 28589 89
all 28590
imp 28591 89
s 25517
= 7 28593
imp 28594 89
all 28595
imp 28596 89
* 1 28593
+ 28598 5
= 112 28599
imp 28600 89
all 28601
imp 28602 89
imp 28603 89
imp 28597 28604
imp 28605 89
imp 28606 89
all 28607
= 379 333
imp 28609 89
all 28610
imp 28611 89
imp 28612 89
imp 322 28613
imp 28614 89
imp 28615 89
all 28616
imp 28617 89
all 28618
spec 350 5 3567
spec 28619 1 28620
spec 348 112 28621
= 127 24788
imp 28623 89
imp 4878 28624
imp 28625 89
imp 28626 89
all 28627
imp 28628 89
spec 28627 1 3567
= 127 741
imp 28631 89
all 28632
imp 28633 89
imp 28634 89
imp 739 28635
imp 28636 89
= 527 333
imp 28638 89
all 28639
imp 28640 89
imp 28641 89
imp 322 28642
imp 28643 89
= 527 764
imp 28645 89
all 28646
imp 28647 89
imp 28648 89
imp 762 28649
imp 28650 89
imp 28644 28651
imp 969 28652
all 28653
all 28654
= 169 974
imp 28656 89
all 28657
imp 28658 89
+ 979 17
= 127 28660
imp 28661 89
all 28662
imp 28663 89
imp 28664 89
imp 28659 28665
imp 28666 89
imp 28667 89
imp 28655 28668
imp 28669 89
imp 28670 89
imp 28637 28671
imp 28672 89
imp 28673 89
all 28674
imp 28675 89
spec 4090 17 3567
= 733 5828
imp 28678 89
all 28679
imp 28680 89
+ 5833 51
= 112 28682
imp 28683 89
all 28684
imp 28685 89
imp 28686 89
imp 28681 28687
imp 28688 89
* 756 127
s 28690
= 755 28691
imp 28692 89
all 28693
imp 28694 89
* 1 28691
+ 28696 753
= 379 28697
imp 28698 89
all 28699
imp 28700 89
imp 28701 89
imp 28695 28702
imp 28703 89
imp 818 28704
imp 1372 28705
all 28706
all 28707
imp 28708 28607
imp 28709 89
imp 28710 89
imp 28689 28711
imp 28712 89
spec 28674 5 3567
mp 28689 3567 3567
= 7 399
imp 28716 89
all 28717
imp 28718 89
* 1 399
+ 28720 5
= 527 28721
imp 28722 89
all 28723
imp 28724 89
imp 28725 89
imp 28719 28726
imp 28727 89
+ 28238 1
* 6752 379
s 28730
= 28729 28731
imp 28732 89
all 28733
imp 28734 89
* 1 28731
+ 28736 28237
= 527 28737
imp 28738 89
all 28739
imp 28740 89
imp 28741 89
imp 28735 28742
imp 28743 89
imp 28728 28744
imp 22580 28745
* 756 527
s 28747
= 755 28748
imp 28749 89
all 28750
imp 28751 89
* 1 28748
+ 28753 753
= 534 28754
imp 28755 89
all 28756
imp 28757 89
imp 28758 89
imp 28752 28759
imp 28760 89
imp 543 28761
imp 28494 28762
all 28763
spec 28764 5 3567
spec 28746 1 28765
= 4382 938
imp 28767 89
all 28768
imp 28769 89
= 680 5
imp 28771 89
all 28772
imp 28773 89
imp 14928 28774
imp 22550 28775
imp 108 7022
imp 3413 28777
all 28778
spec 125 6 3567
spec 28779 527 28780
spec 28776 844 28781
mp 1372 28782 3567
spec 102 527 3567
mp 28770 28783 28784
mp 24626 28766 28785
mp 818 28786 3567
intro 28787
intro 28788
gen 28789
gen 28790
mp 28708 3567 28791
mp 28606 28792 3567
intro 28793
mp 28710 28715 28794
intro 28795
mp 28713 28714 28796
intro 28797
mp 28676 28677 28798
intro 28799
mp 4092 3567 28800
+ 1377 1
= 28802 5773
imp 28803 89
all 28804
imp 28805 89
+ 5778 1376
= 112 28807
imp 28808 89
all 28809
imp 28810 89
imp 28811 89
imp 28806 28812
imp 28813 89
= 902 5878
imp 28815 89
all 28816
imp 28817 89
+ 5883 379
= 127 28819
imp 28820 89
all 28821
imp 28822 89
imp 28823 89
imp 28818 28824
imp 28825 89
imp 5891 13587
imp 28826 28827
= 169 5969
imp 28829 89
all 28830
imp 28831 89
+ 5974 17
= 379 28833
imp 28834 89
all 28835
imp 28836 89
imp 28837 89
imp 28832 28838
imp 28839 89
imp 5982 104
imp 28840 28841
all 28842
= 169 399
imp 28844 89
all 28845
imp 28846 89
+ 28720 17
= 527 28848
imp 28849 89
all 28850
imp 28851 89
imp 28852 89
imp 28847 28853
imp 28854 89
imp 28728 104
imp 28855 28856
all 28857
all 28858
= 534 477
imp 28860 89
all 28861
imp 28862 89
imp 28863 89
imp 475 28864
imp 28865 89
= 534 632
imp 28867 89
all 28868
imp 28869 89
imp 28870 89
imp 631 28871
imp 28872 89
imp 28873 104
imp 28866 28874
all 28875
all 28876
all 28877
spec 645 17 3567
spec 28878 5 28879
spec 28859 576 28880
spec 28843 112 28881
spec 28828 586 28882
mp 5786 28883 3567
= 902 578
imp 28885 89
all 28886
imp 28887 89
= 2262 844
imp 28889 89
all 28890
imp 28891 89
s 25520
= 7 28893
imp 28894 89
all 28895
imp 28896 89
* 1 28893
+ 28898 5
= 127 28899
imp 28900 89
all 28901
imp 28902 89
imp 28903 89
imp 28897 28904
imp 28905 89
+ 974 1
= 28907 5878
imp 28908 89
all 28909
imp 28910 89
+ 5883 973
= 127 28912
imp 28913 89
all 28914
imp 28915 89
imp 28916 89
imp 28911 28917
imp 28918 89
imp 28906 28919
imp 28892 28920
imp 24626 28705
all 28922
spec 28923 127 3567
spec 28921 1 28924
spec 92 576 3567
mp 28888 28925 28926
mp 28606 28927 3567
mp 28814 28884 28928
mp 28586 28801 28929
intro 28930
mp 28589 28630 28931
intro 28932
mp 28629 3567 28933
intro 28934
gen 28935
mp 28608 28622 28936
intro 28937
dne 28938
intro 28939
mp 1358 3567 6337
intro 28941
dne 28942
mp 1356 28940 28943
intro 28944
mp 851 3567 3567
intro 28946
intro 28947
mp 1358 3567 28948
intro 28949
dne 28950
mp 851 28945 28951
intro 28952
mp 1359 3567 3567
intro 28954
intro 28955
mp 1361 3567 28956
intro 28957
dne 28958
mp 1359 28953 28959
intro 28960
mp 748 3567 3567
intro 28962
intro 28963
mp 1361 3567 28964
intro 28965
dne 28966
mp 748 28961 28967
intro 28968
mp 1362 28969 3567
mp 28592 3567 28970
intro 28971
gen 28972
mp 1364 3567 28973
intro 28974
dne 28975
mp 28585 3567 28976
intro 28977
gen 28978
mp 1367 3567 28979
intro 28980
dne 28981
intro 28982
gen 28983
gen 28984
mp 1413 28584 28985
intro 28986
= 5 51
= 17 51
= 577 5828
imp 28990 89
all 28991
imp 28992 89
+ 5833 127
= 112 28994
imp 28995 89
all 28996
imp 28997 89
imp 28998 89
imp 28993 28999
imp 29000 89
imp 18937 9132
imp 29001 29002
= 169 2044
imp 29004 89
all 29005
imp 29006 89
+ 2049 17
= 127 29008
imp 29009 89
all 29010
imp 29011 89
imp 29012 89
imp 29007 29013
imp 29014 89
= 7 2044
imp 29016 89
all 29017
imp 29018 89
+ 2049 5
= 127 29020
imp 29021 89
all 29022
imp 29023 89
imp 29024 89
imp 29019 29025
imp 29026 89
imp 29027 104
imp 29015 29028
all 29029
spec 643 0 9185
spec 29030 17 29031
spec 29003 51 29032
mp 1329 29033 3567
mp 748 29034 3567
intro 29035
mp 1329 3567 3567
intro 29037
intro 29038
mp 1331 3567 29039
intro 29040
dne 29041
mp 1329 29036 29042
intro 29043
mp 775 3567 3567
intro 29045
intro 29046
mp 1331 3567 29047
intro 29048
dne 29049
mp 775 29044 29050
intro 29051
mp 1332 3567 3567
intro 29053
intro 29054
mp 1334 3567 29055
intro 29056
dne 29057
mp 1332 29052 29058
intro 29059
mp 1334 3567 28964
intro 29061
dne 29062
mp 748 29060 29063
intro 29064
mp 1335 29065 3567
mp 28989 3567 29066
intro 29067
gen 29068
mp 1337 3567 29069
intro 29070
dne 29071
mp 28988 3567 29072
intro 29073
gen 29074
mp 1340 3567 29075
intro 29076
dne 29077
intro 29078
gen 29079
mp 1344 28987 29080
intro 29081
imp 204 89
spec 574 1 3567
spec 573 5 29084
mp 29083 29085 3567
mp 186 3567 29086
intro 29087
dne 29088
intro 29089
gen 29090
gen 29091
mp 1317 29082 29092
intro 29093
imp 752 1231
= 2 17
imp 29096 89
all 29097
imp 29098 89
= 1233 379
imp 930 1291
imp 29101 89
imp 29102 89
imp 29100 29103
imp 29104 89
imp 29105 89
all 29106
imp 29107 89
imp 29108 89
all 29109
imp 29110 89
imp 29111 89
all 29112
imp 29113 89
imp 29114 89
all 29115
imp 29116 89
imp 29099 29117
imp 29118 89
imp 29095 29119
imp 29120 89
* 55 51
= 29122 1
= 14360 5
= 20826 17
= 29122 5
= 680 0
imp 29127 89
all 29128
imp 29129 89
imp 29130 1231
= 2 112
imp 29132 89
all 29133
imp 29134 89
= 1233 527
imp 1070 1291
imp 29137 89
imp 29138 89
imp 29136 29139
imp 29140 89
imp 29141 89
all 29142
imp 29143 89
imp 29144 89
all 29145
imp 29146 89
imp 29147 89
all 29148
imp 29149 89
imp 29150 89
all 29151
imp 29152 89
imp 29135 29153
imp 29154 89
imp 29131 29155
imp 29156 89
imp 29126 29157
imp 1402 29158
imp 787 29159
imp 1437 29160
imp 29125 29161
= 1233 112
= 577 0
imp 29164 89
all 29165
imp 29166 89
imp 29167 1231
= 2 127
imp 29169 89
all 29170
imp 29171 89
= 1233 534
imp 1796 1291
imp 29174 89
imp 29175 89
imp 29173 29176
imp 29177 89
imp 29178 89
all 29179
imp 29180 89
imp 29181 89
all 29182
imp 29183 89
imp 29184 89
all 29185
imp 29186 89
imp 29187 89
all 29188
imp 29189 89
imp 29172 29190
imp 29191 89
imp 29168 29192
imp 29193 89
imp 1284 29194
imp 999 29195
imp 1282 29196
imp 23687 29197
imp 29163 29198
all 29199
= 5441 127
imp 17896 1231
= 1233 705
imp 1503 1291
imp 29204 89
imp 29205 89
imp 29203 29206
imp 29207 89
imp 29208 89
all 29209
imp 29210 89
imp 29211 89
all 29212
imp 29213 89
imp 29214 89
all 29215
imp 29216 89
imp 29217 89
all 29218
imp 29219 89
imp 18256 29220
imp 29221 89
imp 29202 29222
imp 29223 89
imp 1284 29224
imp 4092 29225
imp 1282 29226
imp 1258 29227
imp 29201 29228
all 29229
all 29230
imp 1284 9231
imp 999 29232
imp 1282 29233
imp 930 29234
imp 29100 29235
all 29236
all 29237
all 29238
imp 9338 1102
imp 1282 1190
imp 29241 89
imp 29242 89
imp 1147 29243
imp 29244 89
imp 29245 89
imp 9344 29246
imp 29247 89
imp 29248 89
all 29249
imp 29250 89
imp 29251 89
all 29252
imp 29253 89
imp 29254 89
all 29255
imp 29256 89
imp 29257 89
all 29258
imp 29259 89
imp 9343 29260
imp 29261 89
imp 29240 29262
imp 29263 89
imp 1096 29264
imp 999 29265
imp 1282 29266
imp 1070 29267
imp 29136 29268
all 29269
all 29270
all 29271
all 29272
spec 23868 0 23869
spec 29273 51 29274
spec 29239 5 29275
spec 29231 1 29276
spec 29200 51 29277
spec 29162 1 29278
spec 3 5 3567
mp 29124 29279 29280
mp 843 29281 3567
mp 787 29282 3567
mp 843 29283 3567
* 734 51
= 29285 1
= 29285 52
refl 29122
law 29288
subst 29287 55 1 13825 29289
subst 29286 52 1 23885 29290
mp 29123 29284 29291
mp 29121 3567 29292
intro 29293
gen 29294
mp 887 23615 29295
intro 29296
dne 29297
gen 29298
mp 1313 29094 29299
intro 29300
spec 181 527 3567
= 4254 5
imp 29303 89
all 29304
imp 29305 89
imp 21281 29306
imp 4823 29307
= 4375 17
imp 29309 89
all 29310
imp 29311 89
= 4375 5
imp 29313 89
all 29314
imp 29315 89
imp 108 29316
imp 29312 29317
all 29318
spec 125 844 3567
spec 29319 379 29320
spec 29308 527 29321
mp 1101 29322 3567
mp 1108 29323 27966
mp 23822 29302 29324
intro 29325
dne 29326
intro 29327
mp 1103 3567 29328
+ 705 527
= 29330 794
imp 4252 4171
imp 29332 89
imp 29333 89
imp 2137 29334
imp 29335 89
imp 29336 89
imp 2296 29337
imp 29338 89
imp 29339 89
imp 29331 29340
imp 29341 89
imp 29342 89
all 29343
imp 29344 89
imp 29345 89
all 29346
imp 29347 89
imp 29348 89
all 29349
imp 29350 89
spec 1208 112 3567
+ 534 379
= 29353 705
imp 25770 89
imp 4878 29355
imp 29356 89
imp 29357 89
imp 1538 29358
imp 29359 89
imp 29360 89
imp 4349 29361
imp 29362 89
imp 29363 89
imp 29354 29364
imp 29365 89
imp 29366 89
all 29367
imp 29368 89
imp 29369 89
all 29370
imp 29371 89
spec 29349 17 3567
= 8359 534
imp 25762 89
imp 4092 29375
imp 29376 89
imp 29377 89
imp 1070 29378
imp 29379 89
imp 29380 89
imp 4228 29381
imp 29382 89
imp 29383 89
imp 29374 29384
imp 29385 89
imp 29386 89
all 29387
imp 29388 89
spec 29370 5 3567
spec 29387 1 3567
mp 1034 3567 3567
mp 1070 3567 3567
mp 1094 3567 3567
mp 1096 28301 3567
intro 29395
mp 1617 29394 29396
intro 29397
mp 1734 29393 29398
intro 29399
mp 1737 29392 29400
intro 29401
mp 1740 29391 29402
intro 29403
mp 29389 29390 29404
intro 29405
mp 29372 29373 29406
intro 29407
mp 29351 29352 29408
intro 29409
intro 29410
mp 1211 29329 29411
intro 29412
intro 29413
intro 29414
intro 29415
intro 29416
intro 29417
gen 29418
gen 29419
gen 29420
gen 29421
gen 29422
gen 29423
gen 29424
mp 1226 29301 29425
intro 29426
intro 22048
mp 891 3567 29428
spec 181 5 3567
imp 108 28774
imp 1731 29431
spec 28779 1 28780
spec 29432 5 29433
mp 186 29434 3567
mp 204 29435 3567
mp 23619 29430 29436
intro 29437
dne 29438
intro 29439
mp 1026 29429 29440
intro 29441
intro 29442
gen 29443
gen 29444
mp 1032 29427 29445
intro 29446
imp 1368 89
all 29448
imp 29449 89
imp 888 29450
all 29451
imp 1341 89
all 29453
imp 29454 89
ind 888
spec 29453 51 3567
mp 787 29457 3567
intro 29458
mp 29455 29456 29459
imp 24640 89
all 29461
imp 29462 89
spec 29461 58 3567
* 578 112
s 29465
+ 29466 1
= 29467 7267
imp 29468 89
all 29469
imp 29470 89
+ 7272 29465
= 17 29472
imp 29473 89
all 29474
imp 29475 89
imp 29476 89
imp 29471 29477
imp 29478 89
imp 29479 89
imp 24629 29480
imp 29481 89
imp 29482 89
imp 748 29483
imp 29484 89
imp 29485 89
all 29486
imp 29487 89
imp 29488 89
all 29489
imp 29490 89
imp 1402 29491
spec 884 5 3567
spec 29492 1 29493
mp 843 29494 3567
mp 882 29464 29495
intro 29496
mp 29463 3567 29497
intro 29498
gen 29499
mp 887 3567 29500
intro 29501
dne 29502
intro 29503
gen 29504
mp 29452 29460 29505
mp 889 29447 29506
intro 29507
* 578 127
s 29509
+ 29510 1
= 29511 7267
imp 29512 89
all 29513
imp 29514 89
+ 7272 29509
= 17 29516
imp 29517 89
all 29518
imp 29519 89
imp 29520 89
imp 29515 29521
imp 29522 89
imp 29523 89
imp 24629 29524
imp 29525 89
imp 29526 89
imp 748 29527
imp 29528 89
imp 29529 89
all 29530
imp 29531 89
imp 29532 89
all 29533
imp 29534 89
* 844 379
s 29536
+ 29537 1
= 29538 3064
imp 29539 89
all 29540
imp 29541 89
+ 3069 29536
= 17 29543
imp 29544 89
all 29545
imp 29546 89
imp 29547 89
imp 29542 29548
imp 29549 89
imp 29550 89
imp 28438 29551
imp 29552 89
imp 29553 89
imp 748 29554
imp 29555 89
imp 29556 89
all 29557
imp 29558 89
imp 29559 89
all 29560
imp 29561 89
= 7 396
imp 29563 89
all 29564
imp 29565 89
* 1 396
+ 29567 5
= 527 29568
imp 29569 89
all 29570
imp 29571 89
imp 29572 89
imp 29566 29573
imp 29574 89
imp 29575 340
imp 28435 29576
all 29577
all 29578
imp 29579 89
imp 29550 29580
imp 29581 89
imp 29582 89
all 29583
imp 29584 89
imp 29585 89
all 29586
imp 543 340
imp 28494 29588
all 29589
all 29590
imp 29591 89
imp 18389 29592
imp 29593 89
imp 29594 89
all 29595
imp 29596 89
imp 29597 89
all 29598
imp 29599 89
* 298 17
= 794 707
imp 29602 89
all 29603
imp 29604 89
imp 29605 89
imp 704 29606
imp 29607 89
imp 29608 340
imp 698 29609
all 29610
all 29611
imp 29612 89
imp 694 29613
imp 29614 89
imp 29615 89
all 29616
imp 29617 89
imp 29618 89
all 29619
imp 29620 89
all 29621
all 29622
spec 730 5 3567
spec 29623 1 29624
spec 728 298 29625
spec 29600 29601 29626
* 938 527
s 29628
+ 29629 1
= 29630 7427
imp 29631 89
all 29632
imp 29633 89
+ 7432 29628
= 17 29635
imp 29636 89
all 29637
imp 29638 89
imp 29639 89
imp 29634 29640
imp 29641 89
imp 29642 89
imp 28497 29643
imp 29644 89
imp 29645 89
imp 748 29646
imp 29647 89
imp 29648 89
all 29649
imp 29650 89
imp 29651 89
all 29652
imp 29653 89
* 903 534
s 29655
+ 29656 1
= 29657 7641
imp 29658 89
all 29659
imp 29660 89
+ 7646 29655
= 17 29662
imp 29663 89
all 29664
imp 29665 89
imp 29666 89
imp 29661 29667
imp 29668 89
imp 29669 89
imp 22648 29670
imp 29671 89
imp 29672 89
imp 748 29673
imp 29674 89
imp 29675 89
all 29676
imp 29677 89
imp 29678 89
all 29679
imp 29680 89
= 112 741
imp 29682 89
all 29683
imp 29684 89
imp 29685 89
imp 739 29686
imp 29687 89
= 379 764
imp 29689 89
all 29690
imp 29691 89
imp 29692 89
imp 762 29693
imp 29694 89
imp 28615 29695
imp 28494 29696
all 29697
all 29698
= 112 29635
imp 29700 89
all 29701
imp 29702 89
imp 29703 89
imp 29634 29704
imp 29705 89
imp 29706 89
imp 29699 29707
imp 29708 89
imp 29709 89
imp 29688 29710
imp 29711 89
imp 29712 89
all 29713
imp 29714 89
spec 29679 5 3567
spec 29713 1 3567
= 733 2044
imp 29718 89
all 29719
imp 29720 89
+ 2049 51
= 127 29722
imp 29723 89
all 29724
imp 29725 89
imp 29726 89
imp 29721 29727
imp 29728 89
= 7 2523
imp 29730 89
all 29731
imp 29732 89
+ 2528 5
= 379 29734
imp 29735 89
all 29736
imp 29737 89
imp 29738 89
imp 29733 29739
imp 29740 89
imp 29741 18937
imp 20894 29742
spec 29578 0 3567
spec 29743 51 29744
mp 20890 29745 21105
mp 29729 29746 3567
mp 748 3567 29747
= 5 534
imp 29749 89
= 755 20618
imp 29751 89
all 29752
imp 29753 89
+ 20623 753
= 527 29755
imp 29756 89
all 29757
imp 29758 89
imp 29759 89
imp 29754 29760
imp 29761 89
= 6747 903
imp 29763 89
all 29764
imp 29765 89
= 21944 1043
imp 29767 89
all 29768
imp 29769 89
* 6752 127
s 29771
= 7 29772
imp 29773 89
all 29774
imp 29775 89
* 1 29772
+ 29777 5
= 379 29778
imp 29779 89
all 29780
imp 29781 89
imp 29782 89
imp 29776 29783
imp 29784 89
imp 21132 29785
imp 29770 29786
imp 714 29575
imp 22645 29788
all 29789
spec 29790 6 3567
spec 29787 58 29791
= 21944 6
imp 29793 89
all 29794
imp 29795 89
imp 28774 29796
spec 175 6 3567
spec 29797 534 29798
mp 969 29799 3567
mp 29766 29792 29800
= 680 794
imp 29802 89
all 29803
imp 29804 89
* 298 527
s 29806
= 7 29807
imp 29808 89
all 29809
imp 29810 89
* 1 29807
+ 29812 5
= 534 29813
imp 29814 89
all 29815
imp 29816 89
imp 29817 89
imp 29811 29818
imp 29819 89
= 28729 21119
imp 29821 89
all 29822
imp 29823 89
+ 21124 28237
= 534 29825
imp 29826 89
all 29827
imp 29828 89
imp 29829 89
imp 29824 29830
imp 29831 89
imp 29820 29832
imp 29805 29833
* 756 534
s 29835
= 755 29836
imp 29837 89
all 29838
imp 29839 89
* 1 29836
+ 29841 753
= 705 29842
imp 29843 89
all 29844
imp 29845 89
imp 29846 89
imp 29840 29847
imp 29848 89
imp 714 29849
imp 898 29850
all 29851
spec 29852 5 3567
spec 29834 1 29853
mp 969 29854 3567
all 29790
imp 1917 804
all 29857
all 29858
= 680 1043
imp 29860 89
all 29861
imp 29862 89
imp 639 29820
imp 29863 29864
imp 29859 29865
imp 18670 714
imp 1583 29867
all 29868
all 29869
imp 29575 714
imp 22645 29871
imp 29870 29872
all 29873
imp 18698 803
imp 526 29875
all 29876
all 29877
imp 543 803
imp 811 29879
imp 29878 29880
all 29881
all 29882
= 894 536
imp 29884 89
all 29885
imp 29886 89
imp 29887 89
imp 533 29888
imp 29889 89
imp 19455 29890
imp 526 29891
all 29892
all 29893
= 705 658
imp 29895 89
all 29896
imp 29897 89
imp 29898 89
imp 656 29899
imp 29900 89
imp 29901 18670
imp 811 29902
imp 29894 29903
all 29904
all 29905
all 29906
imp 14896 543
imp 526 29908
all 29909
all 29910
imp 818 18698
imp 811 29912
imp 29911 29913
all 29914
all 29915
all 29916
all 29917
= 1148 796
imp 29919 89
all 29920
imp 29921 89
imp 29922 89
imp 793 29923
imp 29924 89
imp 29925 543
imp 526 29926
all 29927
all 29928
= 1156 536
imp 29930 89
all 29931
imp 29932 89
imp 29933 89
imp 533 29934
imp 29935 89
imp 818 29936
imp 811 29937
imp 29929 29938
all 29939
all 29940
all 29941
all 29942
all 29943
spec 827 379 3567
spec 29944 127 29945
spec 29918 112 29946
spec 29907 17 29947
spec 29883 938 29948
spec 29874 5 29949
spec 29866 1 29950
mp 29856 29951 3567
mp 28435 29952 3567
mp 340 29953 3567
mp 29575 29855 29954
mp 29762 29801 29955
intro 29956
= 25 705
imp 29958 89
all 29959
imp 29960 89
imp 3709 89
imp 29962 28774
imp 121 29963
spec 210 5 3567
spec 29964 534 29965
= 680 6
imp 29967 89
all 29968
imp 29969 89
imp 29970 121
spec 267 5 3567
spec 29971 534 29972
mp 28435 29973 3567
mp 29961 29966 29974
mp 29750 29975 3567
mp 969 29957 29976
mp 771 3567 29977
intro 29978
* 6 17
s 29980
+ 29981 1
* 6779 127
s 29983
= 29982 29984
imp 29985 89
all 29986
imp 29987 89
* 1 29984
+ 29989 29980
= 379 29990
imp 29991 89
all 29992
imp 29993 89
imp 29994 89
imp 29988 29995
imp 29996 89
subst 8986 5 534 3567 8988
+ 1045 1
* 1921 127
s 30000
= 29999 30001
imp 30002 89
all 30003
imp 30004 89
* 1 30001
+ 30006 1044
= 379 30007
imp 30008 89
all 30009
imp 30010 89
imp 30011 89
imp 30005 30012
imp 30013 89
= 7 24794
imp 30015 89
all 30016
imp 30017 89
* 1 24794
+ 30019 5
= 127 30020
imp 30021 89
all 30022
imp 30023 89
imp 30024 89
imp 30018 30025
imp 30026 89
= 1097 24794
imp 30028 89
all 30029
imp 30030 89
+ 30019 534
= 127 30032
imp 30033 89
all 30034
imp 30035 89
imp 30036 89
imp 30031 30037
imp 30038 89
= 4254 24821
imp 30040 89
all 30041
imp 30042 89
* 1 24821
+ 30044 705
= 379 30045
imp 30046 89
all 30047
imp 30048 89
imp 30049 89
imp 30043 30050
imp 30051 89
= 7 24821
imp 30053 89
all 30054
imp 30055 89
+ 30044 5
= 379 30057
imp 30058 89
all 30059
imp 30060 89
imp 30061 89
imp 30056 30062
imp 30063 89
imp 30064 28048
imp 30052 30065
= 169 24848
imp 30067 89
all 30068
imp 30069 89
* 1 24848
+ 30071 17
= 527 30072
imp 30073 89
all 30074
imp 30075 89
imp 30076 89
imp 30070 30077
imp 30078 89
= 7 24848
imp 30080 89
all 30081
imp 30082 89
+ 30071 5
= 527 30084
imp 30085 89
all 30086
imp 30087 89
imp 30088 89
imp 30083 30089
imp 30090 89
imp 30091 104
imp 30079 30092
all 30093
= 169 29807
imp 30095 89
all 30096
imp 30097 89
+ 29812 17
= 534 30099
imp 30100 89
all 30101
imp 30102 89
imp 30103 89
imp 30098 30104
imp 30105 89
imp 29820 104
imp 30106 30107
all 30108
all 30109
= 705 477
imp 30111 89
all 30112
imp 30113 89
imp 30114 89
imp 475 30115
imp 30116 89
= 705 632
imp 30118 89
all 30119
imp 30120 89
imp 30121 89
imp 631 30122
imp 30123 89
imp 30124 104
imp 30117 30125
all 30126
all 30127
all 30128
spec 645 112 3567
spec 30129 17 30130
spec 30110 534 30131
spec 30094 527 30132
spec 30066 1 30133
* 903 379
s 30135
= 1097 30136
imp 30137 89
all 30138
imp 30139 89
* 1 30136
+ 30141 534
= 527 30142
imp 30143 89
all 30144
imp 30145 89
imp 30146 89
imp 30140 30147
imp 30148 89
= 4254 903
imp 30150 89
all 30151
imp 30152 89
= 4375 1043
imp 30154 89
all 30155
imp 30156 89
* 1043 527
s 30158
= 7 30159
imp 30160 89
all 30161
imp 30162 89
* 1 30159
+ 30164 5
= 534 30165
imp 30166 89
all 30167
imp 30168 89
imp 30169 89
imp 30163 30170
imp 30171 89
imp 30172 30064
imp 30157 30173
spec 29790 534 3567
spec 30174 527 30175
spec 92 938 3567
mp 30153 30176 30177
mp 30149 30178 3567
mp 30039 30134 30179
= 169 440
imp 30181 89
all 30182
imp 30183 89
* 1 440
+ 30185 17
= 379 30186
imp 30187 89
all 30188
imp 30189 89
imp 30190 89
imp 30184 30191
imp 30192 89
subst 30193 5 534 3567 3567
mp 30027 30180 30194
subst 30014 527 1 30195 3567
subst 29997 534 5 29998 30196
mp 771 3567 30197
intro 30198
mp 29750 29979 30199
intro 30200
dne 30201
intro 30202
intro 30203
gen 30204
gen 30205
mp 28438 3567 30206
mp 29550 30207 3567
intro 30208
mp 29553 29748 30209
intro 30210
mp 29556 29717 30211
intro 30212
mp 29715 29716 30213
intro 30214
intro 30215
mp 29579 3567 3567
intro 30217
intro 30218
mp 29581 3567 30219
intro 30220
dne 30221
mp 29579 30216 30222
intro 30223
mp 29550 3567 3567
intro 30225
intro 30226
mp 29581 3567 30227
intro 30228
dne 30229
mp 29550 30224 30230
intro 30231
mp 29582 30232 3567
mp 29681 3567 30233
intro 30234
gen 30235
mp 29584 3567 30236
intro 30237
dne 30238
mp 29654 3567 30239
intro 30240
gen 30241
mp 29587 29627 30242
intro 30243
dne 30244
intro 30245
mp 833 3567 20558
intro 30247
dne 30248
mp 694 30246 30249
intro 30250
mp 831 3567 3567
intro 30252
intro 30253
mp 833 3567 30254
intro 30255
dne 30256
mp 831 30251 30257
intro 30258
mp 834 3567 3567
intro 30260
intro 30261
mp 836 3567 30262
intro 30263
dne 30264
mp 834 30259 30265
intro 30266
mp 836 3567 28964
intro 30268
dne 30269
mp 748 30267 30270
intro 30271
mp 837 30272 3567
mp 29562 3567 30273
intro 30274
gen 30275
mp 839 3567 30276
intro 30277
dne 30278
mp 29535 3567 30279
intro 30280
gen 30281
mp 842 3567 30282
intro 30283
dne 30284
intro 30285
gen 30286
gen 30287
mp 885 29508 30288
intro 30289
imp 20793 89
all 30291
imp 803 89
all 30293
imp 30294 89
= 894 333
imp 30296 89
all 30297
imp 30298 89
imp 30299 89
imp 322 30300
imp 30301 89
imp 30302 89
all 30303
imp 30304 89
all 30305
spec 350 527 3567
spec 30306 379 30307
spec 30295 5 30308
* 576 705
s 30310
= 7 30311
imp 30312 89
all 30313
imp 30314 89
* 1 30311
+ 30316 5
= 794 30317
imp 30318 89
all 30319
imp 30320 89
imp 30321 89
imp 30315 30322
imp 30323 89
* 576 527
s 30325
= 169 30326
imp 30327 89
all 30328
imp 30329 89
* 1 30326
+ 30331 17
= 534 30332
imp 30333 89
all 30334
imp 30335 89
imp 30336 89
imp 30330 30337
imp 30338 89
= 7 30326
imp 30340 89
all 30341
imp 30342 89
+ 30331 5
= 534 30344
imp 30345 89
all 30346
imp 30347 89
imp 30348 89
imp 30343 30349
imp 30350 89
imp 30351 104
imp 30339 30352
= 169 5788
imp 30354 89
all 30355
imp 30356 89
+ 5793 17
= 705 30358
imp 30359 89
all 30360
imp 30361 89
imp 30362 89
imp 30357 30363
imp 30364 89
= 7 5788
imp 30366 89
all 30367
imp 30368 89
+ 5793 5
= 705 30370
imp 30371 89
all 30372
imp 30373 89
imp 30374 89
imp 30369 30375
imp 30376 89
imp 30377 104
imp 30365 30378
all 30379
* 298 705
s 30381
= 169 30382
imp 30383 89
all 30384
imp 30385 89
* 1 30382
+ 30387 17
= 794 30388
imp 30389 89
all 30390
imp 30391 89
imp 30392 89
imp 30386 30393
imp 30394 89
= 7 30382
imp 30396 89
all 30397
imp 30398 89
+ 30387 5
= 794 30400
imp 30401 89
all 30402
imp 30403 89
imp 30404 89
imp 30399 30405
imp 30406 89
imp 30407 104
imp 30395 30408
all 30409
all 30410
= 894 477
imp 30412 89
all 30413
imp 30414 89
imp 30415 89
imp 475 30416
imp 30417 89
= 894 632
imp 30419 89
all 30420
imp 30421 89
imp 30422 89
imp 631 30423
imp 30424 89
imp 30425 104
imp 30418 30426
all 30427
all 30428
all 30429
spec 645 379 3567
spec 30430 127 30431
spec 30411 17 30432
spec 30380 1 30433
spec 30353 5 30434
imp 30324 30351
imp 1577 30436
imp 698 29867
all 30438
spec 30439 17 3567
spec 30437 1 30440
mp 1911 30441 3567
mp 20793 30442 3567
mp 28728 30435 30443
mp 28855 30444 3567
subst 30324 1 5 30445 3567
mp 20781 3567 30446
intro 30447
gen 30448
mp 30292 30309 30449
intro 30450
dne 30451
intro 30452
intro 30453
intro 30454
gen 30455
gen 30456
gen 30457
gen 30458
gen 30459
gen 30460
gen 30461
mp 828 30290 30462
intro 30463
= 51 741
imp 30465 89
all 30466
imp 30467 89
imp 30468 89
imp 739 30469
imp 30470 89
= 51 333
imp 30472 89
all 30473
imp 30474 89
imp 30475 89
imp 322 30476
imp 30477 89
= 51 764
imp 30479 89
all 30480
imp 30481 89
imp 30482 89
imp 762 30483
imp 30484 89
imp 30478 30485
imp 752 30486
all 30487
all 30488
imp 30471 89
imp 30489 30490
imp 30491 89
imp 30492 89
imp 30471 30493
imp 30494 89
imp 30495 89
all 30496
imp 30497 89
spec 785 51 3567
s 9190
= 733 30500
imp 30501 89
all 30502
imp 30503 89
* 1 30500
+ 30505 51
= 51 30506
imp 30507 89
all 30508
imp 30509 89
imp 30510 89
imp 30504 30511
imp 30512 89
* 168 51
s 30514
= 7 30515
imp 30516 89
all 30517
imp 30518 89
* 1 30515
+ 30520 5
= 51 30521
imp 30522 89
all 30523
imp 30524 89
imp 30525 89
imp 30519 30526
imp 30527 89
* 756 51
s 30529
= 755 30530
imp 30531 89
all 30532
imp 30533 89
* 1 30530
+ 30535 753
= 51 30536
imp 30537 89
all 30538
imp 30539 89
imp 30540 89
imp 30534 30541
imp 30542 89
imp 30528 30543
imp 752 30544
all 30545
all 30546
imp 30513 89
imp 30547 30548
imp 30549 89
imp 30550 89
imp 30513 30551
imp 30552 89
spec 30496 51 3567
+ 732 0
= 30555 30500
spec 30502 0 3567
= 30555 1
+ 51 51
= 1 30500
= 30500 1
= 1 30559
= 30559 1
s 18204
= 30564 193
refl 30564
law 30566
subst 30565 18204 51 18217 30567
addS 51 0
law 30569
subst 30563 30564 732 30568 30570
refl 30559
law 30572
subst 30562 30559 732 30571 30573
= 30500 193
refl 30500
law 30576
subst 30575 9190 51 9196 30577
subst 30561 732 30559 30574 30578
subst 30560 30500 30559 30579 30577
+ 30559 0
add0 30559
law 30582
= 30555 18228
refl 30555
law 30585
subst 30584 732 30559 30574 30586
subst 30558 30581 30559 30583 30587
subst 30558 30559 30500 30580 30588
mp 30556 30557 30589
intro 30590
mp 30504 3567 30591
* 0 30500
+ 30593 51
= 51 30594
spec 30508 0 3567
= 1 30594
= 30594 1
+ 1 51
= 30594 30599
= 30593 1
* 0 30559
spec 49 30559 3567
= 30593 48
refl 30593
law 30605
subst 30604 30500 30559 30579 30606
subst 30601 30602 0 30603 30607
refl 30594
law 30609
subst 30600 30593 0 30608 30610
subst 30598 9193 51 9194 30611
subst 30597 30594 51 30612 30610
mp 30595 30596 30613
intro 30614
mp 30510 30592 30615
intro 30616
mp 30513 3567 30617
imp 97 28774
imp 29130 30619
spec 28779 0 28780
spec 30620 5 30621
mp 752 30622 3567
spec 97 5 3567
mp 29099 30623 30624
mp 23619 29430 30625
intro 30626
dne 30627
intro 30628
intro 30629
gen 30630
gen 30631
mp 30547 3567 30632
mp 30513 30633 30617
intro 30634
mp 30550 30618 30635
intro 30636
mp 30553 30554 30637
intro 30638
mp 30498 30499 30639
intro 30640
mp 787 30464 30641
intro 30642
imp 378 283
imp 244 30644
all 30645
+ 379 17
+ 30647 1
= 30648 5
imp 30649 89
all 30650
imp 30651 89
imp 30652 89
imp 30646 30653
imp 30654 89
imp 30655 89
imp 244 30656
imp 30657 89
imp 30658 89
all 30659
+ 1771 1
= 30661 5
imp 30662 89
all 30663
imp 30664 89
imp 30665 89
imp 286 30666
imp 30667 89
imp 30668 89
imp 244 30669
imp 30670 89
imp 30671 89
all 30672
imp 30673 89
spec 296 113 3567
spec 30674 5 30675
imp 1372 18644
all 30677
all 30678
imp 30679 89
imp 1425 30680
imp 30681 89
imp 30682 89
all 30683
imp 30684 89
imp 30685 89
all 30686
imp 30687 89
imp 714 665
imp 698 30689
all 30690
all 30691
imp 30692 89
all 30693
imp 22746 283
imp 244 30695
all 30696
imp 803 665
imp 1372 30698
all 30699
all 30700
imp 30701 89
all 30702
imp 30703 89
imp 5721 30704
imp 30697 30705
imp 244 30706
imp 18670 665
imp 526 30708
all 30709
all 30710
imp 30711 89
all 30712
imp 30713 89
imp 21281 30714
imp 286 30715
imp 244 30716
all 30717
= 1035 536
imp 30719 89
all 30720
imp 30721 89
imp 30722 89
imp 533 30723
imp 30724 89
imp 30725 665
imp 526 30726
all 30727
all 30728
imp 30729 89
all 30730
imp 30731 89
imp 14928 30732
imp 286 30733
imp 244 30734
all 30735
all 30736
spec 678 127 3567
spec 30737 112 30738
spec 30718 17 30739
spec 30707 1 30740
mp 244 30741 3567
mp 30646 30742 3567
= 2083 30647
imp 30744 89
all 30745
imp 30746 89
= 1104 1771
imp 30748 89
all 30749
imp 30750 89
imp 30665 5721
imp 30751 30752
spec 21284 13266 21285
spec 30753 1 30754
= 13266 13266
spec 30745 5 3567
refl 13266
law 30758
mp 30756 30757 30759
intro 30760
mp 30747 30755 30761
mp 30652 30762 3567
mp 18412 30743 30763
imp 969 18671
all 30765
all 30766
imp 30767 89
imp 23675 30768
imp 30769 89
imp 30770 89
all 30771
imp 30772 89
imp 30773 89
all 30774
imp 30775 89
= 577 29466
imp 30777 89
all 30778
imp 30779 89
* 1 29466
+ 30781 127
= 5 30782
imp 30783 89
all 30784
imp 30785 89
imp 30786 89
imp 30780 30787
imp 30788 89
= 127 29568
imp 30790 89
all 30791
imp 30792 89
imp 30793 89
imp 29566 30794
imp 30795 89
= 112 29568
imp 30797 89
all 30798
imp 30799 89
imp 30800 89
imp 29566 30801
imp 30802 89
imp 30796 30803
imp 1372 30804
all 30805
all 30806
imp 30807 89
imp 30789 30808
imp 30809 89
imp 30810 89
all 30811
imp 22746 431
imp 244 30813
all 30814
imp 20616 512
imp 244 30816
all 30817
* 844 127
s 30819
= 169 30820
imp 30821 89
all 30822
imp 30823 89
* 1 30820
+ 30825 17
= 5 30826
imp 30827 89
all 30828
imp 30829 89
imp 30830 89
imp 30824 30831
imp 30832 89
= 379 536
imp 30834 89
all 30835
imp 30836 89
imp 30837 89
imp 533 30838
imp 30839 89
imp 30840 550
imp 969 30841
all 30842
all 30843
imp 30844 89
imp 30833 30845
imp 30846 89
imp 30847 89
all 30848
imp 30849 89
imp 279 30850
imp 30818 30851
imp 508 30852
imp 279 383
imp 244 30854
all 30855
= 5 28848
imp 30857 89
all 30858
imp 30859 89
imp 30860 89
imp 28847 30861
imp 30862 89
= 527 707
imp 30864 89
all 30865
imp 30866 89
imp 30867 89
imp 704 30868
imp 30869 89
= 112 707
imp 30871 89
all 30872
imp 30873 89
imp 30874 89
imp 704 30875
imp 30876 89
imp 30870 30877
imp 526 30878
all 30879
all 30880
imp 30881 89
imp 30863 30882
imp 30883 89
imp 30884 89
all 30885
imp 30886 89
imp 378 30887
imp 30856 30888
imp 374 30889
all 30890
spec 566 1 3567
spec 565 5 30892
spec 30891 112 30893
spec 30853 17 30894
mp 240 30895 3567
mp 30815 30896 3567
= 30661 17
imp 30898 89
all 30899
imp 30900 89
= 113 1771
imp 30902 89
all 30903
imp 30904 89
= 128 17265
imp 30906 89
all 30907
imp 30908 89
+ 17265 1
= 30910 5
imp 30911 89
all 30912
imp 30913 89
imp 30914 650
imp 30909 30915
= 2083 17
imp 30917 89
all 30918
imp 30919 89
imp 108 18412
imp 30920 30921
all 30922
spec 125 17 3567
spec 30923 30647 30924
spec 30916 5 30925
+ 17 379
= 30927 30647
spec 30903 379 3567
spec 17764 379 17765
mp 30928 30929 30930
intro 30931
mp 30905 30926 30932
mp 30901 30933 3567
mp 117 30897 30934
= 2262 940
imp 30936 89
all 30937
imp 30938 89
+ 945 527
= 17 30940
imp 30941 89
all 30942
imp 30943 89
imp 30944 89
imp 30939 30945
imp 30946 89
imp 934 18699
all 30948
all 30949
imp 30950 89
imp 30947 30951
imp 30952 89
imp 30953 89
all 30954
imp 30955 89
imp 30956 89
all 30957
imp 30958 89
spec 30957 1 3567
imp 803 30803
imp 1372 30961
all 30962
all 30963
imp 30964 89
imp 30789 30965
imp 30966 89
spec 30771 17 3567
mp 30789 3567 3567
= 379 29813
imp 30970 89
all 30971
imp 30972 89
imp 30973 89
imp 29811 30974
imp 30975 89
= 127 29813
imp 30977 89
all 30978
imp 30979 89
imp 30980 89
imp 29811 30981
imp 30982 89
imp 30976 30983
imp 22550 30984
= 379 707
imp 30986 89
all 30987
imp 30988 89
imp 30989 89
imp 704 30990
imp 30991 89
imp 30870 30992
imp 934 30993
all 30994
spec 30995 5 3567
spec 30985 1 30996
mp 1372 30997 3567
imp 19740 30976
imp 22550 30999
imp 18698 30870
imp 934 31001
all 31002
spec 31003 5 3567
spec 31000 1 31004
mp 1372 31005 3567
mp 803 31006 3567
mp 30796 30998 31007
intro 31008
intro 31009
gen 31010
gen 31011
mp 30964 30969 31012
intro 31013
mp 30967 30968 31014
intro 31015
mp 30773 30960 31016
intro 31017
intro 31018
mp 30807 3567 3567
intro 31020
intro 31021
mp 30809 3567 31022
intro 31023
dne 31024
mp 30807 31019 31025
intro 31026
intro 30969
intro 31028
mp 30809 3567 31029
intro 31030
dne 31031
mp 30789 31027 31032
intro 31033
mp 30810 31034 3567
mp 30959 3567 31035
intro 31036
gen 31037
mp 30812 30935 31038
intro 31039
dne 31040
mp 30776 3567 31041
intro 31042
gen 31043
mp 30694 30764 31044
intro 31045
dne 31046
intro 31047
mp 30652 3567 3567
intro 31049
intro 31050
mp 30654 3567 31051
intro 31052
dne 31053
mp 30652 31048 31054
intro 31055
mp 30646 3567 3567
intro 31057
intro 31058
mp 30654 3567 31059
intro 31060
dne 31061
mp 30646 31056 31062
intro 31063
mp 30655 3567 3567
intro 31065
intro 31066
mp 30657 3567 31067
intro 31068
dne 31069
mp 30655 31064 31070
intro 31071
mp 244 3567 3567
intro 31073
intro 31074
mp 30657 3567 31075
intro 31076
dne 31077
mp 244 31072 31078
intro 31079
mp 30658 31080 3567
mp 30688 3567 31081
intro 31082
gen 31083
mp 30660 30676 31084
intro 31085
dne 31086
gen 31087
gen 31088
gen 31089
gen 31090
mp 731 30643 31091
intro 31092
= 169 127
imp 31094 89
all 31095
imp 31096 89
imp 714 30803
imp 31097 31098
all 31099
all 31100
imp 31101 89
all 31102
imp 31103 89
imp 279 31104
all 31105
spec 31105 5 3567
spec 92 5 3567
mp 23624 31107 31108
intro 31109
= 169 576
imp 31111 89
all 31112
imp 31113 89
imp 31114 31098
all 31115
all 31116
imp 31117 89
all 31118
imp 31119 89
imp 438 31120
imp 31105 31121
all 31122
imp 752 666
all 31124
all 31125
imp 31126 89
all 31127
imp 31128 89
imp 29099 31129
ind 31105
= 0 333
imp 31132 89
all 31133
imp 31134 89
imp 31135 89
imp 322 31136
imp 31137 89
imp 29575 31138
imp 752 31139
all 31140
all 31141
spec 31127 0 3567
mp 31142 31143 30632
intro 31144
intro 31145
mp 31130 31131 31146
mp 279 3567 3567
= 169 578
imp 31149 89
all 31150
imp 31151 89
imp 803 550
imp 31152 31153
all 31154
all 31155
imp 31156 89
all 31157
imp 31158 89
imp 29820 89
all 31160
spec 21137 5 21150
imp 18670 30877
imp 848 31163
all 31164
all 31165
imp 31166 89
all 31167
imp 31168 89
* 576 379
s 31170
= 169 31171
imp 31172 89
all 31173
imp 31174 89
* 1 31171
+ 31176 17
= 5 31177
imp 31178 89
all 31179
imp 31180 89
imp 31181 89
imp 31175 31182
imp 31183 89
imp 30992 30877
imp 698 31185
all 31186
all 31187
imp 31188 89
imp 31184 31189
imp 31190 89
imp 31191 89
all 31192
= 59 527
imp 31194 89
all 31195
imp 31196 89
imp 22746 31197
imp 244 31198
all 31199
= 169 2365
imp 31201 89
all 31202
imp 31203 89
+ 2370 17
= 5 31205
imp 31206 89
all 31207
imp 31208 89
imp 31209 89
imp 31204 31210
imp 31211 89
= 527 796
imp 31213 89
all 31214
imp 31215 89
imp 31216 89
imp 793 31217
imp 31218 89
= 112 796
imp 31220 89
all 31221
imp 31222 89
imp 31223 89
imp 793 31224
imp 31225 89
imp 31219 31226
imp 1372 31227
all 31228
all 31229
imp 31230 89
imp 31212 31231
imp 31232 89
imp 31233 89
all 31234
imp 31235 89
imp 22746 31236
imp 31200 31237
imp 2081 31238
= 231 527
imp 31240 89
all 31241
imp 31242 89
= 59 534
imp 31244 89
all 31245
imp 31246 89
imp 279 31247
imp 244 31248
all 31249
= 5 20774
imp 31251 89
all 31252
imp 31253 89
imp 31254 89
imp 20772 31255
imp 31256 89
= 534 18663
imp 31258 89
all 31259
imp 31260 89
imp 31261 89
imp 18661 31262
imp 31263 89
= 112 18663
imp 31265 89
all 31266
imp 31267 89
imp 31268 89
imp 18661 31269
imp 31270 89
imp 31264 31271
imp 526 31272
all 31273
all 31274
imp 31275 89
imp 31257 31276
imp 31277 89
imp 31278 89
all 31279
imp 31280 89
imp 20616 31281
imp 31250 31282
imp 31243 31283
all 31284
= 705 536
imp 31286 89
all 31287
imp 31288 89
imp 31289 89
imp 533 31290
imp 31291 89
imp 31292 550
imp 526 31293
all 31294
all 31295
imp 31296 89
imp 522 31297
imp 31298 89
imp 31299 89
all 31300
imp 31301 89
imp 279 31302
imp 515 31303
imp 508 31304
all 31305
all 31306
spec 566 5 3567
spec 31307 112 31308
spec 31285 17 31309
spec 31239 1 31310
mp 374 31311 3567
= 8 534
imp 31313 89
all 31314
imp 31315 89
imp 31316 31197
imp 244 31317
spec 31318 1 3567
mp 244 31319 3567
imp 18412 108
imp 22140 31321
spec 124 112 18308
spec 31322 379 31323
mp 378 31324 3567
mp 4135 31325 3567
mp 20616 31320 31326
intro 31327
intro 31328
gen 31329
mp 386 31312 31330
= 4382 127
imp 31332 89
all 31333
imp 31334 89
imp 14928 108
imp 29961 31336
spec 124 527 18308
spec 31337 112 31338
* 576 534
s 31340
= 7 31341
imp 31342 89
all 31343
imp 31344 89
* 1 31341
+ 31346 5
= 705 31347
imp 31348 89
all 31349
imp 31350 89
imp 31351 89
imp 31345 31352
imp 31353 89
= 8 705
imp 31355 89
all 31356
imp 31357 89
imp 31354 31358
= 8 794
imp 31360 89
all 31361
imp 31362 89
imp 803 31363
all 31364
= 8 894
imp 31366 89
all 31367
imp 31368 89
imp 30302 31369
all 31370
all 31371
spec 571 527 3567
spec 31372 379 31373
spec 31365 17 31374
spec 31359 1 31375
mp 29820 31376 3567
mp 31316 31339 31377
mp 31335 31378 3567
mp 378 31331 31379
imp 18698 31226
imp 24626 31381
all 31382
all 31383
imp 31384 89
all 31385
imp 31386 89
spec 31385 1 3567
= 5 379
imp 31389 89
= 680 534
imp 31391 89
all 31392
imp 31393 89
= 527 30400
imp 31395 89
all 31396
imp 31397 89
imp 31398 89
imp 30399 31399
imp 31400 89
= 127 30400
imp 31402 89
all 31403
imp 31404 89
imp 31405 89
imp 30399 31406
imp 31407 89
imp 31401 31408
imp 31394 31409
= 379 18663
imp 31411 89
all 31412
imp 31413 89
imp 31414 89
imp 18661 31415
imp 31416 89
imp 31264 31417
imp 969 31418
all 31419
spec 31420 5 3567
spec 31410 1 31421
mp 698 31422 3567
* 298 894
s 31424
= 7 31425
imp 31426 89
all 31427
imp 31428 89
* 1 31425
+ 31430 5
= 1035 31431
imp 31432 89
all 31433
imp 31434 89
imp 31435 89
imp 31429 31436
imp 31437 89
imp 31438 31401
imp 31394 31439
imp 19455 31264
imp 969 31441
all 31442
spec 31443 5 3567
spec 31440 1 31444
mp 698 31445 3567
mp 18670 31446 3567
mp 30992 31423 31447
intro 31448
spec 29964 379 29965
spec 29971 379 29972
mp 848 31451 3567
mp 22242 31450 31452
mp 31390 31453 3567
mp 698 31449 31454
mp 30877 3567 31455
intro 31456
* 6 705
s 31458
= 169 31459
imp 31460 89
all 31461
imp 31462 89
* 1 31459
+ 31464 17
= 127 31465
imp 31466 89
all 31467
imp 31468 89
imp 31469 89
imp 31463 31470
imp 31471 89
subst 8986 5 379 3567 8988
* 844 794
s 31474
= 7 31475
imp 31476 89
all 31477
imp 31478 89
* 1 31475
+ 31480 5
= 894 31481
imp 31482 89
all 31483
imp 31484 89
imp 31485 89
imp 31479 31486
imp 31487 89
* 938 705
s 31489
= 7 31490
imp 31491 89
all 31492
imp 31493 89
* 1 31490
+ 31495 5
= 127 31496
imp 31497 89
all 31498
imp 31499 89
imp 31500 89
imp 31494 31501
imp 31502 89
= 577 31475
imp 31504 89
all 31505
imp 31506 89
+ 31480 127
= 894 31508
imp 31509 89
all 31510
imp 31511 89
imp 31512 89
imp 31507 31513
imp 31514 89
* 938 894
s 31516
= 902 31517
imp 31518 89
all 31519
imp 31520 89
* 1 31517
+ 31522 379
= 1035 31523
imp 31524 89
all 31525
imp 31526 89
imp 31527 89
imp 31521 31528
imp 31529 89
= 7 31517
imp 31531 89
all 31532
imp 31533 89
+ 31522 5
= 1035 31535
imp 31536 89
all 31537
imp 31538 89
imp 31539 89
imp 31534 31540
imp 31541 89
imp 31542 13587
imp 31530 31543
* 903 1035
s 31545
= 169 31546
imp 31547 89
all 31548
imp 31549 89
* 1 31546
+ 31551 17
= 1156 31552
imp 31553 89
all 31554
imp 31555 89
imp 31556 89
imp 31550 31557
imp 31558 89
= 7 31546
imp 31560 89
all 31561
imp 31562 89
+ 31551 5
= 1156 31564
imp 31565 89
all 31566
imp 31567 89
imp 31568 89
imp 31563 31569
imp 31570 89
imp 31571 104
imp 31559 31572
all 31573
* 298 1156
s 31575
= 169 31576
imp 31577 89
all 31578
imp 31579 89
* 1 31576
+ 31581 17
= 1119 31582
imp 31583 89
all 31584
imp 31585 89
imp 31586 89
imp 31580 31587
imp 31588 89
= 7 31576
imp 31590 89
all 31591
imp 31592 89
+ 31581 5
= 1119 31594
imp 31595 89
all 31596
imp 31597 89
imp 31598 89
imp 31593 31599
imp 31600 89
imp 31601 104
imp 31589 31602
all 31603
all 31604
= 1148 477
imp 31606 89
all 31607
imp 31608 89
imp 31609 89
imp 475 31610
imp 31611 89
= 1148 632
imp 31613 89
all 31614
imp 31615 89
imp 31616 89
imp 631 31617
imp 31618 89
imp 31619 104
imp 31612 31620
all 31621
all 31622
all 31623
spec 645 794 3567
spec 31624 705 31625
spec 31605 379 31626
spec 31574 112 31627
spec 31544 1 31628
mp 31515 31629 3567
mp 31488 31630 3567
subst 31503 112 1 31631 3567
intro 31632
* 6 894
s 31634
= 169 31635
imp 31636 89
all 31637
imp 31638 89
* 1 31635
+ 31640 17
= 1035 31641
imp 31642 89
all 31643
imp 31644 89
imp 31645 89
imp 31639 31646
imp 31647 89
subst 28088 379 5 31473 28149
subst 31648 5 379 31649 3567
mp 31488 31633 31650
subst 31472 379 5 31473 31651
mp 30877 3567 31652
intro 31653
mp 31390 31457 31654
intro 31655
dne 31656
intro 31657
intro 31658
gen 31659
gen 31660
mp 31166 31388 31661
intro 31662
intro 31663
mp 31188 3567 3567
intro 31665
intro 31666
mp 31190 3567 31667
intro 31668
dne 31669
mp 31188 31664 31670
intro 31671
mp 31184 3567 3567
intro 31673
intro 31674
mp 31190 3567 31675
intro 31676
dne 31677
mp 31184 31672 31678
intro 31679
mp 31191 31680 3567
mp 31387 3567 31681
intro 31682
gen 31683
mp 31193 31380 31684
intro 31685
dne 31686
mp 31169 3567 31687
intro 31688
gen 31689
mp 31161 31162 31690
intro 31691
dne 31692
mp 31159 3567 31693
intro 31694
gen 31695
mp 31103 31148 31696
intro 31697
dne 31698
intro 31699
spec 18307 17 18309
mp 102 31701 18311
mp 438 31702 3567
mp 279 31700 31703
intro 31704
intro 31705
gen 31706
mp 31123 31147 31707
mp 31106 31110 31708
intro 31709
intro 31710
intro 31711
gen 31712
gen 31713
gen 31714
gen 31715
mp 679 31093 31716
intro 31717
+ 485 5
= 31719 379
imp 31720 89
all 31721
imp 31722 89
imp 31723 89
imp 631 31724
imp 31725 89
+ 485 17
= 31727 379
imp 31728 89
all 31729
imp 31730 89
imp 31731 89
imp 475 31732
imp 31733 89
= 680 31171
imp 31735 89
all 31736
imp 31737 89
* 31171 1
+ 31739 112
= 31740 527
imp 31741 89
all 31742
imp 31743 89
imp 31744 89
imp 31738 31745
imp 31746 89
= 7 31171
imp 31748 89
all 31749
imp 31750 89
+ 31739 5
= 31752 527
imp 31753 89
all 31754
imp 31755 89
imp 31756 89
imp 31751 31757
imp 31758 89
imp 31759 3709
imp 31747 31760
* 2365 1
+ 31762 17
= 31763 534
imp 31764 89
all 31765
imp 31766 89
imp 31767 89
imp 31204 31768
imp 31769 89
= 7 2365
imp 31771 89
all 31772
imp 31773 89
+ 31762 5
= 31775 534
imp 31776 89
all 31777
imp 31778 89
imp 31779 89
imp 31774 31780
imp 31781 89
imp 31782 104
imp 31770 31783
all 31784
= 602 705
imp 31786 89
all 31787
imp 31788 89
imp 31789 89
imp 601 31790
imp 31791 89
= 304 705
imp 31793 89
all 31794
imp 31795 89
imp 31796 89
imp 302 31797
imp 31798 89
imp 31799 104
imp 31792 31800
all 31801
all 31802
spec 621 127 3567
spec 31803 317 31804
spec 31785 5 31805
spec 31761 1 31806
+ 31176 5
= 527 31808
imp 31809 89
all 31810
imp 31811 89
imp 31812 89
imp 31751 31813
imp 31814 89
imp 31815 31759
* 529 1
+ 31817 5
= 31818 534
imp 31819 89
all 31820
imp 31821 89
imp 31822 89
imp 533 31823
imp 31824 89
imp 543 31825
all 31826
= 705 333
imp 31828 89
all 31829
imp 31830 89
imp 31831 89
imp 322 31832
imp 31833 89
= 324 705
imp 31835 89
all 31836
imp 31837 89
imp 31838 89
imp 322 31839
imp 31840 89
imp 31834 31841
all 31842
all 31843
spec 626 127 3567
spec 31844 112 31845
spec 31827 17 31846
spec 31816 5 31847
mp 484 31848 3567
mp 31734 31807 31849
spec 31816 1 31847
mp 639 31851 3567
mp 31726 31850 31852
intro 31853
intro 31854
gen 31855
gen 31856
gen 31857
gen 31858
gen 31859
mp 646 31718 31860
intro 31861
mp 322 3567 3567
intro 31863
intro 31864
mp 339 3567 31865
intro 31866
dne 31867
mp 322 3567 31868
mp 337 3567 3567
intro 31870
intro 31871
mp 339 3567 31872
intro 31873
dne 31874
spec 31729 1 3567
* 443 5
+ 31877 17
= 31878 1
subst 7010 127 333 3567 7012
= 31878 42
= 485 476
spec 66 318 3567
spec 31882 1 31883
refl 324
law 31885
subst 31881 323 332 31884 31886
subst 31879 333 127 31880 31887
mp 325 31876 31888
intro 31889
mp 31731 3567 31890
intro 31891
gen 31892
mp 336 31875 31893
intro 31894
dne 31895
mp 328 31869 31896
intro 31897
intro 31898
gen 31899
gen 31900
gen 31901
gen 31902
mp 627 31862 31903
intro 31904
imp 588 89
all 31906
+ 583 17
= 584 31908
= 16667 13546
imp 31910 23904
spec 28273 17 28274
spec 31911 583 31912
+ 25517 127
= 31914 1
+ 24788 112
+ 25517 112
= 31916 31917
imp 279 3709
imp 121 31919
spec 214 5 3567
spec 31920 1 31921
= 680 578
imp 31923 89
all 31924
imp 31925 89
+ 1376 112
= 31927 527
+ 24788 127
= 31929 527
imp 31930 204
imp 31928 31931
imp 22402 31932
+ 973 127
= 31934 534
+ 25890 379
= 31936 534
imp 31937 204
imp 31935 31938
imp 22488 31939
all 31940
= 2262 903
imp 31942 89
all 31943
imp 31944 89
+ 939 379
= 31946 705
+ 25753 17
= 31948 705
imp 31949 204
imp 31947 31950
imp 31945 31951
all 31952
all 31953
+ 904 112
= 31955 794
* 903 1
+ 31957 17
= 31958 794
imp 31959 204
imp 31956 31960
imp 23129 31961
all 31962
all 31963
all 31964
= 584 894
= 587 894
imp 31967 204
imp 31966 31968
imp 582 31969
all 31970
all 31971
all 31972
all 31973
spec 596 379 3567
spec 31974 127 31975
spec 31965 17 31976
spec 31954 112 31977
spec 31941 1 31978
spec 31933 5 31979
mp 31926 31980 3567
mp 588 31981 3567
mp 585 31982 3567
mp 108 31922 31983
= 31914 527
= 31916 527
imp 31986 279
imp 31985 31987
imp 22890 31988
+ 973 379
= 31990 534
+ 25890 127
= 31992 534
imp 31993 204
imp 31991 31994
imp 22962 31995
all 31996
+ 939 527
= 31998 705
imp 31999 31950
imp 23036 32000
all 32001
all 32002
spec 31965 112 31976
spec 32003 17 32004
spec 31997 5 32005
spec 31989 1 32006
mp 582 32007 3567
mp 585 32008 3567
mp 588 32009 3567
mp 204 31984 32010
subst 8986 5 1 32011 8988
subst 2333 1 5 32012 22082
refl 31908
law 32014
subst 31918 5 1 32013 32015
= 1 31927
refl 587
law 32018
subst 32017 587 379 3567 32019
subst 28137 587 31908 32016 32020
subst 31915 379 31908 32021 3567
mp 31909 31913 32022
mp 22729 3567 32023
intro 32024
gen 32025
mp 31907 3567 32026
intro 32027
dne 32028
mp 37 3567 32029
intro 32030
gen 32031
mp 605 3567 32032
intro 32033
dne 32034
intro 32035
mp 613 3567 3567
intro 32037
intro 32038
mp 615 3567 32039
intro 32040
dne 32041
mp 613 32036 32042
intro 32043
mp 302 3567 3567
intro 32045
intro 32046
mp 615 3567 32047
intro 32048
dne 32049
mp 302 32044 32050
intro 32051
mp 616 32052 3567
intro 32053
mp 606 3567 3567
intro 32055
intro 32056
mp 608 3567 32057
intro 32058
dne 32059
mp 606 32054 32060
intro 32061
mp 601 3567 3567
intro 32063
intro 32064
mp 608 3567 32065
intro 32066
dne 32067
mp 601 32062 32068
intro 32069
mp 609 32070 3567
intro 32071
intro 32072
gen 32073
gen 32074
gen 32075
gen 32076
mp 622 31905 32077
intro 32078
s 31914
+ 32080 1
= 32081 31914
imp 32082 89
all 32083
imp 32084 89
spec 181 584 3567
+ 31927 1
= 32087 31914
imp 32088 89
all 32089
imp 32090 89
= 32081 31927
imp 32092 89
all 32093
imp 32094 89
+ 25520 379
s 32096
+ 32097 1
+ 25516 127
= 32098 32099
imp 32100 89
all 32101
imp 32102 89
+ 32099 1
= 32104 5
imp 32105 89
all 32106
imp 32107 89
= 32098 5
imp 32109 89
all 32110
imp 32111 89
imp 32108 32112
imp 32103 32113
* 938 127
+ 32115 527
s 32116
+ 32117 1
= 32118 17
imp 32119 89
all 32120
imp 32121 89
= 32118 5
imp 32123 89
all 32124
imp 32125 89
imp 108 32126
imp 32122 32127
all 32128
s 584
spec 125 32130 3567
spec 32129 587 32131
spec 32114 584 32132
+ 25517 578
+ 32134 1
= 32135 31927
imp 32136 89
all 32137
imp 32138 89
= 32081 32134
imp 32140 89
all 32141
imp 32142 89
+ 25520 844
= 32098 32144
imp 32145 89
all 32146
imp 32147 89
+ 32144 1
= 32149 5
imp 32150 89
all 32151
imp 32152 89
imp 32153 32112
imp 32148 32154
+ 583 576
spec 32129 32156 32131
spec 32155 587 32157
+ 25517 576
+ 32159 1
= 32160 32134
imp 32161 89
all 32162
imp 32163 89
= 32081 32159
imp 32165 89
all 32166
imp 32167 89
+ 25520 578
= 32098 32169
imp 32170 89
all 32171
imp 32172 89
+ 32169 1
= 32174 5
imp 32175 89
all 32176
imp 32177 89
imp 32178 32112
imp 32173 32179
+ 583 298
spec 32129 32181 32131
spec 32180 32156 32182
= 32130 32181
= 32080 1
imp 32185 32112
spec 110 32130 3567
spec 32186 32181 32187
= 1 32159
addS 583 112
law 32190
refl 32181
law 32192
subst 32189 32181 32130 32191 32193
mp 32184 32188 32194
mp 32168 32183 32195
+ 25517 1
= 32197 25517
imp 32198 89
all 32199
imp 32200 89
+ 25520 1
= 32202 25520
imp 32203 89
all 32204
imp 32205 89
+ 25520 5
= 32174 32207
imp 32208 89
all 32209
imp 32210 89
imp 22741 32211
imp 32206 32212
+ 32115 1
= 32214 32115
imp 32215 89
all 32216
imp 32217 89
+ 32115 17
+ 32219 1
+ 32115 5
= 32220 32221
imp 32222 89
all 32223
imp 32224 89
imp 108 32225
imp 32218 32226
all 32227
+ 30135 1
= 32229 112
imp 32230 89
all 32231
imp 32232 89
+ 30135 17
+ 32234 1
= 32235 135
imp 32236 89
all 32237
imp 32238 89
imp 108 32239
imp 32233 32240
all 32241
all 32242
spec 144 583 3567
spec 32243 583 32244
spec 32228 298 32245
spec 32213 576 32246
spec 92 583 3567
mp 32201 32247 32248
mp 582 32249 3567
mp 32164 32196 32250
mp 32143 32158 32251
+ 1376 1
= 32253 31927
imp 32254 89
all 32255
imp 32256 89
= 32135 1376
imp 32258 89
all 32259
imp 32260 89
= 32149 25516
imp 32262 89
all 32263
imp 32264 89
+ 25516 1
= 32266 5
imp 32267 89
all 32268
imp 32269 89
imp 32270 32153
imp 32265 32271
+ 32115 938
+ 32273 1
= 32274 17
imp 32275 89
all 32276
imp 32277 89
= 32274 5
imp 32279 89
all 32280
imp 32281 89
imp 108 32282
imp 32278 32283
all 32284
spec 125 32156 3567
spec 32285 586 32286
spec 32272 587 32287
* 578 168
+ 32289 1
= 32290 1376
imp 32291 89
all 32292
imp 32293 89
= 32135 32289
imp 32295 89
all 32296
imp 32297 89
* 844 298
= 32149 32299
imp 32300 89
all 32301
imp 32302 89
+ 32299 1
= 32304 5
imp 32305 89
all 32306
imp 32307 89
imp 32308 32153
imp 32303 32309
* 576 6
spec 32285 32311 32286
spec 32310 586 32312
= 32156 32311
= 32134 1
imp 32315 32153
spec 110 32156 3567
spec 32316 32311 32317
= 1 32289
mulS 576 5
law 32320
refl 32311
law 32322
subst 32319 32311 32156 32321 32323
mp 32314 32318 32324
mp 32298 32313 32325
= 32304 973
imp 32327 89
all 32328
imp 32329 89
imp 28774 32330
imp 28892 32331
= 1097 938
imp 32333 89
all 32334
imp 32335 89
+ 24791 1
= 32337 939
imp 32338 89
all 32339
imp 32340 89
imp 108 32341
imp 32336 32342
all 32343
* 903 17
+ 32345 1
= 32346 148
imp 32347 89
all 32348
imp 32349 89
imp 108 32350
imp 22517 32351
all 32352
all 32353
spec 157 576 3567
spec 32354 576 32355
spec 32344 6 32356
spec 32332 1 32357
mp 28888 32358 28926
mp 186 32359 3567
mp 32294 32326 32360
mp 32261 32288 32361
= 587 587
spec 32255 17 3567
mp 32363 32364 32019
intro 32365
mp 32257 32362 32366
mp 32139 32252 32367
mp 32095 32133 32368
= 587 584
= 31927 1
imp 32371 32108
spec 110 587 3567
spec 32372 584 32373
= 1 31914
refl 584
law 32376
subst 32375 584 379 3567 32377
subst 32371 379 584 32378 3567
mp 32370 32374 32379
mp 32091 32369 32380
mp 32085 32086 32381
intro 32382
mp 186 32383 29086
intro 32384
dne 32385
intro 32386
intro 32387
intro 32388
gen 32389
gen 32390
gen 32391
gen 32392
gen 32393
gen 32394
mp 597 32079 32395
intro 32396
imp 2333 89
spec 210 1 3567
spec 209 5 32399
imp 287 279
spec 206 5 3567
spec 32401 1 32402
mp 200 32403 3567
mp 204 32400 32404
imp 3709 121
spec 110 5 3567
spec 32406 1 32407
subst 2333 1 5 3567 22082
mp 104 32408 32409
mp 108 3567 32410
intro 32411
mp 32398 32405 32412
intro 32413
gen 32414
gen 32415
mp 575 32397 32416
intro 32417
+ 5 332
= 32419 127
spec 22138 332 3567
* 5 443
+ 17 32422
= 32423 1
= 25 42
spec 15 5 3567
spec 32425 332 32426
subst 32424 333 127 31880 32427
mp 32420 32421 32428
intro 32429
mp 22140 3567 32430
intro 32431
gen 32432
mp 336 31875 32433
intro 32434
dne 32435
intro 32436
gen 32437
gen 32438
gen 32439
gen 32440
mp 572 32418 32441
intro 32442
* 6 379
s 32444
* 32445 1
* 31171 17
s 32447
= 32446 32448
imp 32449 89
all 32450
imp 32451 89
imp 23420 32452
all 32453
imp 32454 89
all 32455
imp 204 383
imp 244 32457
all 32458
* 6 527
s 32460
* 32461 1
* 29807 17
s 32463
= 32462 32464
imp 32465 89
all 32466
imp 32467 89
imp 438 32468
all 32469
imp 32470 89
all 32471
imp 32472 89
imp 32459 32473
imp 374 32474
spec 457 17 3567
spec 32475 5 32476
mp 508 32477 3567
mp 515 32478 3567
+ 31176 112
= 5 32480
imp 32481 89
all 32482
imp 32483 89
imp 32484 89
imp 31738 32485
imp 32486 89
imp 714 30877
imp 698 32488
all 32489
all 32490
imp 32491 89
imp 32487 32492
imp 32493 89
imp 32494 89
all 32495
imp 32496 89
s 31877
* 442 379
+ 32499 17
* 32498 32500
+ 379 32501
= 32502 477
imp 32503 89
all 32504
imp 32505 89
imp 32506 89
imp 475 32507
imp 32508 89
* 2365 112
s 32510
* 2364 534
+ 32512 127
* 32511 32513
+ 534 32514
= 32515 536
imp 32516 89
all 32517
imp 32518 89
imp 32519 89
imp 533 32520
imp 32521 89
imp 543 32522
imp 526 32523
all 32524
all 32525
imp 32526 89
imp 32509 32527
imp 32528 89
s 323
* 317 127
+ 32531 5
* 32530 32532
+ 127 32533
spec 32495 32534 3567
= 25 442
imp 32536 89
all 32537
imp 32538 89
imp 121 29970
spec 175 5 3567
spec 32540 317 32541
= 128 442
imp 32543 89
all 32544
imp 32545 89
imp 18412 121
imp 4104 32547
= 128 17
imp 32549 89
all 32550
imp 32551 89
imp 108 650
imp 32552 32553
all 32554
spec 125 5 3567
spec 32555 112 32556
spec 32548 317 32557
mp 3418 32558 3567
+ 2522 1
= 32560 442
imp 32561 89
all 32562
imp 32563 89
= 128 2522
imp 32565 89
all 32566
imp 32567 89
= 2083 9636
imp 32569 89
all 32570
imp 32571 89
+ 9636 1
= 32573 5
imp 32574 89
all 32575
imp 32576 89
imp 32577 18412
imp 32572 32578
= 1104 17
imp 32580 89
all 32581
imp 32582 89
imp 108 5721
imp 32583 32584
all 32585
spec 125 112 3567
spec 32586 2043 32587
spec 32579 317 32588
= 112 2043
imp 13587 18412
spec 110 112 3567
spec 32591 2043 32592
= 1 2522
spec 56 112 3567
refl 2043
law 32596
subst 32594 2043 112 32595 32597
mp 32590 32593 32598
mp 32568 32589 32599
= 32573 583
imp 32601 89
all 32602
imp 32603 89
imp 18412 32604
imp 24660 32605
+ 5827 1
= 32607 1376
imp 32608 89
all 32609
imp 32610 89
imp 108 32611
imp 21403 32612
all 32613
= 32607 148
imp 32615 89
all 32616
imp 32617 89
imp 108 32618
imp 508 32619
all 32620
all 32621
spec 157 51 3567
spec 32622 168 32623
spec 32614 112 32624
spec 32606 112 32625
mp 24656 32626 24669
spec 92 112 3567
mp 23261 32627 32628
mp 32564 32600 32629
mp 32546 32559 32630
mp 32539 32542 32631
mp 475 3567 32632
* 1 32532
+ 32634 127
* 32635 318
+ 32636 5
= 32534 32637
spec 32504 32635 3567
s 485
* 32640 32500
+ 379 32641
* 1 32500
+ 32643 379
* 32644 443
+ 32645 17
= 32642 32646
s 31739
* 31170 527
+ 32649 5
* 32648 32650
+ 527 32651
* 1 32650
+ 32653 527
* 32654 31171
+ 32655 5
= 32652 32656
all 32657
s 31762
* 2364 17
+ 32660 5
* 32659 32661
+ 17 32662
* 1 32661
+ 32664 17
* 32665 2365
+ 32666 5
= 32663 32667
all 32668
all 32669
spec 470 317 3567
spec 32670 127 32671
spec 32658 5 32672
spec 32647 1 32673
mp 32638 32639 32674
intro 32675
mp 32506 32633 32676
intro 32677
mp 32509 3567 32678
= 31817 32514
imp 32680 89
all 32681
imp 32682 89
* 20768 1
= 32684 5
imp 32685 89
all 32686
imp 32687 89
= 17502 20774
imp 32689 89
all 32690
imp 32691 89
imp 32692 89
imp 20772 32693
imp 32694 89
imp 32688 32695
imp 20781 32696
+ 32649 112
* 32448 32698
= 169 30311
imp 32700 89
all 32701
imp 32702 89
+ 30316 17
= 794 32704
imp 32705 89
all 32706
imp 32707 89
imp 32708 89
imp 32703 32709
imp 32710 89
* 30311 1
= 32712 5
imp 32713 89
all 32714
imp 32715 89
+ 794 5
= 32717 32704
imp 32718 89
all 32719
imp 32720 89
imp 32721 89
imp 32703 32722
imp 32723 89
imp 32716 32724
imp 32711 32725
all 32726
* 19715 1
= 32728 5
imp 32729 89
all 32730
imp 32731 89
= 10448 19721
imp 32733 89
all 32734
imp 32735 89
imp 32736 89
imp 19719 32737
imp 32738 89
imp 32732 32739
imp 19728 32740
all 32741
all 32742
+ 1035 5
= 32744 477
imp 32745 89
all 32746
imp 32747 89
imp 32748 89
imp 475 32749
imp 32750 89
imp 489 32751
imp 19751 32752
all 32753
all 32754
all 32755
spec 503 527 3567
spec 32756 379 32757
spec 32743 5 32758
spec 32727 1 32759
spec 32697 32699 32760
mp 543 32761 3567
= 31817 32511
imp 32763 89
all 32764
imp 32765 89
* 19374 127
s 32767
= 32684 32768
imp 32769 89
all 32770
imp 32771 89
* 32768 5
= 32684 32773
imp 32774 89
all 32775
imp 32776 89
imp 32772 32777
= 32712 17
imp 32779 89
all 32780
imp 32781 89
= 32712 69
imp 32783 89
all 32784
imp 32785 89
imp 32782 32786
all 32787
spec 264 32445 3567
spec 32788 32448 32789
spec 32778 32698 32790
* 19816 1
= 32792 32768
imp 32793 89
all 32794
imp 32795 89
imp 5716 32796
spec 32797 5 3567
mp 526 32798 3567
mp 32766 32791 32799
mp 32683 32762 32800
intro 32801
intro 32802
gen 32803
gen 32804
mp 32526 32679 32805
intro 32806
mp 32529 32535 32807
intro 32808
mp 32497 3567 32809
intro 32810
gen 32811
mp 32456 32479 32812
intro 32813
dne 32814
intro 32815
intro 32816
intro 32817
gen 32818
gen 32819
gen 32820
gen 32821
mp 567 32443 32822
intro 32823
mp 475 3567 3567
intro 32825
intro 32826
mp 483 3567 32827
intro 32828
dne 32829
mp 475 3567 32830
mp 481 3567 3567
intro 32832
intro 32833
mp 483 3567 32834
intro 32835
dne 32836
+ 527 17
= 32838 32480
imp 32839 89
all 32840
imp 32841 89
= 31739 17
imp 32843 89
all 32844
+ 2370 127
= 1467 32846
imp 32847 89
all 32848
imp 32849 89
* 8 31171
+ 32851 112
= 32838 32852
spec 32848 8 3567
* 18 2365
+ 32855 127
= 13546 32856
* 5 31171
+ 32858 112
subst 21258 527 32859 3567 28084
* 17 2365
+ 32861 127
+ 32862 1
= 32863 32856
* 2365 5
= 1 32865
refl 31739
law 32867
subst 32866 31739 17 3567 32868
subst 9092 17 31739 32869 9758
+ 32862 32865
= 32871 1
* 1 26155
+ 23994 112
+ 26156 32874
+ 5 32875
+ 26683 32876
+ 32873 32877
+ 1 32878
= 1 32856
= 32856 1
+ 26156 23994
+ 5 32882
+ 26683 32883
+ 32873 32884
+ 1 32885
+ 32886 112
+ 26176 23996
+ 17 32888
+ 24501 32889
+ 27369 32890
+ 5 32891
+ 32892 127
= 32893 1
+ 32885 112
+ 1 32895
+ 32891 127
+ 5 32897
= 32898 8
= 32897 1
+ 32884 112
+ 32873 32901
+ 32890 127
+ 27369 32903
+ 27369 1
= 32904 32905
= 32903 1
+ 32883 112
+ 26683 32908
+ 32889 127
+ 24501 32910
+ 24501 1
= 32911 32912
= 32910 1
+ 32882 112
+ 5 32915
+ 32888 127
+ 17 32917
= 32918 25
+ 32888 1
+ 23996 1
+ 26176 32921
= 32920 32922
+ 26312 5
+ 32924 1
+ 26312 8
= 32925 32926
all 32927
spec 23 26156 3567
spec 32928 23994 32929
spec 32923 112 32930
refl 32916
law 32932
subst 32919 32915 32875 32931 32933
+ 32889 1
+ 17 32920
= 32935 32936
+ 112 8
= 159 32938
all 32939
spec 23 5 3567
spec 32940 32882 32941
spec 32937 112 32942
subst 32914 32916 32876 32934 32943
refl 32909
law 32945
subst 32913 32908 32876 32944 32946
+ 32890 1
+ 24501 32935
= 32948 32949
+ 24503 5
+ 32951 1
+ 24503 8
= 32952 32953
all 32954
spec 23 26683 3567
spec 32955 32883 32956
spec 32950 112 32957
subst 32907 32909 32877 32947 32958
refl 32902
law 32960
subst 32906 32901 32877 32959 32961
+ 32891 1
+ 27369 32948
= 32963 32964
+ 27375 5
+ 32966 1
+ 27375 8
= 32967 32968
all 32969
spec 23 32873 3567
spec 32970 32884 32971
spec 32965 112 32972
subst 32900 32902 32878 32962 32973
refl 32896
law 32975
subst 32899 32895 32878 32974 32976
+ 32892 1
+ 5 32963
= 32978 32979
spec 23 1 3567
spec 22 32885 32981
spec 32980 112 32982
subst 32894 32896 32879 32977 32983
= 32856 16667
= 32855 1
+ 26155 379
+ 51 32987
* 13 32988
+ 26147 527
+ 51 32990
* 17732 32991
= 32992 1
+ 32873 26683
+ 1 32994
+ 32995 32883
+ 27369 24501
+ 5 32997
+ 32998 32889
= 32999 1
+ 32994 32883
+ 1 33001
+ 32997 32889
+ 5 33003
= 33004 8
+ 32997 1
+ 27369 32912
= 33006 33007
spec 32970 26683 32971
spec 33008 32883 33009
refl 33002
law 33011
subst 33005 33001 32885 33010 33012
+ 32998 1
+ 5 33006
= 33014 33015
spec 22 32994 32981
spec 33016 32883 33017
subst 33000 33002 32886 33013 33018
* 1 32988
* 5 32988
+ 33020 33021
* 5 32991
* 17 32991
+ 33023 33024
= 33025 1
+ 32995 33021
+ 32998 33024
= 33028 33014
= 33024 1
* 5 32987
+ 23882 33031
* 17 51
* 17 32990
+ 33033 33034
= 33035 1
+ 5 33031
+ 17 33034
= 33038 25
+ 26147 1
* 17 33040
+ 26176 70
= 33041 33042
spec 27318 26155 27319
spec 33043 379 33044
refl 33037
law 33046
subst 33039 33031 32882 33045 33047
+ 1 33034
= 33035 33049
spec 53 5 3567
refl 33032
law 33052
subst 33050 23882 5 33051 33053
subst 33036 33037 32883 33048 33054
* 17 231
+ 33033 70
= 33056 33057
spec 27318 51 27319
spec 33058 32987 33059
subst 33030 33032 32883 33055 33060
refl 33027
law 33062
subst 33029 33021 32883 33061 33063
+ 1 33024
= 33025 33065
= 33023 1
* 1 32987
+ 52 33068
* 5 32990
+ 23882 33070
= 33071 1
+ 1 33068
+ 5 33070
= 33074 8
* 5 33040
+ 27369 59
= 33076 33077
spec 74 1 3567
spec 73 26155 33079
spec 33078 379 33080
refl 33073
law 33082
subst 33075 33068 32994 33081 33083
+ 1 33070
= 33071 33085
refl 33069
law 33087
subst 33086 52 1 23885 33088
subst 33072 33073 32995 33084 33089
* 5 231
+ 23882 59
= 33091 33092
spec 73 51 33079
spec 33093 32987 33094
subst 33067 33069 32995 33090 33095
refl 33022
law 33097
subst 33066 33020 32995 33096 33098
subst 33026 33027 32996 33064 33099
= 17733 17737
spec 80 1 3567
spec 79 5 33102
spec 33101 32988 33103
subst 32993 33022 32996 33100 33104
subst 32993 32996 32886 33019 33105
* 13 31171
* 17732 2365
= 33108 17733
= 2365 1
+ 32987 51
+ 32990 51
= 33112 1
+ 26155 7054
+ 26147 231
+ 51 33040
= 33115 33116
+ 26178 8
+ 26178 1
+ 5 33119
= 33118 33120
all 33121
spec 34 26155 3567
spec 33122 51 33123
spec 33117 379 33124
+ 26155 7071
+ 26147 7073
= 33127 33040
refl 33126
law 33129
subst 33128 7071 7054 7072 33130
+ 32990 1
+ 26147 1104
= 33132 33133
+ 26178 5
+ 33135 1
= 33136 33118
all 33137
spec 23 26155 3567
spec 33138 379 33139
spec 33134 51 33140
subst 33113 33126 33114 33131 33141
subst 33113 33114 32988 33125 33142
s 32987
= 1 33112
+ 32987 0
s 33146
+ 32990 0
s 33148
= 33149 193
add0 32987
law 33151
refl 33147
law 33153
subst 33150 33146 32987 33152 33154
addS 32987 0
law 33156
subst 33113 33147 33144 33155 33157
refl 33111
law 33159
subst 33145 33111 33144 33158 33160
= 2365 193
= 2364 1
+ 51 127
* 33164 379
* 7054 527
= 33166 1
+ 379 26155
spec 4779 26155 4780
+ 9636 26155
+ 2507 26147
+ 1 26147
= 33171 33172
spec 56 379 3567
refl 33170
law 33175
subst 33173 9636 379 33174 33176
= 27325 27327
spec 25600 127 25601
spec 33178 379 33179
subst 33167 33170 33168 33177 33180
subst 33167 33168 32987 33169 33181
= 2364 23987
= 578 1
+ 127 51
spec 27776 51 27777
= 1 7071
= 7071 1
s 23743
= 7077 193
add0 127
law 33191
refl 33189
law 33193
subst 33190 23743 127 33192 33194
addS 127 0
law 33196
subst 33188 33189 576 33195 33197
refl 33185
law 33199
subst 33187 33185 576 33198 33200
subst 33184 33185 33164 33186 33201
refl 31170
law 33203
subst 33183 576 33164 33202 33204
subst 33163 33165 32987 33182 33205
refl 31171
law 33207
subst 33162 31170 32987 33206 33208
subst 33110 33144 33111 33161 33209
subst 33110 33111 32988 33143 33210
refl 33107
law 33212
subst 33109 31171 32988 33211 33213
= 32855 2370
spec 32425 1 32426
refl 32851
law 33217
subst 33215 8 13 33216 33218
subst 32986 33107 32989 33214 33219
subst 32986 32989 32886 33106 33220
refl 32852
law 33222
subst 32985 32851 32886 33221 33223
subst 32881 32887 32879 32984 33224
subst 32880 32852 32879 33225 33223
+ 32876 32995
+ 23996 127
+ 26176 33228
+ 17 33229
+ 33230 32998
= 33231 1
+ 26683 32875
+ 32873 33233
+ 1 33234
+ 5 33235
+ 24501 33229
+ 27369 33237
+ 5 33238
+ 17 33239
= 33240 1
+ 5 33234
+ 1 33242
+ 17 33238
+ 5 33244
= 33245 8
= 33244 1
+ 5 33233
+ 32873 33248
+ 17 33237
+ 27369 33250
= 33251 32905
+ 17 32912
+ 24501 25
= 33253 33254
+ 5 113
= 32938 33256
all 33257
spec 34 5 3567
spec 33258 26683 33259
spec 33255 32875 33260
refl 33249
law 33262
subst 33252 33248 32877 33261 33263
+ 17 32905
+ 27369 25
= 33265 33266
spec 33258 32873 33259
spec 33267 33233 33268
subst 33247 33249 32878 33264 33269
refl 33243
law 33271
subst 33246 33242 32878 33270 33272
spec 33258 1 33259
spec 32 33234 33274
subst 33241 33243 32879 33273 33275
+ 32875 32995
+ 5 33277
+ 33229 32998
+ 17 33279
= 33280 25
= 33279 1
+ 26683 32874
+ 32873 33283
+ 1 33284
+ 26156 33285
+ 24501 33228
+ 27369 33287
+ 5 33288
+ 26176 33289
= 33290 1
+ 26156 33284
+ 1 33292
+ 26176 33288
+ 5 33294
= 33295 8
= 33294 1
+ 26156 33283
+ 32873 33298
+ 26176 33287
+ 27369 33300
= 33301 32905
+ 26176 32912
+ 26176 1
+ 24501 33304
= 33303 33305
+ 26312 1
+ 5 33307
= 32926 33308
all 33309
spec 34 26156 3567
spec 33310 26683 33311
spec 33306 32874 33312
refl 33299
law 33314
subst 33302 33298 33233 33313 33315
+ 26176 32905
+ 27369 33304
= 33317 33318
spec 33310 32873 33311
spec 33319 33283 33320
subst 33297 33299 33234 33316 33321
refl 33293
law 33323
subst 33296 33292 33234 33322 33324
+ 26176 8
+ 5 33304
= 33326 33327
spec 33310 1 33311
spec 33328 33284 33329
subst 33291 33293 33235 33325 33330
+ 32874 32995
+ 26156 33332
+ 33228 32998
+ 26176 33334
= 33335 33304
= 33334 1
+ 26683 112
+ 32873 33338
+ 1 33339
+ 23994 33340
+ 24501 127
+ 27369 33342
+ 5 33343
+ 23996 33344
= 33345 1
+ 23994 33339
+ 1 33347
+ 23996 33343
+ 5 33349
= 33350 8
= 33349 1
+ 23994 33338
+ 32873 33353
+ 23996 33342
+ 27369 33355
= 33356 32905
+ 23996 32912
+ 24501 32921
= 33358 33359
+ 25629 8
+ 5 25645
= 33361 33362
all 33363
spec 34 23994 3567
spec 33364 26683 33365
spec 33360 112 33366
refl 33354
law 33368
subst 33357 33353 33283 33367 33369
+ 23996 32905
+ 27369 32921
= 33371 33372
spec 33364 32873 33365
spec 33373 33338 33374
subst 33352 33354 33284 33370 33375
refl 33348
law 33377
subst 33351 33347 33284 33376 33378
+ 23996 8
+ 5 32921
= 33380 33381
spec 33364 1 33365
spec 33382 33339 33383
subst 33346 33348 33285 33379 33384
+ 112 32995
+ 23994 33386
+ 127 32998
+ 23996 33388
= 33389 32921
= 33388 1
+ 112 32994
+ 1 33392
+ 127 32997
+ 5 33394
= 33395 8
= 33394 1
+ 112 26683
+ 32873 33398
+ 127 24501
+ 27369 33400
= 33401 32905
= 128 16667
spec 15 112 3567
spec 33403 26683 33404
refl 33399
law 33406
subst 33402 33398 33338 33405 33407
+ 127 32905
+ 27369 128
= 33409 33410
spec 16598 32873 16599
spec 33411 26683 33412
subst 33397 33399 33339 33408 33413
refl 33393
law 33415
subst 33396 33392 33339 33414 33416
+ 5 128
= 25672 33418
spec 16598 1 16599
spec 33419 32994 33420
subst 33391 33393 33340 33417 33421
refl 33387
law 33423
subst 33390 33386 33340 33422 33424
+ 33228 1
+ 23996 128
= 33426 33427
+ 25629 5
+ 33429 1
= 33430 33361
all 33431
spec 23 23994 3567
spec 33432 112 33433
spec 33428 32995 33434
subst 33337 33387 33341 33425 33435
subst 33337 33341 33285 33385 33436
refl 33333
law 33438
subst 33336 33332 33285 33437 33439
+ 33229 1
+ 26176 33426
= 33441 33442
spec 32928 32874 32929
spec 33443 32995 33444
subst 33282 33333 33286 33440 33445
subst 33282 33286 33235 33331 33446
refl 33278
law 33448
subst 33281 33277 33235 33447 33449
+ 33230 1
+ 17 33441
= 33451 33452
spec 32940 32875 32941
spec 33453 32995 33454
subst 33232 33278 33236 33450 33455
subst 33232 33236 32879 33276 33456
+ 32876 31739
+ 33230 32865
= 33459 33451
= 32865 1
* 32988 1
* 32991 5
= 33463 1
* 32987 1
+ 55 33465
* 32990 5
+ 734 33467
= 33468 1
+ 1 33465
+ 5 33467
= 33471 8
= 33467 1
* 26155 1
+ 33474 26690
* 26147 5
+ 33476 24509
= 33477 1
+ 32873 26690
+ 27369 24509
= 33480 32905
refl 33479
law 33482
subst 33481 26690 26683 26695 33483
= 33477 27334
= 33476 1
* 127 26683
* 379 24501
= 33488 1
* 5110 379
* 23994 1
* 5 26690
= 33491 33492
spec 85 127 5107
spec 33493 379 33494
* 26654 379
* 24007 527
= 33497 23987
= 26690 26683
spec 66 127 3567
spec 33499 1 33500
refl 33496
law 33502
subst 33498 26654 5110 33501 33503
= 1 33497
spec 27050 1 27051
spec 26638 379 33506
subst 33505 33496 33487 33507 33503
subst 33489 33496 33490 33504 33508
subst 33489 33490 32873 33495 33509
* 127 26690
* 379 24509
= 33512 26690
refl 33511
law 33514
subst 33513 26690 26683 26695 33515
spec 27541 1 27542
subst 33486 33511 33487 33516 33517
subst 33486 33487 32873 33510 33518
refl 33475
law 33520
subst 33485 33474 32873 33519 33521
subst 33478 33479 32994 33484 33522
* 32990 1
+ 27539 23962
= 33524 33525
* 33135 1
+ 27565 59
= 33527 33528
all 33529
spec 80 26155 3567
spec 33530 379 33531
spec 33526 1 33532
subst 33473 33475 32994 33523 33533
refl 33470
law 33535
subst 33472 33465 32994 33534 33536
+ 1 33467
= 33468 33538
refl 33466
law 33540
subst 33539 55 1 13825 33541
subst 33469 33470 32995 33537 33542
* 32991 1
+ 55 33524
= 33544 33545
spec 25600 32987 25601
spec 33546 1 33547
subst 33464 33466 32995 33543 33548
= 32865 64
subst 33550 31171 32988 33211 32868
subst 33461 33462 32995 33549 33551
refl 33458
law 33553
subst 33460 31739 32995 33552 33554
+ 1 32865
= 32871 33556
= 32862 1
= 32862 16667
= 32861 1
= 32861 70
refl 32858
law 33562
subst 33561 31171 32988 33211 33563
subst 33560 33021 32883 33061 33564
refl 32859
law 33566
subst 33559 32858 32883 33565 33567
subst 33558 32908 32876 32944 33568
+ 32859 31739
refl 33570
law 33571
subst 33557 32859 32876 33569 33572
subst 32872 33458 33227 33555 33573
subst 32872 33227 32879 33457 33574
subst 32872 32879 32852 33226 33575
subst 32864 31739 17 32870 33576
subst 32857 32859 527 32860 33577
mp 32853 32854 33578
intro 33579
mp 32850 3567 33580
intro 33581
gen 33582
mp 32845 3567 33583
intro 33584
dne 33585
mp 32842 3567 33586
intro 33587
gen 33588
mp 480 32837 33589
intro 33590
dne 33591
mp 494 32831 33592
intro 33593
intro 33594
intro 33595
gen 33596
gen 33597
gen 33598
gen 33599
gen 33600
mp 504 32824 33601
intro 33602
+ 18628 17
* 681 33604
+ 112 33605
= 33606 1
* 1 23979
* 112 112
* 17 33609
* 1 33610
+ 17 23979
+ 5 33612
+ 33611 33613
+ 33608 33614
+ 5100 33615
+ 64 33616
* 5 33604
+ 33618 112
* 33619 576
+ 33620 17
= 1 33621
= 33621 1
+ 33611 33612
+ 33608 33624
+ 5100 33625
+ 64 33626
+ 33627 5
* 112 127
* 5 33629
* 127 127
* 112 33631
* 5 33632
+ 112 33629
+ 33633 33634
+ 33630 33635
+ 26188 33636
+ 4790 33637
+ 33638 17
= 33639 1
+ 33626 5
+ 64 33641
+ 33637 17
+ 4790 33643
= 33644 17591
= 33643 1
+ 33625 5
+ 5100 33647
+ 33636 17
+ 26188 33649
= 33650 26217
= 33649 1
+ 33624 5
+ 33608 33653
+ 33635 17
+ 33630 33655
+ 33630 1
= 33656 33657
= 33655 1
+ 33612 5
+ 33611 33660
+ 33634 17
+ 33633 33662
+ 33633 1
= 33663 33664
= 33662 1
+ 5 23979
+ 17 33667
+ 112 25
+ 17 113
= 33669 33670
all 33419
spec 34 17 3567
spec 33672 5 33673
spec 33671 23979 33674
+ 17 26876
+ 33629 17
+ 112 33677
= 33678 113
+ 33629 1
+ 1 33629
= 33680 33681
spec 15 23979 3567
spec 33682 5 33683
refl 33676
law 33685
subst 33679 26876 33667 33684 33686
+ 33634 1
+ 112 33680
= 33688 33689
spec 25674 23979 25675
spec 33690 5 33691
subst 33666 33676 33668 33687 33692
subst 33666 33668 33613 33675 33693
refl 33661
law 33695
subst 33665 33660 33613 33694 33696
+ 33635 1
+ 33633 33688
= 33698 33699
* 379 379
* 127 33701
* 17 33702
+ 33703 5
+ 33704 1
+ 33703 8
= 33705 33706
all 33707
spec 23 33611 3567
spec 33708 33612 33709
spec 33700 5 33710
subst 33659 33661 33614 33697 33711
refl 33654
law 33713
subst 33658 33653 33614 33712 33714
+ 33636 1
+ 33630 33698
= 33716 33717
* 17 26155
+ 33719 5
+ 33720 1
+ 33719 8
= 33721 33722
all 33723
spec 23 33608 3567
spec 33724 33624 33725
spec 33718 5 33726
subst 33652 33654 33615 33715 33727
refl 33648
law 33729
subst 33651 33647 33615 33728 33730
+ 33637 1
+ 26188 33716
= 33732 33733
spec 26593 33625 26594
spec 33734 5 33735
subst 33646 33648 33616 33731 33736
refl 33642
law 33738
subst 33645 33641 33616 33737 33739
+ 33638 1
+ 4790 33732
= 33741 33742
spec 27796 33626 27797
spec 33743 5 33744
subst 33640 33642 33617 33740 33745
= 33621 42
= 33620 1
+ 33608 17
+ 64 33749
+ 51 112
* 33750 33751
+ 33630 112
+ 4790 33753
* 33754 33164
= 33755 1
+ 64 5100
+ 33757 33625
+ 4790 26188
+ 33759 1
+ 4790 26217
= 33760 33761
spec 27796 5100 27797
spec 33762 33625 33763
* 64 33751
* 33749 33751
+ 33765 33766
* 4790 33164
* 33753 33164
+ 33768 33769
= 33770 1
+ 33757 33766
+ 33759 33769
= 33773 33760
= 33769 1
+ 33608 33611
+ 33776 33612
+ 33630 33633
+ 33778 1
+ 33630 33664
= 33779 33780
spec 33724 33611 33725
spec 33781 33612 33782
* 33608 33751
* 17 33751
+ 33784 33785
* 33630 33164
* 112 33164
+ 33787 33788
= 33789 1
+ 33776 33785
+ 33778 33788
= 33792 33779
= 33788 1
+ 33033 23979
* 112 51
+ 33796 33629
= 33797 33681
spec 53 17 3567
refl 33795
law 33800
subst 33798 33033 17 33799 33801
* 112 231
+ 33796 253
= 33803 33804
* 127 8
+ 15413 26654
= 33806 33807
all 33808
spec 74 17 3567
spec 33809 51 33810
spec 33805 112 33811
subst 33794 33795 33612 33802 33812
refl 33791
law 33814
subst 33793 33785 33612 33813 33815
+ 1 33788
= 33789 33817
= 33787 1
* 33608 51
* 33608 112
+ 33820 33821
* 33630 51
* 33630 127
+ 33823 33824
= 33825 1
+ 33608 33821
+ 33630 33824
= 33828 33657
= 33824 1
* 23979 112
* 1 33831
* 33629 127
* 5 33833
= 33834 59
* 33629 1
* 112 26654
= 33836 33837
* 15413 1
* 127 59
= 33839 33840
all 33841
spec 86 17 3567
spec 33842 112 33843
spec 33838 112 33844
refl 33832
law 33846
subst 33835 33831 33610 33845 33847
* 33630 1
* 5 33836
= 33849 33850
spec 85 23979 5107
spec 33851 112 33852
subst 33830 33832 33611 33848 33853
refl 33827
law 33855
subst 33829 33821 33611 33854 33856
+ 1 33824
= 33825 33858
spec 53 33608 3567
refl 33822
law 33861
subst 33859 33820 33608 33860 33862
subst 33826 33827 33776 33857 33863
* 33630 231
+ 33823 33849
= 33865 33866
* 33719 8
* 33719 5
* 33719 1
+ 33869 33870
= 33868 33871
all 33872
spec 74 33608 3567
spec 33873 51 33874
spec 33867 112 33875
subst 33819 33822 33776 33864 33876
refl 33786
law 33878
subst 33818 33784 33776 33877 33879
subst 33790 33791 33777 33816 33880
* 33753 1
+ 33849 253
= 33882 33883
* 33720 1
+ 33870 59
= 33885 33886
all 33887
spec 80 33608 3567
spec 33888 17 33889
spec 33884 33751 33890
subst 33775 33786 33777 33881 33891
subst 33775 33777 33625 33783 33892
refl 33772
law 33894
subst 33774 33766 33625 33893 33895
+ 1 33769
= 33770 33897
= 33768 1
* 64 51
+ 33900 4199
* 4790 51
+ 33902 4791
= 33903 1
+ 64 4199
+ 4790 4791
= 33906 17591
refl 33905
law 33908
subst 33907 4199 5100 5109 33909
+ 1 4791
= 33903 33911
spec 53 64 3567
refl 33901
law 33914
subst 33912 33900 64 33913 33915
subst 33904 33905 33757 33910 33916
* 4790 231
+ 33902 5104
= 33918 33919
spec 27756 51 27757
spec 33920 112 33921
subst 33899 33901 33757 33917 33922
refl 33767
law 33924
subst 33898 33765 33757 33923 33925
subst 33771 33772 33758 33896 33926
* 33754 1
+ 5104 33882
= 33928 33929
spec 26880 33749 26881
spec 33930 33751 33931
subst 33756 33767 33758 33927 33932
subst 33756 33758 33627 33764 33933
* 33750 298
* 33754 576
= 33936 33928
= 576 1
+ 112 51
spec 33403 51 33404
= 1 33185
= 33185 1
s 23662
= 33189 193
add0 112
law 33945
refl 33943
law 33947
subst 33944 23662 112 33946 33948
addS 112 0
law 33950
subst 33942 33943 298 33949 33951
refl 33939
law 33953
subst 33941 33939 298 33952 33954
subst 33938 33939 33751 33940 33955
refl 33935
law 33957
subst 33937 298 33751 33956 33958
* 1 576
= 33620 33960
= 33619 1
+ 64 33608
+ 33963 17
+ 4790 33630
+ 33965 1
+ 4790 33657
= 33966 33967
spec 27796 33608 27797
spec 33968 17 33969
= 33619 13546
= 33618 1
* 1 33667
* 5 25
+ 4790 59
= 33974 33975
spec 73 5 33079
spec 33976 23979 33977
= 33618 59
= 33604 1
= 33604 42
= 26654 5110
spec 66 112 3567
spec 33982 17 33983
refl 460
law 33985
subst 33981 363 23979 33984 33986
subst 33980 26876 33667 33684 33987
refl 463
law 33989
subst 33979 460 33667 33988 33990
subst 33972 33973 33963 33978 33991
refl 464
law 33993
subst 33971 463 33963 33992 33994
subst 33962 33964 33750 33970 33995
refl 465
law 33997
subst 33961 464 33750 33996 33998
subst 33748 33935 33752 33959 33999
subst 33748 33752 33627 33934 34000
refl 466
law 34002
subst 33747 465 33627 34001 34003
subst 33623 33628 33617 33746 34004
subst 33622 466 33617 34005 34003
+ 33611 33667
+ 33608 34007
+ 5100 34008
+ 64 34009
+ 17 34010
+ 17 33629
+ 33633 34012
+ 33630 34013
+ 26188 34014
+ 4790 34015
+ 112 34016
= 34017 1
+ 17 34009
+ 64 34019
+ 112 34015
+ 4790 34021
= 34022 17591
= 34021 1
+ 17 34008
+ 5100 34025
+ 112 34014
+ 26188 34027
= 34028 26217
= 34027 1
+ 17 34007
+ 33608 34031
+ 112 34013
+ 33630 34033
= 34034 33657
= 34033 1
+ 33611 33668
+ 112 34012
+ 33633 34038
= 34039 33664
refl 34037
law 34041
subst 34040 33668 33613 33675 34042
+ 112 33664
+ 33633 113
= 34044 34045
spec 33672 33611 33673
spec 34046 33667 34047
subst 34036 34037 33614 34043 34048
refl 34032
law 34050
subst 34035 34031 33614 34049 34051
+ 112 33657
+ 33630 113
= 34053 34054
spec 33672 33608 33673
spec 34055 34007 34056
subst 34030 34032 33615 34052 34057
refl 34026
law 34059
subst 34029 34025 33615 34058 34060
+ 112 26217
+ 26188 113
= 34062 34063
spec 33672 5100 33673
spec 34064 34008 34065
subst 34024 34026 33616 34061 34066
refl 34020
law 34068
subst 34023 34019 33616 34067 34069
+ 112 17591
+ 4790 113
= 34071 34072
spec 33672 64 33673
spec 34073 34009 34074
subst 34018 34020 33617 34070 34075
= 33606 113
= 33605 1
+ 1 17664
+ 51 34079
* 34080 33667
+ 5 26153
+ 51 34082
* 34083 34012
= 34084 1
+ 5100 33776
+ 64 34086
+ 33667 34087
+ 26188 33778
+ 4790 34089
+ 34012 34090
= 34091 1
+ 33611 23979
+ 33608 34093
+ 5100 34094
+ 64 34095
+ 5 34096
+ 33633 33629
+ 33630 34098
+ 26188 34099
+ 4790 34100
+ 17 34101
= 34102 1
+ 5 34095
+ 64 34104
+ 17 34100
+ 4790 34106
= 34107 17591
= 34106 1
+ 5 34094
+ 5100 34110
+ 17 34099
+ 26188 34112
= 34113 26217
= 34112 1
+ 5 34093
+ 33608 34116
+ 17 34098
+ 33630 34118
= 34119 33657
+ 17 33664
+ 33633 25
= 34121 34122
spec 33258 33611 33259
spec 34123 23979 34124
refl 34117
law 34126
subst 34120 34116 34007 34125 34127
+ 17 33657
+ 33630 25
= 34129 34130
spec 33258 33608 33259
spec 34131 34093 34132
subst 34115 34117 34008 34128 34133
refl 34111
law 34135
subst 34114 34110 34008 34134 34136
+ 17 26217
+ 26188 25
= 34138 34139
spec 33258 5100 33259
spec 34140 34094 34141
subst 34109 34111 34009 34137 34142
refl 34105
law 34144
subst 34108 34104 34009 34143 34145
+ 17 17591
+ 4790 25
= 34147 34148
spec 33258 64 33259
spec 34149 34095 34150
subst 34103 34105 34010 34146 34151
+ 23979 34087
+ 5 34153
+ 33629 34090
+ 17 34155
= 34156 25
= 34155 1
+ 23979 34086
+ 64 34159
+ 33629 34089
+ 4790 34161
= 34162 17591
= 34161 1
+ 23979 33776
+ 5100 34165
+ 33629 33778
+ 26188 34167
= 34168 26217
= 34167 1
+ 23979 33611
+ 33608 34171
+ 33629 33633
+ 33630 34173
= 34174 33657
spec 33682 33611 33683
refl 34172
law 34177
subst 34175 34171 34093 34176 34178
+ 33629 33657
+ 33630 33680
= 34180 34181
+ 26155 8
+ 26155 1
+ 5 34184
= 34183 34185
all 34186
spec 34 23979 3567
spec 34187 33608 34188
spec 34182 33611 34189
subst 34170 34172 34094 34179 34190
refl 34166
law 34192
subst 34169 34165 34094 34191 34193
+ 33629 26217
+ 26188 33680
= 34195 34196
spec 34187 5100 34188
spec 34197 33776 34198
subst 34164 34166 34095 34194 34199
refl 34160
law 34201
subst 34163 34159 34095 34200 34202
+ 33629 17591
+ 4790 33680
= 34204 34205
spec 34187 64 34188
spec 34206 34086 34207
subst 34158 34160 34096 34203 34208
refl 34154
law 34210
subst 34157 34153 34096 34209 34211
+ 34012 1
+ 17 33680
= 34213 34214
spec 32940 23979 32941
spec 34215 34087 34216
subst 34092 34154 34097 34212 34217
subst 34092 34097 34010 34152 34218
* 51 33667
* 34079 33667
+ 34220 34221
* 51 34012
* 34082 34012
+ 34223 34224
= 34225 1
+ 33667 34221
+ 34012 34224
= 34228 34213
= 34224 1
+ 5100 33611
+ 33963 34231
+ 26188 33633
+ 33965 34233
= 34234 1
+ 33608 34231
+ 64 34236
+ 33630 34233
+ 4790 34238
= 34239 17591
+ 33630 26217
+ 26188 33657
= 34241 34242
+ 33719 1
+ 5 34244
= 33722 34245
all 34246
spec 34 33608 3567
spec 34247 5100 34248
spec 34243 33611 34249
refl 34237
law 34251
subst 34240 34236 34086 34250 34252
spec 33968 34231 33969
subst 34235 34237 34087 34253 34254
* 17664 33667
+ 33973 34256
* 5 34012
* 26153 34012
+ 34258 34259
= 34260 1
+ 33963 34256
+ 33965 34259
= 34263 33966
= 34259 1
* 17664 5
* 17664 23979
+ 34266 34267
* 26153 17
* 26153 33629
+ 34269 34270
= 34271 1
+ 5100 34267
+ 26188 34270
= 34274 26217
= 34270 1
* 112 23979
* 1 34277
* 127 33629
* 5 34279
= 34280 59
= 34279 1
* 363 112
* 18628 127
= 34284 5110
refl 34283
law 34286
subst 34285 363 23979 33984 34287
= 1 34284
* 18628 1
* 127 253
= 34290 34291
spec 26639 17 26640
spec 34292 112 34293
subst 34289 34283 34277 34294 34287
subst 34282 34283 33831 34288 34295
subst 34282 33831 33610 33845 34296
refl 34278
law 34298
subst 34281 34277 33610 34297 34299
* 26153 1
* 5 26654
= 34301 34302
spec 85 112 5107
spec 34303 23979 34304
subst 34276 34278 33611 34300 34305
refl 34273
law 34307
subst 34275 34267 33611 34306 34308
+ 1 34270
= 34271 34310
= 34269 1
* 1 148
* 5 146
= 34314 59
spec 33982 5 33983
refl 34313
law 34317
subst 34315 148 5099 34316 34318
spec 34303 5 34304
subst 34312 34313 5100 34319 34320
refl 34268
law 34322
subst 34311 34266 5100 34321 34323
subst 34272 34273 34231 34309 34324
* 26153 25
+ 34269 34301
= 34326 34327
* 23973 8
* 23973 5
* 23973 1
+ 34330 34331
= 34329 34332
all 34333
spec 74 17664 3567
spec 34334 5 34335
spec 34328 23979 34336
subst 34265 34268 34231 34325 34337
refl 34262
law 34339
subst 34264 34256 34231 34338 34340
+ 1 34259
= 34260 34342
refl 34257
law 34344
subst 34343 33973 33963 33978 34345
subst 34261 34262 34232 34341 34346
* 34082 1
+ 59 34301
= 34348 34349
spec 79 17664 33102
spec 34350 33667 34351
subst 34230 34257 34232 34347 34352
subst 34230 34232 34087 34255 34353
refl 34227
law 34355
subst 34229 34221 34087 34354 34356
+ 1 34224
= 34225 34358
= 34223 1
* 51 23979
+ 734 34361
* 51 33629
+ 5827 34363
= 34364 1
+ 5 34361
+ 17 34363
= 34367 25
spec 56 23979 3567
refl 34366
law 34370
subst 34368 34361 23979 34369 34371
+ 1 34363
= 34364 34373
refl 34362
law 34375
subst 34374 734 5 26957 34376
subst 34365 34366 33667 34372 34377
* 51 25
+ 5827 55
= 34379 34380
spec 26807 5 26808
spec 34381 23979 34382
subst 34360 34362 33667 34378 34383
refl 34222
law 34385
subst 34359 34220 33667 34384 34386
subst 34226 34227 34088 34357 34387
* 34083 1
+ 55 34348
= 34389 34390
spec 25600 34079 25601
spec 34391 33667 34392
subst 34085 34222 34088 34388 34393
subst 34085 34088 34010 34219 34394
* 34080 460
* 34083 33604
= 34397 34389
refl 34396
law 34399
subst 34398 460 33667 33988 34400
* 1 33604
= 33605 34402
= 681 1
+ 34079 51
+ 34082 51
= 34406 1
+ 51 17664
+ 1 34408
+ 5 231
= 34410 7062
spec 34 1 3567
spec 33 51 34412
spec 34411 17664 34413
+ 17664 51
+ 1 34415
+ 26153 51
+ 5 34417
= 34418 8
+ 26153 1
+ 1 26153
= 34420 34421
spec 15 17664 3567
spec 34422 51 34423
refl 34416
law 34425
subst 34419 34415 34408 34424 34426
+ 34082 1
+ 5 34420
= 34428 34429
spec 22 17664 32981
spec 34430 51 34431
subst 34407 34416 34409 34427 34432
subst 34407 34409 34080 34414 34433
s 34079
= 1 34406
+ 34079 0
s 34437
+ 34082 0
s 34439
= 34440 193
add0 34079
law 34442
refl 34438
law 34444
subst 34441 34437 34079 34443 34445
addS 34079 0
law 34447
subst 34407 34438 34435 34446 34448
refl 34405
law 34450
subst 34436 34405 34435 34449 34451
= 681 193
= 583 1
* 33751 1
* 33164 5
= 34456 1
+ 55 253
+ 734 15413
= 34459 1
+ 1 253
+ 5 15413
= 34462 8
spec 33982 1 33983
refl 34461
law 34465
subst 34463 253 17664 34464 34466
+ 1 15413
= 34459 34468
refl 34458
law 34470
subst 34469 55 1 13825 34471
subst 34460 34461 34079 34467 34472
* 33164 1
+ 55 26654
= 34474 34475
spec 25600 112 25601
spec 34476 1 34477
subst 34457 34458 34079 34473 34478
= 583 64
refl 303
law 34481
subst 34480 298 33751 33956 34482
subst 34454 34455 34079 34479 34483
refl 459
law 34485
subst 34453 303 34079 34484 34486
subst 34404 34435 34405 34452 34487
subst 34404 34405 34080 34434 34488
refl 461
law 34490
subst 34403 459 34080 34489 34491
subst 34078 34396 34081 34401 34492
subst 34078 34081 34010 34395 34493
refl 462
law 34495
subst 34077 461 34010 34494 34496
subst 33607 34011 33617 34076 34497
subst 33607 33617 466 34006 34498
gen 34499
gen 34500
gen 34501
gen 34502
mp 471 33603 34503
intro 34504
imp 438 32452
all 34506
imp 34507 89
all 34508
imp 34509 89
imp 204 34510
all 34511
spec 34511 1 3567
spec 92 1 3567
mp 92 34513 34514
intro 34515
imp 302 32452
all 34517
imp 34518 89
all 34519
imp 34520 89
imp 394 34521
imp 34511 34522
all 34523
imp 1230 449
all 34525
imp 34526 89
all 34527
imp 34528 89
imp 97 34529
ind 34511
* 6 112
s 34532
* 34533 1
* 318 0
s 34535
= 34534 34536
imp 34537 89
all 34538
imp 34539 89
imp 1230 34540
all 34541
spec 34527 0 3567
spec 181 1 3567
imp 97 186
imp 752 34545
all 29432
spec 125 193 3567
spec 34547 0 34548
spec 34546 1 34549
mp 1230 34550 3567
mp 97 34551 22045
mp 180 34544 34552
intro 34553
dne 34554
intro 34555
gen 34556
mp 34542 34543 34557
intro 34558
intro 34559
mp 34530 34531 34560
spec 18307 5 18309
mp 102 34562 18311
mp 394 34563 3567
mp 204 3567 34564
* 2365 17
s 34566
= 32462 34567
imp 34568 89
all 34569
imp 34570 89
imp 7017 34571
all 34572
imp 34573 89
all 34574
imp 34575 89
* 399 5
= 34577 32648
imp 34578 89
all 34579
imp 34580 89
imp 34581 89
all 34582
* 529 5
= 34584 32659
imp 34585 89
all 34586
imp 34587 89
imp 34588 89
all 34589
imp 34590 89
imp 23420 34591
imp 23261 34592
imp 31200 34593
imp 2081 34594
imp 20616 31247
imp 244 34596
all 34597
* 700 5
s 32684
= 34599 34600
imp 34601 89
all 34602
imp 34603 89
imp 34604 89
all 34605
imp 34606 89
imp 394 34607
imp 22140 34608
imp 34598 34609
imp 31243 34610
all 34611
= 231 534
imp 34613 89
all 34614
imp 34615 89
= 59 705
imp 34617 89
all 34618
imp 34619 89
imp 378 34620
imp 244 34621
all 34622
* 789 5
* 30382 1
s 34625
= 34624 34626
imp 34627 89
all 34628
imp 34629 89
imp 34630 89
all 34631
imp 34632 89
imp 394 34633
imp 390 34634
imp 34623 34635
imp 34616 34636
all 34637
all 34638
spec 415 112 3567
spec 34639 17 34640
spec 34612 17 34641
spec 34595 5 34642
mp 374 34643 3567
mp 386 34644 3567
spec 92 17 3567
mp 23205 34645 34646
mp 811 34647 3567
= 7 578
imp 34649 89
all 34650
imp 34651 89
* 19374 17
s 34653
= 32792 34654
imp 34655 89
all 34656
imp 34657 89
imp 34652 34658
all 34659
imp 34660 89
all 34661
imp 34662 89
= 7 844
imp 34664 89
all 34665
imp 34666 89
* 31459 1
* 31490 17
s 34669
= 34668 34670
imp 34671 89
all 34672
imp 34673 89
imp 34667 34674
all 34675
imp 34676 89
all 34677
imp 34678 89
* 127 34654
+ 34680 17
* 19374 34681
s 34682
= 32792 34683
imp 34684 89
all 34685
imp 34686 89
imp 34652 34687
all 34688
* 17 32648
+ 34690 1
spec 34677 34691 3567
* 789 1
= 34693 5
imp 34694 89
all 34695
imp 34696 89
s 32865
* 32511 34698
* 112 34698
+ 34700 5
* 2365 34701
s 34702
= 1 34683
* 19374 1
s 34705
* 127 34706
+ 34707 1
* 19374 34708
s 34709
* 32768 34706
= 34710 34711
* 31490 1
s 34713
* 5 34714
+ 34715 1
* 31490 34716
s 34717
* 31490 5
s 34719
* 34720 34714
= 34718 34721
all 34722
spec 426 2365 3567
spec 34723 112 34724
spec 34712 5 34725
refl 34703
law 34727
subst 34704 34703 34699 34726 34728
imp 5771 89
* 32768 34654
= 32792 34731
imp 34732 89
all 34733
imp 34734 89
* 31490 379
s 34736
= 34693 34737
imp 34738 89
all 34739
imp 34740 89
* 34737 5
= 34693 34742
imp 34743 89
all 34744
imp 34745 89
imp 34741 34746
= 32728 17
imp 34748 89
all 34749
imp 34750 89
= 32728 69
imp 34752 89
all 34753
imp 34754 89
imp 34751 34755
all 34756
* 193 527
s 34758
spec 264 34759 3567
spec 34757 32511 34760
spec 34747 34698 34761
= 7 379
imp 34763 89
all 34764
imp 34765 89
= 34668 34737
imp 34767 89
all 34768
imp 34769 89
imp 5716 34770
spec 34771 1 3567
spec 209 127 32399
spec 267 1 3567
spec 266 127 34774
mp 34652 34775 3567
mp 22746 34773 34776
mp 34730 34777 3567
mp 34766 34772 34778
mp 32796 34762 34779
mp 34735 3567 34780
intro 34781
* 31490 112
s 34783
* 34737 34784
= 34668 34785
imp 34786 89
all 34787
imp 34788 89
subst 2333 1 127 3567 22082
* 844 705
s 34791
* 34792 1
= 34793 5
imp 34794 89
all 34795
imp 34796 89
* 34698 32511
= 1 34731
* 32768 1
* 1 32768
= 34800 34801
spec 66 32511 3567
spec 34802 34698 34803
refl 34699
law 34805
subst 34799 34699 34798 34804 34806
* 5788 1
= 34808 34654
imp 34809 89
all 34810
imp 34811 89
= 34793 34784
imp 34813 89
all 34814
imp 34815 89
* 34784 5
= 34793 34817
imp 34818 89
all 34819
imp 34820 89
imp 34816 34821
* 938 794
s 34823
* 34824 1
= 34825 17
imp 34826 89
all 34827
imp 34828 89
= 34825 69
imp 34830 89
all 34831
imp 34832 89
imp 34829 34833
all 34834
spec 264 30326 3567
spec 34835 34698 34836
spec 34822 32511 34837
* 30326 17
= 34839 34698
spec 34810 17 3567
mp 34840 34841 3567
intro 34842
mp 34812 34838 34843
subst 34797 34798 34699 34807 34844
subst 34789 127 1 34790 34845
mp 34735 3567 34846
intro 34847
mp 34730 34782 34848
intro 34849
dne 34850
subst 34697 34699 34703 34729 34851
intro 34852
gen 34853
mp 34689 34692 34854
intro 34855
mp 34679 3567 34856
intro 34857
gen 34858
mp 34580 3567 34859
intro 34860
dne 34861
mp 34663 3567 34862
intro 34863
gen 34864
mp 34583 34648 34865
intro 34866
dne 34867
mp 34576 3567 34868
intro 34869
gen 34870
mp 34509 34565 34871
intro 34872
dne 34873
intro 34874
intro 34875
gen 34876
mp 34524 34561 34877
mp 34512 34516 34878
intro 34879
intro 34880
gen 34881
gen 34882
mp 458 34505 34883
intro 34884
s 148
* 17 34886
+ 34887 5
* 112 34888
s 34889
= 34890 1
* 17 17
* 5 34892
* 1 34893
+ 5112 4790
+ 34894 34895
+ 51 34896
s 363
* 34898 34886
= 1 34899
= 34899 1
+ 51 4790
+ 51 5112
* 34902 34903
+ 51 23979
+ 51 5099
* 34905 34906
= 34907 1
+ 34894 4790
+ 34903 34909
* 5 33610
+ 34911 23979
+ 34906 34912
= 34913 1
+ 5112 34909
+ 51 34915
+ 5099 34912
+ 51 34917
= 34918 231
+ 34911 1
+ 5099 34920
+ 34911 17593
= 34921 34922
spec 17601 34894 17602
spec 34923 4790 34924
refl 34916
law 34926
subst 34919 34915 34896 34925 34927
+ 34906 1
+ 51 17593
= 34929 34930
spec 7064 5112 7065
spec 34931 34909 34932
subst 34914 34916 34897 34928 34933
* 51 34903
* 4790 34903
+ 34935 34936
* 51 34906
* 23979 34906
+ 34938 34939
= 34940 1
+ 34903 34936
+ 34906 34939
= 34943 34929
= 34939 1
+ 4790 34894
+ 23979 1
+ 1 23979
= 34947 34948
spec 15 4790 3567
spec 34949 34894 34950
* 4790 5112
+ 33902 34952
* 23979 51
* 23979 5099
+ 34954 34955
= 34956 1
+ 4790 34952
+ 23979 34955
= 34959 34947
= 34955 1
* 1 34892
* 5 34962
* 5 33609
* 17 34964
= 34965 1
* 64 34892
spec 5106 34892 5108
* 59 34892
* 69 33609
* 1 33609
= 34970 34971
refl 34969
law 34973
subst 34972 59 64 5115 34974
= 1 34970
spec 84 34892 26912
subst 34976 34969 34963 34977 34974
subst 34966 34969 34967 34975 34978
subst 34966 34967 34894 34968 34979
* 17 5112
* 5 34981
* 112 5099
* 17 34983
= 34984 70
= 34983 1
* 5112 17
* 5099 1
* 5 253
= 34988 34989
spec 85 17 5107
spec 34990 17 34991
* 70 17
* 148 112
= 34994 17664
refl 34993
law 34996
subst 34995 70 5112 17667 34997
= 1 34994
spec 33842 1 33843
spec 24002 17 35000
subst 34999 34993 34981 35001 34997
subst 34986 34993 34987 34998 35002
subst 34986 34987 34962 34992 35003
refl 34982
law 35005
subst 34985 34981 34962 35004 35006
spec 24042 5112 24043
subst 34961 34982 34963 35007 35008
subst 34961 34963 34894 34980 35009
refl 34958
law 35011
subst 34960 34952 34894 35010 35012
+ 1 34955
= 34956 35014
spec 53 4790 3567
refl 34953
law 35017
subst 35015 33902 4790 35016 35018
subst 34957 34958 34946 35013 35019
* 23979 231
+ 34954 24040
= 35021 35022
* 33629 8
* 33629 5
+ 35025 33836
= 35024 35026
all 35027
spec 74 4790 3567
spec 35028 51 35029
spec 35023 5112 35030
subst 34945 34953 34946 35020 35031
subst 34945 34946 34909 34951 35032
refl 34942
law 35034
subst 34944 34936 34909 35033 35035
+ 1 34939
= 34940 35037
= 34938 1
* 51 5112
+ 9190 35040
* 51 5099
+ 9190 35042
= 35043 1
+ 51 35040
+ 51 35042
= 35046 231
spec 56 5112 3567
refl 35045
law 35049
subst 35047 35040 5112 35048 35050
+ 1 35042
= 35043 35052
refl 35041
law 35054
subst 35053 9190 51 9196 35055
subst 35044 35045 34903 35051 35056
* 51 231
+ 9190 55
= 35058 35059
spec 26807 51 26808
spec 35060 5112 35061
subst 35039 35041 34903 35057 35062
refl 34937
law 35064
subst 35038 34935 34903 35063 35065
subst 34941 34942 34910 35036 35066
* 34905 1
+ 55 24040
= 35068 35069
spec 25600 4790 25601
spec 35070 34903 35071
subst 34908 34937 34910 35067 35072
subst 34908 34910 34897 34934 35073
* 34902 417
* 34905 34886
= 35076 35068
= 34886 1
+ 5112 51
+ 1 5099
= 17593 35080
spec 15 5112 3567
spec 35081 51 35082
s 5112
+ 5099 51
= 1 35085
= 35085 1
+ 5112 0
s 35088
+ 5099 0
s 35090
= 35091 193
add0 5112
law 35093
refl 35089
law 35095
subst 35092 35088 5112 35094 35096
addS 5112 0
law 35098
subst 35087 35089 35084 35097 35099
refl 35079
law 35101
subst 35086 35079 35084 35100 35102
= 34886 193
refl 417
law 35105
subst 35104 70 5112 17667 35106
subst 35078 35084 35079 35103 35107
subst 35078 35079 34903 35083 35108
refl 35075
law 35110
subst 35077 417 34903 35109 35111
* 1 34886
= 34899 35113
= 34898 1
+ 4790 51
spec 34949 51 34950
s 4790
+ 23979 51
= 1 35119
= 35119 1
+ 4790 0
s 35122
+ 23979 0
s 35124
= 35125 193
add0 4790
law 35127
refl 35123
law 35129
subst 35126 35122 4790 35128 35130
addS 4790 0
law 35132
subst 35121 35123 35118 35131 35133
refl 35116
law 35135
subst 35120 35116 35118 35134 35136
= 34898 193
refl 422
law 35139
subst 35138 69 4790 24033 35140
subst 35115 35118 35116 35137 35141
subst 35115 35116 34902 35117 35142
refl 423
law 35144
subst 35114 422 34902 35143 35145
subst 34901 35075 34904 35112 35146
subst 34901 34904 34897 35074 35147
subst 34900 423 34897 35148 35145
+ 34896 51
+ 5099 23979
+ 34911 35151
+ 35152 51
= 35153 1
+ 51 34895
+ 34894 35155
+ 34911 231
+ 51 34920
= 35157 35158
* 17 33632
+ 35160 8
+ 35160 1
+ 5 35162
= 35161 35163
all 35164
spec 34 34894 3567
spec 35165 51 35166
spec 35159 34895 35167
+ 34895 51
+ 34894 35169
+ 35151 51
+ 34911 35171
= 35172 34920
= 35171 1
+ 5112 34902
+ 5099 231
= 35176 34930
spec 17601 51 17602
spec 35177 4790 35178
+ 5112 35116
+ 5099 35119
= 35181 17593
refl 35180
law 35183
subst 35182 35116 34902 35117 35184
+ 35151 1
+ 5099 34947
= 35186 35187
spec 17638 4790 17639
spec 35188 51 35189
subst 35174 35180 35175 35185 35190
subst 35174 35175 35155 35179 35191
refl 35170
law 35193
subst 35173 35169 35155 35192 35194
+ 35152 1
+ 34911 35186
= 35196 35197
+ 35160 5
+ 35199 1
= 35200 35161
all 35201
spec 23 34894 3567
spec 35202 34895 35203
spec 35198 51 35204
subst 35154 35170 35156 35195 35205
subst 35154 35156 34897 35168 35206
s 34896
= 1 35153
+ 34896 0
s 35210
+ 35152 0
s 35212
= 35213 193
add0 34896
law 35215
refl 35211
law 35217
subst 35214 35210 34896 35216 35218
addS 34896 0
law 35220
subst 35154 35211 35208 35219 35221
refl 35150
law 35223
subst 35209 35150 35208 35222 35224
= 34890 193
= 34889 1
* 1 4790
+ 35228 5
+ 1 35229
* 17 35230
* 5 23979
+ 35232 17
+ 5 35233
* 112 35234
= 35235 1
* 17 35229
+ 70 35237
* 112 35233
+ 148 35239
= 35240 1
+ 5112 35237
+ 5099 35239
= 35243 17593
= 35239 1
* 17 35228
+ 35246 69
* 112 35232
+ 35248 363
= 35249 1
+ 34894 69
+ 34911 363
= 35252 34920
refl 35251
law 35254
subst 35253 69 4790 24033 35255
+ 1 363
= 35249 35257
= 35248 1
* 17 4790
* 1 35260
* 5 34277
= 35262 59
= 34277 1
* 4790 17
spec 24042 17 24043
* 69 17
= 34283 17664
refl 35267
law 35269
subst 35268 69 4790 24033 35270
= 1 34283
* 363 1
* 112 70
= 35273 35274
spec 33842 5 33843
spec 35275 17 35276
subst 35272 35267 35260 35277 35270
subst 35264 35267 35265 35271 35278
subst 35264 35265 34893 35266 35279
refl 35261
law 35281
subst 35263 35260 34893 35280 35282
* 5112 4790
spec 34990 4790 34991
* 70 4790
* 148 23979
= 35287 33608
refl 35286
law 35289
subst 35288 70 5112 17667 35290
= 1 35287
spec 24002 4790 35000
subst 35292 35286 35246 35293 35290
subst 35259 35286 35284 35291 35294
subst 35259 35284 35261 35285 35295
subst 35259 35261 34894 35283 35296
refl 35247
law 35298
subst 35258 35246 34894 35297 35299
subst 35250 35251 34909 35256 35300
+ 35232 1
* 112 35302
+ 35248 253
= 35303 35304
spec 33809 35228 33810
spec 35305 5 35306
subst 35245 35247 34909 35301 35307
refl 35242
law 35309
subst 35244 35237 34909 35308 35310
+ 1 35239
= 35240 35312
refl 35238
law 35314
subst 35313 70 5112 17667 35315
subst 35241 35242 34915 35311 35316
spec 33809 1 33810
spec 27317 35229 35318
subst 35236 35238 34915 35317 35319
subst 35236 34915 34896 34925 35320
= 34889 253
= 34888 1
+ 35229 1
+ 35233 5
= 35325 1
+ 35228 13
+ 35232 8
+ 5 35302
= 35328 35329
* 17 33629
+ 35331 8
+ 35331 1
+ 5 35333
= 35332 35334
all 35335
spec 34 35228 3567
spec 35336 1 35337
spec 35330 5 35338
+ 35228 8
+ 35232 18
= 35341 35302
refl 35340
law 35343
subst 35342 8 13 33216 35344
+ 35233 1
+ 35232 25
= 35346 35347
+ 35331 5
+ 35349 1
= 35350 35332
all 35351
spec 23 35228 3567
spec 35352 5 35353
spec 35348 1 35354
subst 35326 35340 35327 35345 35355
subst 35326 35327 35230 35339 35356
= 34888 13
= 34887 1
* 5 34903
* 17 34906
= 35361 1
+ 5 35228
spec 32425 35228 32426
* 5 5112
+ 23882 35365
* 17 5099
+ 33033 35367
= 35368 1
+ 5 35365
+ 17 35367
= 35371 25
= 35367 1
* 64 17
spec 5106 17 5108
* 59 17
* 69 112
= 35377 17664
refl 35376
law 35379
subst 35378 59 64 5115 35380
= 1 35377
spec 84 17 26912
subst 35382 35376 35365 35383 35380
subst 35373 35376 35374 35381 35384
subst 35373 35374 35228 35375 35385
refl 35370
law 35387
subst 35372 35365 35228 35386 35388
+ 1 35367
= 35368 35390
refl 35366
law 35392
subst 35391 23882 5 33051 35393
subst 35369 35370 35363 35389 35394
spec 33058 5112 33059
subst 35362 35366 35363 35395 35396
subst 35362 35363 35229 35364 35397
= 34887 70
refl 418
law 35400
subst 35399 417 34903 35109 35401
subst 35359 35360 35229 35398 35402
refl 419
law 35404
subst 35358 418 35229 35403 35405
subst 35323 35324 35230 35357 35406
refl 420
law 35408
subst 35322 419 35230 35407 35409
subst 35227 35231 34896 35321 35410
refl 421
law 35412
subst 35226 420 34896 35411 35413
subst 34891 35208 35150 35225 35414
subst 34891 35150 34897 35207 35415
subst 34891 34897 423 35149 35416
gen 35417
gen 35418
gen 35419
mp 427 34885 35420
intro 35421
* 29807 5
* 30326 1
s 35424
= 35423 35425
imp 35426 89
all 35427
imp 35428 89
imp 35429 89
all 35430
imp 35431 89
= 58 379
imp 35433 89
all 35434
spec 31199 193 3567
spec 235 1 3567
mp 235 35436 35437
imp 650 186
imp 31097 35439
spec 34547 17 34548
spec 35440 112 35441
+ 193 5
= 35443 17
spec 436 5 3567
+ 6 17
= 35446 1
+ 51 13
+ 168 5
= 1 35449
= 35449 1
+ 51 17
+ 35452 5
= 35453 1
+ 51 18
= 35455 231
refl 7062
law 35457
subst 35456 8 13 33216 35458
+ 35452 1
+ 51 25
= 35460 35461
spec 7064 5 7065
spec 35462 1 35463
subst 35454 7062 35448 35459 35464
= 35449 13
= 168 1
+ 5 51
spec 32425 51 32426
+ 17 51
= 1 35470
= 35470 1
s 23652
s 23654
= 35474 193
refl 35473
law 35476
subst 35475 23652 5 23877 35477
addS 5 0
law 35479
subst 35472 35473 6 35478 35480
refl 35468
law 35482
subst 35471 35468 6 35481 35483
subst 35467 35468 7060 35469 35484
refl 7
law 35486
subst 35466 6 7060 35485 35487
subst 35451 7061 35448 35465 35488
subst 35450 7 35448 35489 35487
+ 231 5
spec 7064 1 7065
spec 7063 5 35492
= 35446 42
= 6 1
spec 15 1 3567
spec 14 51 35496
= 1 35468
= 35468 1
s 18228
= 35473 193
add0 1
law 35502
refl 35500
law 35504
subst 35501 18228 1 35503 35505
addS 1 0
law 35507
subst 35499 35500 193 35506 35508
refl 30599
law 35510
subst 35498 30599 193 35509 35511
subst 35495 30599 231 35497 35512
refl 35443
law 35514
subst 35494 193 231 35513 35515
subst 35447 35491 35448 35493 35516
subst 35447 35448 7 35490 35517
subst 35447 7 17 3567 35518
mp 35444 35445 35519
intro 35520
mp 438 35442 35521
mp 1770 35522 3567
mp 23420 35438 35523
* 31341 5
s 34808
= 35525 35526
imp 35527 89
all 35528
imp 35529 89
imp 35530 89
all 35531
imp 35532 89
* 29807 1
* 29806 29806
* 29806 35535
s 35536
= 35534 35537
imp 35538 89
all 35539
= 231 29806
imp 35541 89
all 35542
imp 35543 89
spec 361 395 3567
spec 24666 379 24667
mp 24656 35546 24669
mp 31243 35547 3567
mp 35544 35545 35548
* 2064 5
s 34793
= 35550 35551
imp 35552 89
all 35553
imp 35554 89
imp 35555 89
all 35556
imp 35557 89
* 576 17
* 576 31340
* 35559 35560
+ 35561 5
* 31341 35562
= 35563 35526
imp 35564 89
all 35565
imp 35566 89
* 298 29806
* 28237 35568
+ 35569 1
spec 35556 35570 3567
* 29807 35570
* 30326 35569
s 35573
= 35572 35574
spec 35565 35569 3567
= 35563 1
* 29807 35569
+ 35578 35534
* 31341 35561
+ 35580 35525
= 35581 1
+ 35578 35537
* 31340 31340
* 31340 35584
s 35585
+ 35580 35586
= 35587 1
* 528 35569
s 35589
+ 35578 35590
* 20767 35561
s 35592
+ 35580 35593
= 35594 1
+ 29807 528
* 35596 35569
s 35597
+ 31341 20767
* 35599 35561
s 35600
* 1 35561
s 35602
= 35601 35603
= 1 5788
= 5788 1
+ 298 168
* 35607 527
s 35608
+ 576 298
* 35610 534
s 35611
= 35612 1
+ 29806 528
s 35614
= 1 35599
+ 31341 1
+ 31340 1
s 35618
= 35617 35619
spec 11 29806 3567
spec 35620 528 35621
refl 35596
law 35623
subst 35616 35596 35615 35622 35624
= 35612 193
* 35610 1
+ 586 303
= 35627 35628
+ 578 5
* 35630 1
+ 24788 59
= 35631 35632
all 35633
spec 80 298 3567
spec 35634 168 35635
spec 35629 527 35636
refl 35609
law 35638
subst 35626 35608 35614 35637 35639
subst 35613 35615 35596 35625 35640
s 24481
= 5788 35642
s 1455
= 1 35610
addS 298 17
law 35646
refl 35607
law 35648
subst 35645 35607 35644 35647 35649
= 578 193
+ 576 112
= 1 35652
refl 1455
law 35654
subst 35653 1455 127 3567 35655
refl 576
law 35657
subst 35651 127 1455 35656 35658
subst 33184 35644 35607 35650 35659
refl 30326
law 35661
subst 35643 576 35607 35660 35662
subst 35606 35609 35596 35641 35663
subst 35605 30326 35596 35664 35662
refl 35598
law 35666
subst 35604 35596 30326 35665 35667
+ 35578 35589
s 35669
+ 35580 35592
s 35671
= 35672 193
= 1 35600
* 35599 1
* 31341 1
* 20767 1
+ 35676 35677
= 35675 35678
+ 2064 5
* 35680 1
* 2064 1
+ 35682 59
= 35681 35683
all 35684
spec 80 29807 3567
spec 35685 528 35686
spec 35679 35569 35687
refl 35597
law 35689
subst 35674 35597 35669 35688 35690
refl 35670
law 35692
subst 35673 35669 35597 35691 35693
addS 35578 35589
law 35695
subst 35595 35670 35598 35694 35696
subst 35595 35598 35574 35668 35697
+ 35580 193
= 35587 35699
= 1 35592
= 35592 1
* 168 28237
* 527 35568
* 35703 35704
* 534 35560
* 1 35706
= 35707 35585
* 298 35559
= 1 35709
= 35709 1
* 298 753
* 576 29601
= 35713 586
refl 35712
law 35715
subst 35714 753 527 3567 35716
+ 35232 5099
+ 4790 35718
+ 5 35719
= 1 35713
= 35713 1
+ 5 4790
* 33751 35723
* 33164 33612
= 35725 1
+ 35723 35718
+ 33612 1
+ 17 34947
= 35728 35729
spec 32940 4790 32941
spec 35730 35718 35731
* 51 35723
* 112 35723
+ 35733 35734
* 51 33612
* 127 33612
+ 35736 35737
= 35738 1
+ 35723 35734
+ 33612 35737
= 35741 35728
= 35737 1
+ 5099 35232
+ 1 17596
= 17598 35745
spec 15 5099 3567
spec 35746 35232 35747
* 112 4790
+ 148 35749
* 127 23979
+ 146 35751
= 35752 1
+ 5099 35749
+ 17596 35751
= 35755 17598
= 35751 1
* 5 363
* 17 18628
= 35759 70
refl 35758
law 35761
subst 35760 363 23979 33984 35762
* 5099 17
* 17596 1
* 17 26654
= 35765 35766
spec 24003 112 24004
spec 35767 17 35768
* 148 17
* 146 112
= 35771 17664
refl 35770
law 35773
subst 35772 148 5099 34316 35774
= 1 35771
* 146 1
* 127 70
= 35777 35778
spec 26639 5 26640
spec 35779 17 35780
subst 35776 35770 35749 35781 35774
subst 35757 35770 35764 35775 35782
subst 35757 35764 35758 35769 35783
subst 35757 35758 35232 35763 35784
refl 35754
law 35786
subst 35756 35749 35232 35785 35787
+ 1 35751
= 35752 35789
refl 35750
law 35791
subst 35790 148 5099 34316 35792
subst 35753 35754 35744 35788 35793
* 127 25
+ 146 26654
= 35795 35796
* 379 8
+ 24007 26690
= 35798 35799
all 35800
spec 74 112 3567
spec 35801 5 35802
spec 35797 4790 35803
subst 35743 35750 35744 35794 35804
subst 35743 35744 35718 35748 35805
refl 35740
law 35807
subst 35742 35734 35718 35806 35808
+ 1 35737
= 35738 35810
= 35736 1
* 51 4790
+ 734 35813
+ 5827 34361
= 35815 1
+ 5 35813
+ 17 34361
= 35818 25
spec 56 4790 3567
refl 35817
law 35821
subst 35819 35813 4790 35820 35822
+ 1 34361
= 35815 35824
refl 35814
law 35826
subst 35825 734 5 26957 35827
subst 35816 35817 35723 35823 35828
spec 34381 4790 34382
subst 35812 35814 35723 35829 35830
refl 35735
law 35832
subst 35811 35733 35723 35831 35833
subst 35739 35740 35727 35809 35834
spec 34476 35723 34477
subst 35726 35735 35727 35835 35836
subst 35726 35727 35720 35732 35837
* 33751 753
* 33164 29601
= 35840 34474
= 29601 1
* 35452 5
* 33751 17
= 35844 1
+ 734 69
+ 5827 363
= 35847 1
+ 5 69
+ 17 363
= 35850 25
refl 35849
law 35852
subst 35851 69 4790 24033 35853
= 35847 35257
refl 35846
law 35856
subst 35855 734 5 26957 35857
subst 35848 35849 35723 35854 35858
= 34455 34458
spec 25600 17 25601
spec 35860 5 35861
subst 35845 35846 35723 35859 35862
= 29601 5112
= 298 1
spec 17764 51 17765
= 1 33939
= 33939 1
= 33943 193
add0 17
law 35870
refl 35474
law 35872
subst 35869 23654 17 35871 35873
addS 17 0
law 35875
subst 35868 35474 168 35874 35876
refl 35470
law 35878
subst 35867 35470 168 35877 35879
subst 35865 35470 35452 35866 35880
refl 753
law 35882
subst 35864 168 35452 35881 35883
subst 35842 35843 35723 35863 35884
refl 35839
law 35886
subst 35841 753 35723 35885 35887
* 1 29601
= 35713 35889
subst 35890 298 33751 33956 35716
subst 35722 35839 35724 35888 35891
subst 35722 35724 35720 35838 35892
subst 35721 35712 35720 35893 35716
+ 5 5099
* 35452 35895
+ 17 17596
* 33751 35897
= 35898 1
+ 4790 35232
+ 35895 35900
+ 23979 35331
+ 35897 35902
= 35903 1
+ 5099 35900
+ 5 35905
+ 17596 35902
+ 17 35907
= 35908 25
= 35907 1
+ 4790 35744
+ 17596 35331
+ 23979 35912
= 35913 34947
refl 35911
law 35915
subst 35914 35744 35718 35748 35916
+ 17596 34947
+ 23979 17598
= 35918 35919
+ 26144 8
+ 26144 1
+ 5 35922
= 35921 35923
all 35924
spec 34 5099 3567
spec 35925 4790 35926
spec 35920 35232 35927
subst 35910 35911 35719 35917 35928
refl 35906
law 35930
subst 35909 35905 35719 35929 35931
+ 35897 1
+ 17 17598
= 35933 35934
spec 32940 5099 32941
spec 35935 35900 35936
subst 35904 35906 35720 35932 35937
* 51 35895
* 17 35895
+ 35939 35940
* 51 35897
* 112 35897
+ 35942 35943
= 35944 1
+ 35895 35940
+ 35897 35943
= 35947 35933
= 35943 1
+ 69 35367
* 112 17596
+ 363 35951
= 35952 1
+ 4790 35367
+ 23979 35951
= 35955 34947
= 35951 1
* 4790 112
spec 24042 112 24043
* 363 127
= 35960 5110
refl 35377
law 35962
subst 35961 69 4790 24033 35963
= 1 35960
spec 35275 112 35276
subst 35965 35377 35367 35966 35963
subst 35957 35377 35958 35964 35967
subst 35957 35958 35232 35959 35968
refl 35954
law 35970
subst 35956 35367 35232 35969 35971
+ 1 35951
= 35952 35973
refl 35950
law 35975
subst 35974 69 4790 24033 35976
subst 35953 35954 35900 35972 35977
* 112 25
+ 363 253
= 35979 35980
spec 33809 5 33810
spec 35981 5099 35982
subst 35949 35950 35900 35978 35983
refl 35946
law 35985
subst 35948 35940 35900 35984 35986
+ 1 35943
= 35944 35988
= 35942 1
+ 734 35042
* 51 17596
+ 5827 35992
= 35993 1
+ 5 35042
+ 17 35992
= 35996 25
spec 56 5099 3567
refl 35995
law 35999
subst 35997 35042 5099 35998 36000
+ 1 35992
= 35993 36002
refl 35991
law 36004
subst 36003 734 5 26957 36005
subst 35994 35995 35895 36001 36006
spec 34381 5099 34382
subst 35990 35991 35895 36007 36008
refl 35941
law 36010
subst 35989 35939 35895 36009 36011
subst 35945 35946 35901 35987 36012
spec 35860 35895 35861
subst 35899 35941 35901 36013 36014
subst 35899 35901 35720 35938 36015
* 35452 28237
* 33751 35559
= 36018 34455
= 35559 1
* 33751 5
* 33164 17
= 36022 1
+ 734 148
+ 5827 146
= 36025 1
+ 5 148
+ 17 146
= 36028 25
refl 36027
law 36030
subst 36029 148 5099 34316 36031
+ 1 146
= 36025 36033
refl 36024
law 36035
subst 36034 734 5 26957 36036
subst 36026 36027 35895 36032 36037
spec 34476 5 34477
subst 36023 36024 35895 36038 36039
= 35559 5112
refl 28237
law 36042
subst 36041 298 33751 33956 36043
subst 36020 36021 35895 36040 36044
refl 36017
law 36046
subst 36019 28237 35895 36045 36047
* 1 35559
= 35709 36049
refl 35703
law 36051
subst 36050 168 35452 35881 36052
subst 35711 36017 35896 36048 36053
subst 35711 35896 35720 36016 36054
subst 35711 35720 35712 35894 36055
subst 35711 35712 29806 35717 36056
subst 35710 35703 29806 36057 36052
* 31340 1
= 36059 35585
= 1 35706
= 35706 1
* 527 298
* 36063 29806
* 534 576
* 36065 31340
* 1 31340
= 36066 36067
spec 24495 298 24496
refl 36064
law 36070
subst 36068 36063 29806 36069 36071
= 1 36066
* 36065 1
* 534 586
= 36074 36075
spec 24526 298 24527
spec 36076 29806 36077
subst 36073 36064 35704 36078 36071
subst 36062 36064 35535 36072 36079
refl 35704
law 36081
subst 36061 35704 35535 36080 36082
refl 35536
law 36084
subst 36060 35535 35704 36083 36085
subst 35708 29806 35703 36058 36086
* 35559 1
* 20767 36088
* 35709 23961
= 36089 36090
* 30310 59
* 583 27171
= 36092 36093
all 36094
* 25517 59
* 1376 70
= 36096 36097
all 36098
all 36099
spec 369 168 3567
spec 36100 527 36101
spec 36095 28237 36102
spec 36091 35568 36103
subst 35702 35705 35536 36087 36104
refl 35589
law 36106
subst 35701 35589 35536 36105 36107
refl 35583
law 36109
subst 35700 35536 35589 36108 36110
subst 35588 35591 35574 35698 36111
+ 35580 1
= 35581 36113
refl 35579
law 36115
subst 36114 35534 35537 3567 36116
subst 35582 35583 35574 36112 36117
+ 35561 1
* 31341 36119
+ 35580 35676
= 36120 36121
* 2064 8
+ 35550 35682
= 36123 36124
all 36125
spec 74 29807 3567
spec 36126 35569 36127
spec 36122 1 36128
subst 35577 35579 35574 36118 36129
mp 35575 35576 36130
intro 36131
mp 35567 35571 36132
intro 36133
mp 35558 3567 36134
intro 36135
gen 36136
mp 35540 35549 36137
intro 36138
dne 36139
mp 35533 3567 36140
intro 36141
gen 36142
mp 35435 35524 36143
intro 36144
dne 36145
mp 35432 3567 36146
intro 36147
gen 36148
mp 393 3567 36149
intro 36150
dne 36151
intro 36152
intro 36153
intro 36154
intro 36155
gen 36156
gen 36157
gen 36158
gen 36159
mp 416 35422 36160
intro 36161
* 18628 69
= 36163 1
* 112 83
* 112 69
* 127 36166
= 36167 1
* 112 5105
* 146 148
= 1 36170
spec 35779 70 35780
refl 365
law 36173
subst 36171 365 36169 36172 36174
= 36167 26654
= 36166 1
* 17 148
= 1 36178
= 36178 1
= 36178 70
refl 5105
law 36182
subst 36181 70 5112 17667 36183
subst 36180 35365 35228 35386 36184
subst 36179 5105 35228 36185 36183
* 17 64
= 35749 1
* 1 69
= 35758 59
refl 36189
law 36191
subst 36190 69 4790 24033 36192
* 5112 5
spec 34990 5 34991
* 70 5
= 35770 5112
refl 36196
law 36198
subst 36197 70 5112 17667 36199
= 1 35770
spec 24002 5 35000
subst 36201 36196 36187 36202 36199
subst 36188 36196 36194 36200 36203
subst 36188 36194 36189 36195 36204
subst 36188 36189 35228 36193 36205
= 36166 253
refl 83
law 36208
subst 36207 59 64 5115 36209
subst 36177 36187 35228 36206 36210
subst 36177 35228 5105 36186 36211
refl 36165
law 36213
subst 36176 83 5105 36212 36214
subst 36168 36169 365 36175 36215
spec 34292 59 34293
subst 36164 36165 365 36216 36217
gen 36218
gen 36219
gen 36220
gen 36221
mp 370 36162 36222
intro 36223
spec 352 1 3567
mp 244 36225 3567
* 17 34892
s 36227
= 1403 36228
imp 36229 89
all 36230
imp 36231 89
s 59
* 6 36233
= 36234 356
spec 36230 36233 3567
s 64
* 193 36237
* 1 1
* 1 36239
s 36240
= 36238 36241
subst 8986 5 193 3567 8988
* 6 5
s 36244
* 6779 36245
= 36246 1
+ 36239 36240
+ 36239 36248
+ 36239 36249
+ 1 36250
+ 1 36251
+ 1 36252
+ 51 36253
+ 51 36254
* 193 193
* 193 36256
s 36257
* 6 6
* 6 36259
s 36260
= 1 36261
= 36261 1
+ 36254 51
+ 354 355
+ 354 36265
+ 354 36266
+ 5 36267
+ 5 36268
+ 5 36269
+ 51 36270
+ 36271 51
= 36272 1
+ 36253 51
+ 51 36274
+ 36270 51
+ 51 36276
= 36277 231
= 36276 1
+ 51 36252
+ 1 36280
spec 34411 36252 34413
+ 36252 51
+ 1 36283
+ 36269 51
+ 5 36285
= 36286 8
= 36285 1
+ 51 36251
+ 1 36289
spec 34411 36251 34413
+ 36251 51
+ 1 36292
+ 36268 51
+ 5 36294
= 36295 8
= 36294 1
+ 51 36250
+ 1 36298
spec 34411 36250 34413
+ 36250 51
+ 1 36301
+ 36267 51
+ 5 36303
= 36304 8
= 36303 1
+ 51 36249
+ 36239 36307
+ 354 231
+ 354 1
+ 51 36310
= 36309 36311
+ 34892 8
+ 34892 1
+ 5 36314
= 36313 36315
all 36316
spec 34 36239 3567
spec 36317 51 36318
spec 36312 36249 36319
+ 36249 51
+ 36239 36321
+ 36266 51
+ 354 36323
= 36324 36310
= 36323 1
+ 51 36248
+ 36239 36327
spec 36312 36248 36319
+ 36248 51
+ 36239 36330
+ 36265 51
+ 354 36332
= 36333 36310
= 36332 1
+ 51 36240
+ 36239 36336
spec 36312 36240 36319
+ 36240 51
+ 36239 36339
+ 355 51
+ 354 36341
= 36342 36310
+ 355 1
+ 1 355
= 36344 36345
spec 15 36240 3567
spec 36346 51 36347
refl 36340
law 36349
subst 36343 36339 36336 36348 36350
+ 36265 1
+ 354 36344
= 36352 36353
+ 34892 5
+ 36355 1
= 36356 36313
all 36357
spec 23 36239 3567
spec 36358 36240 36359
spec 36354 51 36360
subst 36335 36340 36337 36351 36361
subst 36335 36337 36327 36338 36362
refl 36331
law 36364
subst 36334 36330 36327 36363 36365
+ 36266 1
+ 354 36352
= 36367 36368
spec 36358 36248 36359
spec 36369 51 36370
subst 36326 36331 36328 36366 36371
subst 36326 36328 36307 36329 36372
refl 36322
law 36374
subst 36325 36321 36307 36373 36375
+ 36267 1
+ 354 36367
= 36377 36378
spec 36358 36249 36359
spec 36379 51 36380
subst 36306 36322 36308 36376 36381
subst 36306 36308 36298 36320 36382
refl 36302
law 36384
subst 36305 36301 36298 36383 36385
+ 36268 1
+ 5 36377
= 36387 36388
spec 22 36250 32981
spec 36389 51 36390
subst 36297 36302 36299 36386 36391
subst 36297 36299 36289 36300 36392
refl 36293
law 36394
subst 36296 36292 36289 36393 36395
+ 36269 1
+ 5 36387
= 36397 36398
spec 22 36251 32981
spec 36399 51 36400
subst 36288 36293 36290 36396 36401
subst 36288 36290 36280 36291 36402
refl 36284
law 36404
subst 36287 36283 36280 36403 36405
+ 36270 1
+ 5 36397
= 36407 36408
spec 22 36252 32981
spec 36409 51 36410
subst 36279 36284 36281 36406 36411
subst 36279 36281 36254 36282 36412
refl 36275
law 36414
subst 36278 36274 36254 36413 36415
+ 36271 1
+ 51 36407
= 36417 36418
spec 7064 36253 7065
spec 36419 51 36420
subst 36273 36275 36255 36416 36421
s 36254
= 1 36272
+ 36254 0
s 36425
+ 36271 0
s 36427
= 36428 193
add0 36254
law 36430
refl 36426
law 36432
subst 36429 36425 36254 36431 36433
addS 36254 0
law 36435
subst 36273 36426 36423 36434 36436
refl 36264
law 36438
subst 36424 36264 36423 36437 36439
= 36261 193
= 36260 1
+ 1 36239
+ 1 36443
+ 51 36444
* 231 36445
+ 5 354
+ 5 36447
+ 51 36448
* 7060 36449
= 36450 1
+ 1 36249
+ 36445 36452
+ 5 36266
+ 36449 36454
= 36455 1
+ 36444 36452
+ 51 36457
+ 36448 36454
+ 51 36459
= 36460 231
= 36459 1
+ 36443 36452
+ 1 36463
+ 36447 36454
+ 5 36465
= 36466 8
= 36465 1
+ 36239 36452
+ 1 36469
+ 354 36454
+ 5 36471
= 36472 8
+ 354 8
+ 5 36310
= 36474 36475
spec 36317 1 36318
spec 36476 36249 36477
refl 36470
law 36479
subst 36473 36469 36251 36478 36480
+ 36447 1
= 36482 36475
spec 22 36239 32981
spec 36483 36452 36484
subst 36468 36470 36252 36481 36485
refl 36464
law 36487
subst 36467 36463 36252 36486 36488
+ 36448 1
+ 5 36482
= 36490 36491
spec 22 36443 32981
spec 36492 36452 36493
subst 36462 36464 36253 36489 36494
refl 36458
law 36496
subst 36461 36457 36253 36495 36497
+ 36449 1
+ 51 36490
= 36499 36500
spec 7064 36444 7065
spec 36501 36452 36502
subst 36456 36458 36254 36498 36503
* 51 36445
* 1 36445
+ 36505 36506
* 51 36449
* 5 36449
+ 36508 36509
= 36510 1
+ 36445 36506
+ 36449 36509
= 36513 36499
= 36509 1
* 1 36444
+ 52 36516
* 5 36448
+ 23882 36518
= 36519 1
+ 1 36516
+ 5 36518
= 36522 8
= 36518 1
* 1 36443
+ 36239 36525
* 5 36447
+ 354 36527
= 36528 36310
* 5 8
+ 354 59
= 36530 36531
spec 73 1 33079
spec 36532 36239 36533
refl 36526
law 36535
subst 36529 36525 36248 36534 36536
spec 36532 36443 36533
subst 36524 36526 36249 36537 36538
refl 36521
law 36540
subst 36523 36516 36249 36539 36541
+ 1 36518
= 36519 36543
refl 36517
law 36545
subst 36544 52 1 23885 36546
subst 36520 36521 36452 36542 36547
spec 33093 36444 33094
subst 36515 36517 36452 36548 36549
refl 36512
law 36551
subst 36514 36506 36452 36550 36552
+ 1 36509
= 36510 36554
= 36508 1
* 51 36444
+ 9190 36557
* 51 36448
+ 9190 36559
= 36560 1
+ 51 36557
+ 51 36559
= 36563 231
= 36559 1
* 51 36443
+ 55 36566
* 51 36447
+ 734 36568
= 36569 1
+ 1 36566
+ 5 36568
= 36572 8
= 36568 1
* 51 36239
+ 55 36575
* 51 354
+ 734 36577
= 36578 1
+ 1 36575
+ 5 36577
= 36581 8
spec 56 36239 3567
refl 36580
law 36584
subst 36582 36575 36239 36583 36585
+ 1 36577
= 36578 36587
refl 36576
law 36589
subst 36588 55 1 13825 36590
subst 36579 36580 36443 36586 36591
spec 26807 1 26808
spec 26806 36239 36593
subst 36574 36576 36443 36592 36594
refl 36571
law 36596
subst 36573 36566 36443 36595 36597
+ 1 36568
= 36569 36599
refl 36567
law 36601
subst 36600 55 1 13825 36602
subst 36570 36571 36444 36598 36603
spec 26806 36443 36593
subst 36565 36567 36444 36604 36605
refl 36562
law 36607
subst 36564 36557 36444 36606 36608
+ 1 36559
= 36560 36610
refl 36558
law 36612
subst 36611 9190 51 9196 36613
subst 36561 36562 36445 36609 36614
spec 35060 36444 35061
subst 36556 36558 36445 36615 36616
refl 36507
law 36618
subst 36555 36505 36445 36617 36619
subst 36511 36512 36453 36553 36620
spec 25600 1 25601
spec 25599 36445 36622
subst 36451 36507 36453 36621 36623
subst 36451 36453 36254 36504 36624
* 231 36256
* 7060 36259
= 36627 25597
= 36259 1
* 231 231
* 7060 7060
= 36631 1
+ 231 36443
spec 7063 36443 35492
* 1 231
+ 35058 36635
* 51 7060
* 5 7060
+ 36637 36638
= 36639 1
+ 231 36635
+ 7060 36638
= 36642 7061
= 36638 1
+ 52 36239
+ 23882 354
+ 1 354
= 36646 36647
refl 36645
law 36649
subst 36648 52 1 23885 36650
spec 33093 1 33094
subst 36644 36645 36443 36651 36652
refl 36641
law 36654
subst 36643 36635 36443 36653 36655
+ 1 36638
= 36639 36657
= 36637 1
+ 9190 734
= 36660 1
+ 51 55
+ 51 734
= 36663 231
refl 36662
law 36665
subst 36664 55 1 13825 36666
+ 1 734
= 36660 36668
refl 35059
law 36670
subst 36669 9190 51 9196 36671
subst 36661 36662 231 36667 36672
spec 35060 1 35061
subst 36659 35059 231 36673 36674
refl 36636
law 36676
subst 36658 35058 231 36675 36677
subst 36640 36641 36633 36656 36678
spec 25599 231 36622
subst 36632 36636 36633 36679 36680
subst 36632 36633 36445 36634 36681
* 231 193
* 7060 6
= 36684 25597
refl 36683
law 36686
subst 36685 193 231 35513 36687
* 1 6
= 36259 36689
refl 36256
law 36691
subst 36690 193 231 35513 36692
subst 36629 36683 36630 36688 36693
subst 36629 36630 36445 36682 36694
refl 36626
law 36696
subst 36628 36256 36445 36695 36697
* 1 36259
= 36260 36699
refl 36257
law 36701
subst 36700 193 231 35513 36702
subst 36442 36626 36446 36698 36703
subst 36442 36446 36254 36625 36704
refl 36258
law 36706
subst 36441 36257 36254 36705 36707
subst 36263 36423 36264 36440 36708
subst 36263 36264 36255 36422 36709
subst 36262 36258 36255 36710 36707
+ 51 231
+ 51 36443
* 36712 36713
+ 51 7060
+ 51 36447
* 36715 36716
= 36717 1
+ 1 36452
+ 51 36719
+ 36713 36720
+ 5 36454
+ 51 36722
+ 36716 36723
= 36724 1
+ 36443 36720
+ 51 36726
+ 36447 36723
+ 51 36728
= 36729 231
= 36728 1
+ 36239 36720
+ 1 36732
+ 354 36723
+ 5 36734
= 36735 8
= 36734 1
+ 36239 36719
+ 51 36738
+ 354 36722
+ 51 36740
= 36741 231
= 36740 1
spec 36476 36452 36477
subst 36743 36470 36252 36481 36744
refl 36739
law 36746
subst 36742 36738 36252 36745 36747
spec 36312 36719 36319
subst 36737 36739 36280 36748 36749
refl 36733
law 36751
subst 36736 36732 36280 36750 36752
spec 36483 36720 36484
subst 36731 36733 36281 36753 36754
subst 36731 36281 36254 36282 36755
refl 36727
law 36757
subst 36730 36726 36254 36756 36758
+ 36716 1
+ 51 36482
= 36760 36761
spec 7064 36443 7065
spec 36762 36720 36763
subst 36725 36727 36255 36759 36764
* 51 36713
* 231 36713
+ 36766 36767
* 51 36716
* 7060 36716
+ 36769 36770
= 36771 1
+ 36713 36767
+ 36716 36770
= 36774 36760
= 36770 1
+ 1 36248
+ 36713 36777
+ 5 36265
+ 36716 36779
= 36780 1
+ 36443 36777
+ 51 36782
+ 36447 36779
+ 51 36784
= 36785 231
= 36784 1
+ 36239 36777
+ 1 36788
+ 354 36779
+ 5 36790
= 36791 8
spec 36476 36248 36477
refl 36789
law 36794
subst 36792 36788 36452 36793 36795
spec 36483 36777 36484
subst 36787 36789 36719 36796 36797
refl 36783
law 36799
subst 36786 36782 36719 36798 36800
spec 36762 36777 36763
subst 36781 36783 36720 36801 36802
* 1 36713
+ 36766 36804
* 5 36716
+ 36769 36806
= 36807 1
+ 36713 36804
+ 36716 36806
= 36810 36760
= 36806 1
+ 52 36525
+ 23882 36527
= 36814 1
+ 1 36525
+ 5 36527
= 36817 8
refl 36816
law 36819
subst 36818 36525 36248 36534 36820
+ 1 36527
= 36814 36822
refl 36813
law 36824
subst 36823 52 1 23885 36825
subst 36815 36816 36777 36821 36826
spec 33093 36443 33094
subst 36812 36813 36777 36827 36828
refl 36809
law 36830
subst 36811 36804 36777 36829 36831
+ 1 36806
= 36807 36833
= 36769 1
+ 9190 36566
+ 9190 36568
= 36837 1
+ 51 36566
+ 51 36568
= 36840 231
refl 36839
law 36842
subst 36841 36566 36443 36595 36843
= 36837 36599
refl 36836
law 36846
subst 36845 9190 51 9196 36847
subst 36838 36839 36713 36844 36848
spec 35060 36443 35061
subst 36835 36836 36713 36849 36850
refl 36805
law 36852
subst 36834 36766 36713 36851 36853
subst 36808 36809 36778 36832 36854
spec 25599 36713 36622
subst 36776 36805 36778 36855 36856
subst 36776 36778 36720 36803 36857
refl 36773
law 36859
subst 36775 36767 36720 36858 36860
+ 1 36770
= 36771 36862
refl 36768
law 36864
subst 36863 36766 36713 36851 36865
subst 36772 36773 36721 36861 36866
* 36715 1
+ 55 25597
= 36868 36869
spec 25600 231 25601
spec 36870 36713 36871
subst 36718 36768 36721 36867 36872
subst 36718 36721 36255 36765 36873
* 193 1
s 36875
* 36712 36876
* 36715 36245
= 36878 36868
= 36245 1
+ 36443 51
+ 36447 51
= 36882 1
+ 51 36239
+ 1 36884
spec 34411 36239 34413
+ 36239 51
+ 1 36887
+ 354 51
+ 5 36889
= 36890 8
= 36310 36647
spec 15 36239 3567
spec 36892 51 36893
refl 36888
law 36895
subst 36891 36887 36884 36894 36896
spec 36483 51 36484
subst 36883 36888 36885 36897 36898
subst 36883 36885 36713 36886 36899
s 36443
= 1 36882
+ 36443 0
s 36903
+ 36447 0
s 36905
= 36906 193
add0 36443
law 36908
refl 36904
law 36910
subst 36907 36903 36443 36909 36911
addS 36443 0
law 36913
subst 36883 36904 36901 36912 36914
refl 36881
law 36916
subst 36902 36881 36901 36915 36917
= 36245 193
= 36244 1
* 231 1
* 7060 5
= 36922 1
+ 55 36239
+ 734 354
= 36925 36647
refl 36924
law 36927
subst 36926 55 1 13825 36928
spec 25599 1 36622
subst 36923 36924 36443 36929 36930
= 36244 64
refl 36875
law 36933
subst 36932 193 231 35513 36934
subst 36920 36921 36443 36931 36935
refl 36876
law 36937
subst 36919 36875 36443 36936 36938
subst 36880 36901 36881 36918 36939
subst 36880 36881 36713 36900 36940
refl 36877
law 36942
subst 36879 36876 36713 36941 36943
* 1 36245
= 36246 36945
s 193
= 6779 1
+ 231 51
+ 7060 51
= 36950 1
+ 51 30599
+ 51 35468
= 36953 231
refl 36952
law 36955
subst 36954 30599 231 35497 36956
spec 7063 51 35492
subst 36951 36952 36712 36957 36958
s 231
= 1 36950
+ 231 0
s 36962
+ 7060 0
s 36964
= 36965 193
add0 231
law 36967
refl 36963
law 36969
subst 36966 36962 231 36968 36970
addS 231 0
law 36972
subst 36951 36963 36960 36971 36973
refl 36949
law 36975
subst 36961 36949 36960 36974 36976
= 6779 193
refl 36947
law 36979
subst 36978 193 231 35513 36980
subst 36948 36960 36949 36977 36981
subst 36948 36949 36712 36959 36982
* 36947 36876
refl 36984
law 36985
subst 36946 36947 36712 36983 36986
subst 36247 36877 36714 36944 36987
subst 36247 36714 36255 36874 36988
subst 36247 36255 36258 36711 36989
subst 36242 193 5 36243 36990
mp 36235 36236 36991
intro 36992
mp 36232 3567 36993
intro 36994
gen 36995
mp 196 36226 36996
intro 36997
dne 36998
intro 36999
gen 37000
mp 362 36224 37001
intro 37002
spec 23916 1 23917
mp 244 37004 3567
mp 22039 37005 22083
intro 37006
mp 192 22094 37007
intro 37008
gen 37009
mp 353 37003 37010
intro 37011
imp 331 89
all 37013
= 31719 17
imp 37015 89
all 37016
imp 37017 89
imp 37018 89
imp 631 37019
imp 37020 89
imp 37021 89
all 37022
imp 37023 89
* 193 5
spec 315 37025 3567
spec 37024 17 37026
imp 639 89
all 37028
imp 37029 89
spec 37028 1 3567
imp 31726 639
* 396 1
+ 37033 5
= 37034 527
imp 37035 89
all 37036
imp 37037 89
imp 37038 89
imp 29566 37039
imp 37040 89
imp 37041 29575
all 37042
= 324 534
imp 37044 89
all 37045
imp 37046 89
imp 37047 89
imp 322 37048
imp 37049 89
= 534 333
imp 37051 89
all 37052
imp 37053 89
imp 37054 89
imp 322 37055
imp 37056 89
imp 37050 37057
all 37058
all 37059
spec 344 112 3567
spec 37060 17 37061
spec 37043 5 37062
spec 37032 1 37063
mp 331 37064 3567
mp 340 37031 37065
intro 37066
mp 37030 3567 37067
intro 37068
gen 37069
mp 37014 37027 37070
intro 37071
dne 37072
gen 37073
gen 37074
gen 37075
mp 351 37012 37076
intro 37077
mp 330 3567 31865
intro 37079
dne 37080
mp 322 3567 37081
mp 328 3567 3567
intro 37083
intro 37084
mp 330 3567 37085
intro 37086
dne 37087
spec 479 1 3567
= 1 31878
subst 37090 324 127 3567 31886
subst 19571 324 333 31887 37091
mp 334 37089 37092
intro 37093
mp 481 3567 37094
intro 37095
gen 37096
mp 327 37088 37097
intro 37098
dne 37099
mp 337 37082 37100
intro 37101
intro 37102
gen 37103
gen 37104
gen 37105
gen 37106
mp 345 37078 37107
intro 37108
= 304 168
imp 37110 89
all 37111
imp 37112 89
imp 37113 89
imp 302 37114
imp 37115 89
imp 37116 89
all 37117
imp 37118 89
imp 314 37119
all 37120
+ 1403 5
= 37122 0
imp 37123 89
all 37124
imp 37125 89
imp 37126 89
imp 17865 37127
imp 37128 89
imp 37129 89
all 37130
imp 37131 89
ind 314
+ 58 0
= 37134 0
imp 37135 89
all 37136
imp 37137 89
imp 37138 89
imp 235 37139
imp 37140 89
spec 37130 0 3567
mp 235 3567 35437
* 193 0
+ 37144 0
= 37145 0
spec 37136 0 3567
* 6 0
+ 37148 0
= 37149 1
mul0 193
law 37151
add0 37144
law 37153
subst 37150 37144 0 37152 37154
mp 37146 37147 37155
intro 37156
mp 37138 37143 37157
intro 37158
mp 37141 37142 37159
intro 37160
mp 37132 37133 37161
+ 586 5
= 37163 298
imp 37164 89
all 37165
imp 37166 89
imp 37167 89
imp 7017 37168
imp 37169 89
imp 37170 89
all 37171
imp 37172 89
mp 308 3567 3567
intro 37174
intro 37175
mp 310 3567 37176
intro 37177
dne 37178
+ 24788 5
= 37180 576
imp 37181 89
all 37182
imp 37183 89
imp 37184 89
imp 34652 37185
imp 37186 89
imp 37187 89
all 37188
imp 37189 89
= 6 298
imp 37191 89
= 6747 576
imp 37193 89
all 37194
imp 37195 89
+ 586 168
= 37197 298
imp 37198 89
all 37199
imp 37200 89
imp 37201 89
imp 37196 37202
imp 37203 89
spec 37188 6 3567
imp 35467 89
imp 37206 22685
imp 28774 37207
spec 210 6 3567
spec 37208 298 37209
mp 31114 37210 3567
mp 37192 37211 3567
mp 37196 3567 37212
+ 303 6
= 37214 168
spec 37199 1 3567
+ 583 168
= 37217 1
s 304
s 31908
= 37220 193
refl 37219
law 37222
subst 37221 304 17 3567 37223
addS 303 5
law 37225
subst 37218 37219 168 37224 37226
mp 37215 37216 37227
intro 37228
mp 37201 37213 37229
intro 37230
mp 37204 37205 37231
intro 37232
mp 37190 3567 37233
intro 37234
+ 586 0
= 37236 298
imp 37237 89
all 37238
imp 37239 89
imp 37240 89
imp 24660 37241
imp 37242 89
spec 37188 0 3567
spec 235 112 3567
mp 24660 3567 37245
* 298 193
+ 37247 0
= 37248 168
spec 37238 193 3567
+ 32311 0
= 37251 1
+ 303 298
= 32156 1
+ 64 1
+ 64 168
= 37255 37256
= 1 576
= 1 168
refl 6
law 37260
subst 37259 6 298 3567 37261
refl 298
law 37263
subst 37258 298 6 37262 37264
+ 58 6
refl 37266
law 37267
subst 37257 6 298 37265 37268
subst 37254 37214 168 37227 37269
mulS 298 1
law 37271
add0 37247
law 37273
subst 37252 37247 37253 37272 37274
subst 37252 37253 168 37270 37275
mp 37249 37250 37276
intro 37277
mp 37240 37246 37278
intro 37279
mp 37243 37244 37280
intro 37281
mp 37190 3567 37282
intro 37283
mp 37192 37235 37284
intro 37285
dne 37286
mp 37190 3567 37287
intro 37288
gen 37289
mp 307 37179 37290
intro 37291
dne 37292
intro 37293
mp 310 3567 32047
intro 37295
dne 37296
mp 302 37294 37297
mp 37173 3567 37298
intro 37299
gen 37300
mp 313 3567 37301
intro 37302
dne 37303
intro 37304
gen 37305
mp 37121 37162 37306
gen 37307
mp 316 37109 37308
intro 37309
imp 22690 283
imp 244 37311
all 37312
imp 37313 287
imp 37314 89
imp 37315 89
imp 244 37316
imp 37317 89
imp 37318 89
all 37319
imp 37320 89
imp 295 37321
all 37322
imp 21876 283
imp 244 37324
all 37325
imp 37326 200
imp 37327 89
imp 37328 89
imp 244 37329
imp 37330 89
imp 37331 89
all 37332
imp 37333 89
ind 295
= 59 168
imp 37336 89
all 37337
imp 37338 89
imp 21876 37339
imp 244 37340
all 37341
imp 102 89
imp 37342 37343
imp 37344 89
imp 37345 89
imp 235 37346
imp 37347 89
spec 37332 193 3567
spec 181 0 3567
imp 108 244
imp 240 37351
all 37352
spec 125 51 3567
spec 37353 1 37354
spec 37352 0 37355
mp 244 37356 3567
mp 21876 37357 3567
mp 20859 37350 37358
intro 37359
dne 37360
intro 37361
intro 37362
gen 37363
mp 37342 3567 37364
mp 102 37365 18311
intro 37366
mp 37345 37143 37367
intro 37368
mp 37348 37349 37369
intro 37370
mp 37334 37335 37371
= 8 576
imp 37373 89
all 37374
imp 37375 89
imp 37376 283
imp 244 37377
all 37378
imp 650 89
imp 37379 37380
imp 37381 89
imp 37382 89
imp 244 37383
imp 37384 89
imp 37385 89
all 37386
imp 37387 89
* 5 168
= 231 37389
imp 37390 89
all 37391
imp 37392 89
* 17 298
= 59 37394
imp 37395 89
all 37396
imp 37397 89
imp 22690 37398
imp 244 37399
all 37400
= 113 37389
imp 37402 89
all 37403
imp 37404 89
imp 37405 89
imp 37401 37406
imp 37407 89
imp 37408 89
imp 37393 37409
imp 37410 89
spec 37386 36689 3567
= 231 168
imp 37413 89
all 37414
imp 37415 89
spec 251 1 3567
spec 250 6 37417
mp 244 37418 3567
spec 235 5 3567
mp 37416 37419 37420
mp 37393 3567 37421
imp 37259 89
= 70 112
imp 37424 89
all 37425
imp 37426 89
= 70 148
imp 37428 89
all 37429
imp 37430 89
imp 37427 37431
spec 264 1 3567
spec 263 5 37433
spec 37432 168 37434
imp 378 431
imp 244 37436
spec 37437 1 3567
mp 244 37438 3567
spec 266 17 34774
spec 209 168 32399
mp 22690 37441 3567
mp 37423 37442 3567
mp 302 37440 37443
mp 279 37439 37444
mp 283 37435 37445
mp 37398 3567 37446
intro 37447
= 64 37389
spec 37396 5 3567
= 5112 37394
subst 2333 1 168 3567 22082
* 1 298
= 303 37453
spec 66 168 3567
spec 37454 5 37455
subst 37451 168 1 37452 37456
mp 37449 37450 37457
intro 37458
mp 37398 3567 37459
intro 37460
mp 37423 37448 37461
intro 37462
dne 37463
intro 37464
intro 37465
gen 37466
mp 37401 3567 37467
= 8 37389
imp 37469 89
all 37470
imp 37471 89
spec 30923 1 30924
spec 32554 36689 37473
mp 121 37474 3567
spec 274 1 3567
spec 273 6 37476
mp 37416 37477 37420
mp 37472 37475 37478
mp 37405 37468 37479
intro 37480
mp 37408 37422 37481
intro 37482
mp 37411 37412 37483
intro 37484
intro 37485
mp 121 3567 3567
intro 37487
intro 37488
mp 288 3567 37489
intro 37490
dne 37491
mp 121 37486 37492
intro 37493
mp 286 3567 3567
intro 37495
intro 37496
mp 288 3567 37497
intro 37498
dne 37499
mp 286 37494 37500
intro 37501
mp 289 3567 3567
intro 37503
intro 37504
mp 291 3567 37505
intro 37506
dne 37507
mp 289 37502 37508
intro 37509
mp 291 3567 31075
intro 37511
dne 37512
mp 244 37510 37513
intro 37514
mp 292 37515 3567
mp 37388 3567 37516
intro 37517
gen 37518
mp 294 3567 37519
intro 37520
dne 37521
intro 37522
gen 37523
mp 37323 37372 37524
gen 37525
mp 297 37310 37526
intro 37527
+ 33033 1
= 37529 69
imp 37530 89
all 37531
imp 37532 89
= 25 33033
imp 37534 89
all 37535
imp 37536 89
= 113 33796
imp 37538 89
all 37539
imp 37540 89
+ 33796 1
= 37542 5
imp 37543 89
all 37544
imp 37545 89
imp 37546 121
imp 37541 37547
spec 32555 23882 32556
spec 37548 59 37549
= 5 23882
spec 32406 23882 32407
= 1 33033
refl 23882
law 37554
subst 37553 23882 5 33051 37555
mp 37551 37552 37556
mp 37537 37550 37557
= 37542 148
imp 37559 89
all 37560
imp 37561 89
imp 244 37562
imp 23205 37563
= 147 15413
imp 37565 89
all 37566
imp 37567 89
imp 108 37568
imp 23261 37569
all 37570
= 2083 112
imp 37572 89
all 37573
imp 37574 89
+ 23982 1
= 37576 148
imp 37577 89
all 37578
imp 37579 89
imp 108 37580
imp 37575 37581
all 37582
all 37583
spec 157 5 3567
spec 37584 5 37585
spec 37571 51 37586
spec 37564 1 37587
mp 23624 37588 31108
mp 244 37589 3567
mp 37533 37558 37590
intro 37591
gen 37592
gen 37593
mp 275 37528 37594
intro 37595
+ 35470 1
= 37597 35468
imp 37598 89
all 37599
imp 37600 89
= 25671 18
imp 37602 89
all 37603
imp 37604 89
imp 37605 32552
all 37606
spec 166 5 3567
spec 37607 1 37608
spec 164 51 37609
= 169 35468
imp 37611 89
all 37612
imp 37613 89
= 37597 168
imp 37615 89
all 37616
imp 37617 89
+ 33939 1
= 37619 298
imp 37620 89
all 37621
imp 37622 89
= 37619 5
imp 37624 89
all 37625
imp 37626 89
imp 28774 37627
imp 37623 37628
+ 33185 1
= 37630 17
imp 37631 89
all 37632
imp 37633 89
= 37630 5
imp 37635 89
all 37636
imp 37637 89
imp 108 37638
imp 37634 37639
all 37640
spec 125 35468 3567
spec 37641 6 37642
spec 37629 30599 37643
= 35468 6
imp 35472 37627
spec 110 35468 3567
spec 37646 6 37647
subst 37259 6 7060 35485 37261
subst 35472 7060 6 37649 35469
mp 37645 37648 37650
mp 37618 37644 37651
= 7 35468
imp 37653 89
all 37654
imp 37655 89
= 680 168
imp 37657 89
all 37658
imp 37659 89
imp 186 28774
imp 37660 37661
spec 28779 193 28780
spec 37662 30599 37663
mp 173 37664 3567
= 193 30599
imp 35495 186
spec 110 193 3567
spec 37667 30599 37668
subst 35498 30599 231 35497 35511
subst 35495 231 30599 37670 35513
mp 37666 37669 37671
mp 37656 37665 37672
mp 37614 37652 37673
mp 37601 37610 37674
intro 37675
gen 37676
gen 37677
mp 268 37596 37678
intro 37679
= 26654 363
imp 37681 89
all 37682
imp 37683 89
* 112 64
= 37685 69
spec 37682 64 3567
* 127 4790
= 37688 1
* 253 5
* 15413 17
= 37691 5112
refl 37690
law 37693
subst 37692 253 17 3567 37694
= 1 37691
spec 26639 1 26640
spec 33841 5 37697
subst 37696 37690 37685 37698 37694
subst 37689 37690 69 37695 37699
mp 37686 37687 37700
intro 37701
mp 37684 3567 37702
intro 37703
gen 37704
mp 256 3567 37705
intro 37706
dne 37707
intro 37708
gen 37709
gen 37710
gen 37711
mp 265 37680 37712
intro 37713
+ 9190 1
= 37715 69
imp 37716 89
all 37717
imp 37718 89
= 231 9190
imp 37720 89
all 37721
imp 37722 89
= 37715 5
imp 37724 89
all 37725
imp 37726 89
imp 37727 244
imp 37723 37728
spec 37353 9190 37354
spec 37729 59 37730
= 51 9190
= 51 1
imp 37733 244
spec 110 51 3567
spec 37734 9190 37735
= 1 9190
refl 9190
law 37738
subst 37737 9190 51 9196 37739
mp 37732 37736 37740
mp 37723 37731 37741
= 37715 148
imp 37743 89
all 37744
imp 37745 89
imp 244 37746
imp 508 37747
= 32607 15413
imp 37749 89
all 37750
imp 37751 89
imp 108 37752
imp 374 37753
all 37754
spec 32622 5 32623
spec 37755 51 37756
spec 37748 1 37757
mp 240 37758 3567
mp 244 37759 3567
mp 37719 37742 37760
intro 37761
intro 37762
gen 37763
gen 37764
mp 252 37714 37765
intro 37766
imp 97 235
spec 175 0 3567
spec 37768 1 37769
mp 97 37770 22045
gen 37771
mp 236 37767 37772
intro 37773
imp 117 89
= 221 220
* 112 193
= 220 37777
imp 37778 22731
imp 1770 37779
= 37777 221
= 112 5
imp 37781 37782
imp 32552 37783
all 37784
spec 226 5 3567
spec 37785 17 37786
spec 37780 1 37787
imp 37380 378
spec 206 17 3567
spec 37789 5 37790
mp 37775 37791 3567
mp 390 37788 37792
* 112 6
= 1 37794
refl 220
law 37796
subst 37795 220 221 3567 37797
mp 37776 37793 37798
subst 8986 5 17 37799 8988
mp 37 3567 37800
intro 37801
= 37777 220
imp 37803 22729
imp 132 37804
* 127 193
= 37806 221
= 127 5
imp 37807 37808
imp 30920 37809
all 37810
spec 226 17 3567
spec 37811 5 37812
spec 37805 1 37813
mp 117 37814 3567
mp 222 37815 3567
mp 37 3567 37816
intro 37817
mp 37775 37802 37818
intro 37819
dne 37820
intro 37821
gen 37822
gen 37823
gen 37824
mp 230 37774 37825
intro 37826
= 36689 0
= 127 128
= 1 23743
refl 23662
law 37831
subst 37830 23662 112 33946 37832
subst 37829 0 1 22083 37833
subst 13587 113 17 3567 37834
intro 37835
= 37255 0
= 17591 0
imp 37838 191
spec 218 64 3567
spec 37839 1 37840
+ 4790 5
= 37842 1
= 1 37389
mulS 1 5
law 37845
refl 36689
law 37847
subst 37844 36689 37255 37846 37848
subst 37843 36689 0 3567 37849
mp 37837 37841 37850
mp 191 37836 37851
intro 37852
+ 37794 36689
+ 37794 0
= 37854 37855
+ 1 37389
= 37857 18228
= 37389 0
imp 37858 37859
+ 1 37394
= 37861 13
= 37394 5
imp 37862 37863
all 37864
spec 46 36689 3567
spec 37865 0 37866
spec 37860 37794 37867
* 127 168
+ 37869 37389
= 37870 1
* 113 6
* 13266 168
= 37873 1
* 17 6
* 112 168
= 37876 1
+ 37869 0
= 1 37878
add0 37794
law 37880
refl 37855
law 37882
subst 37879 37855 37794 37881 37883
= 1 37869
refl 37794
law 37886
subst 37885 37794 37875 3567 37887
subst 37877 37794 37855 37884 37888
* 1 168
= 37873 37890
refl 37872
law 37892
subst 37891 113 17 3567 37893
subst 37874 37875 37855 37889 37894
+ 5099 112
+ 64 37896
+ 1 37897
= 1 37873
* 13546 7060
+ 5 127
* 37901 35452
= 37902 1
+ 1 64
+ 37904 37896
+ 35723 1
+ 5 17591
= 37906 37907
spec 22 64 32981
spec 37908 37896 37909
* 1 7060
* 112 7060
+ 37911 37912
* 5 35452
* 127 35452
+ 37914 37915
= 37916 1
+ 37904 37912
+ 35723 37915
= 37919 37906
= 37915 1
+ 112 5099
spec 33403 5099 33404
+ 33796 148
* 127 51
+ 37925 146
= 37926 1
+ 112 148
+ 127 146
= 37929 128
refl 37928
law 37931
subst 37930 148 5099 34316 37932
= 37926 36033
spec 53 112 3567
refl 37924
law 37936
subst 37934 33796 112 37935 37937
subst 37927 37928 37922 37933 37938
* 127 231
+ 37925 26654
= 37940 37941
spec 35801 51 35802
spec 37942 5 37943
subst 37921 37924 37922 37939 37944
subst 37921 37922 37896 37923 37945
refl 37918
law 37947
subst 37920 37912 37896 37946 37948
+ 1 37915
= 37916 37950
= 37914 1
+ 52 64
+ 23882 4790
+ 1 4790
= 37954 37955
refl 37953
law 37957
subst 37956 52 1 23885 37958
spec 33093 5 33094
subst 37952 37953 37904 37959 37960
refl 37913
law 37962
subst 37951 37911 37904 37961 37963
subst 37917 37918 37905 37949 37964
* 37901 1
+ 59 26654
= 37966 37967
spec 79 112 33102
spec 37968 7060 37969
subst 37903 37913 37905 37965 37970
subst 37903 37905 37898 37910 37971
* 13546 6
* 37901 168
= 37974 37966
refl 37973
law 37976
subst 37975 6 7060 35485 37977
spec 33403 1 33404
subst 37891 113 13546 37979 37893
subst 37874 37973 37900 37978 37980
subst 37874 37900 37898 37972 37981
subst 37899 37872 37898 37982 37893
+ 37896 37904
+ 17596 127
+ 37985 35723
= 37986 1
+ 64 112
+ 1 37988
+ 5099 37989
+ 4790 127
+ 5 37991
+ 17596 37992
= 37993 1
+ 5099 37988
+ 1 37995
+ 17596 37991
+ 5 37997
= 37998 8
+ 17596 17591
+ 4790 17598
= 38000 38001
spec 35925 64 35926
spec 38002 112 38003
refl 37996
law 38005
subst 37999 37995 37897 38004 38006
spec 35925 1 35926
spec 17600 37988 38008
subst 37994 37996 37898 38007 38009
+ 112 37904
+ 5099 38011
+ 127 35723
+ 17596 38013
= 38014 17598
= 38013 1
+ 112 64
+ 1 38017
+ 127 4790
+ 5 38019
= 38020 8
spec 33403 64 33404
refl 38018
law 38023
subst 38021 38017 37988 38022 38024
spec 33419 64 33420
subst 38016 38018 37989 38025 38026
refl 38012
law 38028
subst 38015 38011 37989 38027 38029
+ 37985 1
+ 17596 128
= 38031 38032
+ 26144 5
+ 38034 1
= 38035 35921
all 38036
spec 23 5099 3567
spec 38037 112 38038
spec 38033 37904 38039
subst 37987 38012 37990 38030 38040
subst 37987 37990 37898 38010 38041
+ 37896 36689
+ 37985 37389
= 38044 38031
= 37389 1
= 37389 59
subst 38047 6 7060 35485 37848
subst 38046 37911 37904 37961 38048
refl 38043
law 38050
subst 38045 36689 37904 38049 38051
= 37870 37857
= 37869 1
= 37869 26654
subst 38055 6 7060 35485 37887
subst 38054 37912 37896 37946 38056
refl 37854
law 38058
subst 38053 37794 37896 38057 38059
subst 37871 38043 37984 38052 38060
subst 37871 37984 37898 38042 38061
subst 37871 37898 37872 37983 38062
subst 37871 37872 37855 37895 38063
mp 37856 37868 38064
mp 37828 37853 38065
mp 22729 3567 38066
intro 38067
gen 38068
mp 116 3567 38069
intro 38070
dne 38071
intro 38072
intro 38073
gen 38074
gen 38075
gen 38076
mp 227 37827 38077
intro 38078
+ 5 193
= 38080 0
= 193 0
imp 38081 38082
imp 217 38083
all 38084
= 18228 0
imp 38086 890
ind 217
mp 38087 38088 29428
= 9 0
nz 8
law 38091
s 18
= 38093 1
+ 17 6
= 1 38095
addS 5 1
law 38097
refl 38080
law 38099
subst 38096 38080 9 38098 38100
subst 38094 38080 0 3567 38101
mp 38090 38092 38102
intro 38103
dne 38104
intro 38105
intro 38106
gen 38107
mp 38085 38089 38108
gen 38109
mp 219 38079 38110
intro 38111
spec 29964 1 29965
mp 108 38113 3567
mp 187 38114 3567
mp 186 29434 38115
mp 204 38116 3567
mp 23619 29430 38117
intro 38118
dne 38119
intro 38120
intro 38121
gen 38122
gen 38123
mp 215 38112 38124
intro 38125
spec 1763 1 3567
= 21430 1
= 1 133
refl 135
law 38130
subst 38129 135 17 3567 38131
subst 9092 17 135 38132 9758
= 21430 128
+ 51 13546
+ 112 193
+ 127 6
= 1 38137
= 38137 1
+ 112 231
+ 127 7060
= 38141 1
+ 51 113
+ 51 13266
= 38144 231
refl 38143
law 38146
subst 38145 113 13546 37979 38147
spec 16594 1 16600
subst 38142 38143 38135 38148 38149
= 38137 128
refl 38136
law 38152
subst 38151 193 231 35513 38153
subst 38139 38140 38135 38150 38154
subst 38138 38136 38135 38155 38153
+ 33751 1
+ 33164 5
= 38158 1
+ 33164 1
= 38160 16593
spec 7064 112 7065
spec 38161 1 38162
subst 38159 38143 38135 38148 38163
= 21430 13
refl 680
law 38166
subst 38165 298 33751 33956 38167
subst 38128 38157 38135 38164 38168
subst 38128 38135 38136 38156 38169
subst 38134 193 5 36243 38170
subst 38128 135 17 38133 38171
mp 1728 38127 38172
intro 38173
mp 1765 3567 38174
intro 38175
gen 38176
mp 196 22095 38177
intro 38178
dne 38179
mp 1731 3567 38180
intro 38181
= 112 113
= 1 23662
refl 23654
law 38185
subst 38184 23654 17 35871 38186
subst 38183 0 1 22083 38187
subst 9132 25 5 3567 38188
mp 37 3567 38189
intro 38190
dne 38191
mp 1731 3567 38192
intro 38193
mp 192 38182 38194
intro 38195
dne 38196
mp 1731 3567 38197
intro 38198
gen 38199
mp 107 3567 38200
intro 38201
dne 38202
intro 38203
intro 38204
gen 38205
gen 38206
mp 211 38126 38207
intro 38208
imp 1314 2347
all 38210
imp 206 38211
all 38212
imp 97 89
imp 38214 21876
all 38215
ind 206
mp 97 3567 22045
intro 38218
dne 38219
intro 38220
gen 38221
mp 38216 38217 38222
spec 175 1 3567
spec 174 17 38224
spec 37789 1 3567
= 577 6
imp 38227 89
all 38228
imp 38229 89
imp 650 38230
spec 175 17 3567
spec 38231 1 38232
mp 121 38233 3567
subst 7022 193 5 36243 38234
mp 1731 3567 38235
intro 38236
mp 287 38226 38237
mp 279 38225 38238
subst 37376 193 5 36243 38239
mp 21953 3567 38240
intro 38241
gen 38242
mp 196 22095 38243
intro 38244
dne 38245
mp 2347 3567 38246
intro 38247
spec 97 6 3567
subst 22690 0 1 22083 38249
mp 2347 3567 38250
intro 38251
mp 192 38248 38252
intro 38253
dne 38254
intro 38255
gen 38256
intro 38257
gen 38258
mp 38213 38223 38259
mp 207 38209 38260
intro 38261
imp 38082 89
= 6 193
imp 38264 89
all 38265
imp 38266 89
imp 38263 38267
imp 198 38268
all 38269
imp 890 89
= 0 193
imp 38272 89
all 38273
imp 38274 89
imp 38271 38275
ind 198
mp 890 3567 22048
intro 38278
dne 38279
intro 38280
mp 38276 38277 38281
= 193 193
spec 38265 1 3567
refl 193
law 38285
mp 38283 38284 38286
intro 38287
intro 38288
intro 38289
gen 38290
mp 38270 38282 38291
mp 199 38262 38292
intro 38293
spec 110 1 3567
spec 109 5 38295
subst 8986 5 1 3567 8988
mp 2333 38296 38297
mp 204 29435 38298
mp 23619 29430 38299
intro 38300
intro 38301
gen 38302
gen 38303
mp 190 38294 38304
intro 38305
nz 1
law 38307
= 38080 23652
+ 1 6
= 38310 18228
= 6 0
imp 38311 38312
+ 1 168
= 38314 13
= 168 5
imp 38315 38316
all 38317
spec 46 193 3567
spec 38318 0 38319
spec 38313 5 38320
= 38095 1
= 1 23654
refl 23652
law 38324
subst 38323 23652 5 23877 38325
subst 35451 5 23652 38326 3567
+ 17 7060
= 38328 1
+ 17 231
= 38330 35461
spec 33258 51 33259
spec 38331 1 38332
subst 38329 7062 35448 35459 38333
= 38095 25
subst 38335 193 231 35513 38100
subst 38322 34410 35448 38334 38336
subst 38322 35448 7 35490 38337
subst 38322 7 23652 38327 38338
mp 38309 38321 38339
mp 38082 38308 38340
mp 89 3567 38341
intro 38342
gen 38343
mp 179 3567 38344
intro 38345
dne 38346
intro 38347
gen 38348
mp 182 38306 38349
intro 38350
spec 37658 1 3567
+ 298 5
= 38353 193
refl 25
law 38355
subst 7594 25 5 3567 38356
subst 8986 5 25 38357 8988
= 38353 1
+ 51 42
s 25
s 135
= 1 38362
= 38362 1
+ 42 51
+ 5 112
+ 38366 51
= 38367 1
+ 1 35452
spec 34411 17 34413
+ 1 35470
+ 5 33939
= 38372 8
refl 38371
law 38374
subst 38373 35470 35452 35866 38375
+ 38366 1
= 38377 33256
spec 22 17 32981
spec 38378 51 38379
subst 38368 38371 38369 38376 38380
subst 38368 38369 38360 38370 38381
s 42
= 1 38367
+ 42 0
s 38385
+ 38366 0
s 38387
= 38388 193
add0 42
law 38390
refl 38386
law 38392
subst 38389 38385 42 38391 38393
addS 42 0
law 38395
subst 38368 38386 38383 38394 38396
refl 38365
law 38398
subst 38384 38365 38383 38397 38399
= 38362 193
spec 17764 1 17765
refl 38361
law 38403
subst 38401 25 42 38402 38404
subst 38364 38383 38365 38400 38405
subst 38364 38365 38360 38382 38406
subst 38363 38361 38360 38407 38404
+ 33751 5
= 38409 1
+ 51 135
= 38411 231
refl 35461
law 38413
subst 38412 25 42 38402 38414
= 38157 38143
spec 7064 17 7065
spec 38416 1 38417
subst 38410 35461 38360 38415 38418
= 38353 13
refl 169
law 38421
subst 38420 168 35452 35881 38422
subst 38359 35460 38360 38419 38423
subst 38359 38360 38361 38408 38424
subst 38354 25 5 38358 38425
mp 170 38352 38426
intro 38427
mp 37660 3567 38428
intro 38429
gen 38430
mp 107 3567 38431
intro 38432
dne 38433
intro 38434
gen 38435
gen 38436
mp 176 38351 38437
intro 38438
spec 130 1 3567
+ 113 5
= 38441 18
= 25671 113
= 13266 112
imp 38443 38444
= 30648 8
= 30647 5
imp 38446 38447
all 38448
spec 40 113 3567
spec 38449 17 38450
spec 38445 5 38451
+ 13266 17
= 38453 1
+ 1 38366
+ 133 5
= 1 38456
= 38456 1
+ 17 127
+ 38459 5
= 38460 1
+ 5 13546
spec 32 112 33274
+ 17 13266
= 38464 25
refl 33256
law 38466
subst 38465 113 13546 37979 38467
+ 38459 1
+ 17 128
= 38469 38470
spec 32940 112 32941
spec 38471 1 38472
subst 38461 33256 38462 38468 38473
subst 38461 38462 38455 38463 38474
= 38456 13
spec 33403 5 33404
refl 159
law 38478
subst 38476 135 38366 38477 38479
subst 38458 38377 38455 38475 38480
subst 38457 159 38455 38481 38479
+ 13546 5
+ 37901 17
= 38484 1
+ 1 135
+ 5 133
= 38487 8
refl 38486
law 38489
subst 38488 135 38366 38477 38490
+ 37901 1
= 38492 33418
spec 22 112 32981
spec 38493 5 38494
subst 38485 38486 38455 38491 38495
= 38453 42
refl 38441
law 38498
subst 38497 113 13546 37979 38499
subst 38454 38483 38455 38496 38500
subst 38454 38455 159 38482 38501
subst 38454 159 18 3567 38502
mp 38442 38452 38503
mp 114 38440 38504
intro 38505
mp 132 3567 38506
intro 38507
gen 38508
mp 162 3567 38509
intro 38510
dne 38511
intro 38512
gen 38513
gen 38514
gen 38515
mp 167 38439 38516
intro 38517
+ 26643 1
= 38519 146
imp 38520 89
all 38521
imp 38522 89
+ 26645 1
= 38524 26643
imp 38525 89
all 38526
imp 38527 89
+ 5099 26654
+ 26643 38529
= 38530 146
spec 38526 38529 3567
+ 17596 64
+ 26645 38533
= 38534 17664
= 1 32838
refl 490
law 38537
subst 38536 490 127 3567 38538
subst 7010 127 490 38539 7012
* 32838 5
+ 17596 38541
+ 26645 38542
* 32838 1
= 38543 38544
refl 113
law 38546
subst 13267 113 17 3567 38547
subst 9092 17 113 38548 9758
= 38543 1
+ 5099 26144
+ 26683 38551
+ 64 38552
* 490 113
* 32838 13266
= 1 38555
= 38555 1
+ 5 379
* 38558 13546
+ 17 527
* 38560 37901
= 38561 1
+ 64 5099
+ 26683 26144
+ 38563 38564
+ 4790 17596
+ 24501 26161
+ 38566 38567
= 38568 1
+ 5099 38564
+ 64 38570
+ 17596 38567
+ 4790 38572
= 38573 17591
+ 17596 32912
+ 24501 17598
= 38575 38576
spec 35925 26683 35926
spec 38577 26144 38578
refl 38571
law 38580
subst 38574 38570 38552 38579 38581
+ 38566 1
= 38583 38001
spec 27796 5099 27797
spec 38584 38564 38585
subst 38569 38571 38553 38582 38586
* 5 13546
* 379 13546
+ 38588 38589
* 17 37901
* 527 37901
+ 38591 38592
= 38593 1
+ 38563 38589
+ 38566 38592
= 38596 38583
= 38592 1
+ 26690 26643
+ 24509 26645
= 38600 1
+ 26683 26643
+ 24501 26645
= 38603 32912
refl 38602
law 38605
subst 38604 26643 26144 26648 38606
+ 1 26645
= 38600 38608
refl 38599
law 38610
subst 38609 26690 26683 26695 38611
subst 38601 38602 38564 38607 38612
* 527 8
+ 24509 23962
= 38614 38615
spec 26769 1 26770
spec 38616 112 38617
subst 38598 38599 38564 38613 38618
refl 38595
law 38620
subst 38597 38589 38564 38619 38621
+ 1 38592
= 38593 38623
= 38591 1
+ 59 5099
+ 69 17596
= 38627 35745
refl 38626
law 38629
subst 38628 59 64 5115 38630
spec 72 112 27320
subst 38625 38626 38563 38631 38632
refl 38590
law 38634
subst 38624 38588 38563 38633 38635
subst 38594 38595 38565 38622 38636
* 38560 1
+ 70 23962
= 38638 38639
spec 17758 379 17759
spec 38640 13546 38641
subst 38562 38590 38565 38637 38642
subst 38562 38565 38553 38587 38643
* 38558 113
* 38560 13266
= 38646 38638
refl 38645
law 38648
subst 38647 113 13546 37979 38649
* 1 13266
= 38555 38651
spec 4779 5 4780
refl 38554
law 38654
subst 38652 490 38558 38653 38655
subst 38557 38645 38559 38650 38656
subst 38557 38559 38553 38644 38657
subst 38556 38554 38553 38658 38655
+ 26683 5099
+ 64 38660
+ 26144 38661
+ 24501 17596
+ 4790 38663
+ 26161 38664
= 38665 1
+ 26144 38660
+ 64 38667
+ 26161 38663
+ 4790 38669
= 38670 17591
= 38669 1
+ 26144 5099
+ 26683 38673
+ 26161 17596
+ 24501 38675
= 38676 32912
+ 26161 1
+ 1 26161
= 38678 38679
spec 15 26144 3567
spec 38680 5099 38681
refl 38674
law 38683
subst 38677 38673 38551 38682 38684
+ 26161 32912
+ 24501 38678
= 38686 38687
+ 26182 8
+ 26182 1
+ 5 38690
= 38689 38691
all 38692
spec 34 26144 3567
spec 38693 26683 38694
spec 38688 5099 38695
subst 38672 38674 38552 38685 38696
refl 38668
law 38698
subst 38671 38667 38552 38697 38699
+ 26161 17591
+ 4790 38678
= 38701 38702
spec 38693 64 38694
spec 38703 38660 38704
subst 38666 38668 38553 38700 38705
* 490 1
+ 5099 38707
+ 26144 38708
+ 26161 38542
= 38710 38678
= 38542 1
+ 64 26683
+ 5099 38713
+ 4790 24501
+ 17596 38715
= 38716 1
+ 5099 26683
+ 64 38718
+ 17596 24501
+ 4790 38720
= 38721 17591
spec 35746 26683 35747
refl 38719
law 38724
subst 38722 38718 38660 38723 38725
spec 38002 26683 38003
subst 38717 38719 38661 38726 38727
= 38542 17598
= 38541 1
* 38558 1
* 38560 5
= 38732 1
+ 59 26690
+ 69 24509
= 38735 1
+ 64 26690
+ 4790 24509
= 38738 17591
refl 38737
law 38740
subst 38739 26690 26683 26695 38741
= 38735 27334
refl 38734
law 38744
subst 38743 59 64 5115 38745
subst 38736 38737 38713 38742 38746
spec 38640 1 38641
subst 38733 38734 38713 38747 38748
= 38541 64
refl 38707
law 38751
subst 38750 490 38558 38653 38752
subst 38730 38731 38713 38749 38753
refl 38708
law 38755
subst 38729 38707 38713 38754 38756
subst 38712 38714 38661 38728 38757
refl 38709
law 38759
subst 38711 38708 38661 38758 38760
+ 1 38542
= 38543 38762
+ 26643 38708
refl 38764
law 38765
subst 38763 26643 26144 26648 38766
subst 38550 38709 38662 38761 38767
subst 38550 38662 38553 38706 38768
subst 38550 38553 38554 38659 38769
subst 38545 113 17 38549 38770
subst 38535 490 127 38540 38771
mp 38531 38532 38772
intro 38773
mp 38528 3567 38774
intro 38775
gen 38776
mp 116 3567 38777
intro 38778
dne 38779
mp 38523 3567 38780
intro 38781
gen 38782
mp 131 3567 38783
intro 38784
dne 38785
intro 38786
intro 38787
gen 38788
gen 38789
gen 38790
gen 38791
mp 158 38518 38792
intro 38793
+ 1033 1
= 38795 133
imp 38796 89
all 38797
imp 38798 89
+ 8359 1
= 38800 1033
imp 38801 89
all 38802
imp 38803 89
+ 1033 8
= 38805 133
spec 38802 8 3567
+ 8359 18
= 38808 13546
+ 32838 1
= 38808 38810
= 38808 1
+ 112 379
+ 5 38813
+ 1 38814
+ 490 113
+ 32838 13266
= 1 38817
= 38817 1
+ 38558 13546
+ 38560 37901
= 38821 1
+ 1 38813
+ 5 38823
spec 32 38813 33274
+ 379 13546
+ 5 38826
+ 527 37901
+ 17 38828
= 38829 25
= 38828 1
+ 1 1033
+ 5 8359
= 38833 8
spec 4779 112 4780
refl 38832
law 38836
subst 38834 1033 38813 38835 38837
+ 527 8
+ 5 1104
= 38839 38840
spec 7107 1 7108
spec 38841 112 38842
subst 38831 38832 38823 38838 38843
refl 38827
law 38845
subst 38830 38826 38823 38844 38846
+ 38560 1
+ 17 1104
= 38848 38849
spec 32940 379 32941
spec 38850 13546 38851
subst 38822 38827 38824 38847 38852
subst 38822 38824 38815 38825 38853
+ 38558 113
+ 38560 13266
= 38856 38848
refl 38855
law 38858
subst 38857 113 13546 37979 38859
+ 1 13266
= 38817 38861
refl 38816
law 38863
subst 38862 490 38558 38653 38864
subst 38819 38855 38820 38860 38865
subst 38819 38820 38815 38854 38866
subst 38818 38816 38815 38867 38864
+ 38813 13
+ 127 527
+ 38870 17732
= 38871 1
+ 1 38558
+ 112 38873
+ 5 38560
+ 127 38875
= 38876 1
+ 112 38558
+ 1 38878
+ 127 38560
+ 5 38880
= 38881 8
+ 127 25
= 38883 38470
spec 16598 5 16599
spec 38884 379 38885
refl 38879
law 38887
subst 38882 38878 38814 38886 38888
spec 33419 38558 33420
subst 38877 38879 38815 38889 38890
+ 379 13
+ 112 38892
+ 527 17732
+ 127 38894
= 38895 128
= 38894 1
+ 1 490
+ 5 32838
= 38899 8
refl 38898
law 38901
subst 38900 490 38558 38653 38902
spec 38841 5 38842
subst 38897 38898 38873 38903 38904
refl 38893
law 38906
subst 38896 38892 38873 38905 38907
+ 38870 1
+ 127 1104
= 38909 38910
spec 16619 379 16620
spec 38911 13 38912
subst 38872 38893 38874 38908 38913
subst 38872 38874 38815 38891 38914
+ 38813 8
+ 38870 18
= 38917 38909
refl 38916
law 38919
subst 38918 8 13 33216 38920
+ 1 18
= 38808 38922
refl 38805
law 38924
subst 38923 1033 38813 38835 38925
subst 38812 38916 38869 38921 38926
subst 38812 38869 38815 38915 38927
subst 38812 38815 38816 38868 38928
subst 38811 113 17 38549 38929
subst 38809 490 127 38540 38930
mp 38806 38807 38931
intro 38932
mp 38804 3567 38933
intro 38934
gen 38935
mp 116 3567 38936
intro 38937
dne 38938
mp 38799 3567 38939
intro 38940
gen 38941
mp 131 3567 38942
intro 38943
dne 38944
intro 38945
intro 38946
gen 38947
gen 38948
gen 38949
gen 38950
mp 145 38794 38951
intro 38952
= 25672 17
spec 37573 8 3567
+ 379 18
= 38956 1
= 38956 13
= 1 30647
subst 38959 13266 112 3567 30759
subst 5771 112 13266 38960 6324
+ 1 37901
+ 30647 5
= 1 38963
= 38963 1
+ 30927 5
= 38966 1
+ 5 16667
spec 32 127 33274
+ 17 490
= 38970 25
spec 27776 1 27777
refl 33418
law 38973
subst 38971 128 16667 38972 38974
+ 30927 1
+ 17 2083
= 38976 38977
spec 32940 127 32941
spec 38978 1 38979
subst 38967 33418 38968 38975 38980
subst 38967 38968 38962 38969 38981
= 38963 13
spec 27776 5 27777
refl 25671
law 38985
subst 38983 13266 37901 38984 38986
subst 38965 38492 38962 38982 38987
subst 38964 25671 38962 38988 38986
+ 127 13
+ 379 17732
= 38991 1
+ 5 30647
= 38993 8
refl 38861
law 38995
subst 38994 13266 37901 38984 38996
all 38841
spec 34 127 3567
spec 38998 1 38999
spec 16597 5 39000
subst 38992 38861 38962 38997 39001
= 38956 2083
refl 25672
law 39004
subst 39003 8 13 33216 39005
subst 38957 38990 38962 39002 39006
subst 38957 38962 25671 38989 39007
subst 38958 13266 112 38961 39008
subst 38957 113 17 38549 39009
mp 38954 38955 39010
intro 39011
mp 37575 3567 39012
intro 39013
gen 39014
mp 116 3567 39015
intro 39016
dne 39017
mp 32552 3567 39018
intro 39019
gen 39020
mp 116 3567 39021
intro 39022
dne 39023
intro 39024
intro 39025
gen 39026
gen 39027
gen 39028
mp 126 38953 39029
intro 39030
= 23652 1
spec 106 0 3567
= 23654 1
subst 39034 5 1 3567 23877
mp 39032 39033 39035
intro 39036
intro 39037
gen 39038
gen 39039
mp 111 39031 39040
intro 39041
= 30599 193
spec 100 51 3567
= 1 6
subst 39045 193 231 35513 38286
subst 35499 231 193 39046 35497
mp 39043 39044 39047
intro 39048
gen 39049
mp 103 39042 39050
intro 39051
spec 95 1 3567
mp 3 39053 13823
intro 39054
gen 39055
mp 98 39052 39056
intro 39057
= 18228 1
spec 90 0 3567
mp 39059 39060 35503
intro 39061
gen 39062
mp 93 39058 39063
intro 39064
* 69 193
* 17 221
= 39066 39067
imp 84 39068
all 39069
* 1 0
* 5 39071
= 1000 39072
ind 84
* 69 0
= 39075 1
* 5 0
* 17 0
= 39078 70
= 1 39077
mul0 1
law 39081
refl 39071
law 39083
subst 39080 39071 0 39082 39084
refl 39077
law 39086
subst 39079 0 39071 39085 39087
= 1 39078
mul0 5
law 39090
subst 39089 39077 0 39091 39087
subst 22039 39077 39072 39088 39092
mul0 59
law 39094
subst 39076 0 39072 39093 39095
mp 39073 39074 39096
* 363 6
= 39098 1
+ 82 69
* 363 5
+ 39101 363
= 39102 1
+ 83 69
+ 36166 363
= 39105 1
+ 59 5
* 17 39107
+ 69 17
* 112 39109
= 39110 253
= 1 37875
mulS 5 1
law 39113
refl 221
law 39115
subst 39112 221 39107 39114 39116
refl 39108
law 39118
subst 39111 39107 221 39117 39119
= 1 39110
+ 69 1
* 112 39122
+ 36166 253
= 39123 39124
spec 33809 59 33810
spec 39125 5 39126
subst 39121 39108 39104 39127 39119
subst 39106 39108 39067 39120 39128
= 39102 35257
refl 39100
law 39131
subst 39130 82 83 3567 39132
subst 39103 39104 39067 39129 39133
mulS 69 1
law 39135
subst 39099 39100 39067 39134 39136
intro 39137
gen 39138
mp 39070 39097 39139
gen 39140
gen 39141
mp 87 39065 39142
intro 39143
* 1 18
* 5 3906
= 39146 1
+ 5112 64
+ 5099 4790
= 39149 1
+ 70 64
+ 148 4790
+ 148 1
= 39152 39153
spec 66 1 3567
spec 65 5 39155
refl 39151
law 39157
subst 39154 64 59 39156 39158
= 39149 37955
spec 65 17 39155
refl 39148
law 39162
subst 39160 5112 70 39161 39163
subst 39150 39151 77 39159 39164
* 5 113
+ 5099 59
= 39166 39167
spec 73 17 33079
spec 39168 5 39169
subst 39147 39148 77 39165 39170
* 3906 1
* 1 3906
= 39172 39173
spec 66 18 3567
spec 39174 1 39175
subst 17731 39145 77 39171 39176
gen 39177
gen 39178
gen 39179
mp 81 39144 39180
intro 39181
* 17 38080
+ 69 220
= 39183 39184
imp 72 39185
all 39186
* 5 18228
+ 59 39077
= 39188 39189
ind 72
* 17 23652
= 39192 1
= 69 1
+ 59 0
+ 69 0
= 39196 39122
refl 39195
law 39198
subst 39197 0 39077 39092 39199
= 1 39196
add0 59
law 39202
subst 39201 39195 59 39203 39199
subst 39194 39195 39189 39200 39204
= 39192 70
refl 39188
law 39207
subst 39206 18228 1 35503 39208
subst 39193 59 39189 39205 39209
mp 39190 39191 39210
* 112 38095
= 39212 1
* 17 9
* 112 38093
= 39215 1
+ 68 17
* 112 18
+ 39218 112
= 39219 1
+ 71 17
+ 363 148
+ 39222 112
= 39223 1
+ 70 17
+ 69 39225
+ 148 112
+ 363 39227
+ 363 1
= 39228 39229
mulS 17 1
law 39231
subst 37795 220 39225 39232 37797
refl 39226
law 39234
subst 39230 39225 220 39233 39235
+ 39222 1
+ 363 39153
= 39237 39238
+ 18628 5
+ 39240 1
+ 18628 8
= 39241 39242
all 39243
spec 23 69 3567
spec 39244 70 39245
spec 39239 17 39246
subst 39224 39226 39184 39236 39247
= 39219 13546
refl 39217
law 39250
subst 39249 68 71 3567 39251
subst 39220 39221 39184 39248 39252
mulS 17 8
law 39254
subst 39216 39217 39184 39253 39255
= 39212 253
refl 39183
law 39258
subst 39257 38080 9 38098 39259
subst 39213 39214 39184 39256 39260
intro 39261
gen 39262
mp 39187 39211 39263
gen 39264
gen 39265
mp 75 39182 39266
intro 39267
= 221 37025
imp 65 39269
all 39270
= 39071 48
ind 65
= 39077 1
= 1 21228
refl 48
law 39276
subst 39275 48 0 21300 39277
subst 39274 0 48 39278 39082
mp 39272 39273 39279
= 37875 1
= 39109 1
+ 64 5
= 1 29980
spec 62 1 3567
spec 61 5 39285
refl 37025
law 39287
subst 39284 37025 39283 39286 39288
= 39109 42
refl 39107
law 39291
subst 39290 59 64 3567 39292
subst 39282 39283 37025 39289 39293
subst 39281 39107 37025 39294 39114
intro 39295
gen 39296
mp 39271 39280 39297
gen 39298
mp 67 39268 39299
intro 39300
* 6 193
+ 221 193
= 39302 39303
imp 61 39304
all 39305
+ 39071 0
= 37144 39307
ind 61
= 37148 1
+ 39077 0
= 1 39311
add0 39071
law 39313
refl 39307
law 39315
subst 39312 39307 39071 39314 39316
subst 22039 39071 39307 39317 39085
subst 39310 0 39307 39318 37152
mp 39308 39309 39319
* 168 6
= 39321 1
+ 753 168
= 39323 1
+ 60 6
+ 69 5
+ 39326 168
= 39327 1
+ 60 5
s 39329
+ 39326 17
s 39331
= 39332 1
+ 39107 1
s 39334
+ 39109 5
s 39336
= 39337 1
+ 39107 193
+ 39109 6
= 39340 38310
refl 39339
law 39342
subst 39341 39107 221 39117 39343
= 1 39340
addS 39107 1
law 39346
subst 39345 39339 39335 39347 39343
subst 39338 39339 39303 39344 39348
= 39332 193
+ 39326 1
+ 39122 5
= 39351 39352
+ 460 1
+ 39229 5
= 39354 39355
all 39356
spec 29 59 3567
spec 39357 1 39358
spec 39353 5 39359
refl 39330
law 39361
subst 39350 39329 39334 39360 39362
subst 39333 39335 39303 39349 39363
addS 60 5
law 39365
subst 39328 39330 39303 39364 39366
= 39323 38314
subst 39368 58 60 3567 37268
subst 39324 39325 39303 39367 39369
mulS 6 1
law 39371
subst 39322 37266 39303 39370 39372
intro 39373
gen 39374
mp 39306 39320 39375
gen 39376
mp 63 39301 39377
intro 39378
* 51 193
= 39380 193
imp 56 39381
all 39382
= 18080 0
ind 56
mp 39384 39385 18211
* 51 6
= 39387 1
+ 55 51
+ 734 51
= 39390 1
+ 55 0
s 39392
+ 734 0
s 39394
= 39395 1
s 55
= 735 193
refl 39397
law 39399
subst 39398 55 1 3567 39400
= 39395 193
add0 55
law 39403
refl 39393
law 39405
subst 39402 39392 55 39404 39406
subst 39396 39397 193 39401 39407
addS 55 0
law 39409
subst 39391 39393 193 39408 39410
mulS 51 1
law 39412
subst 39388 39389 193 39411 39413
intro 39414
gen 39415
mp 39383 39386 39416
mp 57 39379 39417
intro 39418
= 23882 1
+ 39071 1
+ 39077 5
= 39422 1
= 39422 13
refl 39421
law 39425
subst 39424 39071 0 39082 39426
subst 39423 2 1 13823 39427
mulS 1 0
law 39429
subst 39420 39421 1 39428 39430
gen 39431
mp 54 39419 39432
intro 39433
* 0 193
= 39435 0
imp 49 39436
all 39437
* 0 0
= 39439 0
ind 49
mul0 0
law 39442
mp 39440 39441 39443
* 0 6
= 39445 1
+ 48 0
+ 21228 0
= 39448 1
add0 48
law 39450
subst 39449 48 0 3567 39451
mulS 0 1
law 39453
subst 39446 39447 0 39452 39454
intro 39455
gen 39456
mp 39438 39444 39457
mp 50 39434 39458
intro 39459
= 113 25
imp 39461 22729
= 128 8
imp 39463 37808
all 39464
spec 40 17 3567
spec 39465 5 39466
spec 39462 1 39467
= 135 1
= 38366 1
spec 14 5 35496
subst 39470 13 8 39471 3567
subst 39469 42 8 39472 38402
mp 36 39468 39473
intro 39474
gen 39475
gen 39476
gen 39477
mp 47 39460 39478
intro 39479
+ 17 193
= 39481 38080
imp 39482 37
imp 38 39483
all 39484
= 23652 18228
imp 39486 104
ind 38
subst 39034 18228 1 35503 3567
subst 3709 23652 1 39489 38326
intro 39490
mp 39487 39488 39491
= 38361 9
inj 25 8
law 39494
+ 112 6
= 39496 1
subst 39497 38080 9 38098 3567
= 1 39496
addS 17 1
law 39500
refl 39481
law 39502
subst 39499 39481 38361 39501 39503
subst 38364 39481 9 39498 39504
mp 39493 39495 39505
mp 36 3567 39506
intro 39507
intro 39508
gen 39509
mp 39485 39492 39510
gen 39511
gen 39512
mp 41 39480 39513
intro 39514
+ 112 18
= 39516 1
+ 3906 5
= 39518 1
+ 17732 1
+ 17734 1
= 39521 33670
spec 32940 17 32941
spec 39522 1 39523
= 39518 13
refl 19
law 39526
subst 39525 18 17732 17766 39527
subst 39519 39520 31 39524 39528
= 1 39518
+ 3906 1
= 39531 33669
spec 25674 5 25675
spec 39532 1 39533
subst 39530 19 20 39534 39527
subst 39517 19 31 39529 39535
gen 39536
gen 39537
gen 39538
mp 35 39515 39539
intro 39540
+ 17 13
+ 135 17
= 1 39543
spec 25674 1 25675
spec 32939 5 39545
refl 26
law 39547
subst 39544 26 39542 39546 39548
= 39516 113
refl 20
law 39551
subst 39550 8 13 33216 39552
subst 39517 39542 26 39549 39553
subst 39519 20 26 39554 39534
gen 39555
gen 39556
gen 39557
mp 30 39541 39558
intro 39559
+ 18 193
+ 17 38080
= 39561 39562
imp 21 39563
all 39564
+ 8 0
+ 5 18228
= 39566 39567
ind 21
+ 18 0
= 39570 1
= 18 25
= 1 23652
refl 18228
law 39574
subst 39573 18228 1 35503 39575
subst 39572 1 18228 39576 23466
add0 8
law 39578
subst 39571 8 39567 39577 39579
mp 39568 39569 39580
+ 3906 6
= 39582 1
s 19
s 39518
= 39585 1
s 20
s 39516
= 39588 1
+ 17 9
+ 112 38093
= 39591 113
refl 39590
law 39593
subst 39592 9 38080 38101 39594
= 1 39591
addS 17 8
law 39597
subst 39596 39590 39587 39598 39594
subst 39589 39590 39562 39595 39599
= 39585 193
refl 39584
law 39602
subst 39601 19 20 3567 39603
subst 39586 39587 39562 39600 39604
addS 18 1
law 39606
subst 39583 39584 39562 39605 39607
intro 39608
gen 39609
mp 39565 39581 39610
gen 39611
gen 39612
mp 24 39560 39613
intro 39614
= 38080 35443
imp 14 39616
all 39617
= 18228 2
ind 14
subst 39032 1 2 14752 35503
mp 39619 39620 39621
s 13
= 1 35446
spec 11 1 3567
spec 10 5 39625
subst 39624 35443 39623 39626 35515
= 38093 193
refl 9
law 39629
subst 39628 8 13 3567 39630
subst 38094 39623 35443 39627 39631
subst 38322 9 35443 39632 38098
intro 39633
gen 39634
mp 39618 39622 39635
gen 39636
mp 16 39615 39637
intro 39638
+ 6 193
s 38080
= 39640 39641
imp 10 39642
all 39643
+ 193 0
= 39645 35500
ind 10
+ 6 0
= 39648 1
subst 38264 1 18228 39576 38286
add0 193
law 39651
subst 39649 193 35500 39650 39652
mp 39646 39647 39653
+ 168 6
= 39655 1
s 7
s 35449
= 39658 1
s 9
s 38093
= 39661 193
refl 39660
law 39663
subst 39662 9 38080 38101 39664
= 39658 193
refl 39657
law 39667
subst 39666 7 9 3567 39668
subst 39659 39660 39641 39665 39669
addS 6 1
law 39671
subst 39656 39657 39641 39670 39672
intro 39673
gen 39674
mp 39644 39654 39675
gen 39676
mp 12 39639 39677
intro 39678
+ 0 193
= 39680 193
imp 3 39681
all 39682
ind 3
mp 9264 39684 9748
+ 0 6
= 39686 1
s 2
s 14360
= 39689 193
refl 39688
law 39691
subst 39690 2 1 3567 39692
addS 0 1
law 39694
subst 39687 39688 193 39693 39695
intro 39696
gen 39697
mp 39683 39685 39698
mp 4 39679 39699"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 4 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ n2)) → False)) → False) → (((n6 + n7) = n2) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n1) + n11) = n6) → False)) → False) → (n9 = 0)) → ((((∀ n11 : Nat, (((n6 + n11) = n1) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n6 + n11) = n1) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n1) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n6) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n9) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n0) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = n0) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n8 + (n9 * n10))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 + (n9 * n10)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (n1 + n0)) + n4) = n2) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n2 + n4) = (n1 + n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n2 + n4) = (n1 + n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n1 + n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n1 + n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 + n4) = (Nat.succ n2)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n3) → False)) → False) → (((n7 + n8) = n2) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n0) + n12) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n0) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n0) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n0) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n10) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n1) + n12) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n8 + n12) = n1) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n8 + n12) = n1) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n1) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n1) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n1) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n9 + (n10 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n9 + (n10 * n11)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ n2)) → False)) → False) → (((n8 + n9) = n2) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n0) + n13) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = n0) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = n0) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n0) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n1) + n13) = n9) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n9 + n13) = n1) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n9 + n13) = n1) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n1) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n1) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n1) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n9) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n10 + (n11 * n12))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n10 + (n11 * n12)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ (Nat.succ n2))) → False)) → False) → (((n8 + n9) = (Nat.succ n2)) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n0) + n13) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = n0) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = n0) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n0) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n1) + n13) = n9) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n9 + n13) = n1) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n9 + n13) = n1) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n1) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n1) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n1) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n9) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n10 + (n11 * n12))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n10 + (n11 * n12)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ (Nat.succ n2))) → False)) → False) → (((n8 + n9) = (Nat.succ n2)) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ n0)) + n13) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = (Nat.succ n0)) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = (Nat.succ n0)) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n0)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n1) + n13) = n9) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n9 + n13) = n1) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n9 + n13) = n1) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n1) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n1) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n1) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n9) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n10 + (n11 * n12))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n10 + (n11 * n12)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n3 + n4))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (n0 + n1)) + n4) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n0 + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n0 + n4) = (n0 + n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (n0 + n1)) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = (n0 + n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ n2))) → (((n6 + n7) = n2) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → ((((∃ n11 : Nat, (((Nat.succ n1) + n11) = n6)) → (n9 = 0)) ∧ ((∃ n11 : Nat, ((n6 + n11) = n1)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n6 + n11) = n1) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n1)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n6)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n9) = n12))))))))))) → ((((∃ n11 : Nat, (((Nat.succ n0) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = n0)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = n0) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) → ((∃ n11 : Nat, (((Nat.succ (n8 + (n9 * n10))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 + (n9 * n10)))))))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → (((∃ n4 : Nat, (((Nat.succ (n1 + n0)) + n4) = n2)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n2 + n4) = (n1 + n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n2 + n4) = (n1 + n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n1 + n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n1 + n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = (Nat.succ n2))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n3)) → (((n7 + n8) = n2) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → ((((∃ n12 : Nat, (((Nat.succ n0) + n12) = n7)) → (n10 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n0)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n0) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n0)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n10) = n13))))))))))) → ((((∃ n12 : Nat, (((Nat.succ n1) + n12) = n8)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n8 + n12) = n1)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n8 + n12) = n1) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n1)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n1) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n1) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) → ((∃ n12 : Nat, (((Nat.succ (n9 + (n10 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n9 + (n10 * n11)))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ n2))) → (((n8 + n9) = n2) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → ((((∃ n13 : Nat, (((Nat.succ n0) + n13) = n8)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n0)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = n0) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n0)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) → ((((∃ n13 : Nat, (((Nat.succ n1) + n13) = n9)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n9 + n13) = n1)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n9 + n13) = n1) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n1)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n1) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n1) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n9)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) → ((∃ n13 : Nat, (((Nat.succ (n10 + (n11 * n12))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n10 + (n11 * n12)))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ (Nat.succ n2)))) → (((n8 + n9) = (Nat.succ n2)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → ((((∃ n13 : Nat, (((Nat.succ n0) + n13) = n8)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n0)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = n0) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n0)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) → ((((∃ n13 : Nat, (((Nat.succ n1) + n13) = n9)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n9 + n13) = n1)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n9 + n13) = n1) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n1)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n1) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n1) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n9)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) → ((∃ n13 : Nat, (((Nat.succ (n10 + (n11 * n12))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n10 + (n11 * n12)))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ (Nat.succ n2)))) → (((n8 + n9) = (Nat.succ n2)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → ((((∃ n13 : Nat, (((Nat.succ (Nat.succ n0)) + n13) = n8)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = (Nat.succ n0))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = (Nat.succ n0)) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n0))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) → ((((∃ n13 : Nat, (((Nat.succ n1) + n13) = n9)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n9 + n13) = n1)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n9 + n13) = n1) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n1)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n1) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n1) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n9)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) → ((∃ n13 : Nat, (((Nat.succ (n10 + (n11 * n12))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n10 + (n11 * n12)))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n7))) + n5)))))))) → (n5 = (n3 + n4))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (n0 + n1)) + n4) = n0)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (n0 + n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n4) = (n0 + n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ (n0 + n1)) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (n0 + n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = (n0 + n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3)))))))))))) :=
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
