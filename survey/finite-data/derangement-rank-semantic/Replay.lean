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
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
* 2 5
s 24
= 23 25
imp 26 9
all 27
imp 28 9
* 3 25
+ 30 0
= 13 31
imp 32 9
all 33
imp 34 9
imp 35 9
imp 29 36
imp 37 9
v n3
s 39
s 40
+ 41 3
v n7
= 42 43
imp 44 9
all 45
imp 46 9
s 13
+ 48 3
v n4
* 40 50
s 51
= 49 52
imp 53 9
all 54
imp 55 9
v n5
* 3 52
+ 58 13
= 57 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 56 64
imp 65 9
s 5
+ 67 3
* 41 50
s 69
= 68 70
imp 71 9
all 72
imp 73 9
* 3 70
+ 75 5
= 57 76
imp 77 9
all 78
imp 79 9
imp 80 9
imp 74 81
imp 82 9
+ 13 5
* 40 84
s 85
+ 86 3
s 41
* 88 50
s 89
= 87 90
imp 91 9
all 92
imp 93 9
* 3 90
+ 95 85
= 57 96
imp 97 9
all 98
imp 99 9
imp 100 9
imp 94 101
imp 102 9
imp 83 103
imp 66 104
imp 47 105
all 106
all 107
all 108
+ 40 3
s 50
* 111 5
s 112
= 110 113
imp 114 9
all 115
imp 116 9
* 3 113
+ 118 39
= 13 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 117 124
imp 125 9
imp 126 9
imp 109 127
imp 128 9
imp 129 9
imp 38 130
imp 131 9
imp 132 9
imp 22 133
imp 134 9
imp 135 9
all 136
imp 137 9
imp 138 9
all 139
imp 140 9
imp 141 9
all 142
imp 143 9
all 144
* 40 13
* 40 5
+ 146 147
s 148
+ 149 3
= 150 90
imp 151 9
all 152
imp 153 9
+ 95 148
= 57 155
imp 156 9
all 157
imp 158 9
imp 159 9
imp 154 160
imp 161 9
imp 83 162
imp 66 163
imp 47 164
all 165
all 166
all 167
imp 168 127
imp 169 9
imp 170 9
imp 38 171
imp 172 9
imp 173 9
imp 22 174
imp 175 9
imp 176 9
all 177
imp 178 9
imp 179 9
all 180
imp 181 9
imp 182 9
all 183
imp 184 9
all 185
v n8
= 42 187
imp 188 9
all 189
imp 190 9
imp 191 164
all 192
all 193
all 194
+ 111 3
s 57
* 197 5
s 198
= 196 199
imp 200 9
all 201
imp 202 9
* 3 199
+ 204 50
= 13 205
imp 206 9
all 207
imp 208 9
imp 209 9
imp 203 210
imp 211 9
imp 212 9
imp 195 213
imp 214 9
imp 215 9
imp 38 216
imp 217 9
imp 218 9
imp 22 219
imp 220 9
imp 221 9
all 222
imp 223 9
imp 224 9
all 225
imp 226 9
imp 191 105
all 228
all 229
all 230
= 110 199
imp 232 9
all 233
imp 234 9
+ 204 39
= 13 236
imp 237 9
all 238
imp 239 9
imp 240 9
imp 235 241
imp 242 9
imp 243 9
imp 231 244
imp 245 9
imp 246 9
imp 38 247
imp 248 9
imp 249 9
imp 22 250
imp 251 9
imp 252 9
all 253
imp 254 9
imp 255 9
all 256
imp 257 9
= 5 3
imp 258 259
imp 227 260
all 261
all 262
all 263
= 49 197
imp 265 9
all 266
imp 267 9
= 68 50
imp 269 9
all 270
imp 271 9
+ 50 39
* 273 13
+ 274 5
s 275
+ 276 3
* 197 50
* 197 39
+ 278 279
= 277 280
imp 281 9
all 282
imp 283 9
imp 272 284
imp 268 285
all 286
all 287
all 288
all 289
all 290
= 68 39
imp 292 9
all 293
imp 294 9
+ 50 5
+ 274 296
s 297
+ 298 3
= 299 280
imp 300 9
all 301
imp 302 9
imp 295 303
imp 268 304
all 305
all 306
all 307
all 308
all 309
* 111 39
* 111 13
+ 311 312
= 68 313
imp 314 9
all 315
imp 316 9
v n6
s 318
= 49 319
imp 320 9
all 321
imp 322 9
= 68 57
imp 324 9
all 325
imp 326 9
* 273 5
+ 328 3
= 13 329
imp 330 9
imp 327 331
imp 332 9
imp 333 9
imp 323 334
imp 335 9
imp 336 9
+ 50 3
+ 328 338
= 13 339
imp 340 9
imp 272 341
imp 342 9
imp 343 9
imp 323 344
imp 345 9
imp 337 346
imp 347 9
all 348
imp 349 9
imp 350 9
all 351
imp 352 9
imp 317 353
all 354
all 355
all 356
all 357
+ 318 57
= 110 359
imp 360 9
all 361
imp 362 9
= 68 359
imp 364 9
all 365
imp 366 9
+ 57 50
* 368 39
+ 369 13
* 368 5
+ 371 3
= 370 372
= 39 5
= 13 3
imp 375 9
imp 374 376
imp 377 9
imp 373 378
imp 367 379
imp 363 380
all 381
all 382
all 383
all 384
all 385
all 386
imp 387 9
imp 358 388
imp 389 9
imp 390 9
imp 310 391
imp 392 9
imp 393 9
imp 291 394
imp 395 9
imp 396 9
imp 264 397
imp 398 9
imp 399 9
imp 186 400
imp 401 9
imp 402 9
imp 145 403
imp 404 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
+ 51 1
* 216 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 0
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
s 249
+ 250 1
= 251 0
imp 252 89
all 253
imp 254 89
* 249 127
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n5
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 250 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 262 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
* 249 18
s 287
+ 288 1
s 250
* 290 127
s 291
= 289 292
imp 293 89
all 294
imp 295 89
* 1 292
+ 297 287
= 262 298
imp 299 89
all 300
imp 301 89
imp 302 89
imp 296 303
imp 304 89
imp 286 305
imp 271 306
imp 255 307
all 308
all 309
all 310
imp 232 89
imp 311 312
imp 313 89
imp 314 89
imp 248 315
imp 316 89
imp 317 89
imp 232 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
= 233 6
imp 327 89
all 328
imp 329 89
all 330
= 251 51
imp 332 89
all 333
imp 334 89
imp 335 307
all 336
all 337
all 338
imp 248 89
imp 339 340
imp 341 89
imp 342 89
imp 248 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
= 7 249
imp 355 89
all 356
imp 357 89
* 249 1
+ 359 5
= 360 17
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
* 168 112
s 373
= 7 374
imp 375 89
all 376
imp 377 89
* 374 1
+ 379 5
= 380 127
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
* 1 374
+ 388 5
= 127 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 378 394
imp 395 89
imp 387 396
all 397
all 398
all 399
all 400
imp 396 89
all 402
imp 403 89
all 404
all 405
all 406
= 233 17
imp 408 89
all 409
imp 410 89
= 233 5
imp 412 89
all 413
imp 414 89
= 233 69
imp 416 89
all 417
imp 418 89
imp 415 419
imp 411 420
all 421
all 422
* 112 1
= 424 17
imp 425 89
all 426
imp 427 89
= 424 69
imp 429 89
all 430
imp 431 89
imp 428 432
all 433
all 434
all 435
imp 173 108
all 437
all 438
= 25 69
imp 440 89
all 441
imp 442 89
imp 415 443
all 444
all 445
= 8 112
imp 447 89
all 448
imp 449 89
= 59 17
imp 451 89
all 452
imp 453 89
imp 450 454
imp 415 455
all 456
imp 121 89
imp 457 458
imp 459 89
imp 460 89
imp 415 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
imp 415 197
all 469
* 5 5
* 5 471
s 472
= 58 473
imp 474 89
all 475
imp 476 89
imp 415 477
all 478
* 112 17
* 480 59
* 148 70
= 481 482
all 483
all 484
all 485
all 486
= 233 127
imp 488 89
all 489
imp 490 89
= 8 127
imp 492 89
all 493
imp 494 89
= 59 262
imp 496 89
all 497
imp 498 89
imp 495 499
imp 415 500
all 501
= 25 112
imp 503 89
all 504
imp 505 89
= 7 17
imp 507 89
all 508
imp 509 89
* 168 262
s 511
* 512 5
* 249 262
s 514
* 515 1
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 521 89
all 522
imp 523 89
imp 510 524
imp 506 525
imp 502 526
imp 491 527
all 528
all 529
all 530
all 531
s 70
* 5 533
+ 534 1
* 17 535
s 536
s 69
* 538 533
= 537 539
all 540
all 541
all 542
= 59 112
imp 544 89
all 545
imp 546 89
imp 204 547
imp 415 548
all 549
= 7 112
imp 551 89
all 552
imp 553 89
* 6 127
s 555
* 556 1
* 257 17
s 558
= 557 559
imp 560 89
all 561
imp 562 89
imp 554 563
all 564
imp 565 89
all 566
imp 567 89
imp 550 568
imp 411 569
all 570
all 571
s 359
+ 480 5
* 573 574
+ 17 575
* 1 574
+ 577 17
* 578 249
+ 579 5
= 576 580
all 581
all 582
all 583
all 584
* 257 1
= 586 5
imp 587 89
all 588
imp 589 89
+ 262 5
= 591 264
imp 592 89
all 593
imp 594 89
imp 595 89
imp 261 596
imp 597 89
imp 590 598
imp 271 599
all 600
all 601
all 602
all 603
all 604
= 233 112
imp 606 89
all 607
imp 608 89
= 59 127
imp 610 89
all 611
imp 612 89
imp 450 613
imp 415 614
all 615
= 5 264
imp 617 89
all 618
imp 619 89
imp 620 89
imp 261 621
imp 622 89
= 169 262
imp 624 89
all 625
imp 626 89
v n6
* 168 628
s 629
= 7 630
imp 631 89
all 632
imp 633 89
v n7
* 1 630
+ 636 5
= 635 637
imp 638 89
all 639
imp 640 89
imp 641 89
imp 634 642
imp 643 89
= 112 637
imp 645 89
all 646
imp 647 89
imp 648 89
imp 634 649
imp 650 89
imp 644 651
imp 627 652
all 653
all 654
imp 655 89
imp 623 656
imp 657 89
imp 658 89
all 659
imp 660 89
imp 450 661
imp 616 662
imp 609 663
all 664
all 665
all 666
all 667
imp 396 495
all 669
all 670
all 671
all 672
imp 200 510
all 674
all 675
s 127
+ 677 1
s 262
= 678 679
imp 680 89
all 681
imp 682 89
* 677 5
+ 684 112
= 685 262
* 677 1
+ 687 17
= 688 262
imp 689 204
imp 686 690
imp 683 691
all 692
all 693
all 694
all 695
all 696
all 697
= 169 249
imp 699 89
all 700
imp 701 89
+ 359 17
= 703 127
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
= 360 127
imp 711 89
all 712
imp 713 89
imp 714 89
imp 358 715
imp 716 89
imp 717 104
imp 710 718
all 719
all 720
all 721
all 722
imp 396 387
all 724
all 725
all 726
all 727
= 7 257
imp 729 89
all 730
imp 731 89
+ 263 5
= 262 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 732 738
imp 739 89
imp 740 104
imp 271 741
all 742
all 743
all 744
all 745
all 746
= 128 5
imp 748 89
all 749
imp 750 89
* 168 127
s 752
= 7 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 5
= 112 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
imp 644 766
imp 627 767
all 768
all 769
imp 770 89
all 771
imp 772 89
imp 751 773
imp 457 774
imp 415 775
all 776
all 777
all 778
all 779
+ 249 1
s 684
= 781 782
imp 783 89
all 784
imp 785 89
* 1 782
+ 787 112
= 17 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 786 793
imp 794 89
= 169 628
imp 796 89
all 797
imp 798 89
* 168 635
s 800
= 7 801
imp 802 89
all 803
imp 804 89
v n8
* 1 801
+ 807 5
= 806 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 805 813
imp 814 89
imp 815 396
imp 799 816
all 817
all 818
imp 819 89
imp 795 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
all 828
all 829
all 830
all 831
* 168 806
s 833
= 7 834
imp 835 89
all 836
imp 837 89
v n9
* 1 834
+ 840 5
= 839 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 838 846
imp 847 89
imp 848 644
imp 627 849
all 850
all 851
= 169 112
imp 853 89
all 854
imp 855 89
= 262 759
imp 857 89
all 858
imp 859 89
imp 860 89
imp 757 861
imp 862 89
imp 863 644
imp 856 864
imp 852 865
all 866
all 867
all 868
all 869
all 870
all 871
all 872
s 635
= 251 874
imp 875 89
all 876
imp 877 89
imp 878 307
all 879
all 880
all 881
s 677
* 883 5
s 884
= 781 885
imp 886 89
all 887
imp 888 89
* 1 885
+ 890 112
= 17 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
imp 898 89
imp 882 899
imp 900 89
imp 901 89
imp 248 902
imp 903 89
imp 904 89
imp 232 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 251 806
imp 914 89
all 915
imp 916 89
imp 917 307
all 918
all 919
all 920
* 679 5
s 922
= 781 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 112
= 17 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 936 89
imp 921 937
imp 938 89
imp 939 89
imp 248 940
imp 941 89
imp 942 89
imp 232 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
s 806
s 952
= 251 953
imp 954 89
all 955
imp 956 89
imp 957 307
all 958
all 959
all 960
+ 112 127
* 679 962
s 963
+ 964 1
s 679
s 966
* 967 5
s 968
= 965 969
imp 970 89
all 971
imp 972 89
* 1 969
+ 974 963
= 17 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 973 980
imp 981 89
imp 982 89
imp 961 983
imp 984 89
imp 985 89
imp 248 986
imp 987 89
imp 988 89
imp 232 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
imp 951 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 913 1003
all 1004
all 1005
imp 913 89
all 1007
imp 1008 89
all 1009
= 251 635
imp 1011 89
all 1012
imp 1013 89
imp 1014 307
all 1015
all 1016
all 1017
imp 795 89
imp 1018 1019
imp 1020 89
imp 1021 89
imp 248 1022
imp 1023 89
imp 1024 89
imp 232 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
all 1036
* 249 17
* 249 5
+ 1038 1039
s 1040
+ 1041 1
= 1042 292
imp 1043 89
all 1044
imp 1045 89
+ 297 1040
= 262 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1046 1052
imp 1053 89
imp 286 1054
imp 271 1055
imp 1014 1056
all 1057
all 1058
all 1059
imp 1060 1019
imp 1061 89
imp 1062 89
imp 248 1063
imp 1064 89
imp 1065 89
imp 232 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1033 1074
all 1075
all 1076
imp 1074 89
all 1078
imp 1079 89
all 1080
= 781 219
imp 1082 89
all 1083
imp 1084 89
+ 224 112
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1085 1091
imp 1092 89
imp 1093 89
imp 311 1094
imp 1095 89
imp 1096 89
imp 248 1097
imp 1098 89
imp 1099 89
imp 232 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
= 1 51
imp 1108 1109
all 1110
= 781 235
imp 1112 89
all 1113
imp 1114 89
+ 240 112
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1115 1121
imp 1122 89
imp 1123 89
imp 339 1124
imp 1125 89
imp 1126 89
imp 248 1127
imp 1128 89
imp 1129 89
imp 232 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 191
all 1139
s 874
= 251 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 307
all 1146
all 1147
all 1148
s 883
* 1150 5
s 1151
= 781 1152
imp 1153 89
all 1154
imp 1155 89
* 1 1152
+ 1157 112
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
imp 1165 89
imp 1149 1166
imp 1167 89
imp 1168 89
imp 248 1169
imp 1170 89
imp 1171 89
imp 232 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 251 839
imp 1181 89
all 1182
imp 1183 89
imp 1184 307
all 1185
all 1186
all 1187
s 628
* 1189 5
s 1190
= 678 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 127
= 17 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
imp 1204 89
imp 1188 1205
imp 1206 89
imp 1207 89
imp 248 1208
imp 1209 89
imp 1210 89
imp 232 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
s 839
= 251 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 307
all 1225
all 1226
all 1227
s 1189
* 1229 5
s 1230
= 781 1231
imp 1232 89
all 1233
imp 1234 89
* 1 1231
+ 1236 112
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1235 1242
imp 1243 89
imp 1244 89
imp 1228 1245
imp 1246 89
imp 1247 89
imp 248 1248
imp 1249 89
imp 1250 89
imp 232 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
* 249 8
= 17 1260
imp 1261 89
imp 1259 1262
imp 1263 89
imp 1264 89
imp 1219 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1180 1273
all 1274
all 1275
= 678 923
imp 1277 89
all 1278
imp 1279 89
+ 928 127
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 921 1289
imp 1290 89
imp 1291 89
imp 248 1292
imp 1293 89
imp 1294 89
imp 232 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 951 104
imp 1303 1304
all 1305
all 1306
= 251 952
imp 1308 89
all 1309
imp 1310 89
imp 1311 307
all 1312
all 1313
all 1314
* 966 5
s 1316
= 678 1317
imp 1318 89
all 1319
imp 1320 89
* 1 1317
+ 1322 127
= 17 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
imp 1321 1328
imp 1329 89
imp 1330 89
imp 1315 1331
imp 1332 89
imp 1333 89
imp 248 1334
imp 1335 89
imp 1336 89
imp 232 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
= 781 1317
imp 1346 89
all 1347
imp 1348 89
+ 1322 112
= 17 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1349 1355
imp 1356 89
imp 1357 89
imp 1315 1358
imp 1359 89
imp 1360 89
imp 248 1361
imp 1362 89
imp 1363 89
imp 232 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 104
imp 1345 1373
all 1374
all 1375
imp 1376 89
imp 1307 1377
imp 1378 89
all 1379
all 1307
imp 1074 1033
all 1382
all 1383
imp 917 1056
all 1385
all 1386
all 1387
imp 1388 1289
imp 1389 89
imp 1390 89
imp 248 1391
imp 1392 89
imp 1393 89
imp 232 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 1304
all 1403
all 1404
all 1405
= 169 679
imp 1407 89
all 1408
imp 1409 89
+ 127 112
= 7 1411
imp 1412 89
all 1413
imp 1414 89
* 1411 17
+ 1416 5
s 1417
+ 1418 1
* 679 127
* 679 112
+ 1420 1421
= 1419 1422
imp 1423 89
all 1424
imp 1425 89
imp 1415 1426
imp 1410 1427
all 1428
all 1429
all 1430
all 1431
all 1432
= 7 127
imp 1434 89
all 1435
imp 1436 89
imp 1437 1426
imp 1410 1438
all 1439
all 1440
all 1441
all 1442
all 1443
+ 127 5
+ 1416 1445
s 1446
+ 1447 1
= 1448 1422
imp 1449 89
all 1450
imp 1451 89
imp 554 1452
imp 1410 1453
all 1454
all 1455
all 1456
all 1457
all 1458
+ 69 1
= 1460 112
imp 1461 89
imp 554 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 415 1470
all 1471
all 1472
imp 186 89
imp 1474 204
all 1475
all 1476
s 135
+ 1478 1
= 1479 18
imp 1480 89
all 1481
imp 1482 89
= 781 17
imp 1484 89
all 1485
imp 1486 89
imp 1483 1487
all 1488
all 1489
all 1490
* 677 112
* 677 17
+ 1492 1493
= 7 1494
imp 1495 89
all 1496
imp 1497 89
= 169 1189
imp 1499 89
all 1500
imp 1501 89
= 7 262
imp 1503 89
all 1504
imp 1505 89
* 1411 5
+ 1507 1
= 17 1508
imp 1509 89
imp 1506 1510
imp 1511 89
imp 1512 89
imp 1502 1513
imp 1514 89
imp 1515 89
+ 1507 128
= 17 1517
imp 1518 89
imp 1437 1519
imp 1520 89
imp 1521 89
imp 1502 1522
imp 1523 89
imp 1516 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1498 1531
all 1532
all 1533
all 1534
all 1535
= 781 262
imp 1537 89
all 1538
imp 1539 89
* 127 112
+ 1541 17
= 1542 262
imp 1543 89
imp 1540 1544
imp 1545 89
* 127 5
+ 1547 1
= 1548 262
imp 1549 89
imp 1506 1550
imp 1551 89
= 112 5
= 17 1
imp 1554 89
imp 1553 1555
imp 1556 89
imp 1552 1557
imp 1546 1558
all 1559
all 1560
all 1561
all 1562
all 1563
all 1564
+ 628 262
= 781 1566
imp 1567 89
all 1568
imp 1569 89
= 7 1566
imp 1571 89
all 1572
imp 1573 89
+ 262 127
* 1575 112
+ 1576 17
* 1575 5
+ 1578 1
= 1577 1579
imp 1580 1557
imp 1574 1581
imp 1570 1582
all 1583
all 1584
all 1585
all 1586
all 1587
all 1588
imp 1589 89
imp 1536 1590
imp 1591 89
imp 1592 89
imp 1459 1593
imp 1594 89
imp 1595 89
imp 1444 1596
imp 1597 89
imp 1598 89
imp 1406 1599
imp 1600 89
imp 1601 89
imp 1081 1602
imp 1603 89
hyp
mp 1037 1605 1605
mp 1081 1605 1605
mp 1406 1605 1605
mp 1444 1605 1605
mp 1459 1605 1605
mp 1536 1605 1605
mp 1589 1611 1605
intro 1612
mp 1592 1610 1613
intro 1614
mp 1595 1609 1615
intro 1616
mp 1598 1608 1617
intro 1618
mp 1601 1607 1619
intro 1620
mp 1604 1606 1621
intro 1622
intro 1623
= 1579 1577
imp 1625 89
imp 1574 1626
imp 1627 89
= 1577 1577
imp 1629 89
imp 1570 1630
imp 1631 89
+ 635 628
= 678 1633
imp 1634 89
all 1635
imp 1636 89
* 1566 127
+ 1638 112
= 1639 1639
imp 1640 89
imp 1637 1641
imp 1642 89
= 7 1633
imp 1644 89
all 1645
imp 1646 89
* 1566 17
+ 1648 1
= 1649 1639
imp 1650 89
imp 1647 1651
imp 1652 89
= 127 17
= 112 1
imp 1655 89
imp 1654 1656
imp 1657 89
imp 1653 1658
imp 1643 1659
+ 679 1
+ 806 635
= 1661 1662
imp 1663 89
all 1664
imp 1665 89
* 1633 262
+ 1667 127
= 1668 1668
imp 1669 89
imp 1666 1670
imp 1671 89
= 7 1662
imp 1673 89
all 1674
imp 1675 89
* 1633 5
+ 1677 1
= 1678 1668
imp 1679 89
imp 1676 1680
imp 1681 89
= 262 5
= 127 1
imp 1684 89
imp 1683 1685
imp 1686 89
imp 1682 1687
imp 1672 1688
all 1689
+ 839 806
= 781 1691
imp 1692 89
all 1693
imp 1694 89
* 1662 628
+ 1696 17
+ 1696 262
= 1697 1698
imp 1699 89
imp 1695 1700
imp 1701 89
= 7 1691
imp 1703 89
all 1704
imp 1705 89
* 1662 5
+ 1707 1
= 1708 1698
imp 1709 89
imp 1706 1710
imp 1711 89
= 628 5
imp 1713 1555
imp 1714 89
imp 1712 1715
imp 1702 1716
all 1717
all 1718
v n10
+ 1720 839
= 781 1721
imp 1722 89
all 1723
imp 1724 89
* 1691 112
+ 1726 17
* 1691 635
+ 1728 628
= 1727 1729
imp 1730 89
imp 1725 1731
imp 1732 89
= 7 1721
imp 1734 89
all 1735
imp 1736 89
* 1691 5
+ 1738 1
= 1739 1729
imp 1740 89
imp 1737 1741
imp 1742 89
imp 1743 1557
imp 1733 1744
all 1745
all 1746
all 1747
* 1721 806
+ 1749 635
= 1542 1750
imp 1751 89
imp 1540 1752
imp 1753 89
= 1548 1750
imp 1755 89
imp 1506 1756
imp 1757 89
imp 1758 1557
imp 1754 1759
all 1760
all 1761
all 1762
all 1763
spec 1564 1577 1605
spec 1764 1575 1765
spec 1748 112 1766
spec 1719 17 1767
spec 1690 5 1768
spec 1660 1 1769
mp 1570 1605 1605
refl 1577
law 1772
mp 1629 1771 1773
intro 1774
mp 1632 1770 1775
mp 1574 1605 1605
= 1 1639
subst 1778 1577 1579 1605 1773
mp 1625 1777 1779
intro 1780
mp 1628 1776 1781
intro 1782
intro 1783
intro 1784
gen 1785
gen 1786
gen 1787
gen 1788
gen 1789
gen 1790
mp 1589 1624 1791
intro 1792
= 262 193
imp 1794 89
all 1795
= 233 262
imp 1797 89
all 1798
imp 1799 89
spec 469 127 1605
= 233 249
imp 1802 89
all 1803
imp 1804 89
= 233 677
imp 1806 89
all 1807
imp 1808 89
= 678 5
imp 1810 89
all 1811
imp 1812 89
imp 1813 415
imp 1809 1814
imp 108 415
imp 411 1816
all 1817
spec 125 51 1605
spec 1818 168 1819
spec 1815 127 1820
= 2 112
imp 1822 89
all 1823
imp 1824 89
imp 97 330
spec 175 0 1605
spec 1826 17 1827
spec 97 17 1605
mp 1825 1828 1829
mp 1805 1821 1830
mp 1540 1605 1605
intro 1832
intro 1833
mp 1545 1605 1834
intro 1835
dne 1836
mp 1540 1831 1837
mp 1800 1801 1838
imp 1553 89
imp 1654 1840
imp 1841 89
= 678 6
imp 1843 89
all 1844
imp 1845 89
* 193 127
+ 1847 112
= 1848 628
imp 1849 89
imp 1846 1850
imp 1851 89
* 193 17
+ 1853 5
= 1854 628
imp 1855 89
imp 173 1856
imp 1857 89
= 113 262
imp 1859 89
all 1860
imp 1861 89
+ 262 1
= 1863 112
imp 1864 89
all 1865
imp 1866 89
+ 628 1
= 1868 5
imp 1869 89
all 1870
imp 1871 89
= 8 628
imp 1873 89
all 1874
imp 1875 89
= 262 1
imp 1876 1877
imp 1872 1878
spec 214 127 1605
spec 1879 17 1880
= 781 168
imp 1882 89
all 1883
imp 1884 89
* 6 112
+ 1886 17
= 1887 635
+ 58 127
= 1889 635
imp 1890 495
imp 1888 1891
imp 1885 1892
= 678 249
imp 1894 89
all 1895
imp 1896 89
* 168 5
+ 1898 112
= 1899 806
* 168 1
+ 1901 262
= 1902 806
imp 1903 204
imp 1900 1904
imp 1897 1905
all 1906
= 1661 677
imp 1908 89
all 1909
imp 1910 89
+ 1039 127
= 1912 839
= 703 839
imp 1914 204
imp 1913 1915
imp 1911 1916
all 1917
all 1918
= 685 1720
= 688 1720
imp 1921 204
imp 1920 1922
imp 683 1923
all 1924
all 1925
all 1926
v n11
= 685 1928
= 688 1928
imp 1930 204
imp 1929 1931
imp 683 1932
all 1933
all 1934
all 1935
all 1936
spec 697 628 1605
spec 1937 1 1938
spec 1927 5 1939
spec 1919 112 1940
spec 1907 17 1941
spec 1893 127 1942
mp 173 1943 1605
mp 1855 1944 1605
mp 1849 1945 1605
mp 1867 1881 1946
= 1661 168
imp 1948 89
all 1949
imp 1950 89
* 6 262
+ 1952 127
= 1953 635
+ 58 17
= 1955 635
imp 1956 1876
imp 1954 1957
imp 1951 1958
+ 1189 1
= 1960 249
imp 1961 89
all 1962
imp 1963 89
+ 1898 262
= 1965 806
+ 1901 112
= 1967 806
imp 1968 204
imp 1966 1969
imp 1964 1970
all 1971
+ 874 1
= 1973 677
imp 1974 89
all 1975
imp 1976 89
+ 1039 628
= 1978 839
imp 1979 1915
imp 1977 1980
all 1981
all 1982
spec 1927 112 1939
spec 1983 5 1984
spec 1972 127 1985
spec 1959 17 1986
mp 1846 1987 1605
mp 1849 1988 1605
mp 1855 1989 1605
mp 1862 1947 1990
mp 1654 1605 1991
+ 1847 5
= 1848 1993
+ 1 127
= 1995 42
imp 1996 1654
+ 1 262
= 1998 13
imp 1999 1683
all 2000
spec 46 112 1605
spec 2001 5 2002
spec 1997 1847 2003
= 1953 1
= 635 1
= 1887 1955
= 1 262
refl 127
law 2009
subst 2008 127 17 1991 2010
refl 1854
law 2012
subst 2007 17 127 2011 2013
= 1 1887
subst 2015 1854 628 1605 2013
subst 2006 1854 1993 2014 2016
subst 2005 628 1993 2017 1605
mp 1994 2004 2018
mp 1553 1992 2019
intro 2020
intro 2021
mp 1855 1605 1605
intro 2023
intro 2024
mp 1857 1605 2025
intro 2026
dne 2027
mp 1855 2022 2028
intro 2029
mp 173 1605 1605
intro 2031
intro 2032
mp 1857 1605 2033
intro 2034
dne 2035
mp 173 2030 2036
intro 2037
= 781 5
imp 2039 89
all 2040
imp 2041 89
* 1 112
+ 2043 17
= 2044 635
imp 2045 89
imp 2042 2046
imp 2047 89
subst 2048 262 193 1605 1605
mp 1858 2038 2049
intro 2050
mp 1849 1605 1605
intro 2052
intro 2053
mp 1851 1605 2054
intro 2055
dne 2056
mp 1849 2051 2057
intro 2058
mp 1846 1605 1605
intro 2060
intro 2061
mp 1851 1605 2062
intro 2063
dne 2064
mp 1846 2059 2065
intro 2066
= 1661 5
imp 2068 89
all 2069
imp 2070 89
* 1 262
+ 2072 127
= 2073 635
imp 2074 89
imp 2071 2075
imp 2076 89
subst 2077 262 193 1605 1605
mp 1852 2067 2078
mp 1842 1605 2079
intro 2080
gen 2081
mp 1796 1839 2082
intro 2083
dne 2084
intro 2085
intro 2086
gen 2087
gen 2088
gen 2089
gen 2090
gen 2091
gen 2092
mp 1565 1793 2093
intro 2094
= 7 1575
imp 2096 89
all 2097
imp 2098 89
= 1508 17
imp 2100 89
imp 2099 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
+ 112 17
= 233 2109
imp 2110 89
all 2111
imp 2112 89
spec 1472 1 1605
spec 1471 18 2114
+ 2109 1
= 2116 0
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
+ 1411 1
= 2122 5
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2127 1415
spec 675 18 1605
spec 2128 0 2129
= 18 0
spec 181 1 1605
= 7 0
imp 2133 89
all 2134
imp 2135 89
= 169 0
imp 2137 89
all 2138
imp 2139 89
imp 97 186
imp 2140 2141
imp 108 2042
imp 1487 2143
all 2144
spec 125 193 1605
spec 2145 0 2146
spec 2142 1 2147
= 1494 1
* 18 249
* 1 677
= 2151 0
= 1 2109
refl 18
law 2154
subst 2153 18 0 1605 2155
* 0 677
= 2157 1
+ 51 112
* 0 2159
spec 49 2159 1605
= 2157 48
= 677 1
+ 112 51
= 128 1995
spec 15 112 1605
spec 2165 51 2166
+ 127 51
= 1 2168
= 2168 1
+ 112 0
s 2171
+ 127 0
s 2173
= 2174 193
add0 112
law 2176
refl 2172
law 2178
subst 2175 2171 112 2177 2179
addS 112 0
law 2181
subst 2170 2172 249 2180 2182
refl 2164
law 2184
subst 2169 2164 249 2183 2185
subst 2163 2164 2159 2167 2186
* 0 249
refl 2188
law 2189
subst 2162 249 2159 2187 2190
subst 2158 2160 0 2161 2191
subst 2152 0 18 2156 2192
* 5 112
* 17 112
+ 17 2195
+ 2194 2196
+ 5 2197
* 2109 677
= 1 2199
= 2199 1
+ 5 17
* 2202 2159
+ 17 112
+ 51 127
* 2204 2205
= 2206 1
+ 5 2194
+ 2208 2196
* 17 127
+ 17 2210
+ 2211 1
+ 2210 1
+ 17 2213
= 2212 2214
+ 112 8
= 159 2216
all 2217
spec 23 5 1605
spec 2218 2194 2219
spec 2215 2196 2220
* 5 2159
* 17 2159
+ 2222 2223
* 17 2205
* 112 2205
+ 2225 2226
= 2227 1
+ 2208 2223
+ 2211 2226
= 2230 2212
= 2226 1
* 17 51
+ 2233 2195
* 112 51
* 112 127
+ 2235 2236
+ 1 2236
= 2237 2238
spec 53 17 1605
refl 2234
law 2241
subst 2239 2233 17 2240 2242
* 112 233
+ 2235 424
= 2244 2245
* 127 8
* 127 1
+ 1547 2248
= 2247 2249
all 2250
spec 74 17 1605
spec 2251 51 2252
spec 2246 112 2253
subst 2232 2234 2196 2243 2254
refl 2229
law 2256
subst 2231 2223 2196 2255 2257
+ 1 2226
= 2227 2259
= 2225 1
* 5 51
+ 2262 2194
+ 2233 2210
+ 1 2210
= 2264 2265
spec 53 5 1605
refl 2263
law 2268
subst 2266 2262 5 2267 2269
* 17 233
+ 2233 70
= 2271 2272
* 112 8
+ 148 424
= 2274 2275
all 2276
spec 74 5 1605
spec 2277 51 2278
spec 2273 112 2279
subst 2261 2263 2208 2270 2280
refl 2224
law 2282
subst 2260 2222 2208 2281 2283
subst 2228 2229 2209 2258 2284
* 2204 1
+ 70 424
= 2286 2287
* 135 1
+ 424 59
= 2289 2290
all 2291
spec 80 5 1605
spec 2292 17 2293
spec 2288 2159 2294
subst 2207 2224 2209 2285 2295
subst 2207 2209 2198 2221 2296
* 2202 249
* 2204 677
= 2299 2286
refl 2298
law 2301
subst 2300 249 2159 2187 2302
= 2199 2151
+ 1 112
= 113 2305
spec 15 17 1605
spec 2306 5 2307
refl 2150
law 2309
subst 2304 18 2202 2308 2310
subst 2201 2298 2203 2303 2311
subst 2201 2203 2198 2297 2312
subst 2200 2150 2198 2313 2310
+ 2196 2208
+ 112 2236
+ 2316 2211
= 2317 1
+ 2194 2195
+ 5 2319
+ 17 2320
+ 2210 2236
+ 17 2322
+ 112 2323
= 2324 1
+ 17 2319
+ 5 2326
+ 112 2322
+ 17 2328
= 2329 25
+ 112 2213
+ 2210 113
= 2331 2332
+ 127 8
+ 5 128
= 2334 2335
all 2336
spec 34 17 1605
spec 2337 2194 2338
spec 2333 2195 2339
refl 2327
law 2341
subst 2330 2326 2197 2340 2342
+ 112 25
+ 17 113
= 2344 2345
spec 2337 5 2338
spec 2346 2319 2347
subst 2325 2327 2198 2343 2348
+ 2195 2208
+ 17 2350
+ 2236 2211
+ 112 2352
= 2353 113
= 2352 1
+ 2195 2194
+ 5 2356
+ 2236 2210
+ 17 2358
= 2359 25
+ 2236 1
= 2361 2238
spec 15 2195 1605
spec 2362 2194 2363
refl 2357
law 2365
subst 2360 2356 2319 2364 2366
+ 2236 25
+ 17 2361
= 2368 2369
* 127 262
+ 2371 8
+ 2371 1
+ 5 2373
= 2372 2374
all 2375
spec 34 2195 1605
spec 2376 5 2377
spec 2370 2194 2378
subst 2355 2357 2320 2367 2379
refl 2351
law 2381
subst 2354 2350 2320 2380 2382
+ 2316 1
+ 112 2361
= 2384 2385
+ 1445 1
= 2387 2334
all 2388
spec 23 17 1605
spec 2389 2195 2390
spec 2386 2208 2391
subst 2318 2351 2321 2383 2392
subst 2318 2321 2198 2349 2393
+ 2196 1039
+ 2316 1493
= 2396 2384
= 1493 1
* 2159 5
* 2205 17
= 2400 1
+ 218 148
* 51 17
+ 2403 146
= 2404 1
+ 5 148
+ 17 146
= 2407 25
* 1 127
= 2248 2409
spec 66 112 1605
spec 2410 5 2411
refl 2406
law 2413
subst 2408 148 2194 2412 2414
+ 1 146
= 2404 2416
spec 56 5 1605
refl 2402
law 2419
subst 2417 218 5 2418 2420
subst 2405 2406 2208 2415 2421
* 2205 1
+ 55 2248
= 2423 2424
+ 51 5
* 2426 1
+ 55 59
= 2427 2428
all 2429
spec 80 51 1605
spec 2430 112 2431
spec 2425 5 2432
subst 2401 2402 2208 2422 2433
* 1 17
= 1493 2435
refl 1039
law 2437
subst 2436 249 2159 2187 2438
subst 2398 2399 2208 2434 2439
refl 2395
law 2441
subst 2397 1039 2208 2440 2442
+ 1 1493
= 1494 2444
= 1492 1
* 2159 17
* 2205 112
= 2448 1
+ 2403 480
* 51 112
+ 2451 1541
= 2452 1
+ 17 480
+ 112 1541
= 2455 113
spec 2410 17 2411
refl 2454
law 2458
subst 2456 480 2195 2457 2459
+ 1 1541
= 2452 2461
spec 56 17 1605
refl 2450
law 2464
subst 2462 2403 17 2463 2465
subst 2453 2454 2196 2460 2466
spec 2425 17 2432
subst 2449 2450 2196 2467 2468
= 1492 2043
refl 1038
law 2471
subst 2470 249 2159 2187 2472
subst 2446 2447 2196 2469 2473
refl 1040
law 2475
subst 2445 1038 2196 2474 2476
subst 2149 2395 2315 2443 2477
subst 2149 2315 2198 2394 2478
subst 2149 2198 2150 2314 2479
subst 2149 2150 0 2193 2480
subst 186 1040 0 2481 1605
mp 2136 2148 2482
spec 97 1 1605
mp 97 2483 2484
mp 180 2132 2485
intro 2486
dne 2487
intro 2488
= 2 2109
imp 2490 89
all 2491
imp 2492 89
= 8 1411
imp 2494 89
all 2495
imp 2496 89
= 2109 1
imp 2497 2498
imp 2126 2499
spec 214 18 1605
spec 2500 0 2501
mp 2120 2502 1605
spec 97 18 1605
mp 2493 2503 2504
mp 2131 2489 2505
intro 2506
mp 2121 2130 2507
mp 2113 2115 2508
= 169 874
imp 2510 89
all 2511
imp 2512 89
= 7 628
imp 2514 89
all 2515
imp 2516 89
= 112 1579
imp 2518 89
imp 2517 2519
imp 2520 89
imp 2521 89
imp 2513 2522
imp 2523 89
imp 2524 89
+ 1578 1863
= 112 2526
imp 2527 89
imp 1506 2528
imp 2529 89
imp 2530 89
imp 2513 2531
imp 2532 89
imp 2525 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
= 169 952
imp 2541 89
all 2542
imp 2543 89
= 7 635
imp 2545 89
all 2546
imp 2547 89
* 1566 5
+ 2549 1
= 127 2550
imp 2551 89
imp 2548 2552
imp 2553 89
imp 2554 89
imp 2544 2555
imp 2556 89
imp 2557 89
+ 2549 1868
= 127 2559
imp 2560 89
imp 2517 2561
imp 2562 89
imp 2563 89
imp 2544 2564
imp 2565 89
imp 2558 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 1506 89
= 1863 5
imp 2575 89
all 2576
spec 1476 1 1605
spec 1475 127 2578
mp 2574 2579 1605
= 169 1220
imp 2581 89
all 2582
imp 2583 89
= 7 806
imp 2585 89
all 2586
imp 2587 89
= 262 1678
imp 2589 89
imp 2588 2590
imp 2591 89
imp 2592 89
imp 2584 2593
imp 2594 89
imp 2595 89
+ 635 1
+ 1677 2597
= 262 2598
imp 2599 89
imp 2548 2600
imp 2601 89
imp 2602 89
imp 2584 2603
imp 2604 89
imp 2596 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
= 678 952
imp 2613 89
all 2614
imp 2615 89
* 1566 112
+ 2617 1
= 127 2618
imp 2619 89
imp 2548 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
imp 2625 89
+ 2617 1868
= 127 2627
imp 2628 89
imp 2517 2629
imp 2630 89
imp 2631 89
imp 2616 2632
imp 2633 89
imp 2626 2634
imp 2635 89
all 2636
imp 2637 89
spec 2610 17 1605
= 781 874
imp 2640 89
all 2641
imp 2642 89
* 1575 17
+ 2644 1
= 112 2645
imp 2646 89
imp 2517 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
imp 2652 89
+ 2644 1863
= 112 2654
imp 2655 89
imp 1506 2656
imp 2657 89
imp 2658 89
imp 2643 2659
imp 2660 89
imp 2653 2661
spec 2636 1 1605
= 1973 112
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
+ 952 1
= 2669 5
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
= 7 952
imp 2675 89
all 2676
imp 2677 89
imp 2674 2678
spec 675 1189 1605
spec 2679 17 2680
= 678 127
imp 2682 89
all 2683
imp 2684 89
spec 181 112 1605
* 874 628
* 874 262
+ 2687 2688
+ 2689 1
= 2690 127
imp 2691 89
all 2692
imp 2693 89
= 678 2689
imp 2695 89
all 2696
imp 2697 89
* 952 635
* 952 628
+ 2699 2700
= 1661 2701
imp 2702 89
all 2703
imp 2704 89
+ 2701 1
= 2706 5
imp 2707 89
all 2708
imp 2709 89
imp 2710 2071
imp 2705 2711
= 1960 17
imp 2713 89
all 2714
imp 2715 89
= 1960 5
imp 2717 89
all 2718
imp 2719 89
imp 108 2720
imp 2716 2721
all 2722
* 1189 262
* 1189 127
+ 2724 2725
spec 125 249 1605
spec 2723 2726 2727
spec 2712 112 2728
mp 2698 2729 1605
= 2618 127
imp 2731 89
all 2732
imp 2733 89
= 2690 2617
imp 2735 89
all 2736
imp 2737 89
* 1633 127
= 2706 2739
imp 2740 89
all 2741
imp 2742 89
+ 2739 1
= 2744 5
imp 2745 89
all 2746
imp 2747 89
imp 2748 2710
imp 2743 2749
* 1220 806
* 1220 635
+ 2751 2752
+ 2753 1
= 2754 17
imp 2755 89
all 2756
imp 2757 89
= 2754 5
imp 2759 89
all 2760
imp 2761 89
imp 108 2762
imp 2758 2763
all 2764
spec 125 2726 1605
spec 2765 2644 2766
spec 2750 112 2767
= 8 2739
imp 2769 89
all 2770
imp 2771 89
* 1575 1189
* 1566 874
= 2774 1
* 127 628
* 262 628
+ 262 2777
+ 2776 2778
+ 127 2779
= 1 2689
= 2689 1
+ 127 2776
+ 2778 2783
* 628 635
+ 628 2785
* 262 635
+ 262 2787
+ 2786 2788
= 2789 1
+ 2776 2777
+ 127 2791
+ 262 2792
+ 2787 2785
+ 262 2794
+ 628 2795
= 2796 1
+ 262 2791
+ 127 2798
+ 628 2794
+ 262 2800
= 2801 1863
+ 2787 1
+ 628 2803
+ 2787 1868
= 2804 2805
+ 635 8
+ 5 2597
= 2807 2808
all 2809
spec 34 262 1605
spec 2810 2776 2811
spec 2806 2777 2812
refl 2799
law 2814
subst 2802 2798 2779 2813 2815
+ 628 1863
+ 262 1868
= 2817 2818
spec 2810 127 2811
spec 2819 2791 2820
subst 2797 2799 2780 2816 2821
+ 2777 2783
+ 262 2823
+ 2785 2788
+ 628 2825
= 2826 1868
= 2825 1
+ 2777 2776
+ 127 2829
+ 2785 2787
+ 262 2831
= 2832 1863
+ 2785 1
+ 1 2785
= 2834 2835
spec 15 2777 1605
spec 2836 2776 2837
refl 2830
law 2839
subst 2833 2829 2791 2838 2840
+ 2785 1863
+ 262 2834
= 2842 2843
* 635 806
+ 2845 8
+ 2845 1
+ 5 2847
= 2846 2848
all 2849
spec 34 2777 1605
spec 2850 127 2851
spec 2844 2776 2852
subst 2828 2830 2792 2841 2853
refl 2824
law 2855
subst 2827 2823 2792 2854 2856
+ 2786 1
+ 628 2834
= 2858 2859
+ 635 5
+ 2861 1
= 2862 2807
all 2863
spec 23 262 1605
spec 2864 2777 2865
spec 2860 2783 2866
subst 2790 2824 2793 2857 2867
subst 2790 2793 2780 2822 2868
+ 2778 2725
+ 2786 2688
= 2871 2858
= 2688 1
+ 51 628
* 2874 127
+ 51 635
* 2876 262
= 2877 1
* 51 127
* 628 127
+ 2879 2880
* 51 262
* 635 262
+ 2882 2883
= 2884 1
+ 127 2880
+ 262 2883
= 2887 1863
* 635 1
* 1 635
= 2889 2890
spec 66 628 1605
spec 2891 127 2892
refl 2886
law 2894
subst 2888 2880 2776 2893 2895
+ 1 2883
= 2884 2897
spec 56 127 1605
refl 2881
law 2900
subst 2898 2879 127 2899 2901
subst 2885 2886 2783 2896 2902
* 2876 1
+ 55 2889
= 2904 2905
spec 2430 628 2431
spec 2906 127 2907
subst 2878 2881 2783 2903 2908
= 2688 2072
= 874 1
+ 628 51
+ 1 635
= 2597 2913
spec 15 628 1605
spec 2914 51 2915
+ 635 51
= 1 2917
= 2917 1
+ 628 0
s 2920
+ 635 0
s 2922
= 2923 193
add0 628
law 2925
refl 2921
law 2927
subst 2924 2920 628 2926 2928
addS 628 0
law 2930
subst 2919 2921 1189 2929 2931
refl 2912
law 2933
subst 2918 2912 1189 2932 2934
subst 2911 2912 2874 2916 2935
refl 2725
law 2937
subst 2910 1189 2874 2936 2938
subst 2873 2875 2783 2909 2939
refl 2870
law 2941
subst 2872 2725 2783 2940 2942
+ 1 2688
= 2689 2944
= 2687 1
* 2874 262
* 2876 628
= 2948 1
* 628 262
+ 2882 2950
* 51 628
* 635 628
+ 2952 2953
= 2954 1
+ 262 2950
+ 628 2953
= 2957 1868
spec 2891 262 2892
refl 2956
law 2960
subst 2958 2950 2777 2959 2961
+ 1 2953
= 2954 2963
spec 56 262 1605
refl 2951
law 2966
subst 2964 2882 262 2965 2967
subst 2955 2956 2778 2962 2968
spec 2906 262 2907
subst 2949 2951 2778 2969 2970
* 1 628
= 2687 2972
refl 2724
law 2974
subst 2973 1189 2874 2936 2975
subst 2946 2947 2778 2971 2976
refl 2726
law 2978
subst 2945 2724 2778 2977 2979
subst 2782 2870 2784 2943 2980
subst 2782 2784 2780 2869 2981
subst 2781 2726 2780 2982 2979
+ 127 262
* 2984 2874
+ 262 628
* 2986 2876
= 2987 1
+ 2783 2778
+ 2788 1
+ 262 2803
= 2990 2991
+ 628 5
+ 2993 1
+ 628 8
= 2994 2995
all 2996
spec 23 127 1605
spec 2997 2776 2998
spec 2992 2778 2999
* 127 2874
* 262 2874
+ 3001 3002
* 262 2876
* 628 2876
+ 3004 3005
= 3006 1
+ 2783 3002
+ 2788 3005
= 3009 2990
= 3005 1
* 262 51
+ 3012 2777
* 628 51
+ 3014 2785
= 3015 2835
spec 53 262 1605
refl 3013
law 3018
subst 3016 3012 262 3017 3019
* 628 233
* 628 1
+ 3014 3022
= 3021 3023
* 635 8
* 635 5
+ 3026 2889
= 3025 3027
all 3028
spec 74 262 1605
spec 3029 51 3030
spec 3024 628 3031
subst 3011 3013 2778 3020 3032
refl 3008
law 3034
subst 3010 3002 2778 3033 3035
+ 1 3005
= 3006 3037
= 3004 1
* 127 51
+ 3040 2776
+ 3012 2787
+ 1 2787
= 3042 3043
spec 53 127 1605
refl 3041
law 3046
subst 3044 3040 127 3045 3047
* 262 233
* 262 1
+ 3012 3050
= 3049 3051
* 628 8
* 628 5
+ 3054 3022
= 3053 3055
all 3056
spec 74 127 1605
spec 3057 51 3058
spec 3052 628 3059
subst 3039 3041 2783 3048 3060
refl 3003
law 3062
subst 3038 3001 2783 3061 3063
subst 3007 3008 2989 3036 3064
* 2986 1
+ 3050 3022
= 3066 3067
* 2993 1
+ 3022 59
= 3069 3070
all 3071
spec 80 127 1605
spec 3072 262 3073
spec 3068 2874 3074
subst 2988 3003 2989 3065 3075
subst 2988 2989 2780 3000 3076
* 2984 1189
* 2986 874
= 3079 3066
refl 3078
law 3081
subst 3080 1189 2874 2936 3082
* 1 874
= 2774 3084
+ 1 628
= 1868 3086
spec 15 262 1605
spec 3087 127 3088
refl 2773
law 3090
subst 3085 1575 2984 3089 3091
subst 2775 3078 2985 3083 3092
subst 2775 2985 2780 3077 3093
subst 2775 2780 2726 2983 3094
+ 1566 1
= 3096 1566
imp 3097 89
all 3098
imp 3099 89
+ 1633 1
= 3101 1633
imp 3102 89
all 3103
imp 3104 89
* 1633 952
+ 3106 1
= 3107 1677
imp 3108 89
all 3109
imp 3110 89
imp 2673 3111
imp 3105 3112
+ 1662 1
= 3114 1662
imp 3115 89
all 3116
imp 3117 89
* 1662 17
+ 3119 1
= 3120 1707
imp 3121 89
all 3122
imp 3123 89
imp 108 3124
imp 3118 3125
all 3126
+ 1691 1
= 3128 112
imp 3129 89
all 3130
imp 3131 89
* 1691 17
+ 3133 1
= 3134 148
imp 3135 89
all 3136
imp 3137 89
imp 108 3138
imp 3132 3139
all 3140
all 3141
spec 157 1575 1605
spec 3142 1575 3143
spec 3127 1189 3144
spec 3113 17 3145
spec 92 1575 1605
mp 3100 3146 3147
mp 2667 3148 1605
subst 2772 2773 2726 3095 3149
mp 2738 2768 3150
+ 2644 5
= 3152 112
spec 2732 5 1605
mp 3153 3154 1605
intro 3155
mp 2734 3151 3156
mp 2694 2730 3157
mp 2685 2686 3158
intro 3159
mp 2668 2681 3160
mp 2643 1605 3161
+ 5 628
s 3163
+ 3164 1
= 3165 2986
imp 3166 89
all 3167
imp 3168 89
s 18
+ 3170 1
= 3171 2993
imp 3172 89
all 3173
imp 3174 89
imp 3175 799
spec 1490 1 1605
spec 1489 127 3177
spec 3176 262 3178
= 169 2986
imp 3180 89
all 3181
imp 3182 89
= 3165 168
imp 3184 89
all 3185
imp 3186 89
+ 17 635
s 3188
+ 3189 1
= 3190 249
imp 3191 89
all 3192
imp 3193 89
= 3190 5
imp 3195 89
all 3196
imp 3197 89
imp 2042 3198
imp 3194 3199
+ 112 806
s 3201
+ 3202 1
= 3203 17
imp 3204 89
all 3205
imp 3206 89
= 3203 5
imp 3208 89
all 3209
imp 3210 89
imp 108 3211
imp 3207 3212
all 3213
s 1998
spec 125 3215 1605
spec 3214 6 3216
spec 3200 2984 3217
= 3215 6
= 3164 1
imp 3220 3198
spec 110 3215 1605
spec 3221 6 3222
s 1863
s 2993
= 3225 193
refl 3224
law 3227
subst 3226 1863 5 1605 3228
+ 51 1998
= 1 3225
= 3225 1
+ 1998 51
+ 3163 51
= 3234 1
+ 51 262
+ 1 3236
+ 5 233
+ 51 8
= 3238 3239
spec 34 1 1605
spec 33 51 3241
spec 3240 262 3242
+ 262 51
+ 1 3244
+ 5 2912
= 3246 8
spec 3087 51 3088
refl 3245
law 3249
subst 3247 3244 3236 3248 3250
+ 3163 1
+ 5 1868
= 3252 3253
spec 23 1 1605
spec 22 262 3255
spec 3254 51 3256
subst 3235 3245 3237 3251 3257
subst 3235 3237 3230 3243 3258
= 1 3234
+ 1998 0
s 3261
+ 3163 0
s 3263
= 3264 193
add0 1998
law 3266
refl 3262
law 3268
subst 3265 3261 1998 3267 3269
addS 1998 0
law 3271
subst 3235 3262 3215 3270 3272
refl 3233
law 3274
subst 3260 3233 3215 3273 3275
spec 3087 1 3088
subst 3226 1863 1998 3277 3228
subst 3232 3215 3233 3276 3278
subst 3232 3233 3230 3259 3279
subst 3231 3224 3230 3280 3228
subst 3220 3233 3230 3259 3276
subst 3220 3230 3224 3281 3282
subst 3220 3224 6 3229 3283
mp 3219 3223 3284
mp 3187 3218 3285
= 3096 2986
imp 3287 89
all 3288
imp 3289 89
= 169 1566
imp 3291 89
all 3292
imp 3293 89
= 781 1633
imp 3295 89
all 3296
imp 3297 89
= 3101 5
imp 3299 89
all 3300
imp 3301 89
imp 3302 2042
imp 3298 3303
= 678 17
imp 3305 89
all 3306
imp 3307 89
imp 108 1813
imp 3308 3309
all 3310
spec 125 6 1605
spec 3311 1575 3312
spec 3304 2984 3313
mp 3294 3314 1605
= 1575 2984
= 1566 1
imp 3317 3302
spec 110 1575 1605
spec 3318 2984 3319
mp 3316 3320 3089
mp 3290 3315 3321
mp 3183 3286 3322
mp 3169 3179 3323
mp 1506 1605 3324
+ 2617 2993
= 2618 3326
= 1 17
= 1 2993
refl 1863
law 3330
subst 3329 1863 5 1605 3331
refl 5
law 3333
subst 3328 5 1863 3332 3334
refl 2654
law 3336
subst 3327 1863 5 3335 3337
+ 2617 17
= 1 3339
refl 3152
law 3341
subst 3340 3152 112 1605 3342
subst 1684 3152 2654 3338 3343
mp 2655 3325 3344
intro 3345
mp 2658 3162 3346
intro 3347
intro 3348
mp 2662 2663 3349
intro 3350
mp 2638 2639 3351
intro 3352
mp 2612 1605 3353
intro 3354
gen 3355
mp 2577 2580 3356
intro 3357
dne 3358
mp 2573 1605 3359
intro 3360
imp 2662 89
all 3362
imp 3363 89
spec 2571 5 1605
spec 3362 1 1605
imp 2716 89
= 1973 5
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
= 7 874
imp 3373 89
all 3374
imp 3375 89
imp 3372 3376
spec 675 679 1605
spec 3377 5 3378
= 781 112
imp 3380 89
all 3381
imp 3382 89
spec 181 17 1605
+ 2726 1
= 3385 112
imp 3386 89
all 3387
imp 3388 89
= 781 2726
imp 3390 89
all 3391
imp 3392 89
= 2690 5
imp 3394 89
all 3395
imp 3396 89
imp 3397 1813
imp 2698 3398
= 1661 17
imp 3400 89
all 3401
imp 3402 89
imp 108 2071
imp 3403 3404
all 3405
spec 125 168 1605
spec 3406 1422 3407
spec 3399 17 3408
mp 3393 3409 1605
= 2645 112
imp 3411 89
all 3412
imp 3413 89
= 3385 2644
imp 3415 89
all 3416
imp 3417 89
= 2618 5
imp 3419 89
all 3420
imp 3421 89
imp 3422 3397
imp 2738 3423
= 2706 17
imp 3425 89
all 3426
imp 3427 89
imp 108 2710
imp 3428 3429
all 3430
spec 125 1422 1605
spec 3431 1507 3432
spec 3424 17 3433
= 8 2617
imp 3435 89
all 3436
imp 3437 89
* 1411 679
= 2773 1
* 112 262
+ 127 2371
+ 3441 3442
+ 112 3443
= 1 2726
= 2726 1
+ 112 3441
+ 3442 3447
= 2784 1
+ 3441 2371
+ 112 3450
+ 127 3451
= 2793 1
+ 127 3450
+ 112 3454
= 2799 128
+ 2776 1
+ 262 3457
+ 2776 1863
= 3458 3459
= 2995 3253
all 3461
spec 34 127 1605
spec 3462 3441 3463
spec 3460 2371 3464
refl 3455
law 3466
subst 3456 3454 3443 3465 3467
+ 262 128
+ 127 1863
= 3469 3470
spec 3462 112 3463
spec 3471 3450 3472
subst 3453 3455 3444 3468 3473
+ 2371 3447
+ 127 3475
= 2824 1863
= 2823 1
+ 2371 3441
+ 112 3479
= 2830 128
+ 2777 1
+ 1 2777
= 3482 3483
spec 15 2371 1605
spec 3484 3441 3485
refl 3480
law 3487
subst 3481 3479 3450 3486 3488
+ 2777 128
+ 127 3482
= 3490 3491
+ 2785 8
+ 5 2834
= 3493 3494
all 3495
spec 34 2371 1605
spec 3496 112 3497
spec 3492 3441 3498
subst 3478 3480 3451 3489 3499
refl 3476
law 3501
subst 3477 3475 3451 3500 3502
+ 2778 1
+ 262 3482
= 3504 3505
spec 2997 2371 2998
spec 3506 3447 3507
subst 3449 3476 3452 3503 3508
subst 3449 3452 3444 3474 3509
+ 3442 1421
= 2870 3504
= 2725 1
* 3236 112
= 2875 1
* 262 112
+ 2451 3516
= 2881 1
+ 112 3516
= 2886 128
= 3022 2972
spec 66 262 1605
spec 3521 112 3522
refl 3519
law 3524
subst 3520 3516 3441 3523 3525
+ 1 2880
= 2881 3527
spec 56 112 1605
refl 3517
law 3530
subst 3528 2451 112 3529 3531
subst 3518 3519 3447 3526 3532
* 2874 1
+ 55 3022
= 3534 3535
spec 2430 262 2431
spec 3536 112 3537
subst 3515 3517 3447 3533 3538
= 2725 2409
= 1189 1
= 1 2912
= 2912 1
+ 262 0
s 3544
= 2921 193
add0 262
law 3547
refl 3545
law 3549
subst 3546 3544 262 3548 3550
addS 262 0
law 3552
subst 3543 3545 679 3551 3553
refl 3244
law 3555
subst 3542 3244 679 3554 3556
subst 3541 3244 3236 3248 3557
refl 1421
law 3559
subst 3540 679 3236 3558 3560
subst 3513 3514 3447 3539 3561
refl 3511
law 3563
subst 3512 1421 3447 3562 3564
+ 1 2725
= 2726 3566
= 2724 1
* 3236 127
= 2947 1
* 262 127
+ 2879 3571
= 2951 1
+ 127 3571
= 2956 1863
spec 3521 127 3522
refl 3574
law 3577
subst 3575 3571 2371 3576 3578
+ 1 2950
= 2951 3580
refl 3572
law 3582
subst 3581 2879 127 2899 3583
subst 3573 3574 3442 3579 3584
spec 3536 127 3537
subst 3570 3572 3442 3585 3586
= 2724 2072
refl 1420
law 3589
subst 3588 679 3236 3558 3590
subst 3568 3569 3442 3587 3591
refl 1422
law 3593
subst 3567 1420 3442 3592 3594
subst 3446 3511 3448 3565 3595
subst 3446 3448 3444 3510 3596
subst 3445 1422 3444 3597 3594
* 962 3236
= 2985 1
+ 3447 3442
+ 2783 1
+ 127 3457
= 3602 3603
+ 591 1
+ 262 8
= 3605 3606
all 3607
spec 23 112 1605
spec 3608 3441 3609
spec 3604 3442 3610
* 112 3236
* 127 3236
+ 3612 3613
= 3003 1
+ 3447 3613
= 3008 3602
= 3002 1
+ 3040 2371
= 3013 3483
refl 3619
law 3621
subst 3620 3040 127 3045 3622
spec 3052 262 3059
subst 3618 3619 3442 3623 3624
refl 3616
law 3626
subst 3617 3613 3442 3625 3627
+ 1 3002
= 3003 3629
= 3001 1
+ 2235 3441
+ 1 2776
= 3041 3633
spec 53 112 1605
refl 3632
law 3636
subst 3634 2235 112 3635 3637
* 127 233
+ 3040 2248
= 3639 3640
* 262 8
* 262 5
+ 3643 3050
= 3642 3644
all 3645
spec 74 112 1605
spec 3646 51 3647
spec 3641 262 3648
subst 3631 3632 3447 3638 3649
refl 3614
law 3651
subst 3630 3612 3447 3650 3652
subst 3615 3616 3601 3628 3653
* 2984 1
+ 2248 3050
= 3655 3656
* 591 1
+ 3050 59
= 3658 3659
all 3660
spec 80 112 1605
spec 3661 127 3662
spec 3657 3236 3663
subst 3600 3614 3601 3654 3664
subst 3600 3601 3444 3611 3665
* 962 679
= 3078 3655
refl 3667
law 3669
subst 3668 679 3236 3558 3670
* 1 1189
= 2773 3672
= 1863 1998
spec 15 127 1605
spec 3674 112 3675
refl 3439
law 3677
subst 3673 1411 962 3676 3678
subst 3440 3667 3599 3671 3679
subst 3440 3599 3444 3666 3680
subst 3440 3444 1422 3598 3681
+ 1575 1
= 3683 1575
imp 3684 89
all 3685
imp 3686 89
+ 2774 1
= 3688 2549
imp 3689 89
all 3690
imp 3691 89
imp 3371 3692
imp 3100 3693
* 1633 17
+ 3695 1
= 3696 1677
imp 3697 89
all 3698
imp 3699 89
imp 108 3700
imp 3105 3701
all 3702
= 3114 112
imp 3704 89
all 3705
imp 3706 89
= 3120 148
imp 3708 89
all 3709
imp 3710 89
imp 108 3711
imp 3707 3712
all 3713
all 3714
spec 157 1411 1605
spec 3715 1411 3716
spec 3703 679 3717
spec 3694 5 3718
spec 92 1411 1605
mp 3687 3719 3720
mp 2716 3721 1605
subst 3438 3439 1422 3682 3722
mp 3418 3434 3723
spec 3412 1 1605
mp 2100 3725 1605
intro 3726
mp 3414 3724 3727
mp 3389 3410 3728
mp 3383 3384 3729
intro 3730
mp 3367 3379 3731
mp 1502 1605 3732
mp 1506 1605 1605
= 1 3152
refl 1508
law 3736
subst 3735 1508 17 1605 3737
mp 1509 3734 3738
intro 3739
mp 1512 3733 3740
intro 3741
mp 1515 1605 3742
intro 3743
dne 3744
intro 3745
mp 1525 3366 3746
intro 3747
mp 3364 3365 3748
intro 3749
mp 2573 1605 3750
intro 3751
mp 2574 3361 3752
intro 3753
dne 3754
intro 3755
mp 2100 1605 1605
intro 3757
intro 3758
mp 2102 1605 3759
intro 3760
dne 3761
mp 2100 3756 3762
intro 3763
mp 2099 1605 1605
intro 3765
intro 3766
mp 2102 1605 3767
intro 3768
dne 3769
mp 2099 3764 3770
intro 3771
mp 2103 3772 1605
mp 2573 1605 3773
intro 3774
gen 3775
mp 2105 1605 3776
intro 3777
dne 3778
mp 2540 1605 3779
intro 3780
gen 3781
mp 2108 2509 3782
intro 3783
dne 3784
intro 3785
gen 3786
gen 3787
gen 3788
gen 3789
mp 1536 2095 3790
intro 3791
+ 249 5
+ 3793 1
= 3794 18
imp 3795 89
all 3796
imp 3797 89
+ 677 5
+ 3799 1
= 3800 135
imp 3801 89
all 3802
imp 3803 89
= 678 112
imp 3805 89
all 3806
imp 3807 89
imp 3804 3808
+ 679 5
+ 3810 1
= 3811 18
imp 3812 89
all 3813
imp 3814 89
imp 3815 3403
all 3816
spec 166 168 1605
spec 3817 5 3818
spec 3809 1 3819
= 3794 1478
imp 3821 89
all 3822
imp 3823 89
+ 677 17
+ 3825 1
s 133
= 3826 3827
imp 3828 89
all 3829
imp 3830 89
+ 3827 1
= 3832 5
imp 3833 89
all 3834
imp 3835 89
= 3826 5
imp 3837 89
all 3838
imp 3839 89
imp 3836 3840
imp 3831 3841
+ 679 112
+ 3843 1
= 3844 17
imp 3845 89
all 3846
imp 3847 89
= 3844 5
imp 3849 89
all 3850
imp 3851 89
imp 108 3852
imp 3848 3853
all 3854
s 25
spec 125 169 1605
spec 3855 3856 3857
spec 3842 8 3858
= 169 3856
= 3793 1
imp 3861 3840
spec 110 169 1605
spec 3862 3856 3863
s 113
= 781 3865
spec 11 17 1605
spec 3866 1 3867
mp 3860 3864 3868
mp 3824 3859 3869
mp 1483 3870 1605
mp 3798 3820 3871
intro 3872
gen 3873
gen 3874
gen 3875
mp 1491 3792 3876
intro 3877
imp 204 89
spec 675 1 1605
spec 674 5 3880
mp 3879 3881 1605
mp 186 1605 3882
intro 3883
dne 3884
intro 3885
gen 3886
gen 3887
mp 1477 3878 3888
intro 3889
spec 469 1 1605
mp 415 3891 1605
+ 148 1
= 3893 127
imp 3894 89
imp 1437 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
= 1460 262
imp 3904 89
imp 554 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
subst 3328 5 193 1605 3334
= 7 168
imp 3915 89
all 3916
imp 3917 89
+ 1901 5
= 3919 127
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3918 3924
imp 3925 89
imp 3926 89
all 3927
spec 371 1 1605
spec 370 17 3929
= 7 677
imp 3931 89
all 3932
imp 3933 89
+ 1039 1
= 3935 262
imp 3936 89
imp 3934 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
= 7 679
imp 3946 89
all 3947
imp 3948 89
+ 684 1
= 3950 628
imp 3951 89
imp 3949 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
spec 3958 1 1605
imp 702 3921
imp 3962 89
spec 3940 5 1605
mp 702 1605 1605
mp 3920 3965 1605
intro 3966
mp 3963 3964 3967
intro 3968
mp 3942 3961 3969
intro 3970
mp 3960 1605 3971
intro 3972
gen 3973
mp 3922 1605 3974
intro 3975
dne 3976
intro 3977
mp 3923 1605 1605
intro 3979
intro 3980
mp 3925 1605 3981
intro 3982
dne 3983
mp 3923 3978 3984
intro 3985
mp 3918 1605 1605
intro 3987
intro 3988
mp 3925 1605 3989
intro 3990
dne 3991
mp 3918 3986 3992
intro 3993
mp 3926 3994 1605
mp 3945 1605 3995
intro 3996
gen 3997
mp 3928 3930 3998
intro 3999
dne 4000
subst 3913 193 5 3914 4001
mp 3903 1605 4002
intro 4003
gen 4004
mp 196 3892 4005
intro 4006
dne 4007
intro 4008
gen 4009
gen 4010
mp 1473 3890 4011
intro 4012
s 1445
+ 4014 1
= 4015 1411
imp 4016 89
all 4017
imp 4018 89
= 781 1189
imp 4020 89
all 4021
imp 4022 89
+ 1576 5
s 4024
+ 4025 1
= 4026 2726
imp 4027 89
all 4028
imp 4029 89
imp 2099 4030
imp 4023 4031
+ 1648 5
s 4033
+ 4034 1
= 4035 2689
imp 4036 89
all 4037
imp 4038 89
imp 1574 4039
imp 2513 4040
all 4041
+ 635 112
= 7 4043
imp 4044 89
all 4045
imp 4046 89
* 4043 17
+ 4048 5
s 4049
+ 4050 1
* 952 112
+ 2699 4052
= 4051 4053
imp 4054 89
all 4055
imp 4056 89
imp 4047 4057
imp 2544 4058
all 4059
all 4060
* 1220 127
* 1220 112
+ 4062 4063
= 1419 4064
imp 4065 89
all 4066
imp 4067 89
imp 1415 4068
imp 2584 4069
all 4070
all 4071
all 4072
spec 1432 127 1605
spec 4073 112 4074
spec 4061 17 4075
spec 4042 5 4076
spec 4032 113 4077
mp 1410 4078 1605
+ 6 127
+ 4080 1
= 4081 1411
imp 4082 89
all 4083
imp 4084 89
= 4015 4080
imp 4086 89
all 4087
imp 4088 89
+ 262 17
s 4090
+ 4091 1
+ 168 262
= 4092 4093
imp 4094 89
all 4095
imp 4096 89
+ 4093 1
= 4098 5
imp 4099 89
all 4100
imp 4101 89
= 4092 5
imp 4103 89
all 4104
imp 4105 89
imp 4102 4106
imp 4097 4107
+ 628 112
s 4109
+ 4110 1
= 4111 17
imp 4112 89
all 4113
imp 4114 89
= 4111 5
imp 4116 89
all 4117
imp 4118 89
imp 108 4119
imp 4115 4120
all 4121
+ 193 112
spec 125 3865 1605
spec 4122 4123 4124
spec 4108 2109 4125
= 3865 4123
= 4014 1
imp 4128 4106
spec 110 3865 1605
spec 4129 4123 4130
+ 51 2305
= 1 4080
= 4080 1
+ 233 112
+ 2426 1
= 4136 3239
all 4137
spec 23 51 1605
spec 4138 1 4139
spec 4137 112 4140
= 4080 1995
= 6 1
+ 1 51
spec 15 1 1605
spec 14 51 4145
+ 5 51
= 1 4147
= 4147 1
+ 1 0
s 4150
+ 5 0
s 4152
= 4153 193
add0 1
law 4155
refl 4151
law 4157
subst 4154 4150 1 4156 4158
addS 1 0
law 4160
subst 4149 4151 193 4159 4161
refl 4144
law 4163
subst 4148 4144 193 4162 4164
subst 4143 4144 233 4146 4165
refl 4123
law 4167
subst 4142 193 233 4166 4168
subst 4134 4135 4132 4141 4169
subst 4133 4123 4132 4170 4168
+ 2305 51
+ 5 127
+ 4173 51
= 4174 1
+ 1 2159
spec 3240 112 3242
+ 1 2164
+ 5 2168
= 4179 8
refl 4178
law 4181
subst 4180 2164 2159 2167 4182
+ 4173 1
= 4184 2335
spec 22 112 3255
spec 4185 51 4186
subst 4175 4178 4176 4183 4187
subst 4175 4176 4132 4177 4188
s 2305
= 1 4174
+ 2305 0
s 4192
+ 4173 0
s 4194
= 4195 193
add0 2305
law 4197
refl 4193
law 4199
subst 4196 4192 2305 4198 4200
addS 2305 0
law 4202
subst 4175 4193 4190 4201 4203
refl 4172
law 4205
subst 4191 4172 4190 4204 4206
= 4014 193
spec 2165 1 2166
refl 3865
law 4210
subst 4208 113 2305 4209 4211
subst 4128 4190 4172 4207 4212
subst 4128 4172 4132 4189 4213
subst 4128 4132 4123 4171 4214
mp 4127 4131 4215
mp 4089 4126 4216
+ 962 1
= 4218 1411
imp 4219 89
all 4220
imp 4221 89
= 4081 962
imp 4223 89
all 4224
imp 4225 89
= 4098 2984
imp 4227 89
all 4228
imp 4229 89
+ 2984 1
= 4231 5
imp 4232 89
all 4233
imp 4234 89
imp 4235 4102
imp 4230 4236
+ 249 628
+ 4238 1
= 4239 17
imp 4240 89
all 4241
imp 4242 89
= 4239 5
imp 4244 89
all 4245
imp 4246 89
imp 108 4247
imp 4243 4248
all 4249
spec 125 4123 1605
spec 4250 2204 4251
spec 4237 2109 4252
= 128 127
imp 4254 89
all 4255
imp 4256 89
= 169 127
imp 4258 89
all 4259
imp 4260 89
imp 2577 89
= 4098 1445
imp 4263 89
all 4264
imp 4265 89
imp 4262 4266
imp 4261 4267
+ 249 17
+ 4269 1
= 4270 591
imp 4271 89
all 4272
imp 4273 89
imp 108 4274
imp 1540 4275
all 4276
= 3826 135
imp 4278 89
all 4279
imp 4280 89
imp 108 4281
imp 3808 4282
all 4283
all 4284
spec 144 193 1605
spec 4285 17 4286
spec 4277 112 4287
spec 4268 112 4288
mp 554 4289 1605
spec 92 112 1605
mp 4257 4290 4291
mp 4226 4253 4292
= 2204 2109
= 962 1
imp 4295 4235
spec 110 2204 1605
spec 4296 2109 4297
= 1 1411
spec 2165 17 2166
refl 2109
law 4301
subst 4299 2109 2204 4300 4302
mp 4294 4298 4303
mp 4222 4293 4304
mp 4085 4217 4305
mp 4019 4079 4306
intro 4307
intro 4308
gen 4309
gen 4310
gen 4311
gen 4312
gen 4313
mp 1459 4013 4314
intro 4315
spec 4032 1 4077
mp 1410 4317 1605
= 128 1411
imp 4319 89
all 4320
imp 4321 89
imp 4262 186
imp 627 4323
spec 2145 112 2146
spec 4324 2109 4325
mp 1437 4326 1605
= 2109 2109
spec 4320 17 1605
mp 4328 4329 4302
intro 4330
mp 4322 4327 4331
mp 1415 4318 4332
intro 4333
intro 4334
gen 4335
gen 4336
gen 4337
gen 4338
gen 4339
mp 1444 4316 4340
intro 4341
* 1411 168
+ 4343 1
= 4344 1422
imp 4345 89
all 4346
imp 4347 89
= 1419 4343
imp 4349 89
all 4350
imp 4351 89
s 1577
+ 4353 1
* 1575 249
= 4354 4355
imp 4356 89
all 4357
imp 4358 89
+ 4355 1
= 4360 5
imp 4361 89
all 4362
imp 4363 89
= 4354 5
imp 4365 89
all 4366
imp 4367 89
imp 4364 4368
imp 4359 4369
s 1639
+ 4371 1
= 4372 17
imp 4373 89
all 4374
imp 4375 89
= 4372 5
imp 4377 89
all 4378
imp 4379 89
imp 108 4380
imp 4376 4381
all 4382
* 2109 6
* 2109 5
+ 4385 1
s 4386
spec 125 4387 1605
spec 4383 4384 4388
spec 4370 1494 4389
+ 6 1416
+ 4391 1
= 4392 4343
imp 4393 89
all 4394
imp 4395 89
= 1419 4391
imp 4397 89
all 4398
imp 4399 89
+ 168 1576
= 4354 4401
imp 4402 89
all 4403
imp 4404 89
+ 4401 1
= 4406 5
imp 4407 89
all 4408
imp 4409 89
imp 4410 4368
imp 4405 4411
+ 193 4385
spec 4383 4413 4388
spec 4412 4384 4414
= 4387 4413
= 1418 1
imp 4417 4368
spec 110 4387 1605
spec 4418 4413 4419
* 5 17
+ 4421 2194
+ 1 4422
+ 51 4423
= 1 4391
= 4391 1
+ 233 4422
spec 4137 4422 4140
+ 233 4385
+ 2426 1416
= 4430 4136
= 1416 1
* 2204 5
* 962 17
= 4434 1
+ 69 148
+ 480 146
= 4437 1
+ 4421 148
+ 2195 146
+ 2195 1
= 4440 4441
refl 4439
law 4443
subst 4442 148 2194 2412 4444
= 4437 2416
= 424 2043
spec 66 17 1605
spec 4447 5 4448
refl 4436
law 4450
subst 4446 69 4421 4449 4451
subst 4438 4439 4422 4445 4452
* 962 1
+ 424 2248
= 4454 4455
* 1445 1
+ 2248 59
= 4457 4458
all 4459
spec 80 17 1605
spec 4460 112 4461
spec 4456 5 4462
subst 4435 4436 4422 4453 4463
= 1416 2435
refl 4385
law 4466
subst 4465 2109 2204 4300 4467
subst 4432 4433 4422 4464 4468
refl 4429
law 4470
subst 4431 4385 4422 4469 4471
+ 1 1416
= 4391 4473
refl 4413
law 4475
subst 4474 193 233 4166 4476
subst 4426 4429 4427 4472 4477
subst 4426 4427 4424 4428 4478
subst 4425 4413 4424 4479 4476
+ 4423 51
+ 2195 2210
+ 5 4482
+ 4483 51
= 4484 1
+ 51 4422
+ 1 4486
spec 3240 4422 3242
+ 4422 51
+ 1 4489
+ 4482 51
+ 5 4491
= 4492 8
= 4491 1
+ 51 2194
+ 4421 4495
+ 2195 233
+ 51 4441
= 4497 4498
+ 2236 8
+ 5 2361
= 4500 4501
all 4502
spec 34 4421 1605
spec 4503 51 4504
spec 4499 2194 4505
+ 2194 51
+ 4421 4507
+ 2210 51
+ 2195 4509
= 4510 4441
= 2213 2265
spec 15 2194 1605
spec 4512 51 4513
refl 4508
law 4515
subst 4511 4507 4495 4514 4516
+ 4482 1
+ 2195 2213
= 4518 4519
+ 2236 5
+ 4521 1
= 4522 4500
all 4523
spec 23 4421 1605
spec 4524 2194 4525
spec 4520 51 4526
subst 4494 4508 4496 4517 4527
subst 4494 4496 4486 4506 4528
refl 4490
law 4530
subst 4493 4489 4486 4529 4531
+ 4483 1
+ 5 4518
= 4533 4534
spec 22 4422 3255
spec 4535 51 4536
subst 4485 4490 4487 4532 4537
subst 4485 4487 4424 4488 4538
s 4423
= 1 4484
+ 4423 0
s 4542
+ 4483 0
s 4544
= 4545 193
add0 4423
law 4547
refl 4543
law 4549
subst 4546 4542 4423 4548 4550
addS 4423 0
law 4552
subst 4485 4543 4540 4551 4553
refl 4481
law 4555
subst 4541 4481 4540 4554 4556
= 1418 193
= 1417 1
+ 4422 1
+ 4482 5
= 4561 1
+ 1 2194
+ 4421 4563
+ 2195 8
+ 5 4441
= 4565 4566
spec 4503 1 4504
spec 4567 2194 4568
+ 2194 1
+ 4421 4570
+ 2210 5
+ 2195 4572
= 4573 4441
spec 4512 1 4513
refl 4571
law 4576
subst 4574 4570 4563 4575 4577
spec 4520 1 4526
subst 4562 4571 4564 4578 4579
subst 4562 4564 4423 4569 4580
= 1417 13
refl 4386
law 4583
subst 4582 4385 4422 4469 4584
subst 4559 4560 4423 4581 4585
refl 4387
law 4587
subst 4558 4386 4423 4586 4588
subst 4417 4540 4481 4557 4589
subst 4417 4481 4424 4539 4590
subst 4417 4424 4413 4480 4591
mp 4416 4420 4592
mp 4400 4415 4593
+ 1411 1416
+ 4595 1
= 4596 4343
imp 4597 89
all 4598
imp 4599 89
= 4392 4595
imp 4601 89
all 4602
imp 4603 89
+ 1575 1576
= 4406 4605
imp 4606 89
all 4607
imp 4608 89
+ 4605 1
= 4610 5
imp 4611 89
all 4612
imp 4613 89
imp 4614 4410
imp 4609 4615
+ 249 1638
+ 4617 1
= 4618 17
imp 4619 89
all 4620
imp 4621 89
= 4618 5
imp 4623 89
all 4624
imp 4625 89
imp 108 4626
imp 4622 4627
all 4628
+ 2109 4385
spec 125 4413 1605
spec 4629 4630 4631
spec 4616 4384 4632
+ 1416 1
= 4634 1416
imp 4635 89
all 4636
imp 4637 89
= 169 1575
imp 4639 89
all 4640
imp 4641 89
+ 1576 1
= 4643 5
imp 4644 89
all 4645
imp 4646 89
+ 1575 5
= 4406 4648
imp 4649 89
all 4650
imp 4651 89
imp 4647 4652
imp 4642 4653
+ 1566 5
= 4270 4655
imp 4656 89
all 4657
imp 4658 89
imp 108 4659
imp 1570 4660
all 4661
spec 4285 2109 4286
spec 4662 4385 4663
spec 4654 4385 4664
mp 1415 4665 1605
spec 92 4385 1605
mp 4638 4666 4667
mp 4604 4633 4668
= 4630 4384
= 4595 1
imp 4671 4614
spec 110 4630 1605
spec 4672 4384 4673
+ 2194 2204
+ 4421 4675
= 1 4343
= 4343 1
* 2204 2426
+ 51 17
* 962 4680
= 4681 1
+ 4421 17
+ 2194 112
+ 4683 4684
+ 2195 112
+ 2210 127
+ 4686 4687
= 4688 1
+ 17 4684
+ 4421 4690
+ 112 4687
+ 2195 4692
= 4693 4441
spec 2333 112 2339
refl 4691
law 4696
subst 4694 4690 4675 4695 4697
+ 4686 1
+ 2195 113
= 4699 4700
spec 4524 17 4525
spec 4701 4684 4702
subst 4689 4691 4676 4698 4703
* 17 2426
* 112 2426
+ 4705 4706
* 112 4680
* 127 4680
+ 4708 4709
= 4710 1
+ 4683 4706
+ 4686 4709
= 4713 4699
= 4709 1
+ 112 2194
spec 2165 2194 2166
+ 2235 148
+ 3040 146
= 4719 1
+ 112 148
+ 127 146
= 4722 128
refl 4721
law 4724
subst 4723 148 2194 2412 4725
= 4719 2416
refl 4718
law 4728
subst 4727 2235 112 3635 4729
subst 4720 4721 4716 4726 4730
spec 3641 5 3648
subst 4715 4718 4716 4731 4732
subst 4715 4716 4684 4717 4733
refl 4712
law 4735
subst 4714 4706 4684 4734 4736
+ 1 4709
= 4710 4738
= 4708 1
+ 17 4421
spec 2306 4421 2307
+ 2233 69
+ 2235 480
= 4744 1
+ 17 69
+ 112 480
= 4747 113
refl 4746
law 4749
subst 4748 69 4421 4449 4750
+ 1 480
= 4744 4752
refl 4743
law 4754
subst 4753 2233 17 2240 4755
subst 4745 4746 4741 4751 4756
spec 2246 5 2253
subst 4740 4743 4741 4757 4758
subst 4740 4741 4683 4742 4759
refl 4707
law 4761
subst 4739 4705 4683 4760 4762
subst 4711 4712 4685 4737 4763
spec 4456 2426 4462
subst 4682 4707 4685 4764 4765
subst 4682 4685 4676 4704 4766
* 2204 6
* 962 168
= 4769 4454
= 168 1
= 25 42
spec 15 5 1605
spec 4772 51 4773
+ 17 51
= 1 4775
= 4775 1
+ 17 0
s 4778
= 4779 193
add0 5
law 4781
refl 4153
law 4783
subst 4780 4152 5 4782 4784
addS 5 0
law 4786
subst 4777 4153 6 4785 4787
refl 4147
law 4789
subst 4776 4147 6 4788 4790
subst 4771 4147 2426 4774 4791
refl 4768
law 4793
subst 4770 6 2426 4792 4794
* 1 168
= 4343 4796
refl 4384
law 4798
subst 4797 2109 2204 4300 4799
subst 4678 4768 4679 4795 4800
subst 4678 4679 4676 4767 4801
subst 4677 4384 4676 4802 4799
+ 2204 4422
+ 962 4482
= 4805 1
+ 4421 4684
+ 17 4807
+ 2195 4687
+ 112 4809
= 4810 1
+ 112 4441
= 4812 4700
spec 2337 4421 2338
spec 4813 4684 4814
subst 4811 4691 4676 4698 4815
+ 112 4422
+ 17 4817
+ 127 4482
+ 112 4819
= 4820 113
= 4819 1
+ 4421 4716
+ 127 2210
+ 2195 4824
= 4825 4441
refl 4823
law 4827
subst 4826 4716 4684 4717 4828
+ 127 4441
+ 2195 128
= 4830 4831
+ 5 1863
= 3606 4833
all 4834
spec 34 112 1605
spec 4835 4421 4836
spec 4832 2194 4837
subst 4822 4823 4807 4829 4838
refl 4818
law 4840
subst 4821 4817 4807 4839 4841
+ 112 128
= 4218 4843
spec 2389 112 2390
spec 4844 4422 4845
subst 4806 4818 4808 4842 4846
subst 4806 4808 4676 4816 4847
+ 2204 4385
+ 962 1416
= 4850 4218
refl 4849
law 4852
subst 4851 4385 4422 4469 4853
= 4595 4473
refl 4630
law 4856
subst 4855 2109 2204 4300 4857
subst 4671 4849 4804 4854 4858
subst 4671 4804 4676 4848 4859
subst 4671 4676 4384 4803 4860
mp 4670 4674 4861
mp 4600 4669 4862
mp 4396 4594 4863
mp 4352 4390 4864
= 3439 1
+ 2210 2316
+ 17 4867
= 1 1422
= 1422 1
= 3448 1
= 3452 1
= 3455 113
+ 3441 1
+ 127 4874
+ 3441 128
= 4875 4876
spec 4835 2210 4836
spec 4877 2236 4878
refl 2329
law 4880
subst 4873 2328 4867 4879 4881
+ 127 113
= 4883 4843
spec 4835 17 4836
spec 4884 2322 4885
subst 4872 2329 4868 4882 4886
= 3476 128
= 3475 1
= 3480 113
+ 1 2371
= 2373 4891
spec 15 2236 1605
spec 4892 2210 4893
refl 2359
law 4895
subst 4890 2358 2322 4894 4896
+ 2371 113
+ 112 2373
= 4898 4899
+ 2777 8
+ 5 3482
= 4901 4902
all 4903
spec 34 2236 1605
spec 4904 17 4905
spec 4900 2210 4906
subst 4889 2359 2323 4897 4907
refl 2353
law 4909
subst 4888 2352 2323 4908 4910
+ 3442 1
+ 127 2373
= 4912 4913
spec 3608 2236 3609
spec 4914 2211 4915
subst 4871 2353 2324 4911 4916
subst 4871 2324 4868 4887 4917
= 3511 4912
= 1421 1
= 3514 1
= 3517 1
= 3519 113
= 3050 2072
spec 66 127 1605
spec 4924 17 4925
refl 2407
law 4927
subst 4923 146 2210 4926 4928
+ 1 3516
= 3517 4930
refl 2404
law 4932
subst 4931 2403 17 2463 4933
subst 4922 2407 2211 4929 4934
* 3236 1
+ 55 3050
= 4936 4937
spec 2430 127 2431
spec 4938 17 4939
subst 4921 2404 2211 4935 4940
= 1421 2043
= 679 1
spec 3674 51 3675
= 1 3244
= 3244 1
= 3545 193
add0 127
law 4948
refl 2174
law 4950
subst 4947 2173 127 4949 4951
addS 127 0
law 4953
subst 4946 2174 677 4952 4954
refl 2168
law 4956
subst 4945 2168 677 4955 4957
subst 4943 2168 2205 4944 4958
refl 1493
law 4960
subst 4942 677 2205 4959 4961
subst 4920 2400 2211 4941 4962
refl 2396
law 4964
subst 4919 1493 2211 4963 4965
+ 1 1421
= 1422 4967
= 1420 1
= 3569 1
= 3572 1
= 3574 128
spec 4924 112 4925
refl 2455
law 4974
subst 4972 1541 2236 4973 4975
+ 1 3571
= 3572 4977
refl 2452
law 4979
subst 4978 2451 112 3529 4980
subst 4971 2455 2316 4976 4981
spec 4938 112 4939
subst 4970 2452 2316 4982 4983
= 1420 2409
refl 1492
law 4986
subst 4985 677 2205 4959 4987
subst 4969 2448 2316 4984 4988
refl 1494
law 4990
subst 4968 1492 2316 4989 4991
subst 4870 2396 2317 4966 4992
subst 4870 2317 4868 4918 4993
subst 4869 1494 4868 4994 4991
= 3599 1
+ 2211 2316
+ 3447 1
+ 112 4874
= 4998 4999
spec 2389 2210 2390
spec 5000 2316 5001
= 3614 1
= 3616 4998
= 3613 1
= 3619 4891
refl 2237
law 5007
subst 5006 2235 112 3635 5008
spec 3641 127 3648
subst 5005 2237 2316 5009 5010
refl 2230
law 5012
subst 5004 2226 2316 5011 5013
+ 1 3613
= 3614 5015
= 3612 1
+ 1 3441
= 3632 5018
refl 2264
law 5020
subst 5019 2233 17 2240 5021
spec 2246 127 2253
subst 5017 2264 2211 5022 5023
refl 2227
law 5025
subst 5016 2225 2211 5024 5026
subst 5003 2230 4997 5014 5027
spec 4456 2205 4462
subst 4996 2227 4997 5028 5029
subst 4996 4997 4868 5002 5030
= 3667 4454
refl 2299
law 5033
subst 5032 677 2205 4959 5034
* 1 679
= 3439 5036
refl 2199
law 5038
subst 5037 2109 2204 4300 5039
subst 4866 2299 2206 5035 5040
subst 4866 2206 4868 5031 5041
subst 4866 4868 1494 4995 5042
= 2122 1411
imp 5044 89
all 5045
imp 5046 89
= 4360 1578
imp 5048 89
all 5049
imp 5050 89
imp 2042 5051
imp 3687 5052
= 1649 2549
imp 5054 89
all 5055
imp 5056 89
imp 108 5057
imp 3100 5058
all 5059
= 3101 112
imp 5061 89
all 5062
imp 5063 89
= 3696 148
imp 5065 89
all 5066
imp 5067 89
imp 108 5068
imp 5064 5069
all 5070
all 5071
spec 157 2109 1605
spec 5072 2109 5073
spec 5060 6 5074
spec 5053 677 5075
spec 92 2109 1605
mp 5047 5076 5077
mp 1410 5078 1605
subst 4364 2199 1494 5043 5079
mp 4348 4865 5080
intro 5081
intro 5082
gen 5083
gen 5084
gen 5085
gen 5086
gen 5087
mp 1433 4342 5088
intro 5089
= 1661 1191
imp 5091 89
all 5092
imp 5093 89
+ 1196 262
= 17 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 5094 5100
imp 5101 89
imp 5102 89
imp 1188 5103
imp 5104 89
imp 5105 89
imp 248 5106
imp 5107 89
imp 5108 89
imp 232 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
= 781 1191
imp 5118 89
all 5119
imp 5120 89
+ 1196 112
= 17 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
imp 5129 89
imp 1188 5130
imp 5131 89
imp 5132 89
imp 248 5133
imp 5134 89
imp 5135 89
imp 232 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 1554
imp 5117 5145
= 251 1720
imp 5147 89
all 5148
imp 5149 89
imp 5150 307
all 5151
all 5152
all 5153
* 874 5
s 5155
= 678 5156
imp 5157 89
all 5158
imp 5159 89
* 1 5156
+ 5161 127
= 17 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5160 5167
imp 5168 89
imp 5169 89
imp 5154 5170
imp 5171 89
imp 5172 89
imp 248 5173
imp 5174 89
imp 5175 89
imp 232 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
= 781 5156
imp 5185 89
all 5186
imp 5187 89
+ 5161 112
= 17 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
imp 5196 89
imp 5154 5197
imp 5198 89
imp 5199 89
imp 248 5200
imp 5201 89
imp 5202 89
imp 232 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 104
imp 5184 5212
all 5213
spec 1307 17 1605
spec 5214 5 5215
spec 5146 1 5216
imp 1184 1056
all 5218
all 5219
all 5220
imp 5221 5130
imp 5222 89
imp 5223 89
imp 248 5224
imp 5225 89
imp 5226 89
imp 232 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 5144
spec 1383 17 1605
spec 5236 5 5237
mp 1402 5238 1605
mp 1303 5217 5239
mp 951 5240 1605
intro 5241
intro 5242
gen 5243
gen 5244
gen 5245
mp 1406 5090 5246
intro 5247
= 112 225
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
imp 223 5253
imp 5254 89
= 112 241
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 239 5260
imp 5261 89
= 628 264
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 261 5267
imp 5268 89
= 628 279
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 277 5274
imp 5275 89
= 628 298
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 296 5281
imp 5282 89
imp 5276 5283
imp 5269 5284
imp 917 5285
all 5286
all 5287
all 5288
= 112 1281
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 1280 5294
imp 5295 89
imp 5296 89
imp 5289 5297
imp 5298 89
imp 5299 89
imp 5262 5300
imp 5301 89
imp 5302 89
imp 5255 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
spec 5115 5 1605
spec 5306 1 1605
mp 232 1605 1605
mp 248 1605 1605
* 1150 262
s 5313
= 7 5314
imp 5315 89
all 5316
imp 5317 89
* 1 5314
+ 5319 5
= 628 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5318 5325
imp 5326 89
+ 1898 1901
* 168 8
= 1040 1
+ 5 4421
+ 2435 5331
+ 1 5332
= 1 287
= 287 1
* 4680 13
* 2159 2202
= 5337 1
+ 2435 4421
+ 13 5339
+ 2202 2319
= 5341 1
+ 5 5339
+ 1 5343
= 2327 8
+ 17 4570
+ 2194 25
= 5346 5347
+ 5 113
= 2216 5349
all 5350
spec 34 5 1605
spec 5351 2435 5352
spec 5348 4421 5353
refl 5344
law 5355
subst 5345 5343 5332 5354 5356
+ 2202 1
= 5358 31
spec 22 5 3255
spec 5359 5339 5360
subst 5342 5344 5333 5357 5361
* 51 13
* 17 13
+ 5363 5364
* 51 2202
* 112 2202
+ 5366 5367
= 5368 1
+ 13 5364
+ 2202 5367
= 5371 5358
= 5367 1
+ 70 69
+ 148 480
= 5375 1
+ 2435 69
+ 2194 480
= 5378 4570
refl 5377
law 5380
subst 5379 69 4421 4449 5381
= 5375 4752
spec 4447 1 4448
refl 5374
law 5385
subst 5383 70 2435 5384 5386
subst 5376 5377 5339 5382 5387
spec 2251 1 2252
spec 2276 5 5389
subst 5373 5374 5339 5388 5390
refl 5370
law 5392
subst 5372 5364 5339 5391 5393
+ 1 5367
= 5368 5395
= 5366 1
+ 55 218
+ 218 2403
= 5399 1
+ 1 218
+ 5 2403
= 5402 8
refl 5401
law 5404
subst 5403 218 5 2418 5405
+ 1 2403
= 5399 5407
spec 56 1 1605
refl 5398
law 5410
subst 5408 55 1 5409 5411
subst 5400 5401 13 5406 5412
* 51 8
+ 218 55
= 5414 5415
all 5416
spec 74 51 1605
spec 5417 1 5418
spec 5416 5 5419
subst 5397 5398 13 5413 5420
refl 5365
law 5422
subst 5396 5363 13 5421 5423
subst 5369 5370 5340 5394 5424
* 2159 1
+ 55 424
= 5426 5427
spec 2430 17 2431
spec 5428 13 5429
subst 5338 5365 5340 5425 5430
subst 5338 5340 5333 5362 5431
* 4680 8
* 2159 18
= 5434 5426
spec 4772 1 4773
refl 5433
law 5437
subst 5435 8 13 5436 5438
* 1 18
= 287 5440
= 249 1
spec 2306 51 2307
= 1 2164
= 2164 1
= 2172 193
add0 17
law 5447
refl 4779
law 5449
subst 5446 4778 17 5448 5450
addS 17 0
law 5452
subst 5445 4779 168 5451 5453
refl 4775
law 5455
subst 5444 4775 168 5454 5456
subst 5442 4775 4680 5443 5457
refl 5329
law 5459
subst 5441 168 4680 5458 5460
subst 5335 5433 5336 5439 5461
subst 5335 5336 5333 5432 5462
subst 5334 5329 5333 5463 5460
+ 1 2435
+ 5331 5465
= 2315 1
+ 1 5339
+ 5 5468
= 2321 1
spec 5351 1 5352
spec 32 5339 5471
subst 5470 5344 5333 5357 5472
+ 4421 5465
+ 5 5474
= 2351 25
= 2350 1
+ 4421 2435
+ 1 5478
= 2357 8
+ 1 2195
= 4441 5481
spec 15 4421 1605
spec 5482 2435 5483
refl 5479
law 5485
subst 5480 5478 5339 5484 5486
spec 4567 2435 4568
subst 5477 5479 5468 5487 5488
refl 5475
law 5490
subst 5476 5474 5468 5489 5491
+ 2196 1
+ 17 4441
= 5493 5494
spec 2218 4421 2219
spec 5495 5465 5496
subst 5467 5475 5469 5492 5497
subst 5467 5469 5333 5473 5498
+ 5331 1901
= 2395 5493
= 1039 1
* 4680 1
= 2399 1
+ 55 70
= 2402 1
+ 1 70
= 2406 8
refl 5507
law 5509
subst 5508 70 2435 5384 5510
+ 1 148
= 2402 5512
refl 5505
law 5514
subst 5513 55 1 5409 5515
subst 5506 5507 5465 5511 5516
spec 5428 1 5429
subst 5504 5505 5465 5517 5518
= 1039 64
refl 1901
law 5521
subst 5520 168 4680 5458 5522
subst 5502 5503 5465 5519 5523
refl 5500
law 5525
subst 5501 1901 5465 5524 5526
+ 1 1039
= 1040 5528
= 1038 1
* 4680 5
= 2447 1
+ 218 69
= 2450 1
+ 5 69
= 2454 25
refl 5535
law 5537
subst 5536 69 4421 4449 5538
= 2450 4752
refl 5533
law 5541
subst 5540 218 5 2418 5542
subst 5534 5535 5331 5539 5543
spec 5428 5 5429
subst 5532 5533 5331 5544 5545
= 1038 2435
refl 1898
law 5548
subst 5547 168 4680 5458 5549
subst 5530 5531 5331 5546 5550
refl 5328
law 5552
subst 5529 1898 5331 5551 5553
subst 5330 5500 5466 5527 5554
subst 5330 5466 5333 5499 5555
subst 5330 5333 5329 5464 5556
+ 883 1
= 5558 806
imp 5559 89
all 5560
imp 5561 89
* 677 262
s 5563
= 781 5564
imp 5565 89
all 5566
imp 5567 89
* 1 5564
+ 5569 112
= 628 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5568 5575
imp 5576 89
* 883 262
s 5578
= 7 5579
imp 5580 89
all 5581
imp 5582 89
* 1 5579
+ 5584 5
= 628 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5583 5590
imp 5591 89
+ 1492 684
s 5593
+ 5594 1
= 5595 5314
imp 5596 89
all 5597
imp 5598 89
+ 5319 5593
= 628 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 5592 5607
imp 5577 5608
imp 5562 5609
+ 966 1
= 5611 839
imp 5612 89
all 5613
imp 5614 89
* 679 628
s 5616
= 169 5617
imp 5618 89
all 5619
imp 5620 89
* 1 5617
+ 5622 17
= 635 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5621 5628
imp 5629 89
* 966 628
s 5631
= 7 5632
imp 5633 89
all 5634
imp 5635 89
* 1 5632
+ 5637 5
= 635 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 5636 5643
imp 5644 89
* 679 17
+ 5646 922
s 5647
+ 5648 1
* 967 628
s 5650
= 5649 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 5647
= 635 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
imp 5645 5664
imp 5630 5665
imp 5615 5666
all 5667
* 249 635
s 5669
= 169 5670
imp 5671 89
all 5672
imp 5673 89
* 1 5670
+ 5675 17
= 806 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5674 5681
imp 5682 89
* 250 635
s 5684
= 7 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 5
= 806 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
* 290 635
s 5699
= 1042 5700
imp 5701 89
all 5702
imp 5703 89
* 1 5700
+ 5705 1040
= 806 5706
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
imp 5704 5711
imp 5712 89
imp 5698 5713
imp 5683 5714
imp 5150 5715
all 5716
all 5717
spec 5718 17 1605
spec 5668 5 5719
spec 5610 1 5720
mp 1014 5721 1605
mp 271 5722 1605
mp 286 5723 1605
subst 5327 5328 5329 5557 5724
intro 5725
intro 5726
intro 5727
gen 5728
gen 5729
gen 5730
mp 1018 1605 5731
mp 795 5732 1605
intro 5733
mp 1021 5312 5734
intro 5735
mp 1024 5311 5736
intro 5737
mp 1027 5310 5738
intro 5739
mp 5308 5309 5740
intro 5741
intro 5742
mp 795 1605 1605
intro 5744
intro 5745
mp 1061 1605 5746
intro 5747
dne 5748
mp 795 5743 5749
intro 5750
mp 1060 1605 1605
intro 5752
intro 5753
mp 1061 1605 5754
intro 5755
dne 5756
mp 1060 5751 5757
intro 5758
mp 1062 1605 1605
intro 5760
intro 5761
mp 1064 1605 5762
intro 5763
dne 5764
mp 1062 5759 5765
intro 5766
intro 5312
intro 5768
mp 1064 1605 5769
intro 5770
dne 5771
mp 248 5767 5772
intro 5773
mp 1065 1605 1605
intro 5775
intro 5776
mp 1067 1605 5777
intro 5778
dne 5779
mp 1065 5774 5780
intro 5781
intro 5311
intro 5783
mp 1067 1605 5784
intro 5785
dne 5786
mp 232 5782 5787
intro 5788
mp 1068 5789 1605
mp 5117 1605 5790
intro 5791
gen 5792
mp 1070 1605 5793
intro 5794
dne 5795
mp 1303 1605 5796
intro 5797
gen 5798
mp 1073 1605 5799
intro 5800
dne 5801
intro 5802
gen 5803
gen 5804
mp 1384 5248 5805
intro 5806
spec 1379 1 1605
mp 1307 1605 1605
intro 5809
intro 5810
mp 1378 5808 5811
intro 5812
dne 5813
gen 5814
mp 1381 5807 5815
intro 5816
= 678 969
imp 5818 89
all 5819
imp 5820 89
+ 974 127
= 17 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 5821 5827
imp 5828 89
imp 5829 89
imp 961 5830
imp 5831 89
imp 5832 89
imp 248 5833
imp 5834 89
imp 5835 89
imp 232 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
= 781 969
imp 5845 89
all 5846
imp 5847 89
+ 974 112
= 17 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5856 89
imp 961 5857
imp 5858 89
imp 5859 89
imp 248 5860
imp 5861 89
imp 5862 89
imp 232 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 104
imp 5844 5872
all 5873
all 5874
imp 5875 89
imp 1376 5876
imp 5877 89
imp 1379 5878
all 5879
= 678 219
imp 5881 89
all 5882
imp 5883 89
+ 224 127
= 17 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5884 5890
imp 5891 89
imp 5892 89
imp 311 5893
imp 5894 89
imp 5895 89
imp 248 5896
imp 5897 89
imp 5898 89
imp 232 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 1108 104
imp 5907 5908
all 5909
all 5910
= 678 235
imp 5912 89
all 5913
imp 5914 89
+ 240 127
= 17 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5915 5921
imp 5922 89
imp 5923 89
imp 339 5924
imp 5925 89
imp 5926 89
imp 248 5927
imp 5928 89
imp 5929 89
imp 232 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 1138 104
imp 5938 5939
all 5940
all 5941
imp 5942 89
imp 5911 5943
imp 5944 89
ind 1379
= 1 5
spec 1110 1 1605
mp 1108 5948 1605
refl 1
law 5950
subst 5947 1 51 5949 5951
spec 1110 5 1605
mp 5907 5953 1605
subst 1554 51 1 5952 5954
intro 5955
intro 5956
gen 5957
gen 5958
mp 5911 1605 5959
spec 1139 1 1605
mp 1138 5961 1605
subst 5947 1 0 5962 5951
spec 1139 5 1605
mp 5938 5964 1605
subst 1554 0 1 5963 5965
intro 5966
intro 5967
gen 5968
gen 5969
mp 5942 5960 5970
intro 5971
mp 5945 5946 5972
mp 1376 1605 1605
intro 5974
intro 5975
mp 1378 1605 5976
intro 5977
dne 5978
mp 1376 1605 5979
s 1720
= 251 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 307
all 5986
all 5987
all 5988
* 1141 5
s 5990
= 781 5991
imp 5992 89
all 5993
imp 5994 89
* 1 5991
+ 5996 112
= 17 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5995 6002
imp 6003 89
imp 6004 89
imp 5989 6005
imp 6006 89
imp 6007 89
imp 248 6008
imp 6009 89
imp 6010 89
imp 232 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
* 677 8
= 112 6020
imp 6021 89
imp 6019 6022
imp 6023 89
imp 6024 89
imp 5184 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
s 1220
= 251 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 307
all 6038
all 6039
all 6040
s 1229
* 6042 5
s 6043
= 781 6044
imp 6045 89
all 6046
imp 6047 89
* 1 6044
+ 6049 112
= 17 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6048 6055
imp 6056 89
imp 6057 89
imp 6041 6058
imp 6059 89
imp 6060 89
imp 248 6061
imp 6062 89
imp 6063 89
imp 232 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
= 251 1928
imp 6073 89
all 6074
imp 6075 89
imp 6076 307
all 6077
all 6078
all 6079
* 952 5
s 6081
= 678 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 127
= 17 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
imp 6095 89
imp 6080 6096
imp 6097 89
imp 6098 89
imp 248 6099
imp 6100 89
imp 6101 89
imp 232 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
s 1928
= 251 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 307
all 6116
all 6117
all 6118
* 953 5
s 6120
= 781 6121
imp 6122 89
all 6123
imp 6124 89
* 1 6121
+ 6126 112
= 17 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6125 6132
imp 6133 89
imp 6134 89
imp 6119 6135
imp 6136 89
imp 6137 89
imp 248 6138
imp 6139 89
imp 6140 89
imp 232 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
* 679 8
= 17 6150
imp 6151 89
imp 6149 6152
imp 6153 89
imp 6154 89
imp 6110 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6072 6163
spec 1275 17 1605
spec 6164 5 6165
mp 5844 6166 1605
= 112 17
v n12
= 251 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 307
all 6174
all 6175
all 6176
* 1220 5
s 6178
= 678 6179
imp 6180 89
all 6181
imp 6182 89
* 1 6179
+ 6184 127
= 17 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6183 6190
imp 6191 89
imp 6192 89
imp 6177 6193
imp 6194 89
imp 6195 89
imp 248 6196
imp 6197 89
imp 6198 89
imp 232 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
s 6169
= 251 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 307
all 6213
all 6214
all 6215
* 6033 5
s 6217
= 781 6218
imp 6219 89
all 6220
imp 6221 89
* 1 6218
+ 6223 112
= 17 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6222 6229
imp 6230 89
imp 6231 89
imp 6216 6232
imp 6233 89
imp 6234 89
imp 248 6235
imp 6236 89
imp 6237 89
imp 232 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
* 1189 8
= 127 6247
imp 6248 89
imp 6246 6249
imp 6250 89
imp 6251 89
imp 6207 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
s 5981
= 251 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 307
all 6265
all 6266
all 6267
s 1141
* 6269 5
s 6270
= 1661 6271
imp 6272 89
all 6273
imp 6274 89
* 1 6271
+ 6276 262
= 17 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6275 6282
imp 6283 89
imp 6284 89
imp 6268 6285
imp 6286 89
imp 6287 89
imp 248 6288
imp 6289 89
imp 6290 89
imp 232 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
s 6111
= 251 6300
imp 6301 89
all 6302
imp 6303 89
imp 6304 307
all 6305
all 6306
all 6307
s 953
* 6309 5
s 6310
= 781 6311
imp 6312 89
all 6313
imp 6314 89
* 1 6311
+ 6316 112
= 17 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6315 6322
imp 6323 89
imp 6324 89
imp 6308 6325
imp 6326 89
imp 6327 89
imp 248 6328
imp 6329 89
imp 6330 89
imp 232 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
v n13
= 251 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 307
all 6345
all 6346
all 6347
* 5981 5
s 6349
= 678 6350
imp 6351 89
all 6352
imp 6353 89
* 1 6350
+ 6355 127
= 17 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6354 6361
imp 6362 89
imp 6363 89
imp 6348 6364
imp 6365 89
imp 6366 89
imp 248 6367
imp 6368 89
imp 6369 89
imp 232 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
s 6340
= 251 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 307
all 6384
all 6385
all 6386
* 6260 5
s 6388
= 781 6389
imp 6390 89
all 6391
imp 6392 89
* 1 6389
+ 6394 112
= 17 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6393 6400
imp 6401 89
imp 6402 89
imp 6387 6403
imp 6404 89
imp 6405 89
imp 248 6406
imp 6407 89
imp 6408 89
imp 232 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
* 874 8
= 17 6418
imp 6419 89
imp 6417 6420
imp 6421 89
imp 6422 89
imp 6378 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6339 6431
spec 1275 127 1605
spec 6432 17 6433
mp 6299 6434 1605
= 127 112
= 262 127
= 628 1
* 1189 2109
* 874 1411
= 6440 1
subst 2008 127 6247 1605 2010
* 874 2305
* 874 18
= 6443 6444
= 1 127
= 1960 6179
imp 6447 89
all 6448
imp 6449 89
+ 6184 628
= 17 6451
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 6450 6456
imp 6457 89
imp 6458 89
imp 6177 6459
imp 6460 89
imp 6461 89
imp 248 6462
imp 6463 89
imp 6464 89
imp 232 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
= 1973 6350
imp 6474 89
all 6475
imp 6476 89
+ 6355 635
= 17 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6477 6483
imp 6484 89
imp 6485 89
imp 6348 6486
imp 6487 89
imp 6488 89
imp 248 6489
imp 6490 89
imp 6491 89
imp 232 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
= 781 6350
imp 6501 89
all 6502
imp 6503 89
+ 6355 112
= 17 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6504 6510
imp 6511 89
imp 6512 89
imp 6348 6513
imp 6514 89
imp 6515 89
imp 248 6516
imp 6517 89
imp 6518 89
imp 232 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 1684
imp 6500 6528
v n14
= 251 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 307
all 6535
all 6536
all 6537
* 6111 5
s 6539
= 678 6540
imp 6541 89
all 6542
imp 6543 89
* 1 6540
+ 6545 127
= 17 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6544 6551
imp 6552 89
imp 6553 89
imp 6538 6554
imp 6555 89
imp 6556 89
imp 248 6557
imp 6558 89
imp 6559 89
imp 232 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
= 781 6540
imp 6569 89
all 6570
imp 6571 89
+ 6545 112
= 17 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 6572 6578
imp 6579 89
imp 6580 89
imp 6538 6581
imp 6582 89
imp 6583 89
imp 248 6584
imp 6585 89
imp 6586 89
imp 232 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 104
imp 6568 6596
all 6597
all 6598
s 6530
= 251 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 307
all 6605
all 6606
all 6607
* 6300 5
s 6609
= 678 6610
imp 6611 89
all 6612
imp 6613 89
* 1 6610
+ 6615 127
= 17 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6614 6621
imp 6622 89
imp 6623 89
imp 6608 6624
imp 6625 89
imp 6626 89
imp 248 6627
imp 6628 89
imp 6629 89
imp 232 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
= 781 6610
imp 6639 89
all 6640
imp 6641 89
+ 6615 112
= 17 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6642 6648
imp 6649 89
imp 6650 89
imp 6608 6651
imp 6652 89
imp 6653 89
imp 248 6654
imp 6655 89
imp 6656 89
imp 232 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 104
imp 6638 6666
all 6667
all 6668
imp 6669 89
imp 6599 6670
mp 6599 1605 1605
intro 6672
intro 6673
mp 6671 1605 6674
intro 6675
dne 6676
spec 6598 112 6677
spec 6529 5 6678
mp 6473 6679 1605
mp 6207 6680 1605
refl 112
law 6682
subst 6446 112 5 6681 6683
* 874 25
= 6685 6444
= 1 112
= 1661 6218
imp 6688 89
all 6689
imp 6690 89
+ 6223 262
= 17 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 6691 6697
imp 6698 89
imp 6699 89
imp 6216 6700
imp 6701 89
imp 6702 89
imp 248 6703
imp 6704 89
imp 6705 89
imp 232 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
= 1960 6389
imp 6715 89
all 6716
imp 6717 89
+ 6394 628
= 17 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6718 6724
imp 6725 89
imp 6726 89
imp 6387 6727
imp 6728 89
imp 6729 89
imp 248 6730
imp 6731 89
imp 6732 89
imp 232 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6417 1655
imp 6741 6742
mp 6669 1605 1605
intro 6744
intro 6745
mp 6671 1605 6746
intro 6747
dne 6748
spec 6668 17 6749
spec 6743 1 6750
mp 6714 6751 1605
mp 6246 6752 1605
refl 17
law 6754
subst 6687 17 1 6753 6755
refl 6247
law 6757
subst 6686 1 17 6756 6758
subst 6445 5 112 6684 6759
subst 6441 6247 127 6442 6760
subst 6438 6439 127 6761 1605
intro 6762
mp 6248 1605 1605
intro 6764
intro 6765
mp 6250 1605 6766
intro 6767
dne 6768
mp 6248 6763 6769
intro 6770
mp 6246 1605 1605
intro 6772
intro 6773
mp 6250 1605 6774
intro 6775
dne 6776
mp 6246 6771 6777
intro 6778
mp 6251 1605 1605
intro 6780
intro 6781
mp 6253 1605 6782
intro 6783
dne 6784
mp 6251 6779 6785
intro 6786
mp 6207 1605 1605
intro 6788
intro 6789
mp 6253 1605 6790
intro 6791
dne 6792
mp 6207 6787 6793
intro 6794
mp 6254 6795 1605
mp 6437 1605 6796
intro 6797
gen 6798
mp 6256 1605 6799
intro 6800
dne 6801
mp 6436 1605 6802
intro 6803
gen 6804
mp 6259 6435 6805
intro 6806
dne 6807
intro 6808
mp 6021 1605 1605
intro 6810
intro 6811
mp 6023 1605 6812
intro 6813
dne 6814
mp 6021 6809 6815
intro 6816
mp 6019 1605 1605
intro 6818
intro 6819
mp 6023 1605 6820
intro 6821
dne 6822
mp 6019 6817 6823
intro 6824
mp 6024 1605 1605
intro 6826
intro 6827
mp 6026 1605 6828
intro 6829
dne 6830
mp 6024 6825 6831
intro 6832
mp 5184 1605 1605
intro 6834
intro 6835
mp 6026 1605 6836
intro 6837
dne 6838
mp 5184 6833 6839
intro 6840
mp 6027 6841 1605
mp 6168 1605 6842
intro 6843
gen 6844
mp 6029 1605 6845
intro 6846
dne 6847
mp 37 1605 6848
intro 6849
gen 6850
mp 6032 6167 6851
intro 6852
dne 6853
intro 6854
intro 6855
gen 6856
gen 6857
mp 5875 5980 6858
intro 6859
intro 6860
gen 6861
mp 5880 5973 6862
mp 1380 5817 6863
intro 6864
imp 6032 89
= 127 6150
imp 6867 89
imp 6149 6868
imp 6869 89
imp 6870 89
imp 6110 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
s 5646
= 7 6880
imp 6881 89
all 6882
imp 6883 89
* 1 6880
+ 6885 5
= 112 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6884 6891
imp 6892 89
imp 6893 89
all 6894
= 262 389
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 378 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
all 6905
spec 406 5 1605
spec 6906 1 6907
spec 404 112 6908
= 262 6247
imp 6910 89
imp 6246 6911
imp 6912 89
imp 6913 89
imp 6207 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
* 1229 112
s 6923
= 7 6924
imp 6925 89
all 6926
imp 6927 89
* 1 6924
+ 6929 5
= 127 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6928 6935
imp 6936 89
imp 6937 89
all 6938
imp 863 89
all 6940
imp 6941 89
= 628 389
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 378 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
all 6952
spec 406 17 1605
spec 6953 5 6954
spec 6942 677 6955
= 628 6418
imp 6957 89
imp 6417 6958
imp 6959 89
imp 6960 89
imp 6378 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
= 1661 6179
imp 6970 89
all 6971
imp 6972 89
+ 6184 262
= 17 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6973 6979
imp 6980 89
imp 6981 89
imp 6177 6982
imp 6983 89
imp 6984 89
imp 248 6985
imp 6986 89
imp 6987 89
imp 232 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
* 1189 25
= 262 6997
imp 6998 89
imp 6246 6999
imp 7000 89
imp 7001 89
imp 6996 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
spec 6967 5 1605
spec 7005 1 1605
= 262 225
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 223 7014
imp 7015 89
= 262 241
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 239 7021
imp 7022 89
= 806 264
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 261 7028
imp 7029 89
= 806 279
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 277 7035
imp 7036 89
= 806 298
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 296 7042
imp 7043 89
imp 7037 7044
imp 7030 7045
imp 5150 7046
all 7047
all 7048
all 7049
= 262 5189
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 5188 7055
imp 7056 89
imp 7057 89
imp 7050 7058
imp 7059 89
imp 7060 89
imp 7023 7061
imp 7062 89
imp 7063 89
imp 7016 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
spec 6108 112 1605
s 2451
= 217 7071
imp 7072 89
all 7073
imp 7074 89
* 1 7071
+ 7076 51
= 127 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7075 7082
imp 7083 89
* 216 112
s 7085
= 233 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 0
= 127 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
* 249 628
s 7100
= 169 7101
imp 7102 89
all 7103
imp 7104 89
* 1 7101
+ 7106 17
= 635 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7105 7112
imp 7113 89
* 250 628
s 7115
= 7 7116
imp 7117 89
all 7118
imp 7119 89
* 1 7116
+ 7121 5
= 635 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7120 7127
imp 7128 89
* 290 628
s 7130
= 289 7131
imp 7132 89
all 7133
imp 7134 89
* 1 7131
+ 7136 287
= 635 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7135 7142
imp 7143 89
imp 7129 7144
imp 7114 7145
imp 1184 7146
all 7147
all 7148
all 7149
* 1189 112
s 7151
= 169 7152
imp 7153 89
all 7154
imp 7155 89
* 1 7152
+ 7157 17
= 127 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7156 7163
imp 7164 89
imp 7165 89
imp 7150 7166
imp 7167 89
imp 7168 89
imp 7099 7169
imp 7170 89
imp 7171 89
imp 7084 7172
imp 7173 89
spec 7067 17 1605
mp 7084 1605 1605
mp 7099 1605 1605
= 5558 6260
imp 7178 89
all 7179
imp 7180 89
* 677 635
s 7182
= 781 7183
imp 7184 89
all 7185
imp 7186 89
* 1 7183
+ 7188 112
= 806 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
* 883 635
s 7197
= 7 7198
imp 7199 89
all 7200
imp 7201 89
* 1 7198
+ 7203 5
= 806 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7202 7209
imp 7210 89
* 677 135
s 7212
+ 7213 1
* 1150 635
s 7215
= 7214 7216
imp 7217 89
all 7218
imp 7219 89
* 1 7216
+ 7221 7212
= 806 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7220 7227
imp 7228 89
imp 7211 7229
imp 7196 7230
imp 7181 7231
= 5611 6300
imp 7233 89
all 7234
imp 7235 89
* 679 806
s 7237
= 169 7238
imp 7239 89
all 7240
imp 7241 89
* 1 7238
+ 7243 17
= 839 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7242 7249
imp 7250 89
* 966 806
s 7252
= 7 7253
imp 7254 89
all 7255
imp 7256 89
* 1 7253
+ 7258 5
= 839 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7257 7264
imp 7265 89
* 679 18
s 7267
+ 7268 1
* 967 806
s 7270
= 7269 7271
imp 7272 89
all 7273
imp 7274 89
* 1 7271
+ 7276 7267
= 839 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7275 7282
imp 7283 89
imp 7266 7284
imp 7251 7285
imp 7236 7286
all 7287
s 6208
= 251 7289
imp 7290 89
all 7291
imp 7292 89
* 249 839
s 7294
= 169 7295
imp 7296 89
all 7297
imp 7298 89
* 1 7295
+ 7300 17
= 1720 7301
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7299 7306
imp 7307 89
* 250 839
s 7309
= 7 7310
imp 7311 89
all 7312
imp 7313 89
* 1 7310
+ 7315 5
= 1720 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7314 7321
imp 7322 89
* 290 839
s 7324
= 289 7325
imp 7326 89
all 7327
imp 7328 89
* 1 7325
+ 7330 287
= 1720 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7329 7336
imp 7337 89
imp 7323 7338
imp 7308 7339
imp 7293 7340
all 7341
all 7342
spec 7343 17 1605
spec 7288 5 7344
spec 7232 1 7345
+ 839 1
= 7347 6033
imp 7348 89
all 7349
imp 7350 89
= 5558 1720
imp 7352 89
all 7353
imp 7354 89
+ 1720 1
= 7356 5
imp 7357 89
all 7358
imp 7359 89
= 5558 5
imp 7361 89
all 7362
imp 7363 89
imp 7360 7364
imp 7355 7365
= 5611 17
imp 7367 89
all 7368
imp 7369 89
= 5611 5
imp 7371 89
all 7372
imp 7373 89
imp 108 7374
imp 7370 7375
all 7376
s 168
spec 125 7378 1605
spec 7377 806 7379
spec 7366 953 7380
mp 1184 7381 1605
+ 1220 1
= 7383 6033
imp 7384 89
all 7385
imp 7386 89
= 7347 1220
imp 7388 89
all 7389
imp 7390 89
= 7356 5981
imp 7392 89
all 7393
imp 7394 89
+ 5981 1
= 7396 5
imp 7397 89
all 7398
imp 7399 89
imp 7400 7360
imp 7395 7401
+ 1928 1
= 7403 17
imp 7404 89
all 7405
imp 7406 89
= 7403 5
imp 7408 89
all 7409
imp 7410 89
imp 108 7411
imp 7407 7412
all 7413
spec 125 806 1605
spec 7414 952 7415
spec 7402 953 7416
spec 102 806 1605
mp 7391 7417 7418
= 7383 1220
imp 7420 89
all 7421
imp 7422 89
= 7396 5981
imp 7424 89
all 7425
imp 7426 89
imp 7400 7400
imp 7427 7428
+ 6111 1
= 7430 17
imp 7431 89
all 7432
imp 7433 89
= 7430 5
imp 7435 89
all 7436
imp 7437 89
imp 108 7438
imp 7434 7439
all 7440
spec 125 952 1605
spec 7441 952 7442
spec 7429 953 7443
spec 92 952 1605
mp 7423 7444 7445
spec 102 952 1605
mp 7387 7446 7447
mp 7387 7419 7448
mp 7351 7382 7449
mp 6037 7346 7450
mp 7114 7451 1605
mp 7129 7452 1605
intro 7453
intro 7454
intro 7455
gen 7456
gen 7457
gen 7458
mp 7150 1605 7459
mp 7165 7460 1605
intro 7461
mp 7168 7177 7462
intro 7463
mp 7171 7176 7464
intro 7465
mp 7174 7175 7466
intro 7467
mp 7069 7070 7468
intro 7469
mp 6110 1605 7470
imp 5985 7046
all 7472
all 7473
all 7474
= 169 5991
imp 7476 89
all 7477
imp 7478 89
+ 5996 17
= 262 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7479 7485
imp 7486 89
imp 7487 89
imp 7475 7488
imp 7489 89
imp 7490 89
imp 7023 7491
imp 7492 89
imp 7493 89
imp 7016 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
spec 6147 112 1605
imp 1224 7146
all 7501
all 7502
all 7503
imp 7504 6938
imp 7505 89
imp 7506 89
imp 7099 7507
imp 7508 89
imp 7509 89
imp 7084 7510
imp 7511 89
spec 7497 17 1605
= 5558 5981
imp 7514 89
all 7515
imp 7516 89
imp 7400 7364
imp 7517 7518
spec 7377 952 7379
spec 7519 953 7520
mp 1224 7521 1605
mp 7387 7522 7447
mp 6037 7346 7523
mp 7114 7524 1605
mp 7129 7525 1605
intro 7526
intro 7527
intro 7528
gen 7529
gen 7530
gen 7531
mp 7504 1605 7532
mp 6937 7533 1605
intro 7534
mp 7506 7177 7535
intro 7536
mp 7509 7176 7537
intro 7538
mp 7512 7513 7539
intro 7540
mp 7499 7500 7541
intro 7542
mp 6149 1605 7543
* 1189 18
s 7545
+ 7546 1
* 6042 112
s 7548
= 7547 7549
imp 7550 89
all 7551
imp 7552 89
* 1 7549
+ 7554 7545
= 127 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7553 7560
imp 7561 89
= 1661 7549
imp 7563 89
all 7564
imp 7565 89
+ 7554 262
= 127 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7566 7572
imp 7573 89
* 6269 127
s 7575
= 1960 7576
imp 7577 89
all 7578
imp 7579 89
* 1 7576
+ 7581 628
= 262 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7580 7587
imp 7588 89
= 7 7576
imp 7590 89
all 7591
imp 7592 89
+ 7581 5
= 262 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7593 7599
imp 7600 89
imp 7601 1877
imp 7589 7602
* 6309 262
s 7604
= 169 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 17
= 628 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
= 7 7605
imp 7619 89
all 7620
imp 7621 89
+ 7610 5
= 628 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7622 7628
imp 7629 89
imp 7630 104
imp 7618 7631
all 7632
= 7 7101
imp 7634 89
all 7635
imp 7636 89
+ 7106 5
= 635 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 104
imp 7114 7646
all 7647
all 7648
= 806 733
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 732 7654
imp 7655 89
imp 7656 104
imp 7030 7657
all 7658
all 7659
all 7660
spec 746 112 1605
spec 7661 17 7662
spec 7649 966 7663
spec 7633 127 7664
spec 7603 6150 7665
mp 7574 7666 1605
+ 1229 1
= 7668 1229
imp 7669 89
all 7670
imp 7671 89
+ 1141 1
= 7673 1141
imp 7674 89
all 7675
imp 7676 89
* 874 127
s 7678
= 781 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 112
= 262 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
* 1141 127
s 7693
= 7 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 5
= 262 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
* 874 135
s 7708
+ 7709 1
= 7710 7576
imp 7711 89
all 7712
imp 7713 89
+ 7581 7708
= 262 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7714 7720
imp 7721 89
imp 7707 7722
imp 7692 7723
imp 7677 7724
+ 953 1
= 7726 953
imp 7727 89
all 7728
imp 7729 89
* 952 262
s 7731
= 169 7732
imp 7733 89
all 7734
imp 7735 89
* 1 7732
+ 7737 17
= 628 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7736 7743
imp 7744 89
* 953 262
s 7746
= 7 7747
imp 7748 89
all 7749
imp 7750 89
* 1 7747
+ 7752 5
= 628 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7751 7758
imp 7759 89
* 952 18
s 7761
+ 7762 1
= 7763 7605
imp 7764 89
all 7765
imp 7766 89
+ 7610 7761
= 628 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7767 7773
imp 7774 89
imp 7760 7775
imp 7745 7776
imp 7730 7777
all 7778
imp 6037 7146
all 7780
all 7781
spec 7782 262 1605
spec 7779 5 7783
spec 7725 1 7784
spec 92 966 1605
mp 7672 7785 7786
mp 7165 7787 1605
mp 6937 7788 1605
mp 7562 7667 7789
mp 6867 7544 7790
intro 7791
mp 6870 7471 7792
intro 7793
mp 6873 7009 7794
intro 7795
mp 7007 7008 7796
intro 7797
mp 6969 1605 7798
intro 7799
gen 7800
mp 6939 6956 7801
intro 7802
dne 7803
mp 6922 1605 7804
intro 7805
gen 7806
mp 6895 6909 7807
intro 7808
dne 7809
intro 7810
mp 1165 1605 1605
intro 7812
intro 7813
mp 1167 1605 7814
intro 7815
dne 7816
mp 1165 7811 7817
intro 7818
mp 1149 1605 1605
intro 7820
intro 7821
mp 1167 1605 7822
intro 7823
dne 7824
mp 1149 7819 7825
intro 7826
mp 1168 1605 1605
intro 7828
intro 7829
mp 1170 1605 7830
intro 7831
dne 7832
mp 1168 7827 7833
intro 7834
mp 1170 1605 5769
intro 7836
dne 7837
mp 248 7835 7838
intro 7839
mp 1171 1605 1605
intro 7841
intro 7842
mp 1173 1605 7843
intro 7844
dne 7845
mp 1171 7840 7846
intro 7847
mp 1173 1605 5784
intro 7849
dne 7850
mp 232 7848 7851
intro 7852
mp 1174 7853 1605
mp 6879 1605 7854
intro 7855
gen 7856
mp 1176 1605 7857
intro 7858
dne 7859
mp 6866 1605 7860
intro 7861
gen 7862
mp 1179 1605 7863
intro 7864
dne 7865
intro 7866
gen 7867
gen 7868
mp 1276 6865 7869
intro 7870
= 5 0
= 17 0
* 216 17
s 7874
= 678 7875
imp 7876 89
all 7877
imp 7878 89
* 1 7875
+ 7880 127
= 112 7881
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7879 7886
imp 7887 89
= 7 7875
imp 7889 89
all 7890
imp 7891 89
+ 7880 5
= 112 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7892 7898
imp 7899 89
imp 7900 1655
imp 7888 7901
= 169 7086
imp 7903 89
all 7904
imp 7905 89
+ 7091 17
= 127 7907
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 7906 7912
imp 7913 89
= 7 7086
imp 7915 89
all 7916
imp 7917 89
+ 7091 5
= 127 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7918 7924
imp 7925 89
imp 7926 104
imp 7914 7927
all 7928
= 628 733
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 732 7934
imp 7935 89
imp 7936 104
imp 5269 7937
all 7938
all 7939
all 7940
spec 746 5 1605
spec 7941 1 7942
spec 744 51 7943
spec 7929 17 7944
spec 7902 0 7945
mp 1123 7946 1605
mp 248 7947 1605
intro 7948
mp 1123 1605 1605
intro 7950
intro 7951
mp 1125 1605 7952
intro 7953
dne 7954
mp 1123 7949 7955
intro 7956
mp 339 1605 1605
intro 7958
intro 7959
mp 1125 1605 7960
intro 7961
dne 7962
mp 339 7957 7963
intro 7964
mp 1126 1605 1605
intro 7966
intro 7967
mp 1128 1605 7968
intro 7969
dne 7970
mp 1126 7965 7971
intro 7972
mp 1128 1605 5769
intro 7974
dne 7975
mp 248 7973 7976
intro 7977
mp 1129 1605 1605
intro 7979
intro 7980
mp 1131 1605 7981
intro 7982
dne 7983
mp 1129 7978 7984
intro 7985
mp 1131 1605 5784
intro 7987
dne 7988
mp 232 7986 7989
intro 7990
mp 1132 7991 1605
mp 7873 1605 7992
intro 7993
gen 7994
mp 1134 1605 7995
intro 7996
dne 7997
mp 7872 1605 7998
intro 7999
gen 8000
mp 1137 1605 8001
intro 8002
dne 8003
intro 8004
gen 8005
mp 1140 7871 8006
intro 8007
= 5 51
= 17 51
s 2403
= 678 8011
imp 8012 89
all 8013
imp 8014 89
* 1 8011
+ 8016 127
= 112 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8015 8022
imp 8023 89
= 7 8011
imp 8025 89
all 8026
imp 8027 89
+ 8016 5
= 112 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 8028 8034
imp 8035 89
imp 8036 1655
imp 8024 8037
= 169 7071
imp 8039 89
all 8040
imp 8041 89
+ 7076 17
= 127 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8042 8048
imp 8049 89
= 7 7071
imp 8051 89
all 8052
imp 8053 89
+ 7076 5
= 127 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8054 8060
imp 8061 89
imp 8062 104
imp 8050 8063
all 8064
spec 744 0 7943
spec 8065 17 8066
spec 8038 51 8067
mp 1093 8068 1605
mp 232 8069 1605
intro 8070
mp 1093 1605 1605
intro 8072
intro 8073
mp 1095 1605 8074
intro 8075
dne 8076
mp 1093 8071 8077
intro 8078
mp 311 1605 1605
intro 8080
intro 8081
mp 1095 1605 8082
intro 8083
dne 8084
mp 311 8079 8085
intro 8086
mp 1096 1605 1605
intro 8088
intro 8089
mp 1098 1605 8090
intro 8091
dne 8092
mp 1096 8087 8093
intro 8094
mp 1098 1605 5769
intro 8096
dne 8097
mp 248 8095 8098
intro 8099
mp 1099 1605 1605
intro 8101
intro 8102
mp 1101 1605 8103
intro 8104
dne 8105
mp 1099 8100 8106
intro 8107
mp 1101 1605 5784
intro 8109
dne 8110
mp 232 8108 8111
intro 8112
mp 1102 8113 1605
mp 8010 1605 8114
intro 8115
gen 8116
mp 1104 1605 8117
intro 8118
dne 8119
mp 8009 1605 8120
intro 8121
gen 8122
mp 1107 1605 8123
intro 8124
dne 8125
intro 8126
gen 8127
mp 1111 8008 8128
intro 8129
spec 1036 1 1605
imp 1388 937
imp 8132 89
imp 8133 89
imp 248 8134
imp 8135 89
imp 8136 89
imp 232 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
spec 8146 1 1605
imp 951 8145
spec 1076 5 1605
spec 8150 1 8151
mp 1033 8152 1605
mp 1074 8149 8153
intro 8154
mp 8148 1605 8155
intro 8156
gen 8157
mp 1035 8131 8158
intro 8159
dne 8160
gen 8161
mp 1081 8130 8162
intro 8163
imp 5221 5103
imp 8165 89
imp 8166 89
imp 248 8167
imp 8168 89
imp 8169 89
imp 232 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
= 628 1047
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 1046 8183
imp 8184 89
imp 5276 8185
imp 5269 8186
imp 917 8187
all 8188
all 8189
all 8190
imp 8191 5297
imp 8192 89
imp 8193 89
imp 5262 8194
imp 8195 89
imp 8196 89
imp 5255 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
spec 8176 5 1605
spec 8200 1 1605
= 1 1040
subst 8205 5328 5333 5556 5553
subst 5335 5333 5328 8206 5463
= 7214 5314
imp 8208 89
all 8209
imp 8210 89
+ 5319 7212
= 628 8212
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 8211 8217
imp 8218 89
imp 5592 8219
imp 5577 8220
imp 5562 8221
= 7269 5651
imp 8223 89
all 8224
imp 8225 89
+ 5656 7267
= 635 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8226 8232
imp 8233 89
imp 5645 8234
imp 5630 8235
imp 5615 8236
all 8237
= 289 5700
imp 8239 89
all 8240
imp 8241 89
+ 5705 287
= 806 8243
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 8242 8248
imp 8249 89
imp 5698 8250
imp 5683 8251
imp 5150 8252
all 8253
all 8254
spec 8255 17 1605
spec 8238 5 8256
spec 8222 1 8257
mp 1014 8258 1605
mp 271 8259 1605
mp 286 8260 1605
subst 5327 5329 5328 8207 8261
intro 8262
intro 8263
intro 8264
gen 8265
gen 8266
gen 8267
mp 1060 1605 8268
mp 795 8269 1605
intro 8270
mp 1062 5312 8271
intro 8272
mp 1065 5311 8273
intro 8274
mp 1068 8204 8275
intro 8276
mp 8202 8203 8277
intro 8278
intro 8279
mp 1020 1605 5746
intro 8281
dne 8282
mp 795 8280 8283
intro 8284
mp 1018 1605 1605
intro 8286
intro 8287
mp 1020 1605 8288
intro 8289
dne 8290
mp 1018 8285 8291
intro 8292
mp 1021 1605 1605
intro 8294
intro 8295
mp 1023 1605 8296
intro 8297
dne 8298
mp 1021 8293 8299
intro 8300
mp 1023 1605 5769
intro 8302
dne 8303
mp 248 8301 8304
intro 8305
mp 1024 1605 1605
intro 8307
intro 8308
mp 1026 1605 8309
intro 8310
dne 8311
mp 1024 8306 8312
intro 8313
mp 1026 1605 5784
intro 8315
dne 8316
mp 232 8314 8317
intro 8318
mp 1027 8319 1605
mp 8178 1605 8320
intro 8321
gen 8322
mp 1029 1605 8323
intro 8324
dne 8325
mp 1402 1605 8326
intro 8327
gen 8328
mp 1032 1605 8329
intro 8330
dne 8331
intro 8332
gen 8333
gen 8334
mp 1077 8164 8335
intro 8336
imp 1036 1009
all 8338
imp 1108 89
all 8340
imp 8341 89
ind 1036
spec 8340 51 1605
mp 326 8344 1605
intro 8345
mp 8342 8343 8346
spec 1009 1 1605
intro 8348
gen 8349
mp 8339 8347 8350
mp 1037 8337 8351
intro 8352
imp 1180 89
all 8354
imp 8355 89
imp 1009 8356
all 8357
imp 1138 89
all 8359
imp 8360 89
ind 1009
spec 8359 0 1605
mp 354 8363 1605
intro 8364
mp 8361 8362 8365
imp 5871 89
all 8367
imp 8368 89
* 1189 962
s 8370
+ 8371 1
= 8372 6044
imp 8373 89
all 8374
imp 8375 89
+ 6049 8370
= 17 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8376 8382
imp 8383 89
imp 8384 89
imp 6041 8385
imp 8386 89
imp 8387 89
imp 248 8388
imp 8389 89
imp 8390 89
imp 232 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 5144 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 1372 8405
spec 1005 5 1605
spec 8406 1 8407
mp 913 8408 1605
imp 6072 89
all 8410
imp 8411 89
* 168 13
spec 8410 8413 1605
mp 997 1605 1605
intro 8415
intro 8416
mp 999 1605 8417
intro 8418
dne 8419
mp 997 8414 8420
intro 8421
mp 8412 1605 8422
intro 8423
gen 8424
mp 1002 8409 8425
intro 8426
dne 8427
mp 8369 1605 8428
intro 8429
gen 8430
mp 1008 1605 8431
intro 8432
dne 8433
intro 8434
gen 8435
mp 8358 8366 8436
mp 1010 8353 8437
intro 8438
+ 112 262
* 1189 8440
s 8441
+ 8442 1
= 8443 6044
imp 8444 89
all 8445
imp 8446 89
+ 6049 8441
= 17 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8447 8453
imp 8454 89
imp 8455 89
imp 6041 8456
imp 8457 89
imp 8458 89
imp 248 8459
imp 8460 89
imp 8461 89
imp 232 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 5144 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
+ 112 628
* 874 8477
s 8478
+ 8479 1
= 8480 6271
imp 8481 89
all 8482
imp 8483 89
+ 6276 8478
= 17 8485
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 8484 8490
imp 8491 89
imp 8492 89
imp 6268 8493
imp 8494 89
imp 8495 89
imp 248 8496
imp 8497 89
imp 8498 89
imp 232 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 5211 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
= 781 6082
imp 8514 89
all 8515
imp 8516 89
+ 6087 112
= 17 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8517 8523
imp 8524 89
imp 8525 89
imp 6080 8526
imp 8527 89
imp 8528 89
imp 248 8529
imp 8530 89
imp 8531 89
imp 232 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
+ 112 635
* 952 8541
s 8542
+ 8543 1
= 8544 6311
imp 8545 89
all 8546
imp 8547 89
+ 6316 8542
= 17 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
imp 8556 89
imp 6308 8557
imp 8558 89
imp 8559 89
imp 248 8560
imp 8561 89
imp 8562 89
imp 232 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8540 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
spec 8575 1 1605
= 127 225
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 223 8583
imp 8584 89
= 127 241
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 239 8590
imp 8591 89
= 635 264
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 261 8597
imp 8598 89
= 635 279
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 277 8604
imp 8605 89
= 635 298
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 296 8611
imp 8612 89
imp 8606 8613
imp 8599 8614
imp 1184 8615
all 8616
all 8617
all 8618
= 169 1191
imp 8620 89
all 8621
imp 8622 89
+ 1196 17
= 127 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 8623 8629
imp 8630 89
imp 8631 89
imp 8619 8632
imp 8633 89
imp 8634 89
imp 8592 8635
imp 8636 89
imp 8637 89
imp 8585 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
spec 5209 17 1605
= 217 8011
imp 8645 89
all 8646
imp 8647 89
+ 8016 51
= 112 8649
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
imp 8648 8654
imp 8655 89
= 233 7875
imp 8657 89
all 8658
imp 8659 89
+ 7880 0
= 112 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8660 8666
imp 8667 89
= 169 515
imp 8669 89
all 8670
imp 8671 89
* 1 515
+ 8673 17
= 628 8674
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 8672 8679
imp 8680 89
* 250 262
s 8682
= 7 8683
imp 8684 89
all 8685
imp 8686 89
* 1 8683
+ 8688 5
= 628 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 8687 8694
imp 8695 89
* 290 262
s 8697
= 289 8698
imp 8699 89
all 8700
imp 8701 89
* 1 8698
+ 8703 287
= 628 8704
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
imp 8702 8709
imp 8710 89
imp 8696 8711
imp 8681 8712
imp 917 8713
all 8714
all 8715
all 8716
imp 8717 6894
imp 8718 89
imp 8719 89
imp 8668 8720
imp 8721 89
imp 8722 89
imp 8656 8723
imp 8724 89
spec 8641 5 1605
mp 8656 1605 1605
mp 8668 1605 1605
= 5558 1220
imp 8729 89
all 8730
imp 8731 89
* 677 628
s 8733
= 781 8734
imp 8735 89
all 8736
imp 8737 89
* 1 8734
+ 8739 112
= 635 8740
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 8738 8745
imp 8746 89
* 883 628
s 8748
= 7 8749
imp 8750 89
all 8751
imp 8752 89
* 1 8749
+ 8754 5
= 635 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8753 8760
imp 8761 89
* 1150 628
s 8763
= 7214 8764
imp 8765 89
all 8766
imp 8767 89
* 1 8764
+ 8769 7212
= 635 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8768 8775
imp 8776 89
imp 8762 8777
imp 8747 8778
imp 8732 8779
= 5611 5981
imp 8781 89
all 8782
imp 8783 89
* 679 635
s 8785
= 169 8786
imp 8787 89
all 8788
imp 8789 89
* 1 8786
+ 8791 17
= 806 8792
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 8790 8797
imp 8798 89
* 966 635
s 8800
= 7 8801
imp 8802 89
all 8803
imp 8804 89
* 1 8801
+ 8806 5
= 806 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8805 8812
imp 8813 89
* 967 635
s 8815
= 7269 8816
imp 8817 89
all 8818
imp 8819 89
* 1 8816
+ 8821 7267
= 806 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 8820 8827
imp 8828 89
imp 8814 8829
imp 8799 8830
imp 8784 8831
all 8832
* 249 806
s 8834
= 169 8835
imp 8836 89
all 8837
imp 8838 89
* 1 8835
+ 8840 17
= 839 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 8839 8846
imp 8847 89
* 250 806
s 8849
= 7 8850
imp 8851 89
all 8852
imp 8853 89
* 1 8850
+ 8855 5
= 839 8856
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 8854 8861
imp 8862 89
* 290 806
s 8864
= 289 8865
imp 8866 89
all 8867
imp 8868 89
* 1 8865
+ 8870 287
= 839 8871
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 8869 8876
imp 8877 89
imp 8863 8878
imp 8848 8879
imp 6115 8880
all 8881
all 8882
spec 8883 17 1605
spec 8833 5 8884
spec 8780 1 8885
+ 806 1
= 8887 952
imp 8888 89
all 8889
imp 8890 89
= 5558 839
imp 8892 89
all 8893
imp 8894 89
= 7347 5
imp 8896 89
all 8897
imp 8898 89
imp 8899 7364
imp 8895 8900
spec 7377 635 7379
spec 8901 874 8902
mp 917 8903 1605
spec 102 635 1605
mp 8891 8904 8905
mp 1311 8886 8906
mp 8681 8907 1605
mp 8696 8908 1605
intro 8909
intro 8910
intro 8911
gen 8912
gen 8913
gen 8914
mp 8717 1605 8915
mp 6893 8916 1605
intro 8917
mp 8719 8728 8918
intro 8919
mp 8722 8727 8920
intro 8921
mp 8725 8726 8922
intro 8923
mp 8643 8644 8924
intro 8925
mp 5211 1605 8926
= 169 6033
imp 8928 89
all 8929
imp 8930 89
imp 644 396
imp 8931 8932
all 8933
all 8934
imp 8935 89
imp 8492 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
= 169 6260
imp 8944 89
all 8945
imp 8946 89
imp 8947 816
all 8948
all 8949
imp 8950 89
imp 6324 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
* 677 2305
imp 848 396
imp 799 8961
all 8962
all 8963
imp 8964 89
imp 795 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
all 8973
= 1720 808
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 805 8979
imp 8980 89
imp 8981 396
imp 799 8982
all 8983
all 8984
imp 8985 89
imp 795 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
all 8994
all 8995
spec 831 17 1605
spec 8996 5 8997
spec 8974 883 8998
spec 8959 8960 8999
+ 127 635
* 952 9001
s 9002
+ 9003 1
= 9004 6311
imp 9005 89
all 9006
imp 9007 89
+ 6316 9002
= 17 9009
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 9008 9014
imp 9015 89
imp 9016 89
imp 6308 9017
imp 9018 89
imp 9019 89
imp 248 9020
imp 9021 89
imp 9022 89
imp 232 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 7293 307
all 9032
all 9033
all 9034
+ 262 806
* 1220 9036
s 9037
+ 9038 1
s 6033
* 9040 5
s 9041
= 9039 9042
imp 9043 89
all 9044
imp 9045 89
* 1 9042
+ 9047 9037
= 17 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9046 9053
imp 9054 89
imp 9055 89
imp 9035 9056
imp 9057 89
imp 9058 89
imp 248 9059
imp 9060 89
imp 9061 89
imp 232 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 6304 5285
all 9071
all 9072
all 9073
= 112 9009
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 9008 9079
imp 9080 89
imp 9081 89
imp 9074 9082
imp 9083 89
imp 9084 89
imp 5262 9085
imp 9086 89
imp 9087 89
imp 5255 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
spec 9068 5 1605
spec 9091 1 1605
s 2879
= 217 9096
imp 9097 89
all 9098
imp 9099 89
* 1 9096
+ 9101 51
= 262 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
= 233 1141
imp 9110 89
all 9111
imp 9112 89
= 233 953
imp 9114 89
all 9115
imp 9116 89
s 2882
= 7 9118
imp 9119 89
all 9120
imp 9121 89
* 1 9118
+ 9123 5
= 628 9124
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 9122 9129
imp 9130 89
imp 9131 8036
imp 9117 9132
spec 8934 0 1605
spec 9133 51 9134
spec 330 1189 1605
mp 9113 9135 9136
mp 9109 9137 1605
mp 232 1605 9138
* 216 127
s 9140
= 233 9141
imp 9142 89
all 9143
imp 9144 89
* 1 9141
+ 9146 0
= 262 9147
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 9145 9152
imp 9153 89
= 217 1141
imp 9155 89
all 9156
imp 9157 89
= 217 953
imp 9159 89
all 9160
imp 9161 89
* 216 262
s 9163
= 7 9164
imp 9165 89
all 9166
imp 9167 89
* 1 9164
+ 9169 5
= 628 9170
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
imp 9168 9175
imp 9176 89
imp 9177 7900
imp 9162 9178
spec 8934 51 1605
spec 9179 0 9180
= 233 874
imp 9182 89
all 9183
imp 9184 89
= 217 6
imp 9186 89
all 9187
imp 9188 89
imp 415 9189
spec 175 51 1605
spec 9190 1189 9191
spec 330 628 1605
mp 9185 9192 9193
mp 9158 9181 9194
mp 9154 9195 1605
mp 248 1605 9196
= 17 839
imp 9198 89
+ 290 1
= 9200 6260
imp 9201 89
all 9202
imp 9203 89
+ 1150 1
= 9205 6300
imp 9206 89
all 9207
imp 9208 89
* 1150 806
s 9210
= 7 9211
imp 9212 89
all 9213
imp 9214 89
* 1 9211
+ 9216 5
= 839 9217
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 9215 9222
imp 9223 89
imp 9224 5327
imp 9209 9225
= 169 7289
imp 9227 89
all 9228
imp 9229 89
* 168 839
s 9231
= 7 9232
imp 9233 89
all 9234
imp 9235 89
* 1 9232
+ 9237 5
= 1720 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9236 9243
imp 9244 89
imp 9245 644
imp 9230 9246
all 9247
spec 9248 7378 1605
spec 9226 5329 9249
= 9205 6
imp 9251 89
all 9252
imp 9253 89
imp 7364 9254
spec 175 7378 1605
spec 9255 1220 9256
mp 5985 9257 1605
mp 9204 9250 9258
= 5558 6111
imp 9260 89
all 9261
imp 9262 89
* 677 806
s 9264
= 781 9265
imp 9266 89
all 9267
imp 9268 89
* 1 9265
+ 9270 112
= 839 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9269 9276
imp 9277 89
* 883 806
s 9279
= 7 9280
imp 9281 89
all 9282
imp 9283 89
* 1 9280
+ 9285 5
= 839 9286
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 9284 9291
imp 9292 89
= 7214 9211
imp 9294 89
all 9295
imp 9296 89
+ 9216 7212
= 839 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 9297 9303
imp 9304 89
imp 9293 9305
imp 9278 9306
imp 9263 9307
= 5611 6208
imp 9309 89
all 9310
imp 9311 89
* 679 839
s 9313
= 169 9314
imp 9315 89
all 9316
imp 9317 89
* 1 9314
+ 9319 17
= 1720 9320
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 9318 9325
imp 9326 89
* 966 839
s 9328
= 7 9329
imp 9330 89
all 9331
imp 9332 89
* 1 9329
+ 9334 5
= 1720 9335
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 9333 9340
imp 9341 89
* 967 839
s 9343
= 7269 9344
imp 9345 89
all 9346
imp 9347 89
* 1 9344
+ 9349 7267
= 1720 9350
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
imp 9348 9355
imp 9356 89
imp 9342 9357
imp 9327 9358
imp 9312 9359
all 9360
* 249 1720
s 9362
= 169 9363
imp 9364 89
all 9365
imp 9366 89
* 1 9363
+ 9368 17
= 1928 9369
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
imp 9367 9374
imp 9375 89
* 250 1720
s 9377
= 7 9378
imp 9379 89
all 9380
imp 9381 89
* 1 9378
+ 9383 5
= 1928 9384
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
imp 9382 9389
imp 9390 89
* 290 1720
s 9392
= 289 9393
imp 9394 89
all 9395
imp 9396 89
* 1 9393
+ 9398 287
= 1928 9399
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 9397 9404
imp 9405 89
imp 9391 9406
imp 9376 9407
imp 6383 9408
all 9409
all 9410
spec 9411 17 1605
spec 9361 5 9412
spec 9308 1 9413
mp 5985 9414 1605
= 781 6260
imp 9416 89
all 9417
imp 9418 89
all 9248
s 6379
= 169 9421
imp 9422 89
all 9423
imp 9424 89
* 168 1720
s 9426
= 7 9427
imp 9428 89
all 9429
imp 9430 89
* 1 9427
+ 9432 5
= 1928 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9431 9438
imp 9439 89
imp 9440 815
imp 9425 9441
all 9442
all 9443
= 678 6300
imp 9445 89
all 9446
imp 9447 89
= 7 5564
imp 9449 89
all 9450
imp 9451 89
+ 5569 5
= 628 9453
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 9452 9458
imp 9459 89
= 7 9265
imp 9461 89
all 9462
imp 9463 89
+ 9270 5
= 839 9465
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9464 9470
imp 9471 89
imp 9460 9472
imp 9448 9473
imp 9444 9474
s 6600
= 169 9476
imp 9477 89
all 9478
imp 9479 89
* 168 1928
s 9481
= 7 9482
imp 9483 89
all 9484
imp 9485 89
* 1 9482
+ 9487 5
= 6169 9488
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 9486 9493
imp 9494 89
imp 9495 848
imp 9480 9496
all 9497
all 9498
imp 644 9245
imp 9230 9500
imp 9499 9501
all 9502
* 168 6169
s 9504
= 7 9505
imp 9506 89
all 9507
imp 9508 89
* 1 9505
+ 9510 5
= 6340 9511
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
imp 9509 9516
imp 9517 89
imp 9518 9245
imp 627 9519
all 9520
all 9521
imp 815 9440
imp 856 9523
imp 9522 9524
all 9525
all 9526
* 168 6340
s 9528
= 7 9529
imp 9530 89
all 9531
imp 9532 89
* 1 9529
+ 9534 5
= 6530 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9533 9540
imp 9541 89
= 1928 637
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 634 9547
imp 9548 89
imp 9542 9549
imp 627 9550
all 9551
all 9552
= 839 759
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 757 9558
imp 9559 89
imp 9560 9495
imp 856 9561
imp 9553 9562
all 9563
all 9564
all 9565
* 168 6530
s 9567
= 7 9568
imp 9569 89
all 9570
imp 9571 89
v n15
* 1 9568
+ 9574 5
= 9573 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9572 9580
imp 9581 89
imp 9582 644
imp 627 9583
all 9584
all 9585
imp 863 9518
imp 856 9587
imp 9586 9588
all 9589
all 9590
all 9591
all 9592
v n16
= 9594 841
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 838 9599
imp 9600 89
imp 9601 644
imp 627 9602
all 9603
all 9604
= 6530 637
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 634 9610
imp 9611 89
imp 863 9612
imp 856 9613
imp 9605 9614
all 9615
all 9616
all 9617
all 9618
all 9619
spec 872 635 1605
spec 9620 628 9621
spec 9593 127 9622
spec 9566 112 9623
spec 9527 6033 9624
spec 9503 17 9625
spec 9475 5 9626
mp 9420 9627 1605
= 781 250
imp 9629 89
all 9630
imp 9631 89
= 678 883
imp 9633 89
all 9634
imp 9635 89
imp 7364 1813
imp 9636 9637
spec 3406 7378 3407
spec 9638 6033 9639
spec 102 168 1605
mp 9632 9640 9641
mp 6264 9642 1605
mp 9419 9628 9643
mp 271 9644 1605
mp 5683 9415 9645
= 5558 6300
imp 9647 89
all 9648
imp 9649 89
imp 5592 9293
imp 9650 9651
imp 9444 9652
spec 9503 168 9625
spec 9653 1 9654
mp 9420 9655 1605
mp 6264 9656 1605
mp 286 9657 1605
mp 5698 9646 9658
mp 8250 9259 9659
intro 9660
= 781 1720
imp 9662 89
all 9663
imp 9664 89
= 5558 6
imp 9666 89
all 9667
imp 9668 89
imp 1813 9669
spec 175 168 1605
spec 9670 839 9671
= 113 1720
imp 9673 89
all 9674
imp 9675 89
imp 1656 1813
imp 751 9677
spec 210 17 1605
spec 9678 839 9679
= 781 5981
imp 9681 89
all 9682
imp 9683 89
imp 1846 751
spec 438 17 1605
spec 9685 839 9686
imp 9669 1813
spec 438 168 1605
spec 9688 1220 9689
mp 6264 9690 1605
mp 9684 9687 9691
mp 9676 9680 9692
mp 9199 9693 1605
mp 9665 9672 9694
mp 5985 9661 9695
mp 305 1605 9696
intro 9697
* 6 2109
s 9699
+ 9700 1
s 6
s 9702
* 9703 262
s 9704
= 9701 9705
imp 9706 89
all 9707
imp 9708 89
* 1 9705
+ 9710 9699
= 628 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9709 9716
imp 9717 89
subst 6687 17 839 1605 6755
* 6111 2202
s 9720
+ 9721 1
s 6300
* 9723 262
s 9724
= 9722 9725
imp 9726 89
all 9727
imp 9728 89
* 1 9725
+ 9730 9720
= 628 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9729 9736
imp 9737 89
* 5981 127
s 9739
= 169 9740
imp 9741 89
all 9742
imp 9743 89
* 1 9740
+ 9745 17
= 262 9746
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 9744 9751
imp 9752 89
= 1960 9740
imp 9754 89
all 9755
imp 9756 89
+ 9745 628
= 262 9758
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9757 9763
imp 9764 89
* 6111 262
s 9766
= 1973 9767
imp 9768 89
all 9769
imp 9770 89
* 1 9767
+ 9772 635
= 628 9773
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9771 9778
imp 9779 89
= 7 9767
imp 9781 89
all 9782
imp 9783 89
+ 9772 5
= 628 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9784 9790
imp 9791 89
imp 9792 6438
imp 9780 9793
* 6208 628
s 9795
= 169 9796
imp 9797 89
all 9798
imp 9799 89
* 1 9796
+ 9801 17
= 635 9802
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 9800 9807
imp 9808 89
= 7 9796
imp 9810 89
all 9811
imp 9812 89
+ 9801 5
= 635 9814
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 9813 9819
imp 9820 89
imp 9821 104
imp 9809 9822
all 9823
= 7 5670
imp 9825 89
all 9826
imp 9827 89
+ 5675 5
= 806 9829
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9828 9834
imp 9835 89
imp 9836 104
imp 5683 9837
all 9838
all 9839
= 839 264
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
imp 261 9845
imp 9846 89
= 839 733
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 732 9852
imp 9853 89
imp 9854 104
imp 9847 9855
all 9856
all 9857
all 9858
spec 746 127 1605
spec 9859 112 9860
spec 9840 839 9861
spec 9824 262 9862
spec 9794 5 9863
* 5981 635
s 9865
= 1960 9866
imp 9867 89
all 9868
imp 9869 89
* 1 9866
+ 9871 628
= 806 9872
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 9870 9877
imp 9878 89
= 7396 6260
imp 9880 89
all 9881
imp 9882 89
= 7430 6300
imp 9884 89
all 9885
imp 9886 89
* 6111 806
s 9888
= 7 9889
imp 9890 89
all 9891
imp 9892 89
* 1 9889
+ 9894 5
= 839 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9893 9900
imp 9901 89
imp 9902 9792
imp 9887 9903
spec 9248 839 1605
spec 9904 262 9905
= 7430 6111
imp 9907 89
all 9908
imp 9909 89
imp 7438 7438
imp 9910 9911
+ 6208 1
= 9913 17
imp 9914 89
all 9915
imp 9916 89
= 9913 5
imp 9918 89
all 9919
imp 9920 89
imp 108 9921
imp 9917 9922
all 9923
spec 125 1220 1605
spec 9924 1220 9925
spec 9912 6033 9926
spec 92 1220 1605
mp 7427 9927 9928
spec 102 1220 1605
mp 9883 9929 9930
mp 9883 9906 9931
mp 9879 9932 1605
mp 9765 9864 9933
s 1952
= 781 9935
imp 9936 89
all 9937
imp 9938 89
* 1 9935
+ 9940 112
= 628 9941
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 9939 9946
imp 9947 89
subst 9948 17 839 1605 1605
mp 9753 9934 9949
* 6111 2861
s 9951
+ 9952 1
= 9953 9725
imp 9954 89
all 9955
imp 9956 89
+ 9730 9951
= 628 9958
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 9957 9963
imp 9964 89
* 6260 127
s 9966
= 7 9967
imp 9968 89
all 9969
imp 9970 89
* 1 9967
+ 9972 5
= 262 9973
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
imp 9971 9978
imp 9979 89
= 7383 9967
imp 9981 89
all 9982
imp 9983 89
+ 9972 839
= 262 9985
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 9984 9990
imp 9991 89
* 6300 262
s 9993
= 7396 9994
imp 9995 89
all 9996
imp 9997 89
* 1 9994
+ 9999 1720
= 628 10000
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9998 10005
imp 10006 89
= 7 9994
imp 10008 89
all 10009
imp 10010 89
+ 9999 5
= 628 10012
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
imp 10011 10017
imp 10018 89
= 839 1
imp 10019 10020
imp 10007 10021
* 7289 628
s 10023
= 169 10024
imp 10025 89
all 10026
imp 10027 89
* 1 10024
+ 10029 17
= 635 10030
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
imp 10028 10035
imp 10036 89
= 7 10024
imp 10038 89
all 10039
imp 10040 89
+ 10029 5
= 635 10042
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 10041 10047
imp 10048 89
imp 10049 104
imp 10037 10050
all 10051
spec 9840 1220 9861
spec 10052 806 10053
spec 10022 1 10054
* 6260 635
s 10056
= 7383 10057
imp 10058 89
all 10059
imp 10060 89
* 1 10057
+ 10062 839
= 806 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
imp 10061 10068
imp 10069 89
+ 6260 1
= 10071 6260
imp 10072 89
all 10073
imp 10074 89
+ 6300 1
= 10076 6300
imp 10077 89
all 10078
imp 10079 89
* 6300 806
s 10081
= 7 10082
imp 10083 89
all 10084
imp 10085 89
* 1 10082
+ 10087 5
= 839 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10086 10093
imp 10094 89
imp 10095 10019
imp 10080 10096
spec 9248 1220 1605
spec 10097 806 10098
spec 92 6033 1605
mp 10075 10099 10100
mp 10070 10101 1605
mp 9992 10055 10102
* 9702 262
s 10104
= 169 10105
imp 10106 89
all 10107
imp 10108 89
* 1 10105
+ 10110 17
= 628 10111
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 10109 10116
imp 10117 89
subst 10118 17 839 1605 1605
mp 9980 10103 10119
subst 9965 806 1 10120 1605
subst 9738 262 5 9950 10121
subst 9718 839 17 9719 10122
mp 305 1605 10123
intro 10124
mp 9199 9698 10125
intro 10126
dne 10127
intro 10128
intro 10129
intro 10130
gen 10131
gen 10132
gen 10133
mp 6268 1605 10134
mp 8492 10135 1605
intro 10136
mp 8495 9197 10137
intro 10138
mp 8498 9139 10139
intro 10140
mp 8501 9095 10141
intro 10142
mp 9093 9094 10143
intro 10144
intro 10145
mp 8935 1605 1605
intro 10147
intro 10148
mp 8937 1605 10149
intro 10150
dne 10151
mp 8935 10146 10152
intro 10153
mp 8492 1605 1605
intro 10155
intro 10156
mp 8937 1605 10157
intro 10158
dne 10159
mp 8492 10154 10160
intro 10161
mp 8938 10162 1605
mp 9070 1605 10163
intro 10164
gen 10165
mp 8940 1605 10166
intro 10167
dne 10168
mp 9031 1605 10169
intro 10170
gen 10171
mp 8943 9000 10172
intro 10173
dne 10174
mp 8507 8927 10175
intro 10176
mp 8510 8578 10177
intro 10178
mp 8577 1605 10179
intro 10180
gen 10181
mp 6895 6909 10182
intro 10183
dne 10184
intro 10185
mp 898 1605 1605
intro 10187
intro 10188
mp 900 1605 10189
intro 10190
dne 10191
mp 898 10186 10192
intro 10193
mp 882 1605 1605
intro 10195
intro 10196
mp 900 1605 10197
intro 10198
dne 10199
mp 882 10194 10200
intro 10201
mp 901 1605 1605
intro 10203
intro 10204
mp 903 1605 10205
intro 10206
dne 10207
mp 901 10202 10208
intro 10209
mp 903 1605 5769
intro 10211
dne 10212
mp 248 10210 10213
intro 10214
mp 904 1605 1605
intro 10216
intro 10217
mp 906 1605 10218
intro 10219
dne 10220
mp 904 10215 10221
intro 10222
mp 906 1605 5784
intro 10224
dne 10225
mp 232 10223 10226
intro 10227
mp 907 10228 1605
mp 8513 1605 10229
intro 10230
gen 10231
mp 909 1605 10232
intro 10233
dne 10234
mp 8476 1605 10235
intro 10236
gen 10237
mp 912 1605 10238
intro 10239
dne 10240
intro 10241
gen 10242
gen 10243
mp 1006 8439 10244
intro 10245
imp 9836 89
all 10247
imp 848 89
all 10249
imp 10250 89
= 1720 389
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 378 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
all 10261
spec 406 628 1605
spec 10262 262 10263
spec 10251 5 10264
= 7 515
imp 10266 89
all 10267
imp 10268 89
+ 8673 5
= 628 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 10269 10275
imp 10276 89
= 169 8734
imp 10278 89
all 10279
imp 10280 89
+ 8739 17
= 635 10282
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 10281 10287
imp 10288 89
= 7 8734
imp 10290 89
all 10291
imp 10292 89
+ 8739 5
= 635 10294
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 10293 10299
imp 10300 89
imp 10301 104
imp 10289 10302
= 7 8786
imp 10304 89
all 10305
imp 10306 89
+ 8791 5
= 806 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10307 10313
imp 10314 89
imp 10315 104
imp 8799 10316
all 10317
= 7 8835
imp 10319 89
all 10320
imp 10321 89
+ 8840 5
= 839 10323
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 10322 10328
imp 10329 89
imp 10330 104
imp 8848 10331
all 10332
all 10333
= 1720 264
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
imp 261 10339
imp 10340 89
= 1720 733
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
imp 732 10346
imp 10347 89
imp 10348 104
imp 10341 10349
all 10350
all 10351
all 10352
spec 746 262 1605
spec 10353 127 10354
spec 10334 17 10355
spec 10318 1 10356
spec 10303 5 10357
= 781 127
imp 10359 89
all 10360
imp 10361 89
= 678 262
imp 10363 89
all 10364
imp 10365 89
imp 9472 10301
imp 10366 10367
imp 9245 815
imp 799 10369
all 10370
spec 10371 17 1605
spec 10368 1 10372
mp 10362 10373 1605
mp 9836 10374 1605
mp 10277 10358 10375
mp 8681 10376 1605
subst 9472 1 5 10377 1605
mp 5683 1605 10378
intro 10379
gen 10380
mp 10248 10265 10381
intro 10382
dne 10383
intro 10384
intro 10385
intro 10386
gen 10387
gen 10388
gen 10389
gen 10390
gen 10391
gen 10392
gen 10393
mp 873 10246 10394
intro 10395
imp 495 454
imp 415 10397
all 10398
+ 4090 1
= 10400 5
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 10399 10405
imp 10406 89
imp 10407 89
imp 415 10408
imp 10409 89
imp 10410 89
all 10411
+ 4109 1
= 10413 5
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
imp 457 10418
imp 10419 89
imp 10420 89
imp 415 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
spec 467 113 1605
spec 10426 5 10427
= 169 635
imp 10429 89
all 10430
imp 10431 89
imp 10432 8961
all 10433
all 10434
imp 10435 89
imp 1288 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 815 766
imp 799 10445
all 10446
all 10447
imp 10448 89
all 10449
= 8 262
imp 10451 89
all 10452
imp 10453 89
imp 10454 454
imp 415 10455
all 10456
imp 848 766
imp 10432 10458
all 10459
all 10460
imp 10461 89
all 10462
imp 10463 89
imp 1872 10464
imp 10457 10465
imp 415 10466
= 2597 5
imp 10468 89
all 10469
imp 10470 89
imp 9245 766
imp 627 10472
all 10473
all 10474
imp 10475 89
all 10476
imp 10477 89
imp 10471 10478
imp 457 10479
imp 415 10480
all 10481
= 8887 5
imp 10483 89
all 10484
imp 10485 89
imp 9549 766
imp 627 10487
all 10488
all 10489
imp 10490 89
all 10491
imp 10492 89
imp 10486 10493
imp 457 10494
imp 415 10495
all 10496
all 10497
spec 779 127 1605
spec 10498 112 10499
spec 10482 17 10500
spec 10467 1 10501
mp 415 10502 1605
mp 10399 10503 1605
= 1863 4090
imp 10505 89
all 10506
imp 10507 89
= 1868 4109
imp 10509 89
all 10510
imp 10511 89
imp 10417 1872
imp 10512 10513
= 2597 17
imp 10515 89
all 10516
imp 10517 89
imp 108 10471
imp 10518 10519
all 10520
spec 125 127 1605
spec 10521 1445 10522
spec 10514 1 10523
= 1445 1445
spec 10506 5 1605
refl 1445
law 10527
mp 10525 10526 10528
intro 10529
mp 10508 10524 10530
mp 10404 10531 1605
mp 4262 10504 10532
= 169 806
imp 10534 89
all 10535
imp 10536 89
imp 9245 396
imp 10537 10538
all 10539
all 10540
imp 10541 89
imp 5102 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
s 1421
= 678 10551
imp 10552 89
all 10553
imp 10554 89
* 1 10551
+ 10556 127
= 5 10557
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 10555 10562
imp 10563 89
= 7 512
imp 10565 89
all 10566
imp 10567 89
* 1 512
+ 10569 5
= 127 10570
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
imp 10568 10575
imp 10576 89
= 112 10570
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10568 10582
imp 10583 89
imp 10577 10584
imp 10432 10585
all 10586
all 10587
imp 10588 89
imp 10564 10589
imp 10590 89
imp 10591 89
all 10592
imp 10454 547
imp 415 10594
all 10595
imp 1876 613
imp 415 10597
all 10598
s 2725
= 169 10600
imp 10601 89
all 10602
imp 10603 89
* 1 10600
+ 10605 17
= 5 10606
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
imp 10604 10611
imp 10612 89
= 262 637
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 634 10618
imp 10619 89
imp 10620 651
imp 10537 10621
all 10622
all 10623
imp 10624 89
imp 10613 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 450 10630
imp 10599 10631
imp 609 10632
imp 450 499
imp 415 10634
all 10635
= 5 8674
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 8672 10641
imp 10642 89
= 628 808
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 805 10648
imp 10649 89
= 112 808
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 805 10655
imp 10656 89
imp 10650 10657
imp 627 10658
all 10659
all 10660
imp 10661 89
imp 10643 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 495 10667
imp 10636 10668
imp 491 10669
all 10670
spec 667 1 1605
spec 666 5 10672
spec 10671 112 10673
spec 10633 17 10674
mp 411 10675 1605
mp 10596 10676 1605
= 10413 17
imp 10678 89
all 10679
imp 10680 89
= 113 4109
imp 10682 89
all 10683
imp 10684 89
+ 635 127
= 128 10686
imp 10687 89
all 10688
imp 10689 89
+ 10686 1
= 10691 5
imp 10692 89
all 10693
imp 10694 89
imp 10695 751
imp 10690 10696
= 1863 17
imp 10698 89
all 10699
imp 10700 89
imp 108 4262
imp 10701 10702
all 10703
spec 125 17 1605
spec 10704 4090 10705
spec 10697 5 10706
+ 17 262
= 10708 4090
spec 10683 262 1605
spec 2306 262 2307
mp 10709 10710 10711
intro 10712
mp 10685 10707 10713
mp 10681 10714 1605
mp 117 10677 10715
= 1960 5156
imp 10717 89
all 10718
imp 10719 89
+ 5161 628
= 17 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 10720 10726
imp 10727 89
= 169 839
imp 10729 89
all 10730
imp 10731 89
imp 9440 396
imp 10732 10733
all 10734
all 10735
imp 10736 89
imp 10728 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
spec 10743 1 1605
imp 848 10584
imp 10432 10747
all 10748
all 10749
imp 10750 89
imp 10564 10751
imp 10752 89
spec 10545 17 1605
mp 10564 1605 1605
= 781 806
imp 10756 89
all 10757
imp 10758 89
= 262 7638
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
imp 7637 10764
imp 10765 89
= 127 7638
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 7637 10771
imp 10772 89
imp 10766 10773
imp 10759 10774
= 262 808
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 805 10780
imp 10781 89
imp 10650 10782
imp 10732 10783
all 10784
spec 10785 5 1605
spec 10775 1 10786
mp 10432 10787 1605
= 7 7295
imp 10789 89
all 10790
imp 10791 89
+ 7300 5
= 1720 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 10792 10798
imp 10799 89
imp 10800 10766
imp 10759 10801
imp 9440 10650
imp 10732 10803
all 10804
spec 10805 5 1605
spec 10802 1 10806
mp 10432 10807 1605
mp 848 10808 1605
mp 10577 10788 10809
intro 10810
intro 10811
gen 10812
gen 10813
mp 10750 10755 10814
intro 10815
mp 10753 10754 10816
intro 10817
mp 10547 10746 10818
intro 10819
intro 10820
mp 10588 1605 1605
intro 10822
intro 10823
mp 10590 1605 10824
intro 10825
dne 10826
mp 10588 10821 10827
intro 10828
intro 10755
intro 10830
mp 10590 1605 10831
intro 10832
dne 10833
mp 10564 10829 10834
intro 10835
mp 10591 10836 1605
mp 10745 1605 10837
intro 10838
gen 10839
mp 10593 10716 10840
intro 10841
dne 10842
mp 10550 1605 10843
intro 10844
gen 10845
mp 10450 10533 10846
intro 10847
dne 10848
intro 10849
mp 10404 1605 1605
intro 10851
intro 10852
mp 10406 1605 10853
intro 10854
dne 10855
mp 10404 10850 10856
intro 10857
mp 10399 1605 1605
intro 10859
intro 10860
mp 10406 1605 10861
intro 10862
dne 10863
mp 10399 10858 10864
intro 10865
mp 10407 1605 1605
intro 10867
intro 10868
mp 10409 1605 10869
intro 10870
dne 10871
mp 10407 10866 10872
intro 10873
mp 415 1605 1605
intro 10875
intro 10876
mp 10409 1605 10877
intro 10878
dne 10879
mp 415 10874 10880
intro 10881
mp 10410 10882 1605
mp 10444 1605 10883
intro 10884
gen 10885
mp 10412 10428 10886
intro 10887
dne 10888
gen 10889
gen 10890
gen 10891
gen 10892
mp 832 10396 10893
intro 10894
imp 815 10584
imp 4261 10896
all 10897
all 10898
imp 10899 89
all 10900
imp 10901 89
imp 450 10902
all 10903
= 25 17
imp 10905 89
all 10906
imp 10907 89
spec 10903 5 1605
spec 92 5 1605
mp 10908 10909 10910
intro 10911
= 169 677
imp 10913 89
all 10914
imp 10915 89
imp 10916 10896
all 10917
all 10918
imp 10919 89
all 10920
imp 10921 89
imp 554 10922
imp 10903 10923
all 10924
= 2 17
imp 10926 89
all 10927
imp 10928 89
imp 2140 767
all 10930
all 10931
imp 10932 89
all 10933
imp 10934 89
imp 10929 10935
ind 10903
= 628 10570
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 10568 10942
imp 10943 89
= 0 389
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 378 10949
imp 10950 89
imp 10944 10951
imp 2140 10952
all 10953
all 10954
spec 10933 0 1605
= 169 17
imp 10957 89
all 10958
imp 10959 89
spec 181 5 1605
= 781 0
imp 10962 89
all 10963
imp 10964 89
imp 97 2042
imp 10965 10966
spec 3311 0 3312
spec 10967 5 10968
mp 2140 10969 1605
spec 97 5 1605
mp 10929 10970 10971
mp 10960 10961 10972
intro 10973
dne 10974
intro 10975
intro 10976
gen 10977
gen 10978
mp 10955 10956 10979
intro 10980
intro 10981
mp 10936 10937 10982
mp 450 1605 1605
imp 848 651
imp 1410 10985
all 10986
all 10987
imp 10988 89
all 10989
imp 10990 89
imp 7645 89
all 10992
imp 815 89
all 10994
imp 10995 89
= 839 389
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 378 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
all 11006
spec 406 262 1605
spec 11007 127 11008
spec 10996 5 11009
imp 9245 10657
imp 1502 11011
all 11012
all 11013
imp 11014 89
all 11015
imp 11016 89
= 169 5564
imp 11018 89
all 11019
imp 11020 89
+ 5569 17
= 5 11022
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
imp 11021 11027
imp 11028 89
imp 10782 10657
imp 799 11030
all 11031
all 11032
imp 11033 89
imp 11029 11034
imp 11035 89
imp 11036 89
all 11037
= 59 628
imp 11039 89
all 11040
imp 11041 89
imp 10454 11042
imp 415 11043
all 11044
= 5 5623
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 5621 11050
imp 11051 89
= 628 841
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 838 11057
imp 11058 89
= 112 841
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 838 11064
imp 11065 89
imp 11059 11066
imp 10432 11067
all 11068
all 11069
imp 11070 89
imp 11052 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 10454 11076
imp 11045 11077
imp 1800 11078
= 233 628
imp 11080 89
all 11081
imp 11082 89
= 59 635
imp 11084 89
all 11085
imp 11086 89
imp 450 11087
imp 415 11088
all 11089
= 5 5676
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 5674 11095
imp 11096 89
= 635 9238
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 9236 11102
imp 11103 89
= 112 9238
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 9236 11109
imp 11110 89
imp 11104 11111
imp 627 11112
all 11113
all 11114
imp 11115 89
imp 11097 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 1876 11121
imp 11090 11122
imp 11083 11123
all 11124
= 806 637
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 634 11130
imp 11131 89
imp 11132 651
imp 627 11133
all 11134
all 11135
imp 11136 89
imp 623 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 450 11142
imp 616 11143
imp 609 11144
all 11145
all 11146
spec 667 5 1605
spec 11147 112 11148
spec 11125 17 11149
spec 11079 1 11150
mp 491 11151 1605
= 8 635
imp 11153 89
all 11154
imp 11155 89
imp 11156 11042
imp 415 11157
spec 11158 1 1605
mp 415 11159 1605
= 128 628
imp 11161 89
all 11162
imp 11163 89
= 25 262
imp 11165 89
all 11166
imp 11167 89
imp 4262 108
imp 11168 11169
spec 125 1 1605
spec 124 112 11171
spec 11170 262 11172
mp 495 11173 1605
mp 11164 11174 1605
mp 1876 11160 11175
intro 11176
intro 11177
gen 11178
mp 502 11152 11179
= 2597 127
imp 11181 89
all 11182
imp 11183 89
= 25 806
imp 11185 89
all 11186
imp 11187 89
imp 10486 108
imp 11188 11189
spec 124 628 11171
spec 11190 112 11191
= 7 7183
imp 11193 89
all 11194
imp 11195 89
+ 7188 5
= 806 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 11196 11202
imp 11203 89
= 8 806
imp 11205 89
all 11206
imp 11207 89
imp 11204 11208
= 8 839
imp 11210 89
all 11211
imp 11212 89
imp 848 11213
all 11214
= 8 1720
imp 11216 89
all 11217
imp 11218 89
imp 10258 11219
all 11220
all 11221
spec 672 628 1605
spec 11222 262 11223
spec 11215 17 11224
spec 11209 1 11225
mp 7645 11226 1605
mp 11156 11192 11227
mp 11184 11228 1605
mp 495 11180 11229
imp 9440 11066
imp 2513 11231
all 11232
all 11233
imp 11234 89
all 11235
imp 11236 89
spec 11235 1 1605
= 5 262
imp 11239 89
= 781 635
imp 11241 89
all 11242
imp 11243 89
= 628 10323
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 10322 11249
imp 11250 89
= 127 10323
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 10322 11256
imp 11257 89
imp 11251 11258
imp 11244 11259
= 262 9238
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
imp 9236 11265
imp 11266 89
imp 11104 11267
imp 10537 11268
all 11269
spec 11270 5 1605
spec 11260 1 11271
mp 799 11272 1605
= 7 9363
imp 11274 89
all 11275
imp 11276 89
+ 9368 5
= 1928 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 11277 11283
imp 11284 89
imp 11285 11251
imp 11244 11286
imp 9495 11104
imp 10537 11288
all 11289
spec 11290 5 1605
spec 11287 1 11291
mp 799 11292 1605
mp 9245 11293 1605
mp 10782 11273 11294
intro 11295
= 25 628
imp 11297 89
all 11298
imp 11299 89
imp 1555 2042
imp 121 11301
spec 210 5 1605
spec 11302 262 11303
= 781 6
imp 11305 89
all 11306
imp 11307 89
imp 11308 121
spec 438 5 1605
spec 11309 262 11310
mp 1502 11311 1605
mp 11300 11304 11312
mp 11240 11313 1605
mp 799 11296 11314
mp 10657 1605 11315
intro 11316
* 6 806
s 11318
= 169 11319
imp 11320 89
all 11321
imp 11322 89
* 1 11319
+ 11324 17
= 127 11325
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 11323 11330
imp 11331 89
subst 3328 5 262 1605 3334
* 1189 839
s 11334
= 7 11335
imp 11336 89
all 11337
imp 11338 89
* 1 11335
+ 11340 5
= 1720 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 11339 11346
imp 11347 89
* 874 806
s 11349
= 7 11350
imp 11351 89
all 11352
imp 11353 89
* 1 11350
+ 11355 5
= 127 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11354 11361
imp 11362 89
= 678 11335
imp 11364 89
all 11365
imp 11366 89
+ 11340 127
= 1720 11368
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 11367 11373
imp 11374 89
* 874 1720
s 11376
= 1661 11377
imp 11378 89
all 11379
imp 11380 89
* 1 11377
+ 11382 262
= 1928 11383
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 11381 11388
imp 11389 89
= 7 11377
imp 11391 89
all 11392
imp 11393 89
+ 11382 5
= 1928 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 11394 11400
imp 11401 89
imp 11402 1684
imp 11390 11403
* 952 1928
s 11405
= 169 11406
imp 11407 89
all 11408
imp 11409 89
* 1 11406
+ 11411 17
= 6169 11412
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
imp 11410 11417
imp 11418 89
= 7 11406
imp 11420 89
all 11421
imp 11422 89
+ 11411 5
= 6169 11424
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 11423 11429
imp 11430 89
imp 11431 104
imp 11419 11432
all 11433
* 249 6169
s 11435
= 169 11436
imp 11437 89
all 11438
imp 11439 89
* 1 11436
+ 11441 17
= 6340 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11440 11447
imp 11448 89
= 7 11436
imp 11450 89
all 11451
imp 11452 89
+ 11441 5
= 6340 11454
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
imp 11453 11459
imp 11460 89
imp 11461 104
imp 11449 11462
all 11463
all 11464
= 6530 264
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 261 11470
imp 11471 89
= 6530 733
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 732 11477
imp 11478 89
imp 11479 104
imp 11472 11480
all 11481
all 11482
all 11483
spec 746 839 1605
spec 11484 806 11485
spec 11465 262 11486
spec 11434 112 11487
spec 11404 1 11488
mp 11375 11489 1605
mp 11348 11490 1605
subst 11363 112 1 11491 1605
intro 11492
* 6 1720
s 11494
= 169 11495
imp 11496 89
all 11497
imp 11498 89
* 1 11495
+ 11500 17
= 1928 11501
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 11499 11506
imp 11507 89
= 1 628
refl 262
law 11510
subst 11509 262 5 11333 11511
subst 11508 5 262 11512 1605
mp 11348 11493 11513
subst 11332 262 5 11333 11514
mp 10657 1605 11515
intro 11516
mp 11240 11317 11517
intro 11518
dne 11519
intro 11520
intro 11521
gen 11522
gen 11523
mp 11014 11238 11524
intro 11525
intro 11526
mp 11033 1605 1605
intro 11528
intro 11529
mp 11035 1605 11530
intro 11531
dne 11532
mp 11033 11527 11533
intro 11534
mp 11029 1605 1605
intro 11536
intro 11537
mp 11035 1605 11538
intro 11539
dne 11540
mp 11029 11535 11541
intro 11542
mp 11036 11543 1605
mp 11237 1605 11544
intro 11545
gen 11546
mp 11038 11230 11547
intro 11548
dne 11549
mp 11017 1605 11550
intro 11551
gen 11552
mp 10993 11010 11553
intro 11554
dne 11555
mp 10991 1605 11556
intro 11557
gen 11558
mp 10901 10984 11559
intro 11560
dne 11561
intro 11562
= 25 168
imp 11564 89
all 11565
imp 11566 89
imp 186 108
imp 11567 11568
spec 124 193 11171
spec 11569 17 11570
spec 102 1 1605
mp 102 11571 11572
mp 554 11573 1605
mp 450 11563 11574
intro 11575
intro 11576
gen 11577
mp 10925 10983 11578
mp 10904 10912 11579
intro 11580
intro 11581
intro 11582
gen 11583
gen 11584
gen 11585
gen 11586
mp 780 10895 11587
intro 11588
+ 586 5
= 11590 262
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 732 11595
imp 11596 89
+ 586 17
= 11598 262
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
imp 261 11603
imp 11604 89
* 5564 1
+ 11606 112
= 11607 628
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 5568 11612
imp 11613 89
+ 11606 5
= 11615 628
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 9452 11620
imp 11621 89
imp 11622 1554
imp 11614 11623
* 5617 1
+ 11625 17
= 11626 635
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 5621 11631
imp 11632 89
= 7 5617
imp 11634 89
all 11635
imp 11636 89
+ 11625 5
= 11638 635
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 11637 11643
imp 11644 89
imp 11645 104
imp 11633 11646
all 11647
= 703 806
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
imp 702 11653
imp 11654 89
= 360 806
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 358 11660
imp 11661 89
imp 11662 104
imp 11655 11663
all 11664
all 11665
spec 722 127 1605
spec 11666 373 11667
spec 11648 5 11668
spec 11624 1 11669
imp 9460 11622
* 630 1
+ 11672 5
= 11673 635
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
imp 634 11678
imp 11679 89
imp 644 11680
all 11681
= 806 389
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 378 11687
imp 11688 89
= 380 806
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
imp 378 11694
imp 11695 89
imp 11689 11696
all 11697
all 11698
spec 727 127 1605
spec 11699 112 11700
spec 11682 17 11701
spec 11671 5 11702
mp 271 11703 1605
mp 11605 11670 11704
spec 11671 1 11702
mp 740 11706 1605
mp 11597 11705 11707
intro 11708
intro 11709
gen 11710
gen 11711
gen 11712
gen 11713
gen 11714
mp 747 11589 11715
intro 11716
mp 378 1605 1605
intro 11718
intro 11719
mp 395 1605 11720
intro 11721
dne 11722
mp 378 1605 11723
mp 393 1605 1605
intro 11725
intro 11726
mp 395 1605 11727
intro 11728
dne 11729
spec 11600 1 1605
* 257 5
+ 11732 17
= 11733 1
subst 2008 127 389 1605 2010
= 11733 42
= 586 263
spec 66 374 1605
spec 11737 1 11738
refl 380
law 11740
subst 11736 379 388 11739 11741
subst 11734 389 127 11735 11742
mp 381 11731 11743
intro 11744
mp 11602 1605 11745
intro 11746
gen 11747
mp 392 11730 11748
intro 11749
dne 11750
mp 384 11724 11751
intro 11752
intro 11753
gen 11754
gen 11755
gen 11756
gen 11757
mp 728 11717 11758
intro 11759
imp 689 89
all 11761
+ 684 17
= 685 11763
= 1995 2305
imp 11765 6436
spec 2001 17 2002
spec 11766 684 11767
+ 5646 127
= 11769 1
* 679 1
+ 11771 112
+ 5646 112
= 11772 11773
imp 450 1554
imp 121 11775
spec 214 5 1605
spec 11776 1 11777
= 781 679
imp 11779 89
all 11780
imp 11781 89
= 678 1189
imp 11783 89
all 11784
imp 11785 89
+ 922 112
= 11787 628
+ 11771 127
= 11789 628
imp 11790 204
imp 11788 11791
imp 11786 11792
= 1661 874
imp 11794 89
all 11795
imp 11796 89
+ 1190 127
= 11798 635
* 1189 1
+ 11800 262
= 11801 635
imp 11802 204
imp 11799 11803
imp 11797 11804
all 11805
= 1960 952
imp 11807 89
all 11808
imp 11809 89
+ 5155 262
= 11811 806
* 874 1
+ 11813 17
= 11814 806
imp 11815 204
imp 11812 11816
imp 11810 11817
all 11818
all 11819
= 678 1220
imp 11821 89
all 11822
imp 11823 89
+ 6081 112
= 11825 839
* 952 1
+ 11827 17
= 11828 839
imp 11829 204
imp 11826 11830
imp 11824 11831
all 11832
all 11833
all 11834
all 1927
spec 697 262 1605
spec 11836 127 11837
spec 11835 17 11838
spec 11820 112 11839
spec 11806 1 11840
spec 11793 5 11841
mp 11782 11842 1605
mp 689 11843 1605
mp 686 11844 1605
mp 108 11778 11845
= 1661 1189
imp 11847 89
all 11848
imp 11849 89
= 11769 628
= 11772 628
imp 11852 450
imp 11851 11853
imp 11850 11854
= 1960 874
imp 11856 89
all 11857
imp 11858 89
+ 1190 262
= 11860 635
+ 11800 127
= 11862 635
imp 11863 204
imp 11861 11864
imp 11859 11865
all 11866
= 1973 952
imp 11868 89
all 11869
imp 11870 89
+ 5155 628
= 11872 806
imp 11873 11816
imp 11871 11874
all 11875
all 11876
spec 11835 112 11838
spec 11877 17 11878
spec 11867 5 11879
spec 11855 1 11880
mp 683 11881 1605
mp 686 11882 1605
mp 689 11883 1605
mp 204 11846 11884
subst 3328 5 1 11885 3334
subst 5947 1 5 11886 5951
refl 11763
law 11888
subst 11774 5 1 11887 11889
= 1 11787
refl 688
law 11892
subst 11891 688 262 1605 11893
subst 6438 688 11763 11890 11894
subst 11770 262 11763 11895 1605
mp 11764 11768 11896
mp 6168 1605 11897
intro 11898
gen 11899
mp 11762 1605 11900
intro 11901
dne 11902
mp 37 1605 11903
intro 11904
gen 11905
mp 706 1605 11906
intro 11907
dne 11908
intro 11909
mp 714 1605 1605
intro 11911
intro 11912
mp 716 1605 11913
intro 11914
dne 11915
mp 714 11910 11916
intro 11917
mp 358 1605 1605
intro 11919
intro 11920
mp 716 1605 11921
intro 11922
dne 11923
mp 358 11918 11924
intro 11925
mp 717 11926 1605
intro 11927
mp 707 1605 1605
intro 11929
intro 11930
mp 709 1605 11931
intro 11932
dne 11933
mp 707 11928 11934
intro 11935
intro 3965
intro 11937
mp 709 1605 11938
intro 11939
dne 11940
mp 702 11936 11941
intro 11942
mp 710 11943 1605
intro 11944
intro 11945
gen 11946
gen 11947
gen 11948
gen 11949
mp 723 11760 11950
intro 11951
s 11769
+ 11953 1
= 11954 11769
imp 11955 89
all 11956
imp 11957 89
spec 181 685 1605
+ 11787 1
= 11960 11769
imp 11961 89
all 11962
imp 11963 89
= 11954 11787
imp 11965 89
all 11966
imp 11967 89
+ 7151 262
s 11969
+ 11970 1
* 1189 17
+ 11972 127
= 11971 11973
imp 11974 89
all 11975
imp 11976 89
+ 11973 1
= 11978 5
imp 11979 89
all 11980
imp 11981 89
= 11971 5
imp 11983 89
all 11984
imp 11985 89
imp 11982 11986
imp 11977 11987
+ 7678 628
s 11989
+ 11990 1
= 11991 17
imp 11992 89
all 11993
imp 11994 89
= 11991 5
imp 11996 89
all 11997
imp 11998 89
imp 108 11999
imp 11995 12000
all 12001
s 685
spec 125 12003 1605
spec 12002 688 12004
spec 11988 685 12005
+ 5646 679
+ 12007 1
= 12008 11787
imp 12009 89
all 12010
imp 12011 89
= 11954 12007
imp 12013 89
all 12014
imp 12015 89
+ 7151 1189
= 11971 12017
imp 12018 89
all 12019
imp 12020 89
+ 12017 1
= 12022 5
imp 12023 89
all 12024
imp 12025 89
imp 12026 11986
imp 12021 12027
+ 684 677
spec 12002 12029 12004
spec 12028 688 12030
+ 5646 677
+ 12032 1
= 12033 12007
imp 12034 89
all 12035
imp 12036 89
= 11954 12032
imp 12038 89
all 12039
imp 12040 89
+ 7151 679
= 11971 12042
imp 12043 89
all 12044
imp 12045 89
+ 12042 1
= 12047 5
imp 12048 89
all 12049
imp 12050 89
imp 12051 11986
imp 12046 12052
+ 684 249
spec 12002 12054 12004
spec 12053 12029 12055
= 12003 12054
= 11953 1
imp 12058 11986
spec 110 12003 1605
spec 12059 12054 12060
= 1 12032
addS 684 112
law 12063
refl 12054
law 12065
subst 12062 12054 12003 12064 12066
mp 12057 12061 12067
mp 12041 12056 12068
+ 5646 1
= 12070 5646
imp 12071 89
all 12072
imp 12073 89
+ 7151 1
= 12075 7151
imp 12076 89
all 12077
imp 12078 89
+ 7151 5
= 12047 12080
imp 12081 89
all 12082
imp 12083 89
imp 2071 12084
imp 12079 12085
+ 7678 1
= 12087 7678
imp 12088 89
all 12089
imp 12090 89
+ 7678 17
+ 12092 1
+ 7678 5
= 12093 12094
imp 12095 89
all 12096
imp 12097 89
imp 108 12098
imp 12091 12099
all 12100
+ 7731 1
= 12102 112
imp 12103 89
all 12104
imp 12105 89
+ 7731 17
+ 12107 1
= 12108 135
imp 12109 89
all 12110
imp 12111 89
imp 108 12112
imp 12106 12113
all 12114
all 12115
spec 144 684 1605
spec 12116 684 12117
spec 12101 249 12118
spec 12086 677 12119
spec 92 684 1605
mp 12074 12120 12121
mp 683 12122 1605
mp 12037 12069 12123
mp 12016 12031 12124
+ 922 1
= 12126 11787
imp 12127 89
all 12128
imp 12129 89
= 12008 922
imp 12131 89
all 12132
imp 12133 89
= 12022 11972
imp 12135 89
all 12136
imp 12137 89
+ 11972 1
= 12139 5
imp 12140 89
all 12141
imp 12142 89
imp 12143 12026
imp 12138 12144
+ 7678 874
+ 12146 1
= 12147 17
imp 12148 89
all 12149
imp 12150 89
= 12147 5
imp 12152 89
all 12153
imp 12154 89
imp 108 12155
imp 12151 12156
all 12157
spec 125 12029 1605
spec 12158 687 12159
spec 12145 688 12160
* 679 168
+ 12162 1
= 12163 922
imp 12164 89
all 12165
imp 12166 89
= 12008 12162
imp 12168 89
all 12169
imp 12170 89
* 1189 249
= 12022 12172
imp 12173 89
all 12174
imp 12175 89
+ 12172 1
= 12177 5
imp 12178 89
all 12179
imp 12180 89
imp 12181 12026
imp 12176 12182
* 677 6
spec 12158 12184 12159
spec 12183 687 12185
= 12029 12184
= 12007 1
imp 12188 12026
spec 110 12029 1605
spec 12189 12184 12190
= 1 12162
mulS 677 5
law 12193
refl 12184
law 12195
subst 12192 12184 12029 12194 12196
mp 12187 12191 12197
mp 12171 12186 12198
= 1661 679
imp 12200 89
all 12201
imp 12202 89
= 1960 1189
imp 12204 89
all 12205
imp 12206 89
= 12177 1190
imp 12208 89
all 12209
imp 12210 89
imp 2042 12211
imp 12207 12212
= 1973 874
imp 12214 89
all 12215
imp 12216 89
* 874 17
+ 12218 1
= 12219 5155
imp 12220 89
all 12221
imp 12222 89
imp 108 12223
imp 12217 12224
all 12225
= 2669 112
imp 12227 89
all 12228
imp 12229 89
* 952 17
+ 12231 1
= 12232 148
imp 12233 89
all 12234
imp 12235 89
imp 108 12236
imp 12230 12237
all 12238
all 12239
spec 157 677 1605
spec 12240 677 12241
spec 12226 6 12242
spec 12213 1 12243
spec 92 677 1605
mp 12203 12244 12245
mp 186 12246 1605
mp 12167 12199 12247
mp 12134 12161 12248
= 688 688
spec 12128 17 1605
mp 12250 12251 11893
intro 12252
mp 12130 12249 12253
mp 12012 12125 12254
mp 11968 12006 12255
= 688 685
= 11787 1
imp 12258 11982
spec 110 688 1605
spec 12259 685 12260
= 1 11769
refl 685
law 12263
subst 12262 685 262 1605 12264
subst 12258 262 685 12265 1605
mp 12257 12261 12266
mp 11964 12256 12267
mp 11958 11959 12268
intro 12269
mp 186 12270 3882
intro 12271
dne 12272
intro 12273
intro 12274
intro 12275
gen 12276
gen 12277
gen 12278
gen 12279
gen 12280
gen 12281
mp 698 11952 12282
intro 12283
imp 5947 89
spec 210 1 1605
spec 209 5 12286
imp 458 450
spec 206 5 1605
spec 12288 1 12289
mp 200 12290 1605
mp 204 12287 12291
imp 1554 121
spec 110 5 1605
spec 12293 1 12294
subst 5947 1 5 1605 5951
mp 104 12295 12296
mp 108 1605 12297
intro 12298
mp 12285 12292 12299
intro 12300
gen 12301
gen 12302
mp 676 12284 12303
intro 12304
+ 5 388
= 12306 127
spec 11166 388 1605
* 5 257
+ 17 12309
= 12310 1
spec 4772 388 4773
subst 12311 389 127 11735 12312
mp 12307 12308 12313
intro 12314
mp 11168 1605 12315
intro 12316
gen 12317
mp 392 11730 12318
intro 12319
dne 12320
intro 12321
gen 12322
gen 12323
gen 12324
gen 12325
mp 673 12305 12326
intro 12327
* 9935 1
* 5564 17
s 12330
= 12329 12331
imp 12332 89
all 12333
imp 12334 89
imp 1437 12335
all 12336
imp 12337 89
all 12338
imp 204 499
imp 415 12340
all 12341
* 6 628
s 12343
* 12344 1
* 7101 17
s 12346
= 12345 12347
imp 12348 89
all 12349
imp 12350 89
imp 554 12351
all 12352
imp 12353 89
all 12354
imp 12355 89
imp 12342 12356
imp 491 12357
spec 571 17 1605
spec 12358 5 12359
mp 609 12360 1605
mp 616 12361 1605
= 5 5570
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 5568 12367
imp 12368 89
imp 815 10657
imp 799 12370
all 12371
all 12372
imp 12373 89
imp 12369 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
s 11732
* 256 262
+ 12381 17
* 12380 12382
+ 262 12383
= 12384 264
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
imp 261 12389
imp 12390 89
* 5617 112
s 12392
* 5616 635
+ 12394 127
* 12393 12395
+ 635 12396
= 12397 637
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
imp 634 12402
imp 12403 89
imp 644 12404
imp 627 12405
all 12406
all 12407
imp 12408 89
imp 12391 12409
imp 12410 89
s 379
* 373 127
+ 12413 5
* 12412 12414
+ 127 12415
spec 12377 12416 1605
= 25 256
imp 12418 89
all 12419
imp 12420 89
imp 121 11308
spec 175 5 1605
spec 12422 373 12423
= 128 256
imp 12425 89
all 12426
imp 12427 89
= 25 127
imp 12429 89
all 12430
imp 12431 89
imp 4262 121
imp 1862 12433
= 128 17
imp 12435 89
all 12436
imp 12437 89
imp 108 751
imp 12438 12439
all 12440
spec 125 5 1605
spec 12441 112 12442
spec 12434 373 12443
mp 12432 12444 1605
+ 2879 1
= 12446 256
imp 12447 89
all 12448
imp 12449 89
= 128 2879
imp 12451 89
all 12452
imp 12453 89
= 1863 2882
imp 12455 89
all 12456
imp 12457 89
+ 2882 1
= 12459 5
imp 12460 89
all 12461
imp 12462 89
imp 12463 4262
imp 12458 12464
= 1868 17
imp 12466 89
all 12467
imp 12468 89
imp 108 1872
imp 12469 12470
all 12471
spec 125 112 1605
spec 12472 2451 12473
spec 12465 373 12474
= 112 2451
imp 1684 4262
spec 110 112 1605
spec 12477 2451 12478
= 1 2879
refl 2451
law 12481
subst 12480 2451 112 3529 12482
mp 12476 12479 12483
mp 12454 12475 12484
= 12459 684
imp 12486 89
all 12487
imp 12488 89
imp 4262 12489
imp 1809 12490
= 233 679
imp 12492 89
all 12493
imp 12494 89
+ 2403 1
= 12496 922
imp 12497 89
all 12498
imp 12499 89
imp 108 12500
imp 12495 12501
all 12502
= 12496 148
imp 12504 89
all 12505
imp 12506 89
imp 108 12507
imp 609 12508
all 12509
all 12510
spec 157 51 1605
spec 12511 168 12512
spec 12503 112 12513
spec 12491 112 12514
spec 330 17 1605
mp 1805 12515 12516
mp 4257 12517 4291
mp 12450 12485 12518
mp 12428 12445 12519
mp 12421 12424 12520
mp 261 1605 12521
* 1 12414
+ 12523 127
* 12524 374
+ 12525 5
= 12416 12526
spec 12386 12524 1605
s 586
* 12529 12382
+ 262 12530
* 1 12382
+ 12532 262
* 12533 257
+ 12534 17
= 12531 12535
s 11606
* 5563 628
+ 12538 5
* 12537 12539
+ 628 12540
* 1 12539
+ 12542 628
* 12543 5564
+ 12544 5
= 12541 12545
all 12546
s 11625
* 5616 17
+ 12549 5
* 12548 12550
+ 17 12551
* 1 12550
+ 12553 17
* 12554 5617
+ 12555 5
= 12552 12556
all 12557
all 12558
spec 584 373 1605
spec 12559 127 12560
spec 12547 5 12561
spec 12536 1 12562
mp 12527 12528 12563
intro 12564
mp 12388 12522 12565
intro 12566
mp 12391 1605 12567
= 11672 12396
imp 12569 89
all 12570
imp 12571 89
* 5670 1
= 12573 5
imp 12574 89
all 12575
imp 12576 89
+ 806 5
= 12578 5676
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
imp 5674 12583
imp 12584 89
imp 12577 12585
imp 5683 12586
+ 12538 112
* 12331 12588
= 169 9265
imp 12590 89
all 12591
imp 12592 89
+ 9270 17
= 839 12594
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
imp 12593 12599
imp 12600 89
* 9265 1
= 12602 5
imp 12603 89
all 12604
imp 12605 89
+ 839 5
= 12607 12594
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 12593 12612
imp 12613 89
imp 12606 12614
imp 12601 12615
all 12616
* 7295 1
= 12618 5
imp 12619 89
all 12620
imp 12621 89
+ 1720 5
= 12623 7301
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 7299 12628
imp 12629 89
imp 12622 12630
imp 7308 12631
all 12632
all 12633
= 1928 264
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 261 12639
imp 12640 89
+ 1928 5
= 12642 264
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
imp 261 12647
imp 12648 89
imp 590 12649
imp 12641 12650
all 12651
all 12652
all 12653
spec 604 628 1605
spec 12654 262 12655
spec 12634 5 12656
spec 12617 1 12657
spec 12587 12589 12658
mp 644 12659 1605
= 11672 12393
imp 12661 89
all 12662
imp 12663 89
* 1189 635
s 12665
* 12666 127
s 12667
= 12573 12668
imp 12669 89
all 12670
imp 12671 89
* 12668 5
= 12573 12673
imp 12674 89
all 12675
imp 12676 89
imp 12672 12677
= 12602 17
imp 12679 89
all 12680
imp 12681 89
= 12602 69
imp 12683 89
all 12684
imp 12685 89
imp 12682 12686
all 12687
spec 435 9935 1605
spec 12688 12331 12689
spec 12678 12588 12690
* 6 635
s 12692
* 12693 1
= 12694 12668
imp 12695 89
all 12696
imp 12697 89
imp 2517 12698
spec 12699 5 1605
mp 627 12700 1605
mp 12664 12691 12701
mp 12572 12660 12702
intro 12703
intro 12704
gen 12705
gen 12706
mp 12408 12568 12707
intro 12708
mp 12411 12417 12709
intro 12710
mp 12379 1605 12711
intro 12712
gen 12713
mp 12339 12362 12714
intro 12715
dne 12716
intro 12717
intro 12718
intro 12719
gen 12720
gen 12721
gen 12722
gen 12723
mp 668 12328 12724
intro 12725
mp 261 1605 1605
intro 12727
intro 12728
mp 270 1605 12729
intro 12730
dne 12731
mp 261 1605 12732
mp 268 1605 1605
intro 12734
intro 12735
mp 270 1605 12736
intro 12737
dne 12738
+ 628 17
= 12740 5570
imp 12741 89
all 12742
imp 12743 89
= 11606 17
imp 12745 89
all 12746
+ 5622 127
= 4043 12748
imp 12749 89
all 12750
imp 12751 89
* 8 5564
+ 12753 112
= 12740 12754
spec 12750 8 1605
* 18 5617
+ 12757 127
= 2305 12758
* 5 5564
+ 12760 112
= 1 635
refl 628
law 12763
subst 12762 628 12761 1605 12764
* 17 5617
+ 12766 127
+ 12767 1
= 12768 12758
* 5617 5
= 1 12770
refl 11606
law 12772
subst 12771 11606 17 1605 12773
subst 6687 17 11606 12774 6755
+ 12767 12770
= 12776 1
* 1 2371
* 5 2371
* 5 262
+ 12780 112
+ 12779 12781
+ 5 12782
+ 2072 12783
+ 12778 12784
+ 1 12785
= 1 12758
= 12758 1
+ 12779 12780
+ 5 12789
+ 2072 12790
+ 12778 12791
+ 1 12792
+ 12793 112
* 5 2777
* 5 628
* 17 2777
* 17 628
+ 12797 12798
+ 17 12799
+ 12796 12800
+ 12795 12801
+ 5 12802
+ 12803 127
= 12804 1
+ 12792 112
+ 1 12806
+ 12802 127
+ 5 12808
= 12809 8
= 12808 1
+ 12791 112
+ 12778 12812
+ 12801 127
+ 12795 12814
+ 12795 1
= 12815 12816
= 12814 1
+ 12790 112
+ 2072 12819
+ 12800 127
+ 12796 12821
+ 12796 1
= 12822 12823
= 12821 1
+ 12789 112
+ 5 12826
+ 12799 127
+ 17 12828
= 12829 25
+ 12799 1
+ 12798 1
+ 12797 12832
= 12831 12833
* 112 2785
+ 12835 5
+ 12836 1
+ 12835 8
= 12837 12838
all 12839
spec 23 12779 1605
spec 12840 12780 12841
spec 12834 112 12842
refl 12827
law 12844
subst 12830 12826 12782 12843 12845
+ 12800 1
+ 17 12831
= 12847 12848
spec 2218 12789 2219
spec 12849 112 12850
subst 12825 12827 12783 12846 12851
refl 12820
law 12853
subst 12824 12819 12783 12852 12854
+ 12801 1
+ 12796 12847
= 12856 12857
* 17 635
+ 12859 5
+ 12860 1
+ 12859 8
= 12861 12862
all 12863
spec 23 2072 1605
spec 12864 12790 12865
spec 12858 112 12866
subst 12818 12820 12784 12855 12867
refl 12813
law 12869
subst 12817 12812 12784 12868 12870
+ 12802 1
+ 12795 12856
= 12872 12873
* 17 2785
+ 12875 5
+ 12876 1
+ 12875 8
= 12877 12878
all 12879
spec 23 12778 1605
spec 12880 12791 12881
spec 12874 112 12882
subst 12811 12813 12785 12871 12883
refl 12807
law 12885
subst 12810 12806 12785 12884 12886
+ 12803 1
+ 5 12872
= 12888 12889
spec 22 12792 3255
spec 12890 112 12891
subst 12805 12807 12786 12887 12892
= 12758 1995
= 12757 1
+ 2371 262
+ 51 12896
* 13 12897
+ 2777 628
+ 51 12899
* 2202 12900
= 12901 1
+ 12778 2072
+ 1 12903
+ 12904 12790
+ 12795 12796
+ 5 12906
+ 12907 12800
= 12908 1
+ 12903 12790
+ 1 12910
+ 12906 12800
+ 5 12912
= 12913 8
+ 12906 1
+ 12795 12823
= 12915 12916
spec 12880 2072 12881
spec 12917 12790 12918
refl 12911
law 12920
subst 12914 12910 12792 12919 12921
+ 12907 1
+ 5 12915
= 12923 12924
spec 22 12903 3255
spec 12925 12790 12926
subst 12909 12911 12793 12922 12927
* 1 12897
* 5 12897
+ 12929 12930
* 5 12900
* 17 12900
+ 12932 12933
= 12934 1
+ 12904 12930
+ 12907 12933
= 12937 12923
= 12933 1
* 5 12896
+ 2262 12940
* 17 12899
+ 2233 12942
= 12943 1
+ 5 12940
+ 17 12942
= 12946 25
* 17 3482
+ 12797 70
= 12948 12949
spec 2277 2371 2278
spec 12950 262 12951
refl 12945
law 12953
subst 12947 12940 12789 12952 12954
+ 1 12942
= 12943 12956
refl 12941
law 12958
subst 12957 2262 5 2267 12959
subst 12944 12945 12790 12955 12960
spec 2273 12896 2279
subst 12939 12941 12790 12961 12962
refl 12936
law 12964
subst 12938 12930 12790 12963 12965
+ 1 12933
= 12934 12967
= 12932 1
* 1 12896
+ 52 12970
* 5 12899
+ 2262 12972
= 12973 1
+ 1 12970
+ 5 12972
= 12976 8
* 5 3482
+ 12795 59
= 12978 12979
spec 74 1 1605
spec 73 2371 12981
spec 12980 262 12982
refl 12975
law 12984
subst 12977 12970 12903 12983 12985
+ 1 12972
= 12973 12987
spec 53 1 1605
refl 12971
law 12990
subst 12988 52 1 12989 12991
subst 12974 12975 12904 12986 12992
* 5 233
+ 2262 59
= 12994 12995
spec 73 51 12981
spec 12996 12896 12997
subst 12969 12971 12904 12993 12998
refl 12931
law 13000
subst 12968 12929 12904 12999 13001
subst 12935 12936 12905 12966 13002
* 2202 1
+ 59 70
= 13004 13005
spec 80 1 1605
spec 79 5 13007
spec 13006 12897 13008
subst 12902 12931 12905 13003 13009
subst 12902 12905 12793 12928 13010
* 13 5564
* 2202 5617
= 13013 13004
= 5617 1
+ 12896 51
+ 12899 51
= 13017 1
+ 2371 3236
+ 2777 233
+ 51 3482
= 13020 13021
spec 3496 51 3497
spec 13022 262 13023
+ 2371 3244
+ 2777 2912
= 13026 3482
refl 13025
law 13028
subst 13027 3244 3236 3248 13029
+ 12899 1
+ 2777 1868
= 13031 13032
+ 2785 5
+ 13034 1
= 13035 3493
all 13036
spec 23 2371 1605
spec 13037 262 13038
spec 13033 51 13039
subst 13018 13025 13019 13030 13040
subst 13018 13019 12897 13024 13041
s 12896
= 1 13017
+ 12896 0
s 13045
+ 12899 0
s 13047
= 13048 193
add0 12896
law 13050
refl 13046
law 13052
subst 13049 13045 12896 13051 13053
addS 12896 0
law 13055
subst 13018 13046 13043 13054 13056
refl 13016
law 13058
subst 13044 13016 13043 13057 13059
= 5617 193
= 5616 1
* 2205 262
* 3236 628
= 13064 1
+ 262 2371
spec 3087 2371 3088
+ 2882 2371
+ 2952 2777
= 13069 3483
refl 13068
law 13071
subst 13070 2882 262 2965 13072
spec 4938 262 4939
subst 13065 13068 13066 13073 13074
subst 13065 13066 12896 13067 13075
= 5616 2972
refl 5563
law 13078
subst 13077 677 2205 4959 13079
subst 13062 13063 12896 13076 13080
refl 5564
law 13082
subst 13061 5563 12896 13081 13083
subst 13015 13043 13016 13060 13084
subst 13015 13016 12897 13042 13085
refl 13012
law 13087
subst 13014 5564 12897 13086 13088
= 12757 5622
refl 12753
law 13091
subst 13090 8 13 5436 13092
subst 12895 13012 12898 13089 13093
subst 12895 12898 12793 13011 13094
refl 12754
law 13096
subst 12894 12753 12793 13095 13097
subst 12788 12794 12786 12893 13098
subst 12787 12754 12786 13099 13097
+ 12783 12904
+ 12798 127
+ 12797 13102
+ 17 13103
+ 13104 12907
= 13105 1
+ 2072 12782
+ 12778 13107
+ 1 13108
+ 5 13109
+ 12796 13103
+ 12795 13111
+ 5 13112
+ 17 13113
= 13114 1
+ 5 13108
+ 1 13116
+ 17 13112
+ 5 13118
= 13119 8
= 13118 1
+ 5 13107
+ 12778 13122
+ 17 13111
+ 12795 13124
= 13125 12816
+ 17 12823
+ 12796 25
= 13127 13128
spec 5351 2072 5352
spec 13129 12782 13130
refl 13123
law 13132
subst 13126 13122 12784 13131 13133
+ 17 12816
+ 12795 25
= 13135 13136
spec 5351 12778 5352
spec 13137 13107 13138
subst 13121 13123 12785 13134 13139
refl 13117
law 13141
subst 13120 13116 12785 13140 13142
spec 32 13108 5471
subst 13115 13117 12786 13143 13144
+ 12782 12904
+ 5 13146
+ 13103 12907
+ 17 13148
= 13149 25
= 13148 1
+ 2072 12781
+ 12778 13152
+ 1 13153
+ 12779 13154
+ 12796 13102
+ 12795 13156
+ 5 13157
+ 12797 13158
= 13159 1
+ 12779 13153
+ 1 13161
+ 12797 13157
+ 5 13163
= 13164 8
= 13163 1
+ 12779 13152
+ 12778 13167
+ 12797 13156
+ 12795 13169
= 13170 12816
+ 12797 12823
+ 12797 1
+ 12796 13173
= 13172 13174
+ 12835 1
+ 5 13176
= 12838 13177
all 13178
spec 34 12779 1605
spec 13179 2072 13180
spec 13175 12781 13181
refl 13168
law 13183
subst 13171 13167 13107 13182 13184
+ 12797 12816
+ 12795 13173
= 13186 13187
spec 13179 12778 13180
spec 13188 13152 13189
subst 13166 13168 13108 13185 13190
refl 13162
law 13192
subst 13165 13161 13108 13191 13193
+ 12797 8
+ 5 13173
= 13195 13196
spec 13179 1 13180
spec 13197 13153 13198
subst 13160 13162 13109 13194 13199
+ 12781 12904
+ 12779 13201
+ 13102 12907
+ 12797 13203
= 13204 13173
= 13203 1
+ 2072 112
+ 12778 13207
+ 1 13208
+ 12780 13209
+ 12796 127
+ 12795 13211
+ 5 13212
+ 12798 13213
= 13214 1
+ 12780 13208
+ 1 13216
+ 12798 13212
+ 5 13218
= 13219 8
= 13218 1
+ 12780 13207
+ 12778 13222
+ 12798 13211
+ 12795 13224
= 13225 12816
+ 12798 12823
+ 12796 12832
= 13227 13228
* 112 635
+ 13230 8
+ 13230 1
+ 5 13232
= 13231 13233
all 13234
spec 34 12780 1605
spec 13235 2072 13236
spec 13229 112 13237
refl 13223
law 13239
subst 13226 13222 13152 13238 13240
+ 12798 12816
+ 12795 12832
= 13242 13243
spec 13235 12778 13236
spec 13244 13207 13245
subst 13221 13223 13153 13241 13246
refl 13217
law 13248
subst 13220 13216 13153 13247 13249
+ 12798 8
+ 5 12832
= 13251 13252
spec 13235 1 13236
spec 13253 13208 13254
subst 13215 13217 13154 13250 13255
+ 112 12904
+ 12780 13257
+ 127 12907
+ 12798 13259
= 13260 12832
= 13259 1
+ 112 12903
+ 1 13263
+ 127 12906
+ 5 13265
= 13266 8
= 13265 1
+ 112 2072
+ 12778 13269
+ 127 12796
+ 12795 13271
= 13272 12816
spec 2165 2072 2166
refl 13270
law 13275
subst 13273 13269 13207 13274 13276
+ 127 12816
+ 12795 128
= 13278 13279
spec 4835 12778 4836
spec 13280 2072 13281
subst 13268 13270 13208 13277 13282
refl 13264
law 13284
subst 13267 13263 13208 13283 13285
spec 4835 1 4836
spec 2336 12903 13287
subst 13262 13264 13209 13286 13288
refl 13258
law 13290
subst 13261 13257 13209 13289 13291
+ 13102 1
+ 12798 128
= 13293 13294
+ 13230 5
+ 13296 1
= 13297 13231
all 13298
spec 23 12780 1605
spec 13299 112 13300
spec 13295 12904 13301
subst 13206 13258 13210 13292 13302
subst 13206 13210 13154 13256 13303
refl 13202
law 13305
subst 13205 13201 13154 13304 13306
+ 13103 1
+ 12797 13293
= 13308 13309
spec 12840 12781 12841
spec 13310 12904 13311
subst 13151 13202 13155 13307 13312
subst 13151 13155 13109 13200 13313
refl 13147
law 13315
subst 13150 13146 13109 13314 13316
+ 13104 1
+ 17 13308
= 13318 13319
spec 2218 12782 2219
spec 13320 12904 13321
subst 13106 13147 13110 13317 13322
subst 13106 13110 12786 13145 13323
+ 12783 11606
+ 13104 12770
= 13326 13318
= 12770 1
* 12897 1
* 12900 5
= 13330 1
* 12896 1
+ 55 13332
* 12899 5
+ 218 13334
= 13335 1
+ 1 13332
+ 5 13334
= 13338 8
= 13334 1
* 2371 1
+ 13341 3050
* 2777 5
+ 13343 3054
= 13344 1
+ 12778 3050
+ 12795 3054
= 13347 12816
spec 3521 1 3522
refl 13346
law 13350
subst 13348 3050 2072 13349 13351
+ 1 3054
= 13344 13353
= 13343 1
* 127 2072
* 262 12796
= 13357 1
* 2409 262
* 12780 1
* 5 3050
= 13360 13361
spec 86 1 1605
spec 85 127 13363
spec 13362 262 13364
* 2248 262
* 3643 628
= 13367 2972
spec 4924 1 4925
refl 13366
law 13370
subst 13368 2248 2409 13369 13371
= 1 13367
* 3643 1
* 262 59
= 13374 13375
* 3054 1
* 628 59
= 13377 13378
all 13379
spec 86 127 1605
spec 13380 1 13381
spec 13376 262 13382
subst 13373 13366 13356 13383 13371
subst 13358 13366 13359 13372 13384
subst 13358 13359 12778 13365 13385
* 127 3050
* 262 3054
= 13388 3050
refl 13387
law 13390
subst 13389 3050 2072 13349 13391
* 2777 1
* 262 3022
= 13393 13394
spec 13380 262 13381
spec 13395 1 13396
subst 13355 13387 13356 13392 13397
subst 13355 13356 12778 13386 13398
refl 13342
law 13400
subst 13354 13341 12778 13399 13401
subst 13345 13346 12903 13352 13402
* 12899 1
+ 13393 3022
= 13404 13405
* 13034 1
* 2785 1
+ 13408 59
= 13407 13409
all 13410
spec 80 2371 1605
spec 13411 262 13412
spec 13406 1 13413
subst 13340 13342 12903 13403 13414
refl 13337
law 13416
subst 13339 13332 12903 13415 13417
+ 1 13334
= 13335 13419
refl 13333
law 13421
subst 13420 55 1 5409 13422
subst 13336 13337 12904 13418 13423
* 12900 1
+ 55 13404
= 13425 13426
spec 2430 12896 2431
spec 13427 1 13428
subst 13331 13333 12904 13424 13429
= 12770 64
subst 13431 5564 12897 13086 12773
subst 13328 13329 12904 13430 13432
refl 13325
law 13434
subst 13327 11606 12904 13433 13435
+ 1 12770
= 12776 13437
= 12767 1
= 12767 1995
= 12766 1
= 12766 70
refl 12760
law 13443
subst 13442 5564 12897 13086 13444
subst 13441 12930 12790 12963 13445
refl 12761
law 13447
subst 13440 12760 12790 13446 13448
subst 13439 12819 12783 12852 13449
+ 12761 11606
refl 13451
law 13452
subst 13438 12761 12783 13450 13453
subst 12777 13325 13101 13436 13454
subst 12777 13101 12786 13324 13455
subst 12777 12786 12754 13100 13456
subst 12769 11606 17 12775 13457
subst 12759 12761 628 12765 13458
mp 12755 12756 13459
intro 13460
mp 12752 1605 13461
intro 13462
gen 13463
mp 12747 1605 13464
intro 13465
dne 13466
mp 12744 1605 13467
intro 13468
gen 13469
mp 267 12739 13470
intro 13471
dne 13472
mp 595 12733 13473
intro 13474
intro 13475
intro 13476
gen 13477
gen 13478
gen 13479
gen 13480
gen 13481
mp 605 12726 13482
intro 13483
* 782 1542
+ 112 13485
= 13486 1
* 1 2194
* 1 2195
* 112 112
* 17 13490
* 1 13491
+ 5 2196
+ 13492 13493
+ 13489 13494
+ 13488 13495
+ 64 13496
* 5 1542
+ 13498 112
* 13499 677
+ 13500 17
= 1 13501
= 13501 1
+ 13492 2196
+ 13489 13504
+ 13488 13505
+ 64 13506
+ 13507 5
* 5 2210
* 5 2236
* 127 127
* 112 13511
* 5 13512
+ 13513 2316
+ 13510 13514
+ 13509 13515
+ 4421 13516
+ 13517 17
= 13518 1
+ 13506 5
+ 64 13520
+ 13516 17
+ 4421 13522
+ 4421 1
= 13523 13524
= 13522 1
+ 13505 5
+ 13488 13527
+ 13515 17
+ 13509 13529
+ 13509 1
= 13530 13531
= 13529 1
+ 13504 5
+ 13489 13534
+ 13514 17
+ 13510 13536
+ 13510 1
= 13537 13538
= 13536 1
+ 2196 5
+ 13492 13541
+ 2316 17
+ 13513 13543
+ 13513 1
= 13544 13545
= 13543 1
+ 5 2195
+ 17 13548
spec 2346 2195 2347
+ 2195 5
+ 17 13551
+ 2236 17
+ 112 13553
= 13554 113
spec 2362 5 2363
refl 13552
law 13557
subst 13555 13551 13548 13556 13558
spec 2386 5 2391
subst 13547 13552 13549 13559 13560
subst 13547 13549 13493 13550 13561
refl 13542
law 13563
subst 13546 13541 13493 13562 13564
+ 13514 1
+ 13513 2384
= 13566 13567
* 262 262
* 127 13569
* 17 13570
+ 13571 5
+ 13572 1
+ 13571 8
= 13573 13574
all 13575
spec 23 13492 1605
spec 13576 2196 13577
spec 13568 5 13578
subst 13540 13542 13494 13565 13579
refl 13535
law 13581
subst 13539 13534 13494 13580 13582
+ 13515 1
+ 13510 13566
= 13584 13585
* 17 2371
+ 13587 5
+ 13588 1
+ 13587 8
= 13589 13590
all 13591
spec 23 13489 1605
spec 13592 13504 13593
spec 13586 5 13594
subst 13533 13535 13495 13583 13595
refl 13528
law 13597
subst 13532 13527 13495 13596 13598
+ 13516 1
+ 13509 13584
= 13600 13601
* 17 3441
+ 13603 5
+ 13604 1
+ 13603 8
= 13605 13606
all 13607
spec 23 13488 1605
spec 13608 13505 13609
spec 13602 5 13610
subst 13526 13528 13496 13599 13611
refl 13521
law 13613
subst 13525 13520 13496 13612 13614
+ 13517 1
+ 4421 13600
= 13616 13617
+ 13551 1
= 13619 4565
all 13620
spec 23 64 1605
spec 13621 13506 13622
spec 13618 5 13623
subst 13519 13521 13497 13615 13624
= 13501 42
= 13500 1
+ 13489 17
+ 64 13628
* 13629 2159
+ 13510 112
+ 4421 13631
* 13632 2205
= 13633 1
+ 64 13488
+ 13635 13505
+ 4421 13509
+ 13637 1
+ 4421 13531
= 13638 13639
spec 13621 13488 13622
spec 13640 13505 13641
* 64 2159
* 13628 2159
+ 13643 13644
* 4421 2205
* 13631 2205
+ 13646 13647
= 13648 1
+ 13635 13644
+ 13637 13647
= 13651 13638
= 13647 1
+ 13489 13492
+ 13654 2196
+ 13510 13513
+ 13656 1
+ 13510 13545
= 13657 13658
spec 13592 13492 13593
spec 13659 2196 13660
* 13489 2159
+ 13662 2223
* 13510 2205
+ 13664 2226
= 13665 1
+ 13654 2223
+ 13656 2226
= 13668 13657
refl 13667
law 13670
subst 13669 2223 2196 2255 13671
= 13665 2259
= 13664 1
* 13489 51
* 13489 112
+ 13675 13676
* 13510 51
* 13510 127
+ 13678 13679
= 13680 1
+ 13489 13676
+ 13510 13679
= 13683 13538
= 13679 1
* 2195 112
* 1 13686
* 2236 127
* 5 13688
= 13689 59
* 2236 1
* 112 2248
= 13691 13692
* 1547 1
* 127 59
= 13694 13695
all 13696
spec 86 17 1605
spec 13697 112 13698
spec 13693 112 13699
refl 13687
law 13701
subst 13690 13686 13491 13700 13702
* 13510 1
* 5 13691
= 13704 13705
spec 85 2195 13363
spec 13706 112 13707
subst 13685 13687 13492 13703 13708
refl 13682
law 13710
subst 13684 13676 13492 13709 13711
+ 1 13679
= 13680 13713
spec 53 13489 1605
refl 13677
law 13716
subst 13714 13675 13489 13715 13717
subst 13681 13682 13654 13712 13718
* 13510 233
+ 13678 13704
= 13720 13721
* 13587 8
* 13587 5
* 13587 1
+ 13724 13725
= 13723 13726
all 13727
spec 74 13489 1605
spec 13728 51 13729
spec 13722 112 13730
subst 13674 13677 13654 13719 13731
refl 13663
law 13733
subst 13673 13662 13654 13732 13734
subst 13666 13667 13655 13672 13735
* 13631 1
+ 13704 424
= 13737 13738
* 13588 1
+ 13725 59
= 13740 13741
all 13742
spec 80 13489 1605
spec 13743 17 13744
spec 13739 2159 13745
subst 13653 13663 13655 13736 13746
subst 13653 13655 13505 13661 13747
refl 13650
law 13749
subst 13652 13644 13505 13748 13750
+ 1 13647
= 13648 13752
= 13646 1
* 64 51
* 64 112
+ 13755 13756
* 4421 51
* 4421 127
+ 13758 13759
= 13760 1
+ 64 13756
+ 4421 13759
= 13763 13524
* 4421 1
* 5 70
= 13765 13766
spec 85 5 13363
spec 13767 112 13768
refl 13762
law 13770
subst 13764 13756 13488 13769 13771
+ 1 13759
= 13760 13773
spec 53 64 1605
refl 13757
law 13776
subst 13774 13755 64 13775 13777
subst 13761 13762 13635 13772 13778
* 4421 233
+ 13758 13765
= 13780 13781
* 2195 8
* 2195 5
* 2195 1
+ 13784 13785
= 13783 13786
all 13787
spec 74 64 1605
spec 13788 51 13789
spec 13782 112 13790
subst 13754 13757 13635 13779 13791
refl 13645
law 13793
subst 13753 13643 13635 13792 13794
subst 13649 13650 13636 13751 13795
* 13632 1
+ 13765 13737
= 13797 13798
* 13551 1
+ 13785 59
= 13800 13801
all 13802
spec 80 64 1605
spec 13803 13628 13804
spec 13799 2159 13805
subst 13634 13645 13636 13796 13806
subst 13634 13636 13507 13642 13807
* 13629 249
* 13632 677
= 13810 13797
refl 13809
law 13812
subst 13811 249 2159 2187 13813
= 13500 2151
= 13499 1
+ 64 13489
+ 13817 17
+ 4421 13510
+ 13819 1
+ 4421 13538
= 13820 13821
spec 13621 13489 13622
spec 13822 17 13823
= 13499 2305
= 13498 1
* 1 13548
* 5 25
+ 4421 59
= 13828 13829
spec 73 5 12981
spec 13830 2195 13831
= 13498 59
= 1542 1
= 1542 42
refl 574
law 13836
subst 13835 480 2195 2457 13837
subst 13834 13551 13548 13556 13838
refl 577
law 13840
subst 13833 574 13548 13839 13841
subst 13826 13827 13817 13832 13842
refl 578
law 13844
subst 13825 577 13817 13843 13845
subst 13816 13818 13629 13824 13846
refl 579
law 13848
subst 13815 578 13629 13847 13849
subst 13627 13809 13630 13814 13850
subst 13627 13630 13507 13808 13851
refl 580
law 13853
subst 13626 579 13507 13852 13854
subst 13503 13508 13497 13625 13855
subst 13502 580 13497 13856 13854
+ 13492 13548
+ 13489 13858
+ 13488 13859
+ 64 13860
+ 17 13861
+ 17 2236
+ 13513 13863
+ 13510 13864
+ 13509 13865
+ 4421 13866
+ 112 13867
= 13868 1
+ 17 13860
+ 64 13870
+ 112 13866
+ 4421 13872
= 13873 13524
= 13872 1
+ 17 13859
+ 13488 13876
+ 112 13865
+ 13509 13878
= 13879 13531
= 13878 1
+ 17 13858
+ 13489 13882
+ 112 13864
+ 13510 13884
= 13885 13538
= 13884 1
+ 13492 13549
+ 112 13863
+ 13513 13889
= 13890 13545
refl 13888
law 13892
subst 13891 13549 13493 13550 13893
+ 112 13545
+ 13513 113
= 13895 13896
spec 2337 13492 2338
spec 13897 13548 13898
subst 13887 13888 13494 13894 13899
refl 13883
law 13901
subst 13886 13882 13494 13900 13902
+ 112 13538
+ 13510 113
= 13904 13905
spec 2337 13489 2338
spec 13906 13858 13907
subst 13881 13883 13495 13903 13908
refl 13877
law 13910
subst 13880 13876 13495 13909 13911
+ 112 13531
+ 13509 113
= 13913 13914
spec 2337 13488 2338
spec 13915 13859 13916
subst 13875 13877 13496 13912 13917
refl 13871
law 13919
subst 13874 13870 13496 13918 13920
+ 112 13524
+ 4421 113
= 13922 13923
spec 2337 64 2338
spec 13924 13860 13925
subst 13869 13871 13497 13921 13926
= 13486 113
= 13485 1
+ 1 2043
+ 51 13930
* 13931 13548
* 5 127
+ 5 13933
+ 51 13934
* 13935 13863
= 13936 1
+ 13488 13654
+ 64 13938
+ 13548 13939
+ 13509 13656
+ 4421 13941
+ 13863 13942
= 13943 1
+ 13492 2195
+ 13489 13945
+ 13488 13946
+ 64 13947
+ 5 13948
+ 13513 2236
+ 13510 13950
+ 13509 13951
+ 4421 13952
+ 17 13953
= 13954 1
+ 5 13947
+ 64 13956
+ 17 13952
+ 4421 13958
= 13959 13524
= 13958 1
+ 5 13946
+ 13488 13962
+ 17 13951
+ 13509 13964
= 13965 13531
= 13964 1
+ 5 13945
+ 13489 13968
+ 17 13950
+ 13510 13970
= 13971 13538
+ 17 13545
+ 13513 25
= 13973 13974
spec 5351 13492 5352
spec 13975 2195 13976
refl 13969
law 13978
subst 13972 13968 13858 13977 13979
+ 17 13538
+ 13510 25
= 13981 13982
spec 5351 13489 5352
spec 13983 13945 13984
subst 13967 13969 13859 13980 13985
refl 13963
law 13987
subst 13966 13962 13859 13986 13988
+ 17 13531
+ 13509 25
= 13990 13991
spec 5351 13488 5352
spec 13992 13946 13993
subst 13961 13963 13860 13989 13994
refl 13957
law 13996
subst 13960 13956 13860 13995 13997
+ 17 13524
+ 4421 25
= 13999 14000
spec 5351 64 5352
spec 14001 13947 14002
subst 13955 13957 13861 13998 14003
+ 2195 13939
+ 5 14005
+ 2236 13942
+ 17 14007
= 14008 25
= 14007 1
+ 2195 13938
+ 64 14011
+ 2236 13941
+ 4421 14013
= 14014 13524
= 14013 1
+ 2195 13654
+ 13488 14017
+ 2236 13656
+ 13509 14019
= 14020 13531
= 14019 1
+ 2195 13492
+ 13489 14023
+ 2236 13513
+ 13510 14025
= 14026 13538
spec 2362 13492 2363
refl 14024
law 14029
subst 14027 14023 13945 14028 14030
+ 2236 13538
+ 13510 2361
= 14032 14033
spec 2376 13489 2377
spec 14034 13492 14035
subst 14022 14024 13946 14031 14036
refl 14018
law 14038
subst 14021 14017 13946 14037 14039
+ 2236 13531
+ 13509 2361
= 14041 14042
spec 2376 13488 2377
spec 14043 13654 14044
subst 14016 14018 13947 14040 14045
refl 14012
law 14047
subst 14015 14011 13947 14046 14048
+ 2236 13524
+ 4421 2361
= 14050 14051
spec 2376 64 2377
spec 14052 13938 14053
subst 14010 14012 13948 14049 14054
refl 14006
law 14056
subst 14009 14005 13948 14055 14057
+ 13863 1
= 14059 2369
spec 2218 2195 2219
spec 14060 13939 14061
subst 13944 14006 13949 14058 14062
subst 13944 13949 13861 14004 14063
* 51 13548
* 13930 13548
+ 14065 14066
* 51 13863
* 13934 13863
+ 14068 14069
= 14070 1
+ 13548 14066
+ 13863 14069
= 14073 14059
= 14069 1
+ 13488 13492
+ 13817 14076
+ 13509 13513
+ 13819 14078
= 14079 1
+ 13489 14076
+ 64 14081
+ 13510 14078
+ 4421 14083
= 14084 13524
+ 13510 13531
+ 13509 13538
= 14086 14087
+ 13587 1
+ 5 14089
= 13590 14090
all 14091
spec 34 13489 1605
spec 14092 13488 14093
spec 14088 13492 14094
refl 14082
law 14096
subst 14085 14081 13938 14095 14097
spec 13822 14076 13823
subst 14080 14082 13939 14098 14099
* 2043 13548
+ 13827 14101
* 5 13863
* 13933 13863
+ 14103 14104
= 14105 1
+ 13817 14101
+ 13819 14104
= 14108 13820
= 14104 1
* 2043 5
* 2043 2195
+ 14111 14112
* 13933 17
* 13933 2236
+ 14114 14115
= 14116 1
+ 13488 14112
+ 13509 14115
= 14119 13531
= 14115 1
* 112 2195
* 1 14122
* 127 2236
* 5 14124
= 14125 59
= 14124 1
* 480 112
* 1541 127
= 14129 2409
refl 14128
law 14131
subst 14130 480 2195 2457 14132
= 1 14129
* 1541 1
* 127 424
= 14135 14136
all 13376
spec 86 112 1605
spec 14138 17 14139
spec 14137 112 14140
subst 14134 14128 14122 14141 14132
subst 14127 14128 13686 14133 14142
subst 14127 13686 13491 13700 14143
refl 14123
law 14145
subst 14126 14122 13491 14144 14146
* 13933 1
* 5 2248
= 14148 14149
spec 85 112 13363
spec 14150 2195 14151
subst 14121 14123 13492 14147 14152
refl 14118
law 14154
subst 14120 14112 13492 14153 14155
+ 1 14115
= 14116 14157
= 14114 1
* 1 148
* 5 146
= 14161 59
refl 14160
law 14163
subst 14162 148 2194 2412 14164
spec 14150 5 14151
subst 14159 14160 13488 14165 14166
refl 14113
law 14168
subst 14158 14111 13488 14167 14169
subst 14117 14118 14076 14156 14170
* 13933 25
+ 14114 14148
= 14172 14173
* 17 262
* 14175 8
* 14175 5
* 14175 1
+ 14177 14178
= 14176 14179
all 14180
spec 74 2043 1605
spec 14181 5 14182
spec 14174 2195 14183
subst 14110 14113 14076 14171 14184
refl 14107
law 14186
subst 14109 14101 14076 14185 14187
+ 1 14104
= 14105 14189
refl 14102
law 14191
subst 14190 13827 13817 13832 14192
subst 14106 14107 14077 14188 14193
* 13934 1
+ 59 14148
= 14195 14196
spec 79 2043 13007
spec 14197 13548 14198
subst 14075 14102 14077 14194 14199
subst 14075 14077 13939 14100 14200
refl 14072
law 14202
subst 14074 14066 13939 14201 14203
+ 1 14069
= 14070 14205
= 14068 1
* 51 2195
+ 218 14208
* 51 2236
+ 2403 14210
= 14211 1
+ 5 14208
+ 17 14210
= 14214 25
spec 56 2195 1605
refl 14213
law 14217
subst 14215 14208 2195 14216 14218
+ 1 14210
= 14211 14220
refl 14209
law 14222
subst 14221 218 5 2418 14223
subst 14212 14213 13548 14219 14224
* 51 25
+ 2403 55
= 14226 14227
spec 5417 5 5418
spec 14228 2195 14229
subst 14207 14209 13548 14225 14230
refl 14067
law 14232
subst 14206 14065 13548 14231 14233
subst 14071 14072 13940 14204 14234
* 13935 1
+ 55 14195
= 14236 14237
spec 2430 13930 2431
spec 14238 13548 14239
subst 13937 14067 13940 14235 14240
subst 13937 13940 13861 14064 14241
* 13931 574
* 13935 1542
= 14244 14236
refl 14243
law 14246
subst 14245 574 13548 13839 14247
* 1 1542
= 13485 14249
= 782 1
+ 13930 51
+ 13934 51
= 14253 1
+ 51 2043
+ 1 14255
spec 3240 2043 3242
+ 2043 51
+ 1 14258
+ 13933 51
+ 5 14260
= 14261 8
+ 13933 1
+ 1 13933
= 14263 14264
spec 15 2043 1605
spec 14265 51 14266
refl 14259
law 14268
subst 14262 14258 14255 14267 14269
+ 13934 1
+ 5 14263
= 14271 14272
spec 22 2043 3255
spec 14273 51 14274
subst 14254 14259 14256 14270 14275
subst 14254 14256 13931 14257 14276
s 13930
= 1 14253
+ 13930 0
s 14280
+ 13934 0
s 14282
= 14283 193
add0 13930
law 14285
refl 14281
law 14287
subst 14284 14280 13930 14286 14288
addS 13930 0
law 14290
subst 14254 14281 14278 14289 14291
refl 14252
law 14293
subst 14279 14252 14278 14292 14294
= 782 193
= 684 1
* 2205 5
= 14298 1
+ 218 1547
= 14300 1
+ 1 424
+ 5 1547
= 14303 8
spec 2410 1 2411
refl 14302
law 14306
subst 14304 424 2043 14305 14307
+ 1 1547
= 14300 14309
refl 5427
law 14311
subst 14310 55 1 5409 14312
subst 14301 14302 13930 14308 14313
spec 2425 1 2432
subst 14299 5427 13930 14314 14315
= 684 64
refl 359
law 14318
subst 14317 249 2159 2187 14319
subst 14297 5426 13930 14316 14320
refl 573
law 14322
subst 14296 359 13930 14321 14323
subst 14251 14278 14252 14295 14324
subst 14251 14252 13931 14277 14325
refl 575
law 14327
subst 14250 573 13931 14326 14328
subst 13929 14243 13932 14248 14329
subst 13929 13932 13861 14242 14330
refl 576
law 14332
subst 13928 575 13861 14331 14333
subst 13487 13862 13497 13927 14334
subst 13487 13497 580 13857 14335
gen 14336
gen 14337
gen 14338
gen 14339
mp 585 13484 14340
intro 14341
imp 554 12335
all 14343
imp 14344 89
all 14345
imp 14346 89
imp 204 14347
all 14348
spec 14348 1 1605
spec 92 1 1605
mp 92 14350 14351
intro 14352
imp 358 12335
all 14354
imp 14355 89
all 14356
imp 14357 89
imp 510 14358
imp 14348 14359
all 14360
imp 2136 563
all 14362
imp 14363 89
all 14364
imp 14365 89
imp 97 14366
ind 14348
s 1886
* 14369 1
* 374 0
s 14371
= 14370 14372
imp 14373 89
all 14374
imp 14375 89
imp 2136 14376
all 14377
spec 14364 0 1605
mp 2136 2148 1605
mp 97 14380 2484
mp 180 2132 14381
intro 14382
dne 14383
intro 14384
gen 14385
mp 14378 14379 14386
intro 14387
intro 14388
mp 14367 14368 14389
spec 11569 5 11570
mp 102 14391 11572
mp 510 14392 1605
mp 204 1605 14393
* 5617 17
s 14395
= 12345 14396
imp 14397 89
all 14398
imp 14399 89
imp 3934 14400
all 14401
imp 14402 89
all 14403
imp 14404 89
* 515 5
= 14406 12537
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
= 113 112
imp 14413 89
all 14414
imp 14415 89
* 630 5
= 14417 12548
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 1437 14424
imp 4257 14425
imp 11045 14426
imp 1800 14427
imp 1876 11087
imp 415 14429
all 14430
* 801 5
s 12573
= 14432 14433
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 510 14440
imp 11168 14441
imp 14431 14442
imp 11083 14443
all 14444
= 233 635
imp 14446 89
all 14447
imp 14448 89
= 59 806
imp 14450 89
all 14451
imp 14452 89
imp 495 14453
imp 415 14454
all 14455
* 834 5
* 8835 1
s 14458
= 14457 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
imp 510 14466
imp 506 14467
imp 14456 14468
imp 14449 14469
all 14470
all 14471
spec 531 112 1605
spec 14472 17 14473
spec 14445 17 14474
spec 14428 5 14475
mp 491 14476 1605
mp 502 14477 1605
spec 92 17 1605
mp 14416 14478 14479
mp 856 14480 1605
* 12666 17
s 14482
= 12694 14483
imp 14484 89
all 14485
imp 14486 89
imp 3949 14487
all 14488
imp 14489 89
all 14490
imp 14491 89
= 7 1189
imp 14493 89
all 14494
imp 14495 89
* 11319 1
* 11350 17
s 14498
= 14497 14499
imp 14500 89
all 14501
imp 14502 89
imp 14496 14503
all 14504
imp 14505 89
all 14506
imp 14507 89
* 127 14483
+ 14509 17
* 12666 14510
s 14511
= 12694 14512
imp 14513 89
all 14514
imp 14515 89
imp 3949 14516
all 14517
* 17 12537
+ 14519 1
spec 14506 14520 1605
* 834 1
= 14522 5
imp 14523 89
all 14524
imp 14525 89
s 12770
* 12393 14527
* 112 14527
+ 14529 5
* 5617 14530
s 14531
= 1 14512
* 12666 1
s 14534
* 127 14535
+ 14536 1
* 12666 14537
s 14538
* 12668 14535
= 14539 14540
* 11350 1
s 14542
* 5 14543
+ 14544 1
* 11350 14545
s 14546
* 11350 5
s 14548
* 14549 14543
= 14547 14550
all 14551
spec 542 5617 1605
spec 14552 112 14553
spec 14541 5 14554
refl 14532
law 14556
subst 14533 14532 14528 14555 14557
imp 6446 89
* 12668 14483
= 12694 14560
imp 14561 89
all 14562
imp 14563 89
* 11350 262
s 14565
= 14522 14566
imp 14567 89
all 14568
imp 14569 89
* 14566 5
= 14522 14571
imp 14572 89
all 14573
imp 14574 89
imp 14570 14575
= 12618 17
imp 14577 89
all 14578
imp 14579 89
= 12618 69
imp 14581 89
all 14582
imp 14583 89
imp 14580 14584
all 14585
* 193 628
s 14587
spec 435 14588 1605
spec 14586 12393 14589
spec 14576 14527 14590
= 14497 14566
imp 14592 89
all 14593
imp 14594 89
imp 2517 14595
spec 14596 1 1605
spec 209 127 12286
spec 438 1 1605
spec 437 127 14599
mp 3949 14600 1605
mp 10454 14598 14601
mp 14559 14602 1605
mp 1506 14597 14603
mp 12698 14591 14604
mp 14564 1605 14605
intro 14606
* 11350 112
s 14608
* 14566 14609
= 14497 14610
imp 14611 89
all 14612
imp 14613 89
subst 5947 1 127 1605 5951
* 1189 806
s 14616
* 14617 1
= 14618 5
imp 14619 89
all 14620
imp 14621 89
* 14527 12393
= 1 14560
* 12668 1
* 1 12668
= 14625 14626
spec 66 12393 1605
spec 14627 14527 14628
refl 14528
law 14630
subst 14624 14528 14623 14629 14631
* 8786 1
= 14633 14483
imp 14634 89
all 14635
imp 14636 89
= 14618 14609
imp 14638 89
all 14639
imp 14640 89
* 14609 5
= 14618 14642
imp 14643 89
all 14644
imp 14645 89
imp 14641 14646
* 874 839
s 14648
* 14649 1
= 14650 17
imp 14651 89
all 14652
imp 14653 89
= 14650 69
imp 14655 89
all 14656
imp 14657 89
imp 14654 14658
all 14659
spec 435 8734 1605
spec 14660 14527 14661
spec 14647 12393 14662
* 8734 17
= 14664 14527
spec 14635 17 1605
mp 14665 14666 1605
intro 14667
mp 14637 14663 14668
subst 14622 14623 14528 14632 14669
subst 14614 127 1 14615 14670
mp 14564 1605 14671
intro 14672
mp 14559 14607 14673
intro 14674
dne 14675
subst 14526 14528 14532 14558 14676
intro 14677
gen 14678
mp 14518 14521 14679
intro 14680
mp 14508 1605 14681
intro 14682
gen 14683
mp 14409 1605 14684
intro 14685
dne 14686
mp 14492 1605 14687
intro 14688
gen 14689
mp 14412 14481 14690
intro 14691
dne 14692
mp 14405 1605 14693
intro 14694
gen 14695
mp 14346 14394 14696
intro 14697
dne 14698
intro 14699
intro 14700
gen 14701
mp 14361 14390 14702
mp 14349 14353 14703
intro 14704
intro 14705
gen 14706
gen 14707
mp 572 14342 14708
intro 14709
s 148
* 17 14711
+ 14712 5
* 112 14713
s 14714
= 14715 1
* 17 17
* 5 14717
* 1 14718
+ 14719 5339
+ 51 14720
s 480
* 14722 14711
= 1 14723
= 14723 1
+ 51 4421
+ 51 2435
* 14726 14727
+ 51 2195
* 14729 4495
= 14730 1
+ 14719 4421
+ 14727 14732
* 5 13491
+ 14734 2195
+ 4495 14735
= 14736 1
+ 2435 14732
+ 51 14738
+ 2194 14735
+ 51 14740
= 14741 233
+ 14734 1
+ 2194 14743
+ 14734 4570
= 14744 14745
+ 2210 8
+ 5 2213
= 14747 14748
all 14749
spec 34 2435 1605
spec 14750 14719 14751
spec 14746 4421 14752
refl 14739
law 14754
subst 14742 14738 14720 14753 14755
+ 4495 1
+ 51 4570
= 14757 14758
spec 4138 2435 4139
spec 14759 14732 14760
subst 14737 14739 14721 14756 14761
* 51 14727
* 4421 14727
+ 14763 14764
* 51 4495
* 2195 4495
+ 14766 14767
= 14768 1
+ 14727 14764
+ 4495 14767
= 14771 14757
= 14767 1
+ 4421 14719
spec 5482 14719 5483
* 4421 2435
+ 13758 14776
* 2195 51
* 2195 2194
+ 14778 14779
= 14780 1
+ 4421 14776
+ 2195 14779
= 14783 4441
= 14779 1
* 1 14717
* 5 14786
* 5 13490
* 17 14788
= 14789 1
* 64 14717
spec 13767 14717 13768
* 59 14717
* 69 13490
* 1 13490
= 14794 14795
= 70 2435
spec 66 5 1605
spec 14797 1 14798
refl 14793
law 14800
subst 14796 59 64 14799 14801
= 1 14794
* 148 1
* 112 59
= 14804 14805
all 14806
spec 86 5 1605
spec 14807 1 14808
spec 84 14717 14809
subst 14803 14793 14787 14810 14801
subst 14790 14793 14791 14802 14811
subst 14790 14791 14719 14792 14812
* 17 2435
* 5 14814
* 112 2194
* 17 14816
= 14817 70
= 14816 1
* 2435 17
* 2194 1
* 5 424
= 14821 14822
spec 85 17 13363
spec 14823 17 14824
* 70 17
* 148 112
= 14827 2043
refl 14826
law 14829
subst 14828 70 2435 5384 14830
= 1 14827
spec 13697 1 13698
spec 14806 17 14833
subst 14832 14826 14814 14834 14830
subst 14819 14826 14820 14831 14835
subst 14819 14820 14786 14825 14836
refl 14815
law 14838
subst 14818 14814 14786 14837 14839
* 17 424
= 13785 14841
spec 14807 17 14808
spec 14842 2435 14843
subst 14785 14815 14787 14840 14844
subst 14785 14787 14719 14813 14845
refl 14782
law 14847
subst 14784 14776 14719 14846 14848
+ 1 14779
= 14780 14850
spec 53 4421 1605
refl 14777
law 14853
subst 14851 13758 4421 14852 14854
subst 14781 14782 14774 14849 14855
* 2195 233
+ 14778 13785
= 14857 14858
* 2236 8
* 2236 5
+ 14861 13691
= 14860 14862
all 14863
spec 74 4421 1605
spec 14864 51 14865
spec 14859 2435 14866
subst 14773 14777 14774 14856 14867
subst 14773 14774 14732 14775 14868
refl 14770
law 14870
subst 14772 14764 14732 14869 14871
+ 1 14767
= 14768 14873
= 14766 1
* 51 51
* 51 2435
+ 14876 14877
* 51 2194
+ 14876 14879
= 14880 1
+ 51 14877
+ 51 14879
= 14883 233
spec 56 2435 1605
refl 14882
law 14886
subst 14884 14877 2435 14885 14887
+ 1 14879
= 14880 14889
spec 56 51 1605
refl 14878
law 14892
subst 14890 14876 51 14891 14893
subst 14881 14882 14727 14888 14894
* 51 233
+ 14876 55
= 14896 14897
spec 5417 51 5418
spec 14898 2435 14899
subst 14875 14878 14727 14895 14900
refl 14765
law 14902
subst 14874 14763 14727 14901 14903
subst 14769 14770 14733 14872 14904
* 14729 1
+ 55 13785
= 14906 14907
spec 2430 4421 2431
spec 14908 14727 14909
subst 14731 14765 14733 14905 14910
subst 14731 14733 14721 14762 14911
* 14726 533
* 14729 14711
= 14914 14906
= 14711 1
+ 2435 51
= 4570 4563
spec 15 2435 1605
spec 14918 51 14919
s 2435
= 1 4507
= 4507 1
+ 2435 0
s 14924
+ 2194 0
s 14926
= 14927 193
add0 2435
law 14929
refl 14925
law 14931
subst 14928 14924 2435 14930 14932
addS 2435 0
law 14934
subst 14923 14925 14921 14933 14935
refl 14917
law 14937
subst 14922 14917 14921 14936 14938
= 14711 193
refl 533
law 14941
subst 14940 70 2435 5384 14942
subst 14916 14921 14917 14939 14943
subst 14916 14917 14727 14920 14944
refl 14913
law 14946
subst 14915 533 14727 14945 14947
* 1 14711
= 14723 14949
= 14722 1
+ 4421 51
spec 5482 51 5483
s 4421
+ 2195 51
= 1 14955
= 14955 1
+ 4421 0
s 14958
+ 2195 0
s 14960
= 14961 193
add0 4421
law 14963
refl 14959
law 14965
subst 14962 14958 4421 14964 14966
addS 4421 0
law 14968
subst 14957 14959 14954 14967 14969
refl 14952
law 14971
subst 14956 14952 14954 14970 14972
= 14722 193
refl 538
law 14975
subst 14974 69 4421 4449 14976
subst 14951 14954 14952 14973 14977
subst 14951 14952 14726 14953 14978
refl 539
law 14980
subst 14950 538 14726 14979 14981
subst 14725 14913 14728 14948 14982
subst 14725 14728 14721 14912 14983
subst 14724 539 14721 14984 14981
+ 14720 51
+ 14734 2319
+ 14987 51
= 14988 1
+ 51 5339
+ 14719 14990
+ 14734 233
+ 51 14743
= 14992 14993
* 17 13512
+ 14995 8
+ 14995 1
+ 5 14997
= 14996 14998
all 14999
spec 34 14719 1605
spec 15000 51 15001
spec 14994 5339 15002
+ 5339 51
+ 14719 15004
+ 2319 51
+ 14734 15006
= 15007 14743
= 15006 1
+ 2435 14726
+ 2194 233
= 15011 14758
spec 14750 51 14751
spec 15012 4421 15013
+ 2435 14952
+ 2194 14955
= 15016 4570
refl 15015
law 15018
subst 15017 14952 14726 14953 15019
+ 2319 1
+ 2194 4441
= 15021 15022
+ 4572 1
= 15024 14747
all 15025
spec 23 2435 1605
spec 15026 4421 15027
spec 15023 51 15028
subst 15009 15015 15010 15020 15029
subst 15009 15010 14990 15014 15030
refl 15005
law 15032
subst 15008 15004 14990 15031 15033
+ 14987 1
+ 14734 15021
= 15035 15036
+ 14995 5
+ 15038 1
= 15039 14996
all 15040
spec 23 14719 1605
spec 15041 5339 15042
spec 15037 51 15043
subst 14989 15005 14991 15034 15044
subst 14989 14991 14721 15003 15045
s 14720
= 1 14988
+ 14720 0
s 15049
+ 14987 0
s 15051
= 15052 193
add0 14720
law 15054
refl 15050
law 15056
subst 15053 15049 14720 15055 15057
addS 14720 0
law 15059
subst 14989 15050 15047 15058 15060
refl 14986
law 15062
subst 15048 14986 15047 15061 15063
= 14715 193
= 14714 1
* 1 4421
+ 15067 5
+ 1 15068
* 17 15069
* 5 2195
+ 15071 17
+ 5 15072
* 112 15073
= 15074 1
* 17 15068
+ 70 15076
* 112 15072
+ 148 15078
= 15079 1
+ 2435 15076
+ 2194 15078
= 15082 4570
= 15078 1
* 17 15067
+ 15085 69
* 112 15071
+ 15087 480
= 15088 1
+ 14719 69
+ 14734 480
= 15091 14743
refl 15090
law 15093
subst 15092 69 4421 4449 15094
= 15088 4752
= 15087 1
* 17 4421
* 1 15098
* 5 14122
= 15100 59
= 14122 1
* 4421 17
spec 14842 17 14843
* 69 17
= 14128 2043
refl 15105
law 15107
subst 15106 69 4421 4449 15108
= 1 14128
* 480 1
* 112 70
= 15111 15112
spec 13697 5 13698
spec 15113 17 15114
subst 15110 15105 15098 15115 15108
subst 15102 15105 15103 15109 15116
subst 15102 15103 14718 15104 15117
refl 15099
law 15119
subst 15101 15098 14718 15118 15120
* 2435 4421
spec 14823 4421 14824
* 70 4421
* 148 2195
= 15125 13489
refl 15124
law 15127
subst 15126 70 2435 5384 15128
= 1 15125
spec 14806 4421 14833
subst 15130 15124 15085 15131 15128
subst 15097 15124 15122 15129 15132
subst 15097 15122 15099 15123 15133
subst 15097 15099 14719 15121 15134
refl 15086
law 15136
subst 15096 15085 14719 15135 15137
subst 15089 15090 14732 15095 15138
+ 15071 1
* 112 15140
+ 15087 424
= 15141 15142
spec 2251 15067 2252
spec 15143 5 15144
subst 15084 15086 14732 15139 15145
refl 15081
law 15147
subst 15083 15076 14732 15146 15148
+ 1 15078
= 15079 15150
refl 15077
law 15152
subst 15151 70 2435 5384 15153
subst 15080 15081 14738 15149 15154
spec 2276 15068 5389
subst 15075 15077 14738 15155 15156
subst 15075 14738 14720 14753 15157
= 14714 424
= 14713 1
+ 15068 1
+ 15072 5
= 15162 1
+ 15067 13
+ 15071 8
+ 5 15140
= 15165 15166
* 17 2236
+ 15168 8
+ 15168 1
+ 5 15170
= 15169 15171
all 15172
spec 34 15067 1605
spec 15173 1 15174
spec 15167 5 15175
+ 15067 8
+ 15071 18
= 15178 15140
refl 15177
law 15180
subst 15179 8 13 5436 15181
+ 15072 1
+ 15071 25
= 15183 15184
+ 15168 5
+ 15186 1
= 15187 15169
all 15188
spec 23 15067 1605
spec 15189 5 15190
spec 15185 1 15191
subst 15163 15177 15164 15182 15192
subst 15163 15164 15069 15176 15193
= 14713 13
= 14712 1
* 5 14727
* 17 4495
= 15198 1
+ 5 15067
spec 4772 15067 4773
* 5 2435
+ 2262 15202
* 17 2194
+ 2233 15204
= 15205 1
+ 5 15202
+ 17 15204
= 15208 25
= 15204 1
* 64 17
spec 13767 17 13768
* 59 17
* 69 112
= 15214 2043
refl 15213
law 15216
subst 15215 59 64 14799 15217
= 1 15214
spec 84 17 14809
subst 15219 15213 15202 15220 15217
subst 15210 15213 15211 15218 15221
subst 15210 15211 15067 15212 15222
refl 15207
law 15224
subst 15209 15202 15067 15223 15225
+ 1 15204
= 15205 15227
refl 15203
law 15229
subst 15228 2262 5 2267 15230
subst 15206 15207 15200 15226 15231
spec 2273 2435 2279
subst 15199 15203 15200 15232 15233
subst 15199 15200 15068 15201 15234
= 14712 70
refl 534
law 15237
subst 15236 533 14727 14945 15238
subst 15196 15197 15068 15235 15239
refl 535
law 15241
subst 15195 534 15068 15240 15242
subst 15160 15161 15069 15194 15243
refl 536
law 15245
subst 15159 535 15069 15244 15246
subst 15066 15070 14720 15158 15247
refl 537
law 15249
subst 15065 536 14720 15248 15250
subst 14716 15047 14986 15064 15251
subst 14716 14986 14721 15046 15252
subst 14716 14721 539 14985 15253
gen 15254
gen 15255
gen 15256
mp 543 14710 15257
intro 15258
* 7101 5
* 8734 1
s 15261
= 15260 15262
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
= 58 262
imp 15270 89
all 15271
spec 11044 193 1605
spec 330 1 1605
mp 330 15273 15274
= 113 127
imp 15276 89
all 15277
imp 15278 89
imp 751 186
imp 4261 15280
spec 2145 17 2146
spec 15281 112 15282
+ 193 5
= 15284 17
spec 552 5 1605
+ 6 17
= 15287 1
+ 51 13
+ 168 5
= 1 15290
= 15290 1
+ 4680 5
= 15293 1
+ 51 18
= 15295 233
refl 3239
law 15297
subst 15296 8 13 5436 15298
+ 4680 1
+ 51 25
= 15300 15301
spec 4138 5 4139
spec 15302 1 15303
subst 15294 3239 15289 15299 15304
= 15290 13
refl 7
law 15307
subst 15306 6 2426 4792 15308
subst 15292 4136 15289 15305 15309
subst 15291 7 15289 15310 15308
+ 233 5
spec 4137 5 4140
= 15287 42
refl 15284
law 15315
subst 15314 193 233 4166 15316
subst 15288 15312 15289 15313 15317
subst 15288 15289 7 15311 15318
subst 15288 7 17 1605 15319
mp 15285 15286 15320
intro 15321
mp 554 15283 15322
mp 15279 15323 1605
mp 1437 15275 15324
* 7183 5
s 14633
= 15326 15327
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
* 7101 1
* 7100 7100
* 7100 15336
s 15337
= 15335 15338
imp 15339 89
all 15340
= 233 7100
imp 15342 89
all 15343
imp 15344 89
spec 478 511 1605
= 233 684
imp 15347 89
all 15348
imp 15349 89
imp 415 15350
imp 1809 15351
spec 422 168 1605
spec 15352 262 15353
mp 1805 15354 12516
mp 11083 15355 1605
mp 15345 15346 15356
* 7238 5
s 14618
= 15358 15359
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
all 15364
imp 15365 89
* 677 7182
* 1493 15367
+ 15368 5
* 7183 15369
= 15370 15327
imp 15371 89
all 15372
imp 15373 89
* 249 7100
* 1039 15375
+ 15376 1
spec 15364 15377 1605
* 7101 15377
* 8734 15376
s 15380
= 15379 15381
spec 15372 15376 1605
= 15370 1
* 7101 15376
+ 15385 15335
* 7183 15368
+ 15387 15326
= 15388 1
+ 15385 15338
* 7182 7182
* 7182 15391
s 15392
+ 15387 15393
= 15394 1
* 629 15376
s 15396
+ 15385 15397
* 5669 15368
s 15399
+ 15387 15400
= 15401 1
+ 7101 629
* 15403 15376
s 15404
+ 7183 5669
* 15406 15368
s 15407
* 1 15368
s 15409
= 15408 15410
= 1 8786
= 8786 1
+ 249 168
* 15414 628
s 15415
+ 677 249
* 15417 635
s 15418
= 15419 1
+ 7100 629
s 15421
= 1 15406
+ 7183 1
+ 7182 1
s 15425
= 15424 15426
spec 11 7100 1605
spec 15427 629 15428
refl 15403
law 15430
subst 15423 15403 15422 15429 15431
= 15419 193
* 15417 1
+ 687 359
= 15434 15435
* 3810 1
+ 11771 59
= 15437 15438
all 15439
spec 80 249 1605
spec 15440 168 15441
spec 15436 628 15442
refl 15416
law 15444
subst 15433 15415 15421 15443 15445
subst 15420 15422 15403 15432 15446
s 2890
= 8786 15448
s 4269
= 1 15417
addS 249 17
law 15452
refl 15414
law 15454
subst 15451 15414 15450 15453 15455
= 679 193
+ 677 112
= 1 15458
refl 4269
law 15460
subst 15459 4269 127 1605 15461
refl 677
law 15463
subst 15457 127 4269 15462 15464
subst 4943 15450 15414 15456 15465
refl 8734
law 15467
subst 15449 677 15414 15466 15468
subst 15413 15416 15403 15447 15469
subst 15412 8734 15403 15470 15468
refl 15405
law 15472
subst 15411 15403 8734 15471 15473
+ 15385 15396
s 15475
+ 15387 15399
s 15477
= 15478 193
= 1 15407
* 15406 1
* 7183 1
* 5669 1
+ 15482 15483
= 15481 15484
+ 7238 5
* 15486 1
* 7238 1
+ 15488 59
= 15487 15489
all 15490
spec 80 7101 1605
spec 15491 629 15492
spec 15485 15376 15493
refl 15404
law 15495
subst 15480 15404 15475 15494 15496
refl 15476
law 15498
subst 15479 15475 15404 15497 15499
addS 15385 15396
law 15501
subst 15402 15476 15405 15500 15502
subst 15402 15405 15381 15474 15503
+ 15387 193
= 15394 15505
= 1 15399
= 15399 1
* 168 1039
* 628 15375
* 15509 15510
* 635 15367
* 1 15512
= 15513 15392
* 249 1493
= 1 15515
= 15515 1
* 249 1898
* 677 1038
= 15519 687
refl 15518
law 15521
subst 15520 1898 628 1605 15522
+ 15071 2194
+ 4421 15524
+ 5 15525
= 1 15519
= 15519 1
* 2159 5331
* 2205 2196
= 15530 1
+ 5331 15524
spec 5495 15524 5496
* 51 5331
* 112 5331
+ 15534 15535
* 51 2196
* 127 2196
+ 15537 15538
= 15539 1
+ 5331 15535
+ 2196 15538
= 15542 5493
= 15538 1
+ 2194 15071
spec 4512 15071 4513
* 112 4421
+ 148 15547
* 127 2195
+ 146 15549
= 15550 1
+ 2194 15547
+ 2210 15549
= 15553 2213
= 15549 1
* 5 480
* 17 1541
= 15557 70
refl 15556
law 15559
subst 15558 480 2195 2457 15560
* 2194 17
* 2210 1
* 17 2248
= 15563 15564
spec 14807 112 14808
spec 15565 17 15566
* 148 17
* 146 112
= 15569 2043
refl 15568
law 15571
subst 15570 148 2194 2412 15572
= 1 15569
* 146 1
* 127 70
= 15575 15576
spec 14138 5 14139
spec 15577 17 15578
subst 15574 15568 15547 15579 15572
subst 15555 15568 15562 15573 15580
subst 15555 15562 15556 15567 15581
subst 15555 15556 15071 15561 15582
refl 15552
law 15584
subst 15554 15547 15071 15583 15585
+ 1 15549
= 15550 15587
refl 15548
law 15589
subst 15588 148 2194 2412 15590
subst 15551 15552 15545 15586 15591
* 127 25
+ 146 2248
= 15593 15594
spec 3646 5 3647
spec 15595 4421 15596
subst 15544 15548 15545 15592 15597
subst 15544 15545 15524 15546 15598
refl 15541
law 15600
subst 15543 15535 15524 15599 15601
+ 1 15538
= 15539 15603
= 15537 1
* 51 4421
+ 218 15606
+ 2403 14208
= 15608 1
+ 5 15606
+ 17 14208
= 15611 25
spec 56 4421 1605
refl 15610
law 15614
subst 15612 15606 4421 15613 15615
+ 1 14208
= 15608 15617
refl 15607
law 15619
subst 15618 218 5 2418 15620
subst 15609 15610 5331 15616 15621
spec 14228 4421 14229
subst 15605 15607 5331 15622 15623
refl 15536
law 15625
subst 15604 15534 5331 15624 15626
subst 15540 15541 15532 15602 15627
spec 2425 5331 2432
subst 15531 15536 15532 15628 15629
subst 15531 15532 15526 15533 15630
* 2159 1898
* 2205 1038
= 15633 2423
refl 15632
law 15635
subst 15634 1898 5331 5551 15636
* 1 1038
= 15519 15638
subst 15639 249 2159 2187 15522
subst 15528 15632 15529 15637 15640
subst 15528 15529 15526 15631 15641
subst 15527 15518 15526 15642 15522
* 4680 2208
* 2159 2211
= 15645 1
+ 4421 15071
+ 2208 15647
+ 2195 15168
+ 2211 15649
= 15650 1
+ 2194 15647
+ 5 15652
+ 2210 15649
+ 17 15654
= 15655 25
= 15654 1
+ 4421 15545
+ 2210 15168
+ 2195 15659
= 15660 4441
refl 15658
law 15662
subst 15661 15545 15524 15546 15663
+ 2210 4441
= 15665 4519
+ 3441 8
+ 5 4874
= 15667 15668
all 15669
spec 34 2194 1605
spec 15670 4421 15671
spec 15666 15071 15672
subst 15657 15658 15525 15664 15673
refl 15653
law 15675
subst 15656 15652 15525 15674 15676
spec 2215 15647 2220
subst 15651 15653 15526 15677 15678
* 51 2208
* 17 2208
+ 15680 15681
* 51 2211
* 112 2211
+ 15683 15684
= 15685 1
+ 2208 15681
+ 2211 15684
= 15688 2212
= 15684 1
+ 69 15204
* 112 2210
+ 480 15692
= 15693 1
+ 4421 15204
+ 2195 15692
= 15696 4441
= 15692 1
* 4421 112
spec 14842 112 14843
* 480 127
= 15701 2409
refl 15214
law 15703
subst 15702 69 4421 4449 15704
= 1 15701
spec 15113 112 15114
subst 15706 15214 15204 15707 15704
subst 15698 15214 15699 15705 15708
subst 15698 15699 15071 15700 15709
refl 15695
law 15711
subst 15697 15204 15071 15710 15712
+ 1 15692
= 15693 15714
refl 15691
law 15716
subst 15715 69 4421 4449 15717
subst 15694 15695 15647 15713 15718
* 112 25
+ 480 424
= 15720 15721
spec 2251 5 2252
spec 15722 2194 15723
subst 15690 15691 15647 15719 15724
refl 15687
law 15726
subst 15689 15681 15647 15725 15727
+ 1 15684
= 15685 15729
= 15683 1
+ 218 14879
* 51 2210
+ 2403 15733
= 15734 1
+ 5 14879
+ 17 15733
= 15737 25
spec 56 2194 1605
refl 15736
law 15740
subst 15738 14879 2194 15739 15741
+ 1 15733
= 15734 15743
refl 15732
law 15745
subst 15744 218 5 2418 15746
subst 15735 15736 2208 15742 15747
spec 14228 2194 14229
subst 15731 15732 2208 15748 15749
refl 15682
law 15751
subst 15730 15680 2208 15750 15752
subst 15686 15687 15648 15728 15753
spec 5428 2208 5429
subst 15646 15682 15648 15754 15755
subst 15646 15648 15526 15679 15756
* 4680 1039
* 2159 1493
= 15759 5426
refl 15758
law 15761
subst 15760 1039 2208 2440 15762
* 1 1493
= 15515 15764
refl 15509
law 15766
subst 15765 168 4680 5458 15767
subst 15517 15758 15644 15763 15768
subst 15517 15644 15526 15757 15769
subst 15517 15526 15518 15643 15770
subst 15517 15518 7100 15523 15771
subst 15516 15509 7100 15772 15767
* 7182 1
= 15774 15392
= 1 15512
= 15512 1
* 628 249
* 15778 7100
* 635 677
* 15780 7182
* 1 7182
= 15781 15782
spec 2891 249 2892
refl 15779
law 15785
subst 15783 15778 7100 15784 15786
= 1 15781
* 15780 1
* 635 687
= 15789 15790
* 806 5
* 15792 1
* 806 59
= 15793 15794
all 15795
spec 86 628 1605
spec 15796 249 15797
spec 15791 7100 15798
subst 15788 15779 15510 15799 15786
subst 15777 15779 15336 15787 15800
refl 15510
law 15802
subst 15776 15510 15336 15801 15803
refl 15337
law 15805
subst 15775 15336 15510 15804 15806
subst 15514 7100 15509 15773 15807
* 1493 1
* 5669 15809
* 15515 2889
= 15810 15811
* 9264 59
* 806 1
* 684 15814
= 15813 15815
all 15816
* 5646 59
* 922 70
= 15818 15819
all 15820
all 15821
spec 486 168 1605
spec 15822 628 15823
spec 15817 1039 15824
spec 15812 15375 15825
subst 15508 15511 15337 15808 15826
refl 15396
law 15828
subst 15507 15396 15337 15827 15829
refl 15390
law 15831
subst 15506 15337 15396 15830 15832
subst 15395 15398 15381 15504 15833
+ 15387 1
= 15388 15835
refl 15386
law 15837
subst 15836 15335 15338 1605 15838
subst 15389 15390 15381 15834 15839
+ 15368 1
* 7183 15841
+ 15387 15482
= 15842 15843
* 7238 8
+ 15358 15488
= 15845 15846
all 15847
spec 74 7101 1605
spec 15848 15376 15849
spec 15844 1 15850
subst 15384 15386 15381 15840 15851
mp 15382 15383 15852
intro 15853
mp 15374 15378 15854
intro 15855
mp 15366 1605 15856
intro 15857
gen 15858
mp 15341 15357 15859
intro 15860
dne 15861
mp 15334 1605 15862
intro 15863
gen 15864
mp 15272 15325 15865
intro 15866
dne 15867
mp 15269 1605 15868
intro 15869
gen 15870
mp 509 1605 15871
intro 15872
dne 15873
intro 15874
intro 15875
intro 15876
intro 15877
gen 15878
gen 15879
gen 15880
gen 15881
mp 532 15259 15882
intro 15883
* 1541 69
= 15885 1
* 112 83
* 112 69
* 127 15888
= 15889 1
* 112 13766
* 146 148
= 1 15892
spec 15577 70 15578
refl 482
law 15895
subst 15893 482 15891 15894 15896
= 15889 2248
= 15888 1
* 17 148
= 1 15900
= 15900 1
= 15900 70
refl 13766
law 15904
subst 15903 70 2435 5384 15905
subst 15902 15202 15067 15223 15906
subst 15901 13766 15067 15907 15905
* 17 64
= 15547 1
* 1 69
= 15556 59
refl 15911
law 15913
subst 15912 69 4421 4449 15914
* 2435 5
spec 14823 5 14824
* 70 5
= 15568 2435
refl 15918
law 15920
subst 15919 70 2435 5384 15921
= 1 15568
spec 14806 5 14833
subst 15923 15918 15909 15924 15921
subst 15910 15918 15916 15922 15925
subst 15910 15916 15911 15917 15926
subst 15910 15911 15067 15915 15927
= 15888 424
refl 83
law 15930
subst 15929 59 64 14799 15931
subst 15899 15909 15067 15928 15932
subst 15899 15067 13766 15908 15933
refl 15887
law 15935
subst 15898 83 13766 15934 15936
subst 15890 15891 482 15897 15937
spec 14137 59 14140
subst 15886 15887 482 15938 15939
gen 15940
gen 15941
gen 15942
gen 15943
mp 487 15884 15944
intro 15945
* 17 14717
s 15947
= 1901 15948
imp 15949 89
all 15950
imp 15951 89
s 59
* 6 15953
= 15954 473
spec 15950 15953 1605
s 64
* 193 15957
* 1 1
* 1 15959
s 15960
= 15958 15961
* 6 5
s 15963
* 9702 15964
= 15965 1
+ 15959 15960
+ 15959 15967
+ 15959 15968
+ 1 15969
+ 1 15970
+ 1 15971
+ 51 15972
+ 51 15973
* 193 193
* 193 15975
s 15976
* 6 6
* 6 15978
s 15979
= 1 15980
= 15980 1
+ 15973 51
+ 471 472
+ 471 15984
+ 471 15985
+ 5 15986
+ 5 15987
+ 5 15988
+ 51 15989
+ 15990 51
= 15991 1
+ 15972 51
+ 51 15993
+ 15989 51
+ 51 15995
= 15996 233
= 15995 1
+ 51 15971
+ 1 15999
spec 3240 15971 3242
+ 15971 51
+ 1 16002
+ 15988 51
+ 5 16004
= 16005 8
= 16004 1
+ 51 15970
+ 1 16008
spec 3240 15970 3242
+ 15970 51
+ 1 16011
+ 15987 51
+ 5 16013
= 16014 8
= 16013 1
+ 51 15969
+ 1 16017
spec 3240 15969 3242
+ 15969 51
+ 1 16020
+ 15986 51
+ 5 16022
= 16023 8
= 16022 1
+ 51 15968
+ 15959 16026
+ 471 233
+ 471 1
+ 51 16029
= 16028 16030
+ 14717 8
+ 14717 1
+ 5 16033
= 16032 16034
all 16035
spec 34 15959 1605
spec 16036 51 16037
spec 16031 15968 16038
+ 15968 51
+ 15959 16040
+ 15985 51
+ 471 16042
= 16043 16029
= 16042 1
+ 51 15967
+ 15959 16046
spec 16031 15967 16038
+ 15967 51
+ 15959 16049
+ 15984 51
+ 471 16051
= 16052 16029
= 16051 1
+ 51 15960
+ 15959 16055
spec 16031 15960 16038
+ 15960 51
+ 15959 16058
+ 472 51
+ 471 16060
= 16061 16029
+ 472 1
+ 1 472
= 16063 16064
spec 15 15960 1605
spec 16065 51 16066
refl 16059
law 16068
subst 16062 16058 16055 16067 16069
+ 15984 1
+ 471 16063
= 16071 16072
+ 14717 5
+ 16074 1
= 16075 16032
all 16076
spec 23 15959 1605
spec 16077 15960 16078
spec 16073 51 16079
subst 16054 16059 16056 16070 16080
subst 16054 16056 16046 16057 16081
refl 16050
law 16083
subst 16053 16049 16046 16082 16084
+ 15985 1
+ 471 16071
= 16086 16087
spec 16077 15967 16078
spec 16088 51 16089
subst 16045 16050 16047 16085 16090
subst 16045 16047 16026 16048 16091
refl 16041
law 16093
subst 16044 16040 16026 16092 16094
+ 15986 1
+ 471 16086
= 16096 16097
spec 16077 15968 16078
spec 16098 51 16099
subst 16025 16041 16027 16095 16100
subst 16025 16027 16017 16039 16101
refl 16021
law 16103
subst 16024 16020 16017 16102 16104
+ 15987 1
+ 5 16096
= 16106 16107
spec 22 15969 3255
spec 16108 51 16109
subst 16016 16021 16018 16105 16110
subst 16016 16018 16008 16019 16111
refl 16012
law 16113
subst 16015 16011 16008 16112 16114
+ 15988 1
+ 5 16106
= 16116 16117
spec 22 15970 3255
spec 16118 51 16119
subst 16007 16012 16009 16115 16120
subst 16007 16009 15999 16010 16121
refl 16003
law 16123
subst 16006 16002 15999 16122 16124
+ 15989 1
+ 5 16116
= 16126 16127
spec 22 15971 3255
spec 16128 51 16129
subst 15998 16003 16000 16125 16130
subst 15998 16000 15973 16001 16131
refl 15994
law 16133
subst 15997 15993 15973 16132 16134
+ 15990 1
+ 51 16126
= 16136 16137
spec 4138 15972 4139
spec 16138 51 16139
subst 15992 15994 15974 16135 16140
s 15973
= 1 15991
+ 15973 0
s 16144
+ 15990 0
s 16146
= 16147 193
add0 15973
law 16149
refl 16145
law 16151
subst 16148 16144 15973 16150 16152
addS 15973 0
law 16154
subst 15992 16145 16142 16153 16155
refl 15983
law 16157
subst 16143 15983 16142 16156 16158
= 15980 193
= 15979 1
+ 1 15959
+ 1 16162
+ 51 16163
* 233 16164
+ 5 471
+ 5 16166
+ 51 16167
* 2426 16168
= 16169 1
+ 1 15968
+ 16164 16171
+ 5 15985
+ 16168 16173
= 16174 1
+ 16163 16171
+ 51 16176
+ 16167 16173
+ 51 16178
= 16179 233
= 16178 1
+ 16162 16171
+ 1 16182
+ 16166 16173
+ 5 16184
= 16185 8
= 16184 1
+ 15959 16171
+ 1 16188
+ 471 16173
+ 5 16190
= 16191 8
+ 471 8
+ 5 16029
= 16193 16194
spec 16036 1 16037
spec 16195 15968 16196
refl 16189
law 16198
subst 16192 16188 15970 16197 16199
+ 16166 1
= 16201 16194
spec 22 15959 3255
spec 16202 16171 16203
subst 16187 16189 15971 16200 16204
refl 16183
law 16206
subst 16186 16182 15971 16205 16207
+ 16167 1
+ 5 16201
= 16209 16210
spec 22 16162 3255
spec 16211 16171 16212
subst 16181 16183 15972 16208 16213
refl 16177
law 16215
subst 16180 16176 15972 16214 16216
+ 16168 1
+ 51 16209
= 16218 16219
spec 4138 16163 4139
spec 16220 16171 16221
subst 16175 16177 15973 16217 16222
* 51 16164
* 1 16164
+ 16224 16225
* 51 16168
* 5 16168
+ 16227 16228
= 16229 1
+ 16164 16225
+ 16168 16228
= 16232 16218
= 16228 1
* 1 16163
+ 52 16235
* 5 16167
+ 2262 16237
= 16238 1
+ 1 16235
+ 5 16237
= 16241 8
= 16237 1
* 1 16162
+ 15959 16244
* 5 16166
+ 471 16246
= 16247 16029
* 5 8
+ 471 59
= 16249 16250
spec 73 1 12981
spec 16251 15959 16252
refl 16245
law 16254
subst 16248 16244 15967 16253 16255
spec 16251 16162 16252
subst 16243 16245 15968 16256 16257
refl 16240
law 16259
subst 16242 16235 15968 16258 16260
+ 1 16237
= 16238 16262
refl 16236
law 16264
subst 16263 52 1 12989 16265
subst 16239 16240 16171 16261 16266
spec 12996 16163 12997
subst 16234 16236 16171 16267 16268
refl 16231
law 16270
subst 16233 16225 16171 16269 16271
+ 1 16228
= 16229 16273
= 16227 1
* 51 16163
+ 14876 16276
* 51 16167
+ 14876 16278
= 16279 1
+ 51 16276
+ 51 16278
= 16282 233
= 16278 1
* 51 16162
+ 55 16285
* 51 16166
+ 218 16287
= 16288 1
+ 1 16285
+ 5 16287
= 16291 8
= 16287 1
* 51 15959
+ 55 16294
* 51 471
+ 218 16296
= 16297 1
+ 1 16294
+ 5 16296
= 16300 8
spec 56 15959 1605
refl 16299
law 16303
subst 16301 16294 15959 16302 16304
+ 1 16296
= 16297 16306
refl 16295
law 16308
subst 16307 55 1 5409 16309
subst 16298 16299 16162 16305 16310
spec 5416 15959 5419
subst 16293 16295 16162 16311 16312
refl 16290
law 16314
subst 16292 16285 16162 16313 16315
+ 1 16287
= 16288 16317
refl 16286
law 16319
subst 16318 55 1 5409 16320
subst 16289 16290 16163 16316 16321
spec 5416 16162 5419
subst 16284 16286 16163 16322 16323
refl 16281
law 16325
subst 16283 16276 16163 16324 16326
+ 1 16278
= 16279 16328
refl 16277
law 16330
subst 16329 14876 51 14891 16331
subst 16280 16281 16164 16327 16332
spec 14898 16163 14899
subst 16275 16277 16164 16333 16334
refl 16226
law 16336
subst 16274 16224 16164 16335 16337
subst 16230 16231 16172 16272 16338
spec 2430 1 2431
spec 2429 16164 16340
subst 16170 16226 16172 16339 16341
subst 16170 16172 15973 16223 16342
* 233 15975
* 2426 15978
= 16345 2427
= 15978 1
* 233 233
* 2426 2426
= 16349 1
+ 233 16162
spec 4137 16162 4140
* 1 233
+ 14896 16353
* 51 2426
* 5 2426
+ 16355 16356
= 16357 1
+ 233 16353
+ 2426 16356
= 16360 4136
= 16356 1
+ 52 15959
+ 2262 471
+ 1 471
= 16364 16365
refl 16363
law 16367
subst 16366 52 1 12989 16368
spec 12996 1 12997
subst 16362 16363 16162 16369 16370
refl 16359
law 16372
subst 16361 16353 16162 16371 16373
+ 1 16356
= 16357 16375
= 16355 1
+ 14876 218
= 16378 1
+ 51 55
+ 51 218
= 16381 233
refl 16380
law 16383
subst 16382 55 1 5409 16384
= 16378 5401
refl 14897
law 16387
subst 16386 14876 51 14891 16388
subst 16379 16380 233 16385 16389
spec 14898 1 14899
subst 16377 14897 233 16390 16391
refl 16354
law 16393
subst 16376 14896 233 16392 16394
subst 16358 16359 16351 16374 16395
spec 2429 233 16340
subst 16350 16354 16351 16396 16397
subst 16350 16351 16164 16352 16398
* 233 193
* 2426 6
= 16401 2427
refl 16400
law 16403
subst 16402 193 233 4166 16404
* 1 6
= 15978 16406
refl 15975
law 16408
subst 16407 193 233 4166 16409
subst 16347 16400 16348 16405 16410
subst 16347 16348 16164 16399 16411
refl 16344
law 16413
subst 16346 15975 16164 16412 16414
* 1 15978
= 15979 16416
refl 15976
law 16418
subst 16417 193 233 4166 16419
subst 16161 16344 16165 16415 16420
subst 16161 16165 15973 16343 16421
refl 15977
law 16423
subst 16160 15976 15973 16422 16424
subst 15982 16142 15983 16159 16425
subst 15982 15983 15974 16141 16426
subst 15981 15977 15974 16427 16424
+ 51 233
+ 51 16162
* 16429 16430
+ 51 2426
+ 51 16166
* 16432 16433
= 16434 1
+ 1 16171
+ 51 16436
+ 16430 16437
+ 5 16173
+ 51 16439
+ 16433 16440
= 16441 1
+ 16162 16437
+ 51 16443
+ 16166 16440
+ 51 16445
= 16446 233
= 16445 1
+ 15959 16437
+ 1 16449
+ 471 16440
+ 5 16451
= 16452 8
= 16451 1
+ 15959 16436
+ 51 16455
+ 471 16439
+ 51 16457
= 16458 233
= 16457 1
spec 16195 16171 16196
subst 16460 16189 15971 16200 16461
refl 16456
law 16463
subst 16459 16455 15971 16462 16464
spec 16031 16436 16038
subst 16454 16456 15999 16465 16466
refl 16450
law 16468
subst 16453 16449 15999 16467 16469
spec 16202 16437 16203
subst 16448 16450 16000 16470 16471
subst 16448 16000 15973 16001 16472
refl 16444
law 16474
subst 16447 16443 15973 16473 16475
+ 16433 1
+ 51 16201
= 16477 16478
spec 4138 16162 4139
spec 16479 16437 16480
subst 16442 16444 15974 16476 16481
* 51 16430
* 233 16430
+ 16483 16484
* 51 16433
* 2426 16433
+ 16486 16487
= 16488 1
+ 16430 16484
+ 16433 16487
= 16491 16477
= 16487 1
+ 1 15967
+ 16430 16494
+ 5 15984
+ 16433 16496
= 16497 1
+ 16162 16494
+ 51 16499
+ 16166 16496
+ 51 16501
= 16502 233
= 16501 1
+ 15959 16494
+ 1 16505
+ 471 16496
+ 5 16507
= 16508 8
spec 16195 15967 16196
refl 16506
law 16511
subst 16509 16505 16171 16510 16512
spec 16202 16494 16203
subst 16504 16506 16436 16513 16514
refl 16500
law 16516
subst 16503 16499 16436 16515 16517
spec 16479 16494 16480
subst 16498 16500 16437 16518 16519
* 1 16430
+ 16483 16521
* 5 16433
+ 16486 16523
= 16524 1
+ 16430 16521
+ 16433 16523
= 16527 16477
= 16523 1
+ 52 16244
+ 2262 16246
= 16531 1
+ 1 16244
+ 5 16246
= 16534 8
refl 16533
law 16536
subst 16535 16244 15967 16253 16537
+ 1 16246
= 16531 16539
refl 16530
law 16541
subst 16540 52 1 12989 16542
subst 16532 16533 16494 16538 16543
spec 12996 16162 12997
subst 16529 16530 16494 16544 16545
refl 16526
law 16547
subst 16528 16521 16494 16546 16548
+ 1 16523
= 16524 16550
= 16486 1
+ 14876 16285
+ 14876 16287
= 16554 1
+ 51 16285
+ 51 16287
= 16557 233
refl 16556
law 16559
subst 16558 16285 16162 16313 16560
= 16554 16317
refl 16553
law 16563
subst 16562 14876 51 14891 16564
subst 16555 16556 16430 16561 16565
spec 14898 16162 14899
subst 16552 16553 16430 16566 16567
refl 16522
law 16569
subst 16551 16483 16430 16568 16570
subst 16525 16526 16495 16549 16571
spec 2429 16430 16340
subst 16493 16522 16495 16572 16573
subst 16493 16495 16437 16520 16574
refl 16490
law 16576
subst 16492 16484 16437 16575 16577
+ 1 16487
= 16488 16579
refl 16485
law 16581
subst 16580 16483 16430 16568 16582
subst 16489 16490 16438 16578 16583
* 16432 1
+ 55 2427
= 16585 16586
spec 2430 233 2431
spec 16587 16430 16588
subst 16435 16485 16438 16584 16589
subst 16435 16438 15974 16482 16590
* 193 1
s 16592
* 16429 16593
* 16432 15964
= 16595 16585
= 15964 1
+ 16162 51
+ 16166 51
= 16599 1
+ 51 15959
+ 1 16601
spec 3240 15959 3242
+ 15959 51
+ 1 16604
+ 471 51
+ 5 16606
= 16607 8
= 16029 16365
spec 15 15959 1605
spec 16609 51 16610
refl 16605
law 16612
subst 16608 16604 16601 16611 16613
spec 16202 51 16203
subst 16600 16605 16602 16614 16615
subst 16600 16602 16430 16603 16616
s 16162
= 1 16599
+ 16162 0
s 16620
+ 16166 0
s 16622
= 16623 193
add0 16162
law 16625
refl 16621
law 16627
subst 16624 16620 16162 16626 16628
addS 16162 0
law 16630
subst 16600 16621 16618 16629 16631
refl 16598
law 16633
subst 16619 16598 16618 16632 16634
= 15964 193
= 15963 1
* 233 1
* 2426 5
= 16639 1
+ 55 15959
+ 218 471
= 16642 16365
refl 16641
law 16644
subst 16643 55 1 5409 16645
spec 2429 1 16340
subst 16640 16641 16162 16646 16647
= 15963 64
refl 16592
law 16650
subst 16649 193 233 4166 16651
subst 16637 16638 16162 16648 16652
refl 16593
law 16654
subst 16636 16592 16162 16653 16655
subst 16597 16618 16598 16635 16656
subst 16597 16598 16430 16617 16657
refl 16594
law 16659
subst 16596 16593 16430 16658 16660
* 1 15964
= 15965 16662
s 193
= 9702 1
+ 233 51
+ 2426 51
= 16667 1
+ 51 4144
+ 51 4147
= 16670 233
refl 16669
law 16672
subst 16671 4144 233 4146 16673
spec 4137 51 4140
subst 16668 16669 16429 16674 16675
s 233
= 1 16667
+ 233 0
s 16679
+ 2426 0
s 16681
= 16682 193
add0 233
law 16684
refl 16680
law 16686
subst 16683 16679 233 16685 16687
addS 233 0
law 16689
subst 16668 16680 16677 16688 16690
refl 16666
law 16692
subst 16678 16666 16677 16691 16693
= 9702 193
refl 16664
law 16696
subst 16695 193 233 4166 16697
subst 16665 16677 16666 16694 16698
subst 16665 16666 16429 16676 16699
* 16664 16593
refl 16701
law 16702
subst 16663 16664 16429 16700 16703
subst 15966 16594 16431 16661 16704
subst 15966 16431 15974 16591 16705
subst 15966 15974 15977 16428 16706
subst 15962 193 5 3914 16707
mp 15955 15956 16708
intro 16709
mp 15952 1605 16710
intro 16711
gen 16712
mp 196 3892 16713
intro 16714
dne 16715
intro 16716
gen 16717
mp 479 15946 16718
intro 16719
spec 198 1 1605
= 0 1
imp 16722 89
imp 415 16723
spec 189 0 1605
spec 16724 1 16725
mp 415 16726 1605
subst 5947 1 0 1605 5951
mp 16722 16727 16728
intro 16729
mp 192 16721 16730
intro 16731
gen 16732
mp 470 16720 16733
intro 16734
= 8 249
imp 16736 89
all 16737
imp 16738 89
imp 16739 454
imp 415 16740
all 16741
imp 16742 458
imp 16743 89
imp 16744 89
imp 415 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 466 16750
all 16751
= 8 0
imp 16753 89
all 16754
imp 16755 89
imp 16756 454
imp 415 16757
all 16758
imp 16759 200
imp 16760 89
imp 16761 89
imp 415 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
ind 466
= 59 168
imp 16769 89
all 16770
imp 16771 89
imp 16756 16772
imp 415 16773
all 16774
imp 102 89
imp 16775 16776
imp 16777 89
imp 16778 89
imp 330 16779
imp 16780 89
spec 16765 193 1605
mp 330 1605 15274
= 233 0
imp 16784 89
all 16785
imp 16786 89
spec 181 0 1605
spec 1818 1 1819
spec 1817 0 16789
mp 415 16790 1605
mp 16756 16791 1605
mp 16787 16788 16792
intro 16793
dne 16794
intro 16795
intro 16796
gen 16797
mp 16775 1605 16798
mp 102 16799 11572
intro 16800
mp 16778 16783 16801
intro 16802
mp 16781 16782 16803
intro 16804
mp 16767 16768 16805
= 8 677
imp 16807 89
all 16808
imp 16809 89
imp 16810 454
imp 415 16811
all 16812
imp 751 89
imp 16813 16814
imp 16815 89
imp 16816 89
imp 415 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
* 5 168
= 233 16823
imp 16824 89
all 16825
imp 16826 89
* 17 249
= 59 16828
imp 16829 89
all 16830
imp 16831 89
imp 16739 16832
imp 415 16833
all 16834
= 113 16823
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
imp 16835 16840
imp 16841 89
imp 16842 89
imp 16827 16843
imp 16844 89
spec 16820 16406 1605
= 233 168
imp 16847 89
all 16848
imp 16849 89
spec 422 1 1605
spec 421 6 16851
mp 415 16852 1605
spec 330 5 1605
mp 16850 16853 16854
mp 16827 1605 16855
= 1 168
imp 16857 89
= 70 112
imp 16859 89
all 16860
imp 16861 89
= 70 148
imp 16863 89
all 16864
imp 16865 89
imp 16862 16866
spec 435 1 1605
spec 434 5 16868
spec 16867 168 16869
imp 495 547
imp 415 16871
spec 16872 1 1605
mp 415 16873 1605
spec 437 17 14599
spec 209 168 12286
mp 16739 16876 1605
mp 16858 16877 1605
mp 358 16875 16878
mp 450 16874 16879
mp 454 16870 16880
mp 16832 1605 16881
intro 16882
= 64 16823
spec 16830 5 1605
= 2435 16828
subst 5947 1 168 1605 5951
* 1 249
= 359 16888
spec 66 168 1605
spec 16889 5 16890
subst 16886 168 1 16887 16891
mp 16884 16885 16892
intro 16893
mp 16832 1605 16894
intro 16895
mp 16858 16883 16896
intro 16897
dne 16898
intro 16899
intro 16900
gen 16901
mp 16835 1605 16902
= 8 16823
imp 16904 89
all 16905
imp 16906 89
spec 10704 1 10705
spec 12440 16406 16908
mp 121 16909 1605
spec 445 1 1605
spec 444 6 16911
mp 16850 16912 16854
mp 16907 16910 16913
mp 16839 16903 16914
intro 16915
mp 16842 16856 16916
intro 16917
mp 16845 16846 16918
intro 16919
intro 16920
mp 121 1605 1605
intro 16922
intro 16923
mp 459 1605 16924
intro 16925
dne 16926
mp 121 16921 16927
intro 16928
mp 457 1605 1605
intro 16930
intro 16931
mp 459 1605 16932
intro 16933
dne 16934
mp 457 16929 16935
intro 16936
mp 460 1605 1605
intro 16938
intro 16939
mp 462 1605 16940
intro 16941
dne 16942
mp 460 16937 16943
intro 16944
mp 462 1605 10877
intro 16946
dne 16947
mp 415 16945 16948
intro 16949
mp 463 16950 1605
mp 16822 1605 16951
intro 16952
gen 16953
mp 465 1605 16954
intro 16955
dne 16956
intro 16957
gen 16958
mp 16752 16806 16959
gen 16960
mp 468 16735 16961
intro 16962
+ 2233 1
= 16964 69
imp 16965 89
all 16966
imp 16967 89
= 25 2233
imp 16969 89
all 16970
imp 16971 89
= 113 2235
imp 16973 89
all 16974
imp 16975 89
+ 2235 1
= 16977 5
imp 16978 89
all 16979
imp 16980 89
imp 16981 121
imp 16976 16982
spec 12441 2262 12442
spec 16983 59 16984
= 5 2262
spec 12293 2262 12294
= 1 2233
refl 2262
law 16989
subst 16988 2262 5 2267 16990
mp 16986 16987 16991
mp 16972 16985 16992
= 16977 148
imp 16994 89
all 16995
imp 16996 89
imp 415 16997
imp 14416 16998
= 147 1547
imp 17000 89
all 17001
imp 17002 89
imp 108 17003
imp 4257 17004
all 17005
* 262 17
+ 17007 1
= 17008 148
imp 17009 89
all 17010
imp 17011 89
imp 108 17012
imp 1867 17013
all 17014
all 17015
spec 157 5 1605
spec 17016 5 17017
spec 17006 51 17018
spec 16999 1 17019
mp 10908 17020 10910
mp 415 17021 1605
mp 16968 16993 17022
intro 17023
gen 17024
gen 17025
mp 446 16963 17026
intro 17027
+ 4775 1
= 17029 4147
imp 17030 89
all 17031
imp 17032 89
= 2387 18
imp 17034 89
all 17035
imp 17036 89
imp 17037 12438
all 17038
spec 166 5 1605
spec 17039 1 17040
spec 164 51 17041
= 169 4147
imp 17043 89
all 17044
imp 17045 89
= 17029 168
imp 17047 89
all 17048
imp 17049 89
+ 2164 1
= 17051 249
imp 17052 89
all 17053
imp 17054 89
= 17051 5
imp 17056 89
all 17057
imp 17058 89
imp 2042 17059
imp 17055 17060
+ 2168 1
= 17062 17
imp 17063 89
all 17064
imp 17065 89
= 17062 5
imp 17067 89
all 17068
imp 17069 89
imp 108 17070
imp 17066 17071
all 17072
spec 125 4147 1605
spec 17073 6 17074
spec 17061 4144 17075
= 4147 6
imp 4777 17059
spec 110 4147 1605
spec 17078 6 17079
refl 6
law 17081
subst 16857 6 2426 4792 17082
subst 4777 2426 6 17083 4774
mp 17077 17080 17084
mp 17050 17076 17085
= 7 4147
imp 17087 89
all 17088
imp 17089 89
imp 186 2042
imp 1885 17091
spec 3311 193 3312
spec 17092 4144 17093
mp 173 17094 1605
= 193 4144
imp 4143 186
spec 110 193 1605
spec 17097 4144 17098
subst 4148 4144 233 4146 4164
subst 4143 233 4144 17100 4166
mp 17096 17099 17101
mp 17090 17095 17102
mp 17046 17086 17103
mp 17033 17042 17104
intro 17105
gen 17106
gen 17107
mp 439 17028 17108
intro 17109
= 2248 480
imp 17111 89
all 17112
imp 17113 89
* 112 64
= 17115 69
spec 17112 64 1605
* 127 4421
= 17118 1
* 424 5
* 1547 17
= 17121 2435
refl 17120
law 17123
subst 17122 424 17 1605 17124
= 1 17121
spec 14138 1 14139
spec 13696 5 17127
subst 17126 17120 17115 17128 17124
subst 17119 17120 69 17125 17129
mp 17116 17117 17130
intro 17131
mp 17114 1605 17132
intro 17133
gen 17134
mp 427 1605 17135
intro 17136
dne 17137
intro 17138
gen 17139
gen 17140
gen 17141
mp 436 17110 17142
intro 17143
+ 14876 1
= 17145 69
imp 17146 89
all 17147
imp 17148 89
= 233 14876
imp 17150 89
all 17151
imp 17152 89
= 17145 5
imp 17154 89
all 17155
imp 17156 89
imp 17157 415
imp 17153 17158
spec 1818 14876 1819
spec 17159 59 17160
= 51 14876
= 51 1
imp 17163 415
spec 110 51 1605
spec 17164 14876 17165
= 1 14876
refl 14876
law 17168
subst 17167 14876 51 14891 17169
mp 17162 17166 17170
mp 17153 17161 17171
= 17145 148
imp 17173 89
all 17174
imp 17175 89
imp 415 17176
imp 609 17177
= 12496 1547
imp 17179 89
all 17180
imp 17181 89
imp 108 17182
imp 491 17183
all 17184
spec 12511 5 12512
spec 17185 51 17186
spec 17178 1 17187
mp 411 17188 1605
mp 415 17189 1605
mp 17149 17172 17190
intro 17191
intro 17192
gen 17193
gen 17194
mp 423 17144 17195
intro 17196
imp 387 89
all 17198
= 11590 17
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 732 17204
imp 17205 89
imp 17206 89
all 17207
imp 17208 89
* 193 5
spec 371 17210 1605
spec 17209 17 17211
imp 740 89
all 17213
imp 17214 89
spec 17213 1 1605
imp 11597 740
* 512 1
+ 17218 5
= 17219 628
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
imp 10568 17224
imp 17225 89
imp 17226 10944
all 17227
= 380 635
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
imp 378 17233
imp 17234 89
= 635 389
imp 17236 89
all 17237
imp 17238 89
imp 17239 89
imp 378 17240
imp 17241 89
imp 17235 17242
all 17243
all 17244
spec 400 112 1605
spec 17245 17 17246
spec 17228 5 17247
spec 17217 1 17248
mp 387 17249 1605
mp 396 17216 17250
intro 17251
mp 17215 1605 17252
intro 17253
gen 17254
mp 17199 17212 17255
intro 17256
dne 17257
gen 17258
gen 17259
gen 17260
mp 407 17197 17261
intro 17262
mp 386 1605 11720
intro 17264
dne 17265
mp 378 1605 17266
mp 384 1605 1605
intro 17268
intro 17269
mp 386 1605 17270
intro 17271
dne 17272
spec 266 1 1605
= 1 11733
subst 17275 380 127 1605 11741
subst 1877 380 389 11742 17276
mp 390 17274 17277
intro 17278
mp 268 1605 17279
intro 17280
gen 17281
mp 383 17273 17282
intro 17283
dne 17284
mp 393 17267 17285
intro 17286
intro 17287
gen 17288
gen 17289
gen 17290
gen 17291
mp 401 17263 17292
intro 17293
= 360 168
imp 17295 89
all 17296
imp 17297 89
imp 17298 89
imp 358 17299
imp 17300 89
imp 17301 89
all 17302
imp 17303 89
imp 370 17304
all 17305
= 3919 0
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
imp 3918 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
ind 370
+ 58 0
= 17318 0
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
imp 330 17323
imp 17324 89
spec 17314 0 1605
* 193 0
+ 17327 0
= 17328 0
spec 17320 0 1605
* 6 0
+ 17331 0
= 17332 1
mul0 193
law 17334
add0 17327
law 17336
subst 17333 17327 0 17335 17337
mp 17329 17330 17338
intro 17339
mp 17322 16783 17340
intro 17341
mp 17325 17326 17342
intro 17343
mp 17316 17317 17344
+ 687 5
= 17346 249
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
imp 3934 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
mp 364 1605 1605
intro 17357
intro 17358
mp 366 1605 17359
intro 17360
dne 17361
+ 11771 5
= 17363 677
imp 17364 89
all 17365
imp 17366 89
imp 17367 89
imp 3949 17368
imp 17369 89
imp 17370 89
all 17371
imp 17372 89
= 6 249
imp 17374 89
+ 7378 1
= 17376 677
imp 17377 89
all 17378
imp 17379 89
+ 687 168
= 17381 249
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17380 17386
imp 17387 89
spec 17371 6 1605
imp 4771 89
= 251 5
imp 17391 89
all 17392
imp 17393 89
imp 17390 17394
imp 2042 17395
spec 210 6 1605
spec 17396 249 17397
mp 10916 17398 1605
mp 17375 17399 1605
mp 17380 1605 17400
+ 359 6
= 17402 168
spec 17383 1 1605
+ 684 168
= 17405 1
s 360
s 11763
= 17408 193
refl 17407
law 17410
subst 17409 360 17 1605 17411
addS 359 5
law 17413
subst 17406 17407 168 17412 17414
mp 17403 17404 17415
intro 17416
mp 17385 17401 17417
intro 17418
mp 17388 17389 17419
intro 17420
mp 17373 1605 17421
intro 17422
+ 687 0
= 17424 249
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
imp 1809 17429
imp 17430 89
spec 17371 0 1605
spec 330 112 1605
mp 1809 1605 17433
* 249 193
+ 17435 0
= 17436 168
spec 17426 193 1605
+ 12184 0
= 17439 1
+ 359 249
= 12029 1
+ 64 1
+ 64 168
= 17443 17444
= 1 677
subst 16857 6 249 1605 17082
refl 249
law 17448
subst 17446 249 6 17447 17449
+ 58 6
refl 17451
law 17452
subst 17445 6 249 17450 17453
subst 17442 17402 168 17415 17454
mulS 249 1
law 17456
add0 17435
law 17458
subst 17440 17435 17441 17457 17459
subst 17440 17441 168 17455 17460
mp 17437 17438 17461
intro 17462
mp 17428 17434 17463
intro 17464
mp 17431 17432 17465
intro 17466
mp 17373 1605 17467
intro 17468
mp 17375 17423 17469
intro 17470
dne 17471
mp 17373 1605 17472
intro 17473
gen 17474
mp 363 17362 17475
intro 17476
dne 17477
intro 17478
mp 366 1605 11921
intro 17480
dne 17481
mp 358 17479 17482
mp 17356 1605 17483
intro 17484
gen 17485
mp 369 1605 17486
intro 17487
dne 17488
intro 17489
gen 17490
mp 17306 17345 17491
gen 17492
mp 372 17294 17493
intro 17494
s 216
= 17496 225
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
imp 223 17501
imp 17502 89
= 17496 241
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
imp 239 17508
imp 17509 89
= 17496 264
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
imp 261 17515
imp 17516 89
= 17496 279
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
imp 277 17522
imp 17523 89
= 17496 298
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
imp 296 17529
imp 17530 89
imp 17524 17531
imp 17517 17532
imp 335 17533
all 17534
all 17535
all 17536
imp 17510 89
imp 17537 17538
imp 17539 89
imp 17540 89
imp 17510 17541
imp 17542 89
imp 17543 89
imp 17503 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
spec 352 17496 1605
s 14876
= 217 17551
imp 17552 89
all 17553
imp 17554 89
* 1 17551
+ 17556 51
= 17496 17557
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
imp 17555 17562
imp 17563 89
* 216 51
s 17565
= 233 17566
imp 17567 89
all 17568
imp 17569 89
* 1 17566
+ 17571 0
= 17496 17572
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
imp 17570 17577
imp 17578 89
* 249 51
s 17580
= 169 17581
imp 17582 89
all 17583
imp 17584 89
* 1 17581
+ 17586 17
= 17496 17587
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
imp 17585 17592
imp 17593 89
* 250 51
s 17595
= 7 17596
imp 17597 89
all 17598
imp 17599 89
* 1 17596
+ 17601 5
= 17496 17602
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
imp 17600 17607
imp 17608 89
* 290 51
s 17610
= 289 17611
imp 17612 89
all 17613
imp 17614 89
* 1 17611
+ 17616 287
= 17496 17617
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
imp 17615 17622
imp 17623 89
imp 17609 17624
imp 17594 17625
imp 335 17626
all 17627
all 17628
all 17629
imp 17579 89
imp 17630 17631
imp 17632 89
imp 17633 89
imp 17579 17634
imp 17635 89
imp 17636 89
imp 17564 17637
imp 17638 89
spec 17547 51 1605
+ 216 0
= 17641 17551
spec 17553 0 1605
= 17641 1
+ 51 51
= 1 17551
= 17551 1
= 1 17645
= 17645 1
+ 51 0
s 17650
= 17651 193
add0 51
law 17653
refl 17651
law 17655
subst 17652 17650 51 17654 17656
addS 51 0
law 17658
subst 17649 17651 216 17657 17659
refl 17645
law 17661
subst 17648 17645 216 17660 17662
= 17551 193
refl 17551
law 17665
subst 17664 14876 51 14891 17666
subst 17647 216 17645 17663 17667
subst 17646 17551 17645 17668 17666
+ 17645 0
add0 17645
law 17671
= 17641 4150
refl 17641
law 17674
subst 17673 216 17645 17663 17675
subst 17644 17670 17645 17672 17676
subst 17644 17645 17551 17669 17677
mp 17642 17643 17678
intro 17679
mp 17555 1605 17680
* 51 17551
+ 17682 51
= 17496 17683
spec 17559 51 1605
= 17496 1
+ 51 17645
= 1 17683
= 17683 1
+ 17645 51
+ 17645 1
= 17691 16429
spec 4138 51 4139
spec 17692 51 17693
= 17683 4144
= 17682 1
* 51 17645
= 17697 1
+ 14876 14876
= 17699 1
+ 51 14876
= 17701 233
refl 17701
law 17703
subst 17702 14876 51 14891 17704
+ 1 14876
= 17699 17706
refl 17699
law 17708
subst 17707 14876 51 14891 17709
subst 17700 17701 17645 17705 17710
spec 14898 51 14899
subst 17698 17699 17645 17711 17712
= 17682 55
refl 17682
law 17715
subst 17714 17551 17645 17668 17716
subst 17696 17697 17645 17713 17717
refl 17683
law 17719
subst 17695 17682 17645 17718 17720
subst 17689 17690 17687 17694 17721
subst 17688 17683 17687 17722 17720
s 17645
= 1 17690
= 17690 1
s 17670
= 17727 193
refl 17727
law 17729
subst 17728 17670 17645 17672 17730
addS 17645 0
law 17732
subst 17726 17727 17724 17731 17733
refl 17690
law 17735
subst 17725 17690 17724 17734 17736
= 17496 193
refl 17496
law 17739
subst 17738 216 17645 17663 17740
subst 17686 17724 17690 17737 17741
subst 17686 17690 17687 17694 17742
subst 17686 17687 17683 17723 17743
mp 17684 17685 17744
intro 17745
mp 17561 17681 17746
intro 17747
mp 17564 1605 17748
+ 51 216
= 17750 17566
spec 17568 216 1605
= 17750 1
= 1 17566
= 17566 1
= 17566 193
= 17565 1
* 17645 51
= 17758 1
* 17645 1
+ 55 55
= 17760 17761
spec 2430 51 2431
spec 17762 51 17763
subst 17759 17699 17645 17711 17764
= 17565 52
refl 17565
law 17767
subst 17766 216 17645 17663 17768
subst 17757 17758 17645 17765 17769
refl 17566
law 17771
subst 17756 17565 17645 17770 17772
subst 17755 17724 17690 17737 17773
subst 17755 17690 17687 17694 17774
subst 17754 17566 17687 17775 17772
= 17750 233
refl 17750
law 17778
subst 17777 216 17645 17663 17779
subst 17753 17687 17566 17776 17780
mp 17751 17752 17781
intro 17782
mp 17570 1605 17783
* 51 17566
+ 17785 0
= 17496 17786
spec 17574 51 1605
= 1 17786
= 17786 1
+ 17687 0
add0 17687
law 17792
= 17786 4150
= 17785 1
* 51 17687
= 17796 1
+ 14876 17697
= 17798 1
+ 51 17697
= 17800 233
refl 17800
law 17802
subst 17801 17697 17645 17713 17803
+ 1 17697
= 17798 17805
refl 17798
law 17807
subst 17806 14876 51 14891 17808
subst 17799 17800 17687 17804 17809
spec 14898 17645 14899
subst 17797 17798 17687 17810 17811
= 17785 55
refl 17785
law 17814
subst 17813 17566 17687 17775 17815
subst 17795 17796 17687 17812 17816
refl 17786
law 17818
subst 17794 17785 17687 17817 17819
subst 17790 17791 17687 17793 17820
subst 17789 17786 17687 17821 17819
subst 17686 17687 17786 17822 17743
mp 17787 17788 17823
intro 17824
mp 17576 17784 17825
intro 17826
mp 17579 1605 17827
= 251 249
imp 17829 89
all 17830
imp 17831 89
spec 181 168 1605
= 5558 51
imp 17834 89
all 17835
imp 17836 89
imp 415 7364
imp 17837 17838
spec 7377 51 7379
spec 17839 168 17840
mp 335 17841 1605
mp 1805 17842 12516
mp 17832 17833 17843
intro 17844
dne 17845
intro 17846
intro 17847
intro 17848
gen 17849
gen 17850
gen 17851
mp 17630 1605 17852
mp 17579 17853 17827
intro 17854
mp 17633 17828 17855
intro 17856
mp 17636 17749 17857
intro 17858
mp 17639 17640 17859
intro 17860
mp 17549 17550 17861
intro 17862
mp 354 17495 17863
intro 17864
spec 1826 1 1827
mp 97 17866 2484
gen 17867
mp 331 17865 17868
intro 17869
imp 255 17533
all 17871
all 17872
all 17873
imp 17503 89
imp 17874 17875
imp 17876 89
imp 17877 89
imp 17510 17878
imp 17879 89
imp 17880 89
imp 17503 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
spec 324 17496 1605
imp 255 17626
all 17888
all 17889
all 17890
imp 17564 89
imp 17891 17892
imp 17893 89
imp 17894 89
imp 17579 17895
imp 17896 89
imp 17897 89
imp 17564 17898
imp 17899 89
spec 17884 51 1605
= 2 249
imp 17902 89
all 17903
imp 17904 89
= 5558 0
imp 17906 89
all 17907
imp 17908 89
imp 97 7364
imp 17909 17910
spec 7377 0 7379
spec 17911 168 17912
mp 255 17913 1605
spec 97 168 1605
mp 17905 17914 17915
mp 17832 17833 17916
intro 17917
dne 17918
intro 17919
intro 17920
intro 17921
gen 17922
gen 17923
gen 17924
mp 17891 1605 17925
mp 17564 17926 17748
intro 17927
mp 17894 17828 17928
intro 17929
mp 17897 17749 17930
intro 17931
mp 17900 17901 17932
intro 17933
mp 17886 17887 17934
intro 17935
mp 326 17870 17936
intro 17937
spec 3311 1 3312
spec 2144 5 17939
spec 11302 1 11303
mp 108 17941 1605
mp 187 17942 1605
mp 186 17940 17943
mp 204 17944 1605
mp 10960 10961 17945
intro 17946
dne 17947
intro 17948
intro 17949
gen 17950
gen 17951
mp 215 17938 17952
intro 17953
mp 192 16721 1605
spec 3806 1 1605
= 3799 1
= 1 133
refl 135
law 17959
subst 17958 135 17 1605 17960
subst 6687 17 135 17961 6755
= 3799 128
+ 112 193
+ 127 6
= 1 17965
= 17965 1
+ 112 233
+ 127 2426
= 17969 1
+ 51 113
+ 51 1445
= 17972 233
refl 17971
law 17974
subst 17973 113 2305 4209 17975
+ 127 233
+ 51 128
= 17977 17978
spec 4835 51 4836
spec 17979 1 17980
subst 17970 17971 4132 17976 17981
= 17965 128
refl 17964
law 17984
subst 17983 193 233 4166 17985
subst 17967 17968 4132 17982 17986
subst 17966 17964 4132 17987 17985
+ 2159 1
+ 2205 5
= 17990 1
+ 2205 1
= 17992 17978
spec 4138 112 4139
spec 17993 1 17994
subst 17991 17971 4132 17976 17995
= 3799 13
refl 781
law 17998
subst 17997 249 2159 2187 17999
subst 17957 17989 4132 17996 18000
subst 17957 4132 17964 17988 18001
subst 17963 193 5 3914 18002
subst 17957 135 17 17962 18003
mp 1484 17956 18004
intro 18005
mp 3808 1605 18006
intro 18007
gen 18008
mp 196 17955 18009
intro 18010
dne 18011
mp 1487 1605 18012
intro 18013
= 112 113
= 1 2171
refl 4778
law 18017
subst 18016 4778 17 5448 18018
subst 18015 0 1 16728 18019
subst 1655 25 5 1605 18020
mp 37 1605 18021
intro 18022
dne 18023
mp 1487 1605 18024
intro 18025
mp 192 18014 18026
intro 18027
dne 18028
mp 1487 1605 18029
intro 18030
gen 18031
mp 107 1605 18032
intro 18033
dne 18034
intro 18035
intro 18036
gen 18037
gen 18038
mp 211 17954 18039
intro 18040
= 8 168
imp 18042 89
all 18043
imp 18044 89
imp 1474 18045
all 18046
imp 206 18047
all 18048
imp 97 89
imp 18050 16756
all 18051
ind 206
mp 97 1605 2484
intro 18054
dne 18055
intro 18056
gen 18057
mp 18052 18053 18058
= 25 249
imp 18060 89
all 18061
imp 18062 89
spec 175 1 1605
spec 174 17 18064
imp 16814 495
spec 18066 1 1605
imp 751 1846
spec 175 17 1605
spec 18068 1 18069
mp 121 18070 1605
subst 1813 193 5 3914 18071
mp 1487 1605 18072
intro 18073
mp 458 18067 18074
mp 450 18065 18075
subst 16810 193 5 3914 18076
mp 18063 1605 18077
intro 18078
gen 18079
mp 196 17955 18080
intro 18081
dne 18082
mp 18045 1605 18083
intro 18084
spec 97 6 1605
subst 16739 0 1 16728 18086
mp 18045 1605 18087
intro 18088
mp 192 18085 18089
intro 18090
dne 18091
intro 18092
gen 18093
intro 18094
gen 18095
mp 18049 18059 18096
mp 207 18041 18097
intro 18098
= 193 0
imp 18100 89
= 6 193
imp 18102 89
all 18103
imp 18104 89
imp 18101 18105
imp 198 18106
all 18107
= 0 0
imp 18109 89
= 0 193
imp 18111 89
all 18112
imp 18113 89
imp 18110 18114
ind 198
refl 0
law 18117
mp 18109 1605 18118
intro 18119
dne 18120
intro 18121
mp 18115 18116 18122
= 193 193
spec 18103 1 1605
refl 193
law 18126
mp 18124 18125 18127
intro 18128
intro 18129
intro 18130
gen 18131
mp 18108 18123 18132
mp 199 18099 18133
intro 18134
mp 186 17940 1605
spec 110 1 1605
spec 109 5 18137
subst 3328 5 1 1605 3334
mp 5947 18138 18139
mp 204 18136 18140
mp 10960 10961 18141
intro 18142
intro 18143
gen 18144
gen 18145
mp 190 18135 18146
intro 18147
nz 1
law 18149
+ 5 193
= 18151 4152
+ 1 6
= 18153 4150
= 6 0
imp 18154 18155
+ 1 168
= 18157 13
= 168 5
imp 18158 18159
all 18160
spec 46 193 1605
spec 18161 0 18162
spec 18156 5 18163
+ 17 6
= 18165 1
= 1 4778
refl 4152
law 18168
subst 18167 4152 5 4782 18169
subst 15292 5 4152 18170 1605
+ 17 2426
= 18172 1
+ 17 233
= 18174 15301
spec 5351 51 5352
spec 18175 1 18176
subst 18173 3239 15289 15299 18177
= 18165 25
refl 18151
law 18180
subst 18179 193 233 4166 18181
subst 18166 3238 15289 18178 18182
subst 18166 15289 7 15311 18183
subst 18166 7 4152 18171 18184
mp 18152 18164 18185
mp 18100 18150 18186
mp 89 1605 18187
intro 18188
gen 18189
mp 179 1605 18190
intro 18191
dne 18192
intro 18193
gen 18194
mp 182 18148 18195
intro 18196
spec 1883 1 1605
= 3793 193
= 1 135
refl 25
law 18201
subst 18200 25 5 1605 18202
subst 3328 5 25 18203 3334
+ 51 42
= 1 1478
= 1478 1
+ 42 51
+ 5 112
+ 18209 51
= 18210 1
+ 1 4680
spec 3240 17 3242
+ 1 4775
+ 5 2164
= 18215 8
refl 18214
law 18217
subst 18216 4775 4680 5443 18218
+ 18209 1
= 18220 5349
spec 22 17 3255
spec 18221 51 18222
subst 18211 18214 18212 18219 18223
subst 18211 18212 18205 18213 18224
s 42
= 1 18210
+ 42 0
s 18228
+ 18209 0
s 18230
= 18231 193
add0 42
law 18233
refl 18229
law 18235
subst 18232 18228 42 18234 18236
addS 42 0
law 18238
subst 18211 18229 18226 18237 18239
refl 18208
law 18241
subst 18227 18208 18226 18240 18242
= 1478 193
spec 2306 1 2307
refl 3856
law 18246
subst 18244 25 42 18245 18247
subst 18207 18226 18208 18243 18248
subst 18207 18208 18205 18225 18249
subst 18206 3856 18205 18250 18247
+ 2159 5
= 18252 1
+ 51 135
= 18254 233
refl 15301
law 18256
subst 18255 25 42 18245 18257
= 17989 17971
spec 4138 17 4139
spec 18259 1 18260
subst 18253 15301 18205 18258 18261
= 3793 13
refl 169
law 18264
subst 18263 168 4680 5458 18265
subst 3861 15300 18205 18262 18266
subst 3861 18205 3856 18251 18267
subst 18199 25 5 18204 18268
mp 170 18198 18269
intro 18270
mp 1885 1605 18271
intro 18272
gen 18273
mp 107 1605 18274
intro 18275
dne 18276
intro 18277
gen 18278
gen 18279
mp 176 18197 18280
intro 18281
spec 130 1 1605
+ 113 5
= 18284 18
= 2387 113
= 1445 112
imp 18286 18287
= 10400 8
= 4090 5
imp 18289 18290
all 18291
spec 40 113 1605
spec 18292 17 18293
spec 18288 5 18294
+ 1445 17
= 18296 1
+ 1 18209
+ 133 5
= 1 18299
= 18299 1
+ 17 127
+ 18302 5
= 18303 1
+ 5 2305
spec 32 112 5471
+ 17 1445
= 18307 25
refl 5349
law 18309
subst 18308 113 2305 4209 18310
+ 18302 1
+ 17 128
= 18312 18313
spec 2218 112 2219
spec 18314 1 18315
subst 18304 5349 18305 18311 18316
subst 18304 18305 18298 18306 18317
= 18299 13
spec 2165 5 2166
refl 159
law 18321
subst 18319 135 18209 18320 18322
subst 18301 18220 18298 18318 18323
subst 18300 159 18298 18324 18322
+ 2305 5
+ 4173 17
= 18327 1
+ 1 135
+ 5 133
= 18330 8
refl 18329
law 18332
subst 18331 135 18209 18320 18333
spec 4185 5 4186
subst 18328 18329 18298 18334 18335
= 18296 42
refl 18284
law 18338
subst 18337 113 2305 4209 18339
subst 18297 18326 18298 18336 18340
subst 18297 18298 159 18325 18341
subst 18297 159 18 1605 18342
mp 18285 18295 18343
mp 114 18283 18344
intro 18345
mp 132 1605 18346
intro 18347
gen 18348
mp 162 1605 18349
intro 18350
dne 18351
intro 18352
gen 18353
gen 18354
gen 18355
mp 167 18282 18356
intro 18357
+ 3516 1
= 18359 146
imp 18360 89
all 18361
imp 18362 89
+ 2880 1
= 18364 3516
imp 18365 89
all 18366
imp 18367 89
+ 2194 2248
+ 3516 18369
= 18370 146
spec 18366 18369 1605
+ 2210 64
+ 2880 18373
= 18374 2043
= 1 12740
refl 591
law 18377
subst 18376 591 127 1605 18378
subst 2008 127 591 18379 2010
* 12740 5
+ 2210 18381
+ 2880 18382
* 12740 1
= 18383 18384
= 1 1445
refl 113
law 18387
subst 18386 113 17 1605 18388
subst 6687 17 113 18389 6755
= 18383 1
+ 2194 3441
+ 2072 18392
+ 64 18393
* 591 113
* 12740 1445
= 1 18396
= 18396 1
+ 5 262
* 18399 2305
+ 17 628
* 18401 4173
= 18402 1
+ 64 2194
+ 2072 3441
+ 18404 18405
+ 4421 2210
+ 12796 2776
+ 18407 18408
= 18409 1
+ 2194 18405
+ 64 18411
+ 2210 18408
+ 4421 18413
= 18414 13524
+ 2210 12823
+ 12796 2213
= 18416 18417
spec 15670 2072 15671
spec 18418 3441 18419
refl 18412
law 18421
subst 18415 18411 18393 18420 18422
+ 18407 1
+ 4421 2213
= 18424 18425
spec 13621 2194 13622
spec 18426 18405 18427
subst 18410 18412 18394 18423 18428
* 5 2305
* 262 2305
+ 18430 18431
* 17 4173
* 628 4173
+ 18433 18434
= 18435 1
+ 18404 18431
+ 18407 18434
= 18438 18424
= 18434 1
+ 3050 3516
+ 3054 2880
= 18442 1
+ 2072 3516
+ 12796 2880
= 18445 12823
refl 18444
law 18447
subst 18446 3516 3441 3523 18448
= 18442 3527
refl 18441
law 18451
subst 18450 3050 2072 13349 18452
subst 18443 18444 18405 18449 18453
spec 3029 1 3030
spec 3056 112 18455
subst 18440 18441 18405 18454 18456
refl 18437
law 18458
subst 18439 18431 18405 18457 18459
+ 1 18434
= 18435 18461
= 18433 1
+ 59 2194
+ 69 2210
= 18465 2265
refl 18464
law 18467
subst 18466 59 64 14799 18468
spec 2277 1 2278
spec 72 112 18470
subst 18463 18464 18404 18469 18471
refl 18432
law 18473
subst 18462 18430 18404 18472 18474
subst 18436 18437 18406 18460 18475
* 18401 1
+ 70 3022
= 18477 18478
spec 2292 262 2293
spec 18479 2305 18480
subst 18403 18432 18406 18476 18481
subst 18403 18406 18394 18429 18482
* 18399 113
* 18401 1445
= 18485 18477
refl 18484
law 18487
subst 18486 113 2305 4209 18488
* 1 1445
= 18396 18490
spec 3087 5 3088
refl 18395
law 18493
subst 18491 591 18399 18492 18494
subst 18398 18484 18400 18489 18495
subst 18398 18400 18394 18483 18496
subst 18397 18395 18394 18497 18494
+ 2072 2194
+ 64 18499
+ 3441 18500
+ 12796 2210
+ 4421 18502
+ 2776 18503
= 18504 1
+ 3441 18499
+ 64 18506
+ 2776 18502
+ 4421 18508
= 18509 13524
= 18508 1
+ 3441 2194
+ 2072 18512
+ 2776 2210
+ 12796 18514
= 18515 12823
= 3457 3633
spec 15 3441 1605
spec 18517 2194 18518
refl 18513
law 18520
subst 18516 18512 18392 18519 18521
+ 2776 12823
+ 12796 3457
= 18523 18524
+ 2787 8
+ 5 2803
= 18526 18527
all 18528
spec 34 3441 1605
spec 18529 2072 18530
spec 18525 2194 18531
subst 18511 18513 18393 18522 18532
refl 18507
law 18534
subst 18510 18506 18393 18533 18535
+ 2776 13524
+ 4421 3457
= 18537 18538
spec 18529 64 18530
spec 18539 18499 18540
subst 18505 18507 18394 18536 18541
+ 2194 3658
+ 3441 18543
+ 2776 18382
= 18545 3457
= 18382 1
+ 64 2072
+ 2194 18548
+ 4421 12796
+ 2210 18550
= 18551 1
+ 2194 2072
+ 64 18553
+ 2210 12796
+ 4421 18555
= 18556 13524
spec 4512 2072 4513
refl 18554
law 18559
subst 18557 18553 18499 18558 18560
+ 2210 13524
= 18562 18425
spec 15670 64 15671
spec 18563 2072 18564
subst 18552 18554 18500 18561 18565
= 18382 2213
= 18381 1
* 18399 1
* 18401 5
= 18570 1
+ 59 3050
+ 69 3054
= 18573 1
+ 64 3050
+ 4421 3054
= 18576 13524
refl 18575
law 18578
subst 18577 3050 2072 13349 18579
= 18573 13353
refl 18572
law 18582
subst 18581 59 64 14799 18583
subst 18574 18575 18548 18580 18584
spec 18479 1 18480
subst 18571 18572 18548 18585 18586
= 18381 64
refl 3658
law 18589
subst 18588 591 18399 18492 18590
subst 18568 18569 18548 18587 18591
refl 18543
law 18593
subst 18567 3658 18548 18592 18594
subst 18547 18549 18500 18566 18595
refl 18544
law 18597
subst 18546 18543 18500 18596 18598
+ 1 18382
= 18383 18600
+ 3516 18543
refl 18602
law 18603
subst 18601 3516 3441 3523 18604
subst 18391 18544 18501 18599 18605
subst 18391 18501 18394 18542 18606
subst 18391 18394 18395 18498 18607
subst 18385 113 17 18390 18608
subst 18375 591 127 18380 18609
mp 18371 18372 18610
intro 18611
mp 18368 1605 18612
intro 18613
gen 18614
mp 116 1605 18615
intro 18616
dne 18617
mp 18363 1605 18618
intro 18619
gen 18620
mp 131 1605 18621
intro 18622
dne 18623
intro 18624
intro 18625
gen 18626
gen 18627
gen 18628
gen 18629
mp 158 18358 18630
intro 18631
+ 262 112
+ 18633 1
= 18634 133
imp 18635 89
all 18636
imp 18637 89
+ 628 127
+ 18639 1
= 18640 18633
imp 18641 89
all 18642
imp 18643 89
+ 18633 8
= 18645 133
spec 18642 8 1605
+ 18639 18
= 18648 2305
+ 12740 1
= 18648 18650
= 18648 1
+ 5 8440
+ 1 18653
+ 591 113
+ 12740 1445
= 1 18656
= 18656 1
+ 18399 2305
+ 18401 4173
= 18660 1
+ 1 8440
+ 5 18662
spec 32 8440 5471
+ 262 2305
+ 5 18665
+ 628 4173
+ 17 18667
= 18668 25
= 18667 1
+ 1 18633
+ 5 18639
= 18672 8
spec 3087 112 3088
refl 18671
law 18675
subst 18673 18633 8440 18674 18676
spec 2810 1 2811
spec 3461 112 18678
subst 18670 18671 18662 18677 18679
refl 18666
law 18681
subst 18669 18665 18662 18680 18682
+ 18401 1
+ 17 1868
= 18684 18685
spec 2218 262 2219
spec 18686 2305 18687
subst 18661 18666 18663 18683 18688
subst 18661 18663 18654 18664 18689
+ 18399 113
+ 18401 1445
= 18692 18684
refl 18691
law 18694
subst 18693 113 2305 4209 18695
+ 1 1445
= 18656 18697
refl 18655
law 18699
subst 18698 591 18399 18492 18700
subst 18658 18691 18659 18696 18701
subst 18658 18659 18654 18690 18702
subst 18657 18655 18654 18703 18700
+ 8440 13
+ 127 628
+ 18706 2202
= 18707 1
+ 1 18399
+ 112 18709
+ 5 18401
+ 127 18711
= 18712 1
+ 112 18399
+ 1 18714
+ 127 18401
+ 5 18716
= 18717 8
+ 127 25
= 18719 18313
spec 4835 5 4836
spec 18720 262 18721
refl 18715
law 18723
subst 18718 18714 18653 18722 18724
spec 2336 18399 13287
subst 18713 18715 18654 18725 18726
+ 262 13
+ 112 18728
+ 628 2202
+ 127 18730
= 18731 128
= 18730 1
+ 1 591
+ 5 12740
= 18735 8
refl 18734
law 18737
subst 18736 591 18399 18492 18738
spec 3461 5 18678
subst 18733 18734 18709 18739 18740
refl 18729
law 18742
subst 18732 18728 18709 18741 18743
+ 18706 1
+ 127 1868
= 18745 18746
spec 3608 262 3609
spec 18747 13 18748
subst 18708 18729 18710 18744 18749
subst 18708 18710 18654 18727 18750
+ 8440 8
+ 18706 18
= 18753 18745
refl 18752
law 18755
subst 18754 8 13 5436 18756
+ 1 18
= 18648 18758
refl 18645
law 18760
subst 18759 18633 8440 18674 18761
subst 18652 18752 18705 18757 18762
subst 18652 18705 18654 18751 18763
subst 18652 18654 18655 18704 18764
subst 18651 113 17 18390 18765
subst 18649 591 127 18380 18766
mp 18646 18647 18767
intro 18768
mp 18644 1605 18769
intro 18770
gen 18771
mp 116 1605 18772
intro 18773
dne 18774
mp 18638 1605 18775
intro 18776
gen 18777
mp 131 1605 18778
intro 18779
dne 18780
intro 18781
intro 18782
gen 18783
gen 18784
gen 18785
gen 18786
mp 145 18632 18787
intro 18788
= 2334 17
spec 1865 8 1605
+ 262 18
= 18792 1
= 18792 13
= 1 4090
subst 18795 1445 112 1605 10528
subst 6446 112 1445 18796 6683
+ 1 4173
+ 4090 5
= 1 18799
= 18799 1
+ 10708 5
= 18802 1
+ 5 1995
spec 32 127 5471
+ 17 591
= 18806 25
spec 3674 1 3675
refl 2335
law 18809
subst 18807 128 1995 18808 18810
+ 10708 1
+ 17 1863
= 18812 18813
spec 2218 127 2219
spec 18814 1 18815
subst 18803 2335 18804 18811 18816
subst 18803 18804 18798 18805 18817
= 18799 13
spec 3674 5 3675
refl 2387
law 18821
subst 18819 1445 4173 18820 18822
subst 18801 4184 18798 18818 18823
subst 18800 2387 18798 18824 18822
+ 127 13
+ 262 2202
= 18827 1
+ 5 4090
= 18829 8
refl 18697
law 18831
subst 18830 1445 4173 18820 18832
spec 3462 1 3463
spec 4834 5 18834
subst 18828 18697 18798 18833 18835
= 18792 1863
refl 2334
law 18838
subst 18837 8 13 5436 18839
subst 18793 18826 18798 18836 18840
subst 18793 18798 2387 18825 18841
subst 18794 1445 112 18797 18842
subst 18793 113 17 18390 18843
mp 18790 18791 18844
intro 18845
mp 1867 1605 18846
intro 18847
gen 18848
mp 116 1605 18849
intro 18850
dne 18851
mp 12438 1605 18852
intro 18853
gen 18854
mp 116 1605 18855
intro 18856
dne 18857
intro 18858
intro 18859
gen 18860
gen 18861
gen 18862
mp 126 18789 18863
intro 18864
= 4152 1
spec 106 0 1605
= 4778 1
subst 18868 5 1 1605 4782
mp 18866 18867 18869
intro 18870
intro 18871
gen 18872
gen 18873
mp 111 18865 18874
intro 18875
= 4144 193
spec 100 51 1605
= 1 6
subst 18879 193 233 4166 18127
subst 4149 233 193 18880 4146
mp 18877 18878 18881
intro 18882
gen 18883
mp 103 18876 18884
intro 18885
spec 95 1 1605
spec 3 1 1605
mp 3 18887 18888
intro 18889
gen 18890
mp 98 18886 18891
intro 18892
= 4150 1
spec 90 0 1605
mp 18894 18895 4156
intro 18896
gen 18897
mp 93 18893 18898
intro 18899
* 69 193
* 5 193
* 17 18902
= 18901 18903
imp 84 18904
all 18905
* 59 0
* 1 0
* 5 18908
= 18907 18909
ind 84
* 69 0
= 18912 1
* 5 0
* 17 0
= 18915 70
= 1 18914
mul0 1
law 18918
refl 18908
law 18920
subst 18917 18908 0 18919 18921
refl 18914
law 18923
subst 18916 0 18908 18922 18924
= 1 18915
mul0 5
law 18927
subst 18926 18914 0 18928 18924
subst 16722 18914 18909 18925 18929
mul0 59
law 18931
subst 18913 0 18909 18930 18932
mp 18910 18911 18933
* 480 6
= 18935 1
+ 82 69
* 480 5
+ 18938 480
= 18939 1
+ 83 69
+ 15888 480
= 18942 1
+ 59 5
* 17 18944
+ 69 17
* 112 18946
= 18947 424
* 17 6
= 1 18949
mulS 5 1
law 18951
refl 18902
law 18953
subst 18950 18902 18944 18952 18954
refl 18945
law 18956
subst 18948 18944 18902 18955 18957
= 1 18947
* 112 1460
+ 15888 424
= 18960 18961
spec 2251 59 2252
spec 18962 5 18963
subst 18959 18945 18941 18964 18957
subst 18943 18945 18903 18958 18965
= 18939 4752
refl 18937
law 18968
subst 18967 82 83 1605 18969
subst 18940 18941 18903 18966 18970
mulS 69 1
law 18972
subst 18936 18937 18903 18971 18973
intro 18974
gen 18975
mp 18906 18934 18976
gen 18977
gen 18978
mp 87 18900 18979
intro 18980
= 4385 1
* 5 2109
= 18983 1
+ 2435 64
+ 2194 4421
= 18986 1
+ 70 64
+ 148 4421
= 18989 3893
spec 66 1 1605
spec 65 5 18991
refl 18988
law 18993
subst 18990 64 59 18992 18994
+ 1 4421
= 18986 18996
spec 65 17 18991
refl 18985
law 18999
subst 18997 2435 70 18998 19000
subst 18987 18988 77 18995 19001
* 5 113
+ 2194 59
= 19003 19004
spec 73 17 12981
spec 19005 5 19006
subst 18984 18985 77 19002 19007
* 2109 1
* 1 2109
= 19009 19010
spec 66 18 1605
spec 19011 1 19012
subst 18982 5440 77 19008 19013
gen 19014
gen 19015
gen 19016
mp 81 18981 19017
intro 19018
* 17 18151
* 17 193
+ 69 19021
= 19020 19022
imp 72 19023
all 19024
* 5 4150
+ 59 18914
= 19026 19027
ind 72
* 17 4152
= 19030 1
= 69 1
+ 59 0
+ 69 0
= 19034 1460
refl 19033
law 19036
subst 19035 0 18914 18929 19037
= 1 19034
add0 59
law 19040
subst 19039 19033 59 19041 19037
subst 19032 19033 19027 19038 19042
= 19030 70
refl 19026
law 19045
subst 19044 4150 1 4156 19046
subst 19031 59 19027 19043 19047
mp 19028 19029 19048
* 112 18165
= 19050 1
* 17 9
* 112 3170
= 19053 1
+ 68 17
* 112 18
+ 19056 112
= 19057 1
+ 71 17
+ 480 148
+ 19060 112
= 19061 1
+ 70 17
+ 69 19063
+ 148 112
+ 480 19065
+ 480 1
= 19066 19067
* 112 6
= 1 19069
mulS 17 1
law 19071
refl 19021
law 19073
subst 19070 19021 19063 19072 19074
refl 19064
law 19076
subst 19068 19063 19021 19075 19077
+ 19060 1
+ 480 3893
= 19079 19080
+ 1541 5
+ 19082 1
+ 1541 8
= 19083 19084
all 19085
spec 23 69 1605
spec 19086 70 19087
spec 19081 17 19088
subst 19062 19064 19022 19078 19089
= 19057 2305
refl 19055
law 19092
subst 19091 68 71 1605 19093
subst 19058 19059 19022 19090 19094
mulS 17 8
law 19096
subst 19054 19055 19022 19095 19097
= 19050 424
addS 5 1
law 19100
refl 19020
law 19102
subst 19099 18151 9 19101 19103
subst 19051 19052 19022 19098 19104
intro 19105
gen 19106
mp 19025 19049 19107
gen 19108
gen 19109
mp 75 19019 19110
intro 19111
= 18902 17210
imp 65 19113
all 19114
= 18908 48
ind 65
= 18914 1
* 0 5
= 1 19119
spec 49 1 1605
refl 48
law 19122
subst 19120 48 0 19121 19123
subst 19118 0 48 19124 18919
mp 19116 19117 19125
= 18949 1
= 18946 1
+ 64 5
* 6 17
= 1 19130
spec 62 1 1605
spec 61 5 19132
refl 17210
law 19134
subst 19131 17210 19129 19133 19135
= 18946 42
refl 18944
law 19138
subst 19137 59 64 1605 19139
subst 19128 19129 17210 19136 19140
subst 19127 18944 17210 19141 18952
intro 19142
gen 19143
mp 19115 19126 19144
gen 19145
mp 67 19112 19146
intro 19147
* 6 193
+ 18902 193
= 19149 19150
imp 61 19151
all 19152
+ 18908 0
= 17327 19154
ind 61
= 17331 1
+ 18914 0
= 1 19158
add0 18908
law 19160
refl 19154
law 19162
subst 19159 19154 18908 19161 19163
subst 16722 18908 19154 19164 18922
subst 19157 0 19154 19165 17335
mp 19155 19156 19166
* 168 6
= 19168 1
+ 1898 168
= 19170 1
+ 60 6
+ 69 5
+ 19173 168
= 19174 1
+ 60 5
s 19176
+ 19173 17
s 19178
= 19179 1
+ 18944 1
s 19181
+ 18946 5
s 19183
= 19184 1
+ 18944 193
+ 18946 6
= 19187 18153
refl 19186
law 19189
subst 19188 18944 18902 18955 19190
= 1 19187
addS 18944 1
law 19193
subst 19192 19186 19182 19194 19190
subst 19185 19186 19150 19191 19195
= 19179 193
+ 19173 1
+ 1460 5
= 19198 19199
+ 574 1
+ 19067 5
= 19201 19202
all 19203
spec 29 59 1605
spec 19204 1 19205
spec 19200 5 19206
refl 19177
law 19208
subst 19197 19176 19181 19207 19209
subst 19180 19182 19150 19196 19210
addS 60 5
law 19212
subst 19175 19177 19150 19211 19213
= 19170 18157
subst 19215 58 60 1605 17453
subst 19171 19172 19150 19214 19216
mulS 6 1
law 19218
subst 19169 17451 19150 19217 19219
intro 19220
gen 19221
mp 19153 19167 19222
gen 19223
mp 63 19148 19224
intro 19225
* 51 193
= 19227 193
imp 56 19228
all 19229
* 51 0
= 19231 0
ind 56
mul0 51
law 19234
mp 19232 19233 19235
* 51 6
= 19237 1
+ 55 51
+ 218 51
= 19240 1
+ 55 0
s 19242
+ 218 0
s 19244
= 19245 1
s 55
= 219 193
refl 19247
law 19249
subst 19248 55 1 1605 19250
= 19245 193
add0 55
law 19253
refl 19243
law 19255
subst 19252 19242 55 19254 19256
subst 19246 19247 193 19251 19257
addS 55 0
law 19259
subst 19241 19243 193 19258 19260
mulS 51 1
law 19262
subst 19238 19239 193 19261 19263
intro 19264
gen 19265
mp 19230 19236 19266
mp 57 19226 19267
intro 19268
= 2262 1
+ 18908 1
+ 18914 5
= 19272 1
= 19272 13
refl 19271
law 19275
subst 19274 18908 0 18919 19276
subst 19273 2 1 18888 19277
mulS 1 0
law 19279
subst 19270 19271 1 19278 19280
gen 19281
mp 54 19269 19282
intro 19283
* 0 193
= 19285 0
imp 49 19286
all 19287
* 0 0
= 19289 0
ind 49
mul0 0
law 19292
mp 19290 19291 19293
* 0 6
= 19295 1
+ 48 0
+ 19119 0
= 19298 1
add0 48
law 19300
subst 19299 48 0 1605 19301
mulS 0 1
law 19303
subst 19296 19297 0 19302 19304
intro 19305
gen 19306
mp 19288 19294 19307
mp 50 19284 19308
intro 19309
= 113 25
imp 19311 6168
= 128 8
= 127 5
imp 19313 19314
all 19315
spec 40 17 1605
spec 19316 5 19317
spec 19312 1 19318
= 135 1
= 18209 1
spec 14 5 4145
subst 19321 13 8 19322 1605
subst 19320 42 8 19323 18245
mp 36 19319 19324
intro 19325
gen 19326
gen 19327
gen 19328
mp 47 19310 19329
intro 19330
+ 17 193
= 19332 18151
imp 19333 37
imp 38 19334
all 19335
= 4152 4150
imp 19337 104
ind 38
subst 18868 4150 1 4156 1605
subst 1554 4152 1 19340 18170
intro 19341
mp 19338 19339 19342
= 3856 9
inj 25 8
law 19345
+ 112 6
= 19347 1
subst 19348 18151 9 19101 1605
= 1 19347
addS 17 1
law 19351
refl 19332
law 19353
subst 19350 19332 3856 19352 19354
subst 18207 19332 9 19349 19355
mp 19344 19346 19356
mp 36 1605 19357
intro 19358
intro 19359
gen 19360
mp 19336 19343 19361
gen 19362
gen 19363
mp 41 19331 19364
intro 19365
+ 112 18
= 19367 1
+ 2109 5
= 19369 1
+ 2204 1
= 19371 2345
spec 2218 17 2219
spec 19372 1 19373
= 19369 13
refl 19
law 19376
subst 19375 18 2202 2308 19377
subst 19370 5358 31 19374 19378
= 1 19369
= 2116 2344
spec 2389 5 2390
spec 19381 1 19382
subst 19380 19 20 19383 19377
subst 19368 19 31 19379 19384
gen 19385
gen 19386
gen 19387
mp 35 19366 19388
intro 19389
+ 17 13
+ 135 17
= 1 19392
spec 2389 1 2390
spec 2217 5 19394
refl 26
law 19396
subst 19393 26 19391 19395 19397
= 19367 113
refl 20
law 19400
subst 19399 8 13 5436 19401
subst 19368 19391 26 19398 19402
subst 19370 20 26 19403 19383
gen 19404
gen 19405
gen 19406
mp 30 19390 19407
intro 19408
+ 18 193
+ 17 18151
= 19410 19411
imp 21 19412
all 19413
+ 8 0
+ 5 4150
= 19415 19416
ind 21
+ 18 0
= 19419 1
= 18 25
= 1 4152
refl 4150
law 19423
subst 19422 4150 1 4156 19424
refl 8
law 19426
subst 19421 1 4150 19425 19427
add0 8
law 19429
subst 19420 8 19416 19428 19430
mp 19417 19418 19431
+ 2109 6
= 19433 1
s 19
s 19369
= 19436 1
s 20
s 19367
= 19439 1
+ 17 9
+ 112 3170
= 19442 113
= 1 18165
subst 19444 18151 9 19101 18181
refl 19441
law 19446
subst 19443 9 18151 19445 19447
= 1 19442
addS 17 8
law 19450
subst 19449 19441 19438 19451 19447
subst 19440 19441 19411 19448 19452
= 19436 193
refl 19435
law 19455
subst 19454 19 20 1605 19456
subst 19437 19438 19411 19453 19457
addS 18 1
law 19459
subst 19434 19435 19411 19458 19460
intro 19461
gen 19462
mp 19414 19432 19463
gen 19464
gen 19465
mp 24 19409 19466
intro 19467
= 18151 15284
imp 14 19469
all 19470
= 4150 2
ind 14
+ 0 5
= 1 19474
refl 2
law 19476
subst 19475 2 1 18888 19477
subst 18866 1 2 19478 4156
mp 19472 19473 19479
= 3170 1
s 13
= 1 15287
spec 11 1 1605
spec 10 5 19484
subst 19483 15284 19482 19485 15316
= 3170 193
refl 9
law 19488
subst 19487 8 13 1605 19489
subst 19481 19482 15284 19486 19490
subst 18166 9 15284 19491 19101
intro 19492
gen 19493
mp 19471 19480 19494
gen 19495
mp 16 19468 19496
intro 19497
+ 6 193
s 18151
= 19499 19500
imp 10 19501
all 19502
+ 193 0
= 19504 4151
ind 10
+ 6 0
= 19507 1
subst 18102 1 4150 19425 18127
add0 193
law 19510
subst 19508 193 4151 19509 19511
mp 19505 19506 19512
+ 168 6
= 19514 1
s 7
s 15290
= 19517 1
s 9
s 3170
= 19520 193
refl 19519
law 19522
subst 19521 9 18151 19445 19523
= 19517 193
refl 19516
law 19526
subst 19525 7 9 1605 19527
subst 19518 19519 19500 19524 19528
addS 6 1
law 19530
subst 19515 19516 19500 19529 19531
intro 19532
gen 19533
mp 19503 19513 19534
gen 19535
mp 12 19498 19536
intro 19537
+ 0 193
= 19539 193
imp 3 19540
all 19541
+ 0 0
= 19543 0
ind 3
add0 0
law 19546
mp 19544 19545 19547
+ 0 6
= 19549 1
s 2
s 19474
= 19552 193
refl 19551
law 19554
subst 19553 2 1 1605 19555
addS 0 1
law 19557
subst 19550 19551 193 19556 19558
intro 19559
gen 19560
mp 19542 19548 19561
mp 4 19538 19562"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 5 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 2 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n4) * (n5 + n6))) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + ((Nat.succ n4) * (n5 + n6)))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (((Nat.succ n4) * n5) + ((Nat.succ n4) * n6))) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (((Nat.succ n4) * n5) + ((Nat.succ n4) * n6)))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (((Nat.succ n5) * n6) + ((Nat.succ n5) * n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (((Nat.succ n5) * n6) + ((Nat.succ n5) * n7)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ n0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (((n1 + n2) * n3) + n4)) + n5) = (((Nat.succ n0) * n1) + ((Nat.succ n0) * n2))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ n0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (((n1 + n2) * n3) + (n1 + n4))) + n5) = (((Nat.succ n0) * n1) + ((Nat.succ n0) * n2))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (((Nat.succ n0) * n1) + ((Nat.succ n0) * n2))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((n3 = (((n1 + n2) * n4) + n5)) → False)) → False) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((n3 = (((n1 + n2) * n4) + (n1 + n5))) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (n0 + n1)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n0 + n1)) → False)) → False) → (((((n0 + n1) * n2) + n3) = (((n0 + n1) * n4) + n5)) → (((n2 = n4) → ((n3 = n5) → False)) → False)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n4) * (n5 + n6))) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + ((Nat.succ n4) * (n5 + n6)))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (((Nat.succ n4) * n5) + ((Nat.succ n4) * n6))) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (((Nat.succ n4) * n5) + ((Nat.succ n4) * n6)))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (((Nat.succ n5) * n6) + ((Nat.succ n5) * n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (((Nat.succ n5) * n6) + ((Nat.succ n5) * n7)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2))))))))) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ n0))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) → (∃ n5 : Nat, (((Nat.succ (((n1 + n2) * n3) + n4)) + n5) = (((Nat.succ n0) * n1) + ((Nat.succ n0) * n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ n0))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ (((n1 + n2) * n3) + (n1 + n4))) + n5) = (((Nat.succ n0) * n1) + ((Nat.succ n0) * n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (((Nat.succ n0) * n1) + ((Nat.succ n0) * n2)))) → (∃ n4 : Nat, (∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n0))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (n3 = (((n1 + n2) * n4) + n5)))) → False) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n0))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (n3 = (((n1 + n2) * n4) + (n1 + n5))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (n0 + n1))) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n0 + n1))) → (((((n0 + n1) * n2) + n3) = (((n0 + n1) * n4) + n5)) → ((n2 = n4) ∧ (n3 = n5))))))))))))))))) :=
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
