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
* 84 6
s 141
= 140 142
imp 143 10
all 144
imp 145 10
* 2 142
+ 147 82
= 14 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 146 153
imp 154 10
s 1
+ 156 2
= 157 33
imp 158 10
all 159
imp 160 10
* 1 4
s 162
= 25 163
imp 164 10
all 165
imp 166 10
v n5
* 2 163
+ 169 14
= 168 170
imp 171 10
all 172
imp 173 10
imp 174 10
imp 167 175
imp 176 10
* 156 4
s 178
= 32 179
imp 180 10
all 181
imp 182 10
* 2 179
+ 184 6
= 168 185
imp 186 10
all 187
imp 188 10
imp 189 10
imp 183 190
imp 191 10
+ 14 6
* 1 193
s 194
+ 195 2
s 156
* 197 4
s 198
= 196 199
imp 200 10
all 201
imp 202 10
* 2 199
+ 204 194
= 168 205
imp 206 10
all 207
imp 208 10
imp 209 10
imp 203 210
imp 211 10
imp 192 212
imp 177 213
imp 161 214
all 215
all 216
all 217
imp 218 124
imp 219 10
imp 220 10
imp 155 221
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
imp 232 10
all 233
imp 234 10
all 235
v n9
= 157 237
imp 238 10
all 239
imp 240 10
imp 241 214
all 242
all 243
all 244
s 168
+ 246 2
s 26
* 248 6
s 249
= 247 250
imp 251 10
all 252
imp 253 10
* 2 250
+ 255 168
= 14 256
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
imp 263 10
imp 245 264
imp 265 10
imp 266 10
imp 155 267
imp 268 10
imp 269 10
imp 100 270
imp 271 10
imp 272 10
all 273
imp 274 10
imp 275 10
all 276
imp 277 10
= 140 87
imp 279 10
all 280
imp 281 10
+ 92 82
= 14 283
imp 284 10
all 285
imp 286 10
imp 287 10
imp 282 288
imp 289 10
s 237
= 3 291
imp 292 10
all 293
imp 294 10
+ 4 6
v n10
= 296 297
= 25 40
imp 299 10
all 300
imp 301 10
imp 302 120
all 303
all 304
+ 5 2
= 306 250
imp 307 10
all 308
imp 309 10
+ 255 4
= 14 311
imp 312 10
all 313
imp 314 10
imp 315 10
imp 310 316
imp 317 10
imp 318 10
imp 305 319
imp 320 10
imp 321 10
imp 100 322
imp 323 10
imp 324 10
all 325
imp 326 10
imp 327 10
all 328
imp 329 10
s 40
+ 331 168
= 140 332
imp 333 10
all 334
imp 335 10
s 33
+ 337 4
= 140 338
imp 336 339
+ 332 2
= 341 83
imp 342 10
all 343
imp 344 10
= 2 82
imp 345 346
imp 347 10
imp 340 348
imp 349 10
= 32 168
imp 351 10
all 352
imp 353 10
= 6 82
imp 354 355
+ 168 2
= 357 6
imp 358 10
all 359
imp 360 10
+ 40 0
= 362 4
= 25 237
imp 364 10
all 365
imp 366 10
imp 367 120
all 368
all 369
* 337 6
s 371
= 247 372
imp 373 10
all 374
imp 375 10
* 2 372
+ 377 168
= 14 378
imp 379 10
all 380
imp 381 10
imp 382 10
imp 376 383
imp 384 10
imp 385 10
imp 370 386
imp 387 10
imp 388 10
imp 100 389
imp 390 10
imp 391 10
all 392
imp 393 10
imp 394 10
all 395
imp 396 10
v n13
= 25 398
imp 399 10
all 400
imp 401 10
imp 402 120
all 403
all 404
v n11
s 406
* 407 6
s 408
= 306 409
imp 410 10
all 411
imp 412 10
* 2 409
+ 414 4
= 14 415
imp 416 10
all 417
imp 418 10
imp 419 10
imp 413 420
imp 421 10
imp 422 10
imp 405 423
imp 424 10
imp 425 10
imp 100 426
imp 427 10
imp 428 10
all 429
imp 430 10
imp 431 10
all 432
imp 433 10
= 3 250
imp 435 10
all 436
imp 437 10
+ 255 0
= 14 439
imp 440 10
all 441
imp 442 10
imp 443 10
imp 438 444
imp 445 10
imp 446 10
imp 305 447
imp 448 10
imp 449 10
imp 100 450
imp 451 10
imp 452 10
all 453
imp 454 10
imp 455 10
all 456
imp 457 10
* 6 2
* 459 168
= 460 14
imp 461 10
imp 458 462
imp 463 10
imp 464 10
imp 434 465
imp 466 10
imp 467 10
imp 397 468
imp 469 10
imp 470 10
imp 363 471
imp 472 10
imp 473 10
all 474
imp 475 10
imp 476 10
all 477
imp 478 10
imp 479 10
all 480
imp 481 10
imp 482 10
all 483
imp 484 10
imp 361 485
imp 486 10
imp 356 487
imp 488 10
imp 489 10
imp 350 490
imp 491 10
imp 492 10
all 493
imp 494 10
= 14 459
imp 496 10
imp 495 497
imp 498 10
imp 499 10
imp 330 500
imp 501 10
imp 502 10
all 503
imp 504 10
imp 505 10
all 506
imp 507 10
+ 2 2
= 168 509
imp 510 10
all 511
imp 512 10
= 14 2
imp 513 514
imp 513 10
= 14 82
imp 516 517
imp 518 10
imp 515 519
imp 520 10
imp 521 10
imp 508 522
imp 523 10
imp 524 10
imp 298 525
imp 526 10
imp 527 10
all 528
imp 529 10
imp 530 10
all 531
imp 532 10
s 193
+ 534 2
= 535 179
imp 536 10
all 537
imp 538 10
+ 184 193
= 168 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 539 545
imp 546 10
imp 533 547
imp 177 548
imp 295 549
all 550
all 551
all 552
s 248
* 554 6
s 555
= 306 556
imp 557 10
all 558
imp 559 10
* 2 556
+ 561 4
= 14 562
imp 563 10
all 564
imp 565 10
imp 566 10
imp 560 567
imp 568 10
imp 569 10
imp 553 570
imp 571 10
imp 572 10
imp 290 573
imp 574 10
imp 575 10
all 576
imp 577 10
imp 578 10
all 579
imp 580 10
imp 516 514
imp 516 10
imp 583 517
imp 584 10
imp 582 585
imp 586 10
imp 587 10
imp 508 588
imp 589 10
imp 590 10
imp 298 591
imp 592 10
imp 593 10
all 594
imp 595 10
imp 596 10
all 597
imp 598 10
imp 599 547
imp 177 600
imp 295 601
all 602
all 603
all 604
= 3 556
imp 606 10
all 607
imp 608 10
+ 561 0
= 14 610
imp 611 10
all 612
imp 613 10
imp 614 10
imp 609 615
imp 616 10
imp 617 10
imp 605 618
imp 619 10
imp 620 10
imp 290 621
imp 622 10
imp 623 10
all 624
imp 625 10
imp 626 10
all 627
imp 628 10
+ 14 2
= 6 630
imp 629 631
imp 581 632
imp 278 633
all 634
all 635
all 636
all 637
imp 638 10
imp 236 639
imp 640 10
imp 641 10
imp 139 642
imp 643 10
imp 644 10
imp 81 645
imp 646 10"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
+ 51 1
= 236 6
imp 237 89
all 238
imp 239 89
all 240
= 236 17
imp 242 89
all 243
imp 244 89
= 236 5
imp 246 89
all 247
imp 248 89
= 236 69
imp 250 89
all 251
imp 252 89
imp 249 253
imp 245 254
all 255
all 256
* 117 1
= 258 17
imp 259 89
all 260
imp 261 89
= 258 69
imp 263 89
all 264
imp 265 89
imp 262 266
all 267
all 268
all 269
imp 178 113
all 271
all 272
= 25 69
imp 274 89
all 275
imp 276 89
imp 249 277
all 278
all 279
= 8 117
imp 281 89
all 282
imp 283 89
= 59 17
imp 285 89
all 286
imp 287 89
imp 284 288
imp 249 289
all 290
imp 126 89
imp 291 292
imp 293 89
imp 294 89
imp 249 295
imp 296 89
imp 297 89
all 298
imp 299 89
all 300
all 301
s 117
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 17
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
imp 316 89
all 317
imp 318 89
all 319
all 320
* 173 117
s 322
= 7 323
imp 324 89
all 325
imp 326 89
* 323 1
+ 328 5
= 329 132
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
* 1 323
+ 337 5
= 132 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 327 343
imp 344 89
imp 336 345
all 346
all 347
all 348
all 349
imp 345 89
all 351
imp 352 89
all 353
all 354
all 355
imp 249 202
all 357
* 5 5
* 5 359
s 360
= 58 361
imp 362 89
all 363
imp 364 89
imp 249 365
all 366
* 117 17
* 368 59
* 153 70
= 369 370
all 371
all 372
all 373
all 374
= 236 132
imp 376 89
all 377
imp 378 89
= 8 132
imp 380 89
all 381
imp 382 89
v n5
= 59 384
imp 385 89
all 386
imp 387 89
imp 383 388
imp 249 389
all 390
= 25 117
imp 392 89
all 393
imp 394 89
= 7 17
imp 396 89
all 397
imp 398 89
* 173 384
s 400
* 401 5
* 303 384
s 403
* 404 1
s 405
= 402 406
imp 407 89
all 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 399 413
imp 395 414
imp 391 415
imp 379 416
all 417
all 418
all 419
all 420
s 70
* 5 422
+ 423 1
* 17 424
s 425
s 69
* 427 422
= 426 428
all 429
all 430
all 431
= 59 117
imp 433 89
all 434
imp 435 89
imp 209 436
imp 249 437
all 438
= 7 117
imp 440 89
all 441
imp 442 89
* 6 132
s 444
* 445 1
* 303 132
s 447
* 448 17
s 449
= 446 450
imp 451 89
all 452
imp 453 89
imp 443 454
all 455
imp 456 89
all 457
imp 458 89
imp 439 459
imp 245 460
all 461
all 462
s 308
+ 368 5
* 464 465
+ 17 466
* 1 465
+ 468 17
* 469 303
+ 470 5
= 467 471
all 472
all 473
all 474
all 475
= 174 448
imp 477 89
all 478
imp 479 89
* 1 448
+ 481 17
= 384 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
* 448 1
= 490 5
imp 491 89
all 492
imp 493 89
+ 384 5
= 495 482
imp 496 89
all 497
imp 498 89
imp 499 89
imp 480 500
imp 501 89
imp 494 502
imp 489 503
all 504
all 505
all 506
all 507
all 508
= 236 117
imp 510 89
all 511
imp 512 89
= 59 132
imp 514 89
all 515
imp 516 89
imp 284 517
imp 249 518
all 519
= 5 482
imp 521 89
all 522
imp 523 89
imp 524 89
imp 480 525
imp 526 89
= 174 384
imp 528 89
all 529
imp 530 89
v n6
* 173 532
s 533
= 7 534
imp 535 89
all 536
imp 537 89
v n7
* 1 534
+ 540 5
= 539 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 538 546
imp 547 89
= 117 541
imp 549 89
all 550
imp 551 89
imp 552 89
imp 538 553
imp 554 89
imp 548 555
imp 531 556
all 557
all 558
imp 559 89
imp 527 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 284 565
imp 520 566
imp 513 567
all 568
all 569
all 570
all 571
imp 345 383
all 573
all 574
all 575
all 576
imp 205 399
all 578
all 579
s 132
+ 581 1
s 384
= 582 583
imp 584 89
all 585
imp 586 89
* 581 5
+ 588 117
= 589 384
* 581 1
+ 591 17
= 592 384
imp 593 209
imp 590 594
imp 587 595
all 596
all 597
all 598
all 599
all 600
all 601
= 174 303
imp 603 89
all 604
imp 605 89
+ 308 17
= 607 132
imp 608 89
all 609
imp 610 89
imp 611 89
imp 606 612
imp 613 89
= 309 132
imp 615 89
all 616
imp 617 89
imp 618 89
imp 307 619
imp 620 89
imp 621 109
imp 614 622
all 623
all 624
all 625
all 626
imp 345 336
all 628
all 629
all 630
all 631
= 7 448
imp 633 89
all 634
imp 635 89
+ 481 5
= 384 637
imp 638 89
all 639
imp 640 89
imp 641 89
imp 636 642
imp 643 89
imp 644 109
imp 489 645
all 646
all 647
all 648
all 649
all 650
= 133 5
imp 652 89
all 653
imp 654 89
* 173 132
s 656
= 7 657
imp 658 89
all 659
imp 660 89
* 1 657
+ 662 5
= 117 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 661 668
imp 669 89
imp 548 670
imp 531 671
all 672
all 673
imp 674 89
all 675
imp 676 89
imp 655 677
imp 291 678
imp 249 679
all 680
all 681
all 682
all 683
+ 303 1
s 588
= 685 686
imp 687 89
all 688
imp 689 89
* 1 686
+ 691 117
= 17 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 690 697
imp 698 89
= 174 532
imp 700 89
all 701
imp 702 89
* 173 539
s 704
= 7 705
imp 706 89
all 707
imp 708 89
v n8
* 1 705
+ 711 5
= 710 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 709 717
imp 718 89
imp 719 345
imp 703 720
all 721
all 722
imp 723 89
imp 699 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
all 732
all 733
all 734
all 735
s 51
+ 737 1
* 51 5
s 739
= 738 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 51
= 17 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
= 174 0
imp 754 89
all 755
imp 756 89
* 173 5
s 758
+ 759 1
s 173
* 761 117
s 762
= 760 763
imp 764 89
all 765
imp 766 89
* 1 763
+ 768 758
= 132 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 767 774
imp 775 89
imp 345 776
imp 757 777
all 778
all 779
imp 753 89
imp 780 781
imp 782 89
imp 783 89
imp 753 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 89
all 790
imp 791 89
* 173 710
s 793
= 7 794
imp 795 89
all 796
imp 797 89
v n9
* 1 794
+ 800 5
= 799 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 798 806
imp 807 89
imp 808 548
imp 531 809
all 810
all 811
= 174 117
imp 813 89
all 814
imp 815 89
= 384 663
imp 817 89
all 818
imp 819 89
imp 820 89
imp 661 821
imp 822 89
imp 823 548
imp 816 824
imp 812 825
all 826
all 827
all 828
all 829
all 830
all 831
all 832
imp 703 777
all 834
all 835
imp 699 89
imp 836 837
imp 838 89
imp 839 89
imp 753 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
s 532
= 174 849
imp 850 89
all 851
imp 852 89
imp 853 777
all 854
all 855
* 581 117
s 857
+ 858 1
s 581
* 860 5
s 861
= 859 862
imp 863 89
all 864
imp 865 89
* 1 862
+ 867 857
= 17 868
imp 869 89
all 870
imp 871 89
imp 872 89
imp 866 873
imp 874 89
imp 875 89
imp 856 876
imp 877 89
imp 878 89
imp 753 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 848 887
all 888
all 889
imp 848 89
all 891
imp 892 89
all 893
* 737 5
s 895
= 236 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 0
= 17 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 900 907
imp 908 89
s 303
+ 910 1
= 911 0
imp 912 89
all 913
imp 914 89
* 910 132
s 916
= 7 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 5
= 384 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
* 303 18
s 931
+ 932 1
s 910
* 934 132
s 935
= 933 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 931
= 384 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 930 949
imp 489 950
imp 915 951
all 952
all 953
all 954
imp 955 781
imp 956 89
imp 957 89
imp 909 958
imp 959 89
imp 960 89
imp 753 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 911 51
imp 970 89
all 971
imp 972 89
imp 973 951
all 974
all 975
all 976
imp 909 89
imp 977 978
imp 979 89
imp 980 89
imp 909 981
imp 982 89
imp 983 89
imp 753 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
s 539
= 911 993
imp 994 89
all 995
imp 996 89
imp 997 951
all 998
all 999
all 1000
= 685 862
imp 1002 89
all 1003
imp 1004 89
+ 867 117
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1012 89
imp 1013 89
imp 1001 1014
imp 1015 89
imp 1016 89
imp 909 1017
imp 1018 89
imp 1019 89
imp 753 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
= 911 710
imp 1029 89
all 1030
imp 1031 89
imp 1032 951
all 1033
all 1034
all 1035
* 583 5
s 1037
= 685 1038
imp 1039 89
all 1040
imp 1041 89
* 1 1038
+ 1043 117
= 17 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1042 1049
imp 1050 89
imp 1051 89
imp 1036 1052
imp 1053 89
imp 1054 89
imp 909 1055
imp 1056 89
imp 1057 89
imp 753 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
s 710
s 1067
= 911 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 951
all 1073
all 1074
all 1075
+ 117 132
* 583 1077
s 1078
+ 1079 1
s 583
s 1081
* 1082 5
s 1083
= 1080 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 1078
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1076 1098
imp 1099 89
imp 1100 89
imp 909 1101
imp 1102 89
imp 1103 89
imp 753 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1066 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1028 1118
all 1119
all 1120
imp 1028 89
all 1122
imp 1123 89
all 1124
= 911 539
imp 1126 89
all 1127
imp 1128 89
imp 1129 951
all 1130
all 1131
all 1132
imp 1133 837
imp 1134 89
imp 1135 89
imp 909 1136
imp 1137 89
imp 1138 89
imp 753 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
all 1150
imp 395 206
imp 122 196
imp 1153 89
imp 1152 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
all 1159
all 1160
= 0 0
imp 191 1162
+ 132 117
= 1164 384
v n10
= 174 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 777
all 1171
all 1172
+ 583 1
* 1067 5
s 1175
= 1174 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 384
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
imp 1189 89
imp 1173 1190
imp 1191 89
imp 1192 89
imp 753 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
= 174 799
imp 1202 89
all 1203
imp 1204 89
imp 1205 777
all 1206
all 1207
* 993 5
s 1209
= 582 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 132
= 17 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
imp 1223 89
imp 1208 1224
imp 1225 89
imp 1226 89
imp 753 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
= 174 710
imp 1236 89
all 1237
imp 1238 89
imp 1239 777
all 1240
all 1241
* 849 5
s 1243
= 685 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 117
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
imp 1257 89
imp 1242 1258
imp 1259 89
imp 1260 89
imp 753 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
* 59 0
= 1270 17
imp 1271 89
imp 1269 1272
imp 1273 89
imp 1274 89
imp 1235 1275
imp 1276 89
imp 1277 89
imp 1201 1278
imp 1279 89
imp 1280 89
imp 1165 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 209 1295
imp 1296 89
imp 1163 1297
imp 1298 89
imp 191 1299
all 1300
all 1301
+ 384 117
= 1303 532
v n11
= 174 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 777
all 1310
all 1311
s 799
* 1313 5
s 1314
= 1174 1315
imp 1316 89
all 1317
imp 1318 89
* 1 1315
+ 1320 384
= 17 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1319 1326
imp 1327 89
imp 1328 89
imp 1312 1329
imp 1330 89
imp 1331 89
imp 753 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
= 582 1176
imp 1341 89
all 1342
imp 1343 89
+ 1181 132
= 17 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1344 1350
imp 1351 89
imp 1352 89
imp 1173 1353
imp 1354 89
imp 1355 89
imp 753 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
* 59 132
= 1365 17
+ 993 1
= 1367 532
imp 1368 89
all 1369
imp 1370 89
= 132 0
imp 1371 1372
+ 532 1
= 1374 539
imp 1375 89
all 1376
imp 1377 89
+ 799 117
= 1379 1166
v n15
= 174 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 777
all 1386
all 1387
v n13
s 1389
* 1390 5
s 1391
= 1174 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 384
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1388 1406
imp 1407 89
imp 1408 89
imp 753 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
v n14
= 174 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 777
all 1423
all 1424
v n12
s 1426
* 1427 5
s 1428
= 582 1429
imp 1430 89
all 1431
imp 1432 89
* 1 1429
+ 1434 132
= 17 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1433 1440
imp 1441 89
imp 1442 89
imp 1425 1443
imp 1444 89
imp 1445 89
imp 753 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
* 59 710
= 1455 17
imp 1456 89
imp 1269 1457
imp 1458 89
imp 1459 89
imp 1454 1460
imp 1461 89
imp 1462 89
imp 1417 1463
imp 1464 89
imp 1465 89
imp 1380 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1378 1480
imp 1481 89
imp 1373 1482
imp 1483 89
imp 1366 1484
imp 1269 1485
imp 1364 1486
imp 1340 1487
imp 1304 1488
all 1489
all 1490
all 1491
all 1492
all 1493
all 1494
all 1495
= 7 0
imp 1497 89
all 1498
imp 1499 89
= 51 0
imp 1500 1501
+ 0 117
= 1503 132
= 1174 1210
imp 1505 89
all 1506
imp 1507 89
+ 1215 384
= 17 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 1516 89
imp 1208 1517
imp 1518 89
imp 1519 89
imp 753 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
= 582 740
imp 1529 89
all 1530
imp 1531 89
+ 745 132
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1532 1538
imp 1539 89
imp 1540 89
imp 780 1541
imp 1542 89
imp 1543 89
imp 753 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
* 59 51
= 1553 17
imp 1554 89
imp 1269 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
imp 1560 89
imp 1528 1561
imp 1562 89
imp 1563 89
imp 1504 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 102 1578
imp 1579 89
imp 1502 1580
imp 1581 89
all 1582
imp 191 89
imp 1584 209
all 1585
all 1586
= 685 740
imp 1588 89
all 1589
imp 1590 89
+ 745 117
= 17 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1591 1597
imp 1598 89
imp 1599 89
imp 780 1600
imp 1601 89
imp 1602 89
imp 753 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
= 1 51
imp 1611 1612
all 1613
imp 856 1014
imp 1615 89
imp 1616 89
imp 753 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
= 174 539
imp 1626 89
all 1627
imp 1628 89
imp 1629 777
all 1630
all 1631
imp 1632 1052
imp 1633 89
imp 1634 89
imp 753 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
* 173 1
= 5 1644
imp 1645 89
imp 1643 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1625 1651
all 1652
all 1653
= 582 1038
imp 1655 89
all 1656
imp 1657 89
+ 1043 132
= 17 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1658 1664
imp 1665 89
imp 1666 89
imp 1632 1667
imp 1668 89
imp 1669 89
imp 753 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1643 109
imp 1678 1679
all 1680
all 1681
all 1682
imp 1269 1366
imp 1364 1684
imp 1340 1685
imp 1304 1686
imp 1484 1687
all 1688
all 1689
all 1690
all 1691
all 1692
all 1693
all 1694
+ 303 17
= 1696 132
= 1174 132
imp 1698 89
all 1699
imp 1700 89
= 5 0
imp 1701 1702
= 133 384
imp 1704 89
all 1705
imp 1706 89
+ 539 117
= 1708 710
= 174 1389
imp 1710 89
all 1711
imp 1712 89
imp 1713 777
all 1714
all 1715
s 1305
* 1717 5
s 1718
= 1174 1719
imp 1720 89
all 1721
imp 1722 89
* 1 1719
+ 1724 384
= 17 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1723 1730
imp 1731 89
imp 1732 89
imp 1716 1733
imp 1734 89
imp 1735 89
imp 753 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
= 174 1426
imp 1745 89
all 1746
imp 1747 89
imp 1748 777
all 1749
all 1750
s 1166
* 1752 5
s 1753
= 582 1754
imp 1755 89
all 1756
imp 1757 89
* 1 1754
+ 1759 132
= 17 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1758 1765
imp 1766 89
imp 1767 89
imp 1751 1768
imp 1769 89
imp 1770 89
imp 753 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
* 59 384
= 1780 17
imp 1781 89
imp 1269 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1786 89
imp 1787 89
imp 1744 1788
imp 1789 89
imp 1790 89
imp 1709 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1707 1805
imp 1806 89
imp 1703 1807
imp 1808 89
= 1174 581
imp 1810 89
all 1811
imp 1812 89
imp 1813 196
= 582 384
imp 1815 89
all 1816
imp 1817 89
+ 993 117
= 1819 710
= 174 1427
imp 1821 89
all 1822
imp 1823 89
imp 1824 777
all 1825
all 1826
s 1752
* 1828 5
s 1829
= 582 1830
imp 1831 89
all 1832
imp 1833 89
* 1 1830
+ 1835 132
= 17 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1834 1841
imp 1842 89
imp 1843 89
imp 1827 1844
imp 1845 89
imp 1846 89
imp 753 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1366 89
imp 1269 1856
imp 1857 89
imp 1858 89
imp 1855 1859
imp 1860 89
imp 1861 89
imp 1744 1862
imp 1863 89
imp 1864 89
imp 1820 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1818 1879
imp 1880 89
imp 1814 1881
imp 1882 89
+ 1081 1
= 1884 581
imp 1885 89
all 1886
imp 1887 89
imp 1888 221
= 1819 1067
= 174 1390
imp 1891 89
all 1892
imp 1893 89
imp 1894 777
all 1895
all 1896
s 1717
* 1898 5
s 1899
= 1174 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 384
= 17 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
imp 1913 89
imp 1897 1914
imp 1915 89
imp 1916 89
imp 753 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
+ 384 132
* 59 1926
= 1927 17
imp 1928 89
imp 1269 1929
imp 1930 89
imp 1931 89
imp 1855 1932
imp 1933 89
imp 1934 89
imp 1925 1935
imp 1936 89
imp 1937 89
imp 1890 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 587 1952
imp 1953 89
imp 1889 1954
imp 1955 89
imp 1883 1956
imp 1809 1957
imp 1697 1958
all 1959
all 1960
all 1961
all 1962
all 1963
imp 848 249
all 1965
all 1966
= 685 17
imp 1968 89
all 1969
imp 1970 89
imp 1971 196
imp 1364 1859
imp 1973 89
imp 1974 89
imp 1340 1975
imp 1976 89
imp 1977 89
imp 1304 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 395 1992
imp 1993 89
imp 1972 1994
imp 1995 89
imp 1996 196
imp 1971 1997
all 1998
all 1999
all 2000
= 582 117
imp 2002 89
all 2003
imp 2004 89
imp 2005 1702
= 118 132
imp 2007 89
all 2008
imp 2009 89
+ 532 117
= 2011 539
= 1174 1754
imp 2013 89
all 2014
imp 2015 89
+ 1759 384
= 17 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2016 2022
imp 2023 89
imp 2024 89
imp 1751 2025
imp 2026 89
imp 2027 89
imp 753 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
= 582 1315
imp 2037 89
all 2038
imp 2039 89
+ 1320 132
= 17 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2040 2046
imp 2047 89
imp 2048 89
imp 1312 2049
imp 2050 89
imp 2051 89
imp 753 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 1785
imp 2061 89
imp 2062 89
imp 2036 2063
imp 2064 89
imp 2065 89
imp 2012 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2010 2080
imp 2081 89
imp 2006 2082
imp 2083 89
imp 2005 196
imp 2060 1859
imp 2086 89
imp 2087 89
imp 2036 2088
imp 2089 89
imp 2090 89
imp 2012 2091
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
imp 2102 89
all 2103
imp 2104 89
imp 2010 2105
imp 2106 89
imp 2085 2107
imp 2108 89
imp 2109 109
imp 2084 2110
all 2111
all 2112
all 2113
all 2114
imp 185 1501
= 1164 132
imp 1235 1558
imp 2118 89
imp 2119 89
imp 1528 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 97 2137
imp 2138 89
imp 2116 2139
imp 2140 89
all 2141
= 582 303
imp 2143 89
all 2144
imp 2145 89
imp 2146 196
= 685 132
imp 2148 89
all 2149
imp 2150 89
+ 849 117
= 2152 539
= 174 1717
imp 2154 89
all 2155
imp 2156 89
imp 2157 777
all 2158
all 2159
s 1313
* 2161 5
s 2162
= 582 2163
imp 2164 89
all 2165
imp 2166 89
* 1 2163
+ 2168 132
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
imp 2176 89
imp 2160 2177
imp 2178 89
imp 2179 89
imp 753 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 1859
imp 2189 89
imp 2190 89
imp 2036 2191
imp 2192 89
imp 2193 89
imp 2153 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2151 2208
imp 2209 89
imp 2147 2210
imp 2211 89
+ 860 1
= 2213 303
imp 2214 89
all 2215
imp 2216 89
imp 2217 221
= 685 581
imp 2219 89
all 2220
imp 2221 89
= 2152 993
= 1174 1830
imp 2224 89
all 2225
imp 2226 89
+ 1835 384
= 17 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2227 2233
imp 2234 89
imp 2235 89
imp 1827 2236
imp 2237 89
imp 2238 89
imp 753 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2188 1932
imp 2248 89
imp 2249 89
imp 2247 2250
imp 2251 89
imp 2252 89
imp 2223 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2222 2267
imp 2268 89
imp 2218 2269
imp 2270 89
imp 2212 2271
imp 2084 2272
all 2273
all 2274
all 2275
all 2276
imp 1996 89
all 2278
imp 2279 89
all 2280
all 2281
= 236 1164
imp 2283 89
all 2284
imp 2285 89
+ 117 17
= 236 2287
imp 2286 2288
+ 1164 1
= 2290 51
imp 2291 89
all 2292
imp 2293 89
imp 2294 196
imp 2295 89
imp 2289 2296
imp 2297 89
imp 443 1702
= 2011 132
imp 1528 2063
imp 2301 89
imp 2302 89
imp 2300 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 126 2317
imp 2318 89
imp 2299 2319
imp 2320 89
imp 2321 89
imp 2298 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
all 2330
all 2331
= 582 1244
imp 2333 89
all 2334
imp 2335 89
+ 1249 132
= 17 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2336 2342
imp 2343 89
imp 2344 89
imp 1242 2345
imp 2346 89
imp 2347 89
imp 753 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
+ 532 384
= 236 2357
imp 2358 89
all 2359
imp 2360 89
= 236 1926
imp 2361 2362
+ 2357 1
= 2364 51
imp 2365 89
all 2366
imp 2367 89
imp 2368 196
imp 2369 89
imp 2363 2370
imp 2371 89
= 7 384
imp 2373 89
all 2374
imp 2375 89
imp 2376 1702
+ 384 1
= 2378 5
imp 2379 89
all 2380
imp 2381 89
+ 710 117
= 2383 132
= 582 1719
imp 2385 89
all 2386
imp 2387 89
+ 1724 132
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2388 2394
imp 2395 89
imp 2396 89
imp 1716 2397
imp 2398 89
imp 2399 89
imp 753 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 1785
imp 2409 89
imp 2410 89
imp 1528 2411
imp 2412 89
imp 2413 89
imp 2384 2414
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
imp 2425 89
all 2426
imp 2427 89
imp 2382 2428
imp 2429 89
imp 2377 2430
imp 2431 89
imp 2432 89
imp 2372 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
= 17 59
imp 2439 89
imp 2438 2440
imp 2441 89
imp 2442 89
imp 2356 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
all 2454
all 2455
= 140 132
+ 993 384
= 236 2458
imp 2459 89
all 2460
imp 2461 89
+ 849 132
= 236 2463
imp 2462 2464
+ 2458 1
= 2466 51
imp 2467 89
all 2468
imp 2469 89
imp 2470 196
imp 2471 89
imp 2465 2472
imp 2473 89
imp 2474 2433
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 2440
imp 2480 89
imp 2481 89
imp 2356 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
+ 1 1
= 132 2491
imp 2492 89
all 2493
imp 2494 89
= 17 1
imp 2495 2496
imp 2495 89
= 17 0
imp 2498 2499
imp 2500 89
imp 2497 2501
imp 2502 89
imp 2503 89
imp 2490 2504
imp 2505 89
imp 2506 89
imp 2457 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 209 2518
all 2519
all 2520
= 236 740
imp 2522 89
all 2523
imp 2524 89
+ 745 0
= 17 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2525 2531
imp 2532 89
= 685 993
imp 2534 89
all 2535
imp 2536 89
+ 132 5
= 2538 799
+ 1067 384
= 236 2540
imp 2541 89
all 2542
imp 2543 89
+ 993 132
= 236 2545
imp 2544 2546
+ 2540 1
= 2548 51
imp 2549 89
all 2550
imp 2551 89
imp 2552 196
imp 2553 89
imp 2547 2554
imp 2555 89
imp 2556 2433
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 2440
imp 2562 89
imp 2563 89
imp 2356 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
= 384 2491
imp 2573 89
all 2574
imp 2575 89
imp 2576 2496
imp 2576 89
imp 2578 2499
imp 2579 89
imp 2577 2580
imp 2581 89
imp 2582 89
imp 2572 2583
imp 2584 89
imp 2585 89
imp 2539 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
s 18
+ 2595 1
= 2596 917
imp 2597 89
all 2598
imp 2599 89
+ 922 18
= 384 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2594 2608
imp 489 2609
imp 2537 2610
all 2611
all 2612
all 2613
imp 2614 1014
imp 2615 89
imp 2616 89
imp 2533 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
= 685 799
imp 2626 89
all 2627
imp 2628 89
= 2538 1305
imp 2630 2586
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 2608
imp 489 2639
imp 2629 2640
all 2641
all 2642
all 2643
imp 2644 2345
imp 2645 89
imp 2646 89
imp 2533 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
= 495 532
+ 1313 384
= 236 2657
imp 2658 89
all 2659
imp 2660 89
+ 1067 132
= 236 2662
imp 2661 2663
+ 2657 1
= 2665 51
imp 2666 89
all 2667
imp 2668 89
imp 2669 196
imp 2670 89
imp 2664 2671
imp 2672 89
imp 2673 2433
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 2440
imp 2679 89
imp 2680 89
imp 2356 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
= 532 2491
imp 2690 89
all 2691
imp 2692 89
imp 2693 2496
imp 2693 89
imp 2695 2499
imp 2696 89
imp 2694 2697
imp 2698 89
imp 2699 89
imp 2689 2700
imp 2701 89
imp 2702 89
imp 2656 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
= 17 8
imp 2712 89
imp 2711 2713
imp 2714 89
imp 2715 89
imp 2655 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2625 2724
imp 395 2725
all 2726
all 2727
all 2728
imp 2498 2496
imp 2498 89
imp 2731 2499
imp 2732 89
imp 2730 2733
imp 2734 89
imp 2735 89
imp 2490 2736
imp 2737 89
imp 2738 89
imp 2457 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 209 2750
all 2751
all 2752
imp 2578 2496
imp 2578 89
imp 2755 2499
imp 2756 89
imp 2754 2757
imp 2758 89
imp 2759 89
imp 2572 2760
imp 2761 89
imp 2762 89
imp 2539 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 2608
imp 489 2772
imp 2537 2773
all 2774
all 2775
all 2776
imp 2777 1014
imp 2778 89
imp 2779 89
imp 2533 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2630 2763
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 2608
imp 489 2797
imp 2629 2798
all 2799
all 2800
all 2801
imp 2802 2345
imp 2803 89
imp 2804 89
imp 2533 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2695 2496
imp 2695 89
imp 2815 2499
imp 2816 89
imp 2814 2817
imp 2818 89
imp 2819 89
imp 2689 2820
imp 2821 89
imp 2822 89
imp 2656 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 2713
imp 2832 89
imp 2833 89
imp 2813 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2788 2842
imp 395 2843
all 2844
all 2845
all 2846
imp 1371 196
imp 1454 1859
imp 2849 89
imp 2850 89
imp 1417 2851
imp 2852 89
imp 2853 89
imp 1380 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 1378 2868
imp 2869 89
imp 2848 2870
imp 2871 89
= 132 59
imp 2873 89
imp 2872 2874
imp 2875 89
imp 2876 89
imp 1364 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 1701 196
imp 1779 1859
imp 2887 89
imp 2888 89
imp 1744 2889
imp 2890 89
imp 2891 89
imp 1709 2892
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
imp 1707 2906
imp 2907 89
imp 2886 2908
imp 2909 89
imp 2910 2439
imp 2356 2911
imp 2885 2912
all 2913
all 2914
all 2915
all 2916
all 2917
= 582 0
imp 2919 89
all 2920
imp 2921 89
imp 2922 196
= 2 132
imp 2924 89
all 2925
imp 2926 89
= 1503 539
imp 1552 1859
imp 2929 89
imp 2930 89
imp 2036 2931
imp 2932 89
imp 2933 89
imp 2928 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2927 2948
imp 2949 89
imp 2923 2950
imp 2951 89
imp 2952 2440
imp 2953 89
imp 2954 89
imp 1552 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 1612
all 2964
all 2965
= 18 117
imp 2010 2967
imp 137 1702
imp 2969 89
imp 2968 2970
imp 2971 89
imp 2010 392
imp 137 196
imp 2974 89
imp 2973 2975
imp 2976 89
imp 2977 109
imp 2972 2978
all 2979
all 2980
all 2981
all 2982
imp 2362 89
all 2984
imp 2985 89
imp 2986 2283
+ 1926 1
= 2988 51
imp 2989 89
all 2990
imp 2991 89
imp 2992 196
imp 2993 89
imp 2987 2994
imp 2995 89
= 7 132
imp 2997 89
all 2998
imp 2999 89
imp 3000 2499
= 1708 132
* 59 532
= 3003 17
imp 3004 89
imp 1269 3005
imp 3006 89
imp 3007 89
imp 1779 3008
imp 3009 89
imp 3010 89
imp 1528 3011
imp 3012 89
imp 3013 89
imp 3002 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 655 3028
imp 3029 89
imp 3001 3030
imp 3031 89
imp 3032 89
imp 2996 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 2298 2321
imp 3038 3039
all 3040
all 3041
all 3042
all 3043
imp 3000 1702
imp 1528 1788
imp 3046 89
imp 3047 89
imp 3002 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 655 3062
imp 3063 89
imp 3045 3064
imp 3065 89
imp 3066 89
imp 2996 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 109
imp 3038 3073
all 3074
all 3075
all 3076
all 3077
+ 710 539
= 236 3079
imp 3080 89
all 3081
imp 3082 89
+ 539 532
= 236 3084
imp 3083 3085
+ 3079 1
= 3087 51
imp 3088 89
all 3089
imp 3090 89
imp 3091 196
imp 3092 89
imp 3086 3093
imp 3094 89
= 7 539
imp 3096 89
all 3097
imp 3098 89
imp 3099 1702
+ 539 1
= 3101 5
imp 3102 89
all 3103
imp 3104 89
+ 1166 117
= 3106 132
= 582 1392
imp 3108 89
all 3109
imp 3110 89
+ 1397 132
= 17 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3111 3117
imp 3118 89
imp 3119 89
imp 1388 3120
imp 3121 89
imp 3122 89
imp 753 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 1785
imp 3132 89
imp 3133 89
imp 1528 3134
imp 3135 89
imp 3136 89
imp 3107 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3105 3151
imp 3152 89
imp 3100 3153
imp 3154 89
imp 3155 89
imp 3095 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 2874
imp 3162 89
imp 3163 89
imp 1364 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 2438 2439
imp 2356 3173
imp 3172 3174
all 3175
all 3176
all 3177
all 3178
all 3179
imp 3085 89
all 3181
imp 3182 89
imp 3183 2358
+ 3084 1
= 3185 51
imp 3186 89
all 3187
imp 3188 89
imp 3189 196
imp 3190 89
imp 3184 3191
imp 3192 89
= 7 532
imp 3194 89
all 3195
imp 3196 89
imp 3197 1702
= 1374 5
imp 3199 89
all 3200
imp 3201 89
= 1379 132
imp 1454 1785
imp 3204 89
imp 3205 89
imp 1528 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3202 3223
imp 3224 89
imp 3198 3225
imp 3226 89
imp 3227 89
imp 3193 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
= 117 59
imp 3234 89
imp 3233 3235
imp 3236 89
imp 3237 89
imp 1235 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
= 685 384
imp 3247 89
all 3248
imp 3249 89
imp 3250 196
= 2378 117
imp 3252 89
all 3253
imp 3254 89
= 2383 532
imp 2408 1859
imp 3257 89
imp 3258 89
imp 1340 3259
imp 3260 89
imp 3261 89
imp 3256 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3255 3276
imp 3277 89
imp 3251 3278
imp 3279 89
imp 3280 3235
imp 3281 89
imp 3282 89
imp 1235 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 2298 3291
imp 3246 3292
all 3293
all 3294
all 3295
all 3296
+ 384 0
= 236 3298
imp 3299 89
all 3300
imp 3301 89
+ 132 0
= 236 3303
imp 3302 3304
+ 3298 1
= 3306 51
imp 3307 89
all 3308
imp 3309 89
imp 3310 196
imp 3311 89
imp 3305 3312
imp 3313 89
imp 1500 1702
imp 1552 1785
imp 3316 89
imp 3317 89
imp 1528 3318
imp 3319 89
imp 3320 89
imp 1504 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 102 3335
imp 3336 89
imp 3315 3337
imp 3338 89
imp 3339 89
imp 3314 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 2440
imp 3346 89
imp 3347 89
imp 1552 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 1612
all 3357
all 3358
= 140 117
imp 3360 2507
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
= 17 2491
imp 3369 89
all 3370
imp 3371 89
imp 3372 1612
imp 3372 89
imp 3374 196
imp 3375 89
imp 3373 3376
imp 3377 89
imp 3368 3378
all 3379
all 3380
imp 3360 2739
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3374 1612
imp 3374 89
imp 3391 196
imp 3392 89
imp 3390 3393
imp 3394 89
imp 3389 3395
all 3396
all 3397
imp 955 1600
imp 3399 89
imp 3400 89
imp 909 3401
imp 3402 89
imp 3403 89
imp 753 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 1612
all 3413
= 685 0
imp 3415 89
all 3416
imp 3417 89
= 2538 539
imp 3419 2586
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 2608
imp 489 3428
imp 3418 3429
all 3430
all 3431
all 3432
imp 2533 89
imp 3433 3434
imp 3435 89
imp 3436 89
imp 2533 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
all 3445
imp 3233 2440
imp 3447 89
imp 3448 89
imp 1235 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 109
imp 3246 3458
all 3459
all 3460
all 3461
all 3462
= 2538 384
= 117 1
imp 2576 3465
= 117 0
imp 2578 3467
imp 3468 89
imp 3466 3469
imp 3470 89
imp 3471 89
imp 2572 3472
imp 3473 89
imp 3474 89
imp 3464 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3464 2586
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 109
imp 3483 3492
all 3493
all 3494
all 3495
all 3496
= 685 710
imp 3498 89
all 3499
imp 3500 89
= 2538 1166
imp 3502 2586
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 2608
imp 489 3511
imp 3501 3512
all 3513
all 3514
all 3515
imp 3516 1667
imp 3517 89
imp 3518 89
imp 2533 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
= 685 1067
imp 3528 89
all 3529
imp 3530 89
imp 3531 3512
all 3532
all 3533
all 3534
s 1164
+ 3536 1
* 1081 5
s 3538
= 3537 3539
imp 3540 89
all 3541
imp 3542 89
* 1 3539
+ 3544 1164
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3543 3550
imp 3551 89
imp 3552 89
imp 3535 3553
imp 3554 89
imp 3555 89
imp 2533 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3491 3564
imp 3527 3565
all 3566
all 3567
all 3568
all 3569
= 8 173
imp 3571 89
all 3572
imp 3573 89
= 685 539
imp 3575 89
all 3576
imp 3577 89
imp 3578 2610
all 3579
all 3580
all 3581
imp 3582 837
imp 3583 89
imp 3584 89
imp 2533 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3574 3596
all 3597
all 3598
imp 3419 2763
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 2608
imp 489 3608
imp 3418 3609
all 3610
all 3611
all 3612
imp 3613 3434
imp 3614 89
imp 3615 89
imp 2533 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
all 3624
imp 2578 3465
imp 2755 3467
imp 3627 89
imp 3626 3628
imp 3629 89
imp 3630 89
imp 2572 3631
imp 3632 89
imp 3633 89
imp 3464 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3464 2763
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 109
imp 3642 3651
all 3652
all 3653
all 3654
all 3655
imp 3502 2763
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 2608
imp 489 3665
imp 3501 3666
all 3667
all 3668
all 3669
imp 3670 1667
imp 3671 89
imp 3672 89
imp 2533 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3531 3666
all 3682
all 3683
all 3684
imp 3685 3553
imp 3686 89
imp 3687 89
imp 2533 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3650 3696
imp 3681 3697
all 3698
all 3699
all 3700
all 3701
imp 3578 2773
all 3703
all 3704
all 3705
imp 3706 837
imp 3707 89
imp 3708 89
imp 2533 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3574 3720
all 3721
all 3722
imp 2217 196
imp 2247 2191
imp 3725 89
imp 3726 89
imp 2223 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 2222 3741
imp 3742 89
imp 3724 3743
imp 3744 89
* 303 5
* 1 173
= 3746 3747
imp 3745 3748
imp 2084 3749
all 3750
all 3751
all 3752
all 3753
+ 132 51
s 3755
+ 3756 1
+ 117 51
= 3757 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 196
+ 3758 1
= 3764 3755
imp 3765 89
all 3766
imp 3767 89
+ 532 51
+ 3769 117
+ 539 51
= 3770 3771
+ 1426 51
= 174 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 777
all 3778
all 3779
+ 1166 51
s 3781
* 3782 5
s 3783
= 1174 3784
imp 3785 89
all 3786
imp 3787 89
* 1 3784
+ 3789 384
= 17 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 3788 3795
imp 3796 89
imp 3797 89
imp 3780 3798
imp 3799 89
imp 3800 89
imp 753 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
+ 1305 51
= 174 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 777
all 3815
all 3816
+ 799 51
s 3818
* 3819 5
s 3820
= 582 3821
imp 3822 89
all 3823
imp 3824 89
* 1 3821
+ 3826 132
= 17 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3825 3832
imp 3833 89
imp 3834 89
imp 3817 3835
imp 3836 89
imp 3837 89
imp 753 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 1859
imp 3847 89
imp 3848 89
imp 3809 3849
imp 3850 89
imp 3851 89
imp 3772 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3768 3866
imp 3867 89
imp 3763 3868
imp 3869 89
* 3758 5
+ 17 51
* 1 3872
= 3871 3873
imp 3870 3874
imp 2084 3875
all 3876
all 3877
all 3878
all 3879
= 174 3818
imp 3881 89
all 3882
imp 3883 89
imp 3884 777
all 3885
all 3886
s 3771
* 3888 5
s 3889
= 582 3890
imp 3891 89
all 3892
imp 3893 89
* 1 3890
+ 3895 132
= 17 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3894 3901
imp 3902 89
imp 3903 89
imp 3887 3904
imp 3905 89
imp 3906 89
imp 753 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
s 3769
+ 3916 1
+ 384 51
= 3917 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 196
+ 3918 1
= 3924 3769
imp 3925 89
all 3926
imp 3927 89
+ 710 51
+ 3929 117
= 3930 3818
+ 1418 51
= 174 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 777
all 3937
all 3938
s 3773
* 3940 5
s 3941
= 1174 3942
imp 3943 89
all 3944
imp 3945 89
* 1 3942
+ 3947 384
= 17 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3946 3953
imp 3954 89
imp 3955 89
imp 3939 3956
imp 3957 89
imp 3958 89
imp 753 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
+ 1389 51
= 174 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 777
all 3973
all 3974
s 3810
* 3976 5
s 3977
= 582 3978
imp 3979 89
all 3980
imp 3981 89
* 1 3978
+ 3983 132
= 17 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3982 3989
imp 3990 89
imp 3991 89
imp 3975 3992
imp 3993 89
imp 3994 89
imp 753 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 1859
imp 4004 89
imp 4005 89
imp 3967 4006
imp 4007 89
imp 4008 89
imp 3931 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 3928 4023
imp 4024 89
imp 3923 4025
imp 4026 89
imp 4027 3235
imp 4028 89
imp 4029 89
imp 3915 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
+ 849 1
= 4039 384
imp 4040 89
all 4041
imp 4042 89
imp 4043 196
= 2378 532
imp 4045 89
all 4046
imp 4047 89
= 2383 799
= 1174 1429
imp 4050 89
all 4051
imp 4052 89
+ 1434 384
= 17 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4061 89
imp 1425 4062
imp 4063 89
imp 4064 89
imp 753 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 3259
imp 4074 89
imp 4075 89
imp 4049 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4048 4090
imp 4091 89
imp 4044 4092
imp 4093 89
imp 4094 2440
imp 4095 89
imp 4096 89
imp 1235 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
* 3758 1
= 5 4106
imp 4105 4107
imp 4038 4108
all 4109
all 4110
all 4111
all 4112
imp 206 1156
all 4114
all 4115
all 4116
imp 2910 2440
imp 4118 89
imp 4119 89
imp 2356 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 196
imp 1971 4129
all 4130
all 4131
all 4132
= 174 1313
imp 4134 89
all 4135
imp 4136 89
imp 4137 777
all 4138
all 4139
s 993
* 4141 5
s 4142
= 582 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 132
= 17 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
imp 4156 89
imp 4140 4157
imp 4158 89
imp 4159 89
imp 753 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
+ 539 849
= 236 4169
imp 4170 89
all 4171
imp 4172 89
+ 532 583
= 236 4174
imp 4173 4175
+ 4169 1
= 4177 51
imp 4178 89
all 4179
imp 4180 89
imp 4181 196
imp 4182 89
imp 4176 4183
imp 4184 89
= 7 849
imp 4186 89
all 4187
imp 4188 89
imp 4189 1702
= 4039 5
imp 4191 89
all 4192
imp 4193 89
+ 1313 117
= 4195 132
s 1418
= 174 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 777
all 4202
all 4203
s 1427
* 4205 5
s 4206
= 582 4207
imp 4208 89
all 4209
imp 4210 89
* 1 4207
+ 4212 132
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4211 4218
imp 4219 89
imp 4220 89
imp 4204 4221
imp 4222 89
imp 4223 89
imp 753 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 1785
imp 4233 89
imp 4234 89
imp 1528 4235
imp 4236 89
imp 4237 89
imp 4196 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4194 4252
imp 4253 89
imp 4190 4254
imp 4255 89
imp 4256 89
imp 4185 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 3235
imp 4263 89
imp 4264 89
imp 4168 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
* 2287 1
= 5 4274
imp 3457 4275
imp 4273 4276
all 4277
all 4278
all 4279
all 4280
= 2538 583
imp 4282 2586
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
= 1 3746
imp 4290 4291
imp 3483 4292
all 4293
all 4294
all 4295
all 4296
= 2538 1752
imp 4298 2586
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 2608
imp 489 4307
imp 3501 4308
all 4309
all 4310
all 4311
imp 4312 1052
imp 4313 89
imp 4314 89
imp 2533 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 4291
imp 3527 4324
all 4325
all 4326
imp 3574 4327
all 4328
all 4329
imp 4282 2763
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 4291
imp 3642 4339
all 4340
all 4341
all 4342
all 4343
imp 4298 2763
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 2608
imp 489 4353
imp 3501 4354
all 4355
all 4356
all 4357
imp 4358 1052
imp 4359 89
imp 4360 89
imp 2533 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 4291
imp 3681 4370
all 4371
all 4372
imp 3574 4373
all 4374
all 4375
= 737 0
= 1 5
imp 4377 4378
= 236 737
imp 4380 89
all 4381
imp 4382 89
= 7 737
imp 4384 89
all 4385
imp 4386 89
* 737 1
+ 4388 5
= 4389 17
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
imp 4383 4396
imp 4397 89
imp 4379 4398
imp 4399 89
imp 197 1612
imp 4400 4401
all 4402
all 4403
= 5 2491
imp 4405 89
all 4406
imp 4407 89
= 4388 5
imp 4409 89
all 4410
imp 4411 89
imp 4408 4412
imp 4412 4408
imp 4414 89
imp 4413 4415
imp 4416 89
all 4417
imp 221 89
all 4419
imp 4420 89
imp 4421 196
all 4422
= 258 18
imp 4424 89
all 4425
imp 4426 89
= 258 5
imp 4428 89
all 4429
imp 4430 89
imp 4427 4431
imp 262 4432
all 4433
all 4434
all 4435
imp 4427 262
imp 4431 4437
all 4438
all 4439
all 4440
+ 17 153
+ 0 258
= 4442 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
= 70 5
imp 4451 89
all 4452
imp 4453 89
imp 4450 4454
all 4455
all 4456
* 132 5
+ 117 4458
* 132 1
+ 17 4460
= 4459 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
+ 17 4458
+ 117 4460
= 4469 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4468 4477
all 4478
all 4479
all 4480
+ 69 1
= 4482 117
imp 4483 89
imp 443 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 249 4492
all 4493
all 4494
imp 2499 1702
+ 368 1
= 4497 132
imp 4498 89
imp 3000 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 513 4504
imp 4505 89
imp 4496 4506
imp 4507 89
imp 4486 4508
all 4509
all 4510
all 4511
all 4512
imp 1702 196
imp 245 4489
imp 4515 89
imp 4514 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
all 4521
all 4522
* 132 117
+ 4524 17
= 4525 384
imp 4526 89
imp 3250 4527
imp 4528 89
+ 4458 1
= 4530 384
imp 4531 89
imp 2376 4532
imp 4533 89
= 117 5
imp 2496 89
imp 4535 4536
imp 4537 89
imp 4534 4538
imp 4529 4539
all 4540
all 4541
all 4542
all 4543
all 4544
all 4545
= 1 117
imp 2499 4547
+ 258 5
= 4549 132
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 443 4554
imp 4555 89
imp 513 4556
imp 4557 89
imp 4548 4558
imp 4559 89
imp 4560 4486
imp 4508 4561
imp 513 4562
all 4563
all 4564
all 4565
all 4566
imp 4560 4483
imp 4508 4568
all 4569
all 4570
all 4571
all 4572
= 1 17
imp 1702 4574
+ 70 5
= 4576 117
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 399 4581
imp 4582 89
imp 245 4583
imp 4584 89
imp 4575 4585
imp 4586 89
+ 132 258
= 4442 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4587 4595
all 4596
all 4597
all 4598
imp 4486 4560
all 4600
all 4601
all 4602
all 4603
imp 4587 89
all 4605
imp 4606 89
all 4607
all 4608
imp 197 113
imp 4454 4610
all 4611
all 4612
+ 17 132
* 384 5
+ 4614 4615
+ 17 117
* 384 1
+ 4617 4618
= 4616 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
+ 132 4615
+ 117 4618
= 4627 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4626 4635
all 4636
all 4637
all 4638
all 4639
imp 4635 4626
all 4641
all 4642
all 4643
all 4644
imp 4454 4450
all 4646
all 4647
+ 2287 4460
= 4459 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 4431
imp 4431 4656
imp 4658 89
imp 4657 4659
imp 4660 89
all 4661
all 4662
all 4663
+ 4617 1
= 4665 5
imp 4666 89
all 4667
imp 4668 89
imp 191 4669
imp 4468 4670
all 4671
all 4672
all 4673
+ 5 117
= 174 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 113
imp 4468 4680
all 4681
all 4682
all 4683
imp 443 109
imp 816 4685
imp 4468 4686
all 4687
all 4688
all 4689
+ 117 4615
+ 17 4618
= 4691 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
= 4627 4692
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4699 4706
imp 4635 4707
all 4708
all 4709
all 4710
all 4711
+ 17 258
= 4442 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
all 4720
all 4721
* 0 5
+ 117 4723
+ 17 48
= 4724 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 109
imp 109 4732
imp 4734 89
imp 4733 4735
imp 4736 89
all 4737
all 4738
= 5 117
imp 1372 4740
= 236 384
imp 4742 89
all 4743
imp 4744 89
+ 4618 17
= 4746 132
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 531 4751
imp 4752 89
imp 4745 4753
imp 4754 89
imp 4741 4755
imp 4756 89
imp 1372 4574
+ 4618 5
= 4759 117
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 2376 4764
imp 4765 89
imp 4745 4766
imp 4767 89
imp 4758 4768
imp 4769 89
* 532 5
+ 384 4771
* 532 1
+ 132 4773
= 4772 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 109
imp 109 4781
imp 4783 89
imp 4782 4784
imp 4785 89
imp 4770 4786
imp 4757 4787
all 4788
all 4789
all 4790
all 4791
all 4792
imp 2499 4740
+ 258 17
= 4795 132
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 816 4800
imp 4801 89
imp 513 4802
imp 4803 89
imp 4794 4804
imp 4805 89
imp 4560 109
imp 4806 4807
all 4808
all 4809
all 4810
all 4811
= 4576 0
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 399 4817
imp 4818 89
imp 245 4819
imp 4820 89
imp 4514 4821
imp 4822 89
imp 4823 196
all 4824
all 4825
= 70 117
imp 4827 89
all 4828
imp 4829 89
imp 196 4830
imp 4830 196
imp 4832 89
imp 4831 4833
imp 4834 89
imp 4587 4835
all 4836
all 4837
all 4838
+ 132 69
+ 117 70
= 4840 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 1702 4547
= 4576 132
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 399 4854
imp 4855 89
imp 245 4856
imp 4857 89
imp 4849 4858
imp 4859 89
imp 4860 4574
all 4861
imp 191 4862
imp 4848 4863
all 4864
all 4865
all 4866
imp 4400 196
all 4868
imp 4408 4869
imp 4869 4408
imp 4871 89
imp 4870 4872
imp 4873 89
all 4874
imp 4408 89
imp 4400 1612
all 4877
imp 4876 4878
imp 4878 4876
imp 4880 89
imp 4879 4881
imp 4882 89
all 4883
= 51 2491
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
+ 117 895
+ 17 4388
= 4890 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 3372 4408
imp 4408 3372
imp 4900 89
imp 4899 4901
imp 4902 89
imp 4898 4903
imp 4903 4898
imp 4905 89
imp 4904 4906
imp 4907 89
all 4908
all 4909
+ 138 4615
+ 2287 4618
= 4911 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 4635
all 4920
all 4921
all 4922
all 4923
imp 4635 4919
all 4925
all 4926
all 4927
all 4928
= 18 2491
imp 4930 89
all 4931
imp 4932 89
imp 4933 4903
imp 4903 4933
imp 4935 89
imp 4934 4936
imp 4937 89
all 4938
all 4939
+ 5 51
= 4941 2491
imp 4942 89
all 4943
imp 4944 89
imp 4945 4876
imp 4876 4945
imp 4947 89
imp 4946 4948
imp 4949 89
all 4950
+ 895 51
= 4388 4952
imp 4953 89
all 4954
all 4955
imp 4955 89
imp 4957 89
all 4958
= 4952 2491
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
+ 4388 51
= 5 4966
imp 4967 89
all 4968
imp 4969 89
imp 4876 4970
imp 4970 4876
imp 4972 89
imp 4971 4973
imp 4974 89
all 4975
= 685 896
imp 4977 89
all 4978
imp 4979 89
+ 901 117
= 17 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4980 4986
imp 4987 89
imp 4988 89
imp 977 4989
imp 4990 89
imp 4991 89
imp 909 4992
imp 4993 89
imp 4994 89
imp 753 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 196
all 5004
= 911 4141
imp 5006 89
all 5007
imp 5008 89
imp 5009 951
all 5010
all 5011
all 5012
s 860
* 5014 5
s 5015
= 685 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 117
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
imp 5029 89
imp 5013 5030
imp 5031 89
imp 5032 89
imp 909 5033
imp 5034 89
imp 5035 89
imp 753 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
= 911 799
imp 5045 89
all 5046
imp 5047 89
imp 5048 951
all 5049
all 5050
all 5051
imp 5052 2345
imp 5053 89
imp 5054 89
imp 909 5055
imp 5056 89
imp 5057 89
imp 753 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
= 911 1313
imp 5067 89
all 5068
imp 5069 89
imp 5070 951
all 5071
all 5072
all 5073
s 849
* 5075 5
s 5076
= 685 5077
imp 5078 89
all 5079
imp 5080 89
* 1 5077
+ 5082 117
= 17 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5081 5088
imp 5089 89
imp 5090 89
imp 5074 5091
imp 5092 89
imp 5093 89
imp 909 5094
imp 5095 89
imp 5096 89
imp 753 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
* 303 8
= 17 5106
imp 5107 89
imp 5105 5108
imp 5109 89
imp 5110 89
imp 5066 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5044 5119
all 5120
all 5121
imp 1036 1667
imp 5123 89
imp 5124 89
imp 909 5125
imp 5126 89
imp 5127 89
imp 753 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 1066 109
imp 5136 5137
all 5138
all 5139
= 911 1067
imp 5141 89
all 5142
imp 5143 89
imp 5144 951
all 5145
all 5146
all 5147
= 582 3539
imp 5149 89
all 5150
imp 5151 89
+ 3544 132
= 17 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 5152 5158
imp 5159 89
imp 5160 89
imp 5148 5161
imp 5162 89
imp 5163 89
imp 909 5164
imp 5165 89
imp 5166 89
imp 753 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
= 685 3539
imp 5176 89
all 5177
imp 5178 89
+ 3544 117
= 17 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5179 5185
imp 5186 89
imp 5187 89
imp 5148 5188
imp 5189 89
imp 5190 89
imp 909 5191
imp 5192 89
imp 5193 89
imp 753 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 109
imp 5175 5203
all 5204
all 5205
imp 5206 89
imp 5140 5207
imp 5208 89
all 5209
all 5140
* 583 1164
s 5212
+ 5213 1
= 5214 1084
imp 5215 89
all 5216
imp 5217 89
+ 1089 5212
= 17 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5218 5224
imp 5225 89
imp 5226 89
imp 1076 5227
imp 5228 89
imp 5229 89
imp 909 5230
imp 5231 89
imp 5232 89
imp 753 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5202 5241
imp 5136 5242
all 5243
all 5244
all 5245
= 1174 1244
imp 5247 89
all 5248
imp 5249 89
+ 1249 384
= 17 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5250 5256
imp 5257 89
imp 5258 89
imp 5052 5259
imp 5260 89
imp 5261 89
imp 909 5262
imp 5263 89
imp 5264 89
imp 753 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
= 582 5077
imp 5274 89
all 5275
imp 5276 89
+ 5082 132
= 17 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 5285 89
imp 5074 5286
imp 5287 89
imp 5288 89
imp 909 5289
imp 5290 89
imp 5291 89
imp 753 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
= 911 2161
imp 5301 89
all 5302
imp 5303 89
imp 5304 951
all 5305
all 5306
all 5307
s 5075
* 5309 5
s 5310
= 685 5311
imp 5312 89
all 5313
imp 5314 89
* 1 5311
+ 5316 117
= 17 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5315 5322
imp 5323 89
imp 5324 89
imp 5308 5325
imp 5326 89
imp 5327 89
imp 909 5328
imp 5329 89
imp 5330 89
imp 753 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
= 1 931
imp 5339 5340
imp 5300 5341
imp 5273 5342
all 5343
all 5344
all 5345
all 5346
= 911 1166
imp 5348 89
all 5349
imp 5350 89
imp 5351 951
all 5352
all 5353
all 5354
imp 5355 1224
imp 5356 89
imp 5357 89
imp 909 5358
imp 5359 89
imp 5360 89
imp 753 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
= 911 1752
imp 5370 89
all 5371
imp 5372 89
imp 5373 951
all 5374
all 5375
all 5376
= 685 4143
imp 5378 89
all 5379
imp 5380 89
+ 4148 117
= 17 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5381 5387
imp 5388 89
imp 5389 89
imp 5377 5390
imp 5391 89
imp 5392 89
imp 909 5393
imp 5394 89
imp 5395 89
imp 753 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
= 588 198
imp 5404 5405
imp 5369 5406
all 5407
all 5408
= 685 1084
imp 5410 89
all 5411
imp 5412 89
+ 1089 117
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5413 5419
imp 5420 89
imp 5421 89
imp 1076 5422
imp 5423 89
imp 5424 89
imp 909 5425
imp 5426 89
imp 5427 89
imp 753 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
* 761 5
s 5437
= 1 5438
imp 5436 5439
imp 5175 5440
imp 5409 5441
all 5442
all 5443
all 5444
= 1 686
imp 5404 5446
imp 5369 5447
all 5448
all 5449
= 5437 198
imp 5436 5451
imp 5175 5452
imp 5450 5453
all 5454
all 5455
all 5456
* 737 710
= 911 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 951
all 5463
all 5464
all 5465
* 737 384
s 5467
* 5468 5
s 5469
= 582 5470
imp 5471 89
all 5472
imp 5473 89
* 1 5470
+ 5475 132
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
imp 5483 89
imp 5466 5484
imp 5485 89
imp 5486 89
imp 909 5487
imp 5488 89
imp 5489 89
imp 753 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
s 5458
= 911 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 951
all 5504
all 5505
all 5506
s 5468
* 5508 5
s 5509
= 685 5510
imp 5511 89
all 5512
imp 5513 89
* 1 5510
+ 5515 117
= 17 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5514 5521
imp 5522 89
imp 5523 89
imp 5507 5524
imp 5525 89
imp 5526 89
imp 909 5527
imp 5528 89
imp 5529 89
imp 753 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
* 737 17
s 5539
* 5540 5
= 5541 198
imp 5538 5542
imp 5498 5543
all 5544
all 5545
= 582 5510
imp 5547 89
all 5548
imp 5549 89
+ 5515 132
= 17 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5558 89
imp 5507 5559
imp 5560 89
imp 5561 89
imp 909 5562
imp 5563 89
imp 5564 89
imp 753 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
s 5499
= 911 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 951
all 5579
all 5580
all 5581
s 5508
* 5583 5
s 5584
= 685 5585
imp 5586 89
all 5587
imp 5588 89
* 1 5585
+ 5590 117
= 17 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5589 5596
imp 5597 89
imp 5598 89
imp 5582 5599
imp 5600 89
imp 5601 89
imp 909 5602
imp 5603 89
imp 5604 89
imp 753 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
s 5540
* 5614 5
s 5615
= 1 5616
imp 5613 5617
imp 5573 5618
all 5619
all 5620
imp 5621 89
imp 5546 5622
imp 5623 89
all 5624
= 117 2491
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
= 1 759
imp 5202 5631
imp 5136 5632
imp 5630 5633
all 5634
all 5635
all 5636
= 758 198
imp 5202 5638
imp 5136 5639
imp 5629 5640
all 5641
all 5642
all 5643
= 685 1313
imp 5645 89
all 5646
imp 5647 89
imp 5648 3512
all 5649
all 5650
all 5651
imp 5652 5286
imp 5653 89
imp 5654 89
imp 2533 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5648 3666
all 5664
all 5665
all 5666
imp 5667 5091
imp 5668 89
imp 5669 89
imp 2533 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
= 5 25
imp 5678 5679
imp 5663 5680
imp 5273 5681
all 5682
all 5683
all 5684
all 5685
imp 5686 89
imp 1151 5687
imp 5688 89
imp 5689 89
imp 894 5690
imp 5691 89
hyp
mp 736 5693 5693
mp 894 5693 5693
mp 1151 5693 5693
mp 5686 5696 5693
intro 5697
mp 5689 5695 5698
intro 5699
mp 5692 5694 5700
intro 5701
intro 5702
= 1174 5077
imp 5704 89
all 5705
imp 5706 89
+ 5082 384
= 17 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
imp 5715 89
imp 5074 5716
imp 5717 89
imp 5718 89
imp 909 5719
imp 5720 89
imp 5721 89
imp 753 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
= 685 2161
imp 5731 89
all 5732
imp 5733 89
imp 5734 4308
all 5735
all 5736
all 5737
= 582 5311
imp 5739 89
all 5740
imp 5741 89
+ 5316 132
= 17 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 5742 5748
imp 5749 89
imp 5750 89
imp 5738 5751
imp 5752 89
imp 5753 89
imp 2533 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5734 4354
all 5763
all 5764
all 5765
imp 5766 5325
imp 5767 89
imp 5768 89
imp 2533 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 5679
imp 5762 5778
imp 5730 5779
all 5780
all 5781
all 5782
imp 5685 5783
all 5784
= 1174 740
imp 5786 89
all 5787
imp 5788 89
+ 745 384
= 17 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5789 5795
imp 5796 89
imp 5797 89
imp 955 5798
imp 5799 89
imp 5800 89
imp 909 5801
imp 5802 89
imp 5803 89
imp 753 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
= 685 51
imp 5813 89
all 5814
imp 5815 89
= 2538 0
imp 5817 2586
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 2608
imp 489 5826
imp 5816 5827
all 5828
all 5829
all 5830
= 582 896
imp 5832 89
all 5833
imp 5834 89
+ 901 132
= 17 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5842 89
imp 5843 89
imp 5831 5844
imp 5845 89
imp 5846 89
imp 2533 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5817 2763
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 2608
imp 489 5864
imp 5816 5865
all 5866
all 5867
all 5868
imp 5869 4989
imp 5870 89
imp 5871 89
imp 2533 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 5679
imp 5855 5881
imp 5812 5882
all 5883
all 5884
all 5885
ind 5685
= 2 0
imp 5888 89
all 5889
imp 5890 89
imp 3418 5827
all 5892
all 5893
all 5894
imp 5895 1541
imp 5896 89
imp 5897 89
imp 2533 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
+ 0 5
= 5907 0
+ 51 384
= 236 5909
imp 5910 89
all 5911
imp 5912 89
+ 51 132
= 236 5914
imp 5913 5915
+ 5909 1
= 5917 51
imp 5918 89
all 5919
imp 5920 89
imp 5921 196
imp 5922 89
imp 5916 5923
imp 5924 89
imp 5925 2433
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 2440
imp 5931 89
imp 5932 89
imp 2356 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
= 0 2491
imp 5942 89
all 5943
imp 5944 89
imp 5945 2496
imp 5945 89
imp 5947 2499
imp 5948 89
imp 5946 5949
imp 5950 89
imp 5951 89
imp 5941 5952
imp 5953 89
imp 5954 89
imp 5908 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
= 117 8
imp 5964 89
imp 5963 5965
imp 5966 89
imp 5967 89
imp 5906 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5831 4989
imp 5976 89
imp 5977 89
imp 2533 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5963 2713
imp 5987 89
imp 5988 89
imp 5906 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5986 5997
imp 5891 5998
= 25 0
imp 6000 89
all 6001
imp 6002 89
imp 2537 5827
all 6004
all 6005
all 6006
imp 6007 1014
imp 6008 89
imp 6009 89
imp 2533 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 2629 5827
all 6019
all 6020
all 6021
imp 6022 2345
imp 6023 89
imp 6024 89
imp 2533 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
= 495 0
imp 6034 2703
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 2713
imp 6043 89
imp 6044 89
imp 6033 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6018 6053
imp 6003 6054
all 6055
spec 2728 0 5693
spec 6056 0 6057
spec 5999 5 6058
mp 5891 6059 5693
mp 5855 6060 5693
= 17 140
= 117 138
imp 3418 5865
all 6064
all 6065
all 6066
imp 6067 1541
imp 6068 89
imp 6069 89
imp 2533 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 5947 2496
imp 5947 89
imp 6080 2499
imp 6081 89
imp 6079 6082
imp 6083 89
imp 6084 89
imp 5941 6085
imp 6086 89
imp 6087 89
imp 5908 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
= 132 8
imp 6097 89
imp 6096 6098
imp 6099 89
imp 6100 89
imp 6078 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
= 1174 896
imp 6109 89
all 6110
imp 6111 89
+ 901 384
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6112 6118
imp 6119 89
imp 6120 89
imp 5869 6121
imp 6122 89
imp 6123 89
imp 2533 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6096 2713
imp 6133 89
imp 6134 89
imp 6078 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 5880 6143
imp 5891 6144
imp 2537 5865
all 6146
all 6147
all 6148
imp 6149 1014
imp 6150 89
imp 6151 89
imp 2533 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 2629 5865
all 6161
all 6162
all 6163
imp 6164 2345
imp 6165 89
imp 6166 89
imp 2533 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6034 2823
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 2713
imp 6184 89
imp 6185 89
imp 6175 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6160 6194
imp 6003 6195
all 6196
spec 2846 0 5693
spec 6197 0 6198
spec 6145 17 6199
mp 5891 6200 5693
mp 6132 6201 5693
= 132 1303
+ 532 132
= 384 6204
+ 539 384
= 1 6206
= 1 532
refl 384
law 6209
subst 6208 384 2287 5693 6210
= 1164 3101
= 1 384
refl 132
law 6214
subst 6213 132 8 5693 6215
+ 1 117
+ 539 18
= 6217 6218
= 1 132
= 4039 740
imp 6221 89
all 6222
imp 6223 89
+ 745 532
= 17 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6224 6230
imp 6231 89
imp 6232 89
imp 5895 6233
imp 6234 89
imp 6235 89
imp 2533 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
= 384 0
* 51 17
s 6245
= 1367 6246
imp 6247 89
all 6248
imp 6249 89
* 1 6246
+ 6251 539
= 117 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6250 6257
imp 6258 89
= 7 6246
imp 6260 89
all 6261
imp 6262 89
+ 6251 5
= 117 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6263 6269
imp 6270 89
= 532 1
imp 6271 6272
imp 6259 6273
* 51 117
s 6275
= 174 6276
imp 6277 89
all 6278
imp 6279 89
* 1 6276
+ 6281 17
= 132 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 6280 6287
imp 6288 89
= 7 6276
imp 6290 89
all 6291
imp 6292 89
+ 6281 5
= 132 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6293 6299
imp 6300 89
imp 6301 109
imp 6289 6302
all 6303
= 532 482
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 480 6309
imp 6310 89
= 532 637
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 636 6316
imp 6317 89
imp 6318 109
imp 6311 6319
all 6320
all 6321
all 6322
spec 650 5 5693
spec 6323 1 6324
spec 648 0 6325
spec 6304 384 6326
spec 6274 0 6327
mp 6232 6328 5693
mp 2533 6329 5693
intro 6330
mp 6232 5693 5693
intro 6332
intro 6333
mp 6234 5693 6334
intro 6335
dne 6336
mp 6232 6331 6337
intro 6338
mp 5895 5693 5693
intro 6340
intro 6341
mp 6234 5693 6342
intro 6343
dne 6344
mp 5895 6339 6345
intro 6346
mp 6235 5693 5693
intro 6348
intro 6349
mp 6237 5693 6350
intro 6351
dne 6352
mp 6235 6347 6353
intro 6354
mp 2533 5693 5693
intro 6356
intro 6357
mp 6237 5693 6358
intro 6359
dne 6360
mp 2533 6355 6361
intro 6362
mp 6238 6363 5693
mp 6244 5693 6364
intro 6365
gen 6366
mp 6240 5693 6367
intro 6368
dne 6369
mp 1372 5693 6370
intro 6371
gen 6372
mp 6243 5693 6373
intro 6374
dne 6375
refl 117
law 6377
subst 6220 117 0 6376 6378
+ 539 13
= 1503 6380
= 1174 6246
imp 6382 89
all 6383
imp 6384 89
+ 6251 384
= 117 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6385 6391
imp 6392 89
= 132 1
imp 6271 6394
imp 6393 6395
spec 6304 117 6326
spec 6396 0 6397
mp 1540 6398 5693
mp 2533 6399 5693
intro 6400
mp 1540 5693 5693
intro 6402
intro 6403
mp 6068 5693 6404
intro 6405
dne 6406
mp 1540 6401 6407
intro 6408
mp 6067 5693 5693
intro 6410
intro 6411
mp 6068 5693 6412
intro 6413
dne 6414
mp 6067 6409 6415
intro 6416
mp 6069 5693 5693
intro 6418
intro 6419
mp 6071 5693 6420
intro 6421
dne 6422
mp 6069 6417 6423
intro 6424
mp 6071 5693 6358
intro 6426
dne 6427
mp 2533 6425 6428
intro 6429
mp 6072 6430 5693
mp 3467 5693 6431
intro 6432
gen 6433
mp 6074 5693 6434
intro 6435
dne 6436
mp 2499 5693 6437
intro 6438
gen 6439
mp 6077 5693 6440
intro 6441
dne 6442
refl 5
law 6444
subst 4574 5 0 6443 6445
+ 539 5907
= 2 6447
= 17 51
imp 5945 6449
imp 6450 5949
imp 5945 6394
imp 5947 1372
imp 6453 89
imp 6452 6454
imp 6455 89
imp 6456 89
imp 5941 6457
imp 6458 89
imp 6459 89
imp 5908 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 5945 1612
imp 5947 196
imp 6470 89
imp 6469 6471
imp 6472 89
imp 5963 6473
spec 3380 0 5693
spec 6474 17 6475
mp 6468 6476 5693
mp 6450 5693 5693
intro 6478
intro 6479
mp 6451 6477 6480
intro 6481
dne 6482
+ 0 0
= 0 6484
spec 5943 0 5693
= 1 6484
add0 0
law 6488
refl 6484
law 6490
subst 6487 6484 0 6489 6491
mp 6485 6486 6492
intro 6493
mp 5945 6483 6494
refl 17
law 6496
subst 4547 17 51 6495 6497
+ 0 51
+ 539 2
= 6499 6500
imp 5947 1612
imp 6080 196
imp 6503 89
imp 6502 6504
imp 6505 89
imp 6096 6506
spec 3397 0 5693
spec 6507 1 6508
mp 6096 6509 5693
mp 6503 5693 5693
intro 6511
intro 6512
mp 6505 6510 6513
intro 6514
dne 6515
mp 5945 5693 6494
intro 6517
mp 6080 6516 6518
refl 1
law 6520
subst 4378 1 0 6519 6521
+ 1 6484
= 6499 6523
= 1 539
+ 1313 1
= 6526 740
imp 6527 89
all 6528
imp 6529 89
+ 745 799
= 17 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6530 6536
imp 6537 89
imp 6538 89
imp 955 6539
imp 6540 89
imp 6541 89
imp 909 6542
imp 6543 89
imp 6544 89
imp 753 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
spec 3413 532 5693
mp 6553 6554 5693
refl 532
law 6556
subst 6525 532 51 6555 6557
= 6499 1
+ 51 6484
= 1 6560
= 6560 1
+ 51 0
add0 51
law 6564
= 6560 236
refl 6560
law 6567
subst 6566 6484 0 6489 6568
subst 6562 6563 51 6565 6569
subst 6561 6560 51 6570 6568
spec 3 51 5693
subst 6559 51 6560 6571 6572
subst 6524 51 532 6558 6573
subst 6501 0 1 6522 6574
subst 6448 51 17 6498 6575
subst 6381 0 5 6446 6576
subst 6219 0 117 6379 6577
subst 6212 8 132 6216 6578
subst 6207 2287 384 6211 6579
intro 6580
mp 6097 5693 5693
intro 6582
intro 6583
mp 6099 5693 6584
intro 6585
dne 6586
mp 6097 6581 6587
intro 6588
mp 6096 5693 5693
intro 6590
intro 6591
mp 6099 5693 6592
intro 6593
dne 6594
mp 6096 6589 6595
intro 6596
mp 6100 5693 5693
intro 6598
intro 6599
mp 6102 5693 6600
intro 6601
dne 6602
mp 6100 6597 6603
intro 6604
mp 6078 5693 5693
intro 6606
intro 6607
mp 6102 5693 6608
intro 6609
dne 6610
mp 6078 6605 6611
intro 6612
mp 6103 6613 5693
mp 6205 5693 6614
intro 6615
gen 6616
mp 6105 5693 6617
intro 6618
dne 6619
mp 6203 5693 6620
intro 6621
gen 6622
mp 6108 6202 6623
intro 6624
dne 6625
intro 6626
mp 5964 5693 5693
intro 6628
intro 6629
mp 5966 5693 6630
intro 6631
dne 6632
mp 5964 6627 6633
intro 6634
mp 5963 5693 5693
intro 6636
intro 6637
mp 5966 5693 6638
intro 6639
dne 6640
mp 5963 6635 6641
intro 6642
mp 5967 5693 5693
intro 6644
intro 6645
mp 5969 5693 6646
intro 6647
dne 6648
mp 5967 6643 6649
intro 6650
mp 5906 5693 5693
intro 6652
intro 6653
mp 5969 5693 6654
intro 6655
dne 6656
mp 5906 6651 6657
intro 6658
mp 5970 6659 5693
mp 6063 5693 6660
intro 6661
gen 6662
mp 5972 5693 6663
intro 6664
dne 6665
mp 6062 5693 6666
intro 6667
gen 6668
mp 5975 6061 6669
intro 6670
dne 6671
intro 6672
spec 97 0 5693
mp 5891 6673 6674
intro 6675
intro 6676
intro 6677
gen 6678
gen 6679
gen 6680
mp 5886 5887 6681
= 582 581
imp 6683 89
all 6684
imp 6685 89
= 685 1717
imp 6687 89
all 6688
imp 6689 89
= 2538 1427
imp 6691 2586
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 2608
imp 489 6700
imp 6690 6701
all 6702
all 6703
all 6704
* 1068 5
s 6706
= 582 6707
imp 6708 89
all 6709
imp 6710 89
* 1 6707
+ 6712 132
= 17 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
imp 6720 89
imp 6705 6721
imp 6722 89
imp 6723 89
imp 2533 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
+ 993 5
= 6733 993
+ 1898 384
= 236 6735
imp 6736 89
all 6737
imp 6738 89
+ 1828 132
= 236 6740
imp 6739 6741
+ 6735 1
= 6743 51
imp 6744 89
all 6745
imp 6746 89
imp 6747 196
imp 6748 89
imp 6742 6749
imp 6750 89
imp 6751 2433
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 2440
imp 6757 89
imp 6758 89
imp 2356 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
= 1067 2491
imp 6768 89
all 6769
imp 6770 89
imp 6771 2496
imp 6771 89
imp 6773 2499
imp 6774 89
imp 6772 6775
imp 6776 89
imp 6777 89
imp 6767 6778
imp 6779 89
imp 6780 89
imp 6734 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 5965
imp 6790 89
imp 6791 89
imp 6732 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
= 1174 583
imp 6800 89
all 6801
imp 6802 89
= 685 1828
imp 6804 89
all 6805
imp 6806 89
= 2538 1717
imp 6808 2586
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 2608
imp 489 6817
imp 6807 6818
all 6819
all 6820
all 6821
s 4141
* 6823 5
s 6824
= 685 6825
imp 6826 89
all 6827
imp 6828 89
* 1 6825
+ 6830 117
= 17 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6829 6836
imp 6837 89
imp 6838 89
imp 6822 6839
imp 6840 89
imp 6841 89
imp 2533 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
= 685 1427
imp 6851 89
all 6852
imp 6853 89
= 2538 1390
imp 6855 2586
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 2608
imp 489 6864
imp 6854 6865
all 6866
all 6867
all 6868
imp 6869 2177
imp 6870 89
imp 6871 89
imp 2533 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
+ 1067 5
= 6881 1067
+ 4205 384
= 236 6883
imp 6884 89
all 6885
imp 6886 89
+ 1898 132
= 236 6888
imp 6887 6889
+ 6883 1
= 6891 51
imp 6892 89
all 6893
imp 6894 89
imp 6895 196
imp 6896 89
imp 6890 6897
imp 6898 89
imp 6899 2433
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 2440
imp 6905 89
imp 6906 89
imp 2356 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
= 1313 2491
imp 6916 89
all 6917
imp 6918 89
imp 6919 2496
imp 6919 89
imp 6921 2499
imp 6922 89
imp 6920 6923
imp 6924 89
imp 6925 89
imp 6915 6926
imp 6927 89
imp 6928 89
imp 6882 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 2713
imp 6938 89
imp 6939 89
imp 6880 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6850 6948
imp 6803 6949
= 25 849
imp 6951 89
all 6952
imp 6953 89
imp 2537 6701
all 6955
all 6956
all 6957
imp 6958 1014
imp 6959 89
imp 6960 89
imp 2533 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
= 2538 4197
imp 6970 2586
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 2608
imp 489 6979
imp 2629 6980
all 6981
all 6982
all 6983
imp 6984 2345
imp 6985 89
imp 6986 89
imp 2533 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
= 495 1313
imp 6996 2703
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 2713
imp 7005 89
imp 7006 89
imp 6995 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 6969 7015
imp 6954 7016
all 7017
spec 2728 303 5693
spec 7018 303 7019
spec 6950 5 7020
mp 6686 7021 5693
mp 5762 7022 5693
= 685 1390
imp 7024 89
all 7025
imp 7026 89
imp 6970 2763
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 2608
imp 489 7036
imp 7027 7037
all 7038
all 7039
all 7040
imp 7041 1844
imp 7042 89
imp 7043 89
imp 2533 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
+ 1313 5
= 7053 1313
s 1390
+ 7055 384
= 236 7056
imp 7057 89
all 7058
imp 7059 89
+ 4205 132
= 236 7061
imp 7060 7062
+ 7056 1
= 7064 51
imp 7065 89
all 7066
imp 7067 89
imp 7068 196
imp 7069 89
imp 7063 7070
imp 7071 89
imp 7072 2433
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 2440
imp 7078 89
imp 7079 89
imp 2356 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
= 1752 2491
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7093 2496
imp 7093 89
imp 7095 2499
imp 7096 89
imp 7094 7097
imp 7098 89
imp 7099 89
imp 7088 7100
imp 7101 89
imp 7102 89
imp 7054 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 6098
imp 7112 89
imp 7113 89
imp 7052 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
= 685 1898
imp 7122 89
all 7123
imp 7124 89
imp 6691 2763
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 2608
imp 489 7134
imp 7125 7135
all 7136
all 7137
all 7138
s 1068
* 7140 5
s 7141
= 1174 7142
imp 7143 89
all 7144
imp 7145 89
* 1 7142
+ 7147 384
= 17 7148
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7146 7153
imp 7154 89
imp 7155 89
imp 7139 7156
imp 7157 89
imp 7158 89
imp 2533 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
= 4039 849
imp 7168 89
all 7169
imp 7170 89
= 1367 993
imp 7172 89
all 7173
imp 7174 89
= 685 4205
imp 7176 89
all 7177
imp 7178 89
imp 6855 2763
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 2608
imp 489 7188
imp 7179 7189
all 7190
all 7191
all 7192
s 2161
* 7194 5
s 7195
= 685 7196
imp 7197 89
all 7198
imp 7199 89
* 1 7196
+ 7201 117
= 17 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 7200 7207
imp 7208 89
imp 7209 89
imp 7193 7210
imp 7211 89
imp 7212 89
imp 2533 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
= 685 4197
imp 7222 89
all 7223
imp 7224 89
s 1381
= 2538 7226
imp 7227 2763
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 2608
imp 489 7236
imp 7225 7237
all 7238
all 7239
all 7240
= 582 1900
imp 7242 89
all 7243
imp 7244 89
+ 1905 132
= 17 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7245 7251
imp 7252 89
imp 7253 89
imp 7241 7254
imp 7255 89
imp 7256 89
imp 2533 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
+ 1752 5
= 7266 1752
s 4197
+ 7268 384
= 236 7269
imp 7270 89
all 7271
imp 7272 89
+ 7055 132
= 236 7274
imp 7273 7275
+ 7269 1
= 7277 51
imp 7278 89
all 7279
imp 7280 89
imp 7281 196
imp 7282 89
imp 7276 7283
imp 7284 89
imp 7285 2433
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 2440
imp 7291 89
imp 7292 89
imp 2356 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
= 1717 2491
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7306 2496
imp 7306 89
imp 7308 2499
imp 7309 89
imp 7307 7310
imp 7311 89
imp 7312 89
imp 7301 7313
imp 7314 89
imp 7315 89
imp 7267 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 2713
imp 7325 89
imp 7326 89
imp 7265 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7221 7335
imp 7175 7336
= 25 1067
imp 7338 89
all 7339
imp 7340 89
imp 2537 7037
all 7342
all 7343
all 7344
imp 7345 1014
imp 7346 89
imp 7347 89
imp 2533 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
v n16
s 7357
= 2538 7358
imp 7359 2763
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 2608
imp 489 7368
imp 2629 7369
all 7370
all 7371
all 7372
imp 7373 2345
imp 7374 89
imp 7375 89
imp 2533 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
= 495 1717
imp 7385 2823
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 2713
imp 7394 89
imp 7395 89
imp 7384 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7356 7404
imp 7341 7405
all 7406
spec 2846 583 5693
spec 7407 583 7408
spec 7337 17 7409
mp 7171 7410 5693
mp 7167 7411 5693
= 911 1418
imp 7413 89
all 7414
imp 7415 89
imp 7416 951
all 7417
all 7418
all 7419
= 685 1719
imp 7421 89
all 7422
imp 7423 89
+ 1724 117
= 17 7425
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 7424 7430
imp 7431 89
imp 7432 89
imp 7420 7433
imp 7434 89
imp 7435 89
imp 909 7436
imp 7437 89
imp 7438 89
imp 753 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
all 7448
spec 1150 539 5693
= 532 6206
= 685 7226
imp 7452 89
all 7453
imp 7454 89
= 2538 7357
imp 7456 2586
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 2608
imp 489 7465
imp 7455 7466
all 7467
all 7468
all 7469
= 685 4207
imp 7471 89
all 7472
imp 7473 89
+ 4212 117
= 17 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7474 7480
imp 7481 89
imp 7482 89
imp 7470 7483
imp 7484 89
imp 7485 89
imp 2533 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
= 6526 1313
imp 7497 89
all 7498
imp 7499 89
= 8 1752
imp 7501 89
all 7502
imp 7503 89
v n17
= 2538 7505
imp 7506 2586
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 2608
imp 489 7515
imp 3578 7516
all 7517
all 7518
all 7519
imp 7520 837
imp 7521 89
imp 7522 89
imp 2533 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7504 7534
spec 3598 710 5693
spec 7535 1067 7536
spec 97 1067 5693
mp 7500 7537 7538
+ 710 532
= 539 7540
= 685 7358
imp 7542 89
all 7543
imp 7544 89
imp 7506 2763
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 2608
imp 489 7554
imp 7545 7555
all 7556
all 7557
all 7558
* 7055 5
s 7560
= 685 7561
imp 7562 89
all 7563
imp 7564 89
* 1 7561
+ 7566 117
= 17 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
imp 7574 89
imp 7559 7575
imp 7576 89
imp 7577 89
imp 2533 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
+ 1752 1
= 7589 1752
imp 7590 89
all 7591
imp 7592 89
= 8 1717
imp 7594 89
all 7595
imp 7596 89
v n18
= 2538 7598
imp 7599 2763
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 2608
imp 489 7608
imp 3578 7609
all 7610
all 7611
all 7612
imp 7613 837
imp 7614 89
imp 7615 89
imp 2533 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7597 7627
spec 3722 799 5693
spec 7628 1313 7629
spec 97 1313 5693
mp 7593 7630 7631
+ 799 539
= 710 7633
= 1305 2491
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
+ 1166 710
= 1 7640
= 1 799
refl 710
law 7643
subst 7642 710 2357 5693 7644
+ 1166 1
= 3084 7646
= 1 710
refl 539
law 7649
subst 7648 539 1164 5693 7650
+ 1 532
+ 1166 1926
= 7652 7653
s 7505
= 2538 7655
imp 7656 2586
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 2608
imp 489 7665
imp 7545 7666
all 7667
all 7668
all 7669
= 6526 7561
imp 7671 89
all 7672
imp 7673 89
+ 7566 799
= 17 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 7674 7680
imp 7681 89
imp 7682 89
imp 7670 7683
imp 7684 89
imp 7685 89
imp 2533 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7545 7516
all 7695
all 7696
all 7697
= 582 7561
imp 7699 89
all 7700
imp 7701 89
+ 7566 132
= 17 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7702 7708
imp 7709 89
imp 7710 89
imp 7698 7711
imp 7712 89
imp 7713 89
imp 2533 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
= 685 7655
imp 7723 89
all 7724
imp 7725 89
imp 7599 2586
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 2608
imp 489 7735
imp 7726 7736
all 7737
all 7738
all 7739
* 7268 5
s 7741
= 1174 7742
imp 7743 89
all 7744
imp 7745 89
* 1 7742
+ 7747 384
= 17 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 7746 7753
imp 7754 89
imp 7755 89
imp 7740 7756
imp 7757 89
imp 7758 89
imp 2533 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
s 7598
= 2538 7768
imp 7769 2586
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 2608
imp 489 7778
imp 7726 7779
all 7780
all 7781
all 7782
= 685 7742
imp 7784 89
all 7785
imp 7786 89
+ 7747 117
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
imp 2533 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
* 1717 17
= 1 7808
imp 7807 7809
imp 7767 7810
= 685 7768
imp 7812 89
all 7813
imp 7814 89
v n19
= 2538 7816
imp 7817 2586
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 2608
imp 489 7826
imp 7815 7827
all 7828
all 7829
all 7830
s 7226
* 7832 5
s 7833
= 582 7834
imp 7835 89
all 7836
imp 7837 89
* 1 7834
+ 7839 132
= 17 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7838 7845
imp 7846 89
imp 7847 89
imp 7831 7848
imp 7849 89
imp 7850 89
imp 2533 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
s 7816
= 2538 7860
imp 7861 2586
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 2608
imp 489 7870
imp 7815 7871
all 7872
all 7873
all 7874
= 685 7834
imp 7876 89
all 7877
imp 7878 89
+ 7839 117
= 17 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7879 7885
imp 7886 89
imp 7887 89
imp 7875 7888
imp 7889 89
imp 7890 89
imp 2533 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
= 1 1428
imp 7899 7900
imp 7859 7901
all 7902
+ 1717 1
= 7904 1717
imp 7905 89
all 7906
imp 7907 89
= 8 1427
imp 7909 89
all 7910
imp 7911 89
v n20
= 2538 7913
imp 7914 2586
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 2608
imp 489 7923
imp 3501 7924
all 7925
all 7926
all 7927
imp 7928 1667
imp 7929 89
imp 7930 89
imp 2533 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
s 7913
= 2538 7940
imp 7941 2586
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 2608
imp 489 7950
imp 3501 7951
all 7952
all 7953
all 7954
imp 7955 1052
imp 7956 89
imp 7957 89
imp 2533 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
= 1 1391
imp 7966 7967
imp 7939 7968
all 7969
all 7970
imp 7912 7971
spec 4329 1166 5693
spec 7972 1752 7973
spec 97 1752 5693
mp 7908 7974 7975
spec 7903 5 7976
spec 7811 532 7977
mp 7722 7978 5693
mp 7694 7979 5693
subst 6525 532 1753 7980 6557
+ 7808 532
+ 1 132
+ 1166 7983
= 7982 7984
* 1752 1
imp 7656 2763
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 2608
imp 489 7995
imp 7545 7996
all 7997
all 7998
all 7999
= 1367 7561
imp 8001 89
all 8002
imp 8003 89
+ 7566 539
= 17 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8004 8010
imp 8011 89
imp 8012 89
imp 8000 8013
imp 8014 89
imp 8015 89
imp 2533 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 7726 7609
all 8025
all 8026
all 8027
= 582 7742
imp 8029 89
all 8030
imp 8031 89
+ 7747 132
= 17 8033
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 8032 8038
imp 8039 89
imp 8040 89
imp 8028 8041
imp 8042 89
imp 8043 89
imp 2533 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 7769 2763
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 2608
imp 489 8061
imp 7726 8062
all 8063
all 8064
all 8065
imp 8066 7796
imp 8067 89
imp 8068 89
imp 2533 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
= 1 1718
imp 8077 8078
imp 8052 8079
imp 7817 2763
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8088 2608
imp 489 8089
imp 7815 8090
all 8091
all 8092
all 8093
imp 8094 7848
imp 8095 89
imp 8096 89
imp 2533 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 7861 2763
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 2608
imp 489 8114
imp 7815 8115
all 8116
all 8117
all 8118
imp 8119 7888
imp 8120 89
imp 8121 89
imp 2533 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 7900
imp 8105 8131
all 8132
imp 7914 2763
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 2608
imp 489 8142
imp 3501 8143
all 8144
all 8145
all 8146
imp 8147 1667
imp 8148 89
imp 8149 89
imp 2533 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 7941 2763
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 2608
imp 489 8167
imp 3501 8168
all 8169
all 8170
all 8171
imp 8172 1052
imp 8173 89
imp 8174 89
imp 2533 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 7967
imp 8158 8184
all 8185
all 8186
imp 7912 8187
spec 4375 1166 5693
spec 8188 1752 8189
mp 7908 8190 7975
spec 8133 1 8191
spec 8080 132 8192
mp 7586 8193 5693
mp 8024 8194 5693
subst 6213 132 7986 8195 6215
+ 7808 1
+ 1718 132
+ 1166 8198
= 8197 8199
= 384 51
imp 7305 8201
imp 7306 6244
imp 8203 89
imp 8202 8204
+ 1427 5
= 8206 1427
s 7358
+ 8208 384
= 236 8209
imp 8210 89
all 8211
imp 8212 89
+ 7832 132
= 236 8214
imp 8213 8215
+ 8209 1
= 8217 51
imp 8218 89
all 8219
imp 8220 89
imp 8221 196
imp 8222 89
imp 8216 8223
imp 8224 89
imp 8225 2433
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 2440
imp 8231 89
imp 8232 89
imp 2356 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
= 1390 2491
imp 8242 89
all 8243
imp 8244 89
= 539 1
imp 8245 8246
imp 8245 89
= 539 0
imp 8248 8249
imp 8250 89
imp 8247 8251
imp 8252 89
imp 8253 89
imp 8241 8254
imp 8255 89
imp 8256 89
imp 8207 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
+ 1390 5
= 8266 1390
s 7655
+ 8268 384
= 236 8269
imp 8270 89
all 8271
imp 8272 89
+ 8208 132
= 236 8274
imp 8273 8275
+ 8269 1
= 8277 51
imp 8278 89
all 8279
imp 8280 89
imp 8281 196
imp 8282 89
imp 8276 8283
imp 8284 89
imp 8285 2433
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 8290 2440
imp 8291 89
imp 8292 89
imp 2356 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
= 4197 2491
imp 8302 89
all 8303
imp 8304 89
imp 8305 2496
imp 8305 89
imp 8307 2499
imp 8308 89
imp 8306 8309
imp 8310 89
imp 8311 89
imp 8301 8312
imp 8313 89
imp 8314 89
imp 8267 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
= 1427 2491
imp 8324 89
all 8325
imp 8326 89
imp 8327 1612
imp 8327 89
imp 8329 196
imp 8330 89
imp 8328 8331
imp 8332 89
imp 8323 8333
spec 3380 1752 5693
spec 8334 384 8335
mp 8265 8336 5693
mp 8202 5693 5693
intro 8338
intro 8339
mp 8205 8337 8340
intro 8341
dne 8342
imp 7305 7639
imp 7639 7305
imp 8345 89
imp 8344 8346
= 1426 2491
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 4408 8352
imp 8352 4408
imp 8354 89
imp 8353 8355
imp 8356 89
= 3810 1
+ 51 1166
= 1 1717
= 1717 1
+ 1305 1
+ 1 1305
= 8362 8363
spec 15 1166 5693
spec 8364 51 8365
= 1 3810
+ 1166 0
s 8368
+ 1305 0
s 8370
= 8371 198
add0 1166
law 8373
refl 8369
law 8375
subst 8372 8368 1166 8374 8376
addS 1166 0
law 8378
subst 8358 8369 1752 8377 8379
refl 3781
law 8381
subst 8367 3781 1752 8380 8382
subst 8361 3781 8359 8366 8383
refl 1752
law 8385
subst 8360 1752 8359 8384 8386
subst 8358 8359 1752 8387 8366
spec 4950 1166 5693
subst 8357 3781 1752 8388 8389
mp 8345 5693 5693
intro 8391
intro 8392
mp 8347 8390 8393
intro 8394
dne 8395
mp 7639 8396 5693
mp 7305 8343 8397
subst 6208 384 51 8398 6210
+ 7808 51
+ 1718 1
+ 1166 8401
= 8400 8402
= 117 51
imp 7306 8404
imp 7308 3467
imp 8406 89
imp 8405 8407
= 384 1
imp 8248 8409
imp 8248 89
imp 8411 6244
imp 8412 89
imp 8410 8413
imp 8414 89
imp 8415 89
imp 8241 8416
imp 8417 89
imp 8418 89
imp 8207 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8307 2496
imp 8307 89
imp 8429 2499
imp 8430 89
imp 8428 8431
imp 8432 89
imp 8433 89
imp 8301 8434
imp 8435 89
imp 8436 89
imp 8267 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8329 1612
imp 8329 89
imp 8447 196
imp 8448 89
imp 8446 8449
imp 8450 89
imp 8445 8451
spec 3397 1752 5693
spec 8452 117 8453
mp 8427 8454 5693
mp 8406 5693 5693
intro 8456
intro 8457
mp 8408 8455 8458
intro 8459
dne 8460
mp 7305 5693 8397
intro 8462
mp 7308 8461 8463
subst 6220 117 0 8464 6378
* 1717 1
+ 8466 51
+ 1718 0
+ 1166 8468
= 8467 8469
= 911 7357
imp 8471 89
all 8472
imp 8473 89
imp 8474 951
all 8475
all 8476
all 8477
imp 8478 1406
imp 8479 89
imp 8480 89
imp 909 8481
imp 8482 89
imp 8483 89
imp 753 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
= 911 7505
imp 8493 89
all 8494
imp 8495 89
imp 8496 951
all 8497
all 8498
all 8499
* 4197 5
s 8501
= 4039 8502
imp 8503 89
all 8504
imp 8505 89
* 1 8502
+ 8507 532
= 17 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8506 8513
imp 8514 89
imp 8515 89
imp 8500 8516
imp 8517 89
imp 8518 89
imp 909 8519
imp 8520 89
imp 8521 89
imp 753 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8028 7796
imp 8531 89
imp 8532 89
imp 2533 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
= 17 118
imp 8541 8542
imp 7767 8543
imp 8530 8544
= 911 7598
imp 8546 89
all 8547
imp 8548 89
imp 8549 951
all 8550
all 8551
all 8552
* 7226 5
s 8554
= 1367 8555
imp 8556 89
all 8557
imp 8558 89
* 1 8555
+ 8560 539
= 17 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8559 8566
imp 8567 89
imp 8568 89
imp 8553 8569
imp 8570 89
imp 8571 89
imp 909 8572
imp 8573 89
imp 8574 89
imp 753 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8094 7888
imp 8584 89
imp 8585 89
imp 2533 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
= 5 133
imp 8594 8595
imp 7859 8596
imp 8583 8597
all 8598
= 911 7816
imp 8600 89
all 8601
imp 8602 89
imp 8603 951
all 8604
all 8605
all 8606
* 7358 5
s 8608
= 1174 8609
imp 8610 89
all 8611
imp 8612 89
* 1 8609
+ 8614 384
= 17 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8613 8620
imp 8621 89
imp 8622 89
imp 8607 8623
imp 8624 89
imp 8625 89
imp 909 8626
imp 8627 89
imp 8628 89
imp 753 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
= 685 7860
imp 8638 89
all 8639
imp 8640 89
imp 8641 7924
all 8642
all 8643
all 8644
* 8208 5
s 8646
= 582 8647
imp 8648 89
all 8649
imp 8650 89
* 1 8647
+ 8652 132
= 17 8653
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
imp 8651 8658
imp 8659 89
imp 8660 89
imp 8645 8661
imp 8662 89
imp 8663 89
imp 2533 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8641 8143
all 8673
all 8674
all 8675
= 685 8647
imp 8677 89
all 8678
imp 8679 89
+ 8652 117
= 17 8681
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 8680 8686
imp 8687 89
imp 8688 89
imp 8676 8689
imp 8690 89
imp 8691 89
imp 2533 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 5679
imp 8672 8701
imp 8637 8702
all 8703
all 8704
spec 8705 17 5693
spec 8599 5 8706
spec 8545 1 8707
mp 8492 8708 5693
mp 7722 8709 5693
mp 7586 8710 5693
subst 4574 5 25 8711 6445
* 1717 140
+ 8713 51
+ 1 8468
= 8714 8715
* 1752 17
s 8717
= 1 1166
= 911 7358
imp 8720 89
all 8721
imp 8722 89
imp 8723 951
all 8724
all 8725
all 8726
+ 1427 1
= 8728 7561
imp 8729 89
all 8730
imp 8731 89
+ 7566 1426
= 17 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 8732 8738
imp 8739 89
imp 8740 89
imp 8727 8741
imp 8742 89
imp 8743 89
imp 909 8744
imp 8745 89
imp 8746 89
imp 753 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
= 911 7655
imp 8756 89
all 8757
imp 8758 89
imp 8759 951
all 8760
all 8761
all 8762
imp 8763 7796
imp 8764 89
imp 8765 89
imp 909 8766
imp 8767 89
imp 8768 89
imp 753 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
* 1717 117
s 8778
= 1 8779
imp 8777 8780
imp 8530 8781
imp 8352 8782
= 1389 2491
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
= 582 8555
imp 8789 89
all 8790
imp 8791 89
+ 8560 132
= 17 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8792 8798
imp 8799 89
imp 8800 89
imp 8553 8801
imp 8802 89
imp 8803 89
imp 909 8804
imp 8805 89
imp 8806 89
imp 753 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
= 911 7768
imp 8816 89
all 8817
imp 8818 89
imp 8819 951
all 8820
all 8821
all 8822
imp 8823 7888
imp 8824 89
imp 8825 89
imp 909 8826
imp 8827 89
imp 8828 89
imp 753 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
= 1 1429
imp 8837 8838
imp 8815 8839
imp 8788 8840
all 8841
spec 5636 1166 5693
spec 8842 17 8843
spec 8783 799 8844
mp 7639 8845 5693
mp 8492 8846 5693
mp 8755 8847 5693
refl 799
law 8849
subst 8719 799 8718 8848 8850
= 8714 1
* 1 1166
* 17 1166
+ 17 8854
+ 8853 8855
+ 1 8856
+ 51 8857
+ 7986 0
+ 8718 8859
+ 8779 8468
= 1 8861
= 8861 1
+ 51 8855
+ 1 8853
+ 8864 8865
* 117 1305
+ 117 8867
+ 51 8868
* 5 1305
+ 5 8870
+ 8869 8871
= 8872 1
+ 8855 8865
+ 51 8874
+ 8868 8871
+ 51 8876
= 8877 236
= 8876 1
+ 8853 8854
+ 1 8880
+ 17 8881
+ 8870 8867
+ 5 8883
+ 117 8884
= 8885 1
+ 17 8880
+ 1 8887
+ 117 8883
+ 5 8889
= 8890 8
+ 8870 1
+ 117 8892
+ 8870 118
= 8893 8894
+ 132 8
+ 5 133
= 8896 8897
all 8898
spec 34 17 5693
spec 8899 8853 8900
spec 8895 8854 8901
refl 8888
law 8903
subst 8891 8887 8856 8902 8904
+ 117 8
+ 5 118
= 8906 8907
spec 8899 1 8900
spec 8908 8880 8909
subst 8886 8888 8857 8905 8910
+ 8854 8865
+ 17 8912
+ 8867 8871
+ 117 8914
= 8915 118
= 8914 1
+ 8854 8853
+ 1 8918
+ 8867 8870
+ 5 8920
= 8921 8
+ 8867 1
+ 1 8867
= 8923 8924
spec 15 8854 5693
spec 8925 8853 8926
refl 8919
law 8928
subst 8922 8918 8880 8927 8929
+ 8867 8
+ 5 8923
= 8931 8932
* 132 1426
+ 8934 8
+ 8934 1
+ 5 8936
= 8935 8937
all 8938
spec 34 8854 5693
spec 8939 1 8940
spec 8933 8853 8941
subst 8917 8919 8881 8930 8942
refl 8913
law 8944
subst 8916 8912 8881 8943 8945
+ 8868 1
+ 117 8923
= 8947 8948
+ 2538 1
= 8950 8896
all 8951
spec 23 17 5693
spec 8952 8854 8953
spec 8949 8865 8954
subst 8879 8913 8882 8946 8955
subst 8879 8882 8857 8911 8956
refl 8875
law 8958
subst 8878 8874 8857 8957 8959
+ 8869 1
+ 51 8947
= 8961 8962
+ 51 5
+ 8964 1
+ 51 8
= 8965 8966
all 8967
spec 23 51 5693
spec 8968 8855 8969
spec 8963 8865 8970
subst 8873 8875 8858 8960 8971
+ 8864 8859
+ 8869 8468
= 8974 8961
= 8468 1
+ 8865 0
add0 8865
law 8978
+ 1 0
= 8468 8980
= 1718 1
* 8359 1
+ 51 1305
* 8984 5
= 8985 1
* 1166 1
+ 55 8987
* 1305 5
+ 739 8989
= 8990 1
+ 1 8987
+ 5 8989
= 8993 8
* 1305 1
* 1 1305
= 8995 8996
spec 66 1166 5693
spec 8997 1 8998
refl 8992
law 9000
subst 8994 8987 8853 8999 9001
+ 1 8989
= 8990 9003
spec 56 1 5693
refl 8988
law 9006
subst 9004 55 1 9005 9007
subst 8991 8992 8865 9002 9008
* 8984 1
+ 55 8995
= 9010 9011
* 8964 1
+ 55 59
= 9013 9014
all 9015
spec 80 51 5693
spec 9016 1166 9017
spec 9012 1 9018
subst 8986 8988 8865 9009 9019
= 1718 64
refl 7986
law 9022
subst 9021 1752 8359 8384 9023
subst 8982 8983 8865 9020 9024
refl 8859
law 9026
subst 8981 7986 8865 9025 9027
subst 8976 8977 8865 8979 9028
refl 8973
law 9030
subst 8975 8859 8865 9029 9031
= 8861 8715
= 8779 1
+ 8855 51
+ 8868 51
= 9036 1
+ 51 8854
+ 17 9038
+ 117 236
+ 51 118
= 9040 9041
spec 8899 51 8900
spec 9042 8854 9043
+ 8854 51
+ 17 9045
+ 8867 51
+ 117 9047
= 9048 118
spec 8925 51 8926
refl 9046
law 9051
subst 9049 9045 9038 9050 9052
spec 8949 51 8954
subst 9037 9046 9039 9053 9054
subst 9037 9039 8864 9044 9055
s 8855
= 1 9036
+ 8855 0
s 9059
+ 8868 0
s 9061
= 9062 198
add0 8855
law 9064
refl 9060
law 9066
subst 9063 9059 8855 9065 9067
addS 8855 0
law 9069
subst 9037 9060 9057 9068 9070
refl 9035
law 9072
subst 9058 9035 9057 9071 9073
= 8779 198
= 8778 1
* 8359 17
* 8984 117
= 9078 1
* 1166 17
+ 6245 9080
* 1305 117
+ 6275 9082
= 9083 1
+ 17 9080
+ 117 9082
= 9086 118
spec 8997 17 8998
refl 9085
law 9089
subst 9087 9080 8854 9088 9090
+ 1 9082
= 9083 9092
spec 56 17 5693
refl 9081
law 9095
subst 9093 6245 17 9094 9096
subst 9084 9085 8855 9091 9097
spec 9012 17 9018
subst 9079 9081 8855 9098 9099
* 1 117
= 8778 9101
refl 8717
law 9103
subst 9102 1752 8359 8384 9104
subst 9076 9077 8855 9100 9105
refl 8718
law 9107
subst 9075 8717 8855 9106 9108
subst 9034 9057 9035 9074 9109
subst 9034 9035 8864 9056 9110
refl 8860
law 9112
subst 9033 8718 8864 9111 9113
subst 8863 8973 8866 9032 9114
subst 8863 8866 8858 8972 9115
subst 8862 8860 8858 9116 9113
+ 8857 51
+ 8870 8868
+ 5 9119
+ 9120 51
= 9121 1
+ 51 8856
+ 1 9123
+ 5 236
= 9125 8966
spec 34 1 5693
spec 33 51 9127
spec 9126 8856 9128
+ 8856 51
+ 1 9130
+ 9119 51
+ 5 9132
= 9133 8
= 9132 1
+ 8853 8864
+ 8870 236
+ 51 8892
= 9137 9138
* 17 1426
+ 9140 8
+ 9140 1
+ 5 9142
= 9141 9143
all 9144
spec 34 8853 5693
spec 9145 51 9146
spec 9139 8855 9147
+ 8853 9035
+ 8870 9036
= 9150 8892
refl 9149
law 9152
subst 9151 9035 8864 9056 9153
+ 9119 1
+ 8870 8947
= 9155 9156
+ 9140 5
+ 9158 1
= 9159 9141
all 9160
spec 23 8853 5693
spec 9161 8855 9162
spec 9157 51 9163
subst 9135 9149 9136 9154 9164
subst 9135 9136 9123 9148 9165
refl 9131
law 9167
subst 9134 9130 9123 9166 9168
+ 9120 1
+ 5 9155
= 9170 9171
spec 23 1 5693
spec 22 8856 9173
spec 9172 51 9174
subst 9122 9131 9124 9169 9175
subst 9122 9124 8858 9129 9176
+ 1 51
= 8714 9178
* 1752 25
= 8713 1
* 8359 42
* 8984 4675
= 9183 1
+ 42 8880
+ 4675 8883
= 9186 1
+ 4675 1
= 9188 8907
spec 22 17 9173
spec 9189 8880 9190
subst 9187 8888 8857 8905 9191
* 51 42
* 1166 42
+ 9193 9194
* 51 4675
* 1305 4675
+ 9196 9197
= 9198 1
+ 42 9194
+ 4675 9197
= 9201 9188
= 9197 1
+ 8987 9080
+ 8989 9082
= 9205 1
+ 8853 9080
+ 8870 9082
= 9208 8892
refl 9207
law 9210
subst 9209 9080 8854 9088 9211
= 9205 9092
refl 9204
law 9214
subst 9213 8987 8853 8999 9215
subst 9206 9207 8880 9212 9216
* 1305 8
+ 8989 8995
= 9218 9219
* 1426 8
* 1426 5
* 1426 1
+ 9222 9223
= 9221 9224
all 9225
spec 74 1166 5693
spec 9226 1 9227
spec 9220 17 9228
subst 9203 9204 8880 9217 9229
refl 9200
law 9231
subst 9202 9194 8880 9230 9232
+ 1 9197
= 9198 9234
= 9196 1
+ 55 6245
+ 739 6275
= 9238 1
+ 1 6245
+ 5 6275
= 9241 8
refl 9240
law 9243
subst 9242 6245 17 9094 9244
+ 1 6275
= 9238 9246
refl 9237
law 9248
subst 9247 55 1 9005 9249
subst 9239 9240 42 9245 9250
* 51 8
+ 739 55
= 9252 9253
all 9254
spec 74 51 5693
spec 9255 1 9256
spec 9254 17 9257
subst 9236 9237 42 9251 9258
refl 9195
law 9260
subst 9235 9193 42 9259 9261
subst 9199 9200 9185 9233 9262
spec 9012 42 9018
subst 9184 9195 9185 9263 9264
subst 9184 9185 8857 9192 9265
* 8359 25
* 8984 140
= 9268 9010
= 118 6217
spec 15 17 5693
spec 9270 1 9271
refl 9267
law 9273
subst 9269 25 42 9272 9274
* 1 140
= 8713 9276
refl 9180
law 9278
subst 9277 1752 8359 8384 9279
subst 9181 9267 9182 9275 9280
subst 9181 9182 8857 9266 9281
+ 9180 51
refl 9283
law 9284
subst 9179 9180 8857 9282 9285
subst 8852 9118 8858 9177 9286
subst 8852 8858 8860 9117 9287
subst 8716 8718 799 8851 9288
subst 8470 25 5 8712 9289
subst 8403 0 117 8465 9290
subst 8200 51 384 8399 9291
subst 7985 7986 132 8196 9292
subst 7654 1753 532 7981 9293
subst 7647 1164 539 7651 9294
subst 7641 2357 710 7645 9295
mp 7634 5693 9296
intro 9297
mp 8203 5693 5693
intro 9299
intro 9300
mp 8205 8337 9301
intro 9302
dne 9303
mp 8344 5693 5693
intro 9305
intro 9306
mp 8347 8390 9307
intro 9308
dne 9309
mp 7305 9310 5693
mp 7638 9311 5693
intro 9312
mp 7306 9304 9313
subst 6208 384 0 9314 6210
+ 7808 0
= 9316 8402
mp 8405 5693 5693
intro 9318
intro 9319
mp 8408 8455 9320
intro 9321
dne 9322
mp 7306 9323 9313
subst 6220 117 51 9324 6378
+ 8466 0
+ 1718 51
+ 1166 9327
= 9326 9328
+ 8713 0
= 9330 1
+ 8717 7986
+ 7986 51
+ 799 9333
+ 1 1718
= 9335 9328
= 1 8778
= 8778 198
imp 8777 9338
imp 8530 9339
imp 8351 9340
= 1428 198
imp 8837 9342
imp 8815 9343
imp 8787 9344
all 9345
spec 5643 1166 5693
spec 9346 17 9347
spec 9341 799 9348
mp 7638 9349 5693
mp 8492 9350 5693
mp 8755 9351 5693
subst 9337 8717 1313 9352 9104
+ 1752 1718
= 9354 1
+ 8853 799
+ 1 9356
+ 51 9357
= 1 9328
= 9328 1
+ 51 8865
+ 799 9361
+ 51 8871
+ 1166 9363
= 9364 1
+ 799 8865
+ 51 9366
+ 1166 8871
+ 51 9368
= 9369 236
= 9368 1
+ 799 8853
+ 1 9372
+ 1166 8870
+ 5 9374
= 9375 8
+ 1 1166
= 7646 9377
spec 15 799 5693
spec 9378 8853 9379
refl 9373
law 9381
subst 9376 9372 9356 9380 9382
+ 1166 8
+ 5 7646
= 9384 9385
+ 1305 8
+ 5 8362
= 9387 9388
all 9389
spec 34 799 5693
spec 9390 1 9391
spec 9386 8853 9392
subst 9371 9373 9357 9383 9393
refl 9367
law 9395
subst 9370 9366 9357 9394 9396
+ 1166 236
+ 51 7646
= 9398 9399
spec 9390 51 9391
spec 9400 8865 9401
subst 9365 9367 9358 9397 9402
= 9328 7646
= 9327 1
+ 8865 51
+ 8871 51
= 9407 1
+ 51 8853
+ 1 9409
spec 9126 8853 9128
+ 8853 51
+ 1 9412
+ 8870 51
+ 5 9414
= 9415 8
+ 1 8870
= 8892 9417
spec 15 8853 5693
spec 9418 51 9419
refl 9413
law 9421
subst 9416 9412 9409 9420 9422
+ 8871 1
+ 5 8892
= 9424 9425
spec 22 8853 9173
spec 9426 51 9427
subst 9408 9413 9410 9423 9428
subst 9408 9410 9361 9411 9429
= 9327 9178
refl 9333
law 9432
subst 9431 7986 8865 9025 9433
subst 9405 9406 9361 9430 9434
refl 9334
law 9436
subst 9404 9333 9361 9435 9437
subst 9360 9362 9358 9403 9438
subst 9359 9334 9358 9439 9437
+ 51 799
+ 9441 8865
+ 8359 8871
= 9443 1
+ 8359 1
= 9445 9399
spec 8968 799 8969
spec 9446 8865 9447
subst 9444 9367 9358 9397 9448
+ 9441 7986
+ 8359 1718
= 9451 9445
refl 9450
law 9453
subst 9452 7986 8865 9025 9454
= 9354 9335
= 1752 1
spec 9378 51 9379
= 1 3781
= 3781 1
+ 799 0
s 9461
= 8369 198
add0 799
law 9464
refl 9462
law 9466
subst 9463 9461 799 9465 9467
addS 799 0
law 9469
subst 9460 9462 1313 9468 9470
refl 3818
law 9472
subst 9459 3818 1313 9471 9473
subst 9457 3818 9441 9458 9474
+ 1313 7986
refl 9476
law 9477
subst 9456 1313 9441 9475 9478
subst 9355 9450 9442 9455 9479
subst 9355 9442 9358 9449 9480
subst 9355 9358 9334 9440 9481
subst 9336 1313 8717 9353 9482
+ 8778 1718
= 1 9484
= 9484 1
+ 8855 7986
+ 8868 1718
= 9488 8947
refl 9487
law 9490
subst 9489 7986 8865 9025 9491
= 9484 9335
refl 9332
law 9494
subst 9493 8717 8855 9106 9495
subst 9486 9487 8874 9492 9496
subst 9486 8874 8857 8957 9497
subst 9485 9332 8857 9498 9495
+ 8857 0
add0 8857
law 9501
= 9330 8980
+ 9180 0
refl 9504
law 9505
subst 9503 9180 8857 9282 9506
subst 9331 9500 8857 9502 9507
subst 9331 8857 9332 9499 9508
subst 9331 9332 9334 9483 9509
subst 9329 25 5 8712 9510
subst 9317 51 117 9325 9511
subst 8200 0 384 9315 9512
subst 7985 7986 132 8196 9513
subst 7654 1753 532 7981 9514
subst 7647 1164 539 7651 9515
subst 7641 2357 710 7645 9516
mp 7634 5693 9517
intro 9518
mp 7639 9298 9519
intro 9520
dne 9521
mp 7634 5693 9522
intro 9523
gen 9524
mp 7588 7632 9525
intro 9526
dne 9527
mp 7541 5693 9528
intro 9529
gen 9530
mp 7496 7539 9531
intro 9532
dne 9533
mp 7451 5693 9534
intro 9535
gen 9536
mp 7449 7450 9537
intro 9538
dne 9539
intro 9540
mp 7112 5693 6584
intro 9542
dne 9543
mp 6097 9541 9544
intro 9545
mp 7111 5693 5693
intro 9547
intro 9548
mp 7112 5693 9549
intro 9550
dne 9551
mp 7111 9546 9552
intro 9553
mp 7113 5693 5693
intro 9555
intro 9556
mp 7115 5693 9557
intro 9558
dne 9559
mp 7113 9554 9560
intro 9561
mp 7052 5693 5693
intro 9563
intro 9564
mp 7115 5693 9565
intro 9566
dne 9567
mp 7052 9562 9568
intro 9569
mp 7116 9570 5693
mp 6205 5693 9571
intro 9572
gen 9573
mp 7118 5693 9574
intro 9575
dne 9576
mp 6203 5693 9577
intro 9578
gen 9579
mp 7121 7412 9580
intro 9581
dne 9582
intro 9583
mp 6790 5693 6630
intro 9585
dne 9586
mp 5964 9584 9587
intro 9588
mp 6789 5693 5693
intro 9590
intro 9591
mp 6790 5693 9592
intro 9593
dne 9594
mp 6789 9589 9595
intro 9596
mp 6791 5693 5693
intro 9598
intro 9599
mp 6793 5693 9600
intro 9601
dne 9602
mp 6791 9597 9603
intro 9604
mp 6732 5693 5693
intro 9606
intro 9607
mp 6793 5693 9608
intro 9609
dne 9610
mp 6732 9605 9611
intro 9612
mp 6794 9613 5693
mp 6063 5693 9614
intro 9615
gen 9616
mp 6796 5693 9617
intro 9618
dne 9619
mp 6062 5693 9620
intro 9621
gen 9622
mp 6799 7023 9623
intro 9624
dne 9625
intro 9626
spec 97 303 5693
mp 6686 9627 9628
intro 9629
intro 9630
intro 9631
gen 9632
gen 9633
gen 9634
intro 9635
gen 9636
mp 5785 6682 9637
mp 5686 5703 9638
intro 9639
* 303 17
= 9641 6
* 198 117
= 9643 173
= 1 895
= 895 1
+ 51 51
* 9647 1
* 9647 5
= 9649 1
+ 55 55
+ 739 739
= 9652 1
+ 1 55
+ 5 739
= 9655 8
refl 9654
law 9657
subst 9656 55 1 9005 9658
+ 1 739
= 9652 9660
refl 9651
law 9662
subst 9661 55 1 9005 9663
subst 9653 9654 2491 9659 9664
= 9648 9651
spec 9016 51 9017
spec 9666 1 9667
subst 9650 9651 2491 9665 9668
= 895 64
= 1 9647
= 9647 1
s 6563
= 9673 198
refl 9673
law 9675
subst 9674 6563 51 6565 9676
addS 51 0
law 9678
subst 9672 9673 737 9677 9679
refl 9647
law 9681
subst 9671 9647 737 9680 9682
refl 4388
law 9684
subst 9670 737 9647 9683 9685
subst 9646 9648 2491 9669 9686
subst 9645 4388 2491 9687 9685
subst 6394 2491 4388 9688 5693
subst 6220 117 4388 9689 6378
* 737 532
s 9691
= 911 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 951
all 9697
all 9698
all 9699
* 737 117
s 9701
s 9702
* 9703 5
s 9704
= 582 9705
imp 9706 89
all 9707
imp 9708 89
* 1 9705
+ 9710 132
= 17 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9709 9716
imp 9717 89
imp 9718 89
imp 9700 9719
imp 9720 89
imp 9721 89
imp 909 9722
imp 9723 89
imp 9724 89
imp 753 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
= 911 9691
imp 9734 89
all 9735
imp 9736 89
imp 9737 951
all 9738
all 9739
all 9740
* 9702 5
s 9742
= 1174 9743
imp 9744 89
all 9745
imp 9746 89
* 1 9743
+ 9748 384
= 17 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9747 9754
imp 9755 89
imp 9756 89
imp 9741 9757
imp 9758 89
imp 9759 89
imp 909 9760
imp 9761 89
imp 9762 89
imp 753 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
* 737 539
= 911 9772
imp 9773 89
all 9774
imp 9775 89
imp 9776 951
all 9777
all 9778
all 9779
* 737 132
s 9781
* 9782 5
s 9783
= 4039 9784
imp 9785 89
all 9786
imp 9787 89
* 1 9784
+ 9789 532
= 17 9790
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 9788 9795
imp 9796 89
imp 9797 89
imp 9780 9798
imp 9799 89
imp 9800 89
imp 909 9801
imp 9802 89
imp 9803 89
imp 753 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
s 9772
= 911 9813
imp 9814 89
all 9815
imp 9816 89
imp 9817 951
all 9818
all 9819
all 9820
s 9782
* 9822 5
s 9823
= 685 9824
imp 9825 89
all 9826
imp 9827 89
* 1 9824
+ 9829 117
= 17 9830
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 9828 9835
imp 9836 89
imp 9837 89
imp 9821 9838
imp 9839 89
imp 9840 89
imp 909 9841
imp 9842 89
imp 9843 89
imp 753 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
* 896 117
= 9853 198
imp 9852 9854
imp 9812 9855
spec 5624 1 5693
mp 5546 5693 5693
intro 9858
intro 9859
mp 5623 9857 9860
intro 9861
dne 9862
spec 5545 17 9863
spec 9856 5 9864
= 911 532
imp 9866 89
all 9867
imp 9868 89
imp 9869 951
all 9870
all 9871
all 9872
s 3746
= 4039 9874
imp 9875 89
all 9876
imp 9877 89
* 1 9874
+ 9879 532
= 17 9880
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 9878 9885
imp 9886 89
imp 9887 89
imp 9873 9888
imp 9889 89
imp 9890 89
imp 909 9891
imp 9892 89
imp 9893 89
imp 753 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
subst 9902 117 4388 9689 5693
mp 9771 9865 9903
= 911 849
imp 9905 89
all 9906
imp 9907 89
imp 9908 951
all 9909
all 9910
all 9911
* 910 5
s 9913
= 1174 9914
imp 9915 89
all 9916
imp 9917 89
* 1 9914
+ 9919 384
= 17 9920
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
imp 9918 9925
imp 9926 89
imp 9927 89
imp 9912 9928
imp 9929 89
imp 9930 89
imp 909 9931
imp 9932 89
imp 9933 89
imp 753 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
subst 9942 117 4388 9689 5693
mp 9733 9904 9943
subst 9644 4388 117 9690 9944
mp 9642 5693 9945
intro 9946
gen 9947
mp 5628 5693 9948
intro 9949
dne 9950
intro 9951
intro 9952
intro 9953
gen 9954
gen 9955
gen 9956
mp 5644 9640 9957
intro 9958
= 117 4966
imp 9960 89
all 9961
imp 9962 89
imp 5630 9963
imp 9963 5630
imp 9965 89
imp 9964 9966
spec 4975 17 5693
mp 9964 5693 5693
intro 9969
intro 9970
mp 9967 9968 9971
intro 9972
dne 9973
mp 5630 9974 5693
s 9641
= 5 9976
s 9643
= 17 9978
s 4388
= 4952 1
+ 51 2491
= 1 896
= 896 1
+ 2491 51
+ 5 5
+ 9986 51
= 9987 1
+ 1 236
spec 9126 1 9128
+ 1 9178
+ 5 4941
= 9992 8
spec 15 1 5693
spec 14 51 9994
refl 9991
law 9996
subst 9993 9178 236 9995 9997
+ 9986 1
+ 5 8
= 9999 10000
spec 22 1 9173
spec 10001 51 10002
subst 9988 9991 9989 9998 10003
subst 9988 9989 9982 9990 10004
s 2491
= 1 9987
+ 2491 0
s 10008
+ 9986 0
s 10010
= 10011 198
add0 2491
law 10013
refl 10009
law 10015
subst 10012 10008 2491 10014 10016
addS 2491 0
law 10018
subst 9988 10009 10006 10017 10019
refl 9985
law 10021
subst 10007 9985 10006 10020 10022
= 896 198
refl 9980
law 10025
subst 10024 4388 2491 9687 10026
subst 9984 10006 9985 10023 10027
subst 9984 9985 9982 10005 10028
subst 9983 9980 9982 10029 10026
= 4952 9178
refl 4966
law 10032
subst 10031 4388 2491 9687 10033
subst 9981 9985 9982 10005 10034
subst 9981 9982 9980 10030 10035
subst 6394 4966 9980 10036 5693
subst 6220 117 9980 10037 6378
s 9692
= 911 10039
imp 10040 89
all 10041
imp 10042 89
imp 10043 951
all 10044
all 10045
all 10046
s 9703
* 10048 5
s 10049
= 582 10050
imp 10051 89
all 10052
imp 10053 89
* 1 10050
+ 10055 132
= 17 10056
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10054 10061
imp 10062 89
imp 10063 89
imp 10047 10064
imp 10065 89
imp 10066 89
imp 909 10067
imp 10068 89
imp 10069 89
imp 753 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
= 1174 9705
imp 10079 89
all 10080
imp 10081 89
+ 9710 384
= 17 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 10082 10088
imp 10089 89
imp 10090 89
imp 9700 10091
imp 10092 89
imp 10093 89
imp 909 10094
imp 10095 89
imp 10096 89
imp 753 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
= 4039 9824
imp 10106 89
all 10107
imp 10108 89
+ 9829 532
= 17 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 10109 10115
imp 10116 89
imp 10117 89
imp 9821 10118
imp 10119 89
imp 10120 89
imp 909 10121
imp 10122 89
imp 10123 89
imp 753 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
s 9813
= 911 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 951
all 10138
all 10139
all 10140
s 9822
* 10142 5
s 10143
= 685 10144
imp 10145 89
all 10146
imp 10147 89
* 1 10144
+ 10149 117
= 17 10150
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
imp 10148 10155
imp 10156 89
imp 10157 89
imp 10141 10158
imp 10159 89
imp 10160 89
imp 909 10161
imp 10162 89
imp 10163 89
imp 753 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
s 896
* 10173 117
s 10174
= 1 10175
imp 10172 10176
imp 10132 10177
mp 5621 5693 5693
intro 10179
intro 10180
mp 5623 9857 10181
intro 10182
dne 10183
spec 5620 17 10184
spec 10178 5 10185
subst 9902 117 9980 10037 5693
mp 10105 10186 10187
subst 9942 117 9980 10037 5693
mp 10078 10188 10189
subst 9979 9980 117 10038 10190
mp 9977 5693 10191
intro 10192
gen 10193
mp 9962 9975 10194
intro 10195
dne 10196
intro 10197
intro 10198
intro 10199
gen 10200
gen 10201
gen 10202
mp 5637 9959 10203
intro 10204
* 737 1067
= 911 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 951
all 10211
all 10212
all 10213
* 737 583
s 10215
* 10216 5
s 10217
= 582 10218
imp 10219 89
all 10220
imp 10221 89
* 1 10218
+ 10223 132
= 17 10224
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 10222 10229
imp 10230 89
imp 10231 89
imp 10214 10232
imp 10233 89
imp 10234 89
imp 909 10235
imp 10236 89
imp 10237 89
imp 753 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
s 10206
= 911 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 951
all 10252
all 10253
all 10254
s 10216
* 10256 5
s 10257
= 685 10258
imp 10259 89
all 10260
imp 10261 89
* 1 10258
+ 10263 117
= 17 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10262 10269
imp 10270 89
imp 10271 89
imp 10255 10272
imp 10273 89
imp 10274 89
imp 909 10275
imp 10276 89
imp 10277 89
imp 753 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
* 737 173
s 10287
* 10288 5
= 10289 198
imp 10286 10290
imp 10246 10291
all 10292
all 10293
= 582 10258
imp 10295 89
all 10296
imp 10297 89
+ 10263 132
= 17 10299
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
imp 10298 10304
imp 10305 89
imp 10306 89
imp 10255 10307
imp 10308 89
imp 10309 89
imp 909 10310
imp 10311 89
imp 10312 89
imp 753 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
s 10247
= 911 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 951
all 10327
all 10328
all 10329
s 10256
* 10331 5
s 10332
= 685 10333
imp 10334 89
all 10335
imp 10336 89
* 1 10333
+ 10338 117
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
imp 909 10350
imp 10351 89
imp 10352 89
imp 753 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
s 10288
* 10362 5
s 10363
= 1 10364
imp 10361 10365
imp 10321 10366
all 10367
all 10368
imp 10369 89
imp 10294 10370
imp 10371 89
imp 5624 10372
all 10373
* 737 0
= 911 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 951
all 10380
all 10381
all 10382
s 10375
* 10384 5
s 10385
= 582 10386
imp 10387 89
all 10388
imp 10389 89
* 1 10386
+ 10391 132
= 17 10392
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 10390 10397
imp 10398 89
imp 10399 89
imp 10383 10400
imp 10401 89
imp 10402 89
imp 909 10403
imp 10404 89
imp 10405 89
imp 753 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
= 911 10384
imp 10415 89
all 10416
imp 10417 89
imp 10418 951
all 10419
all 10420
all 10421
s 10384
* 10423 5
s 10424
= 685 10425
imp 10426 89
all 10427
imp 10428 89
* 1 10425
+ 10430 117
= 17 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 10429 10436
imp 10437 89
imp 10438 89
imp 10422 10439
imp 10440 89
imp 10441 89
imp 909 10442
imp 10443 89
imp 10444 89
imp 753 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
= 10385 198
imp 10453 10454
imp 10414 10455
all 10456
all 10457
= 582 10425
imp 10459 89
all 10460
imp 10461 89
+ 10430 132
= 17 10463
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
imp 10462 10468
imp 10469 89
imp 10470 89
imp 10422 10471
imp 10472 89
imp 10473 89
imp 909 10474
imp 10475 89
imp 10476 89
imp 753 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
= 911 10423
imp 10486 89
all 10487
imp 10488 89
imp 10489 951
all 10490
all 10491
all 10492
s 10423
* 10494 5
s 10495
= 685 10496
imp 10497 89
all 10498
imp 10499 89
* 1 10496
+ 10501 117
= 17 10502
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
imp 10500 10507
imp 10508 89
imp 10509 89
imp 10493 10510
imp 10511 89
imp 10512 89
imp 909 10513
imp 10514 89
imp 10515 89
imp 753 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
= 1 10425
imp 10524 10525
imp 10485 10526
all 10527
all 10528
imp 10529 89
imp 10458 10530
imp 10531 89
ind 5624
all 5640
all 10534
= 1 10375
= 10375 1
* 9647 0
mul0 9647
law 10539
* 1 0
= 10375 10541
refl 10375
law 10543
subst 10542 737 9647 9683 10544
subst 10537 10538 0 10540 10545
subst 10536 10375 0 10546 10544
= 55 6
imp 955 1541
imp 10549 89
imp 10550 89
imp 909 10551
imp 10552 89
imp 10553 89
imp 753 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
spec 3413 5 5693
mp 10562 10563 5693
subst 4574 5 51 10564 6445
* 51 51
= 10566 198
spec 5004 1 5693
mp 5003 10568 5693
subst 4378 1 0 10569 6521
spec 56 51 5693
subst 10567 0 1 10570 10571
subst 10548 51 5 10565 10572
intro 10573
intro 10574
gen 10575
gen 10576
subst 10535 0 10375 10547 10577
mp 10458 5693 10578
= 1174 10425
imp 10580 89
all 10581
imp 10582 89
+ 10430 384
= 17 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 10583 10589
imp 10590 89
imp 10591 89
imp 10422 10592
imp 10593 89
imp 10594 89
imp 909 10595
imp 10596 89
imp 10597 89
imp 753 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
* 10423 17
s 10607
= 1 10608
imp 10524 10609
imp 10606 10610
imp 10458 10611
imp 10458 10527
all 10613
spec 5444 10375 5693
spec 10614 5 10615
spec 10612 1 10616
mp 10458 10617 10578
mp 10485 10618 5693
mp 10524 10619 5693
intro 10620
intro 10621
gen 10622
gen 10623
mp 10529 10579 10624
intro 10625
mp 10532 10533 10626
s 9980
* 737 198
= 10173 1
+ 51 9982
* 737 6
= 1 10632
= 10632 1
* 9647 236
* 9647 8964
= 10636 1
+ 236 236
+ 8964 8964
= 10639 1
+ 51 9989
+ 5 8964
+ 51 10642
= 10643 236
refl 10641
law 10645
subst 10644 9989 9982 9990 10646
spec 8968 1 8969
spec 8967 236 10648
subst 10640 10641 10631 10647 10649
* 51 236
+ 10651 10651
* 51 8964
+ 10653 10653
= 10654 1
+ 236 10651
+ 8964 10653
= 10657 8965
= 10653 1
+ 10566 55
+ 10566 739
= 10661 1
+ 51 55
+ 51 739
= 10664 236
refl 10663
law 10666
subst 10665 55 1 9005 10667
= 10661 9660
refl 10660
law 10670
subst 10669 10566 51 10571 10671
subst 10662 10663 236 10668 10672
= 10651 10660
spec 9255 51 9256
spec 10674 1 10675
subst 10659 10660 236 10673 10676
refl 10656
law 10678
subst 10658 10651 236 10677 10679
+ 1 10653
= 10654 10681
refl 10652
law 10683
subst 10682 10651 236 10677 10684
subst 10655 10656 10638 10680 10685
spec 9666 236 9667
subst 10637 10652 10638 10686 10687
subst 10637 10638 10631 10650 10688
* 9647 198
* 9647 6
= 10691 9648
= 6 1
= 1 4941
= 4941 1
s 8980
+ 5 0
s 10697
= 10698 198
add0 1
law 10700
refl 10696
law 10702
subst 10699 8980 1 10701 10703
addS 1 0
law 10705
subst 10695 10696 198 10704 10706
refl 9178
law 10708
subst 10694 9178 198 10707 10709
subst 10693 9178 236 9995 10710
refl 10690
law 10712
subst 10692 198 236 10711 10713
* 1 6
= 10632 10715
refl 10629
law 10717
subst 10716 737 9647 9683 10718
subst 10634 10690 10635 10714 10719
subst 10634 10635 10631 10689 10720
subst 10633 10629 10631 10721 10718
+ 9982 51
+ 51 9986
+ 10724 51
= 10725 1
+ 51 9985
+ 51 9987
= 10728 236
refl 10727
law 10730
subst 10729 9985 9982 10005 10731
+ 10724 1
+ 51 9999
= 10733 10734
spec 8968 2491 8969
spec 10735 51 10736
subst 10726 10727 10631 10732 10737
s 9982
= 1 10725
+ 9982 0
s 10741
+ 10724 0
s 10743
= 10744 198
add0 9982
law 10746
refl 10742
law 10748
subst 10745 10741 9982 10747 10749
addS 9982 0
law 10751
subst 10726 10742 10739 10750 10752
refl 10723
law 10754
subst 10740 10723 10739 10753 10755
= 10173 198
refl 10628
law 10758
subst 10757 9980 9982 10029 10759
subst 10630 10739 10723 10756 10760
subst 10630 10723 10631 10738 10761
subst 10630 10631 10629 10722 10762
s 5574
= 911 10764
imp 10765 89
all 10766
imp 10767 89
imp 10768 951
all 10769
all 10770
all 10771
s 5583
* 10773 5
s 10774
= 685 10775
imp 10776 89
all 10777
imp 10778 89
* 1 10775
+ 10780 117
= 17 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 10779 10786
imp 10787 89
imp 10788 89
imp 10772 10789
imp 10790 89
imp 10791 89
imp 909 10792
imp 10793 89
imp 10794 89
imp 753 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
= 582 5585
imp 10804 89
all 10805
imp 10806 89
+ 5590 132
= 17 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
imp 10807 10813
imp 10814 89
imp 10815 89
imp 5582 10816
imp 10817 89
imp 10818 89
imp 909 10819
imp 10820 89
imp 10821 89
imp 753 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
* 737 1166
s 10831
= 911 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 951
all 10837
all 10838
all 10839
* 10133 5
s 10841
= 582 10842
imp 10843 89
all 10844
imp 10845 89
* 1 10842
+ 10847 132
= 17 10848
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
imp 10846 10853
imp 10854 89
imp 10855 89
imp 10840 10856
imp 10857 89
imp 10858 89
imp 909 10859
imp 10860 89
imp 10861 89
imp 753 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
s 10832
= 911 10871
imp 10872 89
all 10873
imp 10874 89
imp 10875 951
all 10876
all 10877
all 10878
s 10133
* 10880 5
s 10881
= 685 10882
imp 10883 89
all 10884
imp 10885 89
* 1 10882
+ 10887 117
= 17 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10886 10893
imp 10894 89
imp 10895 89
imp 10879 10896
imp 10897 89
imp 10898 89
imp 909 10899
imp 10900 89
imp 10901 89
imp 753 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
= 1 9824
imp 10910 10911
imp 10870 10912
all 10913
all 10914
* 737 1305
s 10916
= 911 10917
imp 10918 89
all 10919
imp 10920 89
imp 10921 951
all 10922
all 10923
all 10924
* 5574 5
s 10926
= 582 10927
imp 10928 89
all 10929
imp 10930 89
* 1 10927
+ 10932 132
= 17 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10931 10938
imp 10939 89
imp 10940 89
imp 10925 10941
imp 10942 89
imp 10943 89
imp 909 10944
imp 10945 89
imp 10946 89
imp 753 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
s 10917
= 911 10956
imp 10957 89
all 10958
imp 10959 89
imp 10960 951
all 10961
all 10962
all 10963
* 10764 5
s 10965
= 685 10966
imp 10967 89
all 10968
imp 10969 89
* 1 10966
+ 10971 117
= 17 10972
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
imp 10970 10977
imp 10978 89
imp 10979 89
imp 10964 10980
imp 10981 89
imp 10982 89
imp 909 10983
imp 10984 89
imp 10985 89
imp 753 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
= 1 5510
imp 10994 10995
imp 10955 10996
all 10997
all 10998
* 737 799
s 11000
s 11001
= 911 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 951
all 11007
all 11008
all 11009
s 10039
* 11011 5
s 11012
= 1174 11013
imp 11014 89
all 11015
imp 11016 89
* 1 11013
+ 11018 384
= 17 11019
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
imp 11017 11024
imp 11025 89
imp 11026 89
imp 11010 11027
imp 11028 89
imp 11029 89
imp 909 11030
imp 11031 89
imp 11032 89
imp 753 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
s 11002
= 911 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 951
all 11047
all 11048
all 11049
s 11011
* 11051 5
s 11052
= 685 11053
imp 11054 89
all 11055
imp 11056 89
* 1 11053
+ 11058 117
= 17 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 11057 11064
imp 11065 89
imp 11066 89
imp 11050 11067
imp 11068 89
imp 11069 89
imp 909 11070
imp 11071 89
imp 11072 89
imp 753 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
* 10048 17
= 11082 198
imp 11081 11083
imp 11041 11084
imp 10999 11085
* 737 1426
s 11087
= 911 11088
imp 11089 89
all 11090
imp 11091 89
imp 11092 951
all 11093
all 11094
all 11095
* 11002 5
s 11097
= 582 11098
imp 11099 89
all 11100
imp 11101 89
* 1 11098
+ 11103 132
= 17 11104
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 11102 11109
imp 11110 89
imp 11111 89
imp 11096 11112
imp 11113 89
imp 11114 89
imp 909 11115
imp 11116 89
imp 11117 89
imp 753 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
s 11088
= 911 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 951
all 11132
all 11133
all 11134
* 11042 5
s 11136
= 685 11137
imp 11138 89
all 11139
imp 11140 89
* 1 11137
+ 11142 117
= 17 11143
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 11141 11148
imp 11149 89
imp 11150 89
imp 11135 11151
imp 11152 89
imp 11153 89
imp 909 11154
imp 11155 89
imp 11156 89
imp 753 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
* 10039 5
s 11166
= 1 11167
imp 11165 11168
imp 11126 11169
all 11170
all 11171
= 582 10882
imp 11173 89
all 11174
imp 11175 89
+ 10887 132
= 17 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 11176 11182
imp 11183 89
imp 11184 89
imp 10879 11185
imp 11186 89
imp 11187 89
imp 909 11188
imp 11189 89
imp 11190 89
imp 753 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
s 10871
= 911 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 951
all 11205
all 11206
all 11207
s 10880
* 11209 5
s 11210
= 685 11211
imp 11212 89
all 11213
imp 11214 89
* 1 11211
+ 11216 117
= 17 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11215 11222
imp 11223 89
imp 11224 89
imp 11208 11225
imp 11226 89
imp 11227 89
imp 909 11228
imp 11229 89
imp 11230 89
imp 753 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
= 10143 198
imp 11239 11240
imp 11199 11241
imp 11172 11242
all 11243
spec 5456 5540 5693
spec 11244 5 11245
spec 11086 1 11246
= 911 10831
imp 11248 89
all 11249
imp 11250 89
imp 11251 951
all 11252
all 11253
all 11254
* 9813 5
s 11256
= 582 11257
imp 11258 89
all 11259
imp 11260 89
* 1 11257
+ 11262 132
= 17 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 11261 11268
imp 11269 89
imp 11270 89
imp 11255 11271
imp 11272 89
imp 11273 89
imp 909 11274
imp 11275 89
imp 11276 89
imp 753 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
= 685 10842
imp 11286 89
all 11287
imp 11288 89
+ 10847 117
= 17 11290
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11289 11295
imp 11296 89
imp 11297 89
imp 10840 11298
imp 11299 89
imp 11300 89
imp 909 11301
imp 11302 89
imp 11303 89
imp 753 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
= 9783 198
imp 11312 11313
imp 11285 11314
all 11315
all 11316
imp 10915 89
imp 11317 11318
mp 10915 5693 5693
intro 11320
intro 11321
mp 11319 5693 11322
intro 11323
dne 11324
mp 10915 11247 11325
mp 10830 11326 5693
mp 10803 11327 5693
intro 11328
intro 11329
gen 11330
gen 11331
subst 10535 10628 10629 10763 11332
mp 10294 5693 11333
* 737 1752
= 911 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 951
all 11340
all 11341
all 11342
* 737 993
s 11344
* 11345 5
s 11346
= 582 11347
imp 11348 89
all 11349
imp 11350 89
* 1 11347
+ 11352 132
= 17 11353
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
imp 11351 11358
imp 11359 89
imp 11360 89
imp 11343 11361
imp 11362 89
imp 11363 89
imp 909 11364
imp 11365 89
imp 11366 89
imp 753 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
s 11335
= 911 11376
imp 11377 89
all 11378
imp 11379 89
imp 11380 951
all 11381
all 11382
all 11383
s 11345
* 11385 5
s 11386
= 685 11387
imp 11388 89
all 11389
imp 11390 89
* 1 11387
+ 11392 117
= 17 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11391 11398
imp 11399 89
imp 11400 89
imp 11384 11401
imp 11402 89
imp 11403 89
imp 909 11404
imp 11405 89
imp 11406 89
imp 753 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
* 737 581
s 11416
* 11417 5
= 11418 198
imp 11415 11419
imp 11375 11420
all 11421
all 11422
* 737 1717
= 911 11424
imp 11425 89
all 11426
imp 11427 89
imp 11428 951
all 11429
all 11430
all 11431
* 10247 5
s 11433
= 582 11434
imp 11435 89
all 11436
imp 11437 89
* 1 11434
+ 11439 132
= 17 11440
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 11438 11445
imp 11446 89
imp 11447 89
imp 11432 11448
imp 11449 89
imp 11450 89
imp 909 11451
imp 11452 89
imp 11453 89
imp 753 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
s 11424
= 911 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 951
all 11468
all 11469
all 11470
* 10322 5
s 11472
= 685 11473
imp 11474 89
all 11475
imp 11476 89
* 1 11473
+ 11478 117
= 17 11479
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 11477 11484
imp 11485 89
imp 11486 89
imp 11471 11487
imp 11488 89
imp 11489 89
imp 909 11490
imp 11491 89
imp 11492 89
imp 753 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
= 10217 198
imp 11501 11502
imp 11462 11503
all 11504
all 11505
* 737 1313
s 11507
= 911 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 951
all 11513
all 11514
all 11515
* 737 849
s 11517
s 11518
* 11519 5
s 11520
= 1174 11521
imp 11522 89
all 11523
imp 11524 89
* 1 11521
+ 11526 384
= 17 11527
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11525 11532
imp 11533 89
imp 11534 89
imp 11516 11535
imp 11536 89
imp 11537 89
imp 909 11538
imp 11539 89
imp 11540 89
imp 753 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
s 11508
= 911 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 951
all 11555
all 11556
all 11557
s 11519
* 11559 5
s 11560
= 685 11561
imp 11562 89
all 11563
imp 11564 89
* 1 11561
+ 11566 117
= 17 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11565 11572
imp 11573 89
imp 11574 89
imp 11558 11575
imp 11576 89
imp 11577 89
imp 909 11578
imp 11579 89
imp 11580 89
imp 753 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
* 737 303
s 11590
s 11591
* 11592 17
s 11593
= 1 11594
imp 11589 11595
imp 11549 11596
imp 11506 11597
* 737 1427
= 911 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 951
all 11604
all 11605
all 11606
* 11508 5
s 11608
= 582 11609
imp 11610 89
all 11611
imp 11612 89
* 1 11609
+ 11614 132
= 17 11615
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 11613 11620
imp 11621 89
imp 11622 89
imp 11607 11623
imp 11624 89
imp 11625 89
imp 909 11626
imp 11627 89
imp 11628 89
imp 753 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
s 11599
= 911 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 951
all 11643
all 11644
all 11645
* 11550 5
s 11647
= 685 11648
imp 11649 89
all 11650
imp 11651 89
* 1 11648
+ 11653 117
= 17 11654
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
imp 11652 11659
imp 11660 89
imp 11661 89
imp 11646 11662
imp 11663 89
imp 11664 89
imp 909 11665
imp 11666 89
imp 11667 89
imp 753 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
* 11518 5
= 11677 198
imp 11676 11678
imp 11637 11679
all 11680
all 11681
= 582 11387
imp 11683 89
all 11684
imp 11685 89
+ 11392 132
= 17 11687
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
imp 11686 11692
imp 11693 89
imp 11694 89
imp 11384 11695
imp 11696 89
imp 11697 89
imp 909 11698
imp 11699 89
imp 11700 89
imp 753 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
s 11376
= 911 11710
imp 11711 89
all 11712
imp 11713 89
imp 11714 951
all 11715
all 11716
all 11717
s 11385
* 11719 5
s 11720
= 685 11721
imp 11722 89
all 11723
imp 11724 89
* 1 11721
+ 11726 117
= 17 11727
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
imp 11725 11732
imp 11733 89
imp 11734 89
imp 11718 11735
imp 11736 89
imp 11737 89
imp 909 11738
imp 11739 89
imp 11740 89
imp 753 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
s 11417
* 11750 5
s 11751
= 1 11752
imp 11749 11753
imp 11709 11754
imp 11682 11755
all 11756
spec 5444 10287 5693
spec 11757 5 11758
spec 11598 1 11759
= 9703 1
+ 17 17
+ 51 11762
+ 51 11763
= 1 11590
= 11590 1
+ 51 17
* 9647 11767
+ 51 117
* 9647 11769
= 11770 1
+ 11767 11767
+ 11769 11769
= 11773 1
+ 17 11767
+ 51 11775
+ 117 11769
+ 51 11777
= 11778 236
spec 9042 17 9043
refl 11776
law 11781
subst 11779 11775 11763 11780 11782
+ 11769 1
= 11784 9041
spec 8968 17 8969
spec 11785 11767 11786
subst 11774 11776 11764 11783 11787
* 51 11767
+ 11789 11789
* 51 11769
+ 11791 11791
= 11792 1
+ 11767 11789
+ 11769 11791
= 11795 11784
= 11791 1
+ 10566 6245
+ 10566 6275
= 11799 1
+ 51 6245
+ 51 6275
= 11802 236
refl 11801
law 11804
subst 11803 6245 17 9094 11805
= 11799 9246
refl 11798
law 11808
subst 11807 10566 51 10571 11809
subst 11800 11801 11767 11806 11810
spec 10674 17 10675
subst 11797 11798 11767 11811 11812
refl 11794
law 11814
subst 11796 11789 11767 11813 11815
+ 1 11791
= 11792 11817
refl 11790
law 11819
subst 11818 11789 11767 11813 11820
subst 11793 11794 11772 11816 11821
spec 9666 11767 9667
subst 11771 11790 11772 11822 11823
subst 11771 11772 11764 11788 11824
* 9647 173
* 9647 303
= 11827 9648
= 303 1
spec 9270 51 9271
= 1 3758
= 3758 1
+ 17 0
s 11833
+ 117 0
s 11835
= 11836 198
add0 17
law 11838
refl 11834
law 11840
subst 11837 11833 17 11839 11841
addS 17 0
law 11843
subst 11832 11834 173 11842 11844
refl 3872
law 11846
subst 11831 3872 173 11845 11847
subst 11829 3872 11767 11830 11848
refl 11826
law 11850
subst 11828 173 11767 11849 11851
* 1 303
= 11590 11853
refl 10287
law 11855
subst 11854 737 9647 9683 11856
subst 11766 11826 11768 11852 11857
subst 11766 11768 11764 11825 11858
subst 11765 10287 11764 11859 11856
+ 11763 51
+ 117 117
+ 51 11862
+ 11863 51
= 11864 1
+ 11762 51
+ 51 11866
+ 11862 51
+ 51 11868
= 11869 236
= 11868 1
+ 17 3872
+ 117 3758
= 11873 118
refl 11872
law 11875
subst 11874 3872 11767 11830 11876
+ 11862 1
+ 117 118
= 11878 11879
spec 8952 17 8953
spec 11880 51 11881
subst 11871 11872 11775 11877 11882
subst 11871 11775 11763 11780 11883
refl 11867
law 11885
subst 11870 11866 11763 11884 11886
+ 11863 1
+ 51 11878
= 11888 11889
spec 8968 11762 8969
spec 11890 51 11891
subst 11865 11867 11764 11887 11892
s 11763
= 1 11864
+ 11763 0
s 11896
+ 11863 0
s 11898
= 11899 198
add0 11763
law 11901
refl 11897
law 11903
subst 11900 11896 11763 11902 11904
addS 11763 0
law 11906
subst 11865 11897 11894 11905 11907
refl 11861
law 11909
subst 11895 11861 11894 11908 11910
= 9703 198
= 9702 1
s 11762
= 1 11868
+ 11762 0
s 11916
+ 11862 0
s 11918
= 11919 198
add0 11762
law 11921
refl 11917
law 11923
subst 11920 11916 11762 11922 11924
addS 11762 0
law 11926
subst 11871 11917 11914 11925 11927
refl 11866
law 11929
subst 11915 11866 11914 11928 11930
= 9702 198
= 9701 1
* 9647 17
* 9647 117
= 11935 1
+ 6245 6245
+ 6275 6275
= 11938 1
+ 17 6245
+ 117 6275
= 11941 118
refl 11940
law 11943
subst 11942 6245 17 9094 11944
= 11938 9246
refl 11937
law 11947
subst 11946 6245 17 9094 11948
subst 11939 11940 11762 11945 11949
spec 9666 17 9667
subst 11936 11937 11762 11950 11951
= 9701 9101
refl 5539
law 11954
subst 11953 737 9647 9683 11955
subst 11933 11934 11762 11952 11956
refl 5540
law 11958
subst 11932 5539 11762 11957 11959
subst 11913 11914 11866 11931 11960
subst 11913 11866 11763 11884 11961
refl 5614
law 11963
subst 11912 5540 11763 11962 11964
subst 11761 11894 11861 11911 11965
subst 11761 11861 11764 11893 11966
subst 11761 11764 10287 11860 11967
* 737 1389
s 11969
= 911 11970
imp 11971 89
all 11972
imp 11973 89
imp 11974 951
all 11975
all 11976
all 11977
* 10871 5
s 11979
= 582 11980
imp 11981 89
all 11982
imp 11983 89
* 1 11980
+ 11985 132
= 17 11986
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 11984 11991
imp 11992 89
imp 11993 89
imp 11978 11994
imp 11995 89
imp 11996 89
imp 909 11997
imp 11998 89
imp 11999 89
imp 753 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
s 11970
= 911 12009
imp 12010 89
all 12011
imp 12012 89
imp 12013 951
all 12014
all 12015
all 12016
* 11200 5
s 12018
= 685 12019
imp 12020 89
all 12021
imp 12022 89
* 1 12019
+ 12024 117
= 17 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12023 12030
imp 12031 89
imp 12032 89
imp 12017 12033
imp 12034 89
imp 12035 89
imp 909 12036
imp 12037 89
imp 12038 89
imp 753 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
= 1 10842
imp 12047 12048
imp 12008 12049
all 12050
all 12051
= 1174 10966
imp 12053 89
all 12054
imp 12055 89
+ 10971 384
= 17 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 12056 12062
imp 12063 89
imp 12064 89
imp 10964 12065
imp 12066 89
imp 12067 89
imp 909 12068
imp 12069 89
imp 12070 89
imp 753 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
s 10956
= 911 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 951
all 12085
all 12086
all 12087
s 10764
* 12089 5
s 12090
= 685 12091
imp 12092 89
all 12093
imp 12094 89
* 1 12091
+ 12096 117
= 17 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 12095 12102
imp 12103 89
imp 12104 89
imp 12088 12105
imp 12106 89
imp 12107 89
imp 909 12108
imp 12109 89
imp 12110 89
imp 753 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
* 5583 17
= 12120 198
imp 12119 12121
imp 12079 12122
imp 12052 12123
* 737 1418
s 12125
= 911 12126
imp 12127 89
all 12128
imp 12129 89
imp 12130 951
all 12131
all 12132
all 12133
* 10956 5
s 12135
= 582 12136
imp 12137 89
all 12138
imp 12139 89
* 1 12136
+ 12141 132
= 17 12142
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
imp 12140 12147
imp 12148 89
imp 12149 89
imp 12134 12150
imp 12151 89
imp 12152 89
imp 909 12153
imp 12154 89
imp 12155 89
imp 753 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
s 12126
= 911 12165
imp 12166 89
all 12167
imp 12168 89
imp 12169 951
all 12170
all 12171
all 12172
* 12080 5
s 12174
= 685 12175
imp 12176 89
all 12177
imp 12178 89
* 1 12175
+ 12180 117
= 17 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12179 12186
imp 12187 89
imp 12188 89
imp 12173 12189
imp 12190 89
imp 12191 89
imp 909 12192
imp 12193 89
imp 12194 89
imp 753 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
= 1 10927
imp 12203 12204
imp 12164 12205
all 12206
all 12207
= 582 11137
imp 12209 89
all 12210
imp 12211 89
+ 11142 132
= 17 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 12212 12218
imp 12219 89
imp 12220 89
imp 11135 12221
imp 12222 89
imp 12223 89
imp 909 12224
imp 12225 89
imp 12226 89
imp 753 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
s 11127
= 911 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 951
all 12241
all 12242
all 12243
s 11042
* 12245 5
s 12246
= 685 12247
imp 12248 89
all 12249
imp 12250 89
* 1 12247
+ 12252 117
= 17 12253
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
imp 12251 12258
imp 12259 89
imp 12260 89
imp 12244 12261
imp 12262 89
imp 12263 89
imp 909 12264
imp 12265 89
imp 12266 89
imp 753 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
= 11012 198
imp 12275 12276
imp 12235 12277
imp 12208 12278
all 12279
spec 5456 9782 5693
spec 12280 5 12281
spec 12124 1 12282
= 911 11087
imp 12284 89
all 12285
imp 12286 89
imp 12287 951
all 12288
all 12289
all 12290
* 11001 5
s 12292
= 582 12293
imp 12294 89
all 12295
imp 12296 89
* 1 12293
+ 12298 132
= 17 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12297 12304
imp 12305 89
imp 12306 89
imp 12291 12307
imp 12308 89
imp 12309 89
imp 909 12310
imp 12311 89
imp 12312 89
imp 753 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
= 685 11098
imp 12322 89
all 12323
imp 12324 89
+ 11103 117
= 17 12326
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
imp 12325 12331
imp 12332 89
imp 12333 89
imp 11096 12334
imp 12335 89
imp 12336 89
imp 909 12337
imp 12338 89
imp 12339 89
imp 753 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
* 9692 5
= 12349 198
imp 12348 12350
imp 12321 12351
all 12352
all 12353
imp 11172 89
imp 12354 12355
mp 11172 5693 5693
intro 12357
intro 12358
mp 12356 5693 12359
intro 12360
dne 12361
mp 11172 12283 12362
mp 11199 12363 5693
mp 11239 12364 5693
intro 12365
intro 12366
gen 12367
gen 12368
subst 10535 5614 10287 11968 12369
mp 11423 11760 12370
mp 10321 12371 5693
mp 10361 12372 5693
intro 12373
intro 12374
gen 12375
gen 12376
mp 10369 11334 12377
intro 12378
intro 12379
gen 12380
mp 10374 10627 12381
mp 5625 10205 12382
intro 12383
imp 5052 1258
imp 12385 89
imp 12386 89
imp 909 12387
imp 12388 89
imp 12389 89
imp 753 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
all 12399
spec 1150 17 5693
* 910 17
= 12402 6
= 1 173
= 173 1
* 303 42
s 12406
* 581 4675
s 12408
= 12409 1
+ 464 9641
+ 686 857
= 12412 1
+ 17 9641
+ 117 857
= 12415 1
* 17 117
+ 17 12417
+ 17 12418
* 860 117
= 1 12420
= 12420 1
+ 51 11769
* 12423 17
+ 51 5914
* 12425 117
= 12426 1
* 11769 17
+ 6245 12428
* 5914 117
+ 6275 12430
= 12431 1
+ 17 12428
+ 117 12430
= 12434 118
= 12430 1
+ 6245 368
+ 6275 4524
= 12438 1
+ 17 368
+ 117 4524
= 12441 118
* 1 132
= 4460 12443
spec 66 117 5693
spec 12444 17 12445
refl 12440
law 12447
subst 12442 368 12417 12446 12448
+ 1 4524
= 12438 12450
refl 12437
law 12452
subst 12451 6245 17 9094 12453
subst 12439 12440 12418 12449 12454
* 5914 1
+ 55 4460
= 12456 12457
spec 9016 117 9017
spec 12458 17 12459
subst 12436 12437 12418 12455 12460
refl 12433
law 12462
subst 12435 12428 12418 12461 12463
+ 1 12430
= 12431 12465
refl 12429
law 12467
subst 12466 6245 17 9094 12468
subst 12432 12433 12419 12464 12469
* 12425 1
+ 55 12456
= 12471 12472
spec 9016 11769 9017
spec 12473 17 12474
subst 12427 12429 12419 12470 12475
= 12420 9101
= 860 1
+ 11769 51
+ 5914 51
= 12480 1
+ 51 3758
+ 51 3755
= 12483 236
= 133 7983
spec 15 117 5693
spec 12485 51 12486
refl 12482
law 12488
subst 12484 3758 11769 12487 12489
+ 5914 1
+ 51 133
= 12491 12492
spec 8968 117 8969
spec 12493 51 12494
subst 12481 12482 12423 12490 12495
s 11769
= 1 12480
+ 11769 0
s 12499
+ 5914 0
s 12501
= 12502 198
add0 11769
law 12504
refl 12500
law 12506
subst 12503 12499 11769 12505 12507
addS 11769 0
law 12509
subst 12481 12500 12497 12508 12510
refl 12479
law 12512
subst 12498 12479 12497 12511 12513
= 860 198
= 581 1
= 1 3755
= 3755 1
s 3303
= 12519 198
add0 117
law 12521
refl 11836
law 12523
subst 12520 11835 117 12522 12524
addS 117 0
law 12526
subst 12518 11836 303 12525 12527
refl 3758
law 12529
subst 12517 3758 303 12528 12530
subst 12516 3758 11769 12487 12531
refl 910
law 12533
subst 12515 303 11769 12532 12534
subst 12478 12497 12479 12514 12535
subst 12478 12479 12423 12496 12536
refl 12402
law 12538
subst 12477 910 12423 12537 12539
subst 12422 12424 12419 12476 12540
subst 12421 12402 12419 12541 12539
= 12415 118
= 857 1
= 857 9101
refl 9641
law 12546
subst 12545 303 11769 12532 12547
subst 12544 12428 12418 12461 12548
refl 12414
law 12550
subst 12543 9641 12418 12549 12551
subst 12416 12419 12402 12542 12552
+ 1 857
= 12554 12415
= 911 1305
imp 12556 89
all 12557
imp 12558 89
imp 12559 951
all 12560
all 12561
all 12562
imp 12563 1353
imp 12564 89
imp 12565 89
imp 909 12566
imp 12567 89
imp 12568 89
imp 753 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
all 12575
imp 12576 89
= 911 1717
imp 12578 89
all 12579
imp 12580 89
imp 12581 951
all 12582
all 12583
all 12584
= 685 6707
imp 12586 89
all 12587
imp 12588 89
+ 6712 117
= 17 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 12589 12595
imp 12596 89
imp 12597 89
imp 12585 12598
imp 12599 89
imp 12600 89
imp 909 12601
imp 12602 89
imp 12603 89
imp 753 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
= 1 1038
imp 12612 12613
imp 12577 12614
all 12615
spec 12616 1 5693
spec 5448 17 12617
mp 12398 12618 5693
mp 5730 12619 5693
subst 4547 17 464 12620 6497
refl 464
law 12622
subst 5446 464 17 12621 12623
subst 12555 17 464 12624 12551
subst 12413 12414 12402 12553 12625
+ 9101 12418
+ 1 12627
+ 51 12628
= 1 12412
+ 1 9101
+ 51 12631
+ 12632 12418
* 5 132
+ 5 12634
+ 51 12635
* 117 132
+ 117 12637
+ 12636 12638
= 12639 1
+ 12631 12418
+ 51 12641
+ 12635 12638
+ 51 12643
= 12644 236
+ 12635 1
+ 12634 1
+ 5 12647
= 12646 12648
spec 22 9101 9173
spec 12649 12418 12650
refl 12642
law 12652
subst 12645 12641 12628 12651 12653
+ 12636 1
+ 51 12646
= 12655 12656
spec 8968 12631 8969
spec 12657 12418 12658
subst 12640 12642 12629 12654 12659
+ 12632 9641
+ 12636 857
= 12662 12655
refl 12661
law 12664
subst 12663 9641 12418 12549 12665
= 12412 12554
= 686 1
+ 12631 51
+ 12635 51
= 12670 1
+ 51 9101
+ 1 12672
spec 9126 9101 9128
+ 9101 51
+ 1 12675
+ 12634 51
+ 5 12677
= 12678 8
+ 1 12634
= 12647 12680
spec 15 9101 5693
spec 12681 51 12682
refl 12676
law 12684
subst 12679 12675 12672 12683 12685
spec 12649 51 12650
subst 12671 12676 12673 12686 12687
subst 12671 12673 12632 12674 12688
s 12631
= 1 12670
+ 12631 0
s 12692
+ 12635 0
s 12694
= 12695 198
add0 12631
law 12697
refl 12693
law 12699
subst 12696 12692 12631 12698 12700
addS 12631 0
law 12702
subst 12671 12693 12690 12701 12703
refl 12669
law 12705
subst 12691 12669 12690 12704 12706
= 686 198
= 588 1
* 11769 1
* 5914 5
= 12711 1
+ 55 258
+ 739 4458
= 12714 1
+ 1 258
+ 5 4458
= 12717 8
spec 12444 1 12445
refl 12716
law 12720
subst 12718 258 9101 12719 12721
+ 1 4458
= 12714 12723
refl 12713
law 12725
subst 12724 55 1 9005 12726
subst 12715 12716 12631 12722 12727
spec 12458 1 12459
subst 12712 12713 12631 12728 12729
= 588 64
refl 308
law 12732
subst 12731 303 11769 12532 12733
subst 12709 12710 12631 12730 12734
subst 12708 308 12631 12735 12623
subst 12668 12690 12669 12707 12736
subst 12668 12669 12632 12689 12737
refl 12411
law 12739
subst 12667 464 12632 12738 12740
subst 12413 12661 12633 12666 12741
subst 12413 12633 12629 12660 12742
subst 12630 12411 12629 12743 12740
+ 12628 51
+ 12634 12638
+ 5 12746
+ 12747 51
= 12748 1
+ 51 12627
+ 1 12750
spec 9126 12627 9128
+ 12627 51
+ 1 12753
+ 12746 51
+ 5 12755
= 12756 8
= 12755 1
+ 51 12418
+ 9101 12759
+ 12634 236
+ 51 12647
= 12761 12762
* 17 384
+ 12764 8
+ 12764 1
+ 5 12766
= 12765 12767
all 12768
spec 34 9101 5693
spec 12769 51 12770
spec 12763 12418 12771
+ 12418 51
+ 9101 12773
+ 12638 51
+ 12634 12775
= 12776 12647
= 12775 1
+ 51 12417
+ 17 12779
spec 9042 12417 9043
+ 12417 51
+ 17 12782
+ 12637 51
+ 117 12784
= 12785 118
+ 12637 1
+ 1 12637
= 12787 12788
spec 15 12417 5693
spec 12789 51 12790
refl 12783
law 12792
subst 12786 12782 12779 12791 12793
+ 12638 1
+ 117 12787
= 12795 12796
spec 8952 12417 8953
spec 12797 51 12798
subst 12778 12783 12780 12794 12799
subst 12778 12780 12759 12781 12800
refl 12774
law 12802
subst 12777 12773 12759 12801 12803
+ 12746 1
+ 12634 12795
= 12805 12806
+ 12764 5
+ 12808 1
= 12809 12765
all 12810
spec 23 9101 5693
spec 12811 12418 12812
spec 12807 51 12813
subst 12758 12774 12760 12804 12814
subst 12758 12760 12750 12772 12815
refl 12754
law 12817
subst 12757 12753 12750 12816 12818
+ 12747 1
+ 5 12805
= 12820 12821
spec 22 12627 9173
spec 12822 51 12823
subst 12749 12754 12751 12819 12824
subst 12749 12751 12629 12752 12825
s 12628
= 1 12748
+ 12628 0
s 12829
+ 12747 0
s 12831
= 12832 198
add0 12628
law 12834
refl 12830
law 12836
subst 12833 12829 12628 12835 12837
addS 12628 0
law 12839
subst 12749 12830 12827 12838 12840
refl 12745
law 12842
subst 12828 12745 12827 12841 12843
= 12409 198
= 12408 1
* 11769 42
* 5914 4675
= 12848 1
+ 9101 12417
+ 42 12850
+ 12634 12637
+ 4675 12852
= 12853 1
+ 17 12850
+ 1 12855
+ 117 12852
+ 5 12857
= 12858 8
+ 117 12647
+ 12634 118
= 12860 12861
spec 8899 9101 8900
spec 12862 12417 12863
refl 12856
law 12865
subst 12859 12855 12627 12864 12866
spec 9189 12850 9190
subst 12854 12856 12628 12867 12868
* 117 42
+ 9193 12870
* 132 4675
+ 9196 12872
= 12873 1
+ 42 12870
+ 4675 12872
= 12876 9188
= 12872 1
+ 258 368
+ 4458 4524
= 12880 1
+ 9101 368
+ 12634 4524
= 12883 12647
refl 12882
law 12885
subst 12884 368 12417 12446 12886
= 12880 12450
refl 12879
law 12889
subst 12888 258 9101 12719 12890
subst 12881 12882 12850 12887 12891
* 132 8
+ 4458 4460
= 12893 12894
* 384 8
+ 4615 4618
= 12896 12897
all 12898
spec 74 117 5693
spec 12899 1 12900
spec 12895 17 12901
subst 12878 12879 12850 12892 12902
refl 12875
law 12904
subst 12877 12870 12850 12903 12905
+ 1 12872
= 12873 12907
refl 12871
law 12909
subst 12908 9193 42 9259 12910
subst 12874 12875 12851 12906 12911
spec 12458 42 12459
subst 12849 12871 12851 12912 12913
subst 12849 12851 12628 12869 12914
* 1 4675
= 12408 12916
refl 12406
law 12918
subst 12917 303 11769 12532 12919
subst 12846 12847 12628 12915 12920
refl 12407
law 12922
subst 12845 12406 12628 12921 12923
subst 12410 12827 12745 12844 12924
subst 12410 12745 12629 12826 12925
subst 12410 12629 12411 12744 12926
subst 12410 12411 12402 12626 12927
= 198 12409
imp 5308 5751
imp 12930 89
imp 12931 89
imp 909 12932
imp 12933 89
imp 12934 89
imp 753 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
= 4039 4143
imp 12944 89
all 12945
imp 12946 89
+ 4148 532
= 17 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12947 12953
imp 12954 89
imp 12955 89
imp 5377 12956
imp 12957 89
imp 12958 89
imp 909 12959
imp 12960 89
imp 12961 89
imp 753 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
= 911 1828
imp 12971 89
all 12972
imp 12973 89
imp 12974 951
all 12975
all 12976
all 12977
imp 12978 6839
imp 12979 89
imp 12980 89
imp 909 12981
imp 12982 89
imp 12983 89
imp 753 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
= 1 12408
imp 12992 12993
imp 12970 12994
imp 5369 12995
imp 12563 1190
imp 12997 89
imp 12998 89
imp 909 12999
imp 13000 89
imp 13001 89
imp 753 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 12585 6721
imp 13011 89
imp 13012 89
imp 909 13013
imp 13014 89
imp 13015 89
imp 753 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
= 911 1898
imp 13025 89
all 13026
imp 13027 89
imp 13028 951
all 13029
all 13030
all 13031
= 685 7142
imp 13033 89
all 13034
imp 13035 89
+ 7147 117
= 17 13037
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 13036 13042
imp 13043 89
imp 13044 89
imp 13032 13045
imp 13046 89
imp 13047 89
imp 909 13048
imp 13049 89
imp 13050 89
imp 753 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
* 583 18
= 1 13060
imp 13059 13061
imp 13024 13062
imp 13010 13063
all 13064
= 911 1426
imp 13066 89
all 13067
imp 13068 89
imp 13069 951
all 13070
all 13071
all 13072
imp 13073 1329
imp 13074 89
imp 13075 89
imp 909 13076
imp 13077 89
imp 13078 89
imp 753 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
= 911 1427
imp 13088 89
all 13089
imp 13090 89
imp 13091 951
all 13092
all 13093
all 13094
imp 13095 2177
imp 13096 89
imp 13097 89
imp 909 13098
imp 13099 89
imp 13100 89
imp 753 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
= 911 4205
imp 13110 89
all 13111
imp 13112 89
imp 13113 951
all 13114
all 13115
all 13116
imp 13117 7210
imp 13118 89
imp 13119 89
imp 909 13120
imp 13121 89
imp 13122 89
imp 753 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
* 849 18
= 1 13132
imp 13131 13133
imp 13109 13134
imp 13087 13135
all 13136
all 13137
spec 5346 117 5693
spec 13138 1 13139
spec 13065 17 13140
spec 12996 5 13141
mp 12398 13142 5693
mp 5730 13143 5693
mp 12943 13144 5693
subst 4574 5 12406 13145 6445
subst 12929 12406 5 13146 12923
subst 12405 12407 12402 12928 13147
refl 6
law 13149
subst 12404 6 12402 13148 13150
mp 12403 5693 13151
intro 13152
gen 13153
mp 12400 12401 13154
intro 13155
dne 13156
intro 13157
intro 13158
intro 13159
gen 13160
gen 13161
gen 13162
mp 5457 12384 13163
intro 13164
s 12402
= 5 13166
+ 308 9641
+ 588 857
= 13169 1
+ 173 9641
+ 303 857
= 13172 1
+ 51 12419
s 12420
= 1 13175
= 13175 1
+ 12419 51
+ 117 12638
+ 13179 51
= 13180 1
+ 17 12759
spec 9042 12418 9043
+ 17 12773
+ 117 12775
= 13185 118
refl 13184
law 13187
subst 13186 12773 12759 12801 13188
+ 13179 1
+ 117 12795
= 13190 13191
spec 8952 12418 8953
spec 13192 51 13193
subst 13181 13184 13182 13189 13194
subst 13181 13182 13174 13183 13195
s 12419
= 1 13180
+ 12419 0
s 13199
+ 13179 0
s 13201
= 13202 198
add0 12419
law 13204
refl 13200
law 13206
subst 13203 13199 12419 13205 13207
addS 12419 0
law 13209
subst 13181 13200 13197 13208 13210
refl 13178
law 13212
subst 13198 13178 13197 13211 13213
= 13175 198
refl 13166
law 13216
subst 13215 12402 12419 12541 13217
subst 13177 13197 13178 13214 13218
subst 13177 13178 13174 13196 13219
subst 13176 13166 13174 13220 13217
+ 11767 12418
spec 11785 12418 11786
+ 11767 9641
+ 11769 857
= 13225 11784
refl 13224
law 13227
subst 13226 9641 12418 12549 13228
= 13172 12554
refl 13171
law 13231
subst 13230 173 11767 11849 13232
subst 13173 13224 13222 13229 13233
subst 13173 13222 13174 13223 13234
subst 13173 13174 13166 13221 13235
= 12554 13172
= 1 588
= 1037 198
imp 12612 13239
imp 12577 13240
all 13241
spec 13242 1 5693
spec 5407 17 13243
mp 12398 13244 5693
mp 5730 13245 5693
subst 13238 308 173 13246 12733
subst 13237 173 308 13247 13232
subst 13170 13171 13166 13236 13248
= 1 13169
+ 12631 9641
+ 12635 857
= 13252 12646
refl 13251
law 13254
subst 13253 9641 12418 12549 13255
= 13169 12554
refl 13168
law 13258
subst 13257 308 12631 12735 13259
subst 13170 13251 12641 13256 13260
subst 13170 12641 12628 12651 13261
subst 13250 13168 12628 13262 13259
subst 12846 12628 13168 13263 12921
subst 12846 13168 13166 13249 13264
subst 2496 12406 13166 13265 13145
mp 13167 5693 13266
intro 13267
gen 13268
mp 12400 12401 13269
intro 13270
dne 13271
intro 13272
intro 13273
intro 13274
gen 13275
gen 13276
gen 13277
mp 5445 13165 13278
intro 13279
* 849 1926
s 13281
+ 13282 1
= 13283 5311
imp 13284 89
all 13285
imp 13286 89
+ 5316 13281
= 17 13288
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
imp 13287 13293
imp 13294 89
imp 13295 89
imp 5308 13296
imp 13297 89
imp 13298 89
imp 909 13299
imp 13300 89
imp 13301 89
imp 753 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
= 582 6825
imp 13311 89
all 13312
imp 13313 89
+ 6830 132
= 17 13315
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 13314 13320
imp 13321 89
imp 13322 89
imp 12978 13323
imp 13324 89
imp 13325 89
imp 909 13326
imp 13327 89
imp 13328 89
imp 753 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 12992 109
imp 13337 13338
= 582 7142
imp 13340 89
all 13341
imp 13342 89
+ 7147 132
= 17 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13343 13349
imp 13350 89
imp 13351 89
imp 13032 13352
imp 13353 89
imp 13354 89
imp 909 13355
imp 13356 89
imp 13357 89
imp 753 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13059 109
imp 13366 13367
all 13368
spec 5140 910 5693
spec 13369 1 13370
spec 13339 931 13371
mp 5339 13372 5693
= 4039 1210
imp 13374 89
all 13375
imp 13376 89
+ 1215 532
= 17 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 13377 13383
imp 13384 89
imp 13385 89
imp 5355 13386
imp 13387 89
imp 13388 89
imp 909 13389
imp 13390 89
imp 13391 89
imp 753 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
* 993 2011
s 13401
+ 13402 1
= 13403 6825
imp 13404 89
all 13405
imp 13406 89
+ 6830 13401
= 17 13408
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 13407 13413
imp 13414 89
imp 13415 89
imp 12978 13416
imp 13417 89
imp 13418 89
imp 909 13419
imp 13420 89
imp 13421 89
imp 753 13422
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 5404 13430
imp 13400 13431
* 1067 1164
s 13433
+ 13434 1
= 13435 7142
imp 13436 89
all 13437
imp 13438 89
+ 7147 13433
= 17 13440
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 13439 13445
imp 13446 89
imp 13447 89
imp 13032 13448
imp 13449 89
imp 13450 89
imp 909 13451
imp 13452 89
imp 13453 89
imp 753 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 12612 13462
imp 12577 13463
all 13464
spec 5245 117 5693
spec 13465 17 13466
spec 13432 5 13467
mp 5273 13468 5693
mp 5300 13469 5693
mp 13310 13373 13470
intro 13471
intro 13472
intro 13473
gen 13474
gen 13475
gen 13476
gen 13477
mp 5347 13280 13478
intro 13479
* 849 1077
s 13481
+ 13482 1
= 13483 5311
imp 13484 89
all 13485
imp 13486 89
+ 5316 13481
= 17 13488
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
imp 13487 13493
imp 13494 89
imp 13495 89
imp 5308 13496
imp 13497 89
imp 13498 89
imp 909 13499
imp 13500 89
imp 13501 89
imp 753 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 12398 13511
imp 13512 89
imp 13513 89
all 13514
= 685 1210
imp 13516 89
all 13517
imp 13518 89
+ 1215 117
= 17 13520
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
imp 13519 13525
imp 13526 89
imp 13527 89
imp 5355 13528
imp 13529 89
imp 13530 89
imp 909 13531
imp 13532 89
imp 13533 89
imp 753 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
* 993 1077
s 13543
+ 13544 1
= 13545 6825
imp 13546 89
all 13547
imp 13548 89
+ 6830 13543
= 17 13550
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 13549 13555
imp 13556 89
imp 13557 89
imp 12978 13558
imp 13559 89
imp 13560 89
imp 909 13561
imp 13562 89
imp 13563 89
imp 753 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13542 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 5105 13578
spec 1120 17 5693
spec 13579 1 13580
mp 5202 13581 5693
+ 117 384
* 993 13583
s 13584
+ 13585 1
= 13586 6825
imp 13587 89
all 13588
imp 13589 89
+ 6830 13584
= 17 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13590 13596
imp 13597 89
imp 13598 89
imp 12978 13599
imp 13600 89
imp 13601 89
imp 909 13602
imp 13603 89
imp 13604 89
imp 753 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 13542 109
imp 5369 13614
= 685 1176
imp 13616 89
all 13617
imp 13618 89
+ 1181 117
= 17 13620
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 13619 13625
imp 13626 89
imp 13627 89
imp 12563 13628
imp 13629 89
imp 13630 89
imp 909 13631
imp 13632 89
imp 13633 89
imp 753 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 13642 109
imp 12577 13643
all 13644
spec 5140 117 5693
spec 13645 1 13646
spec 13615 17 13647
mp 12398 5693 5693
intro 13649
intro 13650
mp 13512 5693 13651
intro 13652
dne 13653
mp 12398 13648 13654
mp 5273 13655 5693
mp 13510 5693 5693
intro 13657
intro 13658
mp 13512 5693 13659
intro 13660
dne 13661
subst 13613 1 17 13656 13662
mp 13310 5693 13663
intro 13664
gen 13665
mp 13515 13582 13666
intro 13667
dne 13668
intro 13669
intro 13670
gen 13671
gen 13672
gen 13673
mp 5246 13480 13674
intro 13675
spec 5209 1 5693
mp 5140 5693 5693
intro 13678
intro 13679
mp 5208 13677 13680
intro 13681
dne 13682
gen 13683
mp 5211 13676 13684
intro 13685
= 582 1084
imp 13687 89
all 13688
imp 13689 89
+ 1089 132
= 17 13691
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 13690 13696
imp 13697 89
imp 13698 89
imp 1076 13699
imp 13700 89
imp 13701 89
imp 909 13702
imp 13703 89
imp 13704 89
imp 753 13705
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 5436 109
imp 13713 13714
all 13715
all 13716
imp 13717 89
imp 5206 13718
imp 13719 89
imp 5209 13720
all 13721
imp 3412 109
imp 10562 13723
all 13724
all 13725
imp 977 5844
imp 13727 89
imp 13728 89
imp 909 13729
imp 13730 89
imp 13731 89
imp 753 13732
imp 13733 89
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 5003 109
imp 13740 13741
all 13742
all 13743
imp 13744 89
imp 13726 13745
imp 13746 89
ind 5209
spec 3413 1 5693
mp 3412 13749 5693
subst 4378 1 51 13750 6521
subst 2496 51 1 13751 10564
intro 13752
intro 13753
gen 13754
gen 13755
mp 13726 5693 13756
spec 5004 5 5693
mp 13740 13758 5693
subst 2496 0 1 10570 13759
intro 13760
intro 13761
gen 13762
gen 13763
mp 13744 13757 13764
intro 13765
mp 13747 13748 13766
mp 5206 5693 5693
intro 13768
intro 13769
mp 5208 5693 13770
intro 13771
dne 13772
mp 5206 5693 13773
* 581 8
= 117 13775
imp 13776 89
imp 5404 13777
imp 13778 89
imp 13779 89
imp 5369 13780
imp 13781 89
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
all 13786
* 583 8
= 17 13788
imp 13789 89
imp 12612 13790
imp 13791 89
imp 13792 89
imp 12577 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 5339 13801
spec 5121 17 5693
spec 13802 5 13803
mp 13713 13804 5693
= 117 17
imp 13073 2049
imp 13807 89
imp 13808 89
imp 909 13809
imp 13810 89
imp 13811 89
imp 753 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
= 685 2163
imp 13821 89
all 13822
imp 13823 89
+ 2168 117
= 17 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13824 13830
imp 13831 89
imp 13832 89
imp 13095 13833
imp 13834 89
imp 13835 89
imp 909 13836
imp 13837 89
imp 13838 89
imp 753 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
* 849 8
= 132 13848
imp 13849 89
imp 13847 13850
imp 13851 89
imp 13852 89
imp 13820 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
all 13859
= 1174 6825
imp 13861 89
all 13862
imp 13863 89
+ 6830 384
= 17 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 13864 13870
imp 13871 89
imp 13872 89
imp 12978 13873
imp 13874 89
imp 13875 89
imp 909 13876
imp 13877 89
imp 13878 89
imp 753 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
= 911 1389
imp 13888 89
all 13889
imp 13890 89
imp 13891 951
all 13892
all 13893
all 13894
imp 13895 1768
imp 13896 89
imp 13897 89
imp 909 13898
imp 13899 89
imp 13900 89
imp 753 13901
imp 13902 89
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
all 13907
imp 13908 89
= 911 1390
imp 13910 89
all 13911
imp 13912 89
imp 13913 951
all 13914
all 13915
all 13916
= 685 1830
imp 13918 89
all 13919
imp 13920 89
+ 1835 117
= 17 13922
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 13921 13927
imp 13928 89
imp 13929 89
imp 13917 13930
imp 13931 89
imp 13932 89
imp 909 13933
imp 13934 89
imp 13935 89
imp 753 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
* 993 8
= 17 13945
imp 13946 89
imp 13944 13947
imp 13948 89
imp 13949 89
imp 13909 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 13059 13958
spec 5121 132 5693
spec 13959 17 13960
mp 13887 13961 5693
= 132 117
= 384 132
* 849 2287
* 993 1164
= 13966 1
subst 6213 132 13848 5693 6215
* 993 6217
* 993 18
= 13969 13970
= 4039 1315
imp 13972 89
all 13973
imp 13974 89
+ 1320 532
= 17 13976
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 13975 13981
imp 13982 89
imp 13983 89
imp 13073 13984
imp 13985 89
imp 13986 89
imp 909 13987
imp 13988 89
imp 13989 89
imp 753 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
= 1367 1754
imp 13999 89
all 14000
imp 14001 89
+ 1759 539
= 17 14003
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 14002 14008
imp 14009 89
imp 14010 89
imp 13895 14011
imp 14012 89
imp 14013 89
imp 909 14014
imp 14015 89
imp 14016 89
imp 753 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
= 685 1754
imp 14026 89
all 14027
imp 14028 89
+ 1759 117
= 17 14030
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 14029 14035
imp 14036 89
imp 14037 89
imp 13895 14038
imp 14039 89
imp 14040 89
imp 909 14041
imp 14042 89
imp 14043 89
imp 753 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 6394
imp 14025 14053
imp 7420 2397
imp 14055 89
imp 14056 89
imp 909 14057
imp 14058 89
imp 14059 89
imp 753 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 7447 109
imp 14068 14069
all 14070
all 14071
= 911 4197
imp 14073 89
all 14074
imp 14075 89
imp 14076 951
all 14077
all 14078
all 14079
imp 14080 7254
imp 14081 89
imp 14082 89
imp 909 14083
imp 14084 89
imp 14085 89
imp 753 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
= 685 1900
imp 14095 89
all 14096
imp 14097 89
+ 1905 117
= 17 14099
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 14098 14104
imp 14105 89
imp 14106 89
imp 14080 14107
imp 14108 89
imp 14109 89
imp 909 14110
imp 14111 89
imp 14112 89
imp 753 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14121 109
imp 14094 14122
all 14123
all 14124
imp 14125 89
imp 14072 14126
mp 14072 5693 5693
intro 14128
intro 14129
mp 14127 5693 14130
intro 14131
dne 14132
spec 14071 117 14133
spec 14054 5 14134
mp 13998 14135 5693
mp 13820 14136 5693
subst 6220 117 5 14137 6378
* 993 25
= 14139 13970
= 1174 2163
imp 14141 89
all 14142
imp 14143 89
+ 2168 384
= 17 14145
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 14144 14150
imp 14151 89
imp 14152 89
imp 13095 14153
imp 14154 89
imp 14155 89
imp 909 14156
imp 14157 89
imp 14158 89
imp 753 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
= 4039 1830
imp 14168 89
all 14169
imp 14170 89
+ 1835 532
= 17 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14171 14177
imp 14178 89
imp 14179 89
imp 13917 14180
imp 14181 89
imp 14182 89
imp 909 14183
imp 14184 89
imp 14185 89
imp 753 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 13944 3465
imp 14194 14195
mp 14125 5693 5693
intro 14197
intro 14198
mp 14127 5693 14199
intro 14200
dne 14201
spec 14124 17 14202
spec 14196 1 14203
mp 14167 14204 5693
mp 13847 14205 5693
subst 4547 17 1 14206 6497
refl 13848
law 14208
subst 14140 1 17 14207 14209
subst 13971 5 117 14138 14210
subst 13967 13848 132 13968 14211
subst 6272 13965 132 14212 5693
intro 14213
mp 13849 5693 5693
intro 14215
intro 14216
mp 13851 5693 14217
intro 14218
dne 14219
mp 13849 14214 14220
intro 14221
mp 13847 5693 5693
intro 14223
intro 14224
mp 13851 5693 14225
intro 14226
dne 14227
mp 13847 14222 14228
intro 14229
mp 13852 5693 5693
intro 14231
intro 14232
mp 13854 5693 14233
intro 14234
dne 14235
mp 13852 14230 14236
intro 14237
mp 13820 5693 5693
intro 14239
intro 14240
mp 13854 5693 14241
intro 14242
dne 14243
mp 13820 14238 14244
intro 14245
mp 13855 14246 5693
mp 13964 5693 14247
intro 14248
gen 14249
mp 13857 5693 14250
intro 14251
dne 14252
mp 13963 5693 14253
intro 14254
gen 14255
mp 13860 13962 14256
intro 14257
dne 14258
intro 14259
mp 13776 5693 5693
intro 14261
intro 14262
mp 13778 5693 14263
intro 14264
dne 14265
mp 13776 14260 14266
intro 14267
mp 5404 5693 5693
intro 14269
intro 14270
mp 13778 5693 14271
intro 14272
dne 14273
mp 5404 14268 14274
intro 14275
mp 13779 5693 5693
intro 14277
intro 14278
mp 13781 5693 14279
intro 14280
dne 14281
mp 13779 14276 14282
intro 14283
mp 5369 5693 5693
intro 14285
intro 14286
mp 13781 5693 14287
intro 14288
dne 14289
mp 5369 14284 14290
intro 14291
mp 13782 14292 5693
mp 13806 5693 14293
intro 14294
gen 14295
mp 13784 5693 14296
intro 14297
dne 14298
mp 37 5693 14299
intro 14300
gen 14301
mp 13787 13805 14302
intro 14303
dne 14304
intro 14305
intro 14306
gen 14307
gen 14308
mp 13717 13774 14309
intro 14310
intro 14311
gen 14312
mp 13722 13767 14313
mp 5210 13686 14314
intro 14315
imp 13787 89
= 132 13788
imp 14318 89
imp 12612 14319
imp 14320 89
imp 14321 89
imp 12577 14322
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
* 583 17
s 14331
= 7 14332
imp 14333 89
all 14334
imp 14335 89
* 1 14332
+ 14337 5
= 117 14338
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 14336 14343
imp 14344 89
imp 14345 89
all 14346
= 384 338
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
imp 327 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
all 14357
spec 355 5 5693
spec 14358 1 14359
spec 353 117 14360
= 384 13848
imp 14362 89
imp 13847 14363
imp 14364 89
imp 14365 89
imp 13820 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
* 5075 117
s 14375
= 7 14376
imp 14377 89
all 14378
imp 14379 89
* 1 14376
+ 14381 5
= 132 14382
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 14380 14387
imp 14388 89
imp 14389 89
all 14390
imp 823 89
all 14392
imp 14393 89
= 532 338
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 327 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
all 14404
spec 355 17 5693
spec 14405 5 14406
spec 14394 581 14407
= 532 13945
imp 14409 89
imp 13944 14410
imp 14411 89
imp 14412 89
imp 13909 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
* 849 25
= 384 14422
imp 14423 89
imp 13847 14424
imp 14425 89
imp 14426 89
imp 13087 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
spec 14419 5 5693
spec 14430 1 5693
= 384 746
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 744 14439
imp 14440 89
= 384 902
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
imp 900 14446
imp 14447 89
= 710 482
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
imp 480 14453
imp 14454 89
= 710 923
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 921 14460
imp 14461 89
= 710 942
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 940 14467
imp 14468 89
imp 14462 14469
imp 14455 14470
imp 5351 14471
all 14472
all 14473
all 14474
= 384 13520
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
imp 13519 14480
imp 14481 89
imp 14482 89
imp 14475 14483
imp 14484 89
imp 14485 89
imp 14448 14486
imp 14487 89
imp 14488 89
imp 14441 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
spec 12575 117 5693
= 738 6276
imp 14496 89
all 14497
imp 14498 89
+ 6281 51
= 132 14500
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 14499 14505
imp 14506 89
= 236 9702
imp 14508 89
all 14509
imp 14510 89
* 1 9702
+ 14512 0
= 132 14513
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
imp 14511 14518
imp 14519 89
* 303 532
s 14521
= 174 14522
imp 14523 89
all 14524
imp 14525 89
* 1 14522
+ 14527 17
= 539 14528
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
imp 14526 14533
imp 14534 89
* 910 532
s 14536
= 7 14537
imp 14538 89
all 14539
imp 14540 89
* 1 14537
+ 14542 5
= 539 14543
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
imp 14541 14548
imp 14549 89
* 934 532
s 14551
= 933 14552
imp 14553 89
all 14554
imp 14555 89
* 1 14552
+ 14557 931
= 539 14558
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
imp 14556 14563
imp 14564 89
imp 14550 14565
imp 14535 14566
imp 5048 14567
all 14568
all 14569
all 14570
* 849 117
s 14572
= 174 14573
imp 14574 89
all 14575
imp 14576 89
* 1 14573
+ 14578 17
= 132 14579
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14577 14584
imp 14585 89
imp 14586 89
imp 14571 14587
imp 14588 89
imp 14589 89
imp 14520 14590
imp 14591 89
imp 14592 89
imp 14507 14593
imp 14594 89
spec 14492 17 5693
mp 14507 5693 5693
mp 14520 5693 5693
= 2213 1828
imp 14599 89
all 14600
imp 14601 89
* 581 539
s 14603
= 685 14604
imp 14605 89
all 14606
imp 14607 89
* 1 14604
+ 14609 117
= 710 14610
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14608 14615
imp 14616 89
* 860 539
s 14618
= 7 14619
imp 14620 89
all 14621
imp 14622 89
* 1 14619
+ 14624 5
= 710 14625
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
imp 14623 14630
imp 14631 89
* 581 140
s 14633
+ 14634 1
* 5014 539
s 14636
= 14635 14637
imp 14638 89
all 14639
imp 14640 89
* 1 14637
+ 14642 14633
= 710 14643
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 14641 14648
imp 14649 89
imp 14632 14650
imp 14617 14651
imp 14602 14652
= 1884 1898
imp 14654 89
all 14655
imp 14656 89
* 583 710
s 14658
= 174 14659
imp 14660 89
all 14661
imp 14662 89
* 1 14659
+ 14664 17
= 799 14665
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
imp 14663 14670
imp 14671 89
* 1081 710
s 14673
= 7 14674
imp 14675 89
all 14676
imp 14677 89
* 1 14674
+ 14679 5
= 799 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14678 14685
imp 14686 89
s 13060
+ 14688 1
* 1082 710
s 14690
= 14689 14691
imp 14692 89
all 14693
imp 14694 89
* 1 14691
+ 14696 13060
= 799 14697
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
imp 14695 14702
imp 14703 89
imp 14687 14704
imp 14672 14705
imp 14657 14706
all 14707
* 303 799
s 14709
= 174 14710
imp 14711 89
all 14712
imp 14713 89
* 1 14710
+ 14715 17
= 1166 14716
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
imp 14714 14721
imp 14722 89
* 910 799
s 14724
= 7 14725
imp 14726 89
all 14727
imp 14728 89
* 1 14725
+ 14730 5
= 1166 14731
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 14729 14736
imp 14737 89
* 934 799
s 14739
= 933 14740
imp 14741 89
all 14742
imp 14743 89
* 1 14740
+ 14745 931
= 1166 14746
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 14744 14751
imp 14752 89
imp 14738 14753
imp 14723 14754
imp 13113 14755
all 14756
all 14757
spec 14758 17 5693
spec 14708 5 14759
spec 14653 1 14760
+ 799 1
= 14762 2161
imp 14763 89
all 14764
imp 14765 89
= 2213 1166
imp 14767 89
all 14768
imp 14769 89
= 7646 5
imp 14771 89
all 14772
imp 14773 89
= 2213 5
imp 14775 89
all 14776
imp 14777 89
imp 14774 14778
imp 14770 14779
= 1884 17
imp 14781 89
all 14782
imp 14783 89
= 1884 5
imp 14785 89
all 14786
imp 14787 89
imp 113 14788
imp 14784 14789
all 14790
spec 130 761 5693
spec 14791 710 14792
spec 14780 1068 14793
mp 5048 14794 5693
= 6526 2161
imp 14796 89
all 14797
imp 14798 89
= 14762 1313
imp 14800 89
all 14801
imp 14802 89
= 7646 1752
imp 14804 89
all 14805
imp 14806 89
= 7589 5
imp 14808 89
all 14809
imp 14810 89
imp 14811 14774
imp 14807 14812
= 8362 17
imp 14814 89
all 14815
imp 14816 89
= 8362 5
imp 14818 89
all 14819
imp 14820 89
imp 113 14821
imp 14817 14822
all 14823
spec 130 710 5693
spec 14824 1067 14825
spec 14813 1068 14826
spec 107 710 5693
mp 14803 14827 14828
imp 14811 14811
imp 7593 14830
= 7904 17
imp 14832 89
all 14833
imp 14834 89
= 7904 5
imp 14836 89
all 14837
imp 14838 89
imp 113 14839
imp 14835 14840
all 14841
spec 130 1067 5693
spec 14842 1067 14843
spec 14831 1068 14844
mp 7500 14845 7538
spec 107 1067 5693
mp 14799 14846 14847
mp 14799 14829 14848
mp 14766 14795 14849
mp 5304 14761 14850
mp 14535 14851 5693
mp 14550 14852 5693
intro 14853
intro 14854
intro 14855
gen 14856
gen 14857
gen 14858
mp 14571 5693 14859
mp 14586 14860 5693
intro 14861
mp 14589 14598 14862
intro 14863
mp 14592 14597 14864
intro 14865
mp 14595 14596 14866
intro 14867
mp 14494 14495 14868
intro 14869
mp 12577 5693 14870
imp 5373 14471
all 14872
all 14873
all 14874
= 174 4143
imp 14876 89
all 14877
imp 14878 89
+ 4148 17
= 384 14880
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
imp 14879 14885
imp 14886 89
imp 14887 89
imp 14875 14888
imp 14889 89
imp 14890 89
imp 14448 14891
imp 14892 89
imp 14893 89
imp 14441 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
spec 12610 117 5693
imp 5070 14567
all 14901
all 14902
all 14903
imp 14904 14390
imp 14905 89
imp 14906 89
imp 14520 14907
imp 14908 89
imp 14909 89
imp 14507 14910
imp 14911 89
spec 14897 17 5693
= 2213 1752
imp 14914 89
all 14915
imp 14916 89
imp 14811 14778
imp 14917 14918
spec 14791 1067 14792
spec 14919 1068 14920
mp 5070 14921 5693
mp 14799 14922 14847
mp 5304 14761 14923
mp 14535 14924 5693
mp 14550 14925 5693
intro 14926
intro 14927
intro 14928
gen 14929
gen 14930
gen 14931
mp 14904 5693 14932
mp 14389 14933 5693
intro 14934
mp 14906 14598 14935
intro 14936
mp 14909 14597 14937
intro 14938
mp 14912 14913 14939
intro 14940
mp 14899 14900 14941
intro 14942
mp 12612 5693 14943
s 13132
+ 14945 1
* 5309 117
s 14947
= 14946 14948
imp 14949 89
all 14950
imp 14951 89
* 1 14948
+ 14953 13132
= 132 14954
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 14952 14959
imp 14960 89
= 1174 14948
imp 14962 89
all 14963
imp 14964 89
+ 14953 384
= 132 14966
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
imp 14965 14971
imp 14972 89
* 6823 132
s 14974
= 4039 14975
imp 14976 89
all 14977
imp 14978 89
* 1 14975
+ 14980 532
= 384 14981
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 14979 14986
imp 14987 89
= 7 14975
imp 14989 89
all 14990
imp 14991 89
+ 14980 5
= 384 14993
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 14992 14998
imp 14999 89
imp 15000 8409
imp 14988 15001
* 7140 384
s 15003
= 174 15004
imp 15005 89
all 15006
imp 15007 89
* 1 15004
+ 15009 17
= 532 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15008 15015
imp 15016 89
= 7 15004
imp 15018 89
all 15019
imp 15020 89
+ 15009 5
= 532 15022
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 15021 15027
imp 15028 89
imp 15029 109
imp 15017 15030
all 15031
= 7 14522
imp 15033 89
all 15034
imp 15035 89
+ 14527 5
= 539 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 15036 15042
imp 15043 89
imp 15044 109
imp 14535 15045
all 15046
all 15047
= 710 637
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
imp 636 15053
imp 15054 89
imp 15055 109
imp 14455 15056
all 15057
all 15058
all 15059
spec 650 117 5693
spec 15060 17 15061
spec 15048 1081 15062
spec 15032 132 15063
spec 15002 13788 15064
mp 14973 15065 5693
+ 5075 1
= 15067 5075
imp 15068 89
all 15069
imp 15070 89
+ 4141 1
= 15072 4141
imp 15073 89
all 15074
imp 15075 89
* 993 132
s 15077
= 685 15078
imp 15079 89
all 15080
imp 15081 89
* 1 15078
+ 15083 117
= 384 15084
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
imp 15082 15089
imp 15090 89
* 4141 132
s 15092
= 7 15093
imp 15094 89
all 15095
imp 15096 89
* 1 15093
+ 15098 5
= 384 15099
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
imp 15097 15104
imp 15105 89
* 993 140
s 15107
+ 15108 1
= 15109 14975
imp 15110 89
all 15111
imp 15112 89
+ 14980 15107
= 384 15114
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
imp 15113 15119
imp 15120 89
imp 15106 15121
imp 15091 15122
imp 15076 15123
+ 1068 1
= 15125 1068
imp 15126 89
all 15127
imp 15128 89
* 1067 384
s 15130
= 174 15131
imp 15132 89
all 15133
imp 15134 89
* 1 15131
+ 15136 17
= 532 15137
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 15135 15142
imp 15143 89
* 1068 384
s 15145
= 7 15146
imp 15147 89
all 15148
imp 15149 89
* 1 15146
+ 15151 5
= 532 15152
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 15150 15157
imp 15158 89
* 1067 18
s 15160
+ 15161 1
= 15162 15004
imp 15163 89
all 15164
imp 15165 89
+ 15009 15160
= 532 15167
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15166 15172
imp 15173 89
imp 15159 15174
imp 15144 15175
imp 15129 15176
all 15177
imp 5304 14567
all 15179
all 15180
spec 15181 384 5693
spec 15178 5 15182
spec 15124 1 15183
spec 97 1081 5693
mp 15071 15184 15185
mp 14586 15186 5693
mp 14389 15187 5693
mp 14961 15066 15188
mp 14318 14944 15189
intro 15190
mp 14321 14871 15191
intro 15192
mp 14324 14434 15193
intro 15194
mp 14432 14433 15195
intro 15196
mp 14421 5693 15197
intro 15198
gen 15199
mp 14391 14408 15200
intro 15201
dne 15202
mp 14374 5693 15203
intro 15204
gen 15205
mp 14347 14361 15206
intro 15207
dne 15208
intro 15209
mp 5029 5693 5693
intro 15211
intro 15212
mp 5031 5693 15213
intro 15214
dne 15215
mp 5029 15210 15216
intro 15217
mp 5013 5693 5693
intro 15219
intro 15220
mp 5031 5693 15221
intro 15222
dne 15223
mp 5013 15218 15224
intro 15225
mp 5032 5693 5693
intro 15227
intro 15228
mp 5034 5693 15229
intro 15230
dne 15231
mp 5032 15226 15232
intro 15233
mp 909 5693 5693
intro 15235
intro 15236
mp 5034 5693 15237
intro 15238
dne 15239
mp 909 15234 15240
intro 15241
mp 5035 5693 5693
intro 15243
intro 15244
mp 5037 5693 15245
intro 15246
dne 15247
mp 5035 15242 15248
intro 15249
mp 753 5693 5693
intro 15251
intro 15252
mp 5037 5693 15253
intro 15254
dne 15255
mp 753 15250 15256
intro 15257
mp 5038 15258 5693
mp 14330 5693 15259
intro 15260
gen 15261
mp 5040 5693 15262
intro 15263
dne 15264
mp 14317 5693 15265
intro 15266
gen 15267
mp 5043 5693 15268
intro 15269
dne 15270
intro 15271
gen 15272
gen 15273
mp 5122 14316 15274
intro 15275
= 582 5540
imp 15277 89
all 15278
imp 15279 89
* 1 5540
+ 15281 132
= 117 15282
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
imp 15280 15287
imp 15288 89
= 7 5540
imp 15290 89
all 15291
imp 15292 89
+ 15281 5
= 117 15294
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
imp 15293 15299
imp 15300 89
imp 15301 3465
imp 15289 15302
= 174 9702
imp 15304 89
all 15305
imp 15306 89
+ 14512 17
= 132 15308
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 15307 15313
imp 15314 89
= 7 9702
imp 15316 89
all 15317
imp 15318 89
+ 14512 5
= 132 15320
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
imp 15319 15325
imp 15326 89
imp 15327 109
imp 15315 15328
all 15329
spec 648 51 6325
spec 15330 17 15331
spec 15303 0 15332
mp 4988 15333 5693
mp 909 15334 5693
intro 15335
mp 4988 5693 5693
intro 15337
intro 15338
mp 4990 5693 15339
intro 15340
dne 15341
mp 4988 15336 15342
intro 15343
mp 977 5693 5693
intro 15345
intro 15346
mp 4990 5693 15347
intro 15348
dne 15349
mp 977 15344 15350
intro 15351
mp 4991 5693 5693
intro 15353
intro 15354
mp 4993 5693 15355
intro 15356
dne 15357
mp 4991 15352 15358
intro 15359
mp 4993 5693 15237
intro 15361
dne 15362
mp 909 15360 15363
intro 15364
mp 4994 5693 5693
intro 15366
intro 15367
mp 4996 5693 15368
intro 15369
dne 15370
mp 4994 15365 15371
intro 15372
mp 4996 5693 15253
intro 15374
dne 15375
mp 753 15373 15376
intro 15377
mp 4997 15378 5693
mp 2499 5693 15379
intro 15380
gen 15381
mp 4999 5693 15382
intro 15383
dne 15384
mp 1702 5693 15385
intro 15386
gen 15387
mp 5002 5693 15388
intro 15389
dne 15390
intro 15391
gen 15392
mp 5005 15276 15393
intro 15394
imp 4377 196
+ 895 1
= 15397 17
imp 15398 89
imp 4387 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 4383 15404
imp 15405 89
imp 15396 15406
imp 15407 89
imp 15408 89
all 15409
spec 4522 1 5693
spec 4521 737 15411
= 17 4966
imp 15413 89
all 15414
imp 15415 89
imp 4377 4574
= 4389 117
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
imp 4387 15422
imp 15423 89
imp 4383 15424
imp 15425 89
imp 15417 15426
imp 15427 89
imp 15428 89
all 15429
imp 4860 89
all 15431
imp 15432 89
spec 4608 5 5693
spec 15433 737 15434
= 17 4952
spec 9961 5 5693
+ 5539 51
= 1 15438
= 15438 1
imp 4377 1702
+ 5539 1
= 15442 117
imp 15443 89
imp 4387 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 4383 15449
imp 15450 89
imp 15441 15451
imp 15452 89
imp 4377 2499
+ 9701 1
= 15455 132
imp 15456 89
imp 4387 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 4383 15462
imp 15463 89
imp 15454 15464
imp 15465 89
imp 4377 4547
= 4389 132
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
imp 4387 15472
imp 15473 89
imp 4383 15474
imp 15475 89
imp 15467 15476
imp 15477 89
imp 15478 15443
imp 15466 15479
= 15442 384
imp 15481 89
imp 4387 15482
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
imp 4383 15487
imp 15488 89
imp 15441 15489
imp 15490 89
imp 4377 6220
= 4389 384
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 4387 15497
imp 15498 89
imp 4383 15499
imp 15500 89
imp 15492 15501
imp 15502 89
= 15397 132
imp 15503 15504
imp 15491 15505
all 15506
= 4497 532
imp 15508 89
imp 3000 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
imp 513 15514
imp 15515 89
imp 4496 15516
imp 15517 89
imp 2499 6213
= 4549 532
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
imp 443 15524
imp 15525 89
imp 513 15526
imp 15527 89
imp 15519 15528
imp 15529 89
= 4482 384
imp 15530 15531
imp 15518 15532
all 15533
all 15534
spec 4572 17 5693
spec 15535 737 15536
spec 15507 5 15537
spec 15480 1 15538
mp 15453 15539 5693
mp 15428 15540 5693
= 15438 15442
imp 15478 1612
all 15543
imp 5630 15544
imp 15544 5630
imp 15546 89
imp 15545 15547
spec 4883 17 5693
mp 15545 5693 5693
intro 15550
intro 15551
mp 15548 15549 15552
intro 15553
dne 15554
mp 5630 15555 5693
spec 15543 1 15556
mp 15428 15557 5693
subst 4378 1 51 15558 6521
refl 4952
law 15560
subst 15542 51 1 15559 15561
subst 15440 15397 17 15541 15562
subst 15439 4952 17 15563 15561
mp 15436 15437 15564
intro 15565
mp 9963 5693 15566
intro 15567
gen 15568
mp 15430 15435 15569
intro 15570
dne 15571
mp 15416 5693 15572
intro 15573
gen 15574
mp 15410 15412 15575
intro 15576
dne 15577
intro 15578
mp 4971 5693 15579
subst 4574 5 4966 5693 6445
spec 4964 1 5693
subst 4876 4966 5 15581 15582
mp 3374 5693 15583
intro 15584
gen 15585
mp 4969 5693 15586
intro 15587
dne 15588
intro 15589
mp 4972 15580 15590
intro 15591
gen 15592
mp 4976 15395 15593
intro 15594
spec 4958 1 5693
imp 4963 4957
imp 4957 4963
imp 15598 89
imp 15597 15599
spec 4417 4966 5693
mp 15597 5693 5693
intro 15602
intro 15603
mp 15600 15601 15604
intro 15605
dne 15606
mp 4963 15607 5693
mp 4957 15596 15608
intro 15609
gen 15610
mp 4965 15595 15611
intro 15612
= 4388 15438
imp 15614 89
spec 4955 5 5693
spec 15615 1 15616
mp 4953 15617 5693
mp 89 5693 15618
intro 15619
gen 15620
mp 4955 5693 15621
intro 15622
dne 15623
intro 15624
gen 15625
mp 4959 15613 15626
intro 15627
imp 209 89
s 15438
+ 15630 1
= 15631 15438
imp 15632 89
all 15633
imp 15634 89
spec 186 4952 5693
+ 15438 1
= 15637 15438
imp 15638 89
all 15639
imp 15640 89
+ 9701 51
s 15642
+ 15643 1
= 15644 15642
imp 15645 89
all 15646
imp 15647 89
+ 15642 1
= 15649 5
imp 15650 89
all 15651
imp 15652 89
= 15644 5
imp 15654 89
all 15655
imp 15656 89
imp 15653 15657
imp 15648 15658
+ 9781 51
s 15660
+ 15661 1
= 15662 17
imp 15663 89
all 15664
imp 15665 89
= 15662 5
imp 15667 89
all 15668
imp 15669 89
imp 113 15670
imp 15666 15671
all 15672
s 4952
spec 130 15674 5693
spec 15673 4952 15675
spec 15659 4952 15676
+ 10287 1
= 15678 15438
imp 15679 89
all 15680
imp 15681 89
= 15631 10287
imp 15683 89
all 15684
imp 15685 89
= 15644 11590
imp 15687 89
all 15688
imp 15689 89
+ 11590 1
= 15691 5
imp 15692 89
all 15693
imp 15694 89
imp 15695 15657
imp 15690 15696
spec 15673 10632 15675
spec 15697 4952 15698
= 15674 10632
= 15630 1
imp 15701 15657
spec 115 15674 5693
spec 15702 10632 15703
+ 51 10724
= 1 10287
= 10287 1
= 11768 1
= 11772 1
= 11776 236
+ 17 236
+ 51 25
= 15711 15712
all 8908
spec 34 5 5693
spec 15714 51 15715
spec 15713 5 15716
refl 10643
law 15718
subst 15710 10642 10724 15717 15719
+ 11767 1
= 15721 15712
spec 8968 5 8969
spec 15722 8964 15723
subst 15709 10643 15705 15720 15724
= 11790 1
= 11794 15721
= 11789 1
= 11798 1
= 11801 236
spec 56 5 5693
refl 10664
law 15732
subst 15730 739 5 15731 15733
= 11798 9240
refl 10661
law 15736
subst 15735 10566 51 10571 15737
subst 15729 10664 8964 15734 15738
spec 10674 5 10675
subst 15728 10661 8964 15739 15740
refl 10657
law 15742
subst 15727 10653 8964 15741 15743
+ 1 11789
= 11790 15745
refl 10654
law 15747
subst 15746 10653 8964 15741 15748
subst 15726 10657 10639 15744 15749
spec 9666 8964 9667
subst 15708 10654 10639 15750 15751
subst 15708 10639 15705 15725 15752
= 11826 9648
= 25 42
spec 15 5 5693
spec 15755 51 15756
= 1 3872
= 3872 1
= 11834 198
add0 5
law 15761
refl 10698
law 15763
subst 15760 10697 5 15762 15764
addS 5 0
law 15766
subst 15759 10698 6 15765 15767
refl 4941
law 15769
subst 15758 4941 6 15768 15770
subst 12405 4941 8964 15757 15771
refl 10691
law 15773
subst 15754 6 8964 15772 15774
= 10287 3747
refl 10632
law 15777
subst 15776 737 9647 9683 15778
subst 15707 10691 10636 15775 15779
subst 15707 10636 15705 15753 15780
subst 15706 10632 15705 15781 15778
= 11861 1
= 11867 236
= 11866 1
= 11872 25
refl 9992
law 15787
subst 15786 4941 8964 15757 15788
+ 11762 1
+ 17 25
= 15790 15791
= 164 8906
all 15793
spec 23 5 5693
spec 15794 5 15795
spec 15792 51 15796
subst 15785 9992 10642 15789 15797
subst 15785 10642 10724 15717 15798
refl 10728
law 15800
subst 15784 9987 10724 15799 15801
+ 11763 1
+ 51 15790
= 15803 15804
spec 8968 9986 8969
spec 15805 51 15806
subst 15783 10728 15705 15802 15807
s 10724
= 1 11861
= 11897 198
add0 10724
law 15812
refl 10744
law 15814
subst 15811 10743 10724 15813 15815
addS 10724 0
law 15817
subst 15783 10744 15809 15816 15818
refl 10725
law 15820
subst 15810 10725 15809 15819 15821
= 15630 198
= 15438 9178
= 5539 1
= 11934 1
= 11937 1
= 11940 25
refl 9655
law 15829
subst 15828 739 5 15731 15830
= 11937 9240
refl 9652
law 15833
subst 15832 739 5 15731 15834
subst 15827 9655 9986 15831 15835
spec 9666 5 9667
subst 15826 9652 9986 15836 15837
* 1 17
= 5539 15839
refl 895
law 15841
subst 15840 737 9647 9683 15842
subst 15825 9649 9986 15838 15843
subst 15824 895 9986 15844 15561
subst 15440 9987 10724 15799 15845
refl 15674
law 15847
subst 15823 4952 10724 15846 15848
subst 15701 15809 10725 15822 15849
subst 15701 10725 15705 15808 15850
subst 15701 15705 10632 15782 15851
mp 15700 15704 15852
mp 15686 15699 15853
= 15397 15438
imp 15855 89
all 15856
imp 15857 89
= 15678 895
imp 15859 89
all 15860
imp 15861 89
= 15691 5539
imp 15863 89
all 15864
imp 15865 89
= 15442 5
imp 15867 89
all 15868
imp 15869 89
imp 15870 15695
imp 15866 15871
+ 11416 1
= 15873 17
imp 15874 89
all 15875
imp 15876 89
= 15873 5
imp 15878 89
all 15879
imp 15880 89
imp 113 15881
imp 15877 15882
all 15883
spec 130 10632 5693
spec 15884 4388 15885
spec 15872 4952 15886
= 738 737
imp 15888 89
all 15889
imp 15890 89
= 685 5
imp 15892 89
all 15893
imp 15894 89
= 15691 895
imp 15896 89
all 15897
imp 15898 89
imp 15895 15899
imp 15891 15900
= 15442 895
imp 15902 89
all 15903
imp 15904 89
imp 113 15905
imp 15891 15906
all 15907
= 738 117
imp 15909 89
all 15910
imp 15911 89
= 15442 153
imp 15913 89
all 15914
imp 15915 89
imp 113 15916
imp 15912 15917
all 15918
all 15919
spec 162 737 5693
spec 15920 737 15921
spec 15908 6 15922
spec 15901 1 15923
spec 97 737 5693
mp 15891 15924 15925
spec 579 1 5693
spec 578 5 15927
mp 15629 15928 5693
mp 191 15926 15929
mp 15862 15887 15930
imp 9646 15870
spec 115 4388 5693
spec 15932 4952 15933
mp 4953 15934 5693
mp 15858 15931 15935
mp 15682 15854 15936
mp 15635 15677 15937
spec 97 4952 5693
mp 15641 15938 15939
mp 15635 15636 15940
mp 89 5693 15941
intro 15942
+ 5540 1
= 15944 5539
imp 15945 89
all 15946
imp 15947 89
spec 186 895 5693
= 15442 5539
imp 15950 89
all 15951
imp 15952 89
+ 9702 1
= 15954 9701
imp 15955 89
all 15956
imp 15957 89
= 15455 5
imp 15959 89
all 15960
imp 15961 89
= 15954 5
imp 15963 89
all 15964
imp 15965 89
imp 15962 15966
imp 15958 15967
+ 9782 1
= 15969 17
imp 15970 89
all 15971
imp 15972 89
= 15969 5
imp 15974 89
all 15975
imp 15976 89
imp 113 15977
imp 15973 15978
all 15979
spec 130 896 5693
spec 15980 895 15981
spec 15968 895 15982
= 15397 5539
imp 15984 89
all 15985
imp 15986 89
= 15944 895
imp 15988 89
all 15989
imp 15990 89
= 15954 5539
imp 15992 89
all 15993
imp 15994 89
imp 15870 15966
imp 15995 15996
spec 15980 4388 15981
spec 15997 895 15998
= 896 4388
= 5540 1
imp 16001 15966
spec 115 896 5693
spec 16002 4388 16003
subst 9645 4388 4952 5693 9685
subst 15439 4952 10724 15846 15561
s 9986
= 1 11866
= 11917 198
add0 9986
law 16010
refl 10011
law 16012
subst 16009 10010 9986 16011 16013
addS 9986 0
law 16015
subst 15785 10011 16007 16014 16016
refl 9987
law 16018
subst 16008 9987 16007 16017 16019
= 5540 198
refl 896
law 16022
subst 16021 895 9986 15844 16023
subst 16001 16007 9987 16020 16024
subst 16001 9987 10724 15799 16025
subst 16001 10724 4952 16006 16026
subst 16001 4952 4388 16005 16027
mp 16000 16004 16028
mp 15991 15999 16029
spec 15908 1 15922
spec 15907 5 16031
mp 15891 16032 15925
mp 209 16033 5693
mp 15987 16030 16034
mp 15948 15983 16035
spec 97 895 5693
mp 15953 16036 16037
mp 15948 15949 16038
mp 89 5693 16039
intro 16040
mp 15629 15943 16041
intro 16042
dne 16043
intro 16044
gen 16045
gen 16046
mp 4956 15628 16047
intro 16048
imp 4408 4888
imp 4888 4408
imp 16051 89
imp 16050 16052
imp 16053 89
imp 4945 16054
imp 16054 4945
imp 16056 89
imp 16055 16057
spec 4939 1 5693
spec 4938 51 16059
mp 16055 5693 5693
intro 16061
intro 16062
mp 16058 16060 16063
intro 16064
dne 16065
mp 4945 16066 5693
mp 16050 5693 5693
intro 16068
intro 16069
mp 16053 16067 16070
intro 16071
dne 16072
mp 4408 16073 5693
mp 4888 5693 16074
intro 16075
intro 16076
mp 4946 5693 16077
mp 16056 5693 5693
intro 16079
intro 16080
mp 16058 16060 16081
intro 16082
dne 16083
mp 4408 5693 5693
intro 16085
dne 16086
intro 16087
mp 16050 5693 16088
mp 4888 5693 5693
intro 16090
dne 16091
intro 16092
mp 16051 16089 16093
intro 16094
mp 16054 16084 16095
intro 16096
mp 4947 16078 16097
intro 16098
gen 16099
mp 4951 16049 16100
intro 16101
+ 132 895
= 16103 4891
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 5629 4408
imp 4408 5629
imp 16112 89
imp 16111 16113
imp 16114 89
imp 16110 16115
imp 16115 16110
imp 16117 89
imp 16116 16118
imp 16119 89
spec 4909 5 5693
spec 16120 1 16121
mp 4904 5693 5693
intro 16123
intro 16124
mp 4907 16122 16125
intro 16126
dne 16127
+ 2287 895
+ 11762 4388
= 16129 16130
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
+ 138 895
+ 2287 4388
= 16138 16139
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
+ 117 4388
= 16103 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 16146 16154
+ 384 17
+ 16156 895
= 16157 16139
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
+ 384 895
= 16165 16147
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 16164 16172
all 16173
all 16155
all 16175
spec 4923 737 5693
spec 16176 5 16177
spec 16174 1 16178
spec 16155 1 16179
+ 0 895
= 16181 16130
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
all 16186
imp 16187 89
+ 0 4388
= 16129 16189
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
all 16194
imp 16195 89
+ 1164 895
= 16197 16189
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
= 16181 4891
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
= 16197 4891
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 16211 16218
imp 16204 16219
+ 1926 895
= 16221 16147
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
= 16221 4891
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 4898 16235
imp 16228 16236
all 16237
imp 4898 16110
imp 16154 16239
all 16240
all 16241
spec 4711 737 5693
spec 16242 8 16243
spec 16238 0 16244
spec 16220 2491 16245
= 4388 18
imp 16247 89
all 16248
imp 16249 89
+ 17 895
= 16251 16189
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 4412 16258
spec 4647 737 5693
spec 16259 8 16260
imp 4933 16250
imp 16250 4933
imp 16263 89
imp 16262 16264
spec 4417 8 5693
mp 16262 5693 5693
intro 16267
intro 16268
mp 16265 16266 16269
intro 16270
dne 16271
mp 4933 16272 5693
mp 16250 16261 16273
mp 16196 16246 16274
+ 11762 895
= 16276 16189
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
all 16281
imp 16282 89
+ 11862 895
= 16284 4891
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
+ 11862 4388
= 16251 16292
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16291 16299
= 16251 16147
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 4898 16307
all 16308
spec 4480 737 5693
spec 16309 2491 16310
spec 16300 0 16311
= 4388 9986
imp 16313 89
all 16314
imp 16315 89
spec 16259 2491 16260
= 9986 2491
imp 16318 89
all 16319
imp 16320 89
imp 16321 16316
imp 16316 16321
imp 16323 89
imp 16322 16324
spec 4417 2491 5693
mp 16322 5693 5693
intro 16327
intro 16328
mp 16325 16326 16329
intro 16330
dne 16331
= 2491 2491
spec 16319 1 5693
refl 2491
law 16335
mp 16333 16334 16336
intro 16337
mp 16321 16332 16338
mp 16316 16317 16339
mp 16283 16312 16340
mp 16188 16275 16341
mp 16137 16180 16342
mp 4898 16128 16343
intro 16344
mp 4934 5693 16345
mp 16263 5693 5693
intro 16347
intro 16348
mp 16265 16266 16349
intro 16350
dne 16351
imp 16258 4412
spec 4456 737 5693
spec 16353 8 16354
= 16197 16292
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
all 16360
imp 16361 89
imp 16291 16218
imp 16362 16363
spec 16238 2491 16244
spec 16364 0 16365
imp 16154 16146
imp 16172 16164
all 16368
all 16367
all 16370
spec 4928 737 5693
spec 16371 5 16372
spec 16369 1 16373
spec 16367 1 16374
mp 4905 5693 5693
intro 16376
intro 16377
mp 4907 16122 16378
intro 16379
dne 16380
mp 4903 16381 5693
mp 4898 16375 16382
mp 16137 16366 16383
mp 16283 16384 16340
mp 16196 16355 16385
mp 16250 16352 16386
intro 16387
mp 4935 16346 16388
intro 16389
gen 16390
gen 16391
mp 4940 16102 16392
intro 16393
+ 1303 4771
+ 1164 4773
= 16395 16396
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
* 539 5
+ 6204 16404
* 539 1
+ 1926 16406
= 16405 16407
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
* 532 17
+ 1303 16415
= 16416 16396
imp 16417 89
all 16418
imp 16419 89
spec 16412 5 5693
spec 16418 1 5693
= 16416 1
+ 4627 17
+ 384 16415
+ 16425 117
= 16426 1
+ 4628 17
+ 132 4771
+ 16429 117
= 16430 1
* 1 384
+ 16432 4617
+ 1164 4771
= 1 16434
= 16434 1
+ 4617 16432
* 5 532
+ 1077 16438
= 16439 1
+ 16432 117
+ 17 16441
+ 16438 1
+ 117 16443
+ 16438 118
= 16444 16445
spec 8899 16432 8900
spec 16446 117 16447
+ 117 16432
+ 17 16449
+ 132 16438
+ 117 16451
= 16452 118
spec 12485 16432 12486
refl 16450
law 16455
subst 16453 16449 16441 16454 16456
+ 1077 1
+ 117 133
= 16458 16459
spec 8952 117 8953
spec 16460 16432 16461
subst 16440 16450 16442 16457 16462
subst 16440 16442 16433 16448 16463
+ 1077 4771
= 16465 16458
* 1 532
= 4773 16467
spec 66 384 5693
spec 16468 1 16469
refl 4619
law 16471
subst 16466 4618 16432 16470 16472
+ 1 4771
= 16434 16474
spec 12485 17 12486
refl 4912
law 16477
subst 16475 2287 4617 16476 16478
subst 16436 4619 16437 16473 16479
subst 16436 16437 16433 16464 16480
subst 16435 4912 16433 16481 16478
+ 16441 17
+ 16438 132
+ 16484 117
= 16485 1
+ 16432 2287
+ 16438 1164
= 16488 16443
refl 16487
law 16490
subst 16489 2287 4617 16476 16491
+ 16484 1
+ 16438 133
= 16493 16494
* 17 539
+ 16496 5
+ 16497 1
+ 16496 8
= 16498 16499
all 16500
spec 23 16432 5693
spec 16501 117 16502
spec 16495 17 16503
subst 16486 16487 16433 16492 16504
= 16430 6217
= 16429 1
= 16429 133
refl 4628
law 16509
subst 16508 4618 16432 16470 16510
subst 16507 16449 16441 16454 16511
refl 16428
law 16513
subst 16506 4628 16441 16512 16514
subst 16431 16483 16433 16505 16515
subst 16431 16433 4912 16482 16516
= 16426 6217
refl 16424
law 16519
subst 16518 4627 4628 5693 16520
subst 16427 16428 4912 16517 16521
* 5 384
+ 16523 4614
= 1 16426
+ 16523 132
+ 16526 17
* 17 532
+ 16528 384
+ 16529 117
= 16530 1
+ 16523 138
+ 16528 1303
+ 16528 1
= 16533 16534
+ 1 384
= 2378 16536
spec 15 132 5693
spec 16537 17 16538
refl 16532
law 16540
subst 16535 138 4614 16539 16541
+ 16529 1
+ 16528 2378
= 16543 16544
* 117 539
+ 16546 5
+ 16547 1
+ 16546 8
= 16548 16549
all 16550
spec 23 16523 5693
spec 16551 132 16552
spec 16545 17 16553
subst 16531 16532 16524 16542 16554
= 16425 1
+ 132 16523
spec 16537 16523 16538
= 16425 2378
spec 16468 5 16469
refl 4627
law 16561
subst 16559 4615 16523 16560 16562
subst 16556 16557 16526 16558 16563
subst 16518 4627 16526 16564 16520
subst 16427 16527 16524 16555 16565
subst 16525 16424 16524 16566 16520
+ 4614 16523
+ 13583 16528
= 16569 1
+ 17 16526
+ 117 16534
+ 16528 118
= 16572 16573
spec 8899 16523 8900
spec 16574 132 16575
+ 17 16557
+ 384 16528
+ 117 16578
= 16579 118
refl 16577
law 16581
subst 16580 16557 16526 16558 16582
+ 13583 1
+ 117 2378
= 16584 16585
spec 8952 132 8953
spec 16586 16523 16587
subst 16570 16577 16571 16583 16588
subst 16570 16571 16524 16576 16589
+ 13583 16415
= 16591 16584
refl 4616
law 16593
subst 16592 4615 16523 16560 16594
+ 1 16415
= 16416 16596
refl 4911
law 16598
subst 16597 138 4614 16539 16599
subst 16423 4616 16568 16595 16600
subst 16423 16568 16524 16590 16601
subst 16423 16524 16424 16567 16602
subst 16423 16424 4912 16522 16603
mp 4913 16422 16604
intro 16605
mp 16420 16421 16606
intro 16607
mp 16414 5693 16608
intro 16609
gen 16610
mp 4631 5693 16611
intro 16612
dne 16613
mp 16403 5693 16614
intro 16615
gen 16616
mp 4634 5693 16617
intro 16618
dne 16619
intro 16620
gen 16621
gen 16622
gen 16623
gen 16624
mp 4929 16394 16625
intro 16626
+ 532 16404
+ 384 16406
= 16628 16629
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
= 16425 4774
imp 16637 89
all 16638
imp 16639 89
spec 16634 5 5693
spec 16638 1 5693
+ 17 4627
+ 17 4628
= 16643 16644
+ 1 16425
+ 1 16429
= 16646 16647
= 16425 16429
imp 16648 16649
* 539 117
+ 532 16651
+ 1 16652
= 16653 13
= 16652 5
imp 16654 16655
all 16656
spec 46 4627 5693
spec 16657 4628 16658
spec 16650 17 16659
+ 117 16425
= 16661 1
+ 117 16429
= 1 16663
= 16663 1
= 16663 118
refl 16644
law 16667
subst 16666 4628 16441 16512 16668
subst 16665 16442 16433 16448 16669
subst 16664 16644 16433 16670 16668
subst 16436 16433 16644 16671 16481
subst 16423 4912 16644 16672 5693
= 1 16416
subst 16674 4911 16524 16602 16599
= 16661 118
refl 16643
law 16677
subst 16676 4627 16526 16564 16678
subst 16662 16571 16524 16576 16679
subst 16662 16524 4911 16675 16680
subst 16662 4911 16644 16673 16681
mp 16645 16660 16682
mp 4629 16642 16683
intro 16684
mp 16640 16641 16685
intro 16686
mp 16636 5693 16687
intro 16688
gen 16689
mp 4915 5693 16690
intro 16691
dne 16692
mp 4781 5693 16693
intro 16694
gen 16695
mp 4918 5693 16696
intro 16697
dne 16698
intro 16699
gen 16700
gen 16701
gen 16702
gen 16703
mp 4924 16627 16704
intro 16705
spec 4417 1 5693
mp 4414 5693 5693
intro 16708
intro 16709
mp 4416 16707 16710
intro 16711
dne 16712
spec 16353 1 16354
= 4890 16189
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
+ 132 4388
= 4890 16722
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16110 4898
imp 16729 16730
spec 16242 1 16243
spec 16241 5 16732
spec 16731 0 16733
= 16251 16722
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
all 16739
imp 16740 89
imp 16110 16741
spec 16309 5 16310
spec 16742 1 16743
mp 4898 16744 5693
mp 16307 16734 16745
= 4388 17
imp 16747 89
all 16748
imp 16749 89
spec 16259 5 16260
imp 3372 16750
imp 16750 3372
imp 16753 89
imp 16752 16754
spec 4417 5 5693
mp 16752 5693 5693
intro 16757
intro 16758
mp 16755 16756 16759
intro 16760
dne 16761
mp 3372 16762 5693
mp 16750 16751 16763
mp 16721 16746 16764
mp 16258 16714 16765
mp 4412 16713 16766
intro 16767
mp 4899 5693 16768
mp 16753 5693 5693
intro 16770
intro 16771
mp 16755 16756 16772
intro 16773
dne 16774
spec 16353 5 16354
= 16165 4891
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 4898 16783
imp 16172 16784
all 16785
spec 16242 5 16243
spec 16786 1 16787
spec 16240 0 16788
spec 16309 1 16310
spec 16308 5 16790
mp 16307 16791 16745
mp 4898 16789 16792
spec 16259 1 16260
mp 4413 5693 5693
intro 16795
intro 16796
mp 4416 16707 16797
intro 16798
dne 16799
mp 4408 16800 5693
mp 4412 16794 16801
mp 16258 16793 16802
mp 16721 16776 16803
mp 16750 16775 16804
intro 16805
mp 4900 16769 16806
intro 16807
intro 16808
mp 4904 5693 16809
+ 51 895
= 16811 4891
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
+ 51 4388
= 4890 16819
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
= 16103 16819
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16818 16110
imp 16833 16834
spec 16786 51 16787
spec 16835 1 16836
spec 16308 17 16790
+ 384 4388
= 16251 16839
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
all 16844
imp 16845 89
imp 15478 16846
imp 1702 6220
= 4576 384
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
imp 399 16853
imp 16854 89
imp 245 16855
imp 16856 89
imp 16848 16857
imp 16858 89
+ 532 258
= 4442 16860
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16859 16867
all 16868
spec 4598 17 5693
spec 16869 737 16870
spec 16847 1 16871
mp 15428 16872 5693
mp 16741 16838 16873
subst 16783 1 51 15558 16874
mp 16833 5693 16875
intro 16876
gen 16877
mp 15430 15435 16878
intro 16879
dne 16880
mp 16826 16837 16881
= 16251 16819
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
all 16887
imp 16888 89
spec 16308 51 16790
imp 4400 89
all 16891
spec 4608 1 5693
spec 4607 737 16893
imp 15428 1612
all 16895
imp 3374 16896
imp 16896 3374
imp 16898 89
imp 16897 16899
spec 4883 5 5693
mp 16897 5693 5693
intro 16902
intro 16903
mp 16900 16901 16904
intro 16905
dne 16906
imp 5629 3372
imp 3372 5629
imp 16909 89
imp 16908 16910
mp 16909 5693 5693
intro 16912
intro 16913
mp 16911 5693 16914
intro 16915
dne 16916
mp 3372 16917 5693
mp 5629 5693 16918
intro 16919
mp 3374 16907 16920
spec 16895 1 16921
mp 4400 16922 5693
imp 15428 16741
+ 384 258
= 4442 16925
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 4860 16932
all 16933
spec 4598 5 5693
spec 16934 737 16935
spec 16924 1 16936
mp 4400 16937 5693
mp 16307 16791 16938
subst 16110 1 51 16923 16939
mp 16826 5693 16940
intro 16941
gen 16942
mp 16892 16894 16943
intro 16944
dne 16945
mp 16889 16890 16946
mp 16818 16882 16947
mp 4898 5693 16948
intro 16949
= 16103 16189
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
imp 16211 16110
imp 16957 16958
spec 16786 0 16787
spec 16959 1 16960
mp 16721 16961 16764
spec 16308 0 16790
mp 4899 5693 5693
intro 16964
intro 16965
mp 4902 5693 16966
intro 16967
dne 16968
mp 3372 16969 5693
mp 4408 16800 16970
mp 4412 16794 16971
mp 16258 16963 16972
mp 16211 16962 16973
mp 4898 5693 16974
intro 16975
mp 3374 16950 16976
intro 16977
dne 16978
intro 16979
mp 4905 16810 16980
intro 16981
gen 16982
gen 16983
mp 4910 16706 16984
intro 16985
imp 4377 1612
= 4389 51
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 4387 16992
imp 16993 89
imp 4383 16994
imp 16995 89
imp 16987 16996
imp 16997 89
imp 16998 1612
all 16999
imp 4889 17000
imp 17000 4889
imp 17002 89
imp 17001 17003
spec 4883 51 5693
mp 17002 5693 5693
intro 17006
intro 17007
mp 17004 17005 17008
intro 17009
dne 17010
= 16811 16819
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
+ 51 69
+ 51 70
= 17019 17020
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
= 738 5
imp 17028 89
all 17029
imp 17030 89
imp 1702 1612
= 4576 51
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
imp 399 17037
imp 17038 89
imp 245 17039
imp 17040 89
imp 17032 17041
imp 17042 89
imp 17043 1612
all 17044
imp 17031 17045
imp 17027 17046
= 17019 4841
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 17043 4574
all 17055
imp 191 17056
imp 17054 17057
all 17058
spec 4866 51 5693
spec 17059 51 17060
spec 17047 737 17061
= 16251 4891
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
spec 4721 737 5693
spec 17069 51 17070
mp 17018 17062 17071
+ 737 0
= 17073 737
spec 15889 0 5693
= 17073 1
= 1 737
refl 737
law 17078
subst 17077 737 9647 9683 17079
+ 9647 0
add0 9647
law 17082
= 17073 8980
refl 17073
law 17085
subst 17084 737 9647 9683 17086
subst 17076 17081 9647 17083 17087
subst 17076 9647 737 17080 17088
mp 17074 17075 17089
intro 17090
mp 15891 17072 17091
mp 17000 17011 17092
mp 4889 16986 17093
intro 17094
imp 15428 4401
spec 4403 5 5693
spec 17096 1 17097
mp 4400 17098 5693
imp 196 16750
imp 16750 196
imp 17101 89
imp 17100 17102
= 4388 117
imp 17104 89
all 17105
imp 17106 89
imp 196 17107
imp 17107 196
imp 17109 89
imp 17108 17110
imp 17111 89
imp 15428 17112
= 70 132
imp 17114 89
all 17115
imp 17116 89
imp 196 17117
imp 17117 196
imp 17119 89
imp 17118 17120
imp 17121 89
imp 4860 17122
all 17123
spec 4838 5 5693
spec 17124 737 17125
spec 17113 1 17126
mp 4400 17127 5693
mp 17100 5693 5693
intro 17129
intro 17130
mp 17103 17128 17131
intro 17132
dne 17133
mp 196 17134 5693
mp 16750 16775 17135
mp 3372 5693 17136
intro 17137
mp 197 17099 17138
intro 17139
gen 17140
intro 17141
mp 4879 5693 17142
= 0 51
= 236 51
imp 17145 89
all 17146
imp 17147 89
= 0 1
imp 17149 89
imp 249 17150
spec 194 0 5693
spec 17151 51 17152
spec 240 0 5693
mp 17148 17153 17154
spec 16895 1 5693
mp 4400 17156 5693
imp 15428 196
all 17158
imp 3372 17159
imp 17159 3372
imp 17161 89
imp 17160 17162
spec 4874 5 5693
mp 17160 5693 5693
intro 17165
intro 17166
mp 17163 17164 17167
intro 17168
dne 17169
mp 3372 17170 5693
spec 17158 1 17171
mp 4400 17172 5693
subst 4378 1 0 17173 6521
subst 17149 1 51 17157 17174
mp 17144 17155 17175
mp 89 5693 17176
intro 17177
gen 17178
mp 16892 16894 17179
intro 17180
dne 17181
intro 17182
intro 17183
mp 4880 17143 17184
intro 17185
gen 17186
mp 4884 17095 17187
intro 17188
+ 117 69
+ 0 70
= 17190 17191
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 4587 196
all 17199
imp 249 17200
imp 17198 17201
spec 4866 1 5693
spec 4865 0 17203
spec 17202 737 17204
mp 16258 17205 16802
= 9647 737
spec 4381 51 5693
mp 17207 17208 17080
intro 17209
mp 4383 17206 17210
intro 17211
mp 4870 5693 17212
spec 17158 1 5693
mp 4400 17214 5693
subst 16110 1 0 17215 16939
mp 16721 5693 17216
intro 17217
gen 17218
mp 16892 16894 17219
intro 17220
dne 17221
mp 16258 16714 17222
mp 4412 16713 17223
intro 17224
mp 4871 17213 17225
intro 17226
gen 17227
mp 4875 17189 17228
intro 17229
= 174 132
imp 17231 89
all 17232
imp 17233 89
imp 3000 109
imp 17234 17235
imp 4699 17236
all 17237
spec 4689 5 5693
spec 17238 1 17239
spec 4687 17 17240
+ 384 153
= 17242 4588
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
+ 532 4460
= 4459 17250
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
+ 532 4458
= 17258 4461
imp 17259 89
all 17260
imp 17261 89
imp 17262 89
all 17263
imp 17264 89
imp 17265 4468
imp 17257 17266
+ 117 4773
= 16429 17268
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
+ 117 4771
+ 17 4773
= 17276 17277
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
= 16429 17277
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17284 17291
imp 17275 17292
all 17293
all 17294
spec 4711 5 5693
spec 17295 1 17296
spec 4709 117 17297
spec 17267 17 17298
imp 2499 6220
= 4549 384
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
imp 443 17305
imp 17306 89
imp 513 17307
imp 17308 89
imp 17300 17309
imp 17310 89
= 4469 17250
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
all 17316
imp 17317 89
imp 17311 17318
imp 1702 6213
= 4576 532
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
imp 399 17325
imp 17326 89
imp 245 17327
imp 17328 89
imp 17320 17329
imp 17330 89
+ 539 258
= 4442 17332
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
imp 17331 17339
all 17340
spec 4598 117 5693
spec 17341 5 17342
spec 17319 1 17343
mp 4860 17344 5693
mp 16932 17299 17345
mp 17249 17346 5693
mp 4595 17241 17347
mp 4857 5693 5693
intro 17349
intro 17350
mp 4859 5693 17351
intro 17352
dne 17353
= 236 303
imp 17355 89
all 17356
imp 17357 89
= 236 581
imp 17359 89
all 17360
imp 17361 89
= 582 5
imp 17363 89
all 17364
imp 17365 89
imp 17366 249
imp 17362 17367
imp 113 249
imp 245 17369
all 17370
spec 130 51 5693
spec 17371 173 17372
spec 17368 5 17373
= 2 117
imp 17375 89
all 17376
imp 17377 89
imp 102 240
spec 180 0 5693
spec 17379 17 17380
spec 102 17 5693
mp 17378 17381 17382
mp 17358 17374 17383
mp 1971 17384 5693
mp 245 17354 17385
mp 399 5693 5693
intro 17387
intro 17388
mp 4855 17386 17389
intro 17390
dne 17391
mp 399 17348 17392
mp 1971 17393 5693
intro 17394
gen 17395
intro 17396
intro 17397
gen 17398
gen 17399
gen 17400
mp 4867 17230 17401
intro 17402
+ 132 153
= 17404 4443
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
+ 0 4460
= 4469 17412
imp 17413 89
all 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 17419 4431
spec 4456 5 5693
spec 17420 17 17421
+ 384 4458
= 17423 4461
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
+ 17 4615
= 17431 4628
imp 17432 89
all 17433
imp 17434 89
imp 17435 89
all 17436
imp 17437 89
imp 4699 17438
all 17439
spec 4480 5 5693
spec 17440 1 17441
spec 4478 17 17442
+ 384 4460
= 4469 17444
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
imp 4560 17451
spec 16869 5 16870
spec 17452 1 17453
mp 4587 17454 5693
mp 4595 17443 17455
subst 17430 1 0 5693 17456
mp 17411 17422 17457
intro 17458
mp 4831 5693 17459
imp 2499 196
= 4549 0
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
imp 443 17466
imp 17467 89
imp 513 17468
imp 17469 89
imp 17461 17470
imp 17471 89
imp 17472 89
all 17473
imp 4823 89
all 17475
imp 17476 89
spec 4608 0 5693
spec 17477 5 17478
imp 3467 196
+ 4460 5
= 17481 0
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
imp 3000 17486
imp 17487 89
imp 379 17488
imp 17489 89
imp 17480 17490
imp 17491 89
imp 17492 196
spec 4825 17 5693
spec 17493 1 17494
mp 17472 17495 5693
= 17423 17412
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17503 109
imp 109 17503
imp 17505 89
imp 17504 17506
= 17 132
imp 3467 17508
+ 4460 117
= 17510 384
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
imp 2151 17515
imp 17516 89
imp 379 17517
imp 17518 89
imp 17509 17519
imp 17520 89
+ 532 4615
+ 0 4618
= 17522 17523
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 17530 2496
imp 2496 17530
imp 17532 89
imp 17531 17533
imp 17534 89
imp 17492 17535
imp 17521 17536
= 5 384
imp 1372 17538
= 4746 532
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 531 17544
imp 17545 89
imp 4745 17546
imp 17547 89
imp 17539 17548
imp 17549 89
imp 1372 196
= 4759 0
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
imp 2376 17556
imp 17557 89
imp 4745 17558
imp 17559 89
imp 17551 17560
imp 17561 89
+ 539 4771
+ 0 4773
= 17563 17564
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
imp 17571 109
imp 109 17571
imp 17573 89
imp 17572 17574
imp 17575 89
imp 17562 17576
imp 17550 17577
all 17578
= 5 532
imp 6244 17580
= 236 532
imp 17582 89
all 17583
imp 17584 89
+ 4773 17
= 17586 539
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
imp 703 17591
imp 17592 89
imp 17585 17593
imp 17594 89
imp 17581 17595
imp 17596 89
imp 6244 4574
+ 4773 5
= 17599 117
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
imp 3197 17604
imp 17605 89
imp 17585 17606
imp 17607 89
imp 17598 17608
imp 17609 89
+ 710 16404
+ 132 16406
= 17611 17612
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
imp 17619 109
imp 109 17619
imp 17621 89
imp 17620 17622
imp 17623 89
imp 17610 17624
imp 17597 17625
all 17626
all 17627
= 532 0
imp 17629 4740
= 236 539
imp 17631 89
all 17632
imp 17633 89
+ 16406 17
= 17635 132
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
imp 1629 17640
imp 17641 89
imp 17634 17642
imp 17643 89
imp 17630 17644
imp 17645 89
imp 17629 4574
+ 16406 5
= 17648 117
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
imp 3099 17653
imp 17654 89
imp 17634 17655
imp 17656 89
imp 17647 17657
imp 17658 89
* 710 5
+ 384 17660
* 710 1
+ 132 17662
= 17661 17663
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 17670 109
imp 109 17670
imp 17672 89
imp 17671 17673
imp 17674 89
imp 17659 17675
imp 17646 17676
all 17677
all 17678
all 17679
spec 4792 17 5693
spec 17680 117 17681
spec 17628 0 17682
spec 17579 5 17683
spec 17537 1 17684
mp 4806 17685 5693
mp 17472 17686 5693
mp 17504 5693 5693
intro 17688
intro 17689
mp 17507 17687 17690
intro 17691
dne 17692
= 258 132
imp 17694 89
all 17695
imp 17696 89
= 4460 5
imp 17698 89
all 17699
imp 17700 89
= 17431 17523
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17701 17708
spec 4647 17 5693
spec 17709 117 17710
mp 17697 17711 5693
mp 17503 17693 17712
subst 2496 1 0 17496 17713
mp 1702 5693 17714
intro 17715
gen 17716
mp 17474 17479 17717
intro 17718
dne 17719
intro 17720
mp 4832 17460 17721
intro 17722
intro 17723
gen 17724
gen 17725
gen 17726
mp 4839 17403 17727
intro 17728
imp 1702 1162
+ 70 0
= 17731 0
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
imp 245 17736
imp 17737 89
imp 245 17738
imp 17739 89
imp 17730 17740
imp 17741 89
= 4795 0
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 816 17747
imp 17748 89
imp 513 17749
imp 17750 89
imp 4496 17751
imp 17752 89
imp 17472 109
imp 17753 17754
imp 3467 1702
+ 4460 17
= 17757 0
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
imp 17234 17762
imp 17763 89
imp 379 17764
imp 17765 89
imp 17756 17766
imp 17767 89
imp 17492 109
imp 17768 17769
all 17770
all 17755
all 17772
spec 4811 0 5693
spec 17773 5 17774
spec 17771 1 17775
spec 17755 0 17776
mp 4823 17777 5693
refl 0
law 17779
intro 17780
mp 17730 5693 17781
mp 245 5693 5693
* 5 0
+ 17784 0
= 17785 0
spec 17733 0 5693
* 17 0
+ 17788 0
= 17789 1
= 17789 8980
mul0 5
law 17792
refl 17785
law 17794
subst 17791 17784 0 17793 17795
subst 17790 6484 0 6489 17796
mp 17786 17787 17797
intro 17798
mp 17735 17783 17799
intro 17800
intro 17801
mp 17739 17782 17802
intro 17803
mp 17742 17778 17804
intro 17805
gen 17806
gen 17807
mp 4826 17729 17808
intro 17809
imp 2499 89
imp 2151 4797
imp 17812 89
= 17757 384
imp 17814 89
all 17815
imp 17816 89
imp 17817 89
imp 17234 17818
imp 17819 89
imp 3250 17815
imp 17821 89
imp 13806 89
imp 109 17823
+ 4458 117
= 17825 384
imp 17826 89
imp 1818 17827
imp 17828 89
= 1174 532
imp 17830 89
all 17831
imp 17832 89
* 384 17
+ 17834 132
= 17835 532
imp 17836 89
imp 17833 17837
imp 17838 89
+ 4615 1
= 17840 532
imp 17841 89
imp 3197 17842
imp 17843 89
imp 6394 89
imp 37 17845
imp 17846 89
imp 17844 17847
imp 17839 17848
= 4039 539
imp 17850 89
all 17851
imp 17852 89
* 532 117
+ 17854 384
= 17855 539
imp 17856 89
imp 17853 17857
imp 17858 89
+ 4771 1
= 17860 539
imp 17861 89
imp 3099 17862
imp 17863 89
imp 8409 89
imp 4535 17865
imp 17866 89
imp 17864 17867
imp 17859 17868
all 17869
* 539 132
+ 17871 17
= 17872 710
imp 17873 89
imp 3501 17874
imp 17875 89
= 7 710
imp 17877 89
all 17878
imp 17879 89
+ 16404 1
= 17881 710
imp 17882 89
imp 17880 17883
imp 17884 89
= 132 5
imp 17886 4536
imp 17887 89
imp 17885 17888
imp 17876 17889
all 17890
all 17891
* 710 117
+ 17893 17
= 17894 799
imp 17895 89
imp 2629 17896
imp 17897 89
= 7 799
imp 17899 89
all 17900
imp 17901 89
+ 17660 1
= 17903 799
imp 17904 89
imp 17902 17905
imp 17906 89
imp 17907 4538
imp 17898 17908
all 17909
all 17910
all 17911
= 4525 1166
imp 17913 89
imp 3250 17914
imp 17915 89
= 4530 1166
imp 17917 89
imp 2376 17918
imp 17919 89
imp 17920 4538
imp 17916 17921
all 17922
all 17923
all 17924
all 17925
spec 4545 384 5693
spec 17926 132 17927
spec 17912 5 17928
spec 17892 117 17929
spec 17870 1 17930
spec 17849 17 17931
mp 17829 17932 5693
mp 17822 17933 5693
mp 13806 5693 5693
intro 17935
intro 17936
mp 17824 17934 17937
intro 17938
dne 17939
intro 17940
mp 3250 5693 5693
mp 17814 17942 5693
intro 17943
mp 17822 17941 17944
mp 13806 5693 17945
intro 17946
gen 17947
mp 17816 5693 17948
intro 17949
dne 17950
intro 17951
mp 17817 5693 5693
intro 17953
intro 17954
mp 17819 5693 17955
intro 17956
dne 17957
mp 17817 17952 17958
intro 17959
mp 17234 5693 5693
intro 17961
intro 17962
mp 17819 5693 17963
intro 17964
dne 17965
mp 17234 17960 17966
intro 17967
= 5 132
imp 3467 17969
imp 379 17820
imp 17971 89
imp 17970 17972
mp 17971 5693 5693
intro 17974
intro 17975
mp 17973 5693 17976
intro 17977
dne 17978
= 0 117
imp 17980 89
imp 17150 249
imp 102 17982
spec 215 0 5693
spec 17983 117 17984
spec 102 117 5693
mp 2927 17985 17986
subst 196 0 117 5693 17780
mp 3467 5693 17988
intro 17989
mp 17981 17987 17990
mp 379 17979 17991
mp 17820 17968 17992
intro 17993
mp 2151 5693 5693
mp 4796 17995 5693
intro 17996
mp 17813 17994 17997
mp 37 5693 17998
intro 17999
gen 18000
mp 4798 5693 18001
intro 18002
dne 18003
intro 18004
mp 4799 5693 5693
intro 18006
intro 18007
mp 4801 5693 18008
intro 18009
dne 18010
mp 4799 18005 18011
intro 18012
mp 816 5693 5693
intro 18014
intro 18015
mp 4801 5693 18016
intro 18017
dne 18018
mp 816 18013 18019
intro 18020
mp 4803 5693 5693
intro 18022
intro 18023
mp 4805 5693 18024
intro 18025
dne 18026
= 0 17
imp 18028 89
spec 17983 17 17984
mp 17378 18030 17382
subst 196 0 17 5693 17780
mp 2499 5693 18032
intro 18033
mp 18029 18031 18034
mp 513 18027 18035
mp 4802 18021 18036
mp 109 5693 18037
intro 18038
mp 4548 5693 5693
intro 18040
intro 18041
mp 4559 5693 18042
intro 18043
dne 18044
mp 2499 18045 5693
subst 4378 1 117 18046 6521
mp 4794 5693 5693
intro 18048
intro 18049
mp 4805 5693 18050
intro 18051
dne 18052
mp 2499 18053 5693
subst 2496 117 1 18047 18054
mp 109 5693 18055
intro 18056
mp 17811 18039 18057
intro 18058
dne 18059
intro 18060
intro 18061
gen 18062
gen 18063
gen 18064
gen 18065
mp 4812 17810 18066
intro 18067
imp 1372 89
+ 132 16404
+ 17 16406
= 18070 18071
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
= 685 532
imp 18079 89
all 18080
imp 18081 89
imp 3197 2496
imp 18082 18083
imp 18078 18084
+ 117 17660
+ 17 17662
= 18086 18087
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
all 18092
imp 18093 89
imp 3099 109
imp 1629 18095
imp 18094 18096
all 18097
spec 4689 132 5693
spec 18098 5 18099
spec 18085 1 18100
= 4772 17277
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
+ 384 4773
= 17276 18109
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
all 18114
imp 18115 89
+ 532 16406
= 18070 18117
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
= 16628 18071
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
all 18129
imp 18130 89
imp 18131 18078
imp 18124 18132
+ 117 17662
= 17661 18134
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
= 17661 18087
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 18094 18148
imp 18141 18149
all 18150
* 799 5
+ 132 18152
* 799 1
+ 117 18154
= 18153 18155
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
all 18160
imp 18161 89
+ 117 18152
+ 17 18154
= 18163 18164
imp 18165 89
all 18166
imp 18167 89
imp 18168 89
all 18169
imp 18170 89
= 18153 18164
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18171 18178
imp 18162 18179
all 18180
all 18181
spec 4711 132 5693
spec 18182 5 18183
spec 18151 117 18184
spec 18133 1 18185
imp 6244 6220
= 17599 384
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 3197 18192
imp 18193 89
imp 17585 18194
imp 18195 89
imp 18187 18196
imp 18197 89
+ 17 16404
= 18199 18117
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 18198 18206
spec 17341 132 17342
spec 18207 5 18208
mp 4757 18209 5693
mp 18116 18186 18210
+ 384 16404
= 18212 18071
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 18219 18131
imp 16636 18220
+ 539 17660
= 18222 18134
imp 18223 89
all 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
= 18222 18087
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18094 18236
imp 18229 18237
all 18238
spec 18182 117 18183
spec 18239 17 18240
spec 18221 1 18241
mp 4781 18242 5693
+ 17 4771
= 18244 4774
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
+ 117 16404
= 18252 18071
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
all 18257
imp 18258 89
+ 117 16406
= 18199 18260
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18259 18267
+ 17 17660
= 18269 18134
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 18094 18276
all 18277
spec 4480 132 5693
spec 18278 1 18279
spec 18268 17 18280
imp 6244 4547
= 17599 132
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
imp 3197 18287
imp 18288 89
imp 17585 18289
imp 18290 89
imp 18282 18291
imp 18292 89
= 18199 16629
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
all 18298
imp 18299 89
imp 18293 18300
spec 16869 132 16870
spec 18301 1 18302
mp 4770 18303 5693
mp 18251 18281 18304
mp 17291 18243 18305
mp 18108 18211 18306
mp 17284 18101 18307
mp 4754 5693 5693
intro 18309
intro 18310
mp 4756 5693 18311
intro 18312
dne 18313
= 0 132
imp 18315 89
= 2 384
imp 18317 89
all 18318
imp 18319 89
spec 17983 132 17984
spec 102 132 5693
mp 18320 18321 18322
subst 196 0 132 5693 17780
mp 1372 5693 18324
intro 18325
mp 18316 18323 18326
mp 4745 18314 18327
mp 531 5693 5693
intro 18329
intro 18330
mp 4752 18328 18331
intro 18332
dne 18333
mp 531 18308 18334
mp 4767 5693 5693
intro 18336
intro 18337
mp 4769 5693 18338
intro 18339
dne 18340
mp 4745 18341 18327
mp 2376 5693 5693
intro 18343
intro 18344
mp 4765 18342 18345
intro 18346
dne 18347
mp 2376 18335 18348
mp 109 5693 18349
intro 18350
mp 4758 5693 5693
intro 18352
intro 18353
mp 4769 5693 18354
intro 18355
dne 18356
mp 1372 18357 5693
subst 4378 1 17 18358 6521
+ 384 4723
+ 132 48
= 18360 18361
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
imp 18368 13806
imp 13806 18368
imp 18370 89
imp 18369 18371
+ 532 4723
= 18373 4725
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
imp 18380 6394
imp 6394 18380
imp 18382 89
imp 18381 18383
imp 18384 89
spec 4738 117 5693
spec 18385 17 18386
mp 18369 5693 5693
intro 18388
intro 18389
mp 18372 18387 18390
intro 18391
dne 18392
+ 532 69
+ 384 70
= 18394 18395
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
all 18400
imp 18401 89
subst 18402 132 0 5693 5693
mp 18368 18393 18403
subst 6394 17 1 18359 18404
mp 4741 5693 5693
intro 18406
intro 18407
mp 4756 5693 18408
intro 18409
dne 18410
mp 1372 18411 5693
subst 2496 117 1 18405 18412
mp 109 5693 18413
intro 18414
mp 18069 18351 18415
intro 18416
dne 18417
intro 18418
mp 4782 5693 18419
= 17276 4774
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
= 4772 17268
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
all 18432
imp 18433 89
= 16628 17612
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18078 18131
imp 18441 18442
spec 18239 5 18240
spec 18443 17 18444
= 18199 17612
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
imp 18078 18452
spec 18278 5 18279
spec 18453 117 18454
mp 18116 18455 18210
mp 18434 18445 18456
subst 4574 5 1 5693 6445
subst 18300 1 5 18458 18304
mp 18427 18457 18459
intro 18460
mp 4783 18420 18461
intro 18462
intro 18463
intro 18464
gen 18465
gen 18466
gen 18467
gen 18468
gen 18469
mp 4793 18068 18470
intro 18471
* 0 17
+ 132 18473
= 18474 1
= 4724 1
= 4724 118
spec 49 1 5693
refl 4725
law 18479
subst 18477 48 0 18478 18480
subst 18476 11833 17 11839 18481
subst 18475 4725 17 18482 5693
= 1 18474
= 18474 133
spec 49 5 5693
refl 4724
law 18487
subst 18485 4723 0 18486 18488
subst 18475 11835 117 12522 18489
subst 18484 4724 117 18490 18488
subst 6394 4724 17 18483 18491
mp 13806 5693 18492
intro 18493
gen 18494
mp 4728 5693 18495
intro 18496
dne 18497
mp 37 5693 18498
intro 18499
gen 18500
mp 4731 5693 18501
intro 18502
dne 18503
intro 18504
mp 4733 5693 18505
+ 132 4723
= 18507 4725
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
+ 17 4723
= 18515 4725
imp 18516 89
all 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
spec 4721 0 5693
spec 18522 5 18523
subst 18514 5 1 5693 18524
intro 18525
mp 4734 18506 18526
intro 18527
gen 18528
gen 18529
mp 4739 18472 18530
intro 18531
+ 5 17788
+ 5 70
= 18533 18534
imp 18535 89
all 18536
imp 18537 89
spec 4718 0 5693
+ 1 17784
= 18540 18540
spec 18536 0 5693
refl 18540
law 18543
mp 18541 18542 18544
intro 18545
mp 18538 18539 18546
intro 18547
gen 18548
gen 18549
mp 4722 18532 18550
intro 18551
= 18212 17612
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
all 18557
+ 384 17662
= 18222 18559
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
+ 710 18152
+ 532 18154
= 18567 18568
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
* 710 138
+ 539 18576
= 18577 18559
imp 18578 89
all 18579
imp 18580 89
spec 18573 140 5693
* 539 140
+ 532 18583
* 539 25
+ 132 18585
= 18584 18586
spec 18579 25 5693
= 18577 1
+ 16652 16404
* 710 132
+ 539 18591
* 710 17
+ 18592 18593
= 18594 1
* 539 17
+ 384 18596
+ 18597 16404
+ 532 17893
+ 18599 18593
= 18600 1
+ 18212 18596
+ 532 18593
+ 18603 17893
= 18604 1
+ 17612 18596
+ 17661 17893
= 18607 1
* 1 539
+ 16496 132
+ 18609 18610
* 710 140
+ 384 18612
= 1 18613
= 18613 1
+ 18609 16496
+ 132 18616
* 5 710
* 117 710
+ 18618 18619
+ 384 18620
= 18621 1
+ 132 16496
+ 18609 18623
+ 384 18619
+ 18618 18625
+ 18618 1
= 18626 18627
spec 16537 16496 16538
refl 18624
law 18630
subst 18628 18623 18610 18629 18631
+ 384 18627
+ 18618 2378
= 18633 18634
+ 532 8
+ 5 1374
= 18636 18637
all 18638
spec 34 132 5693
spec 18639 18609 18640
spec 18635 16496 18641
subst 18622 18624 18611 18632 18642
= 18613 2378
= 18612 1
* 539 42
* 710 4675
= 18647 1
+ 16406 18596
+ 17660 17893
= 18650 1
+ 18609 18596
+ 18618 17893
= 18653 18627
* 1 710
= 17662 18655
spec 66 539 5693
spec 18656 17 18657
refl 18652
law 18659
subst 18654 18596 16496 18658 18660
+ 1 17893
= 18650 18662
spec 18656 1 18657
refl 18649
law 18665
subst 18663 16406 18609 18664 18666
subst 18651 18652 18616 18661 18667
* 710 8
+ 17660 17662
= 18669 18670
* 799 8
+ 18152 18154
= 18672 18673
all 18674
spec 74 539 5693
spec 18675 1 18676
spec 18671 17 18677
subst 18648 18649 18616 18668 18678
= 18612 17662
refl 18585
law 18681
subst 18680 25 42 9272 18682
subst 18645 18646 18616 18679 18683
refl 18586
law 18685
subst 18644 18585 18616 18684 18686
subst 18615 18617 18611 18643 18687
subst 18614 18586 18611 18688 18686
+ 18609 132
+ 18690 16496
+ 18618 384
+ 18692 18619
= 18693 1
+ 18692 1
= 18695 18634
* 17 799
+ 18697 5
+ 18698 1
+ 18697 8
= 18699 18700
all 18701
spec 23 18609 5693
spec 18702 132 18703
spec 18696 16496 18704
subst 18694 18624 18611 18632 18705
+ 18690 18596
+ 18692 17893
= 18708 18695
refl 18707
law 18710
subst 18709 18596 16496 18658 18711
= 18607 18662
= 17661 1
+ 132 18609
spec 16537 18609 16538
= 17661 2378
refl 17612
law 18718
subst 18717 16406 18609 18664 18719
subst 18714 18715 18690 18716 18720
refl 18606
law 18722
subst 18713 17612 18690 18721 18723
subst 18608 18707 18691 18712 18724
subst 18608 18691 18611 18706 18725
subst 18608 18611 18586 18689 18726
= 18604 18662
refl 18602
law 18729
subst 18728 18212 17612 5693 18730
subst 18605 18606 18586 18727 18731
* 5 539
+ 16496 384
+ 18733 18734
= 1 18604
+ 18733 384
+ 18737 16496
* 17 710
+ 18739 532
+ 18740 18619
= 18741 1
+ 384 16496
+ 18733 18743
+ 532 18619
+ 18739 18745
+ 18739 1
= 18746 18747
= 1374 7652
spec 15 384 5693
spec 18749 16496 18750
refl 18744
law 18752
subst 18748 18743 18734 18751 18753
+ 18740 1
+ 18739 1374
= 18755 18756
* 117 799
+ 18758 5
+ 18759 1
+ 18758 8
= 18760 18761
all 18762
spec 23 18733 5693
spec 18763 384 18764
spec 18757 16496 18765
subst 18742 18744 18735 18754 18766
+ 18737 18596
+ 18740 17893
= 18769 18755
refl 18768
law 18771
subst 18770 18596 16496 18658 18772
= 18603 1
+ 384 18733
spec 18749 18733 18750
= 18603 1374
spec 18656 5 18657
refl 18212
law 18779
subst 18777 16404 18733 18778 18780
subst 18774 18775 18737 18776 18781
subst 18728 18212 18737 18782 18730
subst 18605 18768 18738 18773 18783
subst 18605 18738 18735 18767 18784
subst 18736 18602 18735 18785 18730
+ 18734 18733
+ 18619 532
+ 18788 18739
= 18789 1
+ 16496 18737
+ 18619 18747
+ 18619 1
+ 18739 18793
= 18792 18794
* 132 799
+ 18796 8
+ 18796 1
+ 5 18798
= 18797 18799
all 18800
spec 34 16496 5693
spec 18801 18733 18802
spec 18795 384 18803
+ 16496 18775
+ 532 18739
+ 18619 18806
= 18807 18793
refl 18805
law 18809
subst 18808 18775 18737 18776 18810
+ 18788 1
+ 18619 1374
= 18812 18813
+ 18796 5
+ 18815 1
= 18816 18797
all 18817
spec 23 16496 5693
spec 18818 384 18819
spec 18814 18733 18820
subst 18790 18805 18791 18811 18821
subst 18790 18791 18735 18804 18822
+ 18734 16404
+ 18788 18593
= 18825 18812
refl 18824
law 18827
subst 18826 16404 18733 18778 18828
+ 1 18593
= 18600 18830
= 18599 1
= 18599 1374
refl 18597
law 18834
subst 18833 18596 16496 18658 18835
subst 18832 18743 18734 18751 18836
refl 18598
law 18838
subst 18831 18597 18734 18837 18839
subst 18601 18824 18787 18829 18840
subst 18601 18787 18735 18823 18841
subst 18601 18735 18602 18786 18842
subst 18601 18602 18586 18732 18843
= 18594 18830
refl 18590
law 18846
subst 18845 16652 18597 5693 18847
subst 18595 18598 18586 18844 18848
+ 16546 532
+ 18733 18850
= 1 18594
+ 18850 18733
* 132 710
+ 18854 539
+ 18855 18739
= 18856 1
+ 18733 532
+ 16546 18858
+ 18854 18747
+ 18854 1
+ 18739 18861
= 18860 18862
* 384 799
+ 18864 8
+ 18864 1
+ 5 18866
= 18865 18867
all 18868
spec 34 16546 5693
spec 18869 18733 18870
spec 18863 532 18871
+ 532 18733
+ 16546 18873
+ 539 18739
+ 18854 18875
= 18876 18861
+ 1 539
= 3101 18878
spec 15 532 5693
spec 18879 18733 18880
refl 18874
law 18882
subst 18877 18873 18858 18881 18883
+ 18855 1
+ 18854 3101
= 18885 18886
+ 18864 5
+ 18888 1
= 18889 18865
all 18890
spec 23 16546 5693
spec 18891 532 18892
spec 18887 18733 18893
subst 18857 18874 18859 18884 18894
subst 18857 18859 18851 18872 18895
+ 18850 16404
+ 18855 18593
= 18898 18885
refl 18897
law 18900
subst 18899 16404 18733 18778 18901
= 18592 1
+ 532 16546
spec 18879 16546 18880
= 18592 3101
spec 18656 117 18657
refl 16652
law 18908
subst 18906 16651 16546 18907 18909
subst 18903 18904 18850 18905 18910
subst 18845 16652 18850 18911 18847
subst 18595 18897 18853 18902 18912
subst 18595 18853 18851 18896 18913
subst 18852 18590 18851 18914 18847
+ 18733 16546
+ 532 18916
+ 18739 18854
+ 539 18918
= 18919 1
+ 18733 18904
+ 539 18854
+ 18739 18922
= 18923 18747
refl 18921
law 18925
subst 18924 18904 18850 18905 18926
+ 539 18747
+ 18739 3101
= 18928 18929
+ 710 8
+ 710 1
+ 5 18932
= 18931 18933
all 18934
spec 34 532 5693
spec 18935 18733 18936
spec 18930 16546 18937
subst 18920 18921 18851 18927 18938
= 18577 3101
= 18576 1
* 539 4675
* 710 4614
= 18943 1
+ 16404 16651
+ 18593 18591
= 18946 1
+ 18733 16651
+ 18739 18591
= 18949 18747
refl 18948
law 18951
subst 18950 16651 16546 18907 18952
+ 1 18591
= 18946 18954
refl 18945
law 18956
subst 18955 16404 18733 18778 18957
subst 18947 18948 18916 18953 18958
* 710 25
+ 18593 17662
= 18960 18961
spec 18675 5 18676
spec 18962 117 18963
subst 18944 18945 18916 18959 18964
= 18576 17662
spec 12485 5 12486
refl 18583
law 18968
subst 18966 140 4675 18967 18969
subst 18941 18942 18916 18965 18970
refl 18584
law 18972
subst 18940 18583 18916 18971 18973
subst 18589 18917 18851 18939 18974
subst 18589 18851 18590 18915 18975
subst 18589 18590 18586 18849 18976
mp 18587 18588 18977
intro 18978
mp 18581 18582 18979
intro 18980
mp 18575 5693 18981
intro 18982
gen 18983
mp 18555 5693 18984
intro 18985
dne 18986
mp 18566 5693 18987
intro 18988
gen 18989
mp 18558 5693 18990
intro 18991
dne 18992
mp 18441 5693 18993
intro 18994
gen 18995
mp 4631 5693 18996
intro 18997
dne 18998
mp 18434 5693 18999
intro 19000
gen 19001
mp 4634 5693 19002
intro 19003
dne 19004
intro 19005
intro 19006
gen 19007
gen 19008
gen 19009
gen 19010
mp 4712 18552 19011
intro 19012
imp 284 2496
imp 126 19014
spec 219 5 5693
spec 19015 1 19016
+ 5 132
= 685 19018
imp 19019 89
all 19020
imp 19021 89
imp 19022 126
imp 4706 19023
+ 5 384
= 174 19025
imp 19026 89
all 19027
imp 19028 89
imp 19029 113
imp 17284 19030
all 19031
spec 4683 17 5693
spec 19032 5 19033
spec 19024 1 19034
mp 4468 19035 5693
= 118 4675
imp 19037 89
all 19038
imp 19039 89
imp 655 15895
imp 2151 19041
= 582 17
imp 19043 89
all 19044
imp 19045 89
imp 113 17366
imp 19046 19047
all 19048
spec 130 6 5693
spec 19049 17 19050
spec 19042 42 19051
mp 816 19052 5693
spec 19038 1 5693
mp 15755 19054 9272
intro 19055
mp 19040 19053 19056
mp 4679 19036 19057
mp 113 19017 19058
= 7 4617
imp 19060 89
all 19061
imp 19062 89
= 174 19018
imp 19064 89
all 19065
imp 19066 89
imp 19067 113
imp 4699 19068
spec 19032 1 19033
spec 19069 5 19070
+ 132 4618
= 17431 19072
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 4706 19079
= 18244 17268
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
all 19085
imp 19086 89
imp 17284 19087
all 19088
spec 4480 17 5693
spec 19089 5 19090
spec 19080 1 19091
mp 4468 19092 5693
mp 4477 19071 19093
= 118 4617
imp 19095 89
all 19096
imp 19097 89
imp 655 191
imp 17234 19099
+ 5 17
imp 113 15895
imp 1971 19102
all 19103
spec 130 198 5693
spec 19104 17 19105
spec 19100 19101 19106
mp 443 19107 5693
= 18 19101
spec 19096 5 5693
spec 9270 5 9271
mp 19109 19110 19111
intro 19112
mp 19098 19108 19113
mp 19063 19094 19114
mp 209 19059 19115
intro 19116
intro 19117
intro 19118
gen 19119
gen 19120
gen 19121
mp 4690 19013 19122
intro 19123
= 174 17
imp 19125 89
all 19126
imp 19127 89
spec 186 5 5693
= 9188 17
imp 19130 89
all 19131
imp 19132 89
= 685 4614
imp 19134 89
all 19135
imp 19136 89
+ 4614 1
= 19138 5
imp 19139 89
all 19140
imp 19141 89
imp 19142 15895
imp 19137 19143
spec 19049 42 19050
spec 19144 5 19145
mp 4679 19146 5693
imp 191 19142
imp 4699 19148
+ 17 384
+ 19150 1
= 19151 5
imp 19152 89
all 19153
imp 19154 89
imp 191 19155
imp 17284 19156
all 19157
spec 4673 17 5693
spec 19158 1 19159
spec 19149 5 19160
mp 4477 19161 19093
imp 292 443
spec 579 5 5693
spec 19163 1 19164
mp 205 19165 5693
mp 399 19162 19166
mp 19133 19147 19167
mp 19128 19129 19168
intro 19169
dne 19170
intro 19171
intro 19172
gen 19173
gen 19174
gen 19175
mp 4684 19124 19176
intro 19177
= 25 173
imp 19179 89
all 19180
imp 19181 89
= 118 303
imp 19183 89
all 19184
imp 19185 89
imp 15895 126
imp 19186 19187
= 133 17
imp 19189 89
all 19190
imp 19191 89
imp 113 655
imp 19192 19193
all 19194
spec 130 5 5693
spec 19195 6 19196
spec 19188 1 19197
spec 107 5 5693
mp 19182 19198 19199
mp 191 19200 5693
= 16458 17
imp 19202 89
all 19203
imp 19204 89
= 164 17
imp 19206 89
all 19207
imp 19208 89
= 16458 140
imp 19210 89
all 19211
imp 19212 89
+ 132 384
+ 19214 1
= 19215 138
imp 19216 89
all 19217
imp 19218 89
= 139 5
imp 19220 89
all 19221
imp 19222 89
= 19215 5
imp 19224 89
all 19225
imp 19226 89
imp 19223 19227
imp 19219 19228
+ 384 532
+ 19230 1
= 19231 17
imp 19232 89
all 19233
imp 19234 89
= 19231 5
imp 19236 89
all 19237
imp 19238 89
imp 113 19239
imp 19235 19240
all 19241
spec 130 4617 5693
spec 19242 25 19243
spec 19229 5 19244
= 118 117
imp 19246 89
all 19247
imp 19248 89
= 133 132
imp 19250 89
all 19251
imp 19252 89
= 19215 2538
imp 19254 89
all 19255
imp 19256 89
imp 2382 19257
imp 19253 19258
= 2378 384
imp 19260 89
all 19261
imp 19262 89
+ 16156 1
= 19264 495
imp 19265 89
all 19266
imp 19267 89
imp 113 19268
imp 19263 19269
all 19270
= 1374 117
imp 19272 89
all 19273
imp 19274 89
+ 532 17
+ 19276 1
= 19277 140
imp 19278 89
all 19279
imp 19280 89
imp 113 19281
imp 19275 19282
all 19283
all 19284
spec 149 17 5693
spec 19285 17 19286
spec 19271 117 19287
spec 19259 1 19288
spec 97 17 5693
mp 19249 19289 19290
= 4618 5
imp 19292 89
all 19293
imp 19294 89
imp 197 2382
imp 19295 19296
spec 4612 117 5693
spec 19297 1 19298
+ 138 4618
= 4627 19300
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
imp 19307 17701
imp 17701 19307
imp 19309 89
imp 19308 19310
+ 16156 4773
= 4772 19312
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
imp 19319 19295
imp 19295 19319
imp 19321 89
imp 19320 19322
imp 19323 89
+ 2287 16406
= 18252 19325
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
all 19330
imp 19331 89
= 4773 5
imp 19333 89
all 19334
imp 19335 89
imp 19332 19336
imp 19336 19332
imp 19338 89
imp 19337 19339
imp 19340 89
all 19341
spec 4663 117 5693
spec 19342 17 19343
spec 19324 1 19344
mp 19308 5693 5693
intro 19346
intro 19347
mp 19311 19345 19348
intro 19349
dne 19350
= 1 140
refl 25
law 19353
subst 19352 25 5 5693 19354
subst 18108 5 25 19355 5693
mp 19307 19351 19356
mp 17701 19299 19357
mp 197 19358 5693
mp 655 19291 19359
mp 19213 19245 19360
= 140 1
imp 19362 19223
spec 115 25 5693
spec 19363 5 19364
mp 110 19365 5693
mp 19209 19361 19366
intro 19367
imp 3465 89
imp 17366 19369
spec 194 17 5693
spec 19370 5 19371
mp 1971 19372 5693
= 11835 1
= 11835 118
subst 4378 1 0 5693 6521
refl 11833
law 19377
subst 19375 0 1 19376 19378
subst 19374 25 5 5693 19379
= 1 11835
subst 19381 11833 17 11839 19378
subst 3465 11833 5 19380 19382
mp 37 19373 19383
intro 19384
mp 197 19368 19385
mp 19205 5693 19386
intro 19387
gen 19388
mp 112 19201 19389
intro 19390
dne 19391
intro 19392
intro 19393
gen 19394
gen 19395
gen 19396
mp 4674 19178 19397
intro 19398
imp 17708 17701
spec 4456 17 5693
spec 19400 1 19401
+ 2287 4458
+ 11835 4460
= 19403 19404
imp 19405 89
all 19406
imp 19407 89
imp 19408 89
all 19409
imp 19410 89
+ 4617 4615
+ 11833 4618
= 19412 19413
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
all 19418
imp 19419 89
= 4691 17523
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 19420 19427
+ 4614 4771
+ 4617 4773
= 19429 19430
imp 19431 89
all 19432
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
imp 19437 17275
all 19438
+ 4614 16404
+ 4617 16406
= 19440 19441
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
= 18070 18260
imp 19449 89
all 19450
imp 19451 89
imp 19452 89
all 19453
imp 19454 89
imp 19448 19455
all 19456
all 19457
spec 4639 17 5693
spec 19458 1 19459
spec 19439 0 19460
spec 19428 5 19461
+ 1164 4615
= 19463 4692
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
= 1 11833
refl 10697
law 19472
subst 19471 10697 5 15762 19473
refl 8
law 19475
spec 19080 8 19091
mp 4656 19477 5693
subst 19079 8 8 19476 19478
subst 19470 5 10697 19474 19479
mp 19411 19462 19480
mp 17419 19402 19481
intro 19482
mp 4657 5693 19483
= 19403 4470
imp 19485 89
all 19486
imp 19487 89
imp 19488 89
all 19489
imp 19490 89
+ 1164 4618
= 17431 19492
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
imp 19470 19499
spec 19089 8 19090
spec 19500 5 19501
+ 3303 4618
= 17431 19503
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
imp 19427 19420
imp 17275 19437
all 19512
imp 19455 19448
all 19514
all 19515
spec 4644 17 5693
spec 19516 1 19517
spec 19513 0 19518
spec 19511 5 19519
spec 17709 1 17710
mp 4431 19521 5693
mp 17419 19520 19522
subst 19510 8 8 19476 19523
subst 19470 10697 5 15762 19524
mp 19491 19502 19525
intro 19526
mp 4658 19484 19527
intro 19528
gen 19529
gen 19530
gen 19531
mp 4664 19399 19532
intro 19533
= 4459 17412
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
* 117 0
+ 17 19542
= 19543 4443
imp 19544 89
all 19545
imp 19546 89
spec 19539 0 5693
= 18533 17191
spec 19545 1 5693
= 19543 1
= 153 1
+ 0 153
= 1 19553
= 19553 1
+ 0 15839
spec 3 15839 5693
= 19553 2
= 258 9101
spec 66 17 5693
spec 19559 1 19560
refl 17191
law 19562
subst 19558 70 15839 19561 19563
subst 19555 19556 15839 19557 19564
subst 19554 17191 15839 19565 19563
subst 19552 15839 17191 19566 19561
= 1 153
refl 70
law 19569
subst 19568 70 5 5693 19570
subst 2496 70 17191 19567 19571
= 19543 25
mul0 17
law 19574
refl 18533
law 19576
subst 19573 17788 0 19575 19577
subst 19551 10697 5 15762 19578
subst 19551 5 17191 19572 19579
mp 19549 19550 19580
intro 19581
mp 19547 19548 19582
intro 19583
mp 19541 5693 19584
intro 19585
gen 19586
mp 4453 5693 19587
intro 19588
dne 19589
intro 19590
gen 19591
gen 19592
mp 4648 19534 19593
intro 19594
+ 13583 4771
+ 1077 4773
= 19596 19597
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
+ 132 532
+ 19605 16404
+ 19214 16406
= 19606 19607
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
all 19612
imp 19613 89
= 16591 19597
imp 19615 89
all 19616
imp 19617 89
spec 19612 5 5693
spec 19616 1 5693
= 16591 1
= 1 16465
= 16465 1
subst 19623 16437 16433 16464 16473
subst 19622 4619 16433 19624 16472
subst 16665 16433 4619 19625 16670
subst 16676 4627 4628 5693 16678
subst 16662 16644 4619 19626 19627
= 1 16661
subst 19629 16643 16524 16680 16678
subst 19621 16568 16524 16590 16595
subst 19621 16524 16643 19630 19631
subst 19621 16643 4619 19628 19632
mp 4620 19620 19633
intro 19634
mp 19618 19619 19635
intro 19636
mp 19614 5693 19637
intro 19638
gen 19639
mp 4631 5693 19640
intro 19641
dne 19642
mp 19604 5693 19643
intro 19644
gen 19645
mp 4634 5693 19646
intro 19647
dne 19648
intro 19649
gen 19650
gen 19651
gen 19652
gen 19653
mp 4645 19595 19654
intro 19655
subst 19623 16433 16644 16671 19624
subst 19621 4619 16644 19657 5693
= 1 16591
subst 19659 4616 16524 19631 16594
subst 16662 16524 4616 19660 16680
subst 16662 4616 16644 19658 19661
mp 16645 16660 19662
mp 4629 16642 19663
intro 19664
mp 16640 16641 19665
intro 19666
mp 16636 5693 19667
intro 19668
gen 19669
mp 4622 5693 19670
intro 19671
dne 19672
mp 4781 5693 19673
intro 19674
gen 19675
mp 4625 5693 19676
intro 19677
dne 19678
intro 19679
gen 19680
gen 19681
gen 19682
gen 19683
mp 4640 19656 19684
intro 19685
+ 153 1
= 19687 17
imp 19688 89
all 19689
imp 19690 89
= 118 153
imp 19692 89
all 19693
imp 19694 89
= 133 151
imp 19696 89
all 19697
imp 19698 89
= 152 5
imp 19700 89
all 19701
imp 19702 89
imp 19703 655
imp 19699 19704
= 2378 17
imp 19706 89
all 19707
imp 19708 89
imp 113 2382
imp 19709 19710
all 19711
spec 130 17 5693
spec 19712 70 19713
spec 19705 5 19714
= 133 4458
imp 19716 89
all 19717
imp 19718 89
imp 249 19719
spec 279 17 5693
spec 19720 1 19721
spec 17983 1 17984
spec 102 1 5693
mp 102 19723 19724
subst 196 0 1 5693 17780
mp 196 5693 19726
intro 19727
mp 17150 19725 19728
mp 249 19722 19729
mp 19695 19715 19730
imp 19552 19703
spec 115 70 5693
spec 19732 5 19733
mp 4451 19734 5693
mp 19691 19731 19735
intro 19736
= 153 258
subst 19738 1 0 5693 19570
subst 19552 17788 0 19575 19739
subst 2496 70 0 19740 19571
mp 1702 5693 19741
intro 19742
mp 197 19737 19743
mp 122 5693 19744
intro 19745
gen 19746
mp 4453 5693 19747
intro 19748
dne 19749
intro 19750
intro 19751
gen 19752
gen 19753
mp 4613 19686 19754
intro 19755
= 4482 132
imp 19757 89
imp 443 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
all 19764
imp 19765 89
imp 249 19766
spec 4494 5 5693
spec 19767 1 19768
mp 249 19769 19729
imp 4560 89
all 19771
imp 19772 89
imp 3467 6220
= 17481 384
imp 19775 89
all 19776
imp 19777 89
imp 19778 89
imp 3000 19779
imp 19780 89
imp 379 19781
imp 19782 89
imp 19774 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
spec 19786 1 5693
imp 4501 19785
imp 1372 6213
= 4759 532
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 2376 19796
imp 19797 89
imp 4745 19798
imp 19799 89
imp 19791 19800
imp 19801 89
imp 4534 19802
all 19803
= 4482 532
imp 19805 89
imp 443 19806
imp 19807 89
imp 2499 6208
= 4549 539
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
imp 443 19814
imp 19815 89
imp 513 19816
imp 19817 89
imp 19809 19818
imp 19819 89
imp 19808 19820
all 19821
all 19822
spec 4603 117 5693
spec 19823 17 19824
spec 19804 5 19825
spec 19790 1 19826
mp 4486 19827 5693
mp 4560 19789 19828
intro 19829
mp 19788 5693 19830
intro 19831
gen 19832
mp 4488 5693 19833
intro 19834
dne 19835
mp 19773 5693 19836
intro 19837
gen 19838
mp 4491 19770 19839
intro 19840
dne 19841
mp 4607 5693 19842
intro 19843
= 5 5
imp 196 19845
+ 59 17
= 19847 17
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
imp 191 19852
imp 19853 89
imp 249 19854
imp 19855 89
imp 19846 19856
imp 19857 89
spec 4605 5 5693
intro 6445
mp 19846 5693 19860
spec 17151 1 17152
mp 249 19862 5693
mp 17149 19863 19376
intro 19864
dne 19865
intro 19866
mp 19855 19861 19867
intro 19868
mp 19858 19859 19869
intro 19870
mp 4607 5693 19871
intro 19872
mp 197 19844 19873
intro 19874
dne 19875
gen 19876
gen 19877
mp 4609 19756 19878
intro 19879
spec 17151 17 17152
= 236 173
imp 19882 89
all 19883
imp 19884 89
imp 191 249
imp 19885 19886
spec 17371 198 17372
spec 19887 17 19888
spec 17379 1 17380
mp 102 19890 19724
mp 240 19889 19891
mp 443 5693 5693
intro 19893
intro 19894
mp 4485 5693 19895
intro 19896
dne 19897
mp 443 19892 19898
mp 513 19881 19899
subst 4547 17 0 5693 6497
mp 18028 19900 19901
intro 19902
dne 19903
intro 19904
mp 4548 5693 19905
mp 443 5693 19898
spec 4551 5 5693
mp 4483 5693 5693
intro 19909
intro 19910
mp 4485 5693 19911
intro 19912
dne 19913
mp 4483 19908 19914
intro 19915
mp 4553 19907 19916
intro 19917
intro 19918
mp 4557 19906 19919
intro 19920
intro 19921
gen 19922
gen 19923
gen 19924
gen 19925
mp 4604 19880 19926
intro 19927
= 19687 132
imp 19929 89
imp 3000 19930
imp 19931 89
imp 19932 89
all 19933
imp 19934 89
imp 513 19935
imp 19936 89
imp 17461 19937
imp 19938 89
imp 19939 89
all 19940
imp 15531 89
imp 443 19942
imp 19943 89
imp 19944 89
all 19945
imp 19946 89
imp 245 19947
imp 19948 89
imp 4514 19949
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
spec 4522 17 5693
spec 19954 5 19955
= 4459 17444
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
all 19961
imp 19962 89
spec 19961 1 5693
+ 117 17788
= 18534 19965
spec 4590 0 5693
= 4442 1
+ 153 17
= 19969 1
+ 132 19542
= 1 19971
= 19971 1
= 19971 133
refl 19965
law 19975
subst 19974 17788 0 19575 19976
subst 19973 11835 117 12522 19977
subst 19972 19965 117 19978 19976
= 152 384
imp 19980 89
imp 2376 19981
imp 19982 89
imp 19983 89
all 19984
imp 19985 89
imp 379 19986
imp 19987 89
imp 17756 19988
imp 19989 89
imp 19785 19929
imp 19990 19991
imp 1372 1702
+ 17834 1
= 19994 532
imp 19995 89
imp 3197 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
imp 4745 20001
imp 20002 89
imp 19993 20003
imp 20004 89
imp 19802 4531
imp 20005 20006
all 20007
= 4497 539
imp 20009 89
imp 3000 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 513 20015
imp 20016 89
imp 4496 20017
imp 20018 89
imp 19820 19805
imp 20019 20020
all 20021
all 20022
spec 4572 117 5693
spec 20023 17 20024
spec 20008 1 20025
spec 19992 5 20026
mp 19939 20027 5693
mp 4806 20028 5693
subst 19970 117 19965 19979 20029
+ 15839 5
= 1 19969
= 19969 42
refl 4576
law 20034
subst 20033 70 15839 19561 20035
subst 20032 4576 20031 20036 20035
+ 5 15839
spec 15755 15839 15756
= 4442 25
refl 18534
law 20041
subst 20040 70 15839 19561 20042
subst 19968 20038 20031 20039 20043
subst 19968 20031 4576 20037 20044
subst 19968 4576 19965 20030 20045
mp 19966 19967 20046
intro 20047
mp 4592 19964 20048
intro 20049
mp 19963 5693 20050
intro 20051
gen 20052
mp 19941 19956 20053
intro 20054
dne 20055
intro 20056
gen 20057
gen 20058
gen 20059
mp 4599 19928 20060
intro 20061
imp 3467 2499
+ 4524 1
= 20064 384
imp 20065 89
imp 2376 20066
imp 20067 89
imp 20068 89
all 20069
imp 20070 89
imp 379 20071
imp 20072 89
imp 20063 20073
imp 20074 89
imp 19785 4501
imp 20075 20076
imp 379 20077
imp 19802 4534
imp 20005 20079
imp 4745 20080
all 20081
imp 19820 19808
imp 20019 20083
imp 513 20084
all 20085
all 20086
spec 4566 117 5693
spec 20087 17 20088
spec 20082 5 20089
spec 20078 1 20090
mp 513 20091 18035
mp 4508 20092 5693
mp 4560 20093 5693
mp 4485 20094 19911
intro 20095
dne 20096
mp 4483 5693 20097
intro 20098
= 465 1
spec 3 1 5693
= 465 13
= 368 1
= 368 15839
refl 69
law 20105
subst 20104 17 0 5693 20106
subst 20103 4723 0 18486 20107
refl 4482
law 20109
subst 20102 69 0 20108 20110
subst 20100 2 1 20101 20111
subst 20100 1 117 18046 20112
mp 4483 5693 20113
intro 20114
mp 17811 20099 20115
intro 20116
dne 20117
intro 20118
intro 20119
gen 20120
gen 20121
gen 20122
gen 20123
mp 4573 20062 20124
intro 20125
mp 4505 5693 5693
intro 20127
intro 20128
mp 4507 5693 20129
intro 20130
dne 20131
mp 513 20132 5693
= 465 132
imp 20134 89
imp 17234 20135
imp 20136 89
* 384 132
+ 20138 1
= 20139 532
imp 20140 89
imp 3197 20141
imp 20142 89
= 5 17
imp 20144 89
imp 3465 20145
+ 4524 5
= 20147 384
imp 20148 89
imp 531 20149
imp 20150 89
+ 20138 17
= 20152 532
imp 20153 89
imp 18082 20154
imp 20155 89
imp 17844 17888
imp 20156 20157
= 582 539
imp 20159 89
all 20160
imp 20161 89
* 532 384
+ 20163 117
= 20164 539
imp 20165 89
imp 20162 20166
imp 20167 89
= 384 5
imp 20169 19369
imp 20170 89
imp 17864 20171
imp 20168 20172
all 20173
* 539 532
+ 20175 17
= 20176 710
imp 20177 89
imp 3501 20178
imp 20179 89
= 532 5
imp 20181 4536
imp 20182 89
imp 17885 20183
imp 20180 20184
all 20185
all 20186
spec 17912 117 17928
spec 20187 5 20188
spec 20174 1 20189
spec 20158 17 20190
mp 20151 20191 5693
mp 17822 20192 5693
mp 20144 5693 5693
intro 20194
intro 20195
mp 20146 20193 20196
intro 20197
dne 20198
subst 20143 5 17 20199 5693
intro 20200
mp 17822 20201 17944
mp 4529 5693 20202
intro 20203
gen 20204
mp 17816 5693 20205
intro 20206
dne 20207
intro 20208
mp 17817 20209 17958
intro 20210
mp 17234 20211 17966
intro 20212
mp 379 17979 5693
mp 17820 20213 20214
intro 20215
mp 4498 5693 5693
intro 20217
intro 20218
mp 4500 5693 20219
intro 20220
dne 20221
mp 4498 20216 20222
intro 20223
mp 3000 5693 5693
intro 20225
intro 20226
mp 4500 5693 20227
intro 20228
dne 20229
mp 3000 20224 20230
intro 20231
mp 4501 20232 5693
mp 20137 5693 20233
intro 20234
gen 20235
mp 4503 20133 20236
intro 20237
dne 20238
intro 20239
intro 20240
intro 20241
gen 20242
gen 20243
gen 20244
gen 20245
mp 4567 20126 20246
intro 20247
= 384 198
imp 20249 89
all 20250
spec 357 132 5693
spec 17368 132 17373
mp 17358 20253 17383
intro 17942
intro 20255
mp 4528 5693 20256
intro 20257
dne 20258
mp 3250 20254 20259
mp 4745 20252 20260
= 132 17
imp 4535 89
imp 20262 20263
imp 20264 89
= 582 6
imp 20266 89
all 20267
imp 20268 89
* 198 132
+ 20270 117
= 20271 532
imp 20272 89
imp 20269 20273
imp 20274 89
* 198 17
+ 20276 5
= 20277 532
imp 20278 89
imp 178 20279
imp 20280 89
= 118 384
imp 20282 89
all 20283
imp 20284 89
= 8 532
imp 20286 89
all 20287
imp 20288 89
imp 20289 8409
imp 3202 20290
spec 219 132 5693
spec 20291 17 20292
= 685 173
imp 20294 89
all 20295
imp 20296 89
* 6 117
+ 20298 17
= 20299 539
+ 58 132
= 20301 539
imp 20302 383
imp 20300 20303
imp 20297 20304
+ 758 117
= 20306 710
+ 1644 384
= 20308 710
imp 20309 209
imp 20307 20310
imp 2146 20311
all 20312
+ 3746 132
= 20314 799
= 607 799
imp 20316 209
imp 20315 20317
imp 1813 20318
all 20319
all 20320
= 589 1166
= 592 1166
imp 20323 209
imp 20322 20324
imp 587 20325
all 20326
all 20327
all 20328
= 589 1305
= 592 1305
imp 20331 209
imp 20330 20332
imp 587 20333
all 20334
all 20335
all 20336
all 20337
spec 601 532 5693
spec 20338 1 20339
spec 20329 5 20340
spec 20321 117 20341
spec 20313 17 20342
spec 20305 132 20343
mp 178 20344 5693
mp 20278 20345 5693
mp 20272 20346 5693
mp 3255 20293 20347
= 1174 173
imp 20349 89
all 20350
imp 20351 89
* 6 384
+ 20353 132
= 20354 539
+ 58 17
= 20356 539
imp 20357 20289
imp 20355 20358
imp 20352 20359
= 4039 303
imp 20361 89
all 20362
imp 20363 89
+ 758 384
= 20365 710
+ 1644 117
= 20367 710
imp 20368 209
imp 20366 20369
imp 20364 20370
all 20371
= 1367 581
imp 20373 89
all 20374
imp 20375 89
+ 3746 532
= 20377 799
imp 20378 20317
imp 20376 20379
all 20380
all 20381
spec 20329 117 20340
spec 20382 5 20383
spec 20372 132 20384
spec 20360 17 20385
mp 20269 20386 5693
mp 20272 20387 5693
mp 20278 20388 5693
mp 20285 20348 20389
mp 20262 5693 20390
+ 20270 5
= 20271 20392
= 7983 42
imp 20394 20262
= 16536 13
imp 20396 20169
all 20397
spec 46 117 5693
spec 20398 5 20399
spec 20395 20270 20400
= 20354 1
= 20299 20356
subst 6213 132 17 20390 6215
refl 20277
law 20405
subst 20403 17 132 20404 20406
= 1 20299
subst 20408 20277 532 5693 20406
subst 8246 20277 20392 20407 20409
subst 20402 532 20392 20410 5693
mp 20393 20401 20411
mp 4535 20391 20412
intro 20413
intro 20414
mp 20278 5693 5693
intro 20416
intro 20417
mp 20280 5693 20418
intro 20419
dne 20420
mp 20278 20415 20421
intro 20422
mp 178 5693 5693
intro 20424
intro 20425
mp 20280 5693 20426
intro 20427
dne 20428
mp 178 20423 20429
intro 20430
+ 9101 17
= 20432 539
imp 20433 89
imp 15895 20434
imp 20435 89
subst 20436 384 198 5693 5693
mp 20281 20431 20437
intro 20438
mp 20272 5693 5693
intro 20440
intro 20441
mp 20274 5693 20442
intro 20443
dne 20444
mp 20272 20439 20445
intro 20446
mp 20269 5693 5693
intro 20448
intro 20449
mp 20274 5693 20450
intro 20451
dne 20452
mp 20269 20447 20453
intro 20454
= 1174 5
imp 20456 89
all 20457
imp 20458 89
+ 16432 132
= 20460 539
imp 20461 89
imp 20459 20462
imp 20463 89
subst 20464 384 198 5693 5693
mp 20275 20455 20465
mp 20265 5693 20466
intro 20467
gen 20468
mp 20251 20261 20469
intro 20470
dne 20471
intro 20472
intro 20473
gen 20474
gen 20475
gen 20476
gen 20477
gen 20478
gen 20479
mp 4546 20248 20480
intro 20481
imp 19941 89
imp 4534 89
all 20484
imp 20485 89
imp 379 20486
imp 20487 89
imp 17480 20488
imp 20489 89
imp 20490 89
all 20491
imp 20492 89
spec 20491 5 5693
imp 4501 20075
imp 4534 20005
all 20496
imp 19808 20019
all 20498
all 20499
spec 4512 117 5693
spec 20500 17 20501
spec 20497 5 20502
spec 20495 1 20503
mp 4486 20504 5693
mp 4508 20494 20505
intro 20506
mp 20493 5693 20507
intro 20508
gen 20509
mp 4488 5693 20510
intro 20511
dne 20512
mp 20483 5693 20513
intro 20514
gen 20515
mp 4491 19770 20516
intro 20517
dne 20518
mp 4521 5693 20519
intro 20520
imp 196 1162
+ 17784 1
= 20523 17
imp 20524 89
imp 399 20525
imp 20526 89
imp 20527 89
all 20528
imp 20529 89
imp 249 20530
imp 20531 89
imp 20522 20532
imp 20533 89
spec 4519 0 5693
mp 20522 5693 17781
mp 20531 20536 19867
intro 20537
mp 20534 20535 20538
intro 20539
mp 4521 5693 20540
intro 20541
mp 197 20521 20542
intro 20543
dne 20544
gen 20545
gen 20546
mp 4523 20482 20547
intro 20548
mp 4496 5693 19905
spec 4502 1 5693
mp 4486 20551 5693
intro 20552
intro 20553
mp 4505 20550 20554
intro 20555
intro 20556
gen 20557
gen 20558
gen 20559
gen 20560
mp 4513 20549 20561
intro 20562
spec 357 1 5693
mp 249 20564 5693
imp 19935 89
all 20566
imp 20567 89
imp 19947 89
all 20569
imp 20570 89
subst 4574 5 198 5693 6445
= 7 173
imp 20573 89
all 20574
imp 20575 89
+ 1644 5
= 20577 132
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
imp 20576 20582
imp 20583 89
imp 20584 89
all 20585
spec 320 1 5693
spec 319 17 20587
= 7 581
imp 20589 89
all 20590
imp 20591 89
+ 3746 1
= 20593 384
imp 20594 89
imp 20592 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
imp 20600 89
all 20601
imp 20602 89
= 7 583
imp 20604 89
all 20605
imp 20606 89
+ 588 1
= 20608 532
imp 20609 89
imp 20607 20610
imp 20611 89
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
all 20616
imp 20617 89
spec 20616 1 5693
imp 606 20579
imp 20620 89
spec 20598 5 5693
mp 606 5693 5693
mp 20578 20623 5693
intro 20624
mp 20621 20622 20625
intro 20626
mp 20600 20619 20627
intro 20628
mp 20618 5693 20629
intro 20630
gen 20631
mp 20580 5693 20632
intro 20633
dne 20634
intro 20635
mp 20581 5693 5693
intro 20637
intro 20638
mp 20583 5693 20639
intro 20640
dne 20641
mp 20581 20636 20642
intro 20643
mp 20576 5693 5693
intro 20645
intro 20646
mp 20583 5693 20647
intro 20648
dne 20649
mp 20576 20644 20650
intro 20651
mp 20584 20652 5693
mp 20603 5693 20653
intro 20654
gen 20655
mp 20586 20588 20656
intro 20657
dne 20658
subst 20571 198 5 20572 20659
mp 20568 5693 20660
intro 20661
gen 20662
mp 201 20565 20663
intro 20664
dne 20665
intro 20666
gen 20667
gen 20668
mp 4495 20563 20669
intro 20670
= 4691 19072
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
= 16429 18109
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
spec 20683 1 5693
= 4461 4459
spec 20673 5 5693
+ 132 17834
= 1 20689
refl 4459
law 20691
subst 20690 4459 4461 5693 20692
mp 20687 20688 20693
intro 20694
mp 20675 20686 20695
intro 20696
mp 20685 5693 20697
intro 20698
gen 20699
mp 4464 5693 20700
intro 20701
dne 20702
mp 20678 5693 20703
intro 20704
gen 20705
mp 4467 5693 20706
intro 20707
dne 20708
intro 20709
gen 20710
gen 20711
gen 20712
mp 4481 20671 20713
intro 20714
= 4460 117
imp 20716 89
all 20717
imp 20718 89
+ 117 151
= 4460 20720
imp 20721 89
all 20722
imp 20723 89
= 4460 151
imp 20725 89
all 20726
imp 20727 89
= 4618 2538
imp 20729 89
all 20730
imp 20731 89
= 4618 132
imp 20733 89
all 20734
imp 20735 89
imp 20732 20736
imp 19295 20737
= 4773 18
imp 20739 89
all 20740
imp 20741 89
= 4773 17
imp 20743 89
all 20744
imp 20745 89
imp 20742 20746
imp 19336 20747
all 20748
spec 4440 117 5693
spec 20749 17 20750
spec 20738 153 20751
= 153 153
spec 20726 5 5693
refl 153
law 20755
mp 20753 20754 20756
intro 20757
mp 20728 20752 20758
= 258 4442
spec 20722 1 5693
= 4458 1
= 1 20720
refl 4442
law 20764
subst 20763 4442 4443 5693 20765
+ 0 4458
= 1 20767
= 20767 1
+ 0 9101
spec 3 9101 5693
= 20767 2
refl 4443
law 20773
subst 20772 258 9101 12719 20774
subst 20769 20770 9101 20771 20775
subst 20768 4443 9101 20776 20774
subst 20762 9101 4443 20777 12719
subst 20762 4443 4442 20766 20778
mp 20760 20761 20779
intro 20780
mp 20724 20759 20781
mp 20719 5693 20782
intro 20783
gen 20784
mp 4446 5693 20785
intro 20786
dne 20787
mp 262 5693 20788
intro 20789
gen 20790
mp 4449 5693 20791
intro 20792
dne 20793
intro 20794
gen 20795
gen 20796
mp 4457 20715 20797
intro 20798
= 258 19101
imp 20800 89
all 20801
imp 20802 89
= 4460 17
imp 20804 89
all 20805
imp 20806 89
= 4460 18
imp 20808 89
all 20809
imp 20810 89
imp 20811 17701
imp 20807 20812
= 4618 17
imp 20814 89
all 20815
imp 20816 89
= 4618 18
imp 20818 89
all 20819
imp 20820 89
imp 20821 19295
imp 20817 20822
all 20823
spec 4435 17 5693
spec 20824 1 20825
spec 20813 5 20826
mp 4431 20827 5693
spec 15755 1 15756
subst 17701 8 13 20829 5693
mp 20803 20828 20830
intro 20831
intro 20832
gen 20833
gen 20834
gen 20835
mp 4441 20799 20836
intro 20837
= 4460 2287
imp 20839 89
all 20840
= 4618 117
imp 20842 89
all 20843
imp 20844 89
= 2290 132
imp 20846 89
all 20847
imp 20848 89
spec 92 132 5693
subst 19336 0 17 19901 20850
intro 20851
= 118 0
imp 20853 89
all 20854
imp 20855 89
spec 4422 17 5693
+ 0 132
= 16458 20858
imp 20859 89
all 20860
imp 20861 89
= 8950 5907
imp 20863 89
all 20864
imp 20865 89
= 133 0
imp 20867 89
all 20868
imp 20869 89
imp 20866 20870
+ 495 1
= 20872 18
imp 20873 89
all 20874
imp 20875 89
imp 20876 19709
all 20877
spec 171 17 5693
spec 20878 0 20879
spec 20871 117 20880
= 2290 20858
imp 20882 89
all 20883
imp 20884 89
= 16458 1164
imp 20886 89
all 20887
imp 20888 89
= 19215 1926
imp 20890 89
all 20891
imp 20892 89
= 2988 5
imp 20894 89
all 20895
imp 20896 89
imp 20897 19227
imp 20893 20898
spec 19242 2287 19243
spec 20899 1503 20900
= 4617 2287
= 1077 1
imp 20903 19227
spec 115 4617 5693
spec 20904 2287 20905
= 1 1164
refl 2287
law 20908
subst 20907 2287 4617 16476 20909
mp 20902 20906 20910
mp 20889 20901 20911
= 133 20858
imp 20913 89
all 20914
imp 20915 89
= 2988 384
imp 20917 89
all 20918
imp 20919 89
imp 2382 20897
imp 20920 20921
= 2364 17
imp 20923 89
all 20924
imp 20925 89
= 2364 5
imp 20927 89
all 20928
imp 20929 89
imp 113 20930
imp 20926 20931
all 20932
spec 130 2287 5693
spec 20933 117 20934
spec 20922 1503 20935
mp 20849 20936 5693
= 117 1503
imp 6394 2382
spec 115 117 5693
spec 20939 1503 20940
= 1 20858
spec 3 117 5693
refl 1503
law 20944
subst 20942 1503 117 20943 20945
mp 20938 20941 20946
mp 20916 20937 20947
mp 20885 20912 20948
mp 20862 20881 20949
mp 20856 20857 20950
mp 2499 20852 20951
intro 20952
= 17840 132
imp 20954 89
all 20955
imp 20956 89
= 2290 4615
imp 20958 89
all 20959
imp 20960 89
= 2988 16415
imp 20962 89
all 20963
imp 20964 89
+ 16415 1
= 20966 5
imp 20967 89
all 20968
imp 20969 89
imp 20970 20897
imp 20965 20971
spec 20933 4460 20934
spec 20972 117 20973
= 2287 4460
= 1164 1
imp 20976 20897
spec 115 2287 5693
spec 20977 4460 20978
= 1 4615
refl 4460
law 20981
subst 20980 4460 2287 5693 20982
mp 20975 20979 20983
mp 20961 20974 20984
= 19994 132
imp 20986 89
all 20987
imp 20988 89
= 17840 17834
imp 20990 89
all 20991
imp 20992 89
= 20966 17854
imp 20994 89
all 20995
imp 20996 89
+ 17854 1
= 20998 5
imp 20999 89
all 21000
imp 21001 89
imp 21002 20970
imp 20997 21003
+ 16651 1
= 21005 17
imp 21006 89
all 21007
imp 21008 89
= 21005 5
imp 21010 89
all 21011
imp 21012 89
imp 113 21013
imp 21009 21014
all 21015
spec 130 4460 5693
spec 21016 4458 21017
spec 21004 117 21018
= 1374 532
imp 21020 89
all 21021
imp 21022 89
= 20966 4771
imp 21024 89
all 21025
imp 21026 89
imp 113 21027
imp 21023 21028
= 3101 539
imp 21030 89
all 21031
imp 21032 89
+ 18596 1
= 21034 16404
imp 21035 89
all 21036
imp 21037 89
imp 113 21038
imp 21033 21039
all 21040
= 18932 117
imp 21042 89
all 21043
imp 21044 89
+ 18593 1
= 21046 153
imp 21047 89
all 21048
imp 21049 89
imp 113 21050
imp 21045 21051
all 21052
all 21053
spec 162 132 5693
spec 21054 132 21055
spec 21041 1 21056
spec 21029 5 21057
spec 97 132 5693
mp 19263 21058 21059
imp 292 284
spec 211 5 5693
spec 21061 1 21062
mp 205 21063 5693
mp 209 21060 21064
mp 20993 21019 21065
= 4458 117
= 17834 1
imp 21068 21002
spec 115 4458 5693
spec 21069 117 21070
mp 21067 21071 5693
mp 20989 21066 21072
mp 20957 20985 21073
mp 20849 20953 21074
mp 20845 5693 21075
intro 21076
= 4773 132
imp 21078 89
all 21079
imp 21080 89
spec 21079 1 5693
= 19072 1164
= 16474 7983
= 4771 132
imp 21084 21085
+ 1 18596
= 21087 13
= 18596 5
imp 21088 21089
all 21090
spec 46 4618 5693
spec 21091 117 21092
spec 21086 132 21093
= 4772 1
+ 17834 4618
+ 17854 4771
= 21097 1
* 384 25
* 532 140
= 21100 1
= 21100 4773
refl 21099
law 21103
subst 21102 25 5 5693 21104
subst 21101 4615 1164 5693 21105
= 1 21100
* 532 118
+ 17854 4773
= 21108 21109
* 539 8
+ 16404 16406
= 21111 21112
all 21113
spec 74 384 5693
spec 21114 17 21115
spec 21110 1 21116
subst 21107 21099 21096 21117 21104
subst 21098 21099 1164 21106 21118
= 4772 16474
= 1 17854
refl 17834
law 21122
subst 21121 17834 132 5693 21123
refl 19072
law 21125
subst 21120 132 17834 21124 21126
subst 21095 21096 1164 21119 21127
mp 21083 21094 21128
mp 20842 21082 21129
intro 21130
mp 21081 5693 21131
intro 21132
gen 21133
mp 112 5693 21134
intro 21135
dne 21136
mp 20845 5693 21137
intro 21138
mp 205 21077 21139
intro 21140
dne 21141
mp 20845 5693 21142
intro 21143
gen 21144
mp 20841 5693 21145
intro 21146
dne 21147
mp 20807 5693 21148
intro 21149
gen 21150
mp 261 5693 21151
intro 21152
dne 21153
intro 21154
intro 21155
gen 21156
gen 21157
gen 21158
mp 4436 20838 21159
intro 21160
spec 219 1 5693
spec 218 0 21162
mp 4421 21163 5693
mp 102 21164 19724
intro 21165
gen 21166
mp 4423 21161 21167
intro 21168
spec 16748 1 5693
subst 4574 5 2491 5693 6445
subst 9646 2491 5 21171 9687
mp 4409 21170 21172
intro 21173
mp 16750 5693 21174
intro 21175
gen 21176
mp 4407 5693 21177
intro 21178
dne 21179
intro 21180
mp 4413 5693 21181
spec 3370 1 5693
subst 9645 4388 5 5693 9685
subst 2496 4388 2491 9687 21184
mp 4405 21183 21185
intro 21186
mp 3372 5693 21187
intro 21188
gen 21189
mp 4411 5693 21190
intro 21191
dne 21192
intro 21193
mp 4414 21182 21194
intro 21195
gen 21196
mp 4418 21169 21197
intro 21198
= 8 51
imp 21200 89
all 21201
imp 21202 89
spec 218 51 21162
spec 272 1 5693
spec 271 51 21205
mp 4397 5693 5693
intro 21207
intro 21208
mp 4399 5693 21209
intro 21210
dne 21211
spec 240 51 5693
mp 4383 21212 21213
mp 4387 5693 5693
intro 21215
intro 21216
mp 4395 21214 21217
intro 21218
dne 21219
mp 4387 21206 21220
mp 21203 21204 21221
mp 249 21222 19729
intro 21223
intro 21224
gen 21225
gen 21226
mp 4404 21199 21227
intro 21228
imp 3685 5161
imp 21230 89
imp 21231 89
imp 2533 21232
imp 21233 89
imp 21234 89
all 21235
imp 21236 89
imp 21237 89
all 21238
imp 21239 89
imp 3531 4354
all 21241
all 21242
all 21243
imp 21244 5188
imp 21245 89
imp 21246 89
imp 2533 21247
imp 21248 89
imp 21249 89
all 21250
imp 21251 89
imp 21252 89
all 21253
imp 21254 89
imp 21255 4291
imp 21240 21256
all 21257
all 21258
imp 20576 21259
imp 4374 21260
all 21261
= 2 6
imp 21263 89
all 21264
imp 21265 89
imp 3418 2773
all 21267
all 21268
all 21269
imp 21270 1541
imp 21271 89
imp 21272 89
imp 2533 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
all 21279
imp 21280 89
= 2538 1313
imp 21282 2763
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
all 21288
imp 21289 89
imp 21290 2608
imp 489 21291
imp 3418 21292
all 21293
all 21294
all 21295
imp 21296 1600
imp 21297 89
imp 21298 89
imp 2533 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
all 21305
imp 21306 89
= 1 758
imp 21307 21308
imp 21281 21309
all 21310
all 21311
imp 21266 21312
ind 4374
= 0 308
mp 21271 5693 6404
intro 21316
dne 21317
mp 1540 6401 21318
intro 21319
mp 21270 5693 5693
intro 21321
intro 21322
mp 21271 5693 21323
intro 21324
dne 21325
mp 21270 21320 21326
intro 21327
mp 21272 5693 5693
intro 21329
intro 21330
mp 21274 5693 21331
intro 21332
dne 21333
mp 21272 21328 21334
intro 21335
mp 21274 5693 6358
intro 21337
dne 21338
mp 2533 21336 21339
intro 21340
mp 21275 21341 5693
mp 3467 5693 21342
intro 21343
gen 21344
mp 21277 5693 21345
intro 21346
dne 21347
mp 2499 5693 21348
intro 21349
gen 21350
mp 21280 5693 21351
intro 21352
dne 21353
subst 4574 5 0 21354 6445
* 303 0
= 1 21356
* 173 0
= 21356 1
* 11767 0
mul0 11767
law 21361
= 21356 10541
refl 21358
law 21364
subst 21363 173 11767 11849 21365
subst 21359 21360 0 21362 21366
subst 21357 21358 0 21367 21365
subst 21315 0 5 21355 21368
= 582 6246
imp 21370 89
all 21371
imp 21372 89
+ 6251 132
= 117 21374
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
imp 21373 21379
imp 21380 89
imp 6271 3465
imp 21381 21382
spec 6304 17 6326
spec 21383 0 21384
mp 1599 21385 5693
mp 2533 21386 5693
intro 21387
mp 1599 5693 5693
intro 21389
intro 21390
mp 21297 5693 21391
intro 21392
dne 21393
mp 1599 21388 21394
intro 21395
mp 21296 5693 5693
intro 21397
intro 21398
mp 21297 5693 21399
intro 21400
dne 21401
mp 21296 21396 21402
intro 21403
mp 21298 5693 5693
intro 21405
intro 21406
mp 21300 5693 21407
intro 21408
dne 21409
mp 21298 21404 21410
intro 21411
mp 21300 5693 6358
intro 21413
dne 21414
mp 2533 21412 21415
intro 21416
mp 21301 21417 5693
mp 2499 5693 21418
intro 21419
gen 21420
mp 21303 5693 21421
intro 21422
dne 21423
mp 1702 5693 21424
intro 21425
gen 21426
mp 21306 5693 21427
intro 21428
dne 21429
subst 109 0 758 21369 21430
intro 21431
intro 21432
gen 21433
gen 21434
intro 21435
mp 21313 21314 21436
= 118 581
imp 21438 89
all 21439
imp 21440 89
= 685 1166
imp 21442 89
all 21443
imp 21444 89
= 2538 1426
imp 21446 2763
imp 21447 89
imp 21448 89
all 21449
imp 21450 89
imp 21451 89
all 21452
imp 21453 89
imp 21454 2608
imp 489 21455
imp 21445 21456
all 21457
all 21458
all 21459
imp 21460 1224
imp 21461 89
imp 21462 89
imp 2533 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
imp 21468 89
all 21469
imp 21470 89
+ 532 5
= 21472 539
+ 1752 384
= 236 21474
imp 21475 89
all 21476
imp 21477 89
+ 1313 132
= 236 21479
imp 21478 21480
+ 21474 1
= 21482 51
imp 21483 89
all 21484
imp 21485 89
imp 21486 196
imp 21487 89
imp 21481 21488
imp 21489 89
imp 21490 2433
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 21495 2440
imp 21496 89
imp 21497 89
imp 2356 21498
imp 21499 89
imp 21500 89
all 21501
imp 21502 89
imp 21503 89
all 21504
imp 21505 89
= 539 2491
imp 21507 89
all 21508
imp 21509 89
imp 21510 89
imp 21511 2496
imp 21511 89
imp 21513 2499
imp 21514 89
imp 21512 21515
imp 21516 89
imp 21517 89
imp 21506 21518
imp 21519 89
imp 21520 89
imp 21473 21521
imp 21522 89
imp 21523 89
all 21524
imp 21525 89
imp 21526 89
all 21527
imp 21528 89
imp 21529 5965
imp 21530 89
imp 21531 89
imp 21471 21532
imp 21533 89
imp 21534 89
all 21535
imp 21536 89
imp 21537 89
all 21538
imp 5648 2798
all 21540
all 21541
all 21542
imp 21543 5091
imp 21544 89
imp 21545 89
imp 2533 21546
imp 21547 89
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
= 685 1305
imp 21555 89
all 21556
imp 21557 89
= 2538 1389
imp 21559 2763
imp 21560 89
imp 21561 89
all 21562
imp 21563 89
imp 21564 89
all 21565
imp 21566 89
imp 21567 2608
imp 489 21568
imp 21558 21569
all 21570
all 21571
all 21572
imp 21573 1353
imp 21574 89
imp 21575 89
imp 2533 21576
imp 21577 89
imp 21578 89
all 21579
imp 21580 89
imp 21581 89
all 21582
imp 21583 89
+ 539 5
= 21585 710
+ 1717 384
= 236 21587
imp 21588 89
all 21589
imp 21590 89
+ 1752 132
= 236 21592
imp 21591 21593
+ 21587 1
= 21595 51
imp 21596 89
all 21597
imp 21598 89
imp 21599 196
imp 21600 89
imp 21594 21601
imp 21602 89
imp 21603 2433
imp 21604 89
imp 21605 89
all 21606
imp 21607 89
imp 21608 2440
imp 21609 89
imp 21610 89
imp 2356 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
= 710 2491
imp 21620 89
all 21621
imp 21622 89
imp 21623 89
imp 21624 2496
imp 21624 89
imp 21626 2499
imp 21627 89
imp 21625 21628
imp 21629 89
imp 21630 89
imp 21619 21631
imp 21632 89
imp 21633 89
imp 21586 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 21639 89
all 21640
imp 21641 89
imp 21642 2713
imp 21643 89
imp 21644 89
imp 21584 21645
imp 21646 89
imp 21647 89
all 21648
imp 21649 89
imp 21650 89
all 21651
imp 21652 89
imp 21554 21653
imp 1707 21654
= 25 532
imp 21656 89
all 21657
imp 21658 89
imp 2537 21456
all 21660
all 21661
all 21662
imp 21663 1014
imp 21664 89
imp 21665 89
imp 2533 21666
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
all 21672
imp 21673 89
= 2538 1418
imp 21675 2763
imp 21676 89
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
all 21681
imp 21682 89
imp 21683 2608
imp 489 21684
imp 2629 21685
all 21686
all 21687
all 21688
imp 21689 2345
imp 21690 89
imp 21691 89
imp 2533 21692
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
= 495 799
imp 21701 2823
imp 21702 89
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
all 21707
imp 21708 89
imp 21709 2713
imp 21710 89
imp 21711 89
imp 21700 21712
imp 21713 89
imp 21714 89
all 21715
imp 21716 89
imp 21717 89
all 21718
imp 21719 89
imp 21674 21720
imp 21659 21721
all 21722
spec 2846 117 5693
spec 21723 17 21724
spec 21655 5 21725
mp 2010 21726 5693
mp 21240 21727 5693
* 581 17
= 5 21729
* 583 117
= 17 21731
= 685 1426
imp 21733 89
all 21734
imp 21735 89
imp 21736 7037
all 21737
all 21738
all 21739
imp 21740 2049
imp 21741 89
imp 21742 89
imp 2533 21743
imp 21744 89
imp 21745 89
all 21746
imp 21747 89
imp 21748 89
all 21749
imp 21750 89
+ 710 5
= 21752 1313
+ 1427 384
= 236 21754
imp 21755 89
all 21756
imp 21757 89
+ 1717 132
= 236 21759
imp 21758 21760
+ 21754 1
= 21762 51
imp 21763 89
all 21764
imp 21765 89
imp 21766 196
imp 21767 89
imp 21761 21768
imp 21769 89
imp 21770 2433
imp 21771 89
imp 21772 89
all 21773
imp 21774 89
imp 21775 2440
imp 21776 89
imp 21777 89
imp 2356 21778
imp 21779 89
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
= 799 2491
imp 21787 89
all 21788
imp 21789 89
imp 21790 89
imp 21791 2496
imp 21791 89
imp 21793 2499
imp 21794 89
imp 21792 21795
imp 21796 89
imp 21797 89
imp 21786 21798
imp 21799 89
imp 21800 89
imp 21753 21801
imp 21802 89
imp 21803 89
all 21804
imp 21805 89
imp 21806 89
all 21807
imp 21808 89
imp 21809 6098
imp 21810 89
imp 21811 89
imp 21751 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
imp 21817 89
all 21818
= 685 1752
imp 21820 89
all 21821
imp 21822 89
imp 21823 7135
all 21824
all 21825
all 21826
= 1174 4143
imp 21828 89
all 21829
imp 21830 89
+ 4148 384
= 17 21832
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
imp 21831 21837
imp 21838 89
imp 21839 89
imp 21827 21840
imp 21841 89
imp 21842 89
imp 2533 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
= 2378 849
imp 21852 89
all 21853
imp 21854 89
= 1374 993
imp 21856 89
all 21857
imp 21858 89
imp 6690 7189
all 21860
all 21861
all 21862
imp 21863 12598
imp 21864 89
imp 21865 89
imp 2533 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
= 685 1389
imp 21875 89
all 21876
imp 21877 89
imp 21878 7237
all 21879
all 21880
all 21881
imp 21882 1768
imp 21883 89
imp 21884 89
imp 2533 21885
imp 21886 89
imp 21887 89
all 21888
imp 21889 89
imp 21890 89
all 21891
imp 21892 89
+ 799 5
= 21894 1752
+ 1390 384
= 236 21896
imp 21897 89
all 21898
imp 21899 89
+ 1427 132
= 236 21901
imp 21900 21902
+ 21896 1
= 21904 51
imp 21905 89
all 21906
imp 21907 89
imp 21908 196
imp 21909 89
imp 21903 21910
imp 21911 89
imp 21912 2433
imp 21913 89
imp 21914 89
all 21915
imp 21916 89
imp 21917 2440
imp 21918 89
imp 21919 89
imp 2356 21920
imp 21921 89
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
all 21926
imp 21927 89
= 1166 2491
imp 21929 89
all 21930
imp 21931 89
imp 21932 89
imp 21933 2496
imp 21933 89
imp 21935 2499
imp 21936 89
imp 21934 21937
imp 21938 89
imp 21939 89
imp 21928 21940
imp 21941 89
imp 21942 89
imp 21895 21943
imp 21944 89
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
all 21949
imp 21950 89
imp 21951 2713
imp 21952 89
imp 21953 89
imp 21893 21954
imp 21955 89
imp 21956 89
all 21957
imp 21958 89
imp 21959 89
all 21960
imp 21961 89
imp 21874 21962
imp 21859 21963
spec 7407 132 7408
spec 21964 17 21965
mp 21855 21966 5693
mp 21851 21967 5693
* 849 132
= 117 21969
* 993 384
= 132 21971
= 18 1
* 993 117
* 993 17
+ 21974 21975
* 1067 132
* 1067 117
+ 21977 21978
= 21979 1
* 993 2287
* 1067 1
* 1067 532
= 21982 21983
subst 20907 2287 384 6211 20909
refl 21971
law 21986
subst 21984 384 2287 21985 21987
+ 117 16546
+ 16496 21989
+ 17 21990
= 1 13433
= 13433 1
+ 51 539
* 21994 4617
+ 51 710
* 21996 1077
= 21997 1
+ 16496 16546
+ 4617 21999
+ 18619 18854
+ 1077 22001
= 22002 1
+ 117 21999
+ 17 22004
+ 132 22001
+ 117 22006
= 22007 118
+ 132 18793
+ 18619 133
= 22009 22010
+ 384 8
+ 5 2378
= 22012 22013
all 22014
spec 34 117 5693
spec 22015 16496 22016
spec 22011 16546 22017
refl 22005
law 22019
subst 22008 22004 21990 22018 22020
spec 16460 21999 16461
subst 22003 22005 21991 22021 22022
* 51 4617
* 539 4617
+ 22024 22025
* 51 1077
* 710 1077
+ 22027 22028
= 22029 1
+ 4617 22025
+ 1077 22028
= 22032 16458
= 22028 1
+ 18596 16651
+ 17893 18591
= 22036 1
+ 16496 16651
+ 18619 18591
= 22039 18793
refl 22038
law 22041
subst 22040 16651 16546 18907 22042
= 22036 18954
refl 22035
law 22045
subst 22044 18596 16496 18658 22046
subst 22037 22038 21999 22043 22047
* 710 118
+ 17893 17662
= 22049 22050
spec 18675 17 18676
spec 22051 117 22052
subst 22034 22035 21999 22048 22053
refl 22031
law 22055
subst 22033 22025 21999 22054 22056
+ 1 22028
= 22029 22058
= 22027 1
+ 6245 6275
* 51 132
+ 6275 22062
= 22063 1
+ 17 6275
+ 117 22062
= 22066 118
spec 56 117 5693
refl 22065
law 22069
subst 22067 6275 117 22068 22070
+ 1 22062
= 22063 22072
refl 22061
law 22074
subst 22073 6245 17 9094 22075
subst 22064 22065 4617 22071 22076
* 51 118
+ 6275 55
= 22078 22079
spec 9255 17 9256
spec 22080 117 22081
subst 22060 22061 4617 22077 22082
refl 22026
law 22084
subst 22059 22024 4617 22083 22085
subst 22030 22031 22000 22057 22086
* 21996 1
+ 55 17662
= 22088 22089
spec 9016 539 9017
spec 22090 4617 22091
subst 21998 22026 22000 22087 22092
subst 21998 22000 21991 22023 22093
* 21994 2287
* 21996 1164
= 22096 22088
refl 22095
law 22098
subst 22097 2287 4617 16476 22099
* 1 1164
= 13433 22101
= 1067 1
+ 1 710
= 18932 22104
spec 15 539 5693
spec 22105 51 22106
= 1 3929
= 3929 1
+ 539 0
s 22110
+ 710 0
s 22112
= 22113 198
add0 539
law 22115
refl 22111
law 22117
subst 22114 22110 539 22116 22118
addS 539 0
law 22120
subst 22109 22111 993 22119 22121
refl 3771
law 22123
subst 22108 3771 993 22122 22124
subst 22103 3771 21994 22107 22125
refl 21981
law 22127
subst 22102 993 21994 22126 22128
subst 21993 22095 21995 22100 22129
subst 21993 21995 21991 22094 22130
subst 21992 21981 21991 22131 22128
+ 17 16496
+ 21989 22133
+ 132 18854
+ 117 18619
+ 22135 22136
= 22137 1
+ 17 21999
+ 117 22139
+ 117 22001
+ 132 22141
= 22142 1
+ 132 118
= 22144 16459
spec 22015 17 22016
spec 22145 21999 22146
subst 22143 22005 21991 22021 22147
+ 16546 22133
+ 117 22149
+ 18854 22136
+ 132 22151
= 22152 133
= 22151 1
+ 16546 16496
+ 17 22155
+ 18854 18619
+ 117 22157
= 22158 118
+ 1 18854
= 18861 22160
spec 15 16546 5693
spec 22161 16496 22162
refl 22156
law 22164
subst 22159 22155 21999 22163 22165
+ 18854 118
+ 117 18861
= 22167 22168
spec 18869 17 18870
spec 22169 16496 22170
subst 22154 22156 22139 22166 22171
refl 22150
law 22173
subst 22153 22149 22139 22172 22174
+ 22135 1
+ 132 18861
= 22176 22177
= 20872 22012
all 22179
spec 23 117 5693
spec 22180 16546 22181
spec 22178 22133 22182
subst 22138 22150 22140 22175 22183
subst 22138 22140 21991 22148 22184
+ 21989 21975
+ 22135 21978
= 22187 22176
= 21978 1
* 21994 17
* 21996 117
= 22191 1
+ 6245 18596
+ 6275 17893
= 22194 1
+ 17 18596
+ 117 17893
= 22197 118
refl 22196
law 22199
subst 22198 18596 16496 18658 22200
= 22194 18662
refl 22193
law 22203
subst 22202 6245 17 9094 22204
subst 22195 22196 22133 22201 22205
spec 22090 17 22091
subst 22192 22193 22133 22206 22207
= 21978 9101
refl 21975
law 22210
subst 22209 993 21994 22126 22211
subst 22189 22190 22133 22208 22212
refl 22186
law 22214
subst 22188 21975 22133 22213 22215
+ 1 21978
= 21979 22217
= 21977 1
* 21994 117
* 21996 132
= 22221 1
+ 6275 16651
+ 22062 18591
= 22224 1
+ 117 16651
+ 132 18591
= 22227 133
refl 22226
law 22229
subst 22228 16651 16546 18907 22230
= 22224 18954
refl 22223
law 22233
subst 22232 6275 117 22068 22234
subst 22225 22226 21989 22231 22235
spec 22090 117 22091
subst 22222 22223 21989 22236 22237
= 21977 12443
refl 21974
law 22240
subst 22239 993 21994 22126 22241
subst 22219 22220 21989 22238 22242
refl 21976
law 22244
subst 22218 21974 21989 22243 22245
subst 21980 22186 22134 22216 22246
subst 21980 22134 21991 22185 22247
subst 21980 21991 21981 22132 22248
subst 21980 21981 21971 21988 22249
= 13 21979
imp 21736 21685
all 22252
all 22253
all 22254
imp 22255 13984
imp 22256 89
imp 22257 89
imp 2533 22258
imp 22259 89
imp 22260 89
all 22261
imp 22262 89
imp 22263 89
all 22264
imp 22265 89
= 2538 1381
imp 22267 2763
imp 22268 89
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
all 22273
imp 22274 89
imp 22275 2608
imp 489 22276
imp 21878 22277
all 22278
all 22279
all 22280
imp 22281 14011
imp 22282 89
imp 22283 89
imp 2533 22284
imp 22285 89
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
all 22290
imp 22291 89
imp 21882 14038
imp 22293 89
imp 22294 89
imp 2533 22295
imp 22296 89
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
all 22301
imp 22302 89
= 1 21977
imp 22303 22304
imp 22292 22305
= 685 1418
imp 22307 89
all 22308
imp 22309 89
imp 7456 2763
imp 22311 89
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 22318 2608
imp 489 22319
imp 22310 22320
all 22321
all 22322
all 22323
imp 22324 2397
imp 22325 89
imp 22326 89
imp 2533 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 22310 7369
all 22336
all 22337
all 22338
imp 22339 7433
imp 22340 89
imp 22341 89
imp 2533 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
imp 22347 89
all 22348
imp 22349 89
= 1 1314
imp 22350 22351
imp 22335 22352
all 22353
= 3101 1067
imp 22355 89
all 22356
imp 22357 89
= 1367 1067
imp 22359 89
all 22360
imp 22361 89
= 3101 993
imp 22363 89
all 22364
imp 22365 89
= 18932 1067
imp 22367 89
all 22368
imp 22369 89
+ 1067 1
= 22371 5
imp 22372 89
all 22373
imp 22374 89
= 18932 5
imp 22376 89
all 22377
imp 22378 89
imp 22375 22379
imp 22370 22380
= 14762 17
imp 22382 89
all 22383
imp 22384 89
= 14762 5
imp 22386 89
all 22387
imp 22388 89
imp 113 22389
imp 22385 22390
all 22391
spec 130 532 5693
spec 22392 849 22393
spec 22381 993 22394
spec 107 532 5693
mp 22366 22395 22396
mp 22362 22397 5693
mp 22358 5693 22398
spec 22354 117 22399
spec 22306 5 22400
mp 22266 22401 5693
mp 21751 22402 5693
subst 4574 5 21974 22403 6445
+ 21977 1
= 22405 21979
= 21752 799
imp 21791 6394
imp 21793 1372
imp 22409 89
imp 22408 22410
imp 22411 89
imp 22412 89
imp 21786 22413
imp 22414 89
imp 22415 89
imp 22407 22416
imp 22417 89
imp 22418 89
all 22419
imp 22420 89
imp 22421 89
all 22422
imp 22423 89
= 21894 1166
imp 21933 8409
imp 21935 6244
imp 22427 89
imp 22426 22428
imp 22429 89
imp 22430 89
imp 21928 22431
imp 22432 89
imp 22433 89
imp 22425 22434
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
imp 22439 89
all 22440
imp 22441 89
= 1 21978
imp 21951 22443
imp 22442 22444
+ 1166 5
= 22446 1305
+ 4197 384
= 236 22448
imp 22449 89
all 22450
imp 22451 89
+ 1390 132
= 236 22453
imp 22452 22454
+ 22448 1
= 22456 51
imp 22457 89
all 22458
imp 22459 89
imp 22460 196
imp 22461 89
imp 22455 22462
imp 22463 89
imp 22464 2433
imp 22465 89
imp 22466 89
all 22467
imp 22468 89
imp 22469 2440
imp 22470 89
imp 22471 89
imp 2356 22472
imp 22473 89
imp 22474 89
all 22475
imp 22476 89
imp 22477 89
all 22478
imp 22479 89
imp 7639 3465
imp 7639 89
imp 22482 3467
imp 22483 89
imp 22481 22484
imp 22485 89
imp 22486 89
imp 22480 22487
imp 22488 89
imp 22489 89
imp 22447 22490
imp 22491 89
imp 22492 89
all 22493
imp 22494 89
imp 22495 89
all 22496
imp 22497 89
= 22446 1717
imp 7639 2496
imp 22482 2499
imp 22501 89
imp 22500 22502
imp 22503 89
imp 22504 89
imp 22480 22505
imp 22506 89
imp 22507 89
imp 22499 22508
imp 22509 89
imp 22510 89
all 22511
imp 22512 89
imp 22513 89
all 22514
imp 22515 89
imp 22516 22351
imp 22498 22517
all 22518
imp 21446 3634
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
all 22525
imp 22526 89
= 1 1753
imp 7133 22528
imp 22527 22529
all 22530
all 22531
spec 4343 539 5693
spec 22532 532 22533
spec 22519 17 22534
spec 22445 1 22535
mp 22424 22536 5693
mp 21809 22537 5693
subst 4378 1 21975 22538 6521
subst 22406 21975 1 22539 22245
subst 22251 21974 5 22404 22540
subst 21973 21976 21971 22250 22541
subst 8409 8 21971 22542 5693
intro 22543
mp 21810 5693 6584
intro 22545
dne 22546
mp 6097 22544 22547
intro 22548
mp 21809 5693 5693
intro 22550
intro 22551
mp 21810 5693 22552
intro 22553
dne 22554
mp 21809 22549 22555
intro 22556
mp 21811 5693 5693
intro 22558
intro 22559
mp 21813 5693 22560
intro 22561
dne 22562
mp 21811 22557 22563
intro 22564
mp 21751 5693 5693
intro 22566
intro 22567
mp 21813 5693 22568
intro 22569
dne 22570
mp 21751 22565 22571
intro 22572
mp 21814 22573 5693
mp 21972 5693 22574
intro 22575
gen 22576
mp 21816 5693 22577
intro 22578
dne 22579
mp 21970 5693 22580
intro 22581
gen 22582
mp 21819 21968 22583
intro 22584
dne 22585
intro 22586
mp 21530 5693 6630
intro 22588
dne 22589
mp 5964 22587 22590
intro 22591
mp 21529 5693 5693
intro 22593
intro 22594
mp 21530 5693 22595
intro 22596
dne 22597
mp 21529 22592 22598
intro 22599
mp 21531 5693 5693
intro 22601
intro 22602
mp 21533 5693 22603
intro 22604
dne 22605
mp 21531 22600 22606
intro 22607
mp 21471 5693 5693
intro 22609
intro 22610
mp 21533 5693 22611
intro 22612
dne 22613
mp 21471 22608 22614
intro 22615
mp 21534 22616 5693
mp 21732 5693 22617
intro 22618
gen 22619
mp 21536 5693 22620
intro 22621
dne 22622
mp 21730 5693 22623
intro 22624
gen 22625
mp 21539 21728 22626
intro 22627
dne 22628
intro 22629
= 133 581
imp 22631 89
all 22632
imp 22633 89
imp 17366 655
imp 22634 22635
spec 19712 173 19713
spec 22636 303 22637
spec 107 17 5693
mp 19186 22638 22639
mp 2222 22640 5693
mp 21441 22630 22641
intro 22642
imp 20269 655
spec 272 17 5693
spec 22644 117 22645
mp 2222 22646 5693
mp 2010 22643 22647
intro 22648
intro 22649
gen 22650
gen 22651
intro 22652
intro 22653
gen 22654
mp 21262 21437 22655
gen 22656
mp 4376 21229 22657
intro 22658
= 21472 993
imp 21511 6394
imp 21513 1372
imp 22662 89
imp 22661 22663
imp 22664 89
imp 22665 89
imp 21506 22666
imp 22667 89
imp 22668 89
imp 22660 22669
imp 22670 89
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
all 22675
= 0 21982
= 384 17
imp 21511 22678
imp 21513 6244
imp 22680 89
imp 22679 22681
mp 22680 5693 5693
intro 22683
intro 22684
mp 22682 5693 22685
intro 22686
dne 22687
mp 21513 22688 5693
subst 6208 384 0 22689 6210
* 1067 0
= 1 22691
* 993 0
= 22691 1
* 21994 0
mul0 21994
law 22696
= 22691 10541
refl 22693
law 22699
subst 22698 993 21994 22126 22700
subst 22694 22695 0 22697 22701
subst 22692 22693 0 22702 22700
subst 22677 0 384 22690 22703
mp 22662 5693 5693
intro 22705
intro 22706
mp 22664 5693 22707
intro 22708
dne 22709
mp 21513 22710 5693
subst 8409 0 21971 22704 22711
mp 21972 5693 22712
intro 22713
mp 22679 5693 5693
intro 22715
intro 22716
mp 22682 5693 22717
intro 22718
dne 22719
mp 21511 22720 5693
subst 6208 384 17 22721 6210
subst 4547 17 384 22722 6497
subst 21984 384 17 22723 21987
* 2152 17
= 9101 21978
= 1 2545
= 2545 1
s 2011
+ 539 132
s 22730
= 22731 198
refl 22729
law 22733
subst 22732 2011 539 5693 22734
+ 117 532
+ 51 22736
= 1 22731
= 22731 1
+ 22736 51
+ 132 539
+ 22741 51
= 22742 1
+ 51 532
+ 117 22744
+ 132 236
= 22746 12492
spec 22015 51 22016
spec 22747 532 22748
+ 117 3769
+ 132 3771
= 22751 133
spec 18879 51 18880
refl 22750
law 22754
subst 22752 3769 22744 22753 22755
+ 22741 1
+ 132 3101
= 22757 22758
spec 22180 532 22181
spec 22759 51 22760
subst 22743 22750 22745 22756 22761
subst 22743 22745 22737 22749 22762
s 22736
= 1 22742
+ 22736 0
s 22766
+ 22741 0
s 22768
= 22769 198
add0 22736
law 22771
refl 22767
law 22773
subst 22770 22766 22736 22772 22774
addS 22736 0
law 22776
subst 22743 22767 22764 22775 22777
refl 22740
law 22779
subst 22765 22740 22764 22778 22780
spec 18879 117 18880
subst 22732 2011 22736 22782 22734
subst 22739 22764 22740 22781 22783
subst 22739 22740 22737 22763 22784
subst 22738 22729 22737 22785 22734
+ 22744 117
+ 21994 132
= 22788 1
+ 51 2011
+ 51 22730
= 22791 236
refl 22790
law 22793
subst 22792 2011 22736 22782 22794
+ 21994 1
+ 51 3101
= 22796 22797
spec 8968 532 8969
spec 22798 117 22799
subst 22789 22790 22737 22795 22800
= 2545 7983
= 993 1
= 1 3771
= 3771 1
+ 532 0
s 22806
= 22111 198
add0 532
law 22809
refl 22807
law 22811
subst 22808 22806 532 22810 22812
addS 532 0
law 22814
subst 22805 22807 849 22813 22815
refl 3769
law 22817
subst 22804 3769 849 22816 22818
subst 22803 3769 22744 22753 22819
refl 2152
law 22821
subst 22802 849 22744 22820 22822
subst 22728 22787 22737 22801 22823
subst 22728 22737 22729 22786 22824
subst 22728 22729 993 22735 22825
subst 22727 2152 993 22826 22822
subst 22726 993 2152 22827 22211
+ 1752 539
= 236 22829
imp 22830 89
all 22831
imp 22832 89
+ 1313 532
= 236 22834
imp 22833 22835
+ 22829 1
= 22837 51
imp 22838 89
all 22839
imp 22840 89
imp 22841 196
imp 22842 89
imp 22836 22843
imp 22844 89
imp 22845 3156
imp 22846 89
imp 22847 89
all 22848
imp 22849 89
imp 22850 2874
imp 22851 89
imp 22852 89
imp 1364 22853
imp 22854 89
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
= 174 1752
imp 22862 89
all 22863
imp 22864 89
imp 22865 777
all 22866
all 22867
imp 22868 6721
imp 22869 89
imp 22870 89
imp 753 22871
imp 22872 89
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
all 22877
imp 22878 89
+ 1752 993
= 236 22880
imp 22881 89
all 22882
imp 22883 89
+ 1313 849
= 236 22885
imp 22884 22886
+ 22880 1
= 22888 51
imp 22889 89
all 22890
imp 22891 89
imp 22892 196
imp 22893 89
imp 22887 22894
imp 22895 89
= 7 993
imp 22897 89
all 22898
imp 22899 89
imp 22900 1702
= 1367 5
imp 22902 89
all 22903
imp 22904 89
+ 1752 117
= 22906 132
= 174 7226
imp 22908 89
all 22909
imp 22910 89
imp 22911 777
all 22912
all 22913
imp 22914 7711
imp 22915 89
imp 22916 89
imp 753 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
imp 22925 1785
imp 22926 89
imp 22927 89
imp 1528 22928
imp 22929 89
imp 22930 89
imp 22907 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 22936 89
all 22937
imp 22938 89
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
all 22943
imp 22944 89
imp 22905 22945
imp 22946 89
imp 22901 22947
imp 22948 89
imp 22949 89
imp 22896 22950
imp 22951 89
imp 22952 89
all 22953
imp 22954 89
imp 22955 2440
imp 22956 89
imp 22957 89
imp 22879 22958
imp 22959 89
imp 22960 89
all 22961
imp 22962 89
imp 22963 89
all 22964
imp 22965 89
+ 1717 1067
= 236 22967
imp 22968 89
all 22969
imp 22970 89
imp 22971 22881
+ 22967 1
= 22973 51
imp 22974 89
all 22975
imp 22976 89
imp 22977 196
imp 22978 89
imp 22972 22979
imp 22980 89
= 7 1067
imp 22982 89
all 22983
imp 22984 89
imp 22985 1702
+ 1717 117
= 22987 132
= 174 7358
imp 22989 89
all 22990
imp 22991 89
imp 22992 777
all 22993
all 22994
imp 22995 8041
imp 22996 89
imp 22997 89
imp 753 22998
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
imp 23006 1785
imp 23007 89
imp 23008 89
imp 1528 23009
imp 23010 89
imp 23011 89
imp 22988 23012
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
imp 23023 89
all 23024
imp 23025 89
imp 22375 23026
imp 23027 89
imp 22986 23028
imp 23029 89
imp 23030 89
imp 22981 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
imp 23036 3235
imp 23037 89
imp 23038 89
imp 2188 23039
imp 23040 89
imp 23041 89
all 23042
imp 23043 89
imp 23044 89
all 23045
imp 23046 89
+ 1717 710
= 236 23048
imp 23049 89
all 23050
imp 23051 89
imp 23052 22830
+ 23048 1
= 23054 51
imp 23055 89
all 23056
imp 23057 89
imp 23058 196
imp 23059 89
imp 23053 23060
imp 23061 89
imp 17880 1702
+ 1305 117
= 23064 132
= 174 7357
imp 23066 89
all 23067
imp 23068 89
imp 23069 777
all 23070
all 23071
= 582 8502
imp 23073 89
all 23074
imp 23075 89
+ 8507 132
= 17 23077
imp 23078 89
all 23079
imp 23080 89
imp 23081 89
imp 23076 23082
imp 23083 89
imp 23084 89
imp 23072 23085
imp 23086 89
imp 23087 89
imp 753 23088
imp 23089 89
imp 23090 89
all 23091
imp 23092 89
imp 23093 89
all 23094
imp 23095 89
imp 23096 1785
imp 23097 89
imp 23098 89
imp 1528 23099
imp 23100 89
imp 23101 89
imp 23065 23102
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
imp 22379 23116
imp 23117 89
imp 23063 23118
imp 23119 89
imp 23120 89
imp 23062 23121
imp 23122 89
imp 23123 89
all 23124
imp 23125 89
imp 23126 2440
imp 23127 89
imp 23128 89
imp 2060 23129
imp 23130 89
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
* 2545 1
= 5 23138
imp 23137 23139
imp 23047 23140
+ 1427 1313
= 236 23142
imp 23143 89
all 23144
imp 23145 89
imp 23146 22968
+ 23142 1
= 23148 51
imp 23149 89
all 23150
imp 23151 89
imp 23152 196
imp 23153 89
imp 23147 23154
imp 23155 89
= 7 1313
imp 23157 89
all 23158
imp 23159 89
imp 23160 1702
= 6526 5
imp 23162 89
all 23163
imp 23164 89
+ 1427 117
= 23166 132
= 174 7655
imp 23168 89
all 23169
imp 23170 89
imp 23171 777
all 23172
all 23173
imp 23174 7848
imp 23175 89
imp 23176 89
imp 753 23177
imp 23178 89
imp 23179 89
all 23180
imp 23181 89
imp 23182 89
all 23183
imp 23184 89
imp 23185 1785
imp 23186 89
imp 23187 89
imp 1528 23188
imp 23189 89
imp 23190 89
imp 23167 23191
imp 23192 89
imp 23193 89
all 23194
imp 23195 89
imp 23196 89
all 23197
imp 23198 89
imp 23199 89
all 23200
imp 23201 89
imp 23202 89
all 23203
imp 23204 89
imp 23165 23205
imp 23206 89
imp 23161 23207
imp 23208 89
imp 23209 89
imp 23156 23210
imp 23211 89
imp 23212 89
all 23213
imp 23214 89
imp 23215 3235
imp 23216 89
imp 23217 89
imp 1855 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
imp 23223 89
all 23224
imp 23225 89
+ 1427 799
= 236 23227
imp 23228 89
all 23229
imp 23230 89
imp 23231 23049
+ 23227 1
= 23233 51
imp 23234 89
all 23235
imp 23236 89
imp 23237 196
imp 23238 89
imp 23232 23239
imp 23240 89
imp 17902 1702
+ 1426 117
= 23243 132
= 174 7505
imp 23245 89
all 23246
imp 23247 89
imp 23248 777
all 23249
all 23250
imp 23251 8801
imp 23252 89
imp 23253 89
imp 753 23254
imp 23255 89
imp 23256 89
all 23257
imp 23258 89
imp 23259 89
all 23260
imp 23261 89
imp 23262 1785
imp 23263 89
imp 23264 89
imp 1528 23265
imp 23266 89
imp 23267 89
imp 23244 23268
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
imp 23279 89
all 23280
imp 23281 89
imp 22389 23282
imp 23283 89
imp 23242 23284
imp 23285 89
imp 23286 89
imp 23241 23287
imp 23288 89
imp 23289 89
all 23290
imp 23291 89
imp 23292 2440
imp 23293 89
imp 23294 89
imp 1779 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
imp 23300 89
all 23301
imp 23302 89
* 2540 1
= 5 23304
imp 23303 23305
imp 23226 23306
all 23307
+ 1390 849
= 236 23309
imp 23310 89
all 23311
imp 23312 89
+ 1427 583
= 236 23314
imp 23313 23315
+ 23309 1
= 23317 51
imp 23318 89
all 23319
imp 23320 89
imp 23321 196
imp 23322 89
imp 23316 23323
imp 23324 89
imp 23325 4257
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
imp 23330 3235
imp 23331 89
imp 23332 89
imp 4168 23333
imp 23334 89
imp 23335 89
all 23336
imp 23337 89
imp 23338 89
all 23339
imp 23340 89
+ 1390 532
= 236 23342
imp 23343 89
all 23344
imp 23345 89
imp 23346 21755
+ 23342 1
= 23348 51
imp 23349 89
all 23350
imp 23351 89
imp 23352 196
imp 23353 89
imp 23347 23354
imp 23355 89
imp 23356 3228
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
imp 23361 2440
imp 23362 89
imp 23363 89
imp 1235 23364
imp 23365 89
imp 23366 89
all 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
+ 1313 17
* 23373 1
= 5 23374
imp 23372 23375
imp 23341 23376
all 23377
all 23378
spec 4280 849 5693
spec 23379 117 23380
spec 23308 1 23381
spec 23141 17 23382
imp 21760 89
all 23384
imp 23385 89
= 236 22906
imp 23386 23387
+ 21759 1
= 23389 51
imp 23390 89
all 23391
imp 23392 89
imp 23393 196
imp 23394 89
imp 23388 23395
imp 23396 89
imp 23397 3067
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
imp 23402 3235
imp 23403 89
imp 23404 89
imp 1678 23405
imp 23406 89
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
all 23411
imp 23412 89
= 1 581
+ 532 303
= 23415 21472
+ 1 581
= 23417 42
= 581 17
imp 23418 23419
+ 1 583
= 23421 13
= 583 5
imp 23422 23423
all 23424
spec 46 303 5693
spec 23425 5 23426
spec 23420 532 23427
+ 539 581
= 23429 1
+ 539 17
= 1 23431
refl 21472
law 23433
subst 23432 21472 993 5693 23434
= 1 1067
= 1 23429
+ 532 11769
+ 539 5914
= 23439 1
+ 539 236
= 23441 22797
spec 18935 51 18936
spec 23442 117 23443
subst 23440 22790 22737 22795 23444
= 23429 3101
refl 23415
law 23447
subst 23446 303 11769 12532 23448
subst 23430 23438 22737 23445 23449
subst 23437 23415 22737 23450 23448
subst 22739 22737 23415 23451 22785
subst 23436 22729 23415 23452 22735
subst 23430 993 21472 23435 23453
mp 23416 23428 23454
refl 303
law 23456
subst 23414 303 5 23455 23457
subst 23413 5 303 23458 5693
mp 22966 23383 23459
mp 22861 23460 5693
subst 109 22725 21975 22828 23461
subst 109 21975 21971 22724 23462
mp 22661 5693 5693
intro 23464
intro 23465
mp 22664 5693 23466
intro 23467
dne 23468
mp 21511 23469 5693
subst 8409 1 21971 23463 23470
mp 21972 5693 23471
intro 23472
mp 21513 22714 23473
intro 23474
dne 23475
intro 23476
mp 22665 5693 5693
intro 23478
intro 23479
mp 22667 5693 23480
intro 23481
dne 23482
mp 22665 23477 23483
intro 23484
mp 21506 5693 5693
intro 23486
intro 23487
mp 22667 5693 23488
intro 23489
dne 23490
mp 21506 23485 23491
intro 23492
mp 22668 5693 5693
intro 23494
intro 23495
mp 22670 5693 23496
intro 23497
dne 23498
mp 22668 23493 23499
intro 23500
mp 22660 5693 5693
intro 23502
intro 23503
mp 22670 5693 23504
intro 23505
dne 23506
mp 22660 23501 23507
intro 23508
mp 22671 23509 5693
mp 21972 5693 23510
intro 23511
gen 23512
mp 22673 5693 23513
intro 23514
dne 23515
mp 21970 5693 23516
intro 23517
gen 23518
mp 22676 5693 23519
intro 23520
dne 23521
intro 23522
mp 3630 5693 5693
intro 23524
intro 23525
mp 3632 5693 23526
intro 23527
dne 23528
mp 3630 23523 23529
intro 23530
mp 2572 5693 5693
intro 23532
intro 23533
mp 3632 5693 23534
intro 23535
dne 23536
mp 2572 23531 23537
intro 23538
mp 3633 5693 5693
intro 23540
intro 23541
mp 3635 5693 23542
intro 23543
dne 23544
mp 3633 23539 23545
intro 23546
mp 3464 5693 5693
intro 23548
intro 23549
mp 3635 5693 23550
intro 23551
dne 23552
mp 3464 23547 23553
intro 23554
mp 3636 23555 5693
mp 21732 5693 23556
intro 23557
gen 23558
mp 3638 5693 23559
intro 23560
dne 23561
mp 21730 5693 23562
intro 23563
gen 23564
mp 3641 5693 23565
intro 23566
dne 23567
intro 23568
intro 23569
gen 23570
gen 23571
gen 23572
gen 23573
mp 4344 22659 23574
intro 23575
imp 3535 5161
imp 23577 89
imp 23578 89
imp 2533 23579
imp 23580 89
imp 23581 89
all 23582
imp 23583 89
imp 23584 89
all 23585
imp 23586 89
imp 3531 4308
all 23588
all 23589
all 23590
imp 23591 5188
imp 23592 89
imp 23593 89
imp 2533 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 23599 89
all 23600
imp 23601 89
imp 23602 4291
imp 23587 23603
all 23604
all 23605
imp 20576 23606
imp 4328 23607
all 23608
imp 3418 2610
all 23610
all 23611
all 23612
imp 23613 1541
imp 23614 89
imp 23615 89
imp 2533 23616
imp 23617 89
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
all 23622
imp 23623 89
imp 21282 2586
imp 23625 89
imp 23626 89
all 23627
imp 23628 89
imp 23629 89
all 23630
imp 23631 89
imp 23632 2608
imp 489 23633
imp 3418 23634
all 23635
all 23636
all 23637
imp 23638 1600
imp 23639 89
imp 23640 89
imp 2533 23641
imp 23642 89
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 23649 21308
imp 23624 23650
all 23651
all 23652
imp 21266 23653
ind 4328
mp 23614 5693 6404
intro 23656
dne 23657
mp 1540 6401 23658
intro 23659
mp 23613 5693 5693
intro 23661
intro 23662
mp 23614 5693 23663
intro 23664
dne 23665
mp 23613 23660 23666
intro 23667
mp 23615 5693 5693
intro 23669
intro 23670
mp 23617 5693 23671
intro 23672
dne 23673
mp 23615 23668 23674
intro 23675
mp 23617 5693 6358
intro 23677
dne 23678
mp 2533 23676 23679
intro 23680
mp 23618 23681 5693
mp 3467 5693 23682
intro 23683
gen 23684
mp 23620 5693 23685
intro 23686
dne 23687
mp 2499 5693 23688
intro 23689
gen 23690
mp 23623 5693 23691
intro 23692
dne 23693
subst 4574 5 0 23694 6445
subst 21315 0 5 23695 21368
mp 23639 5693 21391
intro 23697
dne 23698
mp 1599 21388 23699
intro 23700
mp 23638 5693 5693
intro 23702
intro 23703
mp 23639 5693 23704
intro 23705
dne 23706
mp 23638 23701 23707
intro 23708
mp 23640 5693 5693
intro 23710
intro 23711
mp 23642 5693 23712
intro 23713
dne 23714
mp 23640 23709 23715
intro 23716
mp 23642 5693 6358
intro 23718
dne 23719
mp 2533 23717 23720
intro 23721
mp 23643 23722 5693
mp 2499 5693 23723
intro 23724
gen 23725
mp 23645 5693 23726
intro 23727
dne 23728
mp 1702 5693 23729
intro 23730
gen 23731
mp 23648 5693 23732
intro 23733
dne 23734
subst 109 0 758 23696 23735
intro 23736
intro 23737
gen 23738
gen 23739
intro 23740
mp 23654 23655 23741
imp 21446 2586
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
imp 23747 89
all 23748
imp 23749 89
imp 23750 2608
imp 489 23751
imp 21445 23752
all 23753
all 23754
all 23755
imp 23756 1224
imp 23757 89
imp 23758 89
imp 2533 23759
imp 23760 89
imp 23761 89
all 23762
imp 23763 89
imp 23764 89
all 23765
imp 23766 89
imp 21510 2496
imp 21511 2499
imp 23769 89
imp 23768 23770
imp 23771 89
imp 23772 89
imp 21506 23773
imp 23774 89
imp 23775 89
imp 21473 23776
imp 23777 89
imp 23778 89
all 23779
imp 23780 89
imp 23781 89
all 23782
imp 23783 89
imp 23784 5965
imp 23785 89
imp 23786 89
imp 23767 23787
imp 23788 89
imp 23789 89
all 23790
imp 23791 89
imp 23792 89
all 23793
imp 5648 2640
all 23795
all 23796
all 23797
imp 23798 5091
imp 23799 89
imp 23800 89
imp 2533 23801
imp 23802 89
imp 23803 89
all 23804
imp 23805 89
imp 23806 89
all 23807
imp 23808 89
imp 21559 2586
imp 23810 89
imp 23811 89
all 23812
imp 23813 89
imp 23814 89
all 23815
imp 23816 89
imp 23817 2608
imp 489 23818
imp 21558 23819
all 23820
all 23821
all 23822
imp 23823 1353
imp 23824 89
imp 23825 89
imp 2533 23826
imp 23827 89
imp 23828 89
all 23829
imp 23830 89
imp 23831 89
all 23832
imp 23833 89
imp 21623 2496
imp 21624 2499
imp 23836 89
imp 23835 23837
imp 23838 89
imp 23839 89
imp 21619 23840
imp 23841 89
imp 23842 89
imp 21586 23843
imp 23844 89
imp 23845 89
all 23846
imp 23847 89
imp 23848 89
all 23849
imp 23850 89
imp 23851 2713
imp 23852 89
imp 23853 89
imp 23834 23854
imp 23855 89
imp 23856 89
all 23857
imp 23858 89
imp 23859 89
all 23860
imp 23861 89
imp 23809 23862
imp 1707 23863
imp 2537 23752
all 23865
all 23866
all 23867
imp 23868 1014
imp 23869 89
imp 23870 89
imp 2533 23871
imp 23872 89
imp 23873 89
all 23874
imp 23875 89
imp 23876 89
all 23877
imp 23878 89
imp 21675 2586
imp 23880 89
imp 23881 89
all 23882
imp 23883 89
imp 23884 89
all 23885
imp 23886 89
imp 23887 2608
imp 489 23888
imp 2629 23889
all 23890
all 23891
all 23892
imp 23893 2345
imp 23894 89
imp 23895 89
imp 2533 23896
imp 23897 89
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
all 23902
imp 23903 89
imp 21701 2703
imp 23905 89
imp 23906 89
all 23907
imp 23908 89
imp 23909 89
all 23910
imp 23911 89
imp 23912 2713
imp 23913 89
imp 23914 89
imp 23904 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
imp 23920 89
all 23921
imp 23922 89
imp 23879 23923
imp 21659 23924
all 23925
spec 2728 117 5693
spec 23926 17 23927
spec 23864 5 23928
mp 2010 23929 5693
mp 23587 23930 5693
imp 21736 6980
all 23932
all 23933
all 23934
imp 23935 2049
imp 23936 89
imp 23937 89
imp 2533 23938
imp 23939 89
imp 23940 89
all 23941
imp 23942 89
imp 23943 89
all 23944
imp 23945 89
imp 21790 2496
imp 21791 2499
imp 23948 89
imp 23947 23949
imp 23950 89
imp 23951 89
imp 21786 23952
imp 23953 89
imp 23954 89
imp 21753 23955
imp 23956 89
imp 23957 89
all 23958
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
imp 23963 6098
imp 23964 89
imp 23965 89
imp 23946 23966
imp 23967 89
imp 23968 89
all 23969
imp 23970 89
imp 23971 89
all 23972
imp 21823 6701
all 23974
all 23975
all 23976
imp 23977 21840
imp 23978 89
imp 23979 89
imp 2533 23980
imp 23981 89
imp 23982 89
all 23983
imp 23984 89
imp 23985 89
all 23986
imp 23987 89
imp 6690 6865
all 23989
all 23990
all 23991
imp 23992 12598
imp 23993 89
imp 23994 89
imp 2533 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
all 24001
imp 24002 89
imp 7227 2586
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
imp 24008 89
all 24009
imp 24010 89
imp 24011 2608
imp 489 24012
imp 21878 24013
all 24014
all 24015
all 24016
imp 24017 1768
imp 24018 89
imp 24019 89
imp 2533 24020
imp 24021 89
imp 24022 89
all 24023
imp 24024 89
imp 24025 89
all 24026
imp 24027 89
imp 21932 2496
imp 21933 2499
imp 24030 89
imp 24029 24031
imp 24032 89
imp 24033 89
imp 21928 24034
imp 24035 89
imp 24036 89
imp 21895 24037
imp 24038 89
imp 24039 89
all 24040
imp 24041 89
imp 24042 89
all 24043
imp 24044 89
imp 24045 2713
imp 24046 89
imp 24047 89
imp 24028 24048
imp 24049 89
imp 24050 89
all 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
imp 24003 24056
imp 21859 24057
imp 2537 6980
all 24059
all 24060
all 24061
imp 24062 1014
imp 24063 89
imp 24064 89
imp 2533 24065
imp 24066 89
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
all 24071
imp 24072 89
imp 7359 2586
imp 24074 89
imp 24075 89
all 24076
imp 24077 89
imp 24078 89
all 24079
imp 24080 89
imp 24081 2608
imp 489 24082
imp 2629 24083
all 24084
all 24085
all 24086
imp 24087 2345
imp 24088 89
imp 24089 89
imp 2533 24090
imp 24091 89
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
imp 7385 2703
imp 24099 89
imp 24100 89
all 24101
imp 24102 89
imp 24103 89
all 24104
imp 24105 89
imp 24106 2713
imp 24107 89
imp 24108 89
imp 24098 24109
imp 24110 89
imp 24111 89
all 24112
imp 24113 89
imp 24114 89
all 24115
imp 24116 89
imp 24073 24117
imp 7341 24118
all 24119
spec 2728 583 5693
spec 24120 132 24121
spec 24058 17 24122
mp 21855 24123 5693
mp 23988 24124 5693
imp 21736 23889
all 24126
all 24127
all 24128
imp 24129 13984
imp 24130 89
imp 24131 89
imp 2533 24132
imp 24133 89
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
imp 22267 2586
imp 24141 89
imp 24142 89
all 24143
imp 24144 89
imp 24145 89
all 24146
imp 24147 89
imp 24148 2608
imp 489 24149
imp 21878 24150
all 24151
all 24152
all 24153
imp 24154 14011
imp 24155 89
imp 24156 89
imp 2533 24157
imp 24158 89
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
all 24163
imp 24164 89
imp 24017 14038
imp 24166 89
imp 24167 89
imp 2533 24168
imp 24169 89
imp 24170 89
all 24171
imp 24172 89
imp 24173 89
all 24174
imp 24175 89
imp 24176 22304
imp 24165 24177
imp 22310 7466
all 24179
all 24180
all 24181
imp 24182 2397
imp 24183 89
imp 24184 89
imp 2533 24185
imp 24186 89
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
all 24191
imp 24192 89
imp 22310 24083
all 24194
all 24195
all 24196
imp 24197 7433
imp 24198 89
imp 24199 89
imp 2533 24200
imp 24201 89
imp 24202 89
all 24203
imp 24204 89
imp 24205 89
all 24206
imp 24207 89
imp 24208 22351
imp 24193 24209
all 24210
spec 24211 117 22399
spec 24178 5 24212
mp 24140 24213 5693
mp 23946 24214 5693
subst 4574 5 21974 24215 6445
imp 21790 6394
imp 21791 1372
imp 24218 89
imp 24217 24219
imp 24220 89
imp 24221 89
imp 21786 24222
imp 24223 89
imp 24224 89
imp 22407 24225
imp 24226 89
imp 24227 89
all 24228
imp 24229 89
imp 24230 89
all 24231
imp 24232 89
imp 21932 8409
imp 21933 6244
imp 24235 89
imp 24234 24236
imp 24237 89
imp 24238 89
imp 21928 24239
imp 24240 89
imp 24241 89
imp 22425 24242
imp 24243 89
imp 24244 89
all 24245
imp 24246 89
imp 24247 89
all 24248
imp 24249 89
imp 24045 22443
imp 24250 24251
imp 7638 3465
imp 7639 3467
imp 24254 89
imp 24253 24255
imp 24256 89
imp 24257 89
imp 22480 24258
imp 24259 89
imp 24260 89
imp 22447 24261
imp 24262 89
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
all 24267
imp 24268 89
imp 7638 2496
imp 7639 2499
imp 24271 89
imp 24270 24272
imp 24273 89
imp 24274 89
imp 22480 24275
imp 24276 89
imp 24277 89
imp 22499 24278
imp 24279 89
imp 24280 89
all 24281
imp 24282 89
imp 24283 89
all 24284
imp 24285 89
imp 24286 22351
imp 24269 24287
all 24288
imp 21446 3475
imp 24290 89
imp 24291 89
all 24292
imp 24293 89
imp 24294 89
all 24295
imp 24296 89
imp 6699 22528
imp 24297 24298
all 24299
all 24300
spec 4296 539 5693
spec 24301 532 24302
spec 24289 17 24303
spec 24252 1 24304
mp 24233 24305 5693
mp 23963 24306 5693
subst 4378 1 21975 24307 6521
subst 22406 21975 1 24308 22245
subst 22251 21974 5 24216 24309
subst 21973 21976 21971 22250 24310
subst 8409 8 21971 24311 5693
intro 24312
mp 23964 5693 6584
intro 24314
dne 24315
mp 6097 24313 24316
intro 24317
mp 23963 5693 5693
intro 24319
intro 24320
mp 23964 5693 24321
intro 24322
dne 24323
mp 23963 24318 24324
intro 24325
mp 23965 5693 5693
intro 24327
intro 24328
mp 23967 5693 24329
intro 24330
dne 24331
mp 23965 24326 24332
intro 24333
mp 23946 5693 5693
intro 24335
intro 24336
mp 23967 5693 24337
intro 24338
dne 24339
mp 23946 24334 24340
intro 24341
mp 23968 24342 5693
mp 21972 5693 24343
intro 24344
gen 24345
mp 23970 5693 24346
intro 24347
dne 24348
mp 21970 5693 24349
intro 24350
gen 24351
mp 23973 24125 24352
intro 24353
dne 24354
intro 24355
mp 23785 5693 6630
intro 24357
dne 24358
mp 5964 24356 24359
intro 24360
mp 23784 5693 5693
intro 24362
intro 24363
mp 23785 5693 24364
intro 24365
dne 24366
mp 23784 24361 24367
intro 24368
mp 23786 5693 5693
intro 24370
intro 24371
mp 23788 5693 24372
intro 24373
dne 24374
mp 23786 24369 24375
intro 24376
mp 23767 5693 5693
intro 24378
intro 24379
mp 23788 5693 24380
intro 24381
dne 24382
mp 23767 24377 24383
intro 24384
mp 23789 24385 5693
mp 21732 5693 24386
intro 24387
gen 24388
mp 23791 5693 24389
intro 24390
dne 24391
mp 21730 5693 24392
intro 24393
gen 24394
mp 23794 23931 24395
intro 24396
dne 24397
intro 24398
mp 21441 24399 22641
intro 24400
mp 2010 24401 22647
intro 24402
intro 24403
gen 24404
gen 24405
intro 24406
intro 24407
gen 24408
mp 23609 23742 24409
gen 24410
mp 4330 23576 24411
intro 24412
imp 21510 6394
imp 21511 1372
imp 24415 89
imp 24414 24416
imp 24417 89
imp 24418 89
imp 21506 24419
imp 24420 89
imp 24421 89
imp 22660 24422
imp 24423 89
imp 24424 89
all 24425
imp 24426 89
imp 24427 89
all 24428
imp 21510 22678
imp 21511 6244
imp 24431 89
imp 24430 24432
mp 24431 5693 5693
intro 24434
intro 24435
mp 24433 5693 24436
intro 24437
dne 24438
mp 21511 24439 5693
subst 6208 384 0 24440 6210
subst 22677 0 384 24441 22703
mp 24415 5693 5693
intro 24443
intro 24444
mp 24417 5693 24445
intro 24446
dne 24447
mp 21511 24448 5693
subst 8409 0 21971 24442 24449
mp 21972 5693 24450
intro 24451
mp 24430 5693 5693
intro 24453
intro 24454
mp 24433 5693 24455
intro 24456
dne 24457
mp 21510 24458 5693
subst 6208 384 17 24459 6210
subst 4547 17 384 24460 6497
subst 21984 384 17 24461 21987
subst 109 21975 21971 24462 23462
mp 24414 5693 5693
intro 24464
intro 24465
mp 24417 5693 24466
intro 24467
dne 24468
mp 21510 24469 5693
subst 8409 1 21971 24463 24470
mp 21972 5693 24471
intro 24472
mp 21511 24452 24473
intro 24474
dne 24475
intro 24476
mp 24418 5693 5693
intro 24478
intro 24479
mp 24420 5693 24480
intro 24481
dne 24482
mp 24418 24477 24483
intro 24484
mp 24420 5693 23488
intro 24486
dne 24487
mp 21506 24485 24488
intro 24489
mp 24421 5693 5693
intro 24491
intro 24492
mp 24423 5693 24493
intro 24494
dne 24495
mp 24421 24490 24496
intro 24497
mp 24423 5693 23504
intro 24499
dne 24500
mp 22660 24498 24501
intro 24502
mp 24424 24503 5693
mp 21972 5693 24504
intro 24505
gen 24506
mp 24426 5693 24507
intro 24508
dne 24509
mp 21970 5693 24510
intro 24511
gen 24512
mp 24429 5693 24513
intro 24514
dne 24515
intro 24516
mp 3471 5693 5693
intro 24518
intro 24519
mp 3473 5693 24520
intro 24521
dne 24522
mp 3471 24517 24523
intro 24524
mp 3473 5693 23534
intro 24526
dne 24527
mp 2572 24525 24528
intro 24529
mp 3474 5693 5693
intro 24531
intro 24532
mp 3476 5693 24533
intro 24534
dne 24535
mp 3474 24530 24536
intro 24537
mp 3476 5693 23550
intro 24539
dne 24540
mp 3464 24538 24541
intro 24542
mp 3477 24543 5693
mp 21732 5693 24544
intro 24545
gen 24546
mp 3479 5693 24547
intro 24548
dne 24549
mp 21730 5693 24550
intro 24551
gen 24552
mp 3482 5693 24553
intro 24554
dne 24555
intro 24556
intro 24557
gen 24558
gen 24559
gen 24560
gen 24561
mp 4297 24413 24562
intro 24563
= 2287 0
imp 24565 89
= 1164 198
imp 24567 89
all 24568
spec 203 2287 5693
mp 24566 24570 5693
* 1164 5
= 17 24572
* 9178 5
* 1926 17
= 1 24575
* 4941 17
= 15839 24577
= 1 1926
refl 1164
law 24580
subst 24579 1164 198 5693 24581
* 6 17
= 24583 1
+ 64 5
= 1 24577
= 24577 1
* 236 5
* 8964 17
= 24589 1
+ 5 64
spec 15755 64 15756
+ 739 64
* 5 17
+ 6245 24594
+ 1 24594
= 24595 24596
refl 24593
law 24598
subst 24597 739 5 15731 24599
spec 9016 1 9017
spec 9015 5 24601
subst 24590 24593 24591 24600 24602
subst 24590 24591 24585 24592 24603
= 24577 15839
refl 24574
law 24606
subst 24605 9178 236 9995 24607
subst 24587 24588 24585 24604 24608
subst 24586 24574 24585 24609 24607
= 24583 15839
* 198 5
refl 24612
law 24613
subst 24611 198 236 10711 24614
subst 24584 24588 24585 24604 24615
subst 24584 24585 24574 24610 24616
subst 24578 198 1164 24582 24617
refl 24572
law 24619
subst 24576 24572 24574 24618 24620
imp 18082 196
= 1379 532
imp 1340 2851
imp 24624 89
imp 24625 89
imp 24623 24626
imp 24627 89
imp 24628 89
all 24629
imp 24630 89
imp 24631 89
all 24632
imp 24633 89
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
all 24638
imp 24639 89
imp 19275 24640
imp 24641 89
imp 24622 24642
imp 24643 89
imp 24644 3235
imp 24645 89
imp 24646 89
imp 1364 24647
imp 24648 89
imp 24649 89
all 24650
imp 24651 89
imp 24652 89
all 24653
imp 24654 89
= 174 3781
imp 24656 89
all 24657
imp 24658 89
imp 24659 777
all 24660
all 24661
s 3929
* 24663 5
s 24664
= 582 24665
imp 24666 89
all 24667
imp 24668 89
* 1 24665
+ 24670 132
= 17 24671
imp 24672 89
all 24673
imp 24674 89
imp 24675 89
imp 24669 24676
imp 24677 89
imp 24678 89
imp 24662 24679
imp 24680 89
imp 24681 89
imp 753 24682
imp 24683 89
imp 24684 89
all 24685
imp 24686 89
imp 24687 89
all 24688
imp 24689 89
s 3758
+ 24691 1
= 24692 3769
imp 24693 89
all 24694
imp 24695 89
imp 24696 196
+ 3769 1
= 24698 3758
imp 24699 89
all 24700
imp 24701 89
+ 3818 117
= 24703 3769
= 1174 3821
imp 24705 89
all 24706
imp 24707 89
+ 3826 384
= 17 24709
imp 24710 89
all 24711
imp 24712 89
imp 24713 89
imp 24708 24714
imp 24715 89
imp 24716 89
imp 3817 24717
imp 24718 89
imp 24719 89
imp 753 24720
imp 24721 89
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
all 24726
imp 24727 89
= 582 3942
imp 24729 89
all 24730
imp 24731 89
+ 3947 132
= 17 24733
imp 24734 89
all 24735
imp 24736 89
imp 24737 89
imp 24732 24738
imp 24739 89
imp 24740 89
imp 3939 24741
imp 24742 89
imp 24743 89
imp 753 24744
imp 24745 89
imp 24746 89
all 24747
imp 24748 89
imp 24749 89
all 24750
imp 24751 89
imp 24752 1859
imp 24753 89
imp 24754 89
imp 24728 24755
imp 24756 89
imp 24757 89
imp 24704 24758
imp 24759 89
imp 24760 89
all 24761
imp 24762 89
imp 24763 89
all 24764
imp 24765 89
imp 24766 89
all 24767
imp 24768 89
imp 24769 89
all 24770
imp 24771 89
imp 24702 24772
imp 24773 89
imp 24697 24774
imp 24775 89
imp 24776 2874
imp 24777 89
imp 24778 89
imp 24690 24779
imp 24780 89
imp 24781 89
all 24782
imp 24783 89
imp 24784 89
all 24785
imp 24786 89
= 3757 3771
imp 24788 89
all 24789
imp 24790 89
imp 24791 196
+ 3771 1
= 24793 3755
imp 24794 89
all 24795
imp 24796 89
+ 3781 117
= 24798 3771
+ 1381 51
= 174 24800
imp 24801 89
all 24802
imp 24803 89
imp 24804 777
all 24805
all 24806
s 3968
* 24808 5
s 24809
= 582 24810
imp 24811 89
all 24812
imp 24813 89
* 1 24810
+ 24815 132
= 17 24816
imp 24817 89
all 24818
imp 24819 89
imp 24820 89
imp 24814 24821
imp 24822 89
imp 24823 89
imp 24807 24824
imp 24825 89
imp 24826 89
imp 753 24827
imp 24828 89
imp 24829 89
all 24830
imp 24831 89
imp 24832 89
all 24833
imp 24834 89
imp 24835 1859
imp 24836 89
imp 24837 89
imp 3809 24838
imp 24839 89
imp 24840 89
imp 24799 24841
imp 24842 89
imp 24843 89
all 24844
imp 24845 89
imp 24846 89
all 24847
imp 24848 89
imp 24849 89
all 24850
imp 24851 89
imp 24852 89
all 24853
imp 24854 89
imp 24797 24855
imp 24856 89
imp 24792 24857
imp 24858 89
= 384 59
imp 24860 89
imp 24859 24861
imp 24862 89
imp 24863 89
imp 3846 24864
imp 24865 89
imp 24866 89
all 24867
imp 24868 89
imp 24869 89
all 24870
imp 24871 89
imp 20162 196
= 3101 132
imp 24874 89
all 24875
imp 24876 89
= 3106 539
imp 3131 1859
imp 24879 89
imp 24880 89
imp 2036 24881
imp 24882 89
imp 24883 89
imp 24878 24884
imp 24885 89
imp 24886 89
all 24887
imp 24888 89
imp 24889 89
all 24890
imp 24891 89
imp 24892 89
all 24893
imp 24894 89
imp 24895 89
all 24896
imp 24897 89
imp 24877 24898
imp 24899 89
imp 24873 24900
imp 24901 89
imp 24902 2440
imp 24903 89
imp 24904 89
imp 2060 24905
imp 24906 89
imp 24907 89
all 24908
imp 24909 89
imp 24910 89
all 24911
imp 24912 89
* 4941 1
= 117 24914
imp 24913 24915
imp 24872 24916
= 582 3784
imp 24918 89
all 24919
imp 24920 89
+ 3789 132
= 17 24922
imp 24923 89
all 24924
imp 24925 89
imp 24926 89
imp 24921 24927
imp 24928 89
imp 24929 89
imp 3780 24930
imp 24931 89
imp 24932 89
imp 753 24933
imp 24934 89
imp 24935 89
all 24936
imp 24937 89
imp 24938 89
all 24939
imp 24940 89
s 3918
+ 24942 1
= 24943 3929
imp 24944 89
all 24945
imp 24946 89
imp 24947 196
+ 3929 1
= 24949 3918
imp 24950 89
all 24951
imp 24952 89
+ 3810 117
= 24954 3929
= 1174 3978
imp 24956 89
all 24957
imp 24958 89
+ 3983 384
= 17 24960
imp 24961 89
all 24962
imp 24963 89
imp 24964 89
imp 24959 24965
imp 24966 89
imp 24967 89
imp 3975 24968
imp 24969 89
imp 24970 89
imp 753 24971
imp 24972 89
imp 24973 89
all 24974
imp 24975 89
imp 24976 89
all 24977
imp 24978 89
+ 7357 51
= 174 24980
imp 24981 89
all 24982
imp 24983 89
imp 24984 777
all 24985
all 24986
s 3932
* 24988 5
s 24989
= 582 24990
imp 24991 89
all 24992
imp 24993 89
* 1 24990
+ 24995 132
= 17 24996
imp 24997 89
all 24998
imp 24999 89
imp 25000 89
imp 24994 25001
imp 25002 89
imp 25003 89
imp 24987 25004
imp 25005 89
imp 25006 89
imp 753 25007
imp 25008 89
imp 25009 89
all 25010
imp 25011 89
imp 25012 89
all 25013
imp 25014 89
imp 25015 1859
imp 25016 89
imp 25017 89
imp 24979 25018
imp 25019 89
imp 25020 89
imp 24955 25021
imp 25022 89
imp 25023 89
all 25024
imp 25025 89
imp 25026 89
all 25027
imp 25028 89
imp 25029 89
all 25030
imp 25031 89
imp 25032 89
all 25033
imp 25034 89
imp 24953 25035
imp 25036 89
imp 24948 25037
imp 25038 89
imp 25039 3235
imp 25040 89
imp 25041 89
imp 24941 25042
imp 25043 89
imp 25044 89
all 25045
imp 25046 89
imp 25047 89
all 25048
imp 25049 89
= 1174 710
imp 25051 89
all 25052
imp 25053 89
imp 25054 196
= 18932 384
imp 25056 89
all 25057
imp 25058 89
= 23064 710
imp 23096 1859
imp 25061 89
imp 25062 89
imp 1744 25063
imp 25064 89
imp 25065 89
imp 25060 25066
imp 25067 89
imp 25068 89
all 25069
imp 25070 89
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
imp 25077 89
all 25078
imp 25079 89
imp 25059 25080
imp 25081 89
imp 25055 25082
imp 25083 89
imp 25084 2440
imp 25085 89
imp 25086 89
imp 1779 25087
imp 25088 89
imp 25089 89
all 25090
imp 25091 89
imp 25092 89
all 25093
imp 25094 89
* 3872 1
= 5 25096
imp 25095 25097
imp 25050 25098
all 25099
spec 4112 1 5693
spec 4111 117 25101
spec 25100 17 25102
spec 24917 5 25103
= 685 3771
imp 25105 89
all 25106
imp 25107 89
imp 25108 196
= 24793 117
imp 25110 89
all 25111
imp 25112 89
= 24798 532
imp 1340 24838
imp 25115 89
imp 25116 89
imp 25114 25117
imp 25118 89
imp 25119 89
all 25120
imp 25121 89
imp 25122 89
all 25123
imp 25124 89
imp 25125 89
all 25126
imp 25127 89
imp 25128 89
all 25129
imp 25130 89
imp 25113 25131
imp 25132 89
imp 25109 25133
imp 25134 89
imp 25135 24861
imp 25136 89
imp 25137 89
imp 3846 25138
imp 25139 89
imp 25140 89
all 25141
imp 25142 89
imp 25143 89
all 25144
imp 25145 89
subst 10694 9178 236 9995 10709
subst 10693 236 9178 25147 10711
subst 10694 198 1164 24582 25148
s 3079
+ 25150 1
= 25151 117
imp 25152 89
all 25153
imp 25154 89
imp 25155 196
= 118 3079
imp 25157 89
all 25158
imp 25159 89
+ 1305 1166
= 2011 25161
+ 7357 1381
= 174 25163
imp 25164 89
all 25165
imp 25166 89
imp 25167 777
all 25168
all 25169
+ 1418 1389
s 25171
* 25172 5
s 25173
= 1174 25174
imp 25175 89
all 25176
imp 25177 89
* 1 25174
+ 25179 384
= 17 25180
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
imp 25178 25185
imp 25186 89
imp 25187 89
imp 25170 25188
imp 25189 89
imp 25190 89
imp 753 25191
imp 25192 89
imp 25193 89
all 25194
imp 25195 89
imp 25196 89
all 25197
imp 25198 89
imp 25199 2088
imp 25200 89
imp 25201 89
imp 25162 25202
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
imp 25160 25216
imp 25217 89
imp 25156 25218
imp 25219 89
imp 25220 24861
imp 25221 89
imp 25222 89
imp 1678 25223
imp 25224 89
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
all 25229
imp 25230 89
subst 12517 3758 11769 12487 12530
subst 12516 11769 3758 25232 12532
+ 384 581
= 236 25234
imp 25235 89
all 25236
imp 25237 89
+ 51 1164
+ 132 303
= 25239 25240
imp 25238 25241
+ 25234 1
= 25243 51
imp 25244 89
all 25245
imp 25246 89
= 1164 0
imp 25247 25248
imp 25249 89
imp 25242 25250
imp 25251 89
+ 710 993
= 236 25253
imp 25254 89
all 25255
imp 25256 89
imp 25257 4170
+ 25253 1
= 25259 51
imp 25260 89
all 25261
imp 25262 89
imp 25263 196
imp 25264 89
imp 25258 25265
imp 25266 89
imp 25267 22950
imp 25268 89
imp 25269 89
all 25270
imp 25271 89
imp 25272 2874
imp 25273 89
imp 25274 89
imp 22879 25275
imp 25276 89
imp 25277 89
all 25278
imp 25279 89
imp 25280 89
all 25281
imp 25282 89
+ 799 1067
= 236 25284
imp 25285 89
all 25286
imp 25287 89
imp 25288 25254
+ 25284 1
= 25290 51
imp 25291 89
all 25292
imp 25293 89
imp 25294 196
imp 25295 89
imp 25289 25296
imp 25297 89
imp 25298 23031
imp 25299 89
imp 25300 89
all 25301
imp 25302 89
imp 25303 24861
imp 25304 89
imp 25305 89
imp 2188 25306
imp 25307 89
imp 25308 89
all 25309
imp 25310 89
imp 25311 89
all 25312
imp 25313 89
imp 4175 89
all 25315
imp 25316 89
imp 25317 25235
+ 4174 1
= 25319 51
imp 25320 89
all 25321
imp 25322 89
imp 25323 196
imp 25324 89
imp 25318 25325
imp 25326 89
imp 2537 196
= 1367 117
imp 25329 89
all 25330
imp 25331 89
= 22906 532
imp 22925 1859
imp 25334 89
imp 25335 89
imp 1340 25336
imp 25337 89
imp 25338 89
imp 25333 25339
imp 25340 89
imp 25341 89
all 25342
imp 25343 89
imp 25344 89
all 25345
imp 25346 89
imp 25347 89
all 25348
imp 25349 89
imp 25350 89
all 25351
imp 25352 89
imp 25332 25353
imp 25354 89
imp 25328 25355
imp 25356 89
imp 25357 24861
imp 25358 89
imp 25359 89
imp 2188 25360
imp 25361 89
imp 25362 89
all 25363
imp 25364 89
imp 25365 89
all 25366
imp 25367 89
imp 25327 25368
imp 25314 25369
+ 1166 1313
= 236 25371
imp 25372 89
all 25373
imp 25374 89
imp 25375 25285
+ 25371 1
= 25377 51
imp 25378 89
all 25379
imp 25380 89
imp 25381 196
imp 25382 89
imp 25376 25383
imp 25384 89
imp 25385 23210
imp 25386 89
imp 25387 89
all 25388
imp 25389 89
imp 25390 3235
imp 25391 89
imp 25392 89
imp 1855 25393
imp 25394 89
imp 25395 89
all 25396
imp 25397 89
imp 25398 89
all 25399
imp 25400 89
imp 3531 196
= 22371 117
imp 25403 89
all 25404
imp 25405 89
= 22987 532
imp 23006 1859
imp 25408 89
imp 25409 89
imp 1340 25410
imp 25411 89
imp 25412 89
imp 25407 25413
imp 25414 89
imp 25415 89
all 25416
imp 25417 89
imp 25418 89
all 25419
imp 25420 89
imp 25421 89
all 25422
imp 25423 89
imp 25424 89
all 25425
imp 25426 89
imp 25406 25427
imp 25428 89
imp 25402 25429
imp 25430 89
imp 25431 3235
imp 25432 89
imp 25433 89
imp 1855 25434
imp 25435 89
imp 25436 89
all 25437
imp 25438 89
imp 25439 89
all 25440
imp 25441 89
imp 4185 25442
imp 25401 25443
all 25444
+ 1305 532
= 236 25446
imp 25447 89
all 25448
imp 25449 89
+ 1166 384
= 236 25451
imp 25450 25452
+ 25446 1
= 25454 51
imp 25455 89
all 25456
imp 25457 89
imp 25458 196
imp 25459 89
imp 25453 25460
imp 25461 89
imp 25462 3228
imp 25463 89
imp 25464 89
all 25465
imp 25466 89
imp 25467 3235
imp 25468 89
imp 25469 89
imp 1235 25470
imp 25471 89
imp 25472 89
all 25473
imp 25474 89
imp 25475 89
all 25476
imp 25477 89
= 236 2383
imp 25479 89
all 25480
imp 25481 89
= 236 23431
imp 25482 25483
+ 2383 1
= 25485 51
imp 25486 89
all 25487
imp 25488 89
imp 25489 196
imp 25490 89
imp 25484 25491
imp 25492 89
imp 25493 3291
imp 25478 25494
all 25495
all 25496
spec 3296 132 5693
spec 25497 303 25498
spec 25445 17 25499
spec 25370 1164 25500
mp 25283 25501 5693
imp 25235 25327
= 8 4174
= 25 4169
imp 25505 89
all 25506
imp 25507 89
imp 25508 25504
= 4177 17
imp 25510 89
all 25511
imp 25512 89
imp 25513 196
imp 25514 89
imp 25509 25515
imp 25516 89
imp 25504 25517
all 25518
spec 4116 25240 5693
spec 25519 51 25520
spec 25503 1164 25521
+ 51 1926
= 25523 1
+ 51 1077
= 1 25234
= 25234 1
+ 132 11769
+ 384 5914
= 25529 1
= 25523 236
spec 16537 117 16538
refl 25239
law 25533
subst 25531 1164 1077 25532 25534
+ 384 236
+ 51 2378
= 25536 25537
spec 18639 51 18640
spec 25538 117 25539
subst 25530 25239 25525 25535 25540
= 25234 2378
refl 25240
law 25543
subst 25542 303 11769 12532 25544
subst 25527 25528 25525 25541 25545
subst 25526 25240 25525 25546 25544
subst 25524 25525 25240 25547 25535
mp 25241 25522 25548
mp 25252 25502 25549
subst 25231 303 3758 25233 25550
subst 25146 1164 9178 25149 25551
mp 24787 25104 25552
imp 3161 3235
imp 25554 89
imp 25555 89
imp 1364 25556
imp 25557 89
imp 25558 89
all 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
+ 799 710
= 236 25565
imp 25566 89
all 25567
imp 25568 89
imp 25569 3080
+ 25565 1
= 25571 51
imp 25572 89
all 25573
imp 25574 89
imp 25575 196
imp 25576 89
imp 25570 25577
imp 25578 89
imp 25579 23121
imp 25580 89
imp 25581 89
all 25582
imp 25583 89
imp 25584 2874
imp 25585 89
imp 25586 89
imp 2060 25587
imp 25588 89
imp 25589 89
all 25590
imp 25591 89
imp 25592 89
all 25593
imp 25594 89
imp 3578 196
= 3101 117
imp 25597 89
all 25598
imp 25599 89
= 3106 532
imp 1340 24881
imp 25602 89
imp 25603 89
imp 25601 25604
imp 25605 89
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
all 25610
imp 25611 89
imp 25612 89
all 25613
imp 25614 89
imp 25615 89
all 25616
imp 25617 89
imp 25600 25618
imp 25619 89
imp 25596 25620
imp 25621 89
imp 25622 2874
imp 25623 89
imp 25624 89
imp 2060 25625
imp 25626 89
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
all 25631
imp 25632 89
imp 2372 25633
imp 25595 25634
+ 1166 799
= 236 25636
imp 25637 89
all 25638
imp 25639 89
imp 25640 25566
+ 25636 1
= 25642 51
imp 25643 89
all 25644
imp 25645 89
imp 25646 196
imp 25647 89
imp 25641 25648
imp 25649 89
imp 25650 23287
imp 25651 89
imp 25652 89
all 25653
imp 25654 89
imp 25655 3235
imp 25656 89
imp 25657 89
imp 1779 25658
imp 25659 89
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
all 25664
imp 25665 89
imp 3501 196
= 23064 532
imp 1340 25063
imp 25669 89
imp 25670 89
imp 25668 25671
imp 25672 89
imp 25673 89
all 25674
imp 25675 89
imp 25676 89
all 25677
imp 25678 89
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
imp 21045 25685
imp 25686 89
imp 25667 25687
imp 25688 89
imp 25689 3235
imp 25690 89
imp 25691 89
imp 1779 25692
imp 25693 89
imp 25694 89
all 25695
imp 25696 89
imp 25697 89
all 25698
imp 25699 89
imp 3193 25700
imp 25666 25701
all 25702
spec 25497 117 25498
spec 25703 5 25704
spec 25635 1 25705
mp 25564 25706 5693
imp 2362 2372
= 8 2357
= 25 3084
imp 25710 89
all 25711
imp 25712 89
imp 25713 25709
= 3185 17
imp 25715 89
all 25716
imp 25717 89
imp 25718 196
imp 25719 89
imp 25714 25720
imp 25721 89
imp 25709 25722
all 25723
spec 4116 1164 5693
spec 25724 51 25725
spec 25708 1 25726
= 8964 1
subst 24579 1164 9178 25149 24581
subst 25728 9178 1164 25729 25147
mp 2283 25727 25730
mp 2996 25707 25731
mp 24655 25553 25732
subst 3465 24574 24572 24621 25733
mp 24573 5693 25734
intro 25735
gen 25736
mp 24569 24571 25737
intro 25738
dne 25739
mp 4275 5693 25740
intro 25741
= 1 24572
= 64 0
subst 20907 2287 0 5693 20909
subst 25744 0 2287 25745 18478
refl 4274
law 25747
subst 25743 4274 0 25746 25748
s 2357
+ 25750 1
= 25751 583
imp 25752 89
all 25753
imp 25754 89
imp 25755 196
= 1174 2357
imp 25757 89
all 25758
imp 25759 89
+ 1067 117
= 25761 25565
= 174 25171
imp 25763 89
all 25764
imp 25765 89
imp 25766 777
all 25767
all 25768
+ 1426 1305
s 25770
* 25771 5
s 25772
= 1174 25773
imp 25774 89
all 25775
imp 25776 89
* 1 25773
+ 25778 384
= 17 25779
imp 25780 89
all 25781
imp 25782 89
imp 25783 89
imp 25777 25784
imp 25785 89
imp 25786 89
imp 25769 25787
imp 25788 89
imp 25789 89
imp 753 25790
imp 25791 89
imp 25792 89
all 25793
imp 25794 89
imp 25795 89
all 25796
imp 25797 89
imp 1897 7254
imp 25799 89
imp 25800 89
imp 753 25801
imp 25802 89
imp 25803 89
all 25804
imp 25805 89
imp 25806 89
all 25807
imp 25808 89
imp 25809 1859
imp 25810 89
imp 25811 89
imp 25798 25812
imp 25813 89
imp 25814 89
imp 25762 25815
imp 25816 89
imp 25817 89
all 25818
imp 25819 89
imp 25820 89
all 25821
imp 25822 89
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
all 25827
imp 25828 89
imp 25760 25829
imp 25830 89
imp 25756 25831
imp 25832 89
imp 25833 3235
imp 25834 89
imp 25835 89
imp 4168 25836
imp 25837 89
imp 25838 89
all 25839
imp 25840 89
imp 25841 89
all 25842
imp 25843 89
= 3537 303
imp 25845 89
all 25846
imp 25847 89
s 1926
+ 25849 1
= 25850 581
imp 25851 89
all 25852
imp 25853 89
s 3084
+ 25855 1
= 25856 849
imp 25857 89
all 25858
imp 25859 89
imp 25860 196
= 4039 3084
imp 25862 89
all 25863
imp 25864 89
= 4195 25636
+ 1381 1418
= 174 25867
imp 25868 89
all 25869
imp 25870 89
imp 25871 777
all 25872
all 25873
+ 1389 1426
s 25875
* 25876 5
s 25877
= 1174 25878
imp 25879 89
all 25880
imp 25881 89
* 1 25878
+ 25883 384
= 17 25884
imp 25885 89
all 25886
imp 25887 89
imp 25888 89
imp 25882 25889
imp 25890 89
imp 25891 89
imp 25874 25892
imp 25893 89
imp 25894 89
imp 753 25895
imp 25896 89
imp 25897 89
all 25898
imp 25899 89
imp 25900 89
all 25901
imp 25902 89
imp 4232 1859
imp 25904 89
imp 25905 89
imp 25903 25906
imp 25907 89
imp 25908 89
imp 25866 25909
imp 25910 89
imp 25911 89
all 25912
imp 25913 89
imp 25914 89
all 25915
imp 25916 89
imp 25917 89
all 25918
imp 25919 89
imp 25920 89
all 25921
imp 25922 89
imp 25865 25923
imp 25924 89
imp 25861 25925
imp 25926 89
imp 25927 2440
imp 25928 89
imp 25929 89
imp 22879 25930
imp 25931 89
imp 25932 89
all 25933
imp 25934 89
imp 25935 89
all 25936
imp 25937 89
imp 25938 196
imp 25854 25939
= 25751 17
imp 25941 89
all 25942
imp 25943 89
= 25151 132
imp 25945 89
all 25946
imp 25947 89
imp 25948 196
= 133 3079
imp 25950 89
all 25951
imp 25952 89
= 1708 25161
imp 25199 2889
imp 25955 89
imp 25956 89
imp 25954 25957
imp 25958 89
imp 25959 89
all 25960
imp 25961 89
imp 25962 89
all 25963
imp 25964 89
imp 25965 89
all 25966
imp 25967 89
imp 25968 89
all 25969
imp 25970 89
imp 25953 25971
imp 25972 89
imp 25949 25973
imp 25974 89
imp 25975 2440
imp 25976 89
imp 25977 89
imp 2356 25978
imp 25979 89
imp 25980 89
all 25981
imp 25982 89
imp 25983 89
all 25984
imp 25985 89
imp 25986 196
imp 25944 25987
all 25988
spec 4132 2287 5693
spec 25989 173 25990
spec 25940 5 25991
spec 240 17 5693
subst 20592 0 2287 25745 25993
mp 25848 25992 25994
= 236 25240
imp 25996 89
all 25997
imp 25998 89
+ 51 2287
+ 117 173
= 26000 26001
imp 25999 26002
+ 25240 1
= 26004 51
imp 26005 89
all 26006
imp 26007 89
imp 26008 24565
imp 26009 89
imp 26003 26010
imp 26011 89
imp 25238 25996
imp 25247 196
imp 26014 89
imp 26013 26015
imp 26016 89
= 685 849
imp 26018 89
all 26019
imp 26020 89
imp 26021 196
= 4039 117
imp 26023 89
all 26024
imp 26025 89
= 4195 532
imp 1340 25906
imp 26028 89
imp 26029 89
imp 26027 26030
imp 26031 89
imp 26032 89
all 26033
imp 26034 89
imp 26035 89
all 26036
imp 26037 89
imp 26038 89
all 26039
imp 26040 89
imp 26041 89
all 26042
imp 26043 89
imp 26026 26044
imp 26045 89
imp 26022 26046
imp 26047 89
imp 26048 2874
imp 26049 89
imp 26050 89
imp 22879 26051
imp 26052 89
imp 26053 89
all 26054
imp 26055 89
imp 26056 89
all 26057
imp 26058 89
imp 26017 26059
imp 25283 26060
imp 25303 3235
imp 26062 89
imp 26063 89
imp 2188 26064
imp 26065 89
imp 26066 89
all 26067
imp 26068 89
imp 26069 89
all 26070
imp 26071 89
imp 25357 3235
imp 26073 89
imp 26074 89
imp 2188 26075
imp 26076 89
imp 26077 89
all 26078
imp 26079 89
imp 26080 89
all 26081
imp 26082 89
imp 25327 26083
imp 26072 26084
all 26085
+ 1166 532
= 236 26087
imp 26088 89
all 26089
imp 26090 89
+ 799 384
= 236 26092
imp 26091 26093
+ 26087 1
= 26095 51
imp 26096 89
all 26097
imp 26098 89
imp 26099 196
imp 26100 89
imp 26094 26101
imp 26102 89
imp 26103 3228
imp 26104 89
imp 26105 89
all 26106
imp 26107 89
imp 26108 3235
imp 26109 89
imp 26110 89
imp 1235 26111
imp 26112 89
imp 26113 89
all 26114
imp 26115 89
imp 26116 89
all 26117
imp 26118 89
= 236 1708
imp 26120 89
all 26121
imp 26122 89
= 236 19276
imp 26123 26124
+ 1708 1
= 26126 51
imp 26127 89
all 26128
imp 26129 89
imp 26130 196
imp 26131 89
imp 26125 26132
imp 26133 89
imp 26134 3291
imp 26119 26135
all 26136
all 26137
spec 3296 117 5693
spec 26138 173 26139
spec 26086 5 26140
spec 26061 2287 26141
mp 4273 26142 5693
imp 25996 26017
= 8 25234
= 25 4174
imp 26146 89
all 26147
imp 26148 89
imp 26149 26145
= 25319 17
imp 26151 89
all 26152
imp 26153 89
imp 26154 196
imp 26155 89
imp 26150 26156
imp 26157 89
imp 26145 26158
all 26159
spec 4116 26001 5693
spec 26160 51 26161
spec 26144 2287 26162
= 25239 1
+ 51 4617
= 1 25240
= 25240 1
+ 117 11767
= 25528 1
= 25239 236
refl 26000
law 26171
subst 26170 2287 4617 16476 26172
spec 22747 17 22748
subst 26169 26000 26165 26173 26174
= 25240 133
refl 26001
law 26177
subst 26176 173 11767 11849 26178
subst 26167 26168 26165 26175 26179
subst 26166 26001 26165 26180 26178
subst 26164 26165 26001 26181 26173
mp 26002 26163 26182
mp 26012 26143 26183
mp 25844 25995 26184
subst 2496 0 4274 25749 26185
mp 4275 5693 26186
intro 26187
mp 24566 25742 26188
intro 26189
dne 26190
intro 26191
intro 26192
gen 26193
gen 26194
gen 26195
gen 26196
mp 4281 24564 26197
intro 26198
imp 1643 89
all 26200
spec 893 5 5693
mul0 1
law 26203
imp 2005 1162
imp 2060 1275
imp 26206 89
imp 26207 89
imp 2036 26208
imp 26209 89
imp 26210 89
imp 2012 26211
imp 26212 89
imp 26213 89
all 26214
imp 26215 89
imp 26216 89
all 26217
imp 26218 89
imp 26219 89
all 26220
imp 26221 89
imp 26222 89
all 26223
imp 26224 89
imp 2010 26225
imp 26226 89
imp 26205 26227
imp 26228 89
imp 4094 3235
imp 26230 89
imp 26231 89
imp 1235 26232
imp 26233 89
imp 26234 89
all 26235
imp 26236 89
imp 26237 89
all 26238
imp 26239 89
= 22371 539
imp 26241 89
all 26242
imp 26243 89
imp 26244 196
= 3101 710
imp 26246 89
all 26247
imp 26248 89
= 3106 1305
= 1174 8502
imp 26251 89
all 26252
imp 26253 89
+ 8507 384
= 17 26255
imp 26256 89
all 26257
imp 26258 89
imp 26259 89
imp 26254 26260
imp 26261 89
imp 26262 89
imp 23072 26263
imp 26264 89
imp 26265 89
imp 753 26266
imp 26267 89
imp 26268 89
all 26269
imp 26270 89
imp 26271 89
all 26272
imp 26273 89
imp 26274 24881
imp 26275 89
imp 26276 89
imp 26250 26277
imp 26278 89
imp 26279 89
all 26280
imp 26281 89
imp 26282 89
all 26283
imp 26284 89
imp 26285 89
all 26286
imp 26287 89
imp 26288 89
all 26289
imp 26290 89
imp 26249 26291
imp 26292 89
imp 26245 26293
imp 26294 89
imp 26295 24861
imp 26296 89
imp 26297 89
imp 2060 26298
imp 26299 89
imp 26300 89
all 26301
imp 26302 89
imp 26303 89
all 26304
imp 26305 89
imp 4094 3234
imp 1235 26307
imp 26306 26308
all 26309
= 6526 710
imp 26311 89
all 26312
imp 26313 89
imp 26314 196
= 18932 799
imp 26316 89
all 26317
imp 26318 89
= 23064 1426
= 1174 8555
imp 26321 89
all 26322
imp 26323 89
+ 8560 384
= 17 26325
imp 26326 89
all 26327
imp 26328 89
imp 26329 89
imp 26324 26330
imp 26331 89
imp 26332 89
imp 23251 26333
imp 26334 89
imp 26335 89
imp 753 26336
imp 26337 89
imp 26338 89
all 26339
imp 26340 89
imp 26341 89
all 26342
imp 26343 89
imp 26344 25063
imp 26345 89
imp 26346 89
imp 26320 26347
imp 26348 89
imp 26349 89
all 26350
imp 26351 89
imp 26352 89
all 26353
imp 26354 89
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
all 26359
imp 26360 89
imp 26319 26361
imp 26362 89
imp 26315 26363
imp 26364 89
imp 26365 2874
imp 26366 89
imp 26367 89
imp 1779 26368
imp 26369 89
imp 26370 89
all 26371
imp 26372 89
imp 26373 89
all 26374
imp 26375 89
imp 2872 2439
imp 1364 26377
imp 26376 26378
all 26379
all 26380
= 7589 532
imp 26382 89
all 26383
imp 26384 89
imp 26385 196
= 1374 1166
imp 26387 89
all 26388
imp 26389 89
= 1379 1389
= 174 7598
imp 26392 89
all 26393
imp 26394 89
imp 26395 777
all 26396
all 26397
imp 26398 8623
imp 26399 89
imp 26400 89
imp 753 26401
imp 26402 89
imp 26403 89
all 26404
imp 26405 89
imp 26406 89
all 26407
imp 26408 89
imp 26409 2851
imp 26410 89
imp 26411 89
imp 26391 26412
imp 26413 89
imp 26414 89
all 26415
imp 26416 89
imp 26417 89
all 26418
imp 26419 89
imp 26420 89
all 26421
imp 26422 89
imp 26423 89
all 26424
imp 26425 89
imp 26390 26426
imp 26427 89
imp 26386 26428
imp 26429 89
imp 26430 2874
imp 26431 89
imp 26432 89
imp 1364 26433
imp 26434 89
imp 26435 89
all 26436
imp 26437 89
imp 26438 89
all 26439
imp 26440 89
= 22371 132
imp 26442 89
all 26443
imp 26444 89
imp 26445 196
= 133 710
imp 26447 89
all 26448
imp 26449 89
= 1708 1305
imp 26274 2889
imp 26452 89
imp 26453 89
imp 26451 26454
imp 26455 89
imp 26456 89
all 26457
imp 26458 89
imp 26459 89
all 26460
imp 26461 89
imp 26462 89
all 26463
imp 26464 89
imp 26465 89
all 26466
imp 26467 89
imp 26450 26468
imp 26469 89
imp 26446 26470
imp 26471 89
imp 26472 2439
imp 2356 26473
imp 26441 26474
all 26475
all 26476
all 26477
spec 2917 117 5693
spec 26478 17 26479
spec 26381 5 26480
spec 26310 1 26481
spec 2913 0 26482
mp 26240 26483 5693
mp 1643 26484 5693
imp 20459 1162
= 8 384
imp 26487 89
all 26488
imp 26489 89
= 1164 710
imp 1744 1278
imp 26492 89
imp 26493 89
imp 26491 26494
imp 26495 89
imp 26496 89
all 26497
imp 26498 89
imp 26499 89
all 26500
imp 26501 89
imp 26502 89
all 26503
imp 26504 89
imp 26505 89
all 26506
imp 26507 89
imp 26490 26508
imp 26509 89
imp 26486 26510
imp 26511 89
imp 20459 26512
spec 1301 117 5693
spec 26513 17 26514
mp 2005 26515 5693
mp 26229 26485 26516
subst 2496 10541 0 26204 26517
mp 1702 5693 26518
intro 26519
gen 26520
mp 26201 26202 26521
intro 26522
dne 26523
intro 26524
intro 26525
gen 26526
gen 26527
gen 26528
mp 4133 26199 26529
intro 26530
imp 2977 89
all 26532
= 25 384
imp 26534 89
all 26535
imp 26536 89
imp 26537 380
imp 19709 196
imp 26539 89
imp 26538 26540
imp 26541 89
imp 26542 89
all 26543
imp 26544 89
spec 1160 17 5693
spec 26545 5 26546
imp 1707 2007
= 2378 132
imp 26549 89
all 26550
imp 26551 89
imp 26552 196
imp 26553 89
imp 26548 26554
imp 26555 89
= 25 18
= 13 42
imp 26558 20144
spec 46 1 5693
spec 45 5 26560
spec 26559 17 26561
= 1 2287
refl 18
law 26564
subst 26563 18 117 5693 26565
mp 2973 5693 5693
intro 26567
intro 26568
mp 2976 5693 26569
intro 26570
dne 26571
spec 2008 5 5693
mp 2967 26573 5693
intro 26574
mp 2010 26572 26575
subst 19362 117 18 26566 26576
mp 26557 26562 26577
subst 26556 1 5 26578 5693
mp 2972 5693 26579
intro 26580
gen 26581
mp 26533 26547 26582
intro 26583
dne 26584
intro 26585
gen 26586
gen 26587
gen 26588
mp 4117 26531 26589
intro 26590
imp 1269 89
all 26592
spec 893 17 5693
* 3755 5
= 17 26595
imp 4094 89
all 26597
= 1367 17
imp 26599 89
all 26600
imp 26601 89
imp 26602 196
= 25 539
imp 26604 89
all 26605
imp 26606 89
= 1303 1166
imp 1417 1975
imp 26609 89
imp 26610 89
imp 26608 26611
imp 26612 89
imp 26613 89
all 26614
imp 26615 89
imp 26616 89
all 26617
imp 26618 89
imp 26619 89
all 26620
imp 26621 89
imp 26622 89
all 26623
imp 26624 89
imp 26607 26625
imp 26626 89
imp 26603 26627
imp 26628 89
imp 26629 89
all 26630
imp 26631 89
spec 2281 132 5693
spec 26632 117 26633
* 3918 17
= 117 26635
+ 3888 1
= 26637 3769
imp 26638 89
all 26639
imp 26640 89
imp 26641 196
= 24698 3771
imp 26643 89
all 26644
imp 26645 89
= 24703 3781
= 1174 24810
imp 26648 89
all 26649
imp 26650 89
+ 24815 384
= 17 26652
imp 26653 89
all 26654
imp 26655 89
imp 26656 89
imp 26651 26657
imp 26658 89
imp 26659 89
imp 24807 26660
imp 26661 89
imp 26662 89
imp 753 26663
imp 26664 89
imp 26665 89
all 26666
imp 26667 89
imp 26668 89
all 26669
imp 26670 89
imp 26671 24755
imp 26672 89
imp 26673 89
imp 26647 26674
imp 26675 89
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
all 26680
imp 26681 89
imp 26682 89
all 26683
imp 26684 89
imp 26685 89
all 26686
imp 26687 89
imp 26646 26688
imp 26689 89
imp 26642 26690
imp 26691 89
imp 26692 89
all 26693
+ 24663 1
= 26695 17
imp 26696 89
all 26697
imp 26698 89
imp 26699 196
= 25 3929
imp 26701 89
all 26702
imp 26703 89
= 1303 3810
= 1174 24990
imp 26706 89
all 26707
imp 26708 89
+ 24995 384
= 17 26710
imp 26711 89
all 26712
imp 26713 89
imp 26714 89
imp 26709 26715
imp 26716 89
imp 26717 89
imp 24987 26718
imp 26719 89
imp 26720 89
imp 753 26721
imp 26722 89
imp 26723 89
all 26724
imp 26725 89
imp 26726 89
all 26727
imp 26728 89
imp 26729 1975
imp 26730 89
imp 26731 89
imp 26705 26732
imp 26733 89
imp 26734 89
all 26735
imp 26736 89
imp 26737 89
all 26738
imp 26739 89
imp 26740 89
all 26741
imp 26742 89
imp 26743 89
all 26744
imp 26745 89
imp 26704 26746
imp 26747 89
imp 26700 26748
imp 26749 89
imp 26750 89
all 26751
imp 26752 89
spec 2281 3918 5693
spec 26753 3755 26754
* 3769 117
= 132 26756
* 14331 1
* 14572 5
= 26759 1
* 1 583
* 17 26761
* 5 849
* 117 26763
= 26764 1
* 5 3769
* 17 26766
* 3771 132
= 1 26768
* 3771 1
* 17 3771
* 117 26771
= 26770 26772
imp 1371 1702
imp 1417 3206
imp 26775 89
imp 26776 89
imp 1380 26777
imp 26778 89
imp 26779 89
all 26780
imp 26781 89
imp 26782 89
all 26783
imp 26784 89
imp 26785 89
all 26786
imp 26787 89
imp 26788 89
all 26789
imp 26790 89
imp 1378 26791
imp 26792 89
imp 26774 26793
imp 26794 89
imp 26365 24861
imp 26796 89
imp 26797 89
imp 1779 26798
imp 26799 89
imp 26800 89
all 26801
imp 26802 89
imp 26803 89
all 26804
imp 26805 89
= 7589 799
imp 26807 89
all 26808
imp 26809 89
imp 26810 196
= 14762 1166
imp 26812 89
all 26813
imp 26814 89
= 23243 1389
imp 23262 1859
imp 26817 89
imp 26818 89
imp 26409 26819
imp 26820 89
imp 26821 89
imp 26816 26822
imp 26823 89
imp 26824 89
all 26825
imp 26826 89
imp 26827 89
all 26828
imp 26829 89
imp 26830 89
all 26831
imp 26832 89
imp 26833 89
all 26834
imp 26835 89
imp 26815 26836
imp 26837 89
imp 26811 26838
imp 26839 89
= 532 59
imp 26841 89
imp 26840 26842
imp 26843 89
imp 26844 89
imp 2408 26845
imp 26846 89
imp 26847 89
all 26848
imp 26849 89
imp 26850 89
all 26851
imp 26852 89
imp 1312 13984
imp 26854 89
imp 26855 89
imp 753 26856
imp 26857 89
imp 26858 89
all 26859
imp 26860 89
imp 26861 89
all 26862
imp 26863 89
= 132 258
imp 26295 26865
imp 26864 26866
imp 26853 26867
= 7904 1166
imp 26869 89
all 26870
imp 26871 89
imp 26872 196
= 7646 1305
imp 26874 89
all 26875
imp 26876 89
+ 1389 117
= 26878 1418
= 174 7816
imp 26880 89
all 26881
imp 26882 89
imp 26883 777
all 26884
all 26885
* 7655 5
s 26887
= 1174 26888
imp 26889 89
all 26890
imp 26891 89
* 1 26888
+ 26893 384
= 17 26894
imp 26895 89
all 26896
imp 26897 89
imp 26898 89
imp 26892 26899
imp 26900 89
imp 26901 89
imp 26886 26902
imp 26903 89
imp 26904 89
imp 753 26905
imp 26906 89
imp 26907 89
all 26908
imp 26909 89
imp 26910 89
all 26911
imp 26912 89
= 582 8609
imp 26914 89
all 26915
imp 26916 89
+ 8614 132
= 17 26918
imp 26919 89
all 26920
imp 26921 89
imp 26922 89
imp 26917 26923
imp 26924 89
imp 26925 89
imp 26398 26926
imp 26927 89
imp 26928 89
imp 753 26929
imp 26930 89
imp 26931 89
all 26932
imp 26933 89
imp 26934 89
all 26935
imp 26936 89
imp 26937 1859
imp 26938 89
imp 26939 89
imp 26913 26940
imp 26941 89
imp 26942 89
imp 26879 26943
imp 26944 89
imp 26945 89
all 26946
imp 26947 89
imp 26948 89
all 26949
imp 26950 89
imp 26951 89
all 26952
imp 26953 89
imp 26954 89
all 26955
imp 26956 89
imp 26877 26957
imp 26958 89
imp 26873 26959
imp 26960 89
= 539 59
imp 26962 89
imp 26961 26963
imp 26964 89
imp 26965 89
imp 1454 26966
imp 26967 89
imp 26968 89
all 26969
imp 26970 89
imp 26971 89
all 26972
imp 26973 89
imp 26365 24860
imp 1779 26975
imp 26974 26976
all 26977
= 8728 1305
imp 26979 89
all 26980
imp 26981 89
imp 26982 196
= 8362 1426
imp 26984 89
all 26985
imp 26986 89
+ 1418 117
= 26988 1381
= 174 7913
imp 26990 89
all 26991
imp 26992 89
imp 26993 777
all 26994
all 26995
* 7768 5
s 26997
= 1174 26998
imp 26999 89
all 27000
imp 27001 89
* 1 26998
+ 27003 384
= 17 27004
imp 27005 89
all 27006
imp 27007 89
imp 27008 89
imp 27002 27009
imp 27010 89
imp 27011 89
imp 26996 27012
imp 27013 89
imp 27014 89
imp 753 27015
imp 27016 89
imp 27017 89
all 27018
imp 27019 89
imp 27020 89
all 27021
imp 27022 89
= 582 26888
imp 27024 89
all 27025
imp 27026 89
+ 26893 132
= 17 27028
imp 27029 89
all 27030
imp 27031 89
imp 27032 89
imp 27027 27033
imp 27034 89
imp 27035 89
imp 26886 27036
imp 27037 89
imp 27038 89
imp 753 27039
imp 27040 89
imp 27041 89
all 27042
imp 27043 89
imp 27044 89
all 27045
imp 27046 89
imp 27047 1859
imp 27048 89
imp 27049 89
imp 27023 27050
imp 27051 89
imp 27052 89
imp 26989 27053
imp 27054 89
imp 27055 89
all 27056
imp 27057 89
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
all 27062
imp 27063 89
imp 27064 89
all 27065
imp 27066 89
imp 26987 27067
imp 27068 89
imp 26983 27069
imp 27070 89
imp 27071 2874
imp 27072 89
imp 27073 89
imp 3131 27074
imp 27075 89
imp 27076 89
all 27077
imp 27078 89
imp 27079 89
all 27080
imp 27081 89
imp 26840 2439
imp 2408 27083
imp 27082 27084
all 27085
all 27086
+ 1390 1
= 27088 532
imp 27089 89
all 27090
imp 27091 89
imp 27092 196
= 1374 1389
imp 27094 89
all 27095
imp 27096 89
= 1379 7357
v n21
= 174 27099
imp 27100 89
all 27101
imp 27102 89
imp 27103 777
all 27104
all 27105
* 7860 5
s 27107
= 1174 27108
imp 27109 89
all 27110
imp 27111 89
* 1 27108
+ 27113 384
= 17 27114
imp 27115 89
all 27116
imp 27117 89
imp 27118 89
imp 27112 27119
imp 27120 89
imp 27121 89
imp 27106 27122
imp 27123 89
imp 27124 89
imp 753 27125
imp 27126 89
imp 27127 89
all 27128
imp 27129 89
imp 27130 89
all 27131
imp 27132 89
imp 27133 2851
imp 27134 89
imp 27135 89
imp 27098 27136
imp 27137 89
imp 27138 89
all 27139
imp 27140 89
imp 27141 89
all 27142
imp 27143 89
imp 27144 89
all 27145
imp 27146 89
imp 27147 89
all 27148
imp 27149 89
imp 27097 27150
imp 27151 89
imp 27093 27152
imp 27153 89
imp 27154 2874
imp 27155 89
imp 27156 89
imp 1364 27157
imp 27158 89
imp 27159 89
all 27160
imp 27161 89
imp 27162 89
all 27163
imp 27164 89
= 7904 132
imp 27166 89
all 27167
imp 27168 89
imp 27169 196
= 133 1305
imp 27171 89
all 27172
imp 27173 89
= 1708 1418
imp 26913 2889
imp 27176 89
imp 27177 89
imp 27175 27178
imp 27179 89
imp 27180 89
all 27181
imp 27182 89
imp 27183 89
all 27184
imp 27185 89
imp 27186 89
all 27187
imp 27188 89
imp 27189 89
all 27190
imp 27191 89
imp 27174 27192
imp 27193 89
imp 27170 27194
imp 27195 89
imp 27196 2439
imp 2356 27197
imp 27165 27198
all 27199
all 27200
all 27201
spec 2917 532 5693
spec 27202 384 27203
spec 27087 117 27204
spec 26978 17 27205
spec 26868 5 27206
mp 26806 27207 5693
mp 1201 27208 5693
mp 26795 27209 5693
subst 6220 117 69 27210 6378
* 3771 368
= 27212 1
* 5 16528
+ 24594 27214
= 1 26772
= 26772 1
+ 5 16438
* 17 27218
* 117 22133
= 27220 1
* 17 16438
+ 69 27222
* 117 16496
+ 368 27224
= 27225 1
+ 24594 27222
+ 12417 27224
+ 12417 1
= 27228 27229
= 27224 1
* 24594 532
* 12417 1
* 17 258
= 27233 27234
* 153 1
* 117 59
= 27236 27237
all 27238
spec 86 5 5693
spec 27239 17 27240
spec 27235 532 27241
* 69 532
* 368 539
= 27244 18609
spec 19559 5 19560
refl 27243
law 27247
subst 27245 69 24594 27246 27248
= 1 27244
* 368 1
* 117 70
= 27251 27252
* 4458 1
* 132 59
= 27254 27255
all 27256
spec 86 17 5693
spec 27257 5 27258
spec 27253 532 27259
subst 27250 27243 27222 27260 27248
subst 27231 27243 27232 27249 27261
subst 27231 27232 27214 27242 27262
refl 27227
law 27264
subst 27230 27222 27214 27263 27265
+ 1 27224
= 27225 27267
refl 27223
law 27269
subst 27268 69 24594 27246 27270
subst 27226 27227 27215 27266 27271
* 117 25
+ 368 258
= 27273 27274
all 12895
spec 74 17 5693
spec 27276 5 27277
spec 27275 16438 27278
subst 27221 27223 27215 27272 27279
= 26772 258
= 26771 1
* 5 22744
* 17 21994
= 27284 1
* 5 51
+ 27286 16438
* 17 51
+ 27288 16496
+ 1 16496
= 27289 27290
spec 53 5 5693
refl 27287
law 27293
subst 27291 27286 5 27292 27294
* 17 236
+ 27288 70
= 27296 27297
* 117 8
+ 153 258
= 27299 27300
all 27301
spec 74 5 5693
spec 27302 51 27303
spec 27298 532 27304
subst 27285 27287 27218 27295 27305
= 26771 70
refl 26766
law 27308
subst 27307 3769 22744 22753 27309
subst 27282 27283 27218 27306 27310
refl 26767
law 27312
subst 27281 26766 27218 27311 27313
subst 27217 27219 27215 27280 27314
subst 27216 26767 27215 27315 27313
* 22744 24594
* 21994 12417
= 27318 1
* 51 24594
* 532 24594
+ 27320 27321
* 51 12417
* 539 12417
+ 27323 27324
= 27325 1
+ 24594 27321
+ 12417 27324
= 27328 27229
= 27324 1
* 5 16415
* 17 16651
= 27332 70
= 16406 18609
spec 66 532 5693
spec 27334 17 27335
refl 27331
law 27337
subst 27333 16415 16528 27336 27338
* 16438 17
* 16496 1
* 17 16406
= 27341 27342
spec 27239 532 27240
spec 27343 17 27344
* 4771 17
* 18596 117
= 27347 9101
spec 27334 5 27335
refl 27346
law 27350
subst 27348 4771 16438 27349 27351
= 1 27347
* 18596 1
* 539 70
= 27354 27355
* 17660 1
* 710 59
= 27357 27358
all 27359
spec 86 532 5693
spec 27360 5 27361
spec 27356 17 27362
subst 27353 27346 27321 27363 27351
subst 27330 27346 27340 27352 27364
subst 27330 27340 27331 27345 27365
subst 27330 27331 27214 27339 27366
refl 27327
law 27368
subst 27329 27321 27214 27367 27369
+ 1 27324
= 27325 27371
spec 56 24594 5693
refl 27322
law 27374
subst 27372 27320 24594 27373 27375
subst 27326 27327 27215 27370 27376
* 21994 1
+ 55 16406
= 27378 27379
spec 9016 532 9017
spec 27380 24594 27381
subst 27319 27322 27215 27377 27382
* 22744 69
* 21994 368
= 27385 27378
refl 27384
law 27387
subst 27386 69 24594 27246 27388
* 1 368
= 27212 27390
* 3769 69
refl 27392
law 27393
subst 27391 3769 22744 22753 27394
subst 27213 27384 27317 27389 27395
subst 27213 27317 27215 27383 27396
subst 27213 27215 26767 27316 27397
subst 26773 69 117 27211 27398
refl 26756
law 27400
subst 26769 26756 26767 27399 27401
= 26764 258
= 26763 1
* 1 3918
= 26766 1
* 3769 5
* 3771 17
= 27408 1
= 1 26771
subst 27410 26766 27218 27311 27309
* 22744 5
= 22190 1
+ 739 4771
= 22193 1
+ 5 4771
= 22196 25
refl 27416
law 27418
subst 27417 4771 16438 27349 27419
= 22193 21087
refl 27414
law 27422
subst 27421 739 5 15731 27423
subst 27415 27416 27218 27420 27424
spec 27380 5 27381
subst 27413 27414 27218 27425 27426
= 27408 15839
refl 27407
law 27429
subst 27428 3769 22744 22753 27430
subst 27409 27412 27218 27427 27431
subst 27409 27218 26766 27411 27432
= 1 27408
imp 26244 2499
imp 3131 3008
imp 27436 89
imp 27437 89
imp 26274 27438
imp 27439 89
imp 27440 89
imp 26250 27441
imp 27442 89
imp 27443 89
all 27444
imp 27445 89
imp 27446 89
all 27447
imp 27448 89
imp 27449 89
all 27450
imp 27451 89
imp 27452 89
all 27453
imp 27454 89
imp 26249 27455
imp 27456 89
imp 27435 27457
imp 27458 89
= 26695 3771
imp 27460 89
all 27461
imp 27462 89
imp 27463 196
= 24793 3929
imp 27465 89
all 27466
imp 27467 89
= 24798 3810
imp 26729 24838
imp 27470 89
imp 27471 89
imp 27469 27472
imp 27473 89
imp 27474 89
all 27475
imp 27476 89
imp 27477 89
all 27478
imp 27479 89
imp 27480 89
all 27481
imp 27482 89
imp 27483 89
all 27484
imp 27485 89
imp 27468 27486
imp 27487 89
imp 27464 27488
imp 27489 89
* 1 3769
= 27408 27491
imp 27490 27492
imp 27459 27493
imp 26314 1702
imp 26344 23099
imp 27496 89
imp 27497 89
imp 26320 27498
imp 27499 89
imp 27500 89
all 27501
imp 27502 89
imp 27503 89
all 27504
imp 27505 89
imp 27506 89
all 27507
imp 27508 89
imp 27509 89
all 27510
imp 27511 89
imp 26319 27512
imp 27513 89
imp 27495 27514
imp 27515 89
+ 3819 1
= 27517 3929
imp 27518 89
all 27519
imp 27520 89
imp 27521 196
= 24949 3818
imp 27523 89
all 27524
imp 27525 89
= 24954 3773
+ 7505 51
= 174 27528
imp 27529 89
all 27530
imp 27531 89
imp 27532 777
all 27533
all 27534
s 24800
* 27536 5
s 27537
= 1174 27538
imp 27539 89
all 27540
imp 27541 89
* 1 27538
+ 27543 384
= 17 27544
imp 27545 89
all 27546
imp 27547 89
imp 27548 89
imp 27542 27549
imp 27550 89
imp 27551 89
imp 27535 27552
imp 27553 89
imp 27554 89
imp 753 27555
imp 27556 89
imp 27557 89
all 27558
imp 27559 89
imp 27560 89
all 27561
imp 27562 89
imp 27563 25018
imp 27564 89
imp 27565 89
imp 27527 27566
imp 27567 89
imp 27568 89
all 27569
imp 27570 89
imp 27571 89
all 27572
imp 27573 89
imp 27574 89
all 27575
imp 27576 89
imp 27577 89
all 27578
imp 27579 89
imp 27526 27580
imp 27581 89
imp 27522 27582
imp 27583 89
* 3929 5
* 1 3771
= 27585 27586
imp 27584 27587
imp 27516 27588
all 27589
= 7589 117
imp 27591 89
all 27592
imp 27593 89
imp 27594 1702
= 118 1166
imp 27596 89
all 27597
imp 27598 89
= 2011 1389
imp 26409 2063
imp 27601 89
imp 27602 89
imp 27600 27603
imp 27604 89
imp 27605 89
all 27606
imp 27607 89
imp 27608 89
all 27609
imp 27610 89
imp 27611 89
all 27612
imp 27613 89
imp 27614 89
all 27615
imp 27616 89
imp 27599 27617
imp 27618 89
imp 27595 27619
imp 27620 89
+ 3782 1
= 27622 3758
imp 27623 89
all 27624
imp 27625 89
imp 27626 196
= 3764 3781
imp 27628 89
all 27629
imp 27630 89
= 3770 3968
+ 7598 51
= 174 27633
imp 27634 89
all 27635
imp 27636 89
imp 27637 777
all 27638
all 27639
s 24980
* 27641 5
s 27642
= 1174 27643
imp 27644 89
all 27645
imp 27646 89
* 1 27643
+ 27648 384
= 17 27649
imp 27650 89
all 27651
imp 27652 89
imp 27653 89
imp 27647 27654
imp 27655 89
imp 27656 89
imp 27640 27657
imp 27658 89
imp 27659 89
imp 753 27660
imp 27661 89
imp 27662 89
all 27663
imp 27664 89
imp 27665 89
all 27666
imp 27667 89
imp 27668 3849
imp 27669 89
imp 27670 89
imp 27632 27671
imp 27672 89
imp 27673 89
all 27674
imp 27675 89
imp 27676 89
all 27677
imp 27678 89
imp 27679 89
all 27680
imp 27681 89
imp 27682 89
all 27683
imp 27684 89
imp 27631 27685
imp 27686 89
imp 27627 27687
imp 27688 89
* 3818 5
= 27690 3873
imp 27689 27691
imp 27621 27692
all 27693
all 27694
spec 3879 532 5693
spec 27695 384 27696
spec 27590 5 27697
spec 27494 1 27698
mp 26795 27699 5693
mp 26692 27700 5693
subst 27434 27407 27405 27701 27430
subst 27406 27407 26766 27433 27702
+ 1 16432
= 1 26766
* 1 5909
= 27283 1
+ 52 16432
+ 1 16438
= 27287 27709
spec 53 1 5693
refl 27708
law 27712
subst 27710 52 1 27711 27713
* 5 236
+ 27286 59
= 27715 27716
spec 74 1 5693
spec 73 51 27718
spec 27717 384 27719
subst 27707 27708 27704 27714 27720
= 26766 59
spec 18749 51 18750
refl 27405
law 27724
subst 27722 3918 5909 27723 27725
subst 27406 27706 27704 27721 27726
subst 27705 27405 27704 27727 27725
= 26763 59
= 849 1
= 1 3769
= 3769 1
s 3298
= 22807 198
add0 384
law 27735
refl 27733
law 27737
subst 27734 3298 384 27736 27738
addS 384 0
law 27740
subst 27732 27733 583 27739 27741
refl 3918
law 27743
subst 27731 3918 583 27742 27744
subst 27730 3918 5909 27723 27745
refl 26761
law 27747
subst 27729 583 5909 27746 27748
subst 27404 27706 27704 27721 27749
subst 27404 27704 27405 27728 27750
subst 27404 27405 26766 27703 27751
refl 26762
law 27753
subst 27403 26761 26766 27752 27754
subst 26765 26767 26756 27402 27755
* 1 12764
+ 15839 27757
= 1 26764
* 17 27704
* 117 27218
= 27761 1
* 17 16432
+ 70 27763
* 117 16438
+ 153 27765
= 27766 1
+ 15839 27763
* 5 117
+ 27769 27765
+ 27769 1
= 27770 27771
= 27765 1
* 15839 384
* 27769 1
* 5 258
= 27775 27776
spec 86 1 5693
spec 85 17 27778
spec 27777 384 27779
* 70 384
* 153 532
= 27782 16467
refl 27781
law 27784
subst 27783 70 15839 19561 27785
= 1 27782
spec 27257 1 27258
spec 27238 384 27788
subst 27787 27781 27763 27789 27785
subst 27773 27781 27774 27786 27790
subst 27773 27774 27757 27780 27791
refl 27768
law 27793
subst 27772 27763 27757 27792 27794
+ 1 27765
= 27766 27796
refl 27764
law 27798
subst 27797 70 15839 19561 27799
subst 27767 27768 27758 27795 27800
spec 27276 1 27277
spec 27301 16432 27802
subst 27762 27764 27758 27801 27803
subst 27403 26761 27704 27750 27754
subst 26765 27760 27758 27804 27805
subst 27759 26762 27758 27806 27754
+ 17 12764
* 27808 1
* 117 532
+ 117 27810
* 27811 5
= 27812 1
* 12764 1
+ 70 27814
* 27810 5
+ 153 27816
= 27817 1
+ 15839 27814
+ 27769 27816
= 27820 27771
= 27816 1
* 17 4618
* 117 4771
= 27824 258
refl 27823
law 27826
subst 27825 4618 16432 16470 27827
* 27810 1
* 117 4773
= 27829 27830
spec 27257 384 27258
spec 27831 1 27832
subst 27822 27823 27763 27828 27833
subst 27822 27763 27757 27792 27834
refl 27819
law 27836
subst 27821 27814 27757 27835 27837
+ 1 27816
= 27817 27839
refl 27815
law 27841
subst 27840 70 15839 19561 27842
subst 27818 27819 27758 27838 27843
* 27811 1
+ 258 27829
= 27845 27846
* 2538 1
+ 4460 59
= 27848 27849
all 27850
spec 80 17 5693
spec 27851 12764 27852
spec 27847 1 27853
subst 27813 27815 27758 27844 27854
= 26759 64
= 14572 1
* 5909 17
* 22744 117
= 27859 1
+ 6245 17834
+ 6275 17854
= 27862 1
+ 17 17834
+ 117 17854
= 27865 118
spec 16468 17 16469
refl 27864
law 27868
subst 27866 17834 12764 27867 27869
+ 1 17854
= 27862 27871
refl 27861
law 27873
subst 27872 6245 17 9094 27874
subst 27863 27864 27808 27870 27875
* 22744 1
+ 55 4773
= 27877 27878
spec 9016 384 9017
spec 27879 17 27880
subst 27860 27861 27808 27876 27881
= 14572 9101
refl 14331
law 27884
subst 27883 583 5909 27746 27885
subst 27857 27858 27808 27882 27886
refl 26758
law 27888
subst 27856 14331 27808 27887 27889
subst 26760 27809 27758 27855 27890
subst 26760 27758 26762 27807 27891
subst 26760 26762 26756 27756 27892
+ 15131 1
= 27894 24665
imp 27895 89
all 27896
imp 27897 89
+ 24670 15130
= 17 27899
imp 27900 89
all 27901
imp 27902 89
imp 27903 89
imp 27898 27904
imp 27905 89
imp 27906 89
imp 24662 27907
imp 27908 89
imp 27909 89
imp 753 27910
imp 27911 89
imp 27912 89
all 27913
imp 27914 89
imp 27915 89
all 27916
imp 27917 89
imp 27584 26842
imp 27919 89
imp 27920 89
imp 24941 27921
imp 27922 89
imp 27923 89
all 27924
imp 27925 89
imp 27926 89
all 27927
imp 27928 89
= 27622 3818
imp 27930 89
all 27931
imp 27932 89
imp 27933 196
+ 3818 1
= 27935 3781
imp 27936 89
all 27937
imp 27938 89
+ 3773 117
= 27940 3968
= 582 27538
imp 27942 89
all 27943
imp 27944 89
+ 27543 132
= 17 27946
imp 27947 89
all 27948
imp 27949 89
imp 27950 89
imp 27945 27951
imp 27952 89
imp 27953 89
imp 27535 27954
imp 27955 89
imp 27956 89
imp 753 27957
imp 27958 89
imp 27959 89
all 27960
imp 27961 89
imp 27962 89
all 27963
imp 27964 89
imp 27965 1859
imp 27966 89
imp 27967 89
imp 27668 27968
imp 27969 89
imp 27970 89
imp 27941 27971
imp 27972 89
imp 27973 89
all 27974
imp 27975 89
imp 27976 89
all 27977
imp 27978 89
imp 27979 89
all 27980
imp 27981 89
imp 27982 89
all 27983
imp 27984 89
imp 27939 27985
imp 27986 89
imp 27934 27987
imp 27988 89
imp 27989 26963
imp 27990 89
imp 27991 89
imp 4003 27992
imp 27993 89
imp 27994 89
all 27995
imp 27996 89
imp 27997 89
all 27998
imp 27999 89
* 1313 532
s 28001
+ 28002 1
= 28003 3821
imp 28004 89
all 28005
imp 28006 89
+ 3826 28001
= 17 28008
imp 28009 89
all 28010
imp 28011 89
imp 28012 89
imp 28007 28013
imp 28014 89
imp 28015 89
imp 3817 28016
imp 28017 89
imp 28018 89
imp 753 28019
imp 28020 89
imp 28021 89
all 28022
imp 28023 89
imp 28024 89
all 28025
imp 28026 89
* 14572 1
= 384 28028
imp 27490 28029
imp 28027 28030
imp 28000 28031
+ 3976 1
= 28033 3781
imp 28034 89
all 28035
imp 28036 89
imp 28037 196
+ 3781 1
= 28039 3810
imp 28040 89
all 28041
imp 28042 89
+ 3968 117
= 28044 3932
+ 7816 51
= 174 28046
imp 28047 89
all 28048
imp 28049 89
imp 28050 777
all 28051
all 28052
s 27528
* 28054 5
s 28055
= 1174 28056
imp 28057 89
all 28058
imp 28059 89
* 1 28056
+ 28061 384
= 17 28062
imp 28063 89
all 28064
imp 28065 89
imp 28066 89
imp 28060 28067
imp 28068 89
imp 28069 89
imp 28053 28070
imp 28071 89
imp 28072 89
imp 753 28073
imp 28074 89
imp 28075 89
all 28076
imp 28077 89
imp 28078 89
all 28079
imp 28080 89
= 582 27643
imp 28082 89
all 28083
imp 28084 89
+ 27648 132
= 17 28086
imp 28087 89
all 28088
imp 28089 89
imp 28090 89
imp 28085 28091
imp 28092 89
imp 28093 89
imp 27640 28094
imp 28095 89
imp 28096 89
imp 753 28097
imp 28098 89
imp 28099 89
all 28100
imp 28101 89
imp 28102 89
all 28103
imp 28104 89
imp 28105 1859
imp 28106 89
imp 28107 89
imp 28081 28108
imp 28109 89
imp 28110 89
imp 28045 28111
imp 28112 89
imp 28113 89
all 28114
imp 28115 89
imp 28116 89
all 28117
imp 28118 89
imp 28119 89
all 28120
imp 28121 89
imp 28122 89
all 28123
imp 28124 89
imp 28043 28125
imp 28126 89
imp 28038 28127
imp 28128 89
= 710 59
imp 28130 89
imp 28129 28131
imp 28132 89
imp 28133 89
imp 24752 28134
imp 28135 89
imp 28136 89
all 28137
imp 28138 89
imp 28139 89
all 28140
imp 28141 89
imp 27584 26841
imp 24941 28143
imp 28142 28144
all 28145
+ 3940 1
= 28147 3810
imp 28148 89
all 28149
imp 28150 89
imp 28151 196
+ 3810 1
= 28153 3773
imp 28154 89
all 28155
imp 28156 89
+ 3932 117
= 28158 24800
+ 7913 51
= 174 28160
imp 28161 89
all 28162
imp 28163 89
imp 28164 777
all 28165
all 28166
s 27633
* 28168 5
s 28169
= 1174 28170
imp 28171 89
all 28172
imp 28173 89
* 1 28170
+ 28175 384
= 17 28176
imp 28177 89
all 28178
imp 28179 89
imp 28180 89
imp 28174 28181
imp 28182 89
imp 28183 89
imp 28167 28184
imp 28185 89
imp 28186 89
imp 753 28187
imp 28188 89
imp 28189 89
all 28190
imp 28191 89
imp 28192 89
all 28193
imp 28194 89
= 582 28056
imp 28196 89
all 28197
imp 28198 89
+ 28061 132
= 17 28200
imp 28201 89
all 28202
imp 28203 89
imp 28204 89
imp 28199 28205
imp 28206 89
imp 28207 89
imp 28053 28208
imp 28209 89
imp 28210 89
imp 753 28211
imp 28212 89
imp 28213 89
all 28214
imp 28215 89
imp 28216 89
all 28217
imp 28218 89
imp 28219 1859
imp 28220 89
imp 28221 89
imp 28195 28222
imp 28223 89
imp 28224 89
imp 28159 28225
imp 28226 89
imp 28227 89
all 28228
imp 28229 89
imp 28230 89
all 28231
imp 28232 89
imp 28233 89
all 28234
imp 28235 89
imp 28236 89
all 28237
imp 28238 89
imp 28157 28239
imp 28240 89
imp 28152 28241
imp 28242 89
imp 28243 2874
imp 28244 89
imp 28245 89
imp 24835 28246
imp 28247 89
imp 28248 89
all 28249
imp 28250 89
imp 28251 89
all 28252
imp 28253 89
imp 27989 2439
imp 4003 28255
imp 28254 28256
all 28257
all 28258
+ 24808 1
= 28260 532
imp 28261 89
all 28262
imp 28263 89
imp 28264 196
= 1374 3968
imp 28266 89
all 28267
imp 28268 89
= 1379 24980
+ 27099 51
= 174 28271
imp 28272 89
all 28273
imp 28274 89
imp 28275 777
all 28276
all 28277
s 28046
* 28279 5
s 28280
= 1174 28281
imp 28282 89
all 28283
imp 28284 89
* 1 28281
+ 28286 384
= 17 28287
imp 28288 89
all 28289
imp 28290 89
imp 28291 89
imp 28285 28292
imp 28293 89
imp 28294 89
imp 28278 28295
imp 28296 89
imp 28297 89
imp 753 28298
imp 28299 89
imp 28300 89
all 28301
imp 28302 89
imp 28303 89
all 28304
imp 28305 89
imp 28306 2851
imp 28307 89
imp 28308 89
imp 28270 28309
imp 28310 89
imp 28311 89
all 28312
imp 28313 89
imp 28314 89
all 28315
imp 28316 89
imp 28317 89
all 28318
imp 28319 89
imp 28320 89
all 28321
imp 28322 89
imp 28269 28323
imp 28324 89
imp 28265 28325
imp 28326 89
imp 28327 2874
imp 28328 89
imp 28329 89
imp 1364 28330
imp 28331 89
imp 28332 89
all 28333
imp 28334 89
imp 28335 89
all 28336
imp 28337 89
= 28033 132
imp 28339 89
all 28340
imp 28341 89
imp 28342 196
= 133 3810
imp 28344 89
all 28345
imp 28346 89
= 1708 3932
imp 28081 2889
imp 28349 89
imp 28350 89
imp 28348 28351
imp 28352 89
imp 28353 89
all 28354
imp 28355 89
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
all 28360
imp 28361 89
imp 28362 89
all 28363
imp 28364 89
imp 28347 28365
imp 28366 89
imp 28343 28367
imp 28368 89
imp 28369 2439
imp 2356 28370
imp 28338 28371
all 28372
all 28373
all 28374
spec 2917 3769 5693
spec 28375 3918 28376
spec 28259 132 28377
spec 28146 14331 28378
spec 28032 1 28379
mp 27929 28380 5693
imp 531 777
all 28382
all 28383
= 28003 9874
imp 28385 89
all 28386
imp 28387 89
+ 9879 28001
= 17 28389
imp 28390 89
all 28391
imp 28392 89
imp 28393 89
imp 28388 28394
imp 28395 89
imp 28396 89
imp 28384 28397
imp 28398 89
imp 28399 89
imp 753 28400
imp 28401 89
imp 28402 89
all 28403
imp 28404 89
imp 28405 89
all 28406
imp 28407 89
subst 27731 3918 5909 27723 27744
subst 27730 5909 3918 28409 27746
= 685 1315
imp 28411 89
all 28412
imp 28413 89
+ 1320 117
= 17 28415
imp 28416 89
all 28417
imp 28418 89
imp 28419 89
imp 28414 28420
imp 28421 89
imp 28422 89
imp 1312 28423
imp 28424 89
imp 28425 89
imp 753 28426
imp 28427 89
imp 28428 89
all 28429
imp 28430 89
imp 28431 89
all 28432
imp 28433 89
* 1313 117
s 28435
+ 28436 1
= 28437 2163
imp 28438 89
all 28439
imp 28440 89
+ 2168 28435
= 17 28442
imp 28443 89
all 28444
imp 28445 89
imp 28446 89
imp 28441 28447
imp 28448 89
imp 28449 89
imp 2160 28450
imp 28451 89
imp 28452 89
imp 753 28453
imp 28454 89
imp 28455 89
all 28456
imp 28457 89
imp 28458 89
all 28459
imp 28460 89
imp 28434 28461
spec 889 384 5693
spec 28462 17 28463
mp 1201 28464 5693
subst 28408 583 3918 28410 28465
mp 27918 28381 28466
mp 26692 28467 5693
subst 8409 26758 26756 27893 28468
mp 26757 5693 28469
intro 28470
gen 28471
mp 26694 26755 28472
intro 28473
dne 28474
mp 26636 5693 28475
intro 28476
gen 28477
mp 26598 26634 28478
intro 28479
dne 28480
mp 26596 5693 28481
intro 28482
gen 28483
mp 26593 26594 28484
intro 28485
dne 28486
intro 28487
intro 28488
gen 28489
gen 28490
gen 28491
gen 28492
mp 4113 26591 28493
intro 28494
* 3755 17
= 28496 1
= 21729 1
* 5 303
= 28499 1
+ 1 15839
* 5 3758
= 1 28502
= 28502 1
* 1 11767
* 5 11769
= 28506 1
+ 52 15839
+ 27286 27769
+ 1 27769
= 28509 28510
refl 28508
law 28512
subst 28511 52 1 27711 28513
spec 27717 17 27719
subst 28507 28508 28501 28514 28515
= 28502 59
refl 3873
law 28518
subst 28517 3872 11767 11830 28519
subst 28504 28505 28501 28516 28520
subst 28503 3873 28501 28521 28519
= 28499 59
refl 3747
law 28524
subst 28523 173 11767 11849 28525
subst 28500 28505 28501 28516 28526
subst 28500 28501 3873 28522 28527
imp 1701 2499
imp 1744 3011
imp 28530 89
imp 28531 89
imp 1709 28532
imp 28533 89
imp 28534 89
all 28535
imp 28536 89
imp 28537 89
all 28538
imp 28539 89
imp 28540 89
all 28541
imp 28542 89
imp 28543 89
all 28544
imp 28545 89
imp 1707 28546
imp 28547 89
imp 28529 28548
imp 28549 89
imp 1888 196
imp 1925 1862
imp 28552 89
imp 28553 89
imp 1890 28554
imp 28555 89
imp 28556 89
all 28557
imp 28558 89
imp 28559 89
all 28560
imp 28561 89
imp 28562 89
all 28563
imp 28564 89
imp 28565 89
all 28566
imp 28567 89
imp 587 28568
imp 28569 89
imp 28551 28570
imp 28571 89
= 21729 11853
imp 28572 28573
imp 28550 28574
imp 4043 1702
imp 4073 2411
imp 28577 89
imp 28578 89
imp 4049 28579
imp 28580 89
imp 28581 89
all 28582
imp 28583 89
imp 28584 89
all 28585
imp 28586 89
imp 28587 89
all 28588
imp 28589 89
imp 28590 89
all 28591
imp 28592 89
imp 4048 28593
imp 28594 89
imp 28576 28595
imp 28596 89
= 15067 583
imp 28598 89
all 28599
imp 28600 89
imp 28601 196
= 1174 849
imp 28603 89
all 28604
imp 28605 89
= 25761 1313
= 1174 4207
imp 28608 89
all 28609
imp 28610 89
+ 4212 384
= 17 28612
imp 28613 89
all 28614
imp 28615 89
imp 28616 89
imp 28611 28617
imp 28618 89
imp 28619 89
imp 4204 28620
imp 28621 89
imp 28622 89
imp 753 28623
imp 28624 89
imp 28625 89
all 28626
imp 28627 89
imp 28628 89
all 28629
imp 28630 89
imp 28631 25812
imp 28632 89
imp 28633 89
imp 28607 28634
imp 28635 89
imp 28636 89
all 28637
imp 28638 89
imp 28639 89
all 28640
imp 28641 89
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
imp 28606 28648
imp 28649 89
imp 28602 28650
imp 28651 89
* 1 581
= 1037 28653
imp 28652 28654
imp 28597 28655
all 28656
imp 25332 1702
= 118 539
imp 28659 89
all 28660
imp 28661 89
= 2011 1166
imp 1417 2063
imp 28664 89
imp 28665 89
imp 28663 28666
imp 28667 89
imp 28668 89
all 28669
imp 28670 89
imp 28671 89
all 28672
imp 28673 89
imp 28674 89
all 28675
imp 28676 89
imp 28677 89
all 28678
imp 28679 89
imp 28662 28680
imp 28681 89
imp 28658 28682
imp 28683 89
= 15072 303
imp 28685 89
all 28686
imp 28687 89
imp 28688 196
= 2152 1752
= 1174 7561
imp 28691 89
all 28692
imp 28693 89
+ 7566 384
= 17 28695
imp 28696 89
all 28697
imp 28698 89
imp 28699 89
imp 28694 28700
imp 28701 89
imp 28702 89
imp 22914 28703
imp 28704 89
imp 28705 89
imp 753 28706
imp 28707 89
imp 28708 89
all 28709
imp 28710 89
imp 28711 89
all 28712
imp 28713 89
imp 28714 2191
imp 28715 89
imp 28716 89
imp 28690 28717
imp 28718 89
imp 28719 89
all 28720
imp 28721 89
imp 28722 89
all 28723
imp 28724 89
imp 28725 89
all 28726
imp 28727 89
imp 28728 89
all 28729
imp 28730 89
imp 2537 28731
imp 28732 89
imp 28689 28733
imp 28734 89
= 1243 3747
imp 28735 28736
imp 28684 28737
all 28738
all 28739
spec 3753 117 5693
spec 28740 17 28741
spec 28657 5 28742
spec 28575 1 28743
mp 2084 28744 5693
imp 14788 1702
= 8 583
imp 28747 89
all 28748
imp 28749 89
= 1164 1067
imp 1235 1785
imp 28752 89
imp 28753 89
imp 1925 28754
imp 28755 89
imp 28756 89
imp 28751 28757
imp 28758 89
imp 28759 89
all 28760
imp 28761 89
imp 28762 89
all 28763
imp 28764 89
imp 28765 89
all 28766
imp 28767 89
imp 28768 89
all 28769
imp 28770 89
imp 28750 28771
imp 28772 89
imp 28746 28773
imp 28774 89
= 1 303
refl 173
law 28777
subst 28776 173 11767 11849 28778
subst 11832 11767 173 28779 11830
= 7 3755
imp 28781 89
all 28782
imp 28783 89
imp 28784 1702
+ 3755 1
= 28786 5
imp 28787 89
all 28788
imp 28789 89
+ 3771 117
= 28791 132
imp 24941 1785
imp 28793 89
imp 28794 89
imp 1528 28795
imp 28796 89
imp 28797 89
imp 28792 28798
imp 28799 89
imp 28800 89
all 28801
imp 28802 89
imp 28803 89
all 28804
imp 28805 89
imp 28806 89
all 28807
imp 28808 89
imp 28809 89
all 28810
imp 28811 89
imp 28790 28812
imp 28813 89
imp 28785 28814
imp 28815 89
subst 23414 303 11769 12532 23457
subst 12518 11769 303 28817 12487
subst 28816 3758 303 28818 5693
subst 28775 3872 173 28780 28819
mp 3745 28745 28820
subst 28498 3747 3873 28528 28821
+ 5 27769
= 1 21729
* 11769 5
* 5914 17
= 28826 1
+ 739 153
+ 6245 151
= 28829 1
+ 5 153
+ 17 151
= 28832 25
spec 12444 5 12445
refl 28831
law 28835
subst 28833 153 27769 28834 28836
+ 1 151
= 28829 28838
refl 28828
law 28840
subst 28839 739 5 15731 28841
subst 28830 28831 28823 28837 28842
spec 12458 5 12459
subst 28827 28828 28823 28843 28844
= 21729 15839
refl 3746
law 28847
subst 28846 303 11769 12532 28848
subst 28498 28825 28823 28845 28849
subst 28824 3746 28823 28850 28848
= 28496 15839
refl 3871
law 28853
subst 28852 3758 11769 12487 28854
subst 28497 28825 28823 28845 28855
subst 28497 28823 3746 28851 28856
subst 28497 3746 3873 28822 28857
intro 28858
intro 28859
gen 28860
gen 28861
gen 28862
gen 28863
mp 3880 28495 28864
intro 28865
imp 2005 89
imp 20459 89
imp 28868 26490
spec 1586 117 5693
spec 28869 17 28870
mp 28867 28871 5693
= 21729 28499
imp 1173 13628
imp 28874 89
imp 28875 89
imp 753 28876
imp 28877 89
imp 28878 89
all 28879
imp 28880 89
imp 28881 89
all 28882
imp 28883 89
imp 28884 89
all 28885
spec 893 132 5693
* 17 581
= 21731 28888
* 117 583
= 21969 28890
* 132 849
= 21971 28892
= 69 198
imp 28894 89
all 28895
spec 203 59 5693
= 0 59
spec 17151 59 17152
= 236 153
imp 28900 89
all 28901
imp 28902 89
imp 249 28903
imp 513 28904
spec 256 5 5693
spec 28905 1 28906
imp 1751 14038
imp 28908 89
imp 28909 89
imp 753 28910
imp 28911 89
imp 28912 89
all 28913
imp 28914 89
imp 28915 89
all 28916
imp 28917 89
imp 28918 249
spec 1966 532 5693
spec 28919 5 28920
mp 2060 28921 5693
mp 245 28907 28922
imp 1208 13528
imp 28924 89
imp 28925 89
imp 753 28926
imp 28927 89
imp 28928 89
all 28929
imp 28930 89
imp 28931 89
all 28932
imp 28933 89
imp 28934 249
spec 1966 117 5693
spec 28935 1 28936
mp 1269 28937 5693
mp 249 28923 28938
mp 253 28899 28939
= 1 69
refl 59
law 28942
subst 28941 59 0 5693 28943
mp 28898 28940 28944
intro 28945
mp 90 28897 28946
* 384 993
= 21983 28948
* 21983 198
* 28948 198
= 28950 28951
* 1313 539
* 28953 198
* 532 1067
* 28955 198
= 28954 28956
= 28953 28955
imp 28957 28958
* 1752 710
* 28960 198
= 28961 226
= 28960 5
imp 28962 28963
all 28964
spec 234 21983 5693
spec 28965 28948 28966
spec 28959 1 28967
* 28953 1
* 28955 1
= 28969 28970
* 28953 368
= 28972 1
* 1067 27243
* 28948 69
* 1313 27244
= 28976 1
* 1313 132
= 28978 1
* 21975 5
* 28980 384
* 21978 17
* 28982 532
= 28983 1
* 5 12764
* 384 539
* 17 28986
* 5 28987
+ 28985 28988
* 28955 368
= 1 28990
= 28990 1
+ 384 28986
* 28993 24594
* 532 710
+ 532 28995
* 28996 12417
= 28997 1
* 384 24594
* 28986 24594
+ 28999 29000
* 532 12417
* 28995 12417
+ 29002 29003
= 29004 1
+ 28985 29000
* 17 27810
+ 29007 29003
+ 29007 1
= 29008 29009
= 29003 1
* 5 16496
* 384 29012
* 17 18619
* 532 29014
= 29015 1
* 384 16496
* 5 29017
* 532 18619
* 17 29019
= 29020 70
= 29019 1
* 12764 539
spec 27831 539 27832
* 17834 539
* 17854 710
= 29026 18655
refl 29025
law 29028
subst 29027 17834 12764 27867 29029
= 1 29026
* 17854 1
* 532 258
= 29032 29033
* 16404 1
* 539 59
= 29035 29036
all 29037
spec 86 384 5693
spec 29038 17 29039
spec 29034 539 29040
subst 29031 29025 29017 29041 29029
subst 29022 29025 29023 29030 29042
subst 29022 29023 28987 29024 29043
refl 29018
law 29045
subst 29021 29017 28987 29044 29046
* 16523 16496
* 16528 1
* 17 4773
= 29049 29050
spec 27239 384 27240
spec 29051 16496 29052
* 4615 16496
* 16415 18619
* 1 18619
= 29055 29056
refl 29054
law 29058
subst 29057 4615 16523 16560 29059
= 1 29055
* 16415 1
* 532 70
= 29062 29063
spec 29038 5 29039
spec 29064 16496 29065
subst 29061 29054 29013 29066 29059
subst 29016 29054 29048 29060 29067
subst 29016 29048 29018 29053 29068
subst 29016 29018 28988 29047 29069
* 539 24594
* 384 29071
* 710 12417
* 532 29073
= 29074 4773
= 29073 1
* 5 18596
* 17 17893
= 29078 70
refl 29077
law 29080
subst 29079 18596 16496 18658 29081
* 18733 17
* 18739 1
* 17 17662
= 29084 29085
spec 27239 539 27240
spec 29086 17 29087
* 16404 17
* 18593 117
= 29090 9101
refl 29089
law 29092
subst 29091 16404 18733 18778 29093
= 1 29090
* 18593 1
* 710 70
= 29096 29097
* 18152 1
* 799 59
= 29099 29100
all 29101
spec 86 539 5693
spec 29102 5 29103
spec 29098 17 29104
subst 29095 29089 29071 29105 29093
subst 29076 29089 29083 29094 29106
subst 29076 29083 29077 29088 29107
subst 29076 29077 29012 29082 29108
refl 29072
law 29110
subst 29075 29071 29012 29109 29111
* 28995 1
* 532 17662
= 29113 29114
spec 29038 539 29039
spec 29115 24594 29116
subst 29011 29072 29013 29112 29117
subst 29011 29013 28988 29070 29118
refl 29006
law 29120
subst 29010 29000 28988 29119 29121
+ 1 29003
= 29004 29123
= 29002 1
* 5 17834
* 17 17854
= 29127 70
refl 29126
law 29129
subst 29128 17834 12764 27867 29130
* 16523 17
spec 29051 17 29052
* 4615 17
* 16415 117
= 29135 9101
refl 29134
law 29137
subst 29136 4615 16523 16560 29138
= 1 29135
spec 29064 17 29065
subst 29140 29134 28999 29141 29138
subst 29125 29134 29132 29139 29142
subst 29125 29132 29126 29133 29143
subst 29125 29126 28985 29131 29144
refl 29001
law 29146
subst 29124 28999 28985 29145 29147
subst 29005 29006 28989 29122 29148
* 28996 1
+ 4773 29113
= 29150 29151
* 21585 1
+ 16406 59
= 29153 29154
all 29155
spec 80 384 5693
spec 29156 28986 29157
spec 29152 24594 29158
subst 28998 29001 28989 29149 29159
* 28993 69
* 28996 368
= 29162 29150
refl 29161
law 29164
subst 29163 69 24594 27246 29165
= 28990 27390
= 28955 1
* 384 21994
* 532 21996
= 29170 1
* 384 51
+ 29172 28986
* 532 51
+ 29174 28995
+ 1 28995
= 29175 29176
spec 53 384 5693
refl 29173
law 29179
subst 29177 29172 384 29178 29180
* 532 236
+ 29174 4773
= 29182 29183
spec 21114 51 21115
spec 29184 539 29185
subst 29171 29173 28993 29181 29186
= 28955 4773
refl 28948
law 29189
subst 29188 993 21994 22126 29190
subst 29168 29169 28993 29187 29191
refl 28975
law 29193
subst 29167 28948 28993 29192 29194
subst 28992 29161 28994 29166 29195
subst 28992 28994 28989 29160 29196
subst 28991 28975 28989 29197 29194
+ 24594 29012
* 29199 384
+ 12417 29014
* 29201 532
= 29202 1
* 24594 384
* 29012 384
+ 29204 29205
* 12417 532
* 29014 532
+ 29207 29208
= 29209 1
+ 28985 29205
+ 29007 29208
= 29212 29009
= 29208 1
* 16496 384
* 5 29215
* 18619 532
* 17 29217
= 29218 70
= 29217 1
* 539 384
* 17 29221
* 710 532
* 117 29223
= 29224 258
spec 18656 384 18657
refl 29222
law 29227
subst 29225 29221 28986 29226 29228
* 18619 1
* 117 17662
= 29230 29231
spec 27257 539 27258
spec 29232 384 29233
subst 29220 29222 28987 29229 29234
refl 29216
law 29236
subst 29219 29215 28987 29235 29237
* 29014 1
* 17 29230
= 29239 29240
spec 27239 16496 27240
spec 29241 384 29242
subst 29214 29216 28988 29238 29243
refl 29211
law 29245
subst 29213 29205 28988 29244 29246
+ 1 29208
= 29209 29248
spec 27235 384 27241
refl 29206
law 29251
subst 29249 29204 28985 29250 29252
subst 29210 29211 28989 29247 29253
* 29201 1
+ 27233 29239
= 29255 29256
+ 12637 5
* 29258 1
* 12637 1
+ 29260 59
= 29259 29261
all 29262
spec 80 24594 5693
spec 29263 29012 29264
spec 29257 384 29265
subst 29203 29206 28989 29254 29266
= 28983 16467
= 28982 1
* 22133 5
* 22136 17
= 29271 1
* 16496 5
+ 69 29273
* 18619 17
+ 368 29275
= 29276 1
+ 24594 29273
+ 12417 29275
= 29279 27229
= 29275 1
* 17 18733
* 117 18739
= 29283 1
* 24594 539
spec 27235 539 27241
* 69 539
* 368 710
= 29288 18655
refl 29287
law 29290
subst 29289 69 24594 27246 29291
= 1 29288
spec 27253 539 27259
subst 29293 29287 29282 29294 29291
subst 29284 29287 29285 29292 29295
subst 29284 29285 29012 29286 29296
* 17 16404
* 117 18593
= 29299 258
refl 29298
law 29301
subst 29300 16404 18733 18778 29302
spec 29232 5 29233
subst 29281 29298 29282 29303 29304
subst 29281 29282 29012 29297 29305
refl 29278
law 29307
subst 29280 29273 29012 29306 29308
+ 1 29275
= 29276 29310
refl 29274
law 29312
subst 29311 69 24594 27246 29313
subst 29277 29278 29199 29309 29314
* 22136 1
+ 258 29230
= 29316 29317
spec 27851 16496 27852
spec 29318 5 29319
subst 29272 29274 29199 29315 29320
= 28982 15839
refl 28980
law 29323
subst 29322 21975 22133 22213 29324
subst 29269 29270 29199 29321 29325
refl 28981
law 29327
subst 29268 28980 29199 29326 29328
subst 28984 29200 28989 29267 29329
subst 28984 28989 28975 29198 29330
= 1 28983
* 1752 384
s 29333
+ 29334 1
= 29335 1830
imp 29336 89
all 29337
imp 29338 89
+ 1835 29333
= 17 29340
imp 29341 89
all 29342
imp 29343 89
imp 29344 89
imp 29339 29345
imp 29346 89
imp 29347 89
imp 1827 29348
imp 29349 89
imp 29350 89
imp 753 29351
imp 29352 89
imp 29353 89
all 29354
imp 29355 89
imp 29356 89
all 29357
imp 29358 89
* 1717 532
s 29360
+ 29361 1
= 29362 1900
imp 29363 89
all 29364
imp 29365 89
+ 1905 29360
= 17 29367
imp 29368 89
all 29369
imp 29370 89
imp 29371 89
imp 29366 29372
imp 29373 89
imp 29374 89
imp 1897 29375
imp 29376 89
imp 29377 89
imp 753 29378
imp 29379 89
imp 29380 89
all 29381
imp 29382 89
imp 29383 89
all 29384
imp 29385 89
= 2545 1067
+ 2161 1
= 29388 1067
imp 29389 89
all 29390
imp 29391 89
imp 29392 6244
= 22371 1313
imp 29394 89
all 29395
imp 29396 89
= 22987 1427
= 1174 7834
imp 29399 89
all 29400
imp 29401 89
+ 7839 384
= 17 29403
imp 29404 89
all 29405
imp 29406 89
imp 29407 89
imp 29402 29408
imp 29409 89
imp 29410 89
imp 23174 29411
imp 29412 89
imp 29413 89
imp 753 29414
imp 29415 89
imp 29416 89
all 29417
imp 29418 89
imp 29419 89
all 29420
imp 29421 89
* 59 799
= 29423 17
imp 29424 89
imp 1269 29425
imp 29426 89
imp 29427 89
imp 23006 29428
imp 29429 89
imp 29430 89
imp 29422 29431
imp 29432 89
imp 29433 89
imp 29398 29434
imp 29435 89
imp 29436 89
all 29437
imp 29438 89
imp 29439 89
all 29440
imp 29441 89
imp 29442 89
all 29443
imp 29444 89
imp 29445 89
all 29446
imp 29447 89
imp 29397 29448
imp 29449 89
imp 29393 29450
imp 29451 89
+ 1828 1
= 29453 1313
imp 29454 89
all 29455
imp 29456 89
imp 29457 17629
= 6526 1752
imp 29459 89
all 29460
imp 29461 89
= 23166 1390
= 174 7768
imp 29464 89
all 29465
imp 29466 89
imp 29467 777
all 29468
all 29469
= 1174 8647
imp 29471 89
all 29472
imp 29473 89
+ 8652 384
= 17 29475
imp 29476 89
all 29477
imp 29478 89
imp 29479 89
imp 29474 29480
imp 29481 89
imp 29482 89
imp 29470 29483
imp 29484 89
imp 29485 89
imp 753 29486
imp 29487 89
imp 29488 89
all 29489
imp 29490 89
imp 29491 89
all 29492
imp 29493 89
* 59 1166
= 29495 17
imp 29496 89
imp 1269 29497
imp 29498 89
imp 29499 89
imp 23185 29500
imp 29501 89
imp 29502 89
imp 29494 29503
imp 29504 89
imp 29505 89
imp 29463 29506
imp 29507 89
imp 29508 89
all 29509
imp 29510 89
imp 29511 89
all 29512
imp 29513 89
imp 29514 89
all 29515
imp 29516 89
imp 29517 89
all 29518
imp 29519 89
imp 29462 29520
imp 29521 89
imp 29458 29522
imp 29523 89
= 2540 1313
* 1427 539
s 29526
+ 29527 1
= 29528 4207
imp 29529 89
all 29530
imp 29531 89
+ 4212 29526
= 17 29533
imp 29534 89
all 29535
imp 29536 89
imp 29537 89
imp 29532 29538
imp 29539 89
imp 29540 89
imp 4204 29541
imp 29542 89
imp 29543 89
imp 753 29544
imp 29545 89
imp 29546 89
all 29547
imp 29548 89
imp 29549 89
all 29550
imp 29551 89
* 21978 1
* 29553 532
= 29554 28978
imp 28884 29555
imp 29386 29556
imp 29552 29557
imp 29525 29558
imp 29524 29559
+ 1898 1
= 29561 1752
imp 29562 89
all 29563
imp 29564 89
imp 29565 8249
= 7589 1717
imp 29567 89
all 29568
imp 29569 89
+ 1390 117
= 29571 4197
= 174 7860
imp 29573 89
all 29574
imp 29575 89
imp 29576 777
all 29577
all 29578
* 8268 5
s 29580
= 1174 29581
imp 29582 89
all 29583
imp 29584 89
* 1 29581
+ 29586 384
= 17 29587
imp 29588 89
all 29589
imp 29590 89
imp 29591 89
imp 29585 29592
imp 29593 89
imp 29594 89
imp 29579 29595
imp 29596 89
imp 29597 89
imp 753 29598
imp 29599 89
imp 29600 89
all 29601
imp 29602 89
imp 29603 89
all 29604
imp 29605 89
imp 29470 8661
imp 29607 89
imp 29608 89
imp 753 29609
imp 29610 89
imp 29611 89
all 29612
imp 29613 89
imp 29614 89
all 29615
imp 29616 89
* 59 1305
= 29618 17
imp 29619 89
imp 1269 29620
imp 29621 89
imp 29622 89
imp 29617 29623
imp 29624 89
imp 29625 89
imp 29606 29626
imp 29627 89
imp 29628 89
imp 29572 29629
imp 29630 89
imp 29631 89
all 29632
imp 29633 89
imp 29634 89
all 29635
imp 29636 89
imp 29637 89
all 29638
imp 29639 89
imp 29640 89
all 29641
imp 29642 89
imp 29570 29643
imp 29644 89
imp 29566 29645
imp 29646 89
= 22834 1752
* 1390 710
s 29649
+ 29650 1
= 29651 7561
imp 29652 89
all 29653
imp 29654 89
+ 7566 29649
= 17 29656
imp 29657 89
all 29658
imp 29659 89
imp 29660 89
imp 29655 29661
imp 29662 89
imp 29663 89
imp 22914 29664
imp 29665 89
imp 29666 89
imp 753 29667
imp 29668 89
imp 29669 89
all 29670
imp 29671 89
imp 29672 89
all 29673
imp 29674 89
* 59 539
= 29676 29333
imp 28434 29677
imp 4232 29678
imp 29675 29679
imp 29648 29680
imp 29647 29681
all 29682
+ 4205 1
= 29684 1717
imp 29685 89
all 29686
imp 29687 89
= 710 0
imp 29688 29689
= 7904 1427
imp 29691 89
all 29692
imp 29693 89
+ 4197 117
= 29695 7226
= 174 7940
imp 29697 89
all 29698
imp 29699 89
imp 29700 777
all 29701
all 29702
s 7768
* 29704 5
s 29705
= 1174 29706
imp 29707 89
all 29708
imp 29709 89
* 1 29706
+ 29711 384
= 17 29712
imp 29713 89
all 29714
imp 29715 89
imp 29716 89
imp 29710 29717
imp 29718 89
imp 29719 89
imp 29703 29720
imp 29721 89
imp 29722 89
imp 753 29723
imp 29724 89
imp 29725 89
all 29726
imp 29727 89
imp 29728 89
all 29729
imp 29730 89
= 582 29581
imp 29732 89
all 29733
imp 29734 89
+ 29586 132
= 17 29736
imp 29737 89
all 29738
imp 29739 89
imp 29740 89
imp 29735 29741
imp 29742 89
imp 29743 89
imp 29579 29744
imp 29745 89
imp 29746 89
imp 753 29747
imp 29748 89
imp 29749 89
all 29750
imp 29751 89
imp 29752 89
all 29753
imp 29754 89
* 59 1426
= 29756 17
imp 29757 89
imp 1269 29758
imp 29759 89
imp 29760 89
imp 29755 29761
imp 29762 89
imp 29763 89
imp 29731 29764
imp 29765 89
imp 29766 89
imp 29696 29767
imp 29768 89
imp 29769 89
all 29770
imp 29771 89
imp 29772 89
all 29773
imp 29774 89
imp 29775 89
all 29776
imp 29777 89
imp 29778 89
all 29779
imp 29780 89
imp 29694 29781
imp 29782 89
imp 29690 29783
imp 29784 89
= 22829 1717
imp 22995 7756
imp 29787 89
imp 29788 89
imp 753 29789
imp 29790 89
imp 29791 89
all 29792
imp 29793 89
imp 29794 89
all 29795
imp 29796 89
imp 28918 1456
imp 22925 29798
imp 29797 29799
imp 29786 29800
imp 29785 29801
all 29802
all 29803
+ 7055 1
= 29805 1427
imp 29806 89
all 29807
imp 29808 89
= 799 0
imp 29809 29810
= 8728 1390
imp 29812 89
all 29813
imp 29814 89
+ 7226 117
= 29816 7358
s 27099
= 174 29818
imp 29819 89
all 29820
imp 29821 89
imp 29822 777
all 29823
all 29824
s 7860
* 29826 5
s 29827
= 1174 29828
imp 29829 89
all 29830
imp 29831 89
* 1 29828
+ 29833 384
= 17 29834
imp 29835 89
all 29836
imp 29837 89
imp 29838 89
imp 29832 29839
imp 29840 89
imp 29841 89
imp 29825 29842
imp 29843 89
imp 29844 89
imp 753 29845
imp 29846 89
imp 29847 89
all 29848
imp 29849 89
imp 29850 89
all 29851
imp 29852 89
= 582 29706
imp 29854 89
all 29855
imp 29856 89
+ 29711 132
= 17 29858
imp 29859 89
all 29860
imp 29861 89
imp 29862 89
imp 29857 29863
imp 29864 89
imp 29865 89
imp 29703 29866
imp 29867 89
imp 29868 89
imp 753 29869
imp 29870 89
imp 29871 89
all 29872
imp 29873 89
imp 29874 89
all 29875
imp 29876 89
* 59 1389
= 29878 17
imp 29879 89
imp 1269 29880
imp 29881 89
imp 29882 89
imp 29877 29883
imp 29884 89
imp 29885 89
imp 29853 29886
imp 29887 89
imp 29888 89
imp 29817 29889
imp 29890 89
imp 29891 89
all 29892
imp 29893 89
imp 29894 89
all 29895
imp 29896 89
imp 29897 89
all 29898
imp 29899 89
imp 29900 89
all 29901
imp 29902 89
imp 29815 29903
imp 29904 89
imp 29811 29905
imp 29906 89
imp 1269 29424
imp 23006 29908
imp 29422 29909
imp 29398 29910
imp 29907 29911
all 29912
all 29913
all 29914
+ 7268 1
= 29916 1390
imp 29917 89
all 29918
imp 29919 89
imp 29920 1372
= 27088 4197
imp 29922 89
all 29923
imp 29924 89
+ 7358 117
= 29926 7655
v n22
s 29928
= 174 29929
imp 29930 89
all 29931
imp 29932 89
imp 29933 777
all 29934
all 29935
s 7940
* 29937 5
s 29938
= 1174 29939
imp 29940 89
all 29941
imp 29942 89
* 1 29939
+ 29944 384
= 17 29945
imp 29946 89
all 29947
imp 29948 89
imp 29949 89
imp 29943 29950
imp 29951 89
imp 29952 89
imp 29936 29953
imp 29954 89
imp 29955 89
imp 753 29956
imp 29957 89
imp 29958 89
all 29959
imp 29960 89
imp 29961 89
all 29962
imp 29963 89
= 582 29828
imp 29965 89
all 29966
imp 29967 89
+ 29833 132
= 17 29969
imp 29970 89
all 29971
imp 29972 89
imp 29973 89
imp 29968 29974
imp 29975 89
imp 29976 89
imp 29825 29977
imp 29978 89
imp 29979 89
imp 753 29980
imp 29981 89
imp 29982 89
all 29983
imp 29984 89
imp 29985 89
all 29986
imp 29987 89
imp 29988 1460
imp 29989 89
imp 29990 89
imp 29964 29991
imp 29992 89
imp 29993 89
imp 29927 29994
imp 29995 89
imp 29996 89
all 29997
imp 29998 89
imp 29999 89
all 30000
imp 30001 89
imp 30002 89
all 30003
imp 30004 89
imp 30005 89
all 30006
imp 30007 89
imp 29925 30008
imp 30009 89
imp 29921 30010
imp 30011 89
imp 23185 1684
imp 29494 30013
imp 29463 30014
imp 30012 30015
all 30016
all 30017
all 30018
all 30019
+ 7832 1
= 30021 532
imp 30022 89
all 30023
imp 30024 89
imp 30025 1372
= 1374 7226
imp 30027 89
all 30028
imp 30029 89
= 1379 7768
v n23
s 30032
= 174 30033
imp 30034 89
all 30035
imp 30036 89
imp 30037 777
all 30038
all 30039
s 29818
* 30041 5
s 30042
= 1174 30043
imp 30044 89
all 30045
imp 30046 89
* 1 30043
+ 30048 384
= 17 30049
imp 30050 89
all 30051
imp 30052 89
imp 30053 89
imp 30047 30054
imp 30055 89
imp 30056 89
imp 30040 30057
imp 30058 89
imp 30059 89
imp 753 30060
imp 30061 89
imp 30062 89
all 30063
imp 30064 89
imp 30065 89
all 30066
imp 30067 89
imp 30068 1463
imp 30069 89
imp 30070 89
imp 30031 30071
imp 30072 89
imp 30073 89
all 30074
imp 30075 89
imp 30076 89
all 30077
imp 30078 89
imp 30079 89
all 30080
imp 30081 89
imp 30082 89
all 30083
imp 30084 89
imp 30030 30085
imp 30086 89
imp 30026 30087
imp 30088 89
= 1303 4197
imp 29606 1685
imp 30090 30091
imp 30089 30092
all 30093
all 30094
all 30095
all 30096
all 30097
spec 1694 1067 5693
spec 30098 993 30099
spec 30020 384 30100
spec 29915 132 30101
spec 29804 21978 30102
spec 29683 21975 30103
spec 29560 5 30104
mp 29452 30105 5693
= 2540 1
+ 710 384
s 30108
= 30109 198
refl 22731
law 30111
subst 30110 22730 710 5693 30112
+ 51 22741
= 1 30109
= 30109 1
+ 384 710
+ 30117 51
= 30118 1
+ 132 21994
spec 25538 539 25539
+ 384 3929
= 30122 2378
refl 22751
law 30124
subst 30123 3771 21994 22107 30125
+ 30117 1
+ 384 18932
= 30127 30128
+ 21472 1
= 30130 18636
all 30131
spec 23 132 5693
spec 30132 539 30133
spec 30129 51 30134
subst 30119 22751 30120 30126 30135
subst 30119 30120 30114 30121 30136
s 22741
= 1 30118
+ 30117 0
s 30140
= 30141 198
add0 22741
law 30143
refl 22769
law 30145
subst 30142 22768 22741 30144 30146
addS 22741 0
law 30148
subst 30119 22769 30138 30147 30149
refl 22742
law 30151
subst 30139 22742 30138 30150 30152
spec 22105 132 22106
subst 30110 22730 22741 30154 30112
subst 30116 30138 22742 30153 30155
subst 30116 22742 30114 30137 30156
subst 30115 22731 30114 30157 30112
+ 21996 384
= 30159 1
+ 51 30108
= 30161 236
refl 22791
law 30163
subst 30162 22730 22741 30154 30164
+ 21996 1
+ 51 18932
= 30166 30167
spec 8968 539 8969
spec 30168 132 30169
subst 30160 22791 30114 30165 30170
= 2540 16536
refl 2545
law 30173
subst 30172 993 21994 22126 30174
subst 30107 22788 30114 30171 30175
subst 30107 30114 22731 30158 30176
subst 30107 22731 1067 30113 30177
mp 29387 30106 30178
= 4039 1719
imp 30180 89
all 30181
imp 30182 89
+ 1724 532
= 17 30184
imp 30185 89
all 30186
imp 30187 89
imp 30188 89
imp 30183 30189
imp 30190 89
imp 30191 89
imp 1716 30192
imp 30193 89
imp 30194 89
imp 753 30195
imp 30196 89
imp 30197 89
all 30198
imp 30199 89
imp 30200 89
all 30201
imp 30202 89
= 685 1429
imp 30204 89
all 30205
imp 30206 89
+ 1434 117
= 17 30208
imp 30209 89
all 30210
imp 30211 89
imp 30212 89
imp 30207 30213
imp 30214 89
imp 30215 89
imp 1425 30216
imp 30217 89
imp 30218 89
imp 753 30219
imp 30220 89
imp 30221 89
all 30222
imp 30223 89
imp 30224 89
all 30225
imp 30226 89
* 1427 117
s 30228
+ 30229 1
= 30230 4207
imp 30231 89
all 30232
imp 30233 89
+ 4212 30228
= 17 30235
imp 30236 89
all 30237
imp 30238 89
imp 30239 89
imp 30234 30240
imp 30241 89
imp 30242 89
imp 4204 30243
imp 30244 89
imp 30245 89
imp 753 30246
imp 30247 89
imp 30248 89
all 30249
imp 30250 89
imp 30251 89
all 30252
imp 30253 89
imp 30227 30254
spec 889 710 5693
spec 30255 117 30256
mp 30203 30257 5693
mp 29386 30179 30258
imp 1716 7433
imp 30260 89
imp 30261 89
imp 753 30262
imp 30263 89
imp 30264 89
all 30265
imp 30266 89
imp 30267 89
all 30268
imp 30269 89
+ 8779 1
= 30271 1900
imp 30272 89
all 30273
imp 30274 89
+ 1905 8778
= 17 30276
imp 30277 89
all 30278
imp 30279 89
imp 30280 89
imp 30275 30281
imp 30282 89
imp 30283 89
imp 1897 30284
imp 30285 89
imp 30286 89
imp 753 30287
imp 30288 89
imp 30289 89
all 30290
imp 30291 89
imp 30292 89
all 30293
imp 30294 89
imp 30270 30295
spec 889 539 5693
spec 30296 17 30297
mp 2036 30298 5693
mp 29359 30259 30299
mp 1235 30300 5693
subst 29332 28981 21978 30301 29328
subst 28979 28981 28975 29331 30302
* 1313 1
= 28976 30304
= 22730 710
imp 26314 17629
imp 23096 29500
imp 30308 89
imp 30309 89
imp 26344 30310
imp 30311 89
imp 30312 89
imp 26320 30313
imp 30314 89
imp 30315 89
all 30316
imp 30317 89
imp 30318 89
all 30319
imp 30320 89
imp 30321 89
all 30322
imp 30323 89
imp 30324 89
all 30325
imp 30326 89
imp 26319 30327
imp 30328 89
imp 30307 30329
imp 30330 89
imp 26810 8249
imp 23262 29623
imp 30333 89
imp 30334 89
imp 26409 30335
imp 30336 89
imp 30337 89
imp 26816 30338
imp 30339 89
imp 30340 89
all 30341
imp 30342 89
imp 30343 89
all 30344
imp 30345 89
imp 30346 89
all 30347
imp 30348 89
imp 30349 89
all 30350
imp 30351 89
imp 26815 30352
imp 30353 89
imp 30332 30354
imp 30355 89
= 30108 799
= 1367 1429
imp 30358 89
all 30359
imp 30360 89
+ 1434 539
= 17 30362
imp 30363 89
all 30364
imp 30365 89
imp 30366 89
imp 30361 30367
imp 30368 89
imp 30369 89
imp 1425 30370
imp 30371 89
imp 30372 89
imp 753 30373
imp 30374 89
imp 30375 89
all 30376
imp 30377 89
imp 30378 89
all 30379
imp 30380 89
* 258 539
= 30382 132
imp 28884 30383
imp 30203 30384
imp 30381 30385
imp 30357 30386
imp 30356 30387
imp 26872 29689
imp 26937 29761
imp 30390 89
imp 30391 89
imp 26913 30392
imp 30393 89
imp 30394 89
imp 26879 30395
imp 30396 89
imp 30397 89
all 30398
imp 30399 89
imp 30400 89
all 30401
imp 30402 89
imp 30403 89
all 30404
imp 30405 89
imp 30406 89
all 30407
imp 30408 89
imp 26877 30409
imp 30410 89
imp 30389 30411
imp 30412 89
+ 799 532
= 30414 1166
= 22371 1392
imp 30416 89
all 30417
imp 30418 89
+ 1397 710
= 17 30420
imp 30421 89
all 30422
imp 30423 89
imp 30424 89
imp 30419 30425
imp 30426 89
imp 30427 89
imp 1388 30428
imp 30429 89
imp 30430 89
imp 753 30431
imp 30432 89
imp 30433 89
all 30434
imp 30435 89
imp 30436 89
all 30437
imp 30438 89
= 1455 384
imp 28434 30440
imp 1454 30441
imp 30439 30442
imp 30415 30443
imp 30413 30444
all 30445
imp 26982 29810
imp 27047 29883
imp 30448 89
imp 30449 89
imp 27023 30450
imp 30451 89
imp 30452 89
imp 26989 30453
imp 30454 89
imp 30455 89
all 30456
imp 30457 89
imp 30458 89
all 30459
imp 30460 89
imp 30461 89
all 30462
imp 30463 89
imp 30464 89
all 30465
imp 30466 89
imp 26987 30467
imp 30468 89
imp 30447 30469
imp 30470 89
+ 1166 539
= 30472 1305
imp 28918 29424
imp 3131 30474
imp 26274 30475
imp 30473 30476
imp 30471 30477
all 30478
all 30479
= 27088 1426
imp 30481 89
all 30482
imp 30483 89
= 1166 0
imp 30484 30485
+ 1426 1
= 30487 1389
imp 30488 89
all 30489
imp 30490 89
+ 1381 117
= 30492 7357
= 582 26998
imp 30494 89
all 30495
imp 30496 89
+ 27003 132
= 17 30498
imp 30499 89
all 30500
imp 30501 89
imp 30502 89
imp 30497 30503
imp 30504 89
imp 30505 89
imp 26996 30506
imp 30507 89
imp 30508 89
imp 753 30509
imp 30510 89
imp 30511 89
all 30512
imp 30513 89
imp 30514 89
all 30515
imp 30516 89
* 59 1418
= 30518 17
imp 30519 89
imp 1269 30520
imp 30521 89
imp 30522 89
imp 30517 30523
imp 30524 89
imp 30525 89
imp 27133 30526
imp 30527 89
imp 30528 89
imp 30493 30529
imp 30530 89
imp 30531 89
all 30532
imp 30533 89
imp 30534 89
all 30535
imp 30536 89
imp 30537 89
all 30538
imp 30539 89
imp 30540 89
all 30541
imp 30542 89
imp 30491 30543
imp 30544 89
imp 30486 30545
imp 30546 89
imp 1269 29496
imp 23096 30548
imp 26344 30549
imp 26320 30550
imp 30547 30551
all 30552
all 30553
all 30554
+ 4197 1
= 30556 1389
imp 30557 89
all 30558
imp 30559 89
imp 30560 1372
+ 1389 1
= 30562 1418
imp 30563 89
all 30564
imp 30565 89
+ 7357 117
= 30567 7505
= 174 29928
imp 30569 89
all 30570
imp 30571 89
imp 30572 777
all 30573
all 30574
* 7940 5
s 30576
= 1174 30577
imp 30578 89
all 30579
imp 30580 89
* 1 30577
+ 30582 384
= 17 30583
imp 30584 89
all 30585
imp 30586 89
imp 30587 89
imp 30581 30588
imp 30589 89
imp 30590 89
imp 30575 30591
imp 30592 89
imp 30593 89
imp 753 30594
imp 30595 89
imp 30596 89
all 30597
imp 30598 89
imp 30599 89
all 30600
imp 30601 89
= 582 27108
imp 30603 89
all 30604
imp 30605 89
+ 27113 132
= 17 30607
imp 30608 89
all 30609
imp 30610 89
imp 30611 89
imp 30606 30612
imp 30613 89
imp 30614 89
imp 27106 30615
imp 30616 89
imp 30617 89
imp 753 30618
imp 30619 89
imp 30620 89
all 30621
imp 30622 89
imp 30623 89
all 30624
imp 30625 89
imp 30626 1460
imp 30627 89
imp 30628 89
imp 30602 30629
imp 30630 89
imp 30631 89
imp 30568 30632
imp 30633 89
imp 30634 89
all 30635
imp 30636 89
imp 30637 89
all 30638
imp 30639 89
imp 30640 89
all 30641
imp 30642 89
imp 30643 89
all 30644
imp 30645 89
imp 30566 30646
imp 30647 89
imp 30561 30648
imp 30649 89
imp 23262 1684
imp 26409 30651
imp 26816 30652
imp 30650 30653
all 30654
all 30655
all 30656
all 30657
+ 7226 1
= 30659 532
imp 30660 89
all 30661
imp 30662 89
imp 30663 1372
= 1374 1381
imp 30665 89
all 30666
imp 30667 89
= 1379 7598
= 174 30032
imp 30670 89
all 30671
imp 30672 89
imp 30673 777
all 30674
all 30675
* 29818 5
s 30677
= 1174 30678
imp 30679 89
all 30680
imp 30681 89
* 1 30678
+ 30683 384
= 17 30684
imp 30685 89
all 30686
imp 30687 89
imp 30688 89
imp 30682 30689
imp 30690 89
imp 30691 89
imp 30676 30692
imp 30693 89
imp 30694 89
imp 753 30695
imp 30696 89
imp 30697 89
all 30698
imp 30699 89
imp 30700 89
all 30701
imp 30702 89
imp 30703 1463
imp 30704 89
imp 30705 89
imp 30669 30706
imp 30707 89
imp 30708 89
all 30709
imp 30710 89
imp 30711 89
all 30712
imp 30713 89
imp 30714 89
all 30715
imp 30716 89
imp 30717 89
all 30718
imp 30719 89
imp 30668 30720
imp 30721 89
imp 30664 30722
imp 30723 89
= 1303 1418
imp 26913 1685
imp 30725 30726
imp 30724 30727
all 30728
all 30729
all 30730
all 30731
all 30732
spec 1694 710 5693
spec 30733 539 30734
spec 30658 532 30735
spec 30555 132 30736
spec 30480 117 30737
spec 30446 17 30738
spec 30388 5 30739
mp 30331 30740 5693
mp 30306 30741 5693
mp 30203 30742 5693
mp 2036 30743 5693
mp 1235 30744 5693
refl 28974
law 30746
subst 30305 27243 117 30745 30747
subst 28977 21978 28975 30303 30748
* 17 28995
* 5 30750
+ 27214 30751
= 1 28976
* 21996 27214
* 17 16546
* 9441 30755
= 30756 1
* 51 27214
* 710 27214
+ 30758 30759
* 51 30755
* 799 30755
+ 30761 30762
= 30763 1
+ 27214 30759
+ 30755 30762
+ 30755 1
= 30766 30767
= 30762 1
* 710 16528
* 5 30770
* 799 16546
* 17 30772
= 30773 70
= 30772 1
* 17 29223
* 799 539
* 117 30777
= 30778 258
* 1 799
= 18154 30780
spec 66 710 5693
spec 30781 532 30782
refl 30776
law 30784
subst 30779 29223 28995 30783 30785
* 18739 532
* 18758 1
* 117 18154
= 30788 30789
spec 27257 710 27258
spec 30790 532 30791
* 18593 532
* 799 117
* 30794 539
= 30795 18609
spec 30781 17 30782
refl 30793
law 30798
subst 30796 18593 18739 30797 30799
= 1 30795
* 30794 1
* 799 258
= 30802 30803
* 1166 5
* 30805 1
* 1166 59
= 30806 30807
all 30808
spec 86 710 5693
spec 30809 17 30810
spec 30804 532 30811
subst 30801 30793 30770 30812 30799
subst 30775 30793 30787 30800 30813
subst 30775 30787 30776 30792 30814
subst 30775 30776 30750 30786 30815
refl 30771
law 30817
subst 30774 30770 30750 30816 30818
* 18618 16528
* 18697 1
* 17 18154
= 30821 30822
spec 27239 710 27240
spec 30823 16528 30824
* 17660 16528
* 799 17
* 30827 16546
* 1 16546
= 30828 30829
spec 30781 5 30782
refl 30826
law 30832
subst 30830 17660 18618 30831 30833
= 1 30828
* 30827 1
* 799 70
= 30836 30837
spec 30809 5 30810
spec 30838 16528 30839
subst 30835 30826 30759 30840 30833
subst 30769 30826 30820 30834 30841
subst 30769 30820 30771 30825 30842
subst 30769 30771 30751 30819 30843
refl 30765
law 30845
subst 30768 30759 30751 30844 30846
+ 1 30762
= 30763 30848
spec 56 27214 5693
refl 30760
law 30851
subst 30849 30758 27214 30850 30852
subst 30764 30765 30752 30847 30853
* 9441 1
+ 55 18154
= 30855 30856
spec 9016 710 9017
spec 30857 27214 30858
subst 30757 30760 30752 30854 30859
* 21996 27243
* 9441 27244
= 30862 30855
= 27244 1
subst 30864 27232 27214 27242 27249
refl 30861
law 30866
subst 30863 27243 27214 30865 30867
* 1 27244
= 28976 30869
= 1313 1
+ 1 799
= 14762 30872
spec 15 710 5693
spec 30873 51 30874
= 1 3818
= 3818 1
= 9462 198
add0 710
law 30879
refl 22113
law 30881
subst 30878 22112 710 30880 30882
addS 710 0
law 30884
subst 30877 22113 1067 30883 30885
refl 3929
law 30887
subst 30876 3929 1067 30886 30888
subst 30871 3929 21996 30875 30889
subst 30870 1067 21996 30890 30747
subst 28977 30861 30754 30868 30891
subst 28977 30754 30752 30860 30892
subst 30753 28974 30752 30893 30747
* 28996 24594
* 539 799
+ 539 30896
* 30897 12417
= 30898 1
* 28995 24594
+ 27321 30900
* 30896 12417
+ 27324 30902
= 30903 1
+ 27214 30900
+ 30755 30902
= 30906 30767
= 30902 1
* 5 18739
* 532 30909
* 17 18758
* 539 30911
= 30912 1
* 532 18739
* 5 30914
* 539 18758
* 17 30916
= 30917 70
= 30916 1
* 16528 710
* 16546 1
* 117 16406
= 30921 30922
spec 27257 532 27258
spec 30923 710 30924
* 16415 710
* 16651 799
= 30927 30780
refl 30926
law 30929
subst 30928 16415 16528 27336 30930
= 1 30927
* 16651 1
* 539 258
= 30933 30934
spec 27360 17 27361
spec 30935 710 30936
subst 30932 30926 30914 30937 30930
subst 30919 30926 30920 30931 30938
subst 30919 30920 30750 30925 30939
refl 30915
law 30941
subst 30918 30914 30750 30940 30942
* 16438 18739
spec 27343 18739 27344
* 4771 18739
* 18596 18758
* 1 18758
= 30947 30948
refl 30946
law 30950
subst 30949 4771 16438 27349 30951
= 1 30947
spec 27356 18739 27362
subst 30953 30946 30910 30954 30951
subst 30913 30946 30944 30952 30955
subst 30913 30944 30915 30945 30956
subst 30913 30915 30751 30943 30957
* 710 24594
* 532 30959
* 799 12417
* 539 30961
= 30962 16406
= 30961 1
* 5 18593
* 17 30794
= 30966 70
refl 30965
law 30968
subst 30967 18593 18739 30797 30969
* 18618 17
spec 30823 17 30824
* 17660 17
* 30827 117
= 30974 9101
refl 30973
law 30976
subst 30975 17660 18618 30831 30977
= 1 30974
spec 30838 17 30839
subst 30979 30973 30959 30980 30977
subst 30964 30973 30971 30978 30981
subst 30964 30971 30965 30972 30982
subst 30964 30965 30909 30970 30983
refl 30960
law 30985
subst 30963 30959 30909 30984 30986
* 30896 1
* 539 18154
= 30988 30989
spec 27360 710 27361
spec 30990 24594 30991
subst 30908 30960 30910 30987 30992
subst 30908 30910 30751 30958 30993
refl 30905
law 30995
subst 30907 30900 30751 30994 30996
+ 1 30902
= 30903 30998
refl 30901
law 31000
subst 30999 27321 27214 27367 31001
subst 30904 30905 30752 30997 31002
* 30897 1
+ 16406 30988
= 31004 31005
* 21752 1
+ 17662 59
= 31007 31008
all 31009
spec 80 532 5693
spec 31010 28995 31011
spec 31006 24594 31012
subst 30899 30901 30752 31003 31013
* 28996 69
* 30897 368
= 31016 31004
refl 31015
law 31018
subst 31017 69 24594 27246 31019
= 28972 27390
= 28953 1
* 21996 532
* 9441 539
= 31024 1
* 51 532
+ 31026 29223
* 51 539
+ 31028 30777
= 31029 1
+ 532 29223
+ 539 30777
= 31032 3101
refl 31031
law 31034
subst 31033 29223 28995 30783 31035
+ 1 30777
= 31029 31037
spec 56 532 5693
refl 31027
law 31040
subst 31038 31026 532 31039 31041
subst 31030 31031 28996 31036 31042
spec 30857 532 30858
subst 31025 31027 28996 31043 31044
= 28953 18609
refl 21983
law 31047
subst 31046 1067 21996 30890 31048
subst 31022 31023 28996 31045 31049
* 21983 69
refl 31051
law 31052
subst 31021 21983 28996 31050 31053
subst 28973 31015 30895 31020 31054
subst 28973 30895 30752 31014 31055
subst 28973 30752 28974 30894 31056
subst 28973 28974 28975 30749 31057
subst 28971 69 198 5693 31058
mp 28952 28968 31059
mp 28949 5693 31060
intro 31061
gen 31062
mp 28896 28947 31063
intro 31064
dne 31065
mp 28893 5693 31066
intro 31067
gen 31068
mp 26593 26594 31069
intro 31070
dne 31071
mp 28891 5693 31072
intro 31073
gen 31074
mp 28886 28887 31075
intro 31076
dne 31077
mp 28889 5693 31078
intro 31079
gen 31080
mp 28886 28887 31081
intro 31082
dne 31083
mp 28873 5693 31084
intro 31085
gen 31086
mp 2009 28872 31087
intro 31088
dne 31089
mp 3748 5693 31090
intro 31091
= 591 28499
imp 2910 196
imp 1701 31094
= 4039 17
imp 31096 89
all 31097
imp 31098 89
imp 31099 196
= 1303 799
imp 4073 1975
imp 31102 89
imp 31103 89
imp 31101 31104
imp 31105 89
imp 31106 89
all 31107
imp 31108 89
imp 31109 89
all 31110
imp 31111 89
imp 31112 89
all 31113
imp 31114 89
imp 31115 89
all 31116
imp 31117 89
imp 21659 31118
imp 31119 89
imp 31100 31120
imp 31121 89
imp 31122 196
imp 31099 31123
all 31124
spec 2000 117 5693
spec 31125 17 31126
spec 31095 5 31127
mp 2005 31128 5693
mp 2084 31129 5693
subst 4574 5 0 31130 6445
* 581 0
= 31132 11853
imp 28572 196
imp 1888 31134
= 15067 17
imp 31136 89
all 31137
imp 31138 89
imp 31139 196
= 1303 1313
imp 28631 1975
imp 31142 89
imp 31143 89
imp 31141 31144
imp 31145 89
imp 31146 89
all 31147
imp 31148 89
imp 31149 89
all 31150
imp 31151 89
imp 31152 89
all 31153
imp 31154 89
imp 31155 89
all 31156
imp 31157 89
imp 6954 31158
imp 31159 89
imp 31140 31160
imp 31161 89
imp 31162 196
imp 31139 31163
all 31164
spec 2000 303 5693
spec 31165 173 31166
spec 31135 1 31167
= 1884 6
imp 31169 89
all 31170
imp 31171 89
imp 20459 31172
spec 180 303 5693
spec 31173 17 31174
mp 2005 31175 5693
mp 2217 31168 31176
mp 3745 31177 5693
subst 4378 1 0 31178 6521
= 31132 1
* 0 173
* 0 303
= 1 31182
= 31182 1
* 0 11767
spec 49 11767 5693
= 31182 48
refl 31181
law 31188
subst 31187 173 11767 11849 31189
subst 31184 31185 0 31186 31190
subst 31183 31181 0 31191 31189
* 11769 0
mul0 11769
law 31194
= 31132 10541
refl 21356
law 31197
subst 31196 303 11769 12532 31198
subst 31180 31193 0 31195 31199
subst 31180 0 31181 31192 31200
subst 31133 0 1 31179 31201
subst 31093 0 5 31131 31202
mp 3748 5693 31203
intro 31204
mp 28867 31092 31205
intro 31206
dne 31207
intro 31208
intro 31209
gen 31210
gen 31211
gen 31212
gen 31213
mp 3754 28866 31214
intro 31215
imp 2788 89
all 31217
imp 31218 89
imp 20576 31219
imp 3721 31220
all 31221
= 2538 710
imp 31223 2763
imp 31224 89
imp 31225 89
all 31226
imp 31227 89
imp 31228 89
all 31229
imp 31230 89
imp 31231 2608
imp 489 31232
imp 3418 31233
all 31234
all 31235
all 31236
imp 31237 1600
imp 31238 89
imp 31239 89
imp 2533 31240
imp 31241 89
imp 31242 89
all 31243
imp 31244 89
imp 31245 89
all 31246
imp 31247 89
imp 31248 89
all 31249
imp 31250 89
imp 21266 31251
ind 3721
spec 31249 0 5693
spec 3624 1 5693
mp 3624 31254 31255
intro 31256
intro 31257
mp 31252 31253 31258
imp 191 113
imp 19182 31260
spec 130 1 5693
spec 129 198 31262
spec 31261 6 31263
spec 107 1 5693
mp 107 31264 31265
mp 20576 31266 5693
mp 3574 5693 31267
imp 3685 5188
imp 31269 89
imp 31270 89
imp 2533 31271
imp 31272 89
imp 31273 89
all 31274
imp 31275 89
imp 31276 89
all 31277
imp 31278 89
imp 31279 89
all 31280
imp 31281 89
imp 3650 89
all 31283
= 140 532
imp 31285 2739
imp 31286 89
imp 31287 89
all 31288
imp 31289 89
imp 31290 89
all 31291
imp 31292 89
imp 31293 89
all 31294
imp 31295 89
imp 383 31296
spec 2752 17 5693
spec 31297 5 31298
= 685 6
imp 31300 89
all 31301
imp 31302 89
imp 31303 126
spec 272 5 5693
spec 31304 17 31305
mp 606 31306 5693
mp 395 31299 31307
imp 21554 89
all 31309
imp 31310 89
spec 31309 8 5693
imp 2802 5259
imp 31313 89
imp 31314 89
imp 2533 31315
imp 31316 89
imp 31317 89
all 31318
imp 31319 89
imp 31320 89
all 31321
imp 31322 89
s 1303
+ 31324 1
= 31325 5077
imp 31326 89
all 31327
imp 31328 89
+ 5082 1303
= 17 31330
imp 31331 89
all 31332
imp 31333 89
imp 31334 89
imp 31329 31335
imp 31336 89
imp 31337 89
imp 21543 31338
imp 31339 89
imp 31340 89
imp 2533 31341
imp 31342 89
imp 31343 89
all 31344
imp 31345 89
imp 31346 89
all 31347
imp 31348 89
imp 2831 31349
imp 31323 31350
imp 21823 21456
all 31352
all 31353
all 31354
= 3537 4143
imp 31356 89
all 31357
imp 31358 89
+ 4148 1164
= 17 31360
imp 31361 89
all 31362
imp 31363 89
imp 31364 89
imp 31359 31365
imp 31366 89
imp 31367 89
imp 31355 31368
imp 31369 89
imp 31370 89
imp 2533 31371
imp 31372 89
imp 31373 89
all 31374
imp 31375 89
imp 31376 89
all 31377
imp 31378 89
imp 21529 31379
imp 21471 31380
all 31381
imp 3501 21569
all 31383
all 31384
all 31385
imp 31386 1667
imp 31387 89
imp 31388 89
imp 2533 31389
imp 31390 89
imp 31391 89
all 31392
imp 31393 89
imp 31394 89
all 31395
imp 31396 89
imp 3531 21569
all 31398
all 31399
all 31400
imp 31401 3553
imp 31402 89
imp 31403 89
imp 2533 31404
imp 31405 89
imp 31406 89
all 31407
imp 31408 89
imp 31409 89
all 31410
imp 31411 89
imp 31231 31412
imp 31397 31413
all 31414
all 31415
spec 3701 117 5693
spec 31416 17 31417
spec 31382 5 31418
spec 31351 1 31419
mp 3681 31420 5693
mp 3650 31421 5693
mp 3696 31312 31422
intro 31423
mp 31311 5693 31424
intro 31425
gen 31426
mp 31284 31308 31427
intro 31428
dne 31429
mp 31282 5693 31430
intro 31431
gen 31432
mp 3719 31268 31433
intro 31434
dne 31435
intro 31436
intro 31437
gen 31438
mp 31222 31259 31439
gen 31440
mp 3723 31216 31441
intro 31442
= 25850 5077
imp 31444 89
all 31445
imp 31446 89
+ 5082 1926
= 17 31448
imp 31449 89
all 31450
imp 31451 89
imp 31452 89
imp 31447 31453
imp 31454 89
imp 31455 89
imp 21543 31456
imp 31457 89
imp 31458 89
imp 2533 31459
imp 31460 89
imp 31461 89
all 31462
imp 31463 89
imp 31464 89
all 31465
imp 31466 89
= 25751 4143
imp 31468 89
all 31469
imp 31470 89
+ 4148 2357
= 17 31472
imp 31473 89
all 31474
imp 31475 89
imp 31476 89
imp 31471 31477
imp 31478 89
imp 31479 89
imp 31355 31480
imp 31481 89
imp 31482 89
imp 2533 31483
imp 31484 89
imp 31485 89
all 31486
imp 31487 89
imp 31488 89
all 31489
imp 31490 89
= 7 401
imp 31492 89
all 31493
imp 31494 89
* 1 401
+ 31496 5
= 532 31497
imp 31498 89
all 31499
imp 31500 89
imp 31501 89
imp 31495 31502
imp 31503 89
imp 31504 345
imp 4137 31505
all 31506
all 31507
imp 31508 89
imp 31479 31509
imp 31510 89
imp 31511 89
all 31512
imp 31513 89
imp 31514 89
all 31515
imp 548 345
imp 22865 31517
all 31518
all 31519
imp 31520 89
imp 12597 31521
imp 31522 89
imp 31523 89
all 31524
imp 31525 89
imp 31526 89
all 31527
imp 31528 89
= 799 712
imp 31530 89
all 31531
imp 31532 89
imp 31533 89
imp 709 31534
imp 31535 89
imp 31536 345
imp 703 31537
all 31538
all 31539
imp 31540 89
imp 699 31541
imp 31542 89
imp 31543 89
all 31544
imp 31545 89
imp 31546 89
all 31547
imp 31548 89
all 31549
all 31550
spec 735 5 5693
spec 31551 1 31552
spec 733 581 31553
spec 31529 2287 31554
imp 6690 21569
all 31556
all 31557
all 31558
= 25856 6707
imp 31560 89
all 31561
imp 31562 89
+ 6712 3084
= 17 31564
imp 31565 89
all 31566
imp 31567 89
imp 31568 89
imp 31563 31569
imp 31570 89
imp 31571 89
imp 31559 31572
imp 31573 89
imp 31574 89
imp 2533 31575
imp 31576 89
imp 31577 89
all 31578
imp 31579 89
imp 31580 89
all 31581
imp 31582 89
imp 6854 21685
all 31584
all 31585
all 31586
= 25151 2163
imp 31588 89
all 31589
imp 31590 89
+ 2168 3079
= 17 31592
imp 31593 89
all 31594
imp 31595 89
imp 31596 89
imp 31591 31597
imp 31598 89
imp 31599 89
imp 31587 31600
imp 31601 89
imp 31602 89
imp 2533 31603
imp 31604 89
imp 31605 89
all 31606
imp 31607 89
imp 31608 89
all 31609
imp 31610 89
= 117 2526
imp 31612 89
all 31613
imp 31614 89
imp 31615 89
imp 2525 31616
imp 31617 89
= 532 2601
imp 31619 89
all 31620
imp 31621 89
imp 31622 89
imp 2600 31623
imp 31624 89
imp 21567 31625
imp 6311 31626
imp 6690 31627
all 31628
all 31629
all 31630
= 117 31564
imp 31632 89
all 31633
imp 31634 89
imp 31635 89
imp 31563 31636
imp 31637 89
imp 31638 89
imp 31631 31639
imp 31640 89
imp 31641 89
imp 31618 31642
imp 31643 89
imp 31644 89
all 31645
imp 31646 89
spec 31609 5 5693
spec 31645 1 5693
= 236 6276
imp 31650 89
all 31651
imp 31652 89
+ 6281 0
= 132 31654
imp 31655 89
all 31656
imp 31657 89
imp 31658 89
imp 31653 31659
imp 31660 89
= 236 993
imp 31662 89
all 31663
imp 31664 89
= 236 1067
imp 31666 89
all 31667
imp 31668 89
s 22062
= 7 31670
imp 31671 89
all 31672
imp 31673 89
* 1 31670
+ 31675 5
= 384 31676
imp 31677 89
all 31678
imp 31679 89
imp 31680 89
imp 31674 31681
imp 31682 89
imp 31683 6271
imp 31669 31684
spec 31507 0 5693
spec 31685 0 31686
spec 240 532 5693
mp 31665 31687 31688
mp 31661 31689 5693
mp 2533 5693 31690
= 17 799
imp 31692 89
= 2596 14537
imp 31694 89
all 31695
imp 31696 89
+ 14542 18
= 539 31698
imp 31699 89
all 31700
imp 31701 89
imp 31702 89
imp 31697 31703
imp 31704 89
= 2213 1717
imp 31706 89
all 31707
imp 31708 89
* 860 384
s 31710
= 7 31711
imp 31712 89
all 31713
imp 31714 89
* 1 31711
+ 31716 5
= 532 31717
imp 31718 89
all 31719
imp 31720 89
imp 31721 89
imp 31715 31722
imp 31723 89
imp 14632 31724
imp 31709 31725
imp 1824 809
all 31727
spec 31728 173 5693
spec 31726 8 31729
= 2213 6
imp 31731 89
all 31732
imp 31733 89
imp 17366 31734
spec 180 173 5693
spec 31735 799 31736
mp 21445 31737 5693
mp 5373 31730 31738
= 582 1305
imp 31740 89
all 31741
imp 31742 89
= 495 1389
imp 31744 2823
imp 31745 89
imp 31746 89
all 31747
imp 31748 89
imp 31749 89
all 31750
imp 31751 89
s 140
+ 31753 1
= 31754 14619
imp 31755 89
all 31756
imp 31757 89
+ 14624 140
= 710 31759
imp 31760 89
all 31761
imp 31762 89
imp 31763 89
imp 31758 31764
imp 31765 89
imp 31752 31766
imp 14617 31767
imp 31743 31768
= 1174 1426
imp 31770 89
all 31771
imp 31772 89
= 21472 1418
imp 31774 21521
imp 31775 89
imp 31776 89
all 31777
imp 31778 89
imp 31779 89
all 31780
imp 31781 89
= 2596 14674
imp 31783 89
all 31784
imp 31785 89
+ 14679 18
= 799 31787
imp 31788 89
all 31789
imp 31790 89
imp 31791 89
imp 31786 31792
imp 31793 89
imp 31782 31794
imp 14672 31795
imp 31773 31796
all 31797
= 2596 14725
imp 31799 89
all 31800
imp 31801 89
+ 14730 18
= 1166 31803
imp 31804 89
all 31805
imp 31806 89
imp 31807 89
imp 31802 31808
imp 31809 89
imp 22275 31810
imp 14723 31811
imp 21878 31812
all 31813
all 31814
spec 31815 17 5693
spec 31798 5 31816
spec 31769 1 31817
mp 21445 31818 5693
all 31728
* 173 799
s 31821
= 7 31822
imp 31823 89
all 31824
imp 31825 89
* 1 31822
+ 31827 5
= 1166 31828
imp 31829 89
all 31830
imp 31831 89
imp 31832 89
imp 31826 31833
imp 31834 89
imp 31835 719
imp 1894 31836
all 31837
all 31838
= 582 1717
imp 31840 89
all 31841
imp 31842 89
* 581 384
s 31844
= 7 31845
imp 31846 89
all 31847
imp 31848 89
* 1 31845
+ 31850 5
= 532 31851
imp 31852 89
all 31853
imp 31854 89
imp 31855 89
imp 31849 31856
imp 31857 89
= 7 14604
imp 31859 89
all 31860
imp 31861 89
+ 14609 5
= 710 31863
imp 31864 89
all 31865
imp 31866 89
imp 31867 89
imp 31862 31868
imp 31869 89
imp 31858 31870
imp 31843 31871
imp 31839 31872
* 173 1166
s 31874
= 7 31875
imp 31876 89
all 31877
imp 31878 89
* 1 31875
+ 31880 5
= 1305 31881
imp 31882 89
all 31883
imp 31884 89
imp 31885 89
imp 31879 31886
imp 31887 89
imp 31888 808
imp 4201 31889
all 31890
all 31891
imp 548 808
imp 1824 31893
imp 31892 31894
all 31895
* 173 1305
s 31897
= 7 31898
imp 31899 89
all 31900
imp 31901 89
* 1 31898
+ 31903 5
= 1426 31904
imp 31905 89
all 31906
imp 31907 89
imp 31908 89
imp 31902 31909
imp 31910 89
imp 31911 31835
imp 531 31912
all 31913
all 31914
imp 719 31835
imp 816 31916
imp 31915 31917
all 31918
all 31919
* 173 1426
s 31921
= 7 31922
imp 31923 89
all 31924
imp 31925 89
* 1 31922
+ 31927 5
= 1389 31928
imp 31929 89
all 31930
imp 31931 89
imp 31932 89
imp 31926 31933
imp 31934 89
= 1305 541
imp 31936 89
all 31937
imp 31938 89
imp 31939 89
imp 538 31940
imp 31941 89
imp 31935 31942
imp 531 31943
all 31944
all 31945
= 799 663
imp 31947 89
all 31948
imp 31949 89
imp 31950 89
imp 661 31951
imp 31952 89
imp 31953 31888
imp 816 31954
imp 31946 31955
all 31956
all 31957
all 31958
* 173 1389
s 31960
= 7 31961
imp 31962 89
all 31963
imp 31964 89
* 1 31961
+ 31966 5
= 1418 31967
imp 31968 89
all 31969
imp 31970 89
imp 31971 89
imp 31965 31972
imp 31973 89
imp 31974 548
imp 531 31975
all 31976
all 31977
imp 823 31911
imp 816 31979
imp 31978 31980
all 31981
all 31982
all 31983
all 31984
= 1381 801
imp 31986 89
all 31987
imp 31988 89
imp 31989 89
imp 798 31990
imp 31991 89
imp 31992 548
imp 531 31993
all 31994
all 31995
= 1389 541
imp 31997 89
all 31998
imp 31999 89
imp 32000 89
imp 538 32001
imp 32002 89
imp 823 32003
imp 816 32004
imp 31996 32005
all 32006
all 32007
all 32008
all 32009
all 32010
spec 832 532 5693
spec 32011 384 32012
spec 31985 132 32013
spec 31959 117 32014
spec 31920 1313 32015
spec 31896 17 32016
spec 31873 5 32017
mp 31820 32018 5693
mp 21823 32019 5693
mp 489 32020 5693
mp 14535 31819 32021
mp 21454 32022 5693
mp 31705 31739 32023
intro 32024
imp 19369 17366
imp 655 32026
spec 215 17 5693
spec 32027 799 32028
spec 22644 799 22645
mp 21823 32030 5693
mp 27599 32029 32031
mp 31693 32032 5693
mp 21445 32025 32033
mp 2608 5693 32034
intro 32035
s 2287
+ 32037 1
s 6
* 32039 384
s 32040
= 32038 32041
imp 32042 89
all 32043
imp 32044 89
* 1 32041
+ 32046 2287
= 532 32047
imp 32048 89
all 32049
imp 32050 89
imp 32051 89
imp 32045 32052
imp 32053 89
subst 4547 17 799 5693 6497
s 19101
+ 32056 1
* 1898 384
s 32058
= 32057 32059
imp 32060 89
all 32061
imp 32062 89
* 1 32059
+ 32064 19101
= 532 32065
imp 32066 89
all 32067
imp 32068 89
imp 32069 89
imp 32063 32070
imp 32071 89
* 1752 132
s 32073
= 174 32074
imp 32075 89
all 32076
imp 32077 89
* 1 32074
+ 32079 17
= 384 32080
imp 32081 89
all 32082
imp 32083 89
imp 32084 89
imp 32078 32085
imp 32086 89
= 6526 32074
imp 32088 89
all 32089
imp 32090 89
+ 32079 799
= 384 32092
imp 32093 89
all 32094
imp 32095 89
imp 32096 89
imp 32091 32097
imp 32098 89
* 1717 384
s 32100
= 7589 32101
imp 32102 89
all 32103
imp 32104 89
* 1 32101
+ 32106 1166
= 532 32107
imp 32108 89
all 32109
imp 32110 89
imp 32111 89
imp 32105 32112
imp 32113 89
= 7 32101
imp 32115 89
all 32116
imp 32117 89
+ 32106 5
= 532 32119
imp 32120 89
all 32121
imp 32122 89
imp 32123 89
imp 32118 32124
imp 32125 89
= 799 1
imp 32126 32127
imp 32114 32128
* 1427 532
s 32130
= 174 32131
imp 32132 89
all 32133
imp 32134 89
* 1 32131
+ 32136 17
= 539 32137
imp 32138 89
all 32139
imp 32140 89
imp 32141 89
imp 32135 32142
imp 32143 89
= 7 32131
imp 32145 89
all 32146
imp 32147 89
+ 32136 5
= 539 32149
imp 32150 89
all 32151
imp 32152 89
imp 32153 89
imp 32148 32154
imp 32155 89
imp 32156 109
imp 32144 32157
all 32158
* 303 539
s 32160
= 174 32161
imp 32162 89
all 32163
imp 32164 89
* 1 32161
+ 32166 17
= 710 32167
imp 32168 89
all 32169
imp 32170 89
imp 32171 89
imp 32165 32172
imp 32173 89
= 7 32161
imp 32175 89
all 32176
imp 32177 89
+ 32166 5
= 710 32179
imp 32180 89
all 32181
imp 32182 89
imp 32183 89
imp 32178 32184
imp 32185 89
imp 32186 109
imp 32174 32187
all 32188
all 32189
= 799 482
imp 32191 89
all 32192
imp 32193 89
imp 32194 89
imp 480 32195
imp 32196 89
= 799 637
imp 32198 89
all 32199
imp 32200 89
imp 32201 89
imp 636 32202
imp 32203 89
imp 32204 109
imp 32197 32205
all 32206
all 32207
all 32208
spec 650 132 5693
spec 32209 117 32210
spec 32190 799 32211
spec 32159 710 32212
spec 32129 5 32213
* 1752 532
s 32215
= 6526 32216
imp 32217 89
all 32218
imp 32219 89
* 1 32216
+ 32221 799
= 539 32222
imp 32223 89
all 32224
imp 32225 89
imp 32226 89
imp 32220 32227
imp 32228 89
* 1717 539
s 32230
= 7 32231
imp 32232 89
all 32233
imp 32234 89
* 1 32231
+ 32236 5
= 710 32237
imp 32238 89
all 32239
imp 32240 89
imp 32241 89
imp 32235 32242
imp 32243 89
imp 32244 32126
imp 7908 32245
spec 31728 799 5693
spec 32246 710 32247
mp 7593 32248 7631
mp 32229 32249 5693
mp 32099 32214 32250
s 20353
= 685 32252
imp 32253 89
all 32254
imp 32255 89
* 1 32252
+ 32257 117
= 532 32258
imp 32259 89
all 32260
imp 32261 89
imp 32262 89
imp 32256 32263
imp 32264 89
subst 32265 17 799 5693 5693
mp 32087 32251 32266
s 22446
+ 32268 1
= 32269 32059
imp 32270 89
all 32271
imp 32272 89
+ 32064 22446
= 532 32274
imp 32275 89
all 32276
imp 32277 89
imp 32278 89
imp 32273 32279
imp 32280 89
+ 1305 5
= 32282 1426
+ 7226 384
= 236 32284
imp 32285 89
all 32286
imp 32287 89
+ 4197 132
= 236 32289
imp 32288 32290
+ 32284 1
= 32292 51
imp 32293 89
all 32294
imp 32295 89
imp 32296 196
imp 32297 89
imp 32291 32298
imp 32299 89
imp 32300 2433
imp 32301 89
imp 32302 89
all 32303
imp 32304 89
imp 32305 2440
imp 32306 89
imp 32307 89
imp 2356 32308
imp 32309 89
imp 32310 89
all 32311
imp 32312 89
imp 32313 89
all 32314
imp 32315 89
imp 8352 2496
imp 8352 89
imp 32318 2499
imp 32319 89
imp 32317 32320
imp 32321 89
imp 32322 89
imp 32316 32323
imp 32324 89
imp 32325 89
imp 32283 32326
imp 32327 89
imp 32328 89
all 32329
imp 32330 89
imp 32331 89
all 32332
imp 32333 89
imp 8352 32127
imp 32318 29810
imp 32336 89
imp 32335 32337
imp 32338 89
imp 32339 89
imp 32316 32340
imp 32341 89
imp 32342 89
imp 32283 32343
imp 32344 89
imp 32345 89
all 32346
imp 32347 89
imp 32348 89
all 32349
imp 32350 89
+ 1426 5
= 32352 1389
+ 7358 384
= 236 32354
imp 32355 89
all 32356
imp 32357 89
+ 7226 132
= 236 32359
imp 32358 32360
+ 32354 1
= 32362 51
imp 32363 89
all 32364
imp 32365 89
imp 32366 196
imp 32367 89
imp 32361 32368
imp 32369 89
imp 32370 2433
imp 32371 89
imp 32372 89
all 32373
imp 32374 89
imp 32375 2440
imp 32376 89
imp 32377 89
imp 2356 32378
imp 32379 89
imp 32380 89
all 32381
imp 32382 89
imp 32383 89
all 32384
imp 32385 89
= 1166 1
imp 8788 32387
imp 8788 89
imp 32389 30485
imp 32390 89
imp 32388 32391
imp 32392 89
imp 32393 89
imp 32386 32394
imp 32395 89
imp 32396 89
imp 32353 32397
imp 32398 89
imp 32399 89
all 32400
imp 32401 89
imp 32402 89
all 32403
imp 32404 89
imp 8788 2496
imp 32389 2499
imp 32407 89
imp 32406 32408
imp 32409 89
imp 32410 89
imp 32386 32411
imp 32412 89
imp 32413 89
imp 32353 32414
imp 32415 89
imp 32416 89
all 32417
imp 32418 89
imp 32419 89
all 32420
imp 32421 89
= 710 1
imp 32422 32423
imp 32405 32424
+ 1389 5
= 32426 1418
+ 7655 384
= 236 32428
imp 32429 89
all 32430
imp 32431 89
+ 7358 132
= 236 32433
imp 32432 32434
+ 32428 1
= 32436 51
imp 32437 89
all 32438
imp 32439 89
imp 32440 196
imp 32441 89
imp 32435 32442
imp 32443 89
imp 32444 2433
imp 32445 89
imp 32446 89
all 32447
imp 32448 89
imp 32449 2440
imp 32450 89
imp 32451 89
imp 2356 32452
imp 32453 89
imp 32454 89
all 32455
imp 32456 89
imp 32457 89
all 32458
imp 32459 89
= 1418 2491
imp 32461 89
all 32462
imp 32463 89
imp 32464 89
imp 32465 3465
imp 32465 89
imp 32467 3467
imp 32468 89
imp 32466 32469
imp 32470 89
imp 32471 89
imp 32460 32472
imp 32473 89
imp 32474 89
imp 32427 32475
imp 32476 89
imp 32477 89
all 32478
imp 32479 89
imp 32480 89
all 32481
imp 32482 89
imp 32465 2496
imp 32467 2499
imp 32485 89
imp 32484 32486
imp 32487 89
imp 32488 89
imp 32460 32489
imp 32490 89
imp 32491 89
imp 32427 32492
imp 32493 89
imp 32494 89
all 32495
imp 32496 89
imp 32497 89
all 32498
imp 32499 89
imp 32500 109
imp 32483 32501
all 32502
imp 22267 3634
imp 32504 89
imp 32505 89
all 32506
imp 32507 89
imp 32508 89
all 32509
imp 32510 89
imp 22275 109
imp 32511 32512
all 32513
all 32514
spec 3655 1166 5693
spec 32515 799 32516
spec 32503 539 32517
spec 32425 1 32518
mp 32351 32519 5693
= 18 1389
+ 849 384
= 236 32522
imp 32523 89
all 32524
imp 32525 89
+ 583 132
= 236 32527
imp 32526 32528
+ 32522 1
= 32530 51
imp 32531 89
all 32532
imp 32533 89
imp 32534 196
imp 32535 89
imp 32529 32536
imp 32537 89
imp 32538 2433
imp 32539 89
imp 32540 89
all 32541
imp 32542 89
imp 32543 2440
imp 32544 89
imp 32545 89
imp 2356 32546
imp 32547 89
imp 32548 89
all 32549
imp 32550 89
imp 32551 89
all 32552
imp 32553 89
imp 5630 3465
imp 5630 89
imp 32556 3467
imp 32557 89
imp 32555 32558
imp 32559 89
imp 32560 89
imp 32554 32561
imp 32562 89
imp 32563 89
imp 32521 32564
imp 32565 89
imp 32566 89
all 32567
imp 32568 89
imp 32569 89
all 32570
imp 32571 89
subst 32572 17 799 5693 5693
mp 32334 32520 32573
subst 32281 539 1 32574 5693
subst 32072 710 5 32267 32575
subst 32054 799 17 32055 32576
mp 2608 5693 32577
intro 32578
mp 31693 32036 32579
intro 32580
dne 32581
intro 32582
intro 32583
intro 32584
gen 32585
gen 32586
gen 32587
mp 31355 5693 32588
mp 31479 32589 5693
intro 32590
mp 31482 31691 32591
intro 32592
mp 31485 31649 32593
intro 32594
mp 31647 31648 32595
intro 32596
intro 32597
mp 31508 5693 5693
intro 32599
intro 32600
mp 31510 5693 32601
intro 32602
dne 32603
mp 31508 32598 32604
intro 32605
mp 31479 5693 5693
intro 32607
intro 32608
mp 31510 5693 32609
intro 32610
dne 32611
mp 31479 32606 32612
intro 32613
mp 31511 32614 5693
mp 31611 5693 32615
intro 32616
gen 32617
mp 31513 5693 32618
intro 32619
dne 32620
mp 31583 5693 32621
intro 32622
gen 32623
mp 31516 31555 32624
intro 32625
dne 32626
intro 32627
mp 1666 5693 5693
intro 32629
intro 32630
mp 3671 5693 32631
intro 32632
dne 32633
mp 1666 32628 32634
intro 32635
mp 3670 5693 5693
intro 32637
intro 32638
mp 3671 5693 32639
intro 32640
dne 32641
mp 3670 32636 32642
intro 32643
mp 3672 5693 5693
intro 32645
intro 32646
mp 3674 5693 32647
intro 32648
dne 32649
mp 3672 32644 32650
intro 32651
mp 3674 5693 6358
intro 32653
dne 32654
mp 2533 32652 32655
intro 32656
mp 3675 32657 5693
mp 31491 5693 32658
intro 32659
gen 32660
mp 3677 5693 32661
intro 32662
dne 32663
mp 31467 5693 32664
intro 32665
gen 32666
mp 3680 5693 32667
intro 32668
dne 32669
intro 32670
intro 32671
gen 32672
gen 32673
gen 32674
gen 32675
mp 3702 31443 32676
intro 32677
imp 21473 22669
imp 32679 89
imp 32680 89
all 32681
imp 32682 89
imp 32683 89
all 32684
subst 6213 132 0 22711 6215
subst 6272 0 132 32686 22689
mp 13964 5693 32687
intro 32688
subst 6213 132 1 23470 6215
imp 22850 2440
imp 32691 89
imp 32692 89
imp 1364 32693
imp 32694 89
imp 32695 89
all 32696
imp 32697 89
imp 32698 89
all 32699
imp 32700 89
imp 23126 24861
imp 32702 89
imp 32703 89
imp 2060 32704
imp 32705 89
imp 32706 89
all 32707
imp 32708 89
imp 32709 89
all 32710
imp 32711 89
imp 23137 3465
imp 32712 32713
imp 23292 3235
imp 32715 89
imp 32716 89
imp 1779 32717
imp 32718 89
imp 32719 89
all 32720
imp 32721 89
imp 32722 89
all 32723
imp 32724 89
imp 23303 109
imp 32725 32726
all 32727
imp 23361 3235
imp 32729 89
imp 32730 89
imp 1235 32731
imp 32732 89
imp 32733 89
all 32734
imp 32735 89
imp 32736 89
all 32737
imp 32738 89
imp 23372 109
imp 32739 32740
all 32741
all 32742
spec 3462 849 5693
spec 32743 117 32744
spec 32728 17 32745
spec 32714 1 32746
mp 22861 32747 5693
= 2011 21472
spec 20395 532 20400
= 22730 1
subst 23432 21472 539 5693 23434
subst 32751 539 21472 32752 5693
mp 32749 32750 32753
subst 6220 117 5 32754 6378
subst 23413 5 117 32755 5693
mp 32701 32748 32756
subst 3465 1 132 32690 32757
subst 6272 17 132 32758 22721
mp 13964 5693 32759
intro 32760
mp 21513 32689 32761
intro 32762
dne 32763
intro 32764
mp 22665 32765 23483
intro 32766
mp 21506 32767 23491
intro 32768
mp 32679 5693 23496
intro 32770
dne 32771
mp 22668 32769 32772
intro 32773
mp 21473 5693 5693
intro 32775
intro 32776
mp 32679 5693 32777
intro 32778
dne 32779
mp 21473 32774 32780
intro 32781
mp 32680 32782 5693
mp 13964 5693 32783
intro 32784
gen 32785
mp 32682 5693 32786
intro 32787
dne 32788
mp 13963 5693 32789
intro 32790
gen 32791
mp 32685 5693 32792
intro 32793
dne 32794
intro 32795
mp 3630 32796 23529
intro 32797
mp 2572 32798 23537
intro 32799
mp 3633 32800 23545
intro 32801
mp 3464 32802 23553
intro 32803
mp 3636 32804 5693
mp 13806 5693 32805
intro 32806
gen 32807
mp 3638 5693 32808
intro 32809
dne 32810
mp 37 5693 32811
intro 32812
gen 32813
mp 3641 5693 32814
intro 32815
dne 32816
intro 32817
intro 32818
gen 32819
gen 32820
gen 32821
gen 32822
mp 3656 32678 32823
intro 32824
= 0 2526
imp 32826 89
all 32827
imp 32828 89
imp 32829 89
imp 2525 32830
imp 32831 89
= 0 482
imp 32833 89
all 32834
imp 32835 89
imp 32836 89
imp 480 32837
imp 32838 89
= 2538 532
imp 32840 2763
imp 32841 89
imp 32842 89
all 32843
imp 32844 89
imp 32845 89
all 32846
imp 32847 89
= 0 2601
imp 32849 89
all 32850
imp 32851 89
imp 32852 89
imp 2600 32853
imp 32854 89
imp 32848 32855
imp 32839 32856
imp 3418 32857
all 32858
all 32859
all 32860
imp 32832 89
imp 32861 32862
imp 32863 89
imp 32864 89
imp 32832 32865
imp 32866 89
imp 32867 89
all 32868
imp 32869 89
spec 3622 0 5693
* 51 0
s 32872
= 236 32873
imp 32874 89
all 32875
imp 32876 89
* 1 32873
+ 32878 0
= 0 32879
imp 32880 89
all 32881
imp 32882 89
imp 32883 89
imp 32877 32884
imp 32885 89
s 21356
= 174 32887
imp 32888 89
all 32889
imp 32890 89
* 1 32887
+ 32892 17
= 0 32893
imp 32894 89
all 32895
imp 32896 89
imp 32897 89
imp 32891 32898
imp 32899 89
* 910 0
s 32901
= 2596 32902
imp 32903 89
all 32904
imp 32905 89
* 1 32902
+ 32907 18
= 0 32908
imp 32909 89
all 32910
imp 32911 89
imp 32912 89
imp 32906 32913
imp 32914 89
imp 3650 32915
imp 32900 32916
imp 3418 32917
all 32918
all 32919
all 32920
imp 32886 89
imp 32921 32922
imp 32923 89
imp 32924 89
imp 32886 32925
imp 32926 89
spec 32868 0 5693
= 6563 32873
spec 32875 0 5693
= 6563 1
= 1 32873
= 32873 198
mul0 51
law 32934
refl 32873
law 32936
subst 32933 32872 0 32935 32937
subst 32932 32873 51 32938 32937
subst 32931 51 32873 32939 6565
mp 32929 32930 32940
intro 32941
mp 32877 5693 32942
* 0 32873
+ 32944 0
= 0 32945
spec 32881 0 5693
= 1 32945
= 32945 1
= 32945 8980
= 32944 1
* 0 51
spec 49 51 5693
= 32944 48
refl 32944
law 32955
subst 32954 32873 51 32938 32956
subst 32951 32952 0 32953 32957
refl 32945
law 32959
subst 32950 32944 0 32958 32960
subst 32949 6484 0 6489 32961
subst 32948 32945 0 32962 32960
mp 32946 32947 32963
intro 32964
mp 32883 32943 32965
intro 32966
mp 32886 5693 32967
= 685 117
imp 32969 89
all 32970
imp 32971 89
spec 186 17 5693
imp 102 17366
imp 2922 32974
= 1174 17
imp 32976 89
all 32977
imp 32978 89
imp 113 20459
imp 32979 32980
all 32981
spec 130 173 5693
spec 32982 0 32983
spec 32975 17 32984
mp 3418 32985 5693
mp 17378 32986 17382
mp 32972 32973 32987
intro 32988
dne 32989
intro 32990
intro 32991
intro 32992
gen 32993
gen 32994
gen 32995
mp 32921 5693 32996
mp 32886 32997 32967
intro 32998
mp 32924 32968 32999
intro 33000
mp 32927 32928 33001
intro 33002
mp 32870 32871 33003
intro 33004
gen 33005
mp 3625 32825 33006
intro 33007
imp 2625 89
all 33009
imp 33010 89
imp 20576 33011
imp 3597 33012
all 33013
imp 31223 2586
imp 33015 89
imp 33016 89
all 33017
imp 33018 89
imp 33019 89
all 33020
imp 33021 89
imp 33022 2608
imp 489 33023
imp 3418 33024
all 33025
all 33026
all 33027
imp 33028 1600
imp 33029 89
imp 33030 89
imp 2533 33031
imp 33032 89
imp 33033 89
all 33034
imp 33035 89
imp 33036 89
all 33037
imp 33038 89
imp 33039 89
all 33040
imp 33041 89
imp 21266 33042
ind 3597
spec 33040 0 5693
spec 3445 1 5693
mp 3445 33045 33046
intro 33047
intro 33048
mp 33043 33044 33049
imp 3535 5188
imp 33051 89
imp 33052 89
imp 2533 33053
imp 33054 89
imp 33055 89
all 33056
imp 33057 89
imp 33058 89
all 33059
imp 33060 89
imp 33061 89
all 33062
imp 33063 89
imp 3491 89
all 33065
imp 31285 2507
imp 33067 89
imp 33068 89
all 33069
imp 33070 89
imp 33071 89
all 33072
imp 33073 89
imp 33074 89
all 33075
imp 33076 89
imp 383 33077
spec 2520 17 5693
spec 33078 5 33079
mp 395 33080 31307
imp 23809 89
all 33082
imp 33083 89
spec 33082 8 5693
imp 2644 5259
imp 33086 89
imp 33087 89
imp 2533 33088
imp 33089 89
imp 33090 89
all 33091
imp 33092 89
imp 33093 89
all 33094
imp 33095 89
imp 23798 31338
imp 33097 89
imp 33098 89
imp 2533 33099
imp 33100 89
imp 33101 89
all 33102
imp 33103 89
imp 33104 89
all 33105
imp 33106 89
imp 2711 33107
imp 33096 33108
imp 21823 23752
all 33110
all 33111
all 33112
imp 33113 31368
imp 33114 89
imp 33115 89
imp 2533 33116
imp 33117 89
imp 33118 89
all 33119
imp 33120 89
imp 33121 89
all 33122
imp 33123 89
imp 23784 33124
imp 23767 33125
all 33126
imp 3501 23819
all 33128
all 33129
all 33130
imp 33131 1667
imp 33132 89
imp 33133 89
imp 2533 33134
imp 33135 89
imp 33136 89
all 33137
imp 33138 89
imp 33139 89
all 33140
imp 33141 89
imp 3531 23819
all 33143
all 33144
all 33145
imp 33146 3553
imp 33147 89
imp 33148 89
imp 2533 33149
imp 33150 89
imp 33151 89
all 33152
imp 33153 89
imp 33154 89
all 33155
imp 33156 89
imp 33022 33157
imp 33142 33158
all 33159
all 33160
spec 3569 117 5693
spec 33161 17 33162
spec 33127 5 33163
spec 33109 1 33164
mp 3527 33165 5693
mp 3491 33166 5693
mp 3564 33085 33167
intro 33168
mp 33084 5693 33169
intro 33170
gen 33171
mp 33066 33081 33172
intro 33173
dne 33174
mp 33064 5693 33175
intro 33176
gen 33177
mp 3595 31268 33178
intro 33179
dne 33180
intro 33181
intro 33182
gen 33183
mp 33014 33050 33184
gen 33185
mp 3599 33008 33186
intro 33187
imp 23798 31456
imp 33189 89
imp 33190 89
imp 2533 33191
imp 33192 89
imp 33193 89
all 33194
imp 33195 89
imp 33196 89
all 33197
imp 33198 89
imp 33113 31480
imp 33200 89
imp 33201 89
imp 2533 33202
imp 33203 89
imp 33204 89
all 33205
imp 33206 89
imp 33207 89
all 33208
imp 33209 89
imp 6690 23819
all 33211
all 33212
all 33213
imp 33214 31572
imp 33215 89
imp 33216 89
imp 2533 33217
imp 33218 89
imp 33219 89
all 33220
imp 33221 89
imp 33222 89
all 33223
imp 33224 89
imp 6854 23889
all 33226
all 33227
all 33228
imp 33229 31600
imp 33230 89
imp 33231 89
imp 2533 33232
imp 33233 89
imp 33234 89
all 33235
imp 33236 89
imp 33237 89
all 33238
imp 33239 89
imp 23817 31625
imp 6311 33241
imp 6690 33242
all 33243
all 33244
all 33245
imp 33246 31639
imp 33247 89
imp 33248 89
imp 31618 33249
imp 33250 89
imp 33251 89
all 33252
imp 33253 89
spec 33238 5 5693
spec 33252 1 5693
imp 31744 2703
imp 33257 89
imp 33258 89
all 33259
imp 33260 89
imp 33261 89
all 33262
imp 33263 89
imp 33264 31766
imp 14617 33265
imp 31743 33266
imp 31774 23776
imp 33268 89
imp 33269 89
all 33270
imp 33271 89
imp 33272 89
all 33273
imp 33274 89
imp 33275 31794
imp 14672 33276
imp 31773 33277
all 33278
imp 24148 31810
imp 14723 33280
imp 21878 33281
all 33282
all 33283
spec 33284 17 5693
spec 33279 5 33285
spec 33267 1 33286
mp 21445 33287 5693
mp 14535 33288 32021
mp 23750 33289 5693
mp 31705 31739 33290
intro 33291
mp 21445 33292 32033
mp 2608 5693 33293
intro 33294
imp 8351 2496
imp 8352 2499
imp 33297 89
imp 33296 33298
imp 33299 89
imp 33300 89
imp 32316 33301
imp 33302 89
imp 33303 89
imp 32283 33304
imp 33305 89
imp 33306 89
all 33307
imp 33308 89
imp 33309 89
all 33310
imp 33311 89
imp 8351 32127
imp 8352 29810
imp 33314 89
imp 33313 33315
imp 33316 89
imp 33317 89
imp 32316 33318
imp 33319 89
imp 33320 89
imp 32283 33321
imp 33322 89
imp 33323 89
all 33324
imp 33325 89
imp 33326 89
all 33327
imp 33328 89
imp 8787 32387
imp 8788 30485
imp 33331 89
imp 33330 33332
imp 33333 89
imp 33334 89
imp 32386 33335
imp 33336 89
imp 33337 89
imp 32353 33338
imp 33339 89
imp 33340 89
all 33341
imp 33342 89
imp 33343 89
all 33344
imp 33345 89
imp 8787 2496
imp 8788 2499
imp 33348 89
imp 33347 33349
imp 33350 89
imp 33351 89
imp 32386 33352
imp 33353 89
imp 33354 89
imp 32353 33355
imp 33356 89
imp 33357 89
all 33358
imp 33359 89
imp 33360 89
all 33361
imp 33362 89
imp 33363 32423
imp 33346 33364
imp 32464 3465
imp 32465 3467
imp 33367 89
imp 33366 33368
imp 33369 89
imp 33370 89
imp 32460 33371
imp 33372 89
imp 33373 89
imp 32427 33374
imp 33375 89
imp 33376 89
all 33377
imp 33378 89
imp 33379 89
all 33380
imp 33381 89
imp 32464 2496
imp 32465 2499
imp 33384 89
imp 33383 33385
imp 33386 89
imp 33387 89
imp 32460 33388
imp 33389 89
imp 33390 89
imp 32427 33391
imp 33392 89
imp 33393 89
all 33394
imp 33395 89
imp 33396 89
all 33397
imp 33398 89
imp 33399 109
imp 33382 33400
all 33401
imp 22267 3475
imp 33403 89
imp 33404 89
all 33405
imp 33406 89
imp 33407 89
all 33408
imp 33409 89
imp 24148 109
imp 33410 33411
all 33412
all 33413
spec 3496 1166 5693
spec 33414 799 33415
spec 33402 539 33416
spec 33365 1 33417
mp 33329 33418 5693
imp 5629 3465
imp 5630 3467
imp 33421 89
imp 33420 33422
imp 33423 89
imp 33424 89
imp 32554 33425
imp 33426 89
imp 33427 89
imp 32521 33428
imp 33429 89
imp 33430 89
all 33431
imp 33432 89
imp 33433 89
all 33434
imp 33435 89
subst 33436 17 799 5693 5693
mp 33312 33419 33437
subst 32281 539 1 33438 5693
subst 32072 710 5 32267 33439
subst 32054 799 17 32055 33440
mp 2608 5693 33441
intro 33442
mp 31693 33295 33443
intro 33444
dne 33445
intro 33446
intro 33447
intro 33448
gen 33449
gen 33450
gen 33451
mp 33113 5693 33452
mp 31479 33453 5693
intro 33454
mp 33201 31691 33455
intro 33456
mp 33204 33256 33457
intro 33458
mp 33254 33255 33459
intro 33460
intro 33461
mp 31508 33462 32604
intro 33463
mp 31479 33464 32612
intro 33465
mp 31511 33466 5693
mp 33240 5693 33467
intro 33468
gen 33469
mp 31513 5693 33470
intro 33471
dne 33472
mp 33225 5693 33473
intro 33474
gen 33475
mp 31516 31555 33476
intro 33477
dne 33478
intro 33479
mp 3517 5693 32631
intro 33481
dne 33482
mp 1666 33480 33483
intro 33484
mp 3516 5693 5693
intro 33486
intro 33487
mp 3517 5693 33488
intro 33489
dne 33490
mp 3516 33485 33491
intro 33492
mp 3518 5693 5693
intro 33494
intro 33495
mp 3520 5693 33496
intro 33497
dne 33498
mp 3518 33493 33499
intro 33500
mp 3520 5693 6358
intro 33502
dne 33503
mp 2533 33501 33504
intro 33505
mp 3521 33506 5693
mp 33210 5693 33507
intro 33508
gen 33509
mp 3523 5693 33510
intro 33511
dne 33512
mp 33199 5693 33513
intro 33514
gen 33515
mp 3526 5693 33516
intro 33517
dne 33518
intro 33519
intro 33520
gen 33521
gen 33522
gen 33523
gen 33524
mp 3570 33188 33525
intro 33526
imp 21473 24422
imp 33528 89
imp 33529 89
all 33530
imp 33531 89
imp 33532 89
all 33533
subst 6213 132 0 24449 6215
subst 6272 0 132 33535 24440
mp 13964 5693 33536
intro 33537
subst 6213 132 1 24470 6215
subst 3465 1 132 33539 32757
subst 6272 17 132 33540 24459
mp 13964 5693 33541
intro 33542
mp 21511 33538 33543
intro 33544
dne 33545
intro 33546
mp 24418 33547 24483
intro 33548
mp 21506 33549 24488
intro 33550
mp 33528 5693 24493
intro 33552
dne 33553
mp 24421 33551 33554
intro 33555
mp 33528 5693 32777
intro 33557
dne 33558
mp 21473 33556 33559
intro 33560
mp 33529 33561 5693
mp 13964 5693 33562
intro 33563
gen 33564
mp 33531 5693 33565
intro 33566
dne 33567
mp 13963 5693 33568
intro 33569
gen 33570
mp 33534 5693 33571
intro 33572
dne 33573
intro 33574
mp 3471 33575 24523
intro 33576
mp 2572 33577 24528
intro 33578
mp 3474 33579 24536
intro 33580
mp 3464 33581 24541
intro 33582
mp 3477 33583 5693
mp 13806 5693 33584
intro 33585
gen 33586
mp 3479 5693 33587
intro 33588
dne 33589
mp 37 5693 33590
intro 33591
gen 33592
mp 3482 5693 33593
intro 33594
dne 33595
intro 33596
intro 33597
gen 33598
gen 33599
gen 33600
gen 33601
mp 3497 33527 33602
intro 33603
imp 3233 89
all 33605
imp 25493 2322
imp 33607 89
imp 33608 89
all 33609
imp 33610 89
imp 33611 89
all 33612
imp 33613 89
spec 2331 132 5693
spec 33614 117 33615
imp 25655 24861
imp 33617 89
imp 33618 89
imp 1779 33619
imp 33620 89
imp 33621 89
all 33622
imp 33623 89
imp 33624 89
all 33625
imp 33626 89
= 117 70
imp 3161 33628
imp 1201 33629
imp 33627 33630
= 236 25161
imp 33632 89
all 33633
imp 33634 89
imp 33635 25637
+ 25161 1
= 33637 51
imp 33638 89
all 33639
imp 33640 89
imp 33641 196
imp 33642 89
imp 33636 33643
imp 33644 89
= 7 1166
imp 33646 89
all 33647
imp 33648 89
imp 33649 1702
= 26878 132
imp 26937 1785
imp 33652 89
imp 33653 89
imp 1528 33654
imp 33655 89
imp 33656 89
imp 33651 33657
imp 33658 89
imp 33659 89
all 33660
imp 33661 89
imp 33662 89
all 33663
imp 33664 89
imp 33665 89
all 33666
imp 33667 89
imp 33668 89
all 33669
imp 33670 89
imp 14774 33671
imp 33672 89
imp 33650 33673
imp 33674 89
imp 33675 89
imp 33645 33676
imp 33677 89
imp 33678 89
all 33679
imp 33680 89
imp 33681 26842
imp 33682 89
imp 33683 89
imp 2408 33684
imp 33685 89
imp 33686 89
all 33687
imp 33688 89
imp 33689 89
all 33690
imp 33691 89
imp 25584 2873
imp 2060 33693
imp 33692 33694
all 33695
= 236 25770
imp 33697 89
all 33698
imp 33699 89
imp 33700 33632
+ 25770 1
= 33702 51
imp 33703 89
all 33704
imp 33705 89
imp 33706 196
imp 33707 89
imp 33701 33708
imp 33709 89
= 7 1305
imp 33711 89
all 33712
imp 33713 89
imp 33714 1702
= 26988 132
imp 27047 1785
imp 33717 89
imp 33718 89
imp 1528 33719
imp 33720 89
imp 33721 89
imp 33716 33722
imp 33723 89
imp 33724 89
all 33725
imp 33726 89
imp 33727 89
all 33728
imp 33729 89
imp 33730 89
all 33731
imp 33732 89
imp 33733 89
all 33734
imp 33735 89
imp 14821 33736
imp 33737 89
imp 33715 33738
imp 33739 89
imp 33740 89
imp 33710 33741
imp 33742 89
imp 33743 89
all 33744
imp 33745 89
imp 33746 2874
imp 33747 89
imp 33748 89
imp 1454 33749
imp 33750 89
imp 33751 89
all 33752
imp 33753 89
imp 33754 89
all 33755
imp 33756 89
imp 25655 2439
imp 1779 33758
imp 33757 33759
all 33760
all 33761
+ 1389 539
= 236 33763
imp 33764 89
all 33765
imp 33766 89
+ 1426 532
= 236 33768
imp 33767 33769
+ 33763 1
= 33771 51
imp 33772 89
all 33773
imp 33774 89
imp 33775 196
imp 33776 89
imp 33770 33777
imp 33778 89
imp 33779 3156
imp 33780 89
imp 33781 89
all 33782
imp 33783 89
imp 33784 2874
imp 33785 89
imp 33786 89
imp 1364 33787
imp 33788 89
imp 33789 89
all 33790
imp 33791 89
imp 33792 89
all 33793
imp 33794 89
+ 1305 384
= 236 33796
imp 33797 89
all 33798
imp 33799 89
+ 1166 132
= 236 33801
imp 33800 33802
+ 33796 1
= 33804 51
imp 33805 89
all 33806
imp 33807 89
imp 33808 196
imp 33809 89
imp 33803 33810
imp 33811 89
imp 33812 2433
imp 33813 89
imp 33814 89
all 33815
imp 33816 89
imp 33817 2439
imp 2356 33818
imp 33795 33819
all 33820
all 33821
all 33822
spec 3179 384 5693
spec 33823 132 33824
spec 33762 17 33825
spec 33696 5 33826
spec 33631 1 33827
mp 25595 33828 5693
mp 1235 33829 5693
mp 3233 33830 5693
subst 4547 17 59 33831 6497
imp 25584 24861
imp 33833 89
imp 33834 89
imp 2060 33835
imp 33836 89
imp 33837 89
all 33838
imp 33839 89
imp 33840 89
all 33841
imp 33842 89
imp 25655 26842
imp 33844 89
imp 33845 89
imp 1779 33846
imp 33847 89
imp 33848 89
all 33849
imp 33850 89
imp 33851 89
all 33852
imp 33853 89
= 132 70
imp 3161 33855
imp 1201 33856
imp 33854 33857
imp 33681 26963
imp 33859 89
imp 33860 89
imp 2408 33861
imp 33862 89
imp 33863 89
all 33864
imp 33865 89
imp 33866 89
all 33867
imp 33868 89
imp 25584 24860
imp 2060 33870
imp 33869 33871
all 33872
spec 33762 117 33825
spec 33873 5 33874
spec 33858 1 33875
mp 33843 33876 5693
mp 1235 33877 5693
mp 3233 33878 5693
subst 6394 59 17 33832 33879
mp 13806 5693 33880
intro 33881
gen 33882
mp 33606 33616 33883
intro 33884
dne 33885
mp 37 5693 33886
intro 33887
gen 33888
mp 26593 26594 33889
intro 33890
dne 33891
intro 33892
intro 33893
gen 33894
gen 33895
gen 33896
gen 33897
mp 3463 33604 33898
intro 33899
imp 32840 2586
imp 33901 89
imp 33902 89
all 33903
imp 33904 89
imp 33905 89
all 33906
imp 33907 89
imp 33908 32855
imp 32839 33909
imp 3418 33910
all 33911
all 33912
all 33913
imp 33914 32862
imp 33915 89
imp 33916 89
imp 32832 33917
imp 33918 89
imp 33919 89
all 33920
imp 33921 89
spec 3443 0 5693
imp 3491 32915
imp 32900 33924
imp 3418 33925
all 33926
all 33927
all 33928
imp 33929 32922
imp 33930 89
imp 33931 89
imp 32886 33932
imp 33933 89
spec 33920 0 5693
mp 33929 5693 32996
mp 32886 33936 32967
intro 33937
mp 33931 32968 33938
intro 33939
mp 33934 33935 33940
intro 33941
mp 33922 33923 33942
intro 33943
gen 33944
mp 3446 33900 33945
intro 33946
= 5 51
spec 21383 51 21384
mp 1599 33949 5693
mp 753 33950 5693
intro 33951
mp 3399 5693 21391
intro 33953
dne 33954
mp 1599 33952 33955
intro 33956
mp 955 5693 5693
intro 33958
intro 33959
mp 3399 5693 33960
intro 33961
dne 33962
mp 955 33957 33963
intro 33964
mp 3400 5693 5693
intro 33966
intro 33967
mp 3402 5693 33968
intro 33969
dne 33970
mp 3400 33965 33971
intro 33972
mp 3402 5693 15237
intro 33974
dne 33975
mp 909 33973 33976
intro 33977
mp 3403 5693 5693
intro 33979
intro 33980
mp 3405 5693 33981
intro 33982
dne 33983
mp 3403 33978 33984
intro 33985
mp 3405 5693 15253
intro 33987
dne 33988
mp 753 33986 33989
intro 33990
mp 3406 33991 5693
mp 6449 5693 33992
intro 33993
gen 33994
mp 3408 5693 33995
intro 33996
dne 33997
mp 33948 5693 33998
intro 33999
gen 34000
mp 3411 5693 34001
intro 34002
dne 34003
intro 34004
gen 34005
mp 3414 33947 34006
intro 34007
imp 5630 33948
imp 32556 1702
imp 34010 89
imp 34009 34011
imp 34012 89
imp 2498 6449
imp 34014 2733
imp 34015 89
+ 993 0
= 236 34017
imp 34018 89
all 34019
imp 34020 89
+ 849 0
= 236 34022
imp 34021 34023
+ 34017 1
= 34025 51
imp 34026 89
all 34027
imp 34028 89
imp 34029 196
imp 34030 89
imp 34024 34031
imp 34032 89
imp 34033 3340
imp 34034 89
imp 34035 89
all 34036
imp 34037 89
imp 34038 2440
imp 34039 89
imp 34040 89
imp 1552 34041
imp 34042 89
imp 34043 89
all 34044
imp 34045 89
imp 34046 89
all 34047
imp 34048 89
+ 1067 0
= 236 34050
imp 34051 89
all 34052
imp 34053 89
imp 34054 34018
+ 34050 1
= 34056 51
imp 34057 89
all 34058
imp 34059 89
imp 34060 196
imp 34061 89
imp 34055 34062
imp 34063 89
imp 34064 3340
imp 34065 89
imp 34066 89
all 34067
imp 34068 89
imp 34069 2440
imp 34070 89
imp 34071 89
imp 1552 34072
imp 34073 89
imp 34074 89
all 34075
imp 34076 89
imp 34077 89
all 34078
imp 34079 89
imp 34080 1612
spec 3358 303 5693
spec 34081 1 34082
imp 2663 89
all 34084
imp 34085 89
= 236 1819
imp 34086 34087
+ 2662 1
= 34089 51
imp 34090 89
all 34091
imp 34092 89
imp 34093 196
imp 34094 89
imp 34088 34095
imp 34096 89
imp 34097 3067
imp 34098 89
imp 34099 89
all 34100
imp 34101 89
imp 34102 3235
imp 34103 89
imp 34104 89
imp 1678 34105
imp 34106 89
imp 34107 89
all 34108
imp 34109 89
imp 34110 89
all 34111
imp 34112 89
= 140 11835
= 42 8980
imp 34115 2499
= 6217 13
imp 34117 4535
all 34118
spec 46 5 5693
spec 34119 0 34120
spec 34116 117 34121
= 138 1
= 1 3303
refl 11835
law 34125
subst 34124 11835 117 12522 34126
subst 34123 117 11835 34127 5693
mp 34114 34122 34128
subst 34113 5 0 34129 5693
mp 34049 34083 34130
mp 2730 5693 5693
intro 34132
intro 34133
mp 2734 5693 34134
intro 34135
dne 34136
mp 2498 34137 5693
subst 3465 1 51 34131 34138
intro 34139
mp 34014 5693 34140
mp 2732 5693 5693
intro 34142
intro 34143
mp 2734 5693 34144
intro 34145
dne 34146
mp 2731 34147 5693
intro 34148
mp 2732 34141 34149
intro 34150
intro 34151
mp 2735 5693 5693
intro 34153
intro 34154
mp 2737 5693 34155
intro 34156
dne 34157
mp 2735 34152 34158
intro 34159
mp 2490 5693 5693
intro 34161
intro 34162
mp 2737 5693 34163
intro 34164
dne 34165
mp 2490 34160 34166
intro 34167
mp 2738 5693 5693
intro 34169
intro 34170
mp 3382 5693 34171
intro 34172
dne 34173
mp 2738 34168 34174
intro 34175
mp 3360 5693 5693
intro 34177
intro 34178
mp 3382 5693 34179
intro 34180
dne 34181
mp 3360 34176 34182
intro 34183
mp 3383 34184 5693
mp 34016 5693 34185
intro 34186
gen 34187
mp 3385 5693 34188
intro 34189
dne 34190
mp 34013 5693 34191
intro 34192
gen 34193
mp 3388 5693 34194
intro 34195
dne 34196
intro 34197
gen 34198
gen 34199
mp 3398 34008 34200
intro 34201
imp 5629 33948
imp 5630 1702
imp 34204 89
imp 34203 34205
imp 34206 89
imp 2495 6449
imp 34208 2501
imp 34209 89
mp 2497 5693 5693
intro 34211
intro 34212
mp 2502 5693 34213
intro 34214
dne 34215
mp 2495 34216 5693
subst 3465 1 51 34131 34217
intro 34218
mp 34208 5693 34219
mp 2500 5693 5693
intro 34221
intro 34222
mp 2502 5693 34223
intro 34224
dne 34225
mp 2498 34226 5693
intro 34227
mp 2500 34220 34228
intro 34229
intro 34230
mp 2503 5693 5693
intro 34232
intro 34233
mp 2505 5693 34234
intro 34235
dne 34236
mp 2503 34231 34237
intro 34238
mp 2505 5693 34163
intro 34240
dne 34241
mp 2490 34239 34242
intro 34243
mp 2506 5693 5693
intro 34245
intro 34246
mp 3361 5693 34247
intro 34248
dne 34249
mp 2506 34244 34250
intro 34251
mp 3361 5693 34179
intro 34253
dne 34254
mp 3360 34252 34255
intro 34256
mp 3362 34257 5693
mp 34210 5693 34258
intro 34259
gen 34260
mp 3364 5693 34261
intro 34262
dne 34263
mp 34207 5693 34264
intro 34265
gen 34266
mp 3367 5693 34267
intro 34268
dne 34269
intro 34270
gen 34271
gen 34272
mp 3381 34202 34273
intro 34274
imp 513 242
= 118 51
imp 34277 89
all 34278
imp 34279 89
imp 34280 196
imp 34281 89
imp 34276 34282
imp 34283 89
imp 34284 89
all 34285
= 25 132
imp 34287 89
all 34288
imp 34289 89
imp 34290 281
imp 19192 196
imp 34292 89
imp 34291 34293
imp 34294 89
imp 34295 89
all 34296
imp 34297 89
spec 1160 5 5693
spec 34298 51 34299
imp 3418 196
= 1503 532
imp 1340 2931
imp 34303 89
imp 34304 89
imp 34302 34305
imp 34306 89
imp 34307 89
all 34308
imp 34309 89
imp 34310 89
all 34311
imp 34312 89
imp 34313 89
all 34314
imp 34315 89
imp 34316 89
all 34317
imp 34318 89
imp 17378 34319
imp 34320 89
imp 34301 34321
imp 34322 89
imp 34323 3235
imp 34324 89
imp 34325 89
imp 1552 34326
imp 34327 89
imp 34328 89
all 34329
imp 34330 89
imp 34331 89
all 34332
imp 34333 89
spec 2965 1 5693
spec 2964 5 34335
= 236 11835
imp 34337 89
all 34338
imp 34339 89
= 236 11833
imp 34340 34341
+ 11835 1
= 34343 51
imp 34344 89
all 34345
imp 34346 89
imp 34347 196
imp 34348 89
imp 34342 34349
imp 34350 89
= 236 22806
imp 34352 89
all 34353
imp 34354 89
imp 34355 3299
+ 22806 1
= 34357 51
imp 34358 89
all 34359
imp 34360 89
imp 34361 196
imp 34362 89
imp 34356 34363
imp 34364 89
imp 34365 3340
imp 34366 89
imp 34367 89
all 34368
imp 34369 89
imp 34370 3235
imp 34371 89
imp 34372 89
imp 1552 34373
imp 34374 89
imp 34375 89
all 34376
imp 34377 89
imp 34378 89
all 34379
imp 34380 89
= 236 22110
imp 34382 89
all 34383
imp 34384 89
imp 34385 34352
+ 22110 1
= 34387 51
imp 34388 89
all 34389
imp 34390 89
imp 34391 196
imp 34392 89
imp 34386 34393
imp 34394 89
imp 34395 3340
imp 34396 89
imp 34397 89
all 34398
imp 34399 89
imp 34400 2874
imp 34401 89
imp 34402 89
imp 1552 34403
imp 34404 89
imp 34405 89
all 34406
imp 34407 89
imp 34408 89
all 34409
imp 34410 89
imp 3304 89
all 34412
imp 34413 89
imp 34414 34337
+ 3303 1
= 34416 51
imp 34417 89
all 34418
imp 34419 89
imp 34420 196
imp 34421 89
imp 34415 34422
imp 34423 89
imp 34323 2874
imp 34425 89
imp 34426 89
imp 1552 34427
imp 34428 89
imp 34429 89
all 34430
imp 34431 89
imp 34432 89
all 34433
imp 34434 89
imp 34424 34435
imp 34411 34436
= 236 22112
imp 34438 89
all 34439
imp 34440 89
imp 34441 34382
+ 22112 1
= 34443 51
imp 34444 89
all 34445
imp 34446 89
imp 34447 196
imp 34448 89
imp 34442 34449
imp 34450 89
imp 34451 3340
imp 34452 89
imp 34453 89
all 34454
imp 34455 89
imp 34456 3235
imp 34457 89
imp 34458 89
imp 1552 34459
imp 34460 89
imp 34461 89
all 34462
imp 34463 89
imp 34464 89
all 34465
imp 34466 89
imp 3314 34334
imp 34467 34468
all 34469
= 236 30414
imp 34471 89
all 34472
imp 34473 89
= 236 30108
imp 34474 34475
+ 30414 1
= 34477 51
imp 34478 89
all 34479
imp 34480 89
imp 34481 196
imp 34482 89
imp 34476 34483
imp 34484 89
imp 34485 3228
imp 34486 89
imp 34487 89
all 34488
imp 34489 89
imp 34490 3235
imp 34491 89
imp 34492 89
imp 1235 34493
imp 34494 89
imp 34495 89
all 34496
imp 34497 89
imp 34498 89
all 34499
imp 34500 89
= 236 2011
imp 34502 89
all 34503
imp 34504 89
= 236 16156
imp 34505 34506
+ 2011 1
= 34508 51
imp 34509 89
all 34510
imp 34511 89
imp 34512 196
imp 34513 89
imp 34507 34514
imp 34515 89
imp 34516 3291
imp 34501 34517
all 34518
all 34519
spec 3296 17 5693
spec 34520 0 34521
spec 34470 5 34522
spec 34437 1 34523
mp 34381 34524 5693
imp 249 25728
imp 21203 1702
imp 34527 89
imp 34526 34528
imp 34529 89
subst 34530 17 11833 19382 5693
mp 34351 34525 34531
mp 34334 34336 34532
mp 33948 5693 34533
intro 34534
gen 34535
mp 34286 34300 34536
intro 34537
dne 34538
intro 34539
gen 34540
gen 34541
mp 3359 34275 34542
intro 34543
= 582 532
imp 34545 89
all 34546
imp 34547 89
imp 34548 196
= 1374 132
imp 34550 89
all 34551
imp 34552 89
= 1379 539
imp 2036 2851
imp 34555 89
imp 34556 89
imp 34554 34557
imp 34558 89
imp 34559 89
all 34560
imp 34561 89
imp 34562 89
all 34563
imp 34564 89
imp 34565 89
all 34566
imp 34567 89
imp 34568 89
all 34569
imp 34570 89
imp 34553 34571
imp 34572 89
imp 34549 34573
imp 34574 89
imp 34575 2874
imp 34576 89
imp 34577 89
imp 1364 34578
imp 34579 89
imp 34580 89
all 34581
imp 34582 89
imp 34583 89
all 34584
imp 34585 89
= 1174 539
imp 34587 89
all 34588
imp 34589 89
imp 34590 196
= 3101 384
imp 34592 89
all 34593
imp 34594 89
= 3106 710
imp 1744 24881
imp 34597 89
imp 34598 89
imp 34596 34599
imp 34600 89
imp 34601 89
all 34602
imp 34603 89
imp 34604 89
all 34605
imp 34606 89
imp 34607 89
all 34608
imp 34609 89
imp 34610 89
all 34611
imp 34612 89
imp 34595 34613
imp 34614 89
imp 34591 34615
imp 34616 89
imp 34617 24861
imp 34618 89
imp 34619 89
imp 2060 34620
imp 34621 89
imp 34622 89
all 34623
imp 34624 89
imp 34625 89
all 34626
imp 34627 89
imp 33855 89
imp 34575 34629
imp 34630 89
imp 34631 89
imp 1201 34632
imp 34633 89
imp 34634 89
all 34635
imp 34636 89
spec 34626 5 5693
spec 34635 1 5693
mp 1235 5693 5693
= 11767 1926
imp 2361 34641
imp 2368 2499
imp 34643 89
imp 34642 34644
imp 34645 89
imp 3099 2499
imp 1528 27438
imp 34648 89
imp 34649 89
imp 3107 34650
imp 34651 89
imp 34652 89
all 34653
imp 34654 89
imp 34655 89
all 34656
imp 34657 89
imp 34658 89
all 34659
imp 34660 89
imp 34661 89
all 34662
imp 34663 89
imp 3105 34664
imp 34665 89
imp 34647 34666
imp 34667 89
imp 34668 89
imp 3095 34669
imp 34670 89
imp 34671 89
all 34672
imp 34673 89
imp 3193 3227
imp 34674 34675
imp 17880 2499
imp 23096 3008
imp 34678 89
imp 34679 89
imp 1528 34680
imp 34681 89
imp 34682 89
imp 23065 34683
imp 34684 89
imp 34685 89
all 34686
imp 34687 89
imp 34688 89
all 34689
imp 34690 89
imp 34691 89
all 34692
imp 34693 89
imp 34694 89
all 34695
imp 34696 89
imp 22379 34697
imp 34698 89
imp 34677 34699
imp 34700 89
imp 34701 89
imp 25579 34702
imp 34703 89
imp 34704 89
all 34705
imp 34706 89
imp 3095 3155
imp 34707 34708
all 34709
imp 33802 89
all 34711
imp 34712 89
= 236 1379
imp 34713 34714
+ 33801 1
= 34716 51
imp 34717 89
all 34718
imp 34719 89
imp 34720 196
imp 34721 89
imp 34715 34722
imp 34723 89
imp 34724 3033
imp 34725 89
imp 34726 89
all 34727
imp 34728 89
imp 34714 89
all 34730
imp 34731 89
+ 710 17
= 236 34733
imp 34732 34734
+ 1379 1
= 34736 51
imp 34737 89
all 34738
imp 34739 89
imp 34740 196
imp 34741 89
imp 34735 34742
imp 34743 89
imp 34744 2321
imp 34729 34745
all 34746
all 34747
spec 3043 384 5693
spec 34748 132 34749
spec 34710 1 34750
spec 34676 17 34751
mp 3233 34752 5693
mp 34646 34753 5693
mp 3280 5693 34754
mp 3234 34755 33879
intro 34756
mp 3282 34640 34757
intro 34758
mp 3285 34639 34759
intro 34760
mp 34637 34638 34761
intro 34762
mp 34628 5693 34763
intro 34764
gen 34765
mp 33606 33616 34766
intro 34767
dne 34768
mp 34586 5693 34769
intro 34770
gen 34771
mp 26593 26594 34772
intro 34773
dne 34774
intro 34775
intro 34776
gen 34777
gen 34778
gen 34779
gen 34780
mp 3297 34544 34781
intro 34782
= 117 69
= 132 368
= 64 4524
= 4039 1176
imp 34787 89
all 34788
imp 34789 89
+ 1181 532
= 17 34791
imp 34792 89
all 34793
imp 34794 89
imp 34795 89
imp 34790 34796
imp 34797 89
imp 34798 89
imp 1173 34799
imp 34800 89
imp 34801 89
imp 753 34802
imp 34803 89
imp 34804 89
all 34805
imp 34806 89
imp 34807 89
all 34808
imp 34809 89
imp 28434 2496
imp 1340 34811
imp 28918 109
imp 1779 34813
all 34814
spec 1682 384 5693
spec 34815 5 34816
spec 34812 117 34817
mp 1364 34818 5693
mp 34810 34819 5693
subst 4574 5 117 34820 6445
= 4460 4524
imp 3099 3467
= 29676 17
imp 34824 89
imp 1269 34825
imp 34826 89
imp 34827 89
imp 3131 34828
imp 34829 89
imp 34830 89
imp 1528 34831
imp 34832 89
imp 34833 89
imp 3107 34834
imp 34835 89
imp 34836 89
all 34837
imp 34838 89
imp 34839 89
all 34840
imp 34841 89
imp 34842 89
all 34843
imp 34844 89
imp 34845 89
all 34846
imp 34847 89
imp 3105 34848
imp 34849 89
imp 34823 34850
imp 34851 89
imp 34852 89
imp 3095 34853
imp 34854 89
imp 34855 89
all 34856
imp 34857 89
imp 25584 109
imp 34707 34859
imp 17902 2499
imp 23262 3008
imp 34862 89
imp 34863 89
imp 1528 34864
imp 34865 89
imp 34866 89
imp 23244 34867
imp 34868 89
imp 34869 89
all 34870
imp 34871 89
imp 34872 89
all 34873
imp 34874 89
imp 34875 89
all 34876
imp 34877 89
imp 34878 89
all 34879
imp 34880 89
imp 22389 34881
imp 34882 89
imp 34861 34883
imp 34884 89
imp 34885 89
imp 25650 34886
imp 34887 89
imp 34888 89
all 34889
imp 34890 89
imp 25655 109
imp 34891 34892
all 34893
+ 1305 132
= 236 34895
imp 34896 89
all 34897
imp 34898 89
= 236 3106
imp 34899 34900
+ 34895 1
= 34902 51
imp 34903 89
all 34904
imp 34905 89
imp 34906 196
imp 34907 89
imp 34901 34908
imp 34909 89
imp 34910 3033
imp 34911 89
imp 34912 89
all 34913
imp 34914 89
imp 34910 3067
imp 34916 89
imp 34917 89
all 34918
imp 34919 89
imp 34920 109
imp 34915 34921
all 34922
all 34923
spec 3077 532 5693
spec 34924 384 34925
spec 34894 1 34926
spec 34860 17 34927
mp 3161 34928 5693
mp 34858 34929 5693
subst 4378 1 17 34930 6521
refl 368
law 34932
subst 34822 17 1 34931 34933
subst 34786 117 5 34821 34934
subst 8409 59 368 34935 5693
intro 34936
mp 2873 5693 5693
intro 34938
intro 34939
mp 3162 5693 34940
intro 34941
dne 34942
mp 2873 34937 34943
intro 34944
mp 3161 5693 5693
intro 34946
intro 34947
mp 3162 5693 34948
intro 34949
dne 34950
mp 3161 34945 34951
intro 34952
mp 3163 5693 5693
intro 34954
intro 34955
mp 3165 5693 34956
intro 34957
dne 34958
mp 3163 34953 34959
intro 34960
mp 1364 5693 5693
intro 34962
intro 34963
mp 3165 5693 34964
intro 34965
dne 34966
mp 1364 34961 34967
intro 34968
mp 3166 34969 5693
mp 34785 5693 34970
intro 34971
gen 34972
mp 3168 5693 34973
intro 34974
dne 34975
mp 34784 5693 34976
intro 34977
gen 34978
mp 3171 5693 34979
intro 34980
dne 34981
intro 34982
intro 34983
intro 34984
gen 34985
gen 34986
gen 34987
gen 34988
gen 34989
mp 3180 34783 34990
intro 34991
imp 531 3467
= 2383 384
imp 2408 34828
imp 34995 89
imp 34996 89
imp 1201 34997
imp 34998 89
imp 34999 89
imp 34994 35000
imp 35001 89
imp 35002 89
all 35003
imp 35004 89
imp 35005 89
all 35006
imp 35007 89
imp 35008 89
all 35009
imp 35010 89
imp 35011 89
all 35012
imp 35013 89
imp 19709 35014
imp 35015 89
imp 34993 35016
imp 35017 89
imp 531 196
imp 1201 3259
imp 35020 89
imp 35021 89
imp 34994 35022
imp 35023 89
imp 35024 89
all 35025
imp 35026 89
imp 35027 89
all 35028
imp 35029 89
imp 35030 89
all 35031
imp 35032 89
imp 35033 89
all 35034
imp 35035 89
imp 19709 35036
imp 35037 89
imp 35019 35038
imp 35039 89
imp 35040 3465
imp 35018 35041
imp 18082 1702
imp 1340 3206
imp 35044 89
imp 35045 89
imp 24623 35046
imp 35047 89
imp 35048 89
all 35049
imp 35050 89
imp 35051 89
all 35052
imp 35053 89
imp 35054 89
all 35055
imp 35056 89
imp 35057 89
all 35058
imp 35059 89
imp 19275 35060
imp 35061 89
imp 35043 35062
imp 35063 89
imp 24644 109
imp 35064 35065
all 35066
spec 2114 1 5693
spec 2113 117 35068
spec 35067 17 35069
spec 35042 5 35070
mp 3032 35071 5693
imp 2376 2499
imp 2408 3008
imp 35074 89
imp 35075 89
imp 1528 35076
imp 35077 89
imp 35078 89
imp 2384 35079
imp 35080 89
imp 35081 89
all 35082
imp 35083 89
imp 35084 89
all 35085
imp 35086 89
imp 35087 89
all 35088
imp 35089 89
imp 35090 89
all 35091
imp 35092 89
imp 2382 35093
imp 35094 89
imp 35073 35095
imp 35096 89
imp 35097 89
imp 2372 35098
imp 35099 89
imp 35100 89
all 35101
imp 35102 89
imp 3197 3467
imp 1454 34828
imp 35105 89
imp 35106 89
imp 1528 35107
imp 35108 89
imp 35109 89
imp 3203 35110
imp 35111 89
imp 35112 89
all 35113
imp 35114 89
imp 35115 89
all 35116
imp 35117 89
imp 35118 89
all 35119
imp 35120 89
imp 35121 89
all 35122
imp 35123 89
imp 3202 35124
imp 35125 89
imp 35104 35126
imp 35127 89
imp 35128 89
imp 3193 35129
imp 35130 89
imp 35131 89
all 35132
imp 35133 89
imp 2372 35097
imp 35134 35135
all 34676
+ 799 132
= 236 35138
imp 35139 89
all 35140
imp 35141 89
imp 35142 25479
+ 35138 1
= 35144 51
imp 35145 89
all 35146
imp 35147 89
imp 35148 196
imp 35149 89
imp 35143 35150
imp 35151 89
imp 35152 3033
imp 35153 89
imp 35154 89
all 35155
imp 35156 89
imp 25493 2321
imp 35157 35158
all 35159
all 35160
spec 3043 132 5693
spec 35161 117 35162
spec 35137 5 35163
spec 35136 1 35164
mp 35103 35165 5693
mp 2996 35166 5693
mp 3066 35072 35167
intro 35168
mp 3032 5693 5693
intro 35170
intro 35171
mp 3034 5693 35172
intro 35173
dne 35174
mp 3032 35169 35175
intro 35176
mp 2996 5693 5693
intro 35178
intro 35179
mp 3034 5693 35180
intro 35181
dne 35182
mp 2996 35177 35183
intro 35184
mp 3035 35185 5693
mp 37 5693 35186
intro 35187
gen 35188
mp 3037 5693 35189
intro 35190
dne 35191
intro 35192
intro 35193
gen 35194
gen 35195
gen 35196
gen 35197
mp 3078 34992 35198
intro 35199
imp 17234 2499
= 1708 384
imp 1201 3011
imp 35203 89
imp 35204 89
imp 35202 35205
imp 35206 89
imp 35207 89
all 35208
imp 35209 89
imp 35210 89
all 35211
imp 35212 89
imp 35213 89
all 35214
imp 35215 89
imp 35216 89
all 35217
imp 35218 89
imp 19192 35219
imp 35220 89
imp 35201 35221
imp 35222 89
imp 2376 3467
imp 1528 34997
imp 35225 89
imp 35226 89
imp 2384 35227
imp 35228 89
imp 35229 89
all 35230
imp 35231 89
imp 35232 89
all 35233
imp 35234 89
imp 35235 89
all 35236
imp 35237 89
imp 35238 89
all 35239
imp 35240 89
imp 2382 35241
imp 35242 89
imp 35224 35243
imp 35244 89
= 8964 1164
imp 2986 35246
imp 2992 1702
imp 35248 89
imp 35247 35249
imp 35250 89
= 8964 1926
imp 2361 35252
imp 2368 1702
imp 35254 89
imp 35253 35255
imp 35256 89
imp 2372 109
imp 35257 35258
= 8964 2357
imp 3183 35260
imp 3189 1702
imp 35262 89
imp 35261 35263
imp 35264 89
imp 3193 109
imp 35265 35266
all 35267
= 18 3084
imp 25160 35269
= 3087 117
imp 35271 89
all 35272
imp 35273 89
imp 35274 1702
imp 35275 89
imp 35270 35276
imp 35277 89
imp 25160 25710
imp 35274 196
imp 35280 89
imp 35279 35281
imp 35282 89
imp 35283 109
imp 35278 35284
all 35285
all 35286
spec 2982 1164 5693
spec 35287 51 35288
spec 35268 1 35289
spec 35259 5 35290
mp 2996 35291 5693
mp 35251 35292 5693
subst 35245 1 5 35293 5693
intro 35294
mp 3032 35295 35175
intro 35296
mp 2996 35297 35183
intro 35298
mp 3035 35299 5693
mp 35223 5693 35300
intro 35301
gen 35302
mp 3037 5693 35303
intro 35304
dne 35305
intro 35306
intro 35307
gen 35308
gen 35309
gen 35310
gen 35311
mp 3044 35200 35312
intro 35313
imp 137 89
= 18 25
spec 34119 1 34120
spec 44 17 35317
= 2287 1
imp 2382 89
imp 35320 26490
spec 211 117 5693
spec 35321 17 35322
mp 35315 35323 5693
mp 2010 26572 35324
subst 19352 25 117 35325 19354
mp 2968 5693 5693
intro 35327
intro 35328
mp 2971 5693 35329
intro 35330
dne 35331
mp 2010 35332 35324
subst 35319 117 25 35326 35333
mp 35316 35318 35334
mp 109 5693 35335
intro 35336
mp 2974 5693 5693
intro 35338
intro 35339
mp 2976 5693 35340
intro 35341
dne 35342
mp 137 35343 5693
subst 4378 1 0 35344 6521
mp 2969 5693 5693
intro 35346
intro 35347
mp 2971 5693 35348
intro 35349
dne 35350
mp 137 35351 5693
subst 2496 0 1 35345 35352
mp 109 5693 35353
intro 35354
mp 35315 35337 35355
intro 35356
dne 35357
intro 35358
intro 35359
gen 35360
gen 35361
gen 35362
gen 35363
mp 2983 35314 35364
intro 35365
imp 757 1501
= 2 17
imp 35368 89
all 35369
imp 35370 89
= 1503 384
imp 1201 1561
imp 35373 89
imp 35374 89
imp 35372 35375
imp 35376 89
imp 35377 89
all 35378
imp 35379 89
imp 35380 89
all 35381
imp 35382 89
imp 35383 89
all 35384
imp 35385 89
imp 35386 89
all 35387
imp 35388 89
imp 35371 35389
imp 35390 89
imp 35367 35391
imp 35392 89
= 1174 0
imp 35394 89
all 35395
imp 35396 89
imp 35397 196
= 1503 710
imp 1744 2931
imp 35400 89
imp 35401 89
imp 35399 35402
imp 35403 89
imp 35404 89
all 35405
imp 35406 89
imp 35407 89
all 35408
imp 35409 89
imp 35410 89
all 35411
imp 35412 89
imp 35413 89
all 35414
imp 35415 89
imp 18320 35416
imp 35417 89
imp 35398 35418
imp 35419 89
imp 35420 3235
imp 35421 89
imp 35422 89
imp 1552 35423
imp 35424 89
imp 35425 89
all 35426
imp 35427 89
imp 35428 89
all 35429
imp 35430 89
= 5 55
imp 34323 35432
imp 792 35433
imp 35431 35434
= 4039 0
imp 35436 89
all 35437
imp 35438 89
imp 35439 196
= 2 532
imp 35441 89
all 35442
imp 35443 89
= 1503 799
imp 4073 2931
imp 35446 89
imp 35447 89
imp 35445 35448
imp 35449 89
imp 35450 89
all 35451
imp 35452 89
imp 35453 89
all 35454
imp 35455 89
imp 35456 89
all 35457
imp 35458 89
imp 35459 89
all 35460
imp 35461 89
imp 35444 35462
imp 35463 89
imp 35440 35464
imp 35465 89
imp 35466 2874
imp 35467 89
imp 35468 89
imp 1552 35469
imp 35470 89
imp 35471 89
all 35472
imp 35473 89
imp 35474 89
all 35475
imp 35476 89
imp 2952 2439
imp 1552 35478
imp 35477 35479
all 35480
= 1367 0
imp 35482 89
all 35483
imp 35484 89
imp 35485 196
= 2 539
imp 35487 89
all 35488
imp 35489 89
= 1503 1166
imp 1417 2931
imp 35492 89
imp 35493 89
imp 35491 35494
imp 35495 89
imp 35496 89
all 35497
imp 35498 89
imp 35499 89
all 35500
imp 35501 89
imp 35502 89
all 35503
imp 35504 89
imp 35505 89
all 35506
imp 35507 89
imp 35490 35508
imp 35509 89
imp 35486 35510
imp 35511 89
imp 35512 2874
imp 35513 89
imp 35514 89
imp 1552 35515
imp 35516 89
imp 35517 89
all 35518
imp 35519 89
imp 35520 89
all 35521
imp 35522 89
imp 35420 2439
imp 1552 35524
imp 35523 35525
all 35526
all 35527
= 22371 532
imp 35529 89
all 35530
imp 35531 89
imp 35532 196
= 1374 710
imp 35534 89
all 35535
imp 35536 89
= 1379 1305
imp 26274 2851
imp 35539 89
imp 35540 89
imp 35538 35541
imp 35542 89
imp 35543 89
all 35544
imp 35545 89
imp 35546 89
all 35547
imp 35548 89
imp 35549 89
all 35550
imp 35551 89
imp 35552 89
all 35553
imp 35554 89
imp 35537 35555
imp 35556 89
imp 35533 35557
imp 35558 89
imp 35559 2874
imp 35560 89
imp 35561 89
imp 1364 35562
imp 35563 89
imp 35564 89
all 35565
imp 35566 89
imp 35567 89
all 35568
imp 35569 89
= 4039 132
imp 35571 89
all 35572
imp 35573 89
imp 35574 196
= 133 532
imp 35576 89
all 35577
imp 35578 89
= 1708 799
imp 4073 2889
imp 35581 89
imp 35582 89
imp 35580 35583
imp 35584 89
imp 35585 89
all 35586
imp 35587 89
imp 35588 89
all 35589
imp 35590 89
imp 35591 89
all 35592
imp 35593 89
imp 35594 89
all 35595
imp 35596 89
imp 35579 35597
imp 35598 89
imp 35575 35599
imp 35600 89
imp 35601 2439
imp 2356 35602
imp 35570 35603
all 35604
all 35605
all 35606
spec 2917 5 5693
spec 35607 0 35608
spec 35528 1 35609
spec 35481 51 35610
spec 35435 51 35611
mp 2963 35612 5693
mp 792 35613 5693
spec 1582 5 5693
mp 35393 35614 35615
subst 109 10566 51 10571 35616
intro 35617
gen 35618
gen 35619
mp 2966 35366 35620
intro 35621
imp 1371 2499
imp 1454 3008
imp 35624 89
imp 35625 89
imp 1417 35626
imp 35627 89
imp 35628 89
imp 1380 35629
imp 35630 89
imp 35631 89
all 35632
imp 35633 89
imp 35634 89
all 35635
imp 35636 89
imp 35637 89
all 35638
imp 35639 89
imp 35640 89
all 35641
imp 35642 89
imp 1378 35643
imp 35644 89
imp 35623 35645
imp 35646 89
imp 26244 1702
imp 26274 3134
imp 35649 89
imp 35650 89
imp 26250 35651
imp 35652 89
imp 35653 89
all 35654
imp 35655 89
imp 35656 89
all 35657
imp 35658 89
imp 35659 89
all 35660
imp 35661 89
imp 35662 89
all 35663
imp 35664 89
imp 26249 35665
imp 35666 89
imp 35648 35667
imp 35668 89
imp 26295 109
imp 35669 35670
imp 26365 109
imp 27516 35672
all 35673
imp 27594 196
imp 26409 2088
imp 35676 89
imp 35677 89
imp 27600 35678
imp 35679 89
imp 35680 89
all 35681
imp 35682 89
imp 35683 89
all 35684
imp 35685 89
imp 35686 89
all 35687
imp 35688 89
imp 35689 89
all 35690
imp 35691 89
imp 27599 35692
imp 35693 89
imp 35675 35694
imp 35695 89
imp 35696 109
imp 27621 35697
all 35698
all 35699
spec 2114 532 5693
spec 35700 384 35701
spec 35674 1 35702
spec 35671 17 35703
mp 2872 35704 5693
mp 35647 35705 5693
subst 4378 1 17 35706 6521
subst 34822 17 1 35707 34933
subst 34786 117 5 34821 35708
subst 8409 59 368 35709 5693
intro 35710
mp 2875 5693 34940
intro 35712
dne 35713
mp 2873 35711 35714
intro 35715
mp 2872 5693 5693
intro 35717
intro 35718
mp 2875 5693 35719
intro 35720
dne 35721
mp 2872 35716 35722
intro 35723
mp 2876 5693 5693
intro 35725
intro 35726
mp 2878 5693 35727
intro 35728
dne 35729
mp 2876 35724 35730
intro 35731
mp 2878 5693 34964
intro 35733
dne 35734
mp 1364 35732 35735
intro 35736
mp 2879 35737 5693
mp 34785 5693 35738
intro 35739
gen 35740
mp 2881 5693 35741
intro 35742
dne 35743
mp 34784 5693 35744
intro 35745
gen 35746
mp 2884 5693 35747
intro 35748
dne 35749
intro 35750
intro 35751
intro 35752
gen 35753
gen 35754
gen 35755
gen 35756
gen 35757
mp 2918 35622 35758
intro 35759
imp 21539 89
imp 21642 6098
imp 35762 89
imp 35763 89
imp 21584 35764
imp 35765 89
imp 35766 89
all 35767
imp 35768 89
imp 35769 89
all 35770
imp 35771 89
imp 22255 2049
imp 35773 89
imp 35774 89
imp 2533 35775
imp 35776 89
imp 35777 89
all 35778
imp 35779 89
imp 35780 89
all 35781
imp 35782 89
imp 22407 21801
imp 35784 89
imp 35785 89
all 35786
imp 35787 89
imp 35788 89
all 35789
imp 35790 89
= 384 8
imp 35792 89
imp 35791 35793
imp 35794 89
imp 35795 89
imp 35783 35796
imp 35797 89
imp 35798 89
all 35799
imp 35800 89
imp 35801 89
all 35802
imp 35803 89
imp 21642 89
all 35805
= 8 539
imp 35807 89
all 35808
imp 35809 89
= 140 799
imp 35811 2739
imp 35812 89
imp 35813 89
all 35814
imp 35815 89
imp 35816 89
all 35817
imp 35818 89
imp 35819 89
all 35820
imp 35821 89
imp 35810 35822
spec 2752 384 5693
spec 35823 132 35824
mp 4048 35825 5693
imp 22281 1768
imp 35827 89
imp 35828 89
imp 2533 35829
imp 35830 89
imp 35831 89
all 35832
imp 35833 89
imp 35834 89
all 35835
imp 35836 89
imp 22425 21943
imp 35838 89
imp 35839 89
all 35840
imp 35841 89
imp 35842 89
all 35843
imp 35844 89
= 532 8
imp 35846 89
imp 35845 35847
imp 35848 89
imp 35849 89
imp 35837 35850
imp 35851 89
imp 35852 89
all 35853
imp 35854 89
imp 35855 89
all 35856
imp 35857 89
imp 22255 1329
imp 35859 89
imp 35860 89
imp 2533 35861
imp 35862 89
imp 35863 89
all 35864
imp 35865 89
imp 35866 89
all 35867
imp 35868 89
= 384 25
imp 35870 89
imp 35791 35871
imp 35872 89
imp 35873 89
imp 35869 35874
imp 35875 89
imp 35876 89
all 35877
imp 35878 89
spec 35856 5 5693
spec 35877 1 5693
= 384 2526
imp 35882 89
all 35883
imp 35884 89
imp 35885 89
imp 2525 35886
imp 35887 89
= 710 2601
imp 35889 89
all 35890
imp 35891 89
imp 35892 89
imp 2600 35893
imp 35894 89
imp 21454 35895
imp 14455 35896
imp 21445 35897
all 35898
all 35899
all 35900
imp 35901 14483
imp 35902 89
imp 35903 89
imp 35888 35904
imp 35905 89
imp 35906 89
all 35907
imp 35908 89
spec 21582 117 5693
imp 2796 31705
imp 14535 35911
imp 2629 35912
all 35913
all 35914
all 35915
imp 35916 14587
imp 35917 89
imp 35918 89
imp 31661 35919
imp 35920 89
spec 35907 17 5693
mp 31661 5693 5693
= 582 1752
imp 35924 89
all 35925
imp 35926 89
= 495 1426
imp 35928 2823
imp 35929 89
imp 35930 89
all 35931
imp 35932 89
imp 35933 89
all 35934
imp 35935 89
imp 35936 31766
imp 14617 35937
imp 35927 35938
= 1174 1717
imp 35940 89
all 35941
imp 35942 89
= 21472 1389
imp 35944 21521
imp 35945 89
imp 35946 89
all 35947
imp 35948 89
imp 35949 89
all 35950
imp 35951 89
imp 35952 31794
imp 14672 35953
imp 35943 35954
all 35955
imp 21683 31810
imp 14723 35957
imp 6854 35958
all 35959
all 35960
spec 35961 17 5693
spec 35956 5 35962
spec 35939 1 35963
= 582 1166
imp 35965 89
all 35966
imp 35967 89
imp 14774 17366
imp 35968 35969
spec 32982 710 32983
spec 35970 1067 35971
mp 2629 35972 5693
mp 14803 35973 14828
mp 5648 35964 35974
mp 14535 35975 5693
mp 2796 35976 5693
intro 35977
intro 35978
intro 35979
gen 35980
gen 35981
gen 35982
mp 35916 5693 35983
mp 14586 35984 5693
intro 35985
mp 35918 35923 35986
intro 35987
mp 35921 35922 35988
intro 35989
mp 35909 35910 35990
intro 35991
mp 21584 5693 35992
mp 21642 5693 5693
= 2596 14376
imp 35995 89
all 35996
imp 35997 89
+ 14381 18
= 132 35999
imp 36000 89
all 36001
imp 36002 89
imp 36003 89
imp 35998 36004
imp 36005 89
= 1174 14376
imp 36007 89
all 36008
imp 36009 89
+ 14381 384
= 132 36011
imp 36012 89
all 36013
imp 36014 89
imp 36015 89
imp 36010 36016
imp 36017 89
= 4039 15093
imp 36019 89
all 36020
imp 36021 89
+ 15098 532
= 384 36023
imp 36024 89
all 36025
imp 36026 89
imp 36027 89
imp 36022 36028
imp 36029 89
imp 15106 8409
imp 36030 36031
= 174 15146
imp 36033 89
all 36034
imp 36035 89
+ 15151 17
= 532 36037
imp 36038 89
all 36039
imp 36040 89
imp 36041 89
imp 36036 36042
imp 36043 89
imp 15159 109
imp 36044 36045
all 36046
spec 15048 583 15062
spec 36047 132 36048
spec 36032 8 36049
mp 36018 36050 5693
= 31754 15093
imp 36052 89
all 36053
imp 36054 89
+ 15098 140
= 384 36056
imp 36057 89
all 36058
imp 36059 89
imp 36060 89
imp 36055 36061
imp 36062 89
imp 35791 36063
imp 15091 36064
imp 7175 36065
= 22371 1067
imp 36067 89
all 36068
imp 36069 89
= 2596 15146
imp 36071 89
all 36072
imp 36073 89
+ 15151 18
= 532 36075
imp 36076 89
all 36077
imp 36078 89
imp 36079 89
imp 36074 36080
imp 36081 89
imp 35845 36082
imp 15144 36083
imp 36070 36084
all 36085
imp 5648 35912
all 36087
all 36088
spec 36089 384 5693
spec 36086 5 36090
spec 36066 1 36091
spec 97 583 5693
mp 7171 36092 36093
mp 14586 36094 5693
mp 21642 36095 5693
mp 36006 36051 36096
mp 6097 35994 36097
intro 36098
mp 35763 35993 36099
intro 36100
mp 35766 35881 36101
intro 36102
mp 35879 35880 36103
intro 36104
mp 35858 5693 36105
intro 36106
gen 36107
mp 35806 35826 36108
intro 36109
dne 36110
mp 35804 5693 36111
intro 36112
gen 36113
mp 14347 14361 36114
intro 36115
dne 36116
intro 36117
mp 1013 5693 5693
intro 36119
intro 36120
mp 2778 5693 36121
intro 36122
dne 36123
mp 1013 36118 36124
intro 36125
mp 2777 5693 5693
intro 36127
intro 36128
mp 2778 5693 36129
intro 36130
dne 36131
mp 2777 36126 36132
intro 36133
mp 2779 5693 5693
intro 36135
intro 36136
mp 2781 5693 36137
intro 36138
dne 36139
mp 2779 36134 36140
intro 36141
mp 2781 5693 6358
intro 36143
dne 36144
mp 2533 36142 36145
intro 36146
mp 2782 36147 5693
mp 35772 5693 36148
intro 36149
gen 36150
mp 2784 5693 36151
intro 36152
dne 36153
mp 35761 5693 36154
intro 36155
gen 36156
mp 2787 5693 36157
intro 36158
dne 36159
intro 36160
intro 36161
gen 36162
gen 36163
gen 36164
mp 2847 35760 36165
intro 36166
imp 31284 89
imp 32554 89
all 36169
imp 2490 89
all 36171
imp 36172 89
spec 2455 6 5693
spec 36173 1 36174
imp 2831 89
all 36176
imp 36177 89
imp 2578 17149
imp 2755 1162
imp 36180 89
imp 36179 36181
imp 36182 89
imp 36183 89
imp 2572 36184
imp 36185 89
imp 36186 89
imp 3464 36187
imp 36188 89
imp 36189 89
all 36190
imp 36191 89
imp 36192 89
all 36193
imp 36194 89
spec 36176 0 5693
= 2287 132
+ 993 532
= 236 36198
imp 36199 89
all 36200
imp 36201 89
imp 36202 32523
+ 36198 1
= 36204 51
imp 36205 89
all 36206
imp 36207 89
imp 36208 196
imp 36209 89
imp 36203 36210
imp 36211 89
imp 36212 3228
imp 36213 89
imp 36214 89
all 36215
imp 36216 89
imp 36217 2440
imp 36218 89
imp 36219 89
imp 1235 36220
imp 36221 89
imp 36222 89
all 36223
imp 36224 89
imp 36225 89
all 36226
imp 36227 89
imp 2498 17149
imp 2731 1162
imp 36230 89
imp 36229 36231
imp 36232 89
imp 36233 89
imp 36228 36234
imp 36235 89
imp 36236 89
imp 36197 36237
imp 36238 89
imp 36239 89
all 36240
imp 36241 89
spec 36193 5 5693
imp 5630 17149
imp 32556 1162
imp 36245 89
imp 36244 36246
imp 36247 89
imp 36248 89
imp 32554 36249
imp 36250 89
imp 36251 89
imp 2967 36252
imp 36253 89
spec 36240 1 5693
mp 2967 5693 5693
mp 32554 5693 5693
mp 5630 5693 5693
intro 36258
dne 36259
intro 36260
mp 36244 5693 36261
mp 36245 36262 17781
intro 36263
mp 36248 36257 36264
intro 36265
mp 36251 36256 36266
intro 36267
mp 36254 36255 36268
intro 36269
mp 36242 36243 36270
intro 36271
mp 36195 36196 36272
intro 36273
mp 36178 5693 36274
intro 36275
spec 36176 1 5693
imp 2498 109
imp 2731 1702
imp 36279 89
imp 36278 36280
imp 36281 89
imp 36282 89
imp 36228 36283
imp 36284 89
imp 36285 89
imp 36197 36286
imp 36287 89
imp 36288 89
all 36289
imp 36290 89
spec 3648 5 5693
= 1 1
imp 5630 36293
imp 32556 196
imp 36295 89
imp 36294 36296
imp 36297 89
imp 36298 89
imp 32554 36299
imp 36300 89
imp 36301 89
imp 2967 36302
imp 36303 89
spec 36289 1 5693
intro 6521
mp 36294 5693 36306
mp 36295 36307 36261
intro 36308
mp 36298 36257 36309
intro 36310
mp 36301 36256 36311
intro 36312
mp 36304 36305 36313
intro 36314
mp 36291 36292 36315
intro 36316
mp 3650 36277 36317
intro 36318
mp 36178 5693 36319
intro 36320
mp 32556 36276 36321
intro 36322
dne 36323
mp 36178 5693 36324
intro 36325
gen 36326
mp 36170 36175 36327
intro 36328
dne 36329
mp 36168 5693 36330
intro 36331
gen 36332
mp 208 5693 36333
intro 36334
dne 36335
intro 36336
gen 36337
gen 36338
mp 2753 36167 36339
intro 36340
imp 23794 89
imp 23851 6098
imp 36343 89
imp 36344 89
imp 23834 36345
imp 36346 89
imp 36347 89
all 36348
imp 36349 89
imp 36350 89
all 36351
imp 36352 89
imp 24129 2049
imp 36354 89
imp 36355 89
imp 2533 36356
imp 36357 89
imp 36358 89
all 36359
imp 36360 89
imp 36361 89
all 36362
imp 36363 89
imp 22407 23955
imp 36365 89
imp 36366 89
all 36367
imp 36368 89
imp 36369 89
all 36370
imp 36371 89
imp 36372 35793
imp 36373 89
imp 36374 89
imp 36364 36375
imp 36376 89
imp 36377 89
all 36378
imp 36379 89
imp 36380 89
all 36381
imp 36382 89
imp 23851 89
all 36384
imp 35811 2507
imp 36386 89
imp 36387 89
all 36388
imp 36389 89
imp 36390 89
all 36391
imp 36392 89
imp 36393 89
all 36394
imp 36395 89
imp 35810 36396
spec 2520 384 5693
spec 36397 132 36398
mp 4048 36399 5693
imp 24154 1768
imp 36401 89
imp 36402 89
imp 2533 36403
imp 36404 89
imp 36405 89
all 36406
imp 36407 89
imp 36408 89
all 36409
imp 36410 89
imp 22425 24037
imp 36412 89
imp 36413 89
all 36414
imp 36415 89
imp 36416 89
all 36417
imp 36418 89
imp 36419 35847
imp 36420 89
imp 36421 89
imp 36411 36422
imp 36423 89
imp 36424 89
all 36425
imp 36426 89
imp 36427 89
all 36428
imp 36429 89
imp 24129 1329
imp 36431 89
imp 36432 89
imp 2533 36433
imp 36434 89
imp 36435 89
all 36436
imp 36437 89
imp 36438 89
all 36439
imp 36440 89
imp 36372 35871
imp 36442 89
imp 36443 89
imp 36441 36444
imp 36445 89
imp 36446 89
all 36447
imp 36448 89
spec 36428 5 5693
spec 36447 1 5693
imp 23750 35895
imp 14455 36452
imp 21445 36453
all 36454
all 36455
all 36456
imp 36457 14483
imp 36458 89
imp 36459 89
imp 35888 36460
imp 36461 89
imp 36462 89
all 36463
imp 36464 89
spec 23832 117 5693
imp 2638 31705
imp 14535 36467
imp 2629 36468
all 36469
all 36470
all 36471
imp 36472 14587
imp 36473 89
imp 36474 89
imp 31661 36475
imp 36476 89
spec 36463 17 5693
imp 35928 2703
imp 36479 89
imp 36480 89
all 36481
imp 36482 89
imp 36483 89
all 36484
imp 36485 89
imp 36486 31766
imp 14617 36487
imp 35927 36488
imp 35944 23776
imp 36490 89
imp 36491 89
all 36492
imp 36493 89
imp 36494 89
all 36495
imp 36496 89
imp 36497 31794
imp 14672 36498
imp 35943 36499
all 36500
imp 23887 31810
imp 14723 36502
imp 6854 36503
all 36504
all 36505
spec 36506 17 5693
spec 36501 5 36507
spec 36489 1 36508
mp 5648 36509 35974
mp 14535 36510 5693
mp 2638 36511 5693
intro 36512
intro 36513
intro 36514
gen 36515
gen 36516
gen 36517
mp 36472 5693 36518
mp 14586 36519 5693
intro 36520
mp 36474 35923 36521
intro 36522
mp 36477 36478 36523
intro 36524
mp 36465 36466 36525
intro 36526
mp 23834 5693 36527
mp 23851 5693 5693
imp 36372 36063
imp 15091 36530
imp 7175 36531
imp 36419 36082
imp 15144 36533
imp 36070 36534
all 36535
imp 5648 36468
all 36537
all 36538
spec 36539 384 5693
spec 36536 5 36540
spec 36532 1 36541
mp 7171 36542 36093
mp 14586 36543 5693
mp 23851 36544 5693
mp 36006 36051 36545
mp 6097 36529 36546
intro 36547
mp 36344 36528 36548
intro 36549
mp 36347 36451 36550
intro 36551
mp 36449 36450 36552
intro 36553
mp 36430 5693 36554
intro 36555
gen 36556
mp 36385 36400 36557
intro 36558
dne 36559
mp 36383 5693 36560
intro 36561
gen 36562
mp 14347 14361 36563
intro 36564
dne 36565
intro 36566
mp 2615 5693 36121
intro 36568
dne 36569
mp 1013 36567 36570
intro 36571
mp 2614 5693 5693
intro 36573
intro 36574
mp 2615 5693 36575
intro 36576
dne 36577
mp 2614 36572 36578
intro 36579
mp 2616 5693 5693
intro 36581
intro 36582
mp 2618 5693 36583
intro 36584
dne 36585
mp 2616 36580 36586
intro 36587
mp 2618 5693 6358
intro 36589
dne 36590
mp 2533 36588 36591
intro 36592
mp 2619 36593 5693
mp 36353 5693 36594
intro 36595
gen 36596
mp 2621 5693 36597
intro 36598
dne 36599
mp 36342 5693 36600
intro 36601
gen 36602
mp 2624 5693 36603
intro 36604
dne 36605
intro 36606
intro 36607
gen 36608
gen 36609
gen 36610
mp 2729 36341 36611
intro 36612
imp 33066 89
imp 2711 89
all 36615
imp 36616 89
imp 2576 17149
imp 2578 1162
imp 36619 89
imp 36618 36620
imp 36621 89
imp 36622 89
imp 2572 36623
imp 36624 89
imp 36625 89
imp 3464 36626
imp 36627 89
imp 36628 89
all 36629
imp 36630 89
imp 36631 89
all 36632
imp 36633 89
spec 36615 0 5693
imp 2495 17149
imp 2498 1162
imp 36637 89
imp 36636 36638
imp 36639 89
imp 36640 89
imp 36228 36641
imp 36642 89
imp 36643 89
imp 36197 36644
imp 36645 89
imp 36646 89
all 36647
imp 36648 89
spec 36632 5 5693
imp 5629 17149
imp 5630 1162
imp 36652 89
imp 36651 36653
imp 36654 89
imp 36655 89
imp 32554 36656
imp 36657 89
imp 36658 89
imp 2967 36659
imp 36660 89
spec 36647 1 5693
mp 5629 5693 5693
intro 36663
dne 36664
intro 36665
mp 36651 5693 36666
mp 36652 36667 17781
intro 36668
mp 36655 36257 36669
intro 36670
mp 36658 36256 36671
intro 36672
mp 36661 36662 36673
intro 36674
mp 36649 36650 36675
intro 36676
mp 36634 36635 36677
intro 36678
mp 36617 5693 36679
intro 36680
spec 36615 1 5693
imp 2495 109
imp 2498 1702
imp 36684 89
imp 36683 36685
imp 36686 89
imp 36687 89
imp 36228 36688
imp 36689 89
imp 36690 89
imp 36197 36691
imp 36692 89
imp 36693 89
all 36694
imp 36695 89
spec 3489 5 5693
imp 5629 36293
imp 5630 196
imp 36699 89
imp 36698 36700
imp 36701 89
imp 36702 89
imp 32554 36703
imp 36704 89
imp 36705 89
imp 2967 36706
imp 36707 89
spec 36694 1 5693
mp 36698 5693 36306
mp 36699 36710 36666
intro 36711
mp 36702 36257 36712
intro 36713
mp 36705 36256 36714
intro 36715
mp 36708 36709 36716
intro 36717
mp 36696 36697 36718
intro 36719
mp 3491 36682 36720
intro 36721
mp 36617 5693 36722
intro 36723
mp 5630 36681 36724
intro 36725
dne 36726
mp 36617 5693 36727
intro 36728
gen 36729
mp 36170 36175 36730
intro 36731
dne 36732
mp 36614 5693 36733
intro 36734
gen 36735
mp 208 5693 36736
intro 36737
dne 36738
intro 36739
gen 36740
gen 36741
mp 2521 36613 36742
intro 36743
spec 893 1 5693
imp 3457 89
all 36746
imp 36747 89
imp 3072 89
all 36749
imp 34516 2322
imp 36751 89
imp 36752 89
all 36753
imp 36754 89
imp 36755 89
all 36756
imp 36757 89
spec 2331 17 5693
spec 36758 5 36759
imp 3161 2440
imp 36761 89
imp 36762 89
imp 1364 36763
imp 36764 89
imp 36765 89
all 36766
imp 36767 89
imp 36768 89
all 36769
imp 36770 89
imp 36771 89
all 36772
imp 36773 89
= 368 59
imp 36775 89
imp 3233 36776
imp 36777 89
imp 36778 89
imp 1235 36779
imp 36780 89
imp 36781 89
all 36782
imp 36783 89
imp 36784 89
all 36785
imp 36786 89
spec 36772 59 5693
imp 1242 5259
imp 36789 89
imp 36790 89
imp 753 36791
imp 36792 89
imp 36793 89
all 36794
imp 36795 89
imp 36796 89
all 36797
imp 36798 89
= 69 70
imp 36800 89
imp 2438 36801
imp 36802 89
imp 36803 89
imp 36799 36804
imp 36805 89
imp 36806 89
all 36807
imp 36808 89
spec 36785 5 5693
= 59 59
imp 36811 89
imp 3072 36812
imp 36813 89
imp 36814 89
imp 1678 36815
imp 36816 89
spec 36807 1 5693
mp 1678 5693 5693
mp 3072 5693 5693
mp 36811 36820 28943
intro 36821
mp 36814 36819 36822
intro 36823
mp 36817 36818 36824
intro 36825
mp 36809 36810 36826
intro 36827
mp 36787 36788 36828
intro 36829
mp 36774 5693 36830
intro 36831
gen 36832
mp 36750 36760 36833
intro 36834
dne 36835
mp 36748 5693 36836
intro 36837
gen 36838
mp 892 36745 36839
intro 36840
dne 36841
gen 36842
gen 36843
mp 2456 36744 36844
intro 36845
imp 2288 89
all 36847
imp 36848 89
= 236 18
imp 36849 36850
+ 2287 1
= 36852 51
imp 36853 89
all 36854
imp 36855 89
imp 36856 196
imp 36857 89
imp 36851 36858
imp 36859 89
imp 36860 89
all 36861
= 25 1164
imp 36863 89
all 36864
imp 36865 89
= 8 2287
imp 36866 36867
= 2290 17
imp 36869 89
all 36870
imp 36871 89
imp 36872 196
imp 36873 89
imp 36868 36874
imp 36875 89
imp 36876 89
all 36877
imp 36878 89
spec 1160 8 5693
spec 36879 51 36880
imp 36750 89
imp 816 196
= 2011 384
imp 1201 2088
imp 36885 89
imp 36886 89
imp 36884 36887
imp 36888 89
imp 36889 89
all 36890
imp 36891 89
imp 36892 89
all 36893
imp 36894 89
imp 36895 89
all 36896
imp 36897 89
imp 36898 89
all 36899
imp 36900 89
imp 122 36901
imp 36902 89
imp 36883 36903
imp 36904 89
imp 36905 89
all 36906
spec 2281 1 5693
spec 2280 5 36908
imp 2438 89
all 36910
imp 36911 89
spec 36910 1 5693
= 8964 2287
imp 2286 36914
imp 2294 1702
imp 36916 89
imp 36915 36917
imp 36918 89
imp 36919 36906
imp 36920 89
spec 3070 5 5693
mp 36919 5693 5693
mp 36905 36923 5693
intro 36924
mp 36921 36922 36925
intro 36926
mp 3072 36913 36927
intro 36928
mp 36912 5693 36929
intro 36930
gen 36931
mp 36907 36909 36932
intro 36933
dne 36934
mp 36882 5693 36935
intro 36936
gen 36937
mp 36862 36881 36938
intro 36939
dne 36940
gen 36941
gen 36942
mp 2332 36846 36943
intro 36944
= 911 17
imp 36946 89
all 36947
imp 36948 89
imp 36949 196
= 25 303
imp 36951 89
all 36952
imp 36953 89
= 1303 849
imp 2160 14153
imp 36956 89
imp 36957 89
imp 753 36958
imp 36959 89
imp 36960 89
all 36961
imp 36962 89
imp 36963 89
all 36964
imp 36965 89
imp 36966 1975
imp 36967 89
imp 36968 89
imp 36955 36969
imp 36970 89
imp 36971 89
all 36972
imp 36973 89
imp 36974 89
all 36975
imp 36976 89
imp 36977 89
all 36978
imp 36979 89
imp 36980 89
all 36981
imp 36982 89
imp 36954 36983
imp 36984 89
imp 36950 36985
imp 36986 89
imp 36987 89
all 36988
imp 36989 89
all 36990
imp 2281 36991
all 36992
imp 245 196
= 1303 0
imp 780 5798
imp 36996 89
imp 36997 89
imp 753 36998
imp 36999 89
imp 37000 89
all 37001
imp 37002 89
imp 37003 89
all 37004
imp 37005 89
imp 37006 1975
imp 37007 89
imp 37008 89
imp 36995 37009
imp 37010 89
imp 37011 89
all 37012
imp 37013 89
imp 37014 89
all 37015
imp 37016 89
imp 37017 89
all 37018
imp 37019 89
imp 37020 89
all 37021
imp 37022 89
imp 6003 37023
imp 37024 89
imp 36994 37025
imp 37026 89
imp 37027 89
all 37028
imp 37029 89
all 37030
ind 2281
imp 249 1162
imp 37006 1278
imp 37034 89
imp 37035 89
imp 25248 37036
imp 37037 89
imp 37038 89
all 37039
imp 37040 89
imp 37041 89
all 37042
imp 37043 89
imp 37044 89
all 37045
imp 37046 89
imp 37047 89
all 37048
imp 37049 89
imp 4421 37050
imp 37051 89
imp 37033 37052
imp 37053 89
spec 37028 0 5693
imp 249 37054
spec 1301 0 5693
spec 37056 1 37057
mp 249 37058 19729
mp 37054 37055 37059
intro 37060
mp 37030 5693 37061
intro 37062
imp 249 1501
imp 37006 2120
imp 37065 89
imp 37066 89
imp 25248 37067
imp 37068 89
imp 37069 89
all 37070
imp 37071 89
imp 37072 89
all 37073
imp 37074 89
imp 37075 89
all 37076
imp 37077 89
imp 37078 89
all 37079
imp 37080 89
imp 4421 37081
imp 37082 89
imp 37064 37083
imp 37084 89
spec 37028 51 5693
spec 1582 0 5693
subst 37085 0 1 19376 37087
mp 37085 37086 37088
intro 37089
mp 37030 5693 37090
intro 37091
mp 197 37063 37092
intro 37093
dne 37094
gen 37095
mp 37031 37032 37096
spec 203 1 5693
mp 197 37098 5693
= 2213 117
imp 37100 89
all 37101
imp 37102 89
imp 37103 196
= 2011 993
imp 2247 2088
imp 37106 89
imp 37107 89
imp 37105 37108
imp 37109 89
imp 37110 89
all 37111
imp 37112 89
imp 37113 89
all 37114
imp 37115 89
imp 37116 89
all 37117
imp 37118 89
imp 37119 89
all 37120
imp 37121 89
imp 21441 37122
imp 37123 89
imp 37104 37124
imp 37125 89
imp 37126 89
all 37127
imp 37128 89
imp 19046 196
= 1303 539
imp 2036 1975
imp 37132 89
imp 37133 89
imp 37131 37134
imp 37135 89
imp 37136 89
all 37137
imp 37138 89
imp 37139 89
all 37140
imp 37141 89
imp 37142 89
all 37143
imp 37144 89
imp 37145 89
all 37146
imp 37147 89
imp 34290 37148
imp 37149 89
imp 37130 37150
imp 37151 89
imp 37152 89
all 37153
imp 32979 196
= 1303 710
imp 1744 1975
imp 37157 89
imp 37158 89
imp 37156 37159
imp 37160 89
imp 37161 89
all 37162
imp 37163 89
imp 37164 89
all 37165
imp 37166 89
imp 37167 89
all 37168
imp 37169 89
imp 37170 89
all 37171
imp 37172 89
imp 26537 37173
imp 37174 89
imp 37155 37175
imp 37176 89
imp 37177 89
all 37178
imp 37179 89
spec 37180 1 5693
= 1884 132
imp 37182 89
all 37183
imp 37184 89
imp 37185 196
= 133 583
imp 37187 89
all 37188
imp 37189 89
= 1708 1067
imp 1925 2889
imp 37192 89
imp 37193 89
imp 37191 37194
imp 37195 89
imp 37196 89
all 37197
imp 37198 89
imp 37199 89
all 37200
imp 37201 89
imp 37202 89
all 37203
imp 37204 89
imp 37205 89
all 37206
imp 37207 89
imp 37190 37208
imp 37209 89
imp 37186 37210
imp 37211 89
imp 37212 89
all 37213
imp 37214 89
= 1174 303
imp 37216 89
all 37217
imp 37218 89
imp 37219 196
= 2152 710
imp 1744 2191
imp 37222 89
imp 37223 89
imp 37221 37224
imp 37225 89
imp 37226 89
all 37227
imp 37228 89
imp 37229 89
all 37230
imp 37231 89
imp 37232 89
all 37233
imp 37234 89
imp 37235 89
all 37236
imp 37237 89
imp 3250 37238
imp 37239 89
imp 37220 37240
imp 37241 89
imp 37242 89
all 37243
imp 31122 89
all 37245
imp 37246 89
spec 37247 6 5693
= 15067 384
imp 37249 89
all 37250
imp 37251 89
imp 37252 196
= 2383 1313
imp 28631 3259
imp 37255 89
imp 37256 89
imp 37254 37257
imp 37258 89
imp 37259 89
all 37260
imp 37261 89
imp 37262 89
all 37263
imp 37264 89
imp 37265 89
all 37266
imp 37267 89
imp 37268 89
all 37269
imp 37270 89
imp 21855 37271
imp 37272 89
imp 37253 37273
imp 37274 89
imp 37275 89
all 37276
imp 37277 89
imp 37185 221
imp 1779 1932
imp 37280 89
imp 37281 89
imp 1925 37282
imp 37283 89
imp 37284 89
imp 37191 37285
imp 37286 89
imp 37287 89
all 37288
imp 37289 89
imp 37290 89
all 37291
imp 37292 89
imp 37293 89
all 37294
imp 37295 89
imp 37296 89
all 37297
imp 37298 89
imp 37190 37299
imp 37300 89
imp 37279 37301
imp 37302 89
spec 37276 8 5693
= 15067 5
imp 37305 89
all 37306
imp 37307 89
= 18 0
imp 37308 37309
= 8 849
imp 37311 89
all 37312
imp 37313 89
= 1164 1313
* 59 2357
= 37316 17
imp 37317 89
imp 1269 37318
imp 37319 89
imp 37320 89
imp 1235 37321
imp 37322 89
imp 37323 89
imp 28631 37324
imp 37325 89
imp 37326 89
imp 37315 37327
imp 37328 89
imp 37329 89
all 37330
imp 37331 89
imp 37332 89
all 37333
imp 37334 89
imp 37335 89
all 37336
imp 37337 89
imp 37338 89
all 37339
imp 37340 89
imp 37314 37341
imp 37342 89
imp 37310 37343
imp 37344 89
subst 6220 117 173 5693 6378
= 1174 117
imp 37347 89
all 37348
imp 37349 89
imp 37350 1702
= 2011 710
imp 1744 2063
imp 37353 89
imp 37354 89
imp 37352 37355
imp 37356 89
imp 37357 89
all 37358
imp 37359 89
imp 37360 89
all 37361
imp 37362 89
imp 37363 89
all 37364
imp 37365 89
imp 37366 89
all 37367
imp 37368 89
imp 20285 37369
imp 37370 89
imp 37351 37371
imp 37372 89
imp 35574 2499
imp 4073 3011
imp 37375 89
imp 37376 89
imp 35580 37377
imp 37378 89
imp 37379 89
all 37380
imp 37381 89
imp 37382 89
all 37383
imp 37384 89
imp 37385 89
all 37386
imp 37387 89
imp 37388 89
all 37389
imp 37390 89
imp 35579 37391
imp 37392 89
imp 37374 37393
imp 37394 89
= 4039 581
imp 37396 89
all 37397
imp 37398 89
imp 37399 196
= 1819 799
imp 4073 1862
imp 37402 89
imp 37403 89
imp 37401 37404
imp 37405 89
imp 37406 89
all 37407
imp 37408 89
imp 37409 89
all 37410
imp 37411 89
imp 37412 89
all 37413
imp 37414 89
imp 37415 89
all 37416
imp 37417 89
imp 34548 37418
imp 37419 89
imp 37400 37420
imp 37421 89
= 15067 581
imp 37423 89
all 37424
imp 37425 89
imp 37426 6000
= 582 849
imp 37428 89
all 37429
imp 37430 89
= 1819 1313
* 59 6204
= 37433 17
imp 37434 89
imp 1269 37435
imp 37436 89
imp 37437 89
imp 1855 37438
imp 37439 89
imp 37440 89
imp 28631 37441
imp 37442 89
imp 37443 89
imp 37432 37444
imp 37445 89
imp 37446 89
all 37447
imp 37448 89
imp 37449 89
all 37450
imp 37451 89
imp 37452 89
all 37453
imp 37454 89
imp 37455 89
all 37456
imp 37457 89
imp 37431 37458
imp 37459 89
imp 37427 37460
imp 37461 89
imp 37422 37462
imp 37395 37463
= 1367 384
imp 37465 89
all 37466
imp 37467 89
imp 37468 1702
= 2378 539
imp 37470 89
all 37471
imp 37472 89
= 2383 1166
imp 1417 2411
imp 37475 89
imp 37476 89
imp 37474 37477
imp 37478 89
imp 37479 89
all 37480
imp 37481 89
imp 37482 89
all 37483
imp 37484 89
imp 37485 89
all 37486
imp 37487 89
imp 37488 89
all 37489
imp 37490 89
imp 37473 37491
imp 37492 89
imp 37469 37493
imp 37494 89
= 1367 583
imp 37496 89
all 37497
imp 37498 89
imp 37499 196
= 25761 1166
imp 1417 25812
imp 37502 89
imp 37503 89
imp 37501 37504
imp 37505 89
imp 37506 89
all 37507
imp 37508 89
imp 37509 89
all 37510
imp 37511 89
imp 37512 89
all 37513
imp 37514 89
imp 37515 89
all 37516
imp 37517 89
imp 34590 37518
imp 37519 89
imp 37500 37520
imp 37521 89
= 15072 583
imp 37523 89
all 37524
imp 37525 89
imp 37526 221
= 1174 993
imp 37528 89
all 37529
imp 37530 89
= 25761 1752
imp 25809 1932
imp 37533 89
imp 37534 89
imp 28714 37535
imp 37536 89
imp 37537 89
imp 37532 37538
imp 37539 89
imp 37540 89
all 37541
imp 37542 89
imp 37543 89
all 37544
imp 37545 89
imp 37546 89
all 37547
imp 37548 89
imp 37549 89
all 37550
imp 37551 89
imp 37531 37552
imp 37553 89
imp 37527 37554
imp 37555 89
imp 37522 37556
imp 37495 37557
all 37558
imp 25406 1702
= 118 710
imp 37561 89
all 37562
imp 37563 89
= 2011 1305
imp 26274 2063
imp 37566 89
imp 37567 89
imp 37565 37568
imp 37569 89
imp 37570 89
all 37571
imp 37572 89
imp 37573 89
all 37574
imp 37575 89
imp 37576 89
all 37577
imp 37578 89
imp 37579 89
all 37580
imp 37581 89
imp 37564 37582
imp 37583 89
imp 37560 37584
imp 37585 89
= 22371 303
imp 37587 89
all 37588
imp 37589 89
imp 37590 196
= 2152 1305
imp 26274 2191
imp 37593 89
imp 37594 89
imp 37592 37595
imp 37596 89
imp 37597 89
all 37598
imp 37599 89
imp 37600 89
all 37601
imp 37602 89
imp 37603 89
all 37604
imp 37605 89
imp 37606 89
all 37607
imp 37608 89
imp 3501 37609
imp 37610 89
imp 37591 37611
imp 37612 89
= 15125 303
imp 37614 89
all 37615
imp 37616 89
imp 37617 221
= 2152 1717
imp 29797 2250
imp 37620 89
imp 37621 89
imp 37619 37622
imp 37623 89
imp 37624 89
all 37625
imp 37626 89
imp 37627 89
all 37628
imp 37629 89
imp 37630 89
all 37631
imp 37632 89
imp 37633 89
all 37634
imp 37635 89
imp 3531 37636
imp 37637 89
imp 37618 37638
imp 37639 89
imp 37613 37640
imp 37586 37641
all 37642
all 37643
spec 2276 132 5693
spec 37644 17 37645
spec 37559 5 37646
spec 37464 1 37647
mp 37373 37648 5693
mp 37242 37649 5693
subst 37345 173 117 37346 37650
mp 37303 37304 37651
intro 37652
mp 37278 5693 37653
intro 37654
gen 37655
mp 37244 37248 37656
intro 37657
dne 37658
mp 37215 5693 37659
intro 37660
gen 37661
mp 37154 37181 37662
intro 37663
dne 37664
mp 37129 5693 37665
intro 37666
gen 37667
mp 201 37099 37668
intro 37669
dne 37670
mp 36990 5693 37671
intro 37672
+ 761 1
= 37674 5
imp 37675 89
all 37676
imp 37677 89
imp 37678 1501
= 1164 583
= 1174 6707
imp 37681 89
all 37682
imp 37683 89
+ 6712 384
= 17 37685
imp 37686 89
all 37687
imp 37688 89
imp 37689 89
imp 37684 37690
imp 37691 89
imp 37692 89
imp 22868 37693
imp 37694 89
imp 37695 89
imp 753 37696
imp 37697 89
imp 37698 89
all 37699
imp 37700 89
imp 37701 89
all 37702
imp 37703 89
imp 37704 2120
imp 37705 89
imp 37706 89
imp 37680 37707
imp 37708 89
imp 37709 89
all 37710
imp 37711 89
imp 37712 89
all 37713
imp 37714 89
imp 37715 89
all 37716
imp 37717 89
imp 37718 89
all 37719
imp 37720 89
imp 3574 37721
imp 37722 89
imp 37679 37723
imp 37724 89
spec 36988 51 5693
= 911 5
imp 37727 89
all 37728
imp 37729 89
imp 37730 1501
= 8 303
imp 37732 89
all 37733
imp 37734 89
= 1164 849
imp 36966 2120
imp 37737 89
imp 37738 89
imp 37736 37739
imp 37740 89
imp 37741 89
all 37742
imp 37743 89
imp 37744 89
all 37745
imp 37746 89
imp 37747 89
all 37748
imp 37749 89
imp 37750 89
all 37751
imp 37752 89
imp 37735 37753
imp 37754 89
imp 37731 37755
imp 37756 89
spec 1582 6 5693
subst 37757 0 1 19376 37758
mp 37725 37726 37759
intro 37760
mp 36990 5693 37761
intro 37762
mp 197 37673 37763
intro 37764
dne 37765
gen 37766
intro 37767
gen 37768
mp 36993 37097 37769
mp 2282 36945 37770
intro 37771
= 17 117
imp 37773 89
spec 32027 117 32028
mp 2010 37775 28872
subst 4547 17 117 5693 6497
mp 13806 5693 37777
intro 37778
mp 37774 37776 37779
imp 1888 37309
imp 1855 37321
imp 37782 89
imp 37783 89
imp 1925 37784
imp 37785 89
imp 37786 89
imp 1890 37787
imp 37788 89
imp 37789 89
all 37790
imp 37791 89
imp 37792 89
all 37793
imp 37794 89
imp 37795 89
all 37796
imp 37797 89
imp 37798 89
all 37799
imp 37800 89
imp 587 37801
imp 37802 89
imp 37781 37803
imp 37804 89
imp 1813 1702
imp 1855 1785
imp 37807 89
imp 37808 89
imp 1744 37809
imp 37810 89
imp 37811 89
imp 1820 37812
imp 37813 89
imp 37814 89
all 37815
imp 37816 89
imp 37817 89
all 37818
imp 37819 89
imp 37820 89
all 37821
imp 37822 89
imp 37823 89
all 37824
imp 37825 89
imp 1818 37826
imp 37827 89
imp 37806 37828
imp 37829 89
+ 581 5
= 37831 384
imp 4043 3467
imp 4073 34997
imp 37834 89
imp 37835 89
imp 4049 37836
imp 37837 89
imp 37838 89
all 37839
imp 37840 89
imp 37841 89
all 37842
imp 37843 89
imp 37844 89
all 37845
imp 37846 89
imp 37847 89
all 37848
imp 37849 89
imp 4048 37850
imp 37851 89
imp 37833 37852
imp 37853 89
= 4039 583
imp 37855 89
all 37856
imp 37857 89
imp 37858 196
= 25761 799
imp 4073 25812
imp 37861 89
imp 37862 89
imp 37860 37863
imp 37864 89
imp 37865 89
all 37866
imp 37867 89
imp 37868 89
all 37869
imp 37870 89
imp 37871 89
all 37872
imp 37873 89
imp 37874 89
all 37875
imp 37876 89
imp 17833 37877
imp 37878 89
imp 37859 37879
imp 37880 89
imp 28601 20853
* 59 22730
= 37883 17
imp 37884 89
imp 1269 37885
imp 37886 89
imp 37887 89
imp 25809 37888
imp 37889 89
imp 37890 89
imp 28631 37891
imp 37892 89
imp 37893 89
imp 28607 37894
imp 37895 89
imp 37896 89
all 37897
imp 37898 89
imp 37899 89
all 37900
imp 37901 89
imp 37902 89
all 37903
imp 37904 89
imp 37905 89
all 37906
imp 37907 89
imp 28606 37908
imp 37909 89
imp 37882 37910
imp 37911 89
imp 37881 37912
imp 37854 37913
imp 37832 37914
+ 583 17
= 37916 532
= 1367 849
imp 37918 89
all 37919
imp 37920 89
imp 37921 196
= 4195 1166
imp 1417 25906
imp 37924 89
imp 37925 89
imp 37923 37926
imp 37927 89
imp 37928 89
all 37929
imp 37930 89
imp 37931 89
all 37932
imp 37933 89
imp 37934 89
all 37935
imp 37936 89
imp 37937 89
all 37938
imp 37939 89
imp 17853 37940
imp 37941 89
imp 37922 37942
imp 37943 89
= 15072 849
imp 37945 89
all 37946
imp 37947 89
imp 37948 221
= 4039 993
imp 37950 89
all 37951
imp 37952 89
= 4195 1752
imp 4232 1932
imp 37955 89
imp 37956 89
imp 28714 37957
imp 37958 89
imp 37959 89
imp 37954 37960
imp 37961 89
imp 37962 89
all 37963
imp 37964 89
imp 37965 89
all 37966
imp 37967 89
imp 37968 89
all 37969
imp 37970 89
imp 37971 89
all 37972
imp 37973 89
imp 37953 37974
imp 37975 89
imp 37949 37976
imp 37977 89
imp 37944 37978
imp 26795 37979
imp 37917 37980
all 37981
+ 849 17
= 37983 539
= 22371 993
imp 37985 89
all 37986
imp 37987 89
imp 37988 196
= 1367 710
imp 37990 89
all 37991
imp 37992 89
= 22906 1305
imp 26274 25336
imp 37995 89
imp 37996 89
imp 37994 37997
imp 37998 89
imp 37999 89
all 38000
imp 38001 89
imp 38002 89
all 38003
imp 38004 89
imp 38005 89
all 38006
imp 38007 89
imp 38008 89
all 38009
imp 38010 89
imp 37993 38011
imp 38012 89
imp 37989 38013
imp 38014 89
= 15125 993
imp 38016 89
all 38017
imp 38018 89
imp 38019 221
= 22906 1717
imp 22925 1932
imp 38022 89
imp 38023 89
imp 29797 38024
imp 38025 89
imp 38026 89
imp 38021 38027
imp 38028 89
imp 38029 89
all 38030
imp 38031 89
imp 38032 89
all 38033
imp 38034 89
imp 38035 89
all 38036
imp 38037 89
imp 38038 89
all 38039
imp 38040 89
imp 22362 38041
imp 38042 89
imp 38020 38043
imp 38044 89
imp 38015 38045
imp 35669 38046
imp 37984 38047
all 38048
all 38049
= 1696 710
= 6526 132
imp 38052 89
all 38053
imp 38054 89
imp 38055 1702
= 133 799
imp 38057 89
all 38058
imp 38059 89
= 1708 1426
imp 26344 1788
imp 38062 89
imp 38063 89
imp 38061 38064
imp 38065 89
imp 38066 89
all 38067
imp 38068 89
imp 38069 89
all 38070
imp 38071 89
imp 38072 89
all 38073
imp 38074 89
imp 38075 89
all 38076
imp 38077 89
imp 38060 38078
imp 38079 89
imp 38056 38080
imp 38081 89
= 6526 581
imp 38083 89
all 38084
imp 38085 89
imp 38086 196
= 582 799
imp 38088 89
all 38089
imp 38090 89
= 1819 1426
imp 26344 1862
imp 38093 89
imp 38094 89
imp 38092 38095
imp 38096 89
imp 38097 89
all 38098
imp 38099 89
imp 38100 89
all 38101
imp 38102 89
imp 38103 89
all 38104
imp 38105 89
imp 38106 89
all 38107
imp 38108 89
imp 38091 38109
imp 38110 89
imp 38087 38111
imp 38112 89
= 29388 581
imp 38114 89
all 38115
imp 38116 89
imp 38117 221
= 582 1313
imp 38119 89
all 38120
imp 38121 89
= 1819 1427
imp 29422 1935
imp 38124 89
imp 38125 89
imp 38123 38126
imp 38127 89
imp 38128 89
all 38129
imp 38130 89
imp 38131 89
all 38132
imp 38133 89
imp 38134 89
all 38135
imp 38136 89
imp 38137 89
all 38138
imp 38139 89
imp 38122 38140
imp 38141 89
imp 38118 38142
imp 38143 89
imp 38113 38144
imp 38082 38145
imp 38051 38146
all 38147
all 38148
all 38149
spec 1963 132 5693
spec 38150 117 38151
spec 38050 1 38152
spec 37982 17 38153
spec 37915 5 38154
mp 2148 38155 5693
mp 28550 38156 5693
mp 37830 38157 5693
mp 37805 5693 38158
intro 38159
gen 38160
mp 2150 37780 38161
intro 38162
dne 38163
mp 2271 5693 38164
intro 38165
= 1 18
= 13 51
imp 32972 1501
= 2011 532
imp 2060 1558
imp 38171 89
imp 38172 89
imp 1340 38173
imp 38174 89
imp 38175 89
imp 38170 38176
imp 38177 89
imp 38178 89
all 38179
imp 38180 89
imp 38181 89
all 38182
imp 38183 89
imp 38184 89
all 38185
imp 38186 89
imp 38187 89
all 38188
imp 38189 89
imp 19249 38190
imp 38191 89
imp 38169 38192
imp 38193 89
imp 32972 1702
imp 1340 2063
imp 38196 89
imp 38197 89
imp 38170 38198
imp 38199 89
imp 38200 89
all 38201
imp 38202 89
imp 38203 89
all 38204
imp 38205 89
imp 38206 89
all 38207
imp 38208 89
imp 38209 89
all 38210
imp 38211 89
imp 19249 38212
imp 38213 89
imp 38195 38214
imp 38215 89
= 582 132
imp 38217 89
all 38218
imp 38219 89
imp 38220 2499
= 1708 539
imp 2036 3011
imp 38223 89
imp 38224 89
imp 38222 38225
imp 38226 89
imp 38227 89
all 38228
imp 38229 89
imp 38230 89
all 38231
imp 38232 89
imp 38233 89
all 38234
imp 38235 89
imp 38236 89
all 38237
imp 38238 89
imp 19253 38239
imp 38240 89
imp 38221 38241
imp 38242 89
imp 38220 196
imp 2036 2889
imp 38245 89
imp 38246 89
imp 38222 38247
imp 38248 89
imp 38249 89
all 38250
imp 38251 89
imp 38252 89
all 38253
imp 38254 89
imp 38255 89
all 38256
imp 38257 89
imp 38258 89
all 38259
imp 38260 89
imp 19253 38261
imp 38262 89
imp 38244 38263
imp 38264 89
imp 38265 2496
imp 38243 38266
= 1174 384
imp 38268 89
all 38269
imp 38270 89
imp 38271 1702
= 2383 710
imp 1744 2411
imp 38274 89
imp 38275 89
imp 38273 38276
imp 38277 89
imp 38278 89
all 38279
imp 38280 89
imp 38281 89
all 38282
imp 38283 89
imp 38284 89
all 38285
imp 38286 89
imp 38287 89
all 38288
imp 38289 89
imp 19263 38290
imp 38291 89
imp 38272 38292
imp 38293 89
imp 38271 196
imp 1744 3259
imp 38296 89
imp 38297 89
imp 38273 38298
imp 38299 89
imp 38300 89
all 38301
imp 38302 89
imp 38303 89
all 38304
imp 38305 89
imp 38306 89
all 38307
imp 38308 89
imp 38309 89
all 38310
imp 38311 89
imp 19263 38312
imp 38313 89
imp 38295 38314
imp 38315 89
imp 38316 109
imp 38294 38317
all 38318
imp 26026 1702
= 118 532
imp 38321 89
all 38322
imp 38323 89
= 2011 799
imp 4073 2063
imp 38326 89
imp 38327 89
imp 38325 38328
imp 38329 89
imp 38330 89
all 38331
imp 38332 89
imp 38333 89
all 38334
imp 38335 89
imp 38336 89
all 38337
imp 38338 89
imp 38339 89
all 38340
imp 38341 89
imp 38324 38342
imp 38343 89
imp 38320 38344
imp 38345 89
imp 26026 196
imp 4073 2088
imp 38348 89
imp 38349 89
imp 38325 38350
imp 38351 89
imp 38352 89
all 38353
imp 38354 89
imp 38355 89
all 38356
imp 38357 89
imp 38358 89
all 38359
imp 38360 89
imp 38361 89
all 38362
imp 38363 89
imp 38324 38364
imp 38365 89
imp 38347 38366
imp 38367 89
imp 38368 109
imp 38346 38369
all 38370
all 38371
spec 2114 17 5693
spec 38372 17 38373
spec 38319 5 38374
spec 38267 51 38375
subst 3032 117 17 5693 5693
mp 38216 38376 38377
spec 2141 17 5693
mp 38194 38378 38379
subst 4574 5 51 38380 6445
imp 1883 196
imp 1813 38382
spec 31125 173 31126
spec 38383 1 38384
subst 6220 117 17 5693 6378
spec 97 173 5693
subst 20592 17 117 38386 38387
mp 2146 38385 38388
mp 2212 38389 5693
subst 4378 1 0 38390 6521
subst 17145 0 1 38391 6565
subst 38168 51 5 38381 38392
subst 38167 8 51 38393 19476
imp 20592 1501
= 1819 132
imp 1855 1558
imp 38397 89
imp 38398 89
imp 1528 38399
imp 38400 89
imp 38401 89
imp 38396 38402
imp 38403 89
imp 38404 89
all 38405
imp 38406 89
imp 38407 89
all 38408
imp 38409 89
imp 38410 89
all 38411
imp 38412 89
imp 38413 89
all 38414
imp 38415 89
imp 17366 38416
imp 38417 89
imp 38395 38418
imp 38419 89
= 303 198
subst 38421 17 117 38386 28778
spec 2141 173 5693
subst 38420 173 303 38422 38423
subst 28572 51 8 38394 38424
mp 2271 5693 38425
intro 38426
mp 17823 38166 38427
intro 38428
dne 38429
mp 2271 5693 38430
intro 38431
= 13 0
imp 655 20459
imp 1701 38434
imp 113 4194
imp 31099 38436
all 38437
spec 130 303 5693
spec 38438 17 38439
spec 38435 173 38440
mp 2005 38441 5693
mp 19186 38442 22639
mp 2146 38385 38443
mp 2212 38444 5693
subst 4378 1 0 38445 6521
subst 5888 0 1 38446 6489
subst 38433 0 5 31131 38447
subst 38167 8 0 38448 19476
imp 14788 1162
imp 1925 1278
imp 38451 89
imp 38452 89
imp 28751 38453
imp 38454 89
imp 38455 89
all 38456
imp 38457 89
imp 38458 89
all 38459
imp 38460 89
imp 38461 89
all 38462
imp 38463 89
imp 38464 89
all 38465
imp 38466 89
imp 28750 38467
imp 38468 89
imp 38450 38469
imp 38470 89
imp 14788 38471
spec 1301 303 5693
spec 38472 173 38473
mp 2217 38474 31176
subst 28572 0 8 38449 38475
mp 2271 5693 38476
intro 38477
mp 28867 38432 38478
intro 38479
dne 38480
intro 38481
intro 38482
gen 38483
gen 38484
gen 38485
gen 38486
mp 2277 37772 38487
intro 38488
imp 19128 1501
= 25 17
imp 38491 89
all 38492
imp 38493 89
= 1303 384
imp 1364 1558
imp 38496 89
imp 38497 89
imp 1201 38498
imp 38499 89
imp 38500 89
imp 38495 38501
imp 38502 89
imp 38503 89
all 38504
imp 38505 89
imp 38506 89
all 38507
imp 38508 89
imp 38509 89
all 38510
imp 38511 89
imp 38512 89
all 38513
imp 38514 89
imp 38494 38515
imp 38516 89
imp 38490 38517
imp 38518 89
* 52 51
= 38520 1
= 10697 5
= 11833 17
= 1553 5
imp 38524 38194
imp 1611 38525
imp 1678 38526
imp 1678 38527
imp 38523 38528
= 11835 117
imp 38220 1501
imp 1779 1558
imp 38532 89
imp 38533 89
imp 2036 38534
imp 38535 89
imp 38536 89
imp 38222 38537
imp 38538 89
imp 38539 89
all 38540
imp 38541 89
imp 38542 89
all 38543
imp 38544 89
imp 38545 89
all 38546
imp 38547 89
imp 38548 89
all 38549
imp 38550 89
imp 19253 38551
imp 38552 89
imp 38531 38553
imp 38554 89
imp 1554 38555
imp 1611 38556
imp 2356 38557
imp 36799 38558
imp 38530 38559
all 38560
= 3303 132
imp 38271 1501
imp 2408 1558
imp 38564 89
imp 38565 89
imp 1744 38566
imp 38567 89
imp 38568 89
imp 38273 38569
imp 38570 89
imp 38571 89
all 38572
imp 38573 89
imp 38574 89
all 38575
imp 38576 89
imp 38577 89
all 38578
imp 38579 89
imp 38580 89
all 38581
imp 38582 89
imp 19263 38583
imp 38584 89
imp 38563 38585
imp 38586 89
imp 1554 38587
imp 1611 38588
imp 1235 38589
imp 1528 38590
imp 38562 38591
all 38592
all 38593
= 4039 532
imp 38595 89
all 38596
imp 38597 89
imp 38598 1501
= 1379 799
imp 1454 1558
imp 38601 89
imp 38602 89
imp 4073 38603
imp 38604 89
imp 38605 89
imp 38600 38606
imp 38607 89
imp 38608 89
all 38609
imp 38610 89
imp 38611 89
all 38612
imp 38613 89
imp 38614 89
all 38615
imp 38616 89
imp 38617 89
all 38618
imp 38619 89
imp 21023 38620
imp 38621 89
imp 38599 38622
imp 38623 89
imp 1554 38624
imp 1269 38625
imp 1364 38626
imp 1201 38627
imp 38495 38628
all 38629
all 38630
all 38631
= 1367 539
imp 38633 89
all 38634
imp 38635 89
imp 38636 1372
= 3106 1166
imp 3131 1460
imp 38639 89
imp 38640 89
imp 1417 38641
imp 38642 89
imp 38643 89
imp 38638 38644
imp 38645 89
imp 38646 89
all 38647
imp 38648 89
imp 38649 89
all 38650
imp 38651 89
imp 38652 89
all 38653
imp 38654 89
imp 38655 89
all 38656
imp 38657 89
imp 21033 38658
imp 38659 89
imp 38637 38660
imp 38661 89
imp 1366 38662
imp 1269 38663
imp 2060 38664
imp 1340 38665
imp 38170 38666
all 38667
all 38668
all 38669
all 38670
imp 35532 1372
imp 26274 1463
imp 38673 89
imp 38674 89
imp 35538 38675
imp 38676 89
imp 38677 89
all 38678
imp 38679 89
imp 38680 89
all 38681
imp 38682 89
imp 38683 89
all 38684
imp 38685 89
imp 38686 89
all 38687
imp 38688 89
imp 35537 38689
imp 38690 89
imp 38672 38691
imp 38692 89
imp 1366 38693
imp 1269 38694
imp 1364 38695
imp 2036 38696
imp 37131 38697
all 38698
all 38699
all 38700
all 38701
all 38702
spec 1495 5 5693
spec 38703 5 38704
spec 38671 51 38705
spec 38632 0 38706
spec 38594 1 38707
spec 38561 1 38708
spec 38529 51 38709
mp 38522 38710 15762
mp 848 38711 5693
mp 848 38712 5693
mp 792 38713 5693
* 27286 51
= 38715 1
= 38715 52
refl 38520
law 38718
subst 38717 52 1 27711 38719
subst 38716 52 1 27711 38720
mp 38521 38714 38721
mp 38519 5693 38722
intro 38723
gen 38724
mp 892 36745 38725
intro 38726
dne 38727
gen 38728
mp 2142 38489 38729
intro 38730
= 532 384
* 532 198
* 384 198
= 38733 38734
* 539 198
= 38736 38733
= 539 532
imp 38737 38738
* 710 198
= 38740 226
= 710 5
imp 38741 38742
all 38743
spec 234 532 5693
spec 38744 384 38745
spec 38739 1 38746
= 16406 4773
* 539 368
= 38749 1
* 384 69
* 69 384
* 368 532
= 38753 1
* 532 368
= 1 38755
= 38755 1
= 38755 4773
refl 38751
law 38759
subst 38758 69 24594 27246 38760
subst 38757 28999 28985 29145 38761
subst 38756 38751 28985 38762 38760
= 38753 16467
refl 38752
law 38765
subst 38764 69 24594 27246 38766
subst 38754 29204 28985 29250 38767
subst 38754 28985 38751 38763 38768
= 1 38753
imp 26314 6244
imp 23096 29428
imp 38772 89
imp 38773 89
imp 26344 38774
imp 38775 89
imp 38776 89
imp 26320 38777
imp 38778 89
imp 38779 89
all 38780
imp 38781 89
imp 38782 89
all 38783
imp 38784 89
imp 38785 89
all 38786
imp 38787 89
imp 38788 89
all 38789
imp 38790 89
imp 26319 38791
imp 38792 89
imp 38771 38793
imp 38794 89
imp 26810 17629
imp 23262 29500
imp 38797 89
imp 38798 89
imp 26409 38799
imp 38800 89
imp 38801 89
imp 26816 38802
imp 38803 89
imp 38804 89
all 38805
imp 38806 89
imp 38807 89
all 38808
imp 38809 89
imp 38810 89
all 38811
imp 38812 89
imp 38813 89
all 38814
imp 38815 89
imp 26815 38816
imp 38817 89
imp 38796 38818
imp 38819 89
* 258 532
= 38821 132
imp 28884 38822
imp 30203 38823
imp 30381 38824
imp 30357 38825
imp 38820 38826
imp 26872 8249
imp 26937 29623
imp 38829 89
imp 38830 89
imp 26913 38831
imp 38832 89
imp 38833 89
imp 26879 38834
imp 38835 89
imp 38836 89
all 38837
imp 38838 89
imp 38839 89
all 38840
imp 38841 89
imp 38842 89
all 38843
imp 38844 89
imp 38845 89
all 38846
imp 38847 89
imp 26877 38848
imp 38849 89
imp 38828 38850
imp 38851 89
= 29676 384
imp 28434 38853
imp 1454 38854
imp 30439 38855
imp 30415 38856
imp 38852 38857
all 38858
imp 26982 29689
imp 27047 29761
imp 38861 89
imp 38862 89
imp 27023 38863
imp 38864 89
imp 38865 89
imp 26989 38866
imp 38867 89
imp 38868 89
all 38869
imp 38870 89
imp 38871 89
all 38872
imp 38873 89
imp 38874 89
all 38875
imp 38876 89
imp 38877 89
all 38878
imp 38879 89
imp 26987 38880
imp 38881 89
imp 38860 38882
imp 38883 89
imp 3131 29798
imp 26274 38885
imp 30473 38886
imp 38884 38887
all 38888
all 38889
imp 30484 29810
imp 30517 29883
imp 38892 89
imp 38893 89
imp 27133 38894
imp 38895 89
imp 38896 89
imp 30493 38897
imp 38898 89
imp 38899 89
all 38900
imp 38901 89
imp 38902 89
all 38903
imp 38904 89
imp 38905 89
all 38906
imp 38907 89
imp 38908 89
all 38909
imp 38910 89
imp 30491 38911
imp 38912 89
imp 38891 38913
imp 38914 89
imp 23096 29908
imp 26344 38916
imp 26320 38917
imp 38915 38918
all 38919
all 38920
all 38921
spec 30658 384 30735
spec 38922 132 38923
spec 38890 117 38924
spec 38859 17 38925
spec 38827 5 38926
mp 38795 38927 5693
mp 30306 38928 5693
mp 30203 38929 5693
mp 2036 38930 5693
mp 1235 38931 5693
subst 38770 38752 117 38932 38766
subst 6394 38752 38751 38769 38933
subst 30864 117 38751 38934 30745
subst 27250 27243 27214 30865 27248
= 38749 16406
* 532 69
refl 38938
law 38939
subst 38937 69 24594 27246 38940
subst 38750 27321 27214 27367 38941
subst 38750 27214 27243 38936 38942
subst 38750 27243 38751 38935 38943
subst 38748 69 198 5693 38944
mp 38735 38747 38945
mp 38732 5693 38946
intro 38947
gen 38948
mp 28896 28947 38949
intro 38950
dne 38951
mp 13964 5693 38952
intro 38953
gen 38954
mp 26593 26594 38955
intro 38956
dne 38957
mp 13963 5693 38958
intro 38959
gen 38960
mp 28886 28887 38961
intro 38962
dne 38963
mp 13806 5693 38964
intro 38965
gen 38966
mp 28886 28887 38967
intro 38968
dne 38969
mp 37 5693 38970
intro 38971
gen 38972
mp 2009 28872 38973
intro 38974
dne 38975
mp 109 5693 38976
intro 38977
spec 31095 1 31127
mp 2005 38979 5693
mp 2109 38980 5693
subst 4378 1 0 38981 6521
subst 2496 0 1 38982 31130
mp 109 5693 38983
intro 38984
mp 28867 38978 38985
intro 38986
dne 38987
intro 38988
intro 38989
gen 38990
gen 38991
gen 38992
gen 38993
mp 2115 38731 38994
intro 38995
mp 1972 5693 5693
intro 38997
intro 38998
mp 1995 5693 38999
intro 39000
dne 39001
mp 1971 39002 5693
intro 39003
intro 39004
gen 39005
gen 39006
gen 39007
mp 2001 38996 39008
intro 39009
imp 1625 249
all 39011
imp 1966 39012
all 39013
imp 1611 249
all 39015
ind 1966
spec 1613 1 5693
mp 1611 39018 5693
subst 4378 1 51 39019 6521
subst 249 51 1 39020 17154
intro 39021
gen 39022
mp 39016 39017 39023
= 174 993
imp 39025 89
all 39026
imp 39027 89
imp 39028 777
all 39029
all 39030
imp 39031 5188
imp 39032 89
imp 39033 89
imp 753 39034
imp 39035 89
imp 39036 89
all 39037
imp 39038 89
imp 39039 89
all 39040
imp 39041 89
= 5 308
imp 39043 89
imp 1269 39044
imp 39045 89
imp 39046 89
all 39047
imp 39048 89
imp 39042 39049
spec 1653 5 5693
spec 39050 1 39051
mp 1625 39052 5693
subst 4574 5 1644 5693 6445
= 236 588
imp 39055 89
all 39056
imp 39057 89
imp 249 39058
imp 17362 39059
spec 256 173 5693
spec 39060 1 39061
mp 17358 39062 25993
imp 1269 249
spec 39064 1 5693
mp 1643 39065 5693
mp 249 39063 39066
subst 249 1644 5 39054 39067
intro 39068
mp 1645 5693 5693
intro 39070
intro 39071
mp 1647 5693 39072
intro 39073
dne 39074
mp 1645 39069 39075
intro 39076
mp 1643 5693 5693
intro 39078
intro 39079
mp 1647 5693 39080
intro 39081
dne 39082
mp 1643 39077 39083
intro 39084
mp 1648 39085 5693
mp 245 5693 39086
intro 39087
gen 39088
mp 1650 39053 39089
intro 39090
dne 39091
intro 39092
gen 39093
intro 39094
gen 39095
mp 39014 39024 39096
mp 1967 39010 39097
intro 39098
imp 28601 37309
imp 25809 37321
imp 39101 89
imp 39102 89
imp 28631 39103
imp 39104 89
imp 39105 89
imp 28607 39106
imp 39107 89
imp 39108 89
all 39109
imp 39110 89
imp 39111 89
all 39112
imp 39113 89
imp 39114 89
all 39115
imp 39116 89
imp 39117 89
all 39118
imp 39119 89
imp 28606 39120
imp 39121 89
imp 39100 39122
imp 39123 89
imp 37948 24565
* 59 3084
= 39126 17
imp 39127 89
imp 1269 39128
imp 39129 89
imp 39130 89
imp 4232 39131
imp 39132 89
imp 39133 89
imp 28714 39134
imp 39135 89
imp 39136 89
imp 37954 39137
imp 39138 89
imp 39139 89
all 39140
imp 39141 89
imp 39142 89
all 39143
imp 39144 89
imp 39145 89
all 39146
imp 39147 89
imp 39148 89
all 39149
imp 39150 89
imp 37953 39151
imp 39152 89
imp 39125 39153
imp 39154 89
imp 38019 25248
* 59 3079
= 39157 17
imp 39158 89
imp 1269 39159
imp 39160 89
imp 39161 89
imp 22925 39162
imp 39163 89
imp 39164 89
imp 29797 39165
imp 39166 89
imp 39167 89
imp 38021 39168
imp 39169 89
imp 39170 89
all 39171
imp 39172 89
imp 39173 89
all 39174
imp 39175 89
imp 39176 89
all 39177
imp 39178 89
imp 39179 89
all 39180
imp 39181 89
imp 22362 39182
imp 39183 89
imp 39156 39184
imp 39185 89
* 583 1
* 1243 39187
* 39188 1164
= 39189 21975
s 21978
+ 39191 1
= 39192 6707
imp 39193 89
all 39194
imp 39195 89
+ 6712 21978
= 17 39197
imp 39198 89
all 39199
imp 39200 89
imp 39201 89
imp 39196 39202
imp 39203 89
imp 39204 89
imp 22868 39205
imp 39206 89
imp 39207 89
imp 753 39208
imp 39209 89
imp 39210 89
all 39211
imp 39212 89
imp 39213 89
all 39214
imp 39215 89
s 28978
+ 39217 1
= 39218 2163
imp 39219 89
all 39220
imp 39221 89
+ 2168 28978
= 17 39223
imp 39224 89
all 39225
imp 39226 89
imp 39227 89
imp 39222 39228
imp 39229 89
imp 39230 89
imp 2160 39231
imp 39232 89
imp 39233 89
imp 753 39234
imp 39235 89
imp 39236 89
all 39237
imp 39238 89
imp 39239 89
all 39240
imp 39241 89
+ 849 583
= 39243 993
+ 993 849
= 39245 1067
imp 2160 13833
imp 39247 89
imp 39248 89
imp 753 39249
imp 39250 89
imp 39251 89
all 39252
imp 39253 89
imp 39254 89
all 39255
imp 39256 89
* 21975 1
* 39258 1926
= 39259 21978
= 1926 0
imp 29392 39261
* 59 25565
= 39263 17
imp 39264 89
imp 1269 39265
imp 39266 89
imp 39267 89
imp 23006 39268
imp 39269 89
imp 39270 89
imp 29422 39271
imp 39272 89
imp 39273 89
imp 29398 39274
imp 39275 89
imp 39276 89
all 39277
imp 39278 89
imp 39279 89
all 39280
imp 39281 89
imp 39282 89
all 39283
imp 39284 89
imp 39285 89
all 39286
imp 39287 89
imp 29397 39288
imp 39289 89
imp 39262 39290
imp 39291 89
imp 39260 39292
imp 39257 39293
imp 29359 39294
imp 29386 39295
imp 39246 39296
+ 1067 993
= 39298 1313
imp 1827 13930
imp 39300 89
imp 39301 89
imp 753 39302
imp 39303 89
imp 39304 89
all 39305
imp 39306 89
imp 39307 89
all 39308
imp 39309 89
= 37316 28978
= 2357 0
imp 29457 39312
* 59 25636
= 39314 17
imp 39315 89
imp 1269 39316
imp 39317 89
imp 39318 89
imp 23185 39319
imp 39320 89
imp 39321 89
imp 29494 39322
imp 39323 89
imp 39324 89
imp 29463 39325
imp 39326 89
imp 39327 89
all 39328
imp 39329 89
imp 39330 89
all 39331
imp 39332 89
imp 39333 89
all 39334
imp 39335 89
imp 39336 89
all 39337
imp 39338 89
imp 29462 39339
imp 39340 89
imp 39313 39341
imp 39342 89
imp 39311 39343
imp 39310 39344
imp 25809 39345
imp 29552 39346
imp 39299 39347
all 39348
+ 1313 1067
= 39350 1752
imp 1897 14107
imp 39352 89
imp 39353 89
imp 753 39354
imp 39355 89
imp 39356 89
all 39357
imp 39358 89
imp 39359 89
all 39360
imp 39361 89
= 3084 0
imp 29565 39363
* 59 25161
= 39365 17
imp 39366 89
imp 1269 39367
imp 39368 89
imp 39369 89
imp 29617 39370
imp 39371 89
imp 39372 89
imp 29606 39373
imp 39374 89
imp 39375 89
imp 29572 39376
imp 39377 89
imp 39378 89
all 39379
imp 39380 89
imp 39381 89
all 39382
imp 39383 89
imp 39384 89
all 39385
imp 39386 89
imp 39387 89
all 39388
imp 39389 89
imp 29570 39390
imp 39391 89
imp 39364 39392
imp 39393 89
imp 39127 39394
imp 39362 39395
imp 4232 39396
imp 28714 39397
imp 39351 39398
all 39399
all 39400
= 3079 0
imp 29688 39402
* 59 25770
= 39404 17
imp 39405 89
imp 1269 39406
imp 39407 89
imp 39408 89
imp 29755 39409
imp 39410 89
imp 39411 89
imp 29731 39412
imp 39413 89
imp 39414 89
imp 29696 39415
imp 39416 89
imp 39417 89
all 39418
imp 39419 89
imp 39420 89
all 39421
imp 39422 89
imp 39423 89
all 39424
imp 39425 89
imp 39426 89
all 39427
imp 39428 89
imp 29694 39429
imp 39430 89
imp 39403 39431
imp 39432 89
imp 39158 39433
imp 1269 39434
imp 22925 39435
imp 29797 39436
imp 38021 39437
all 39438
all 39439
all 39440
imp 29809 1372
imp 29877 1460
imp 39443 89
imp 39444 89
imp 29853 39445
imp 39446 89
imp 39447 89
imp 29817 39448
imp 39449 89
imp 39450 89
all 39451
imp 39452 89
imp 39453 89
all 39454
imp 39455 89
imp 39456 89
all 39457
imp 39458 89
imp 39459 89
all 39460
imp 39461 89
imp 29815 39462
imp 39463 89
imp 39442 39464
imp 39465 89
imp 1366 39466
imp 1269 39467
imp 23006 39468
imp 29422 39469
imp 29398 39470
all 39471
all 39472
all 39473
all 39474
= 1303 1390
= 29916 532
imp 39477 89
all 39478
imp 39479 89
imp 39480 1372
= 1374 4197
imp 39482 89
all 39483
imp 39484 89
= 1379 7655
imp 29964 1463
imp 39487 89
imp 39488 89
imp 39486 39489
imp 39490 89
imp 39491 89
all 39492
imp 39493 89
imp 39494 89
all 39495
imp 39496 89
imp 39497 89
all 39498
imp 39499 89
imp 39500 89
all 39501
imp 39502 89
imp 39485 39503
imp 39504 89
imp 39481 39505
imp 39506 89
imp 1366 39507
imp 1269 39508
imp 1364 39509
imp 29494 39510
imp 39476 39511
all 39512
all 39513
all 39514
all 39515
all 39516
spec 1495 993 5693
spec 39517 849 39518
spec 39475 1164 39519
spec 39441 583 39520
spec 39401 21975 39521
spec 39349 1243 39522
spec 39297 39187 39523
= 39245 1
s 32522
s 36198
= 39527 198
refl 39526
law 39529
subst 39528 32522 539 5693 39530
+ 51 19230
+ 51 39532
= 1 39527
= 39527 1
+ 39532 51
+ 532 539
+ 51 39537
+ 39538 51
= 39539 1
+ 19230 51
+ 51 39541
+ 39537 51
+ 51 39543
= 39544 236
= 39543 1
+ 384 22744
+ 532 236
+ 51 1374
= 39548 39549
+ 539 8
+ 5 3101
= 39551 39552
all 39553
spec 34 384 5693
spec 39554 51 39555
spec 39550 532 39556
+ 384 3769
+ 532 3771
= 39559 1374
refl 39558
law 39561
subst 39560 3769 22744 22753 39562
+ 39537 1
+ 532 3101
= 39564 39565
+ 21585 1
= 39567 39551
all 39568
spec 23 384 5693
spec 39569 532 39570
spec 39566 51 39571
subst 39546 39558 39547 39563 39572
subst 39546 39547 39532 39557 39573
refl 39542
law 39575
subst 39545 39541 39532 39574 39576
+ 39538 1
+ 51 39564
= 39578 39579
spec 8968 19230 8969
spec 39580 51 39581
subst 39540 39542 39533 39577 39582
s 39532
= 1 39539
+ 39532 0
s 39586
+ 39538 0
s 39588
= 39589 198
add0 39532
law 39591
refl 39587
law 39593
subst 39590 39586 39532 39592 39594
addS 39532 0
law 39596
subst 39540 39587 39584 39595 39597
refl 39536
law 39599
subst 39585 39536 39584 39598 39600
= 36198 1
+ 22744 384
+ 21994 532
= 39604 1
+ 51 2357
+ 51 3084
= 39607 236
spec 18879 384 18880
refl 39606
law 39610
subst 39608 2357 19230 39609 39611
spec 22798 384 22799
subst 39605 39606 39532 39612 39613
= 36198 7652
refl 32522
law 39616
subst 39615 849 22744 22820 39617
subst 39602 39603 39532 39614 39618
subst 39528 32522 39532 39619 39530
subst 39535 39584 39536 39601 39620
subst 39535 39536 39533 39583 39621
subst 39534 39526 39533 39622 39530
+ 22744 5909
+ 21994 22744
= 39625 1
+ 532 5909
+ 51 39627
+ 539 22744
+ 51 39629
= 39630 236
= 39629 1
spec 23442 384 23443
subst 39632 39606 39532 39612 39633
refl 39628
law 39635
subst 39631 39627 39532 39634 39636
spec 22798 5909 22799
subst 39626 39628 39533 39637 39638
+ 22744 583
+ 21994 849
= 39641 22796
refl 39640
law 39643
subst 39642 583 5909 27746 39644
+ 1 849
= 39245 39646
refl 39243
law 39648
subst 39647 849 22744 22820 39649
subst 39525 39640 39624 39645 39650
subst 39525 39624 39533 39639 39651
subst 39525 39533 39526 39623 39652
subst 39525 39526 993 39531 39653
mp 39244 39524 39654
mp 29359 39655 30299
* 1752 117
s 39657
+ 39658 1
= 39659 1830
imp 39660 89
all 39661
imp 39662 89
+ 1835 39657
= 17 39664
imp 39665 89
all 39666
imp 39667 89
imp 39668 89
imp 39663 39669
imp 39670 89
imp 39671 89
imp 1827 39672
imp 39673 89
imp 39674 89
imp 753 39675
imp 39676 89
imp 39677 89
all 39678
imp 39679 89
imp 39680 89
all 39681
imp 39682 89
imp 28918 39683
spec 889 532 5693
spec 39684 5 39685
mp 2060 39686 5693
mp 39242 39656 39687
spec 28462 1 28463
mp 28884 39689 5693
mp 39216 39688 39690
* 21975 1243
* 39692 1926
= 39693 1
* 5 39187
* 39695 132
* 849 39696
* 1243 1
* 39698 117
* 583 39699
+ 39697 39700
* 17 1243
* 39702 384
* 993 39703
* 28980 132
* 849 39705
+ 39704 39706
= 39707 1
* 849 17
+ 39709 14331
+ 21974 14572
= 39711 9643
= 1 36198
subst 39713 32522 539 5693 39617
subst 7648 539 32522 39714 7650
= 39711 1
+ 12764 16528
+ 17 39717
+ 17 39718
* 39526 17
* 39527 117
= 1 39721
= 39721 1
* 39533 17
+ 51 39538
* 39725 117
= 39726 1
* 39532 17
+ 6245 39728
* 39538 117
+ 6275 39730
= 39731 1
+ 17 39728
+ 117 39730
= 39734 118
= 39730 1
* 19230 17
+ 6245 39737
* 39537 117
+ 6275 39739
= 39740 1
+ 17 39737
+ 117 39739
= 39743 118
= 39739 1
+ 17834 16415
+ 17854 16651
= 39747 1
+ 12764 16415
+ 27810 16651
+ 27810 1
= 39750 39751
refl 39749
law 39753
subst 39752 16415 16528 27336 39754
+ 1 16651
= 39747 39756
refl 39746
law 39758
subst 39757 17834 12764 27867 39759
subst 39748 39749 39717 39755 39760
* 39537 1
+ 4773 16406
= 39762 39763
spec 29156 532 29157
spec 39764 17 39765
subst 39745 39746 39717 39761 39766
refl 39742
law 39768
subst 39744 39737 39717 39767 39769
+ 1 39739
= 39740 39771
refl 39738
law 39773
subst 39772 6245 17 9094 39774
subst 39741 39742 39718 39770 39775
* 39538 1
+ 55 39762
= 39777 39778
spec 9016 19230 9017
spec 39779 17 39780
subst 39736 39738 39718 39776 39781
refl 39733
law 39783
subst 39735 39728 39718 39782 39784
+ 1 39730
= 39731 39786
refl 39729
law 39788
subst 39787 6245 17 9094 39789
subst 39732 39733 39719 39785 39790
* 39725 1
+ 55 39777
= 39792 39793
spec 9016 39532 9017
spec 39794 17 39795
subst 39727 39729 39719 39791 39796
= 39721 9101
refl 39720
law 39799
subst 39798 39526 39533 39622 39800
subst 39723 39724 39719 39797 39801
subst 39722 39720 39719 39802 39800
+ 17 16528
+ 39804 27808
+ 21989 27811
= 39806 1
+ 16528 27808
+ 17 39808
+ 16546 27811
+ 117 39810
= 39811 118
= 39810 1
+ 16528 12764
+ 17 39814
+ 16546 27810
+ 117 39816
= 39817 118
+ 16546 1
+ 1 16546
= 39819 39820
spec 15 16528 5693
spec 39821 12764 39822
refl 39815
law 39824
subst 39818 39814 39717 39823 39825
+ 16546 118
+ 117 39819
= 39827 39828
+ 18854 8
+ 5 18861
= 39830 39831
all 39832
spec 34 16528 5693
spec 39833 17 39834
spec 39829 12764 39835
subst 39813 39815 39718 39826 39836
refl 39809
law 39838
subst 39812 39808 39718 39837 39839
+ 21989 1
= 39841 39828
spec 8952 16528 8953
spec 39842 27808 39843
subst 39807 39809 39719 39840 39844
+ 39804 14331
+ 21989 14572
= 39847 39841
refl 39846
law 39849
subst 39848 14331 27808 27887 39850
+ 1 14572
= 39711 39852
= 21974 1
* 22744 17
= 22220 1
+ 6245 16415
= 22223 1
+ 17 16415
= 22226 118
refl 39859
law 39861
subst 39860 16415 16528 27336 39862
= 22223 39756
refl 39857
law 39865
subst 39864 6245 17 9094 39866
subst 39858 39859 39804 39863 39867
spec 27380 17 27381
subst 39856 39857 39804 39868 39869
= 21974 9101
refl 39709
law 39872
subst 39871 849 22744 22820 39873
subst 39854 39855 39804 39870 39874
refl 39710
law 39876
subst 39853 39709 39804 39875 39877
subst 39716 39846 39805 39851 39878
subst 39716 39805 39719 39845 39879
subst 39716 39719 39720 39803 39880
subst 39712 32522 539 39715 39881
* 993 1
+ 39883 39706
= 39884 39711
= 1 39703
= 4174 539
imp 26244 1372
imp 26274 38641
imp 39889 89
imp 39890 89
imp 26250 39891
imp 39892 89
imp 39893 89
all 39894
imp 39895 89
imp 39896 89
all 39897
imp 39898 89
imp 39899 89
all 39900
imp 39901 89
imp 39902 89
all 39903
imp 39904 89
imp 26249 39905
imp 39906 89
imp 39888 39907
imp 39908 89
= 4169 710
= 27781 117
imp 39257 39911
imp 2036 39912
imp 30203 39913
imp 39910 39914
imp 38795 39915
= 25253 799
= 3003 132
imp 39310 39918
imp 2408 39919
imp 30381 39920
imp 39917 39921
imp 38820 39922
all 39923
= 25284 1166
imp 39362 34824
imp 1454 39926
imp 1417 39927
imp 39925 39928
imp 38852 39929
all 39930
all 39931
imp 1269 1456
imp 3131 39933
imp 26274 39934
imp 26250 39935
imp 38884 39936
all 39937
all 39938
all 39939
imp 30484 1372
imp 30517 1460
imp 39942 89
imp 39943 89
imp 27133 39944
imp 39945 89
imp 39946 89
imp 30493 39947
imp 39948 89
imp 39949 89
all 39950
imp 39951 89
imp 39952 89
all 39953
imp 39954 89
imp 39955 89
all 39956
imp 39957 89
imp 39958 89
all 39959
imp 39960 89
imp 30491 39961
imp 39962 89
imp 39941 39963
imp 39964 89
imp 23096 1684
imp 26344 39966
imp 26320 39967
imp 39965 39968
all 39969
all 39970
all 39971
all 39972
= 30556 532
imp 39974 89
all 39975
imp 39976 89
imp 39977 1372
= 1374 1418
imp 39979 89
all 39980
imp 39981 89
= 1379 7505
imp 30602 1463
imp 39984 89
imp 39985 89
imp 39983 39986
imp 39987 89
imp 39988 89
all 39989
imp 39990 89
imp 39991 89
all 39992
imp 39993 89
imp 39994 89
all 39995
imp 39996 89
imp 39997 89
all 39998
imp 39999 89
imp 39982 40000
imp 40001 89
imp 39978 40002
imp 40003 89
= 1303 1389
imp 26409 1685
imp 40005 40006
imp 40004 40007
all 40008
all 40009
all 40010
all 40011
all 40012
spec 1694 539 5693
spec 40013 532 40014
spec 39973 132 40015
spec 39940 583 40016
spec 39932 17 40017
spec 39924 5 40018
spec 39916 39187 40019
mp 39909 40020 5693
= 4169 1
subst 39713 32522 39532 39619 39617
= 4169 3101
refl 4174
law 40025
subst 40024 583 5909 27746 40026
subst 40022 39627 39532 39634 40027
subst 40022 39532 32522 40023 40028
subst 40022 32522 539 5693 40029
mp 39887 40021 40030
mp 2036 40031 5693
mp 2060 40032 5693
mp 39216 40033 39690
refl 39696
law 40035
subst 39886 39696 17 40034 40036
* 849 1
+ 21974 40038
= 40039 39711
= 1 39705
= 32522 539
imp 37988 3467
imp 22925 34828
imp 40044 89
imp 40045 89
imp 26274 40046
imp 40047 89
imp 40048 89
imp 37994 40049
imp 40050 89
imp 40051 89
all 40052
imp 40053 89
imp 40054 89
all 40055
imp 40056 89
imp 40057 89
all 40058
imp 40059 89
imp 40060 89
all 40061
imp 40062 89
imp 37993 40063
imp 40064 89
imp 40043 40065
imp 40066 89
= 6526 1067
imp 40068 89
all 40069
imp 40070 89
imp 40071 1372
= 22371 799
imp 40073 89
all 40074
imp 40075 89
= 22987 1426
imp 23006 1460
imp 40078 89
imp 40079 89
imp 26344 40080
imp 40081 89
imp 40082 89
imp 40077 40083
imp 40084 89
imp 40085 89
all 40086
imp 40087 89
imp 40088 89
all 40089
imp 40090 89
imp 40091 89
all 40092
imp 40093 89
imp 40094 89
all 40095
imp 40096 89
imp 40076 40097
imp 40098 89
imp 40072 40099
imp 40100 89
= 36198 710
* 39258 132
= 40103 117
imp 28434 40104
imp 29359 40105
imp 30203 40106
imp 40102 40107
imp 40101 40108
= 7589 1313
imp 40110 89
all 40111
imp 40112 89
imp 40113 6244
= 6526 1166
imp 40115 89
all 40116
imp 40117 89
= 23166 1389
imp 23185 29428
imp 40120 89
imp 40121 89
imp 26409 40122
imp 40123 89
imp 40124 89
imp 40119 40125
imp 40126 89
imp 40127 89
all 40128
imp 40129 89
imp 40130 89
all 40131
imp 40132 89
imp 40133 89
all 40134
imp 40135 89
imp 40136 89
all 40137
imp 40138 89
imp 40118 40139
imp 40140 89
imp 40114 40141
imp 40142 89
+ 1067 539
= 40144 799
= 1780 132
imp 28918 40146
imp 25809 40147
imp 30381 40148
imp 40145 40149
imp 40143 40150
all 40151
= 7904 1752
imp 40153 89
all 40154
imp 40155 89
imp 40156 17629
= 7589 1305
imp 40158 89
all 40159
imp 40160 89
= 29571 1418
imp 29617 29500
imp 40163 89
imp 40164 89
imp 26913 40165
imp 40166 89
imp 40167 89
imp 40162 40168
imp 40169 89
imp 40170 89
all 40171
imp 40172 89
imp 40173 89
all 40174
imp 40175 89
imp 40176 89
all 40177
imp 40178 89
imp 40179 89
all 40180
imp 40181 89
imp 40161 40182
imp 40183 89
imp 40157 40184
imp 40185 89
+ 1313 710
= 40187 1166
imp 30270 3004
imp 4232 40189
imp 1417 40190
imp 40188 40191
imp 40186 40192
all 40193
all 40194
= 8728 1717
imp 40196 89
all 40197
imp 40198 89
imp 40199 8249
= 7904 1426
imp 40201 89
all 40202
imp 40203 89
= 29695 1381
imp 29755 29623
imp 40206 89
imp 40207 89
imp 27023 40208
imp 40209 89
imp 40210 89
imp 40205 40211
imp 40212 89
imp 40213 89
all 40214
imp 40215 89
imp 40216 89
all 40217
imp 40218 89
imp 40219 89
all 40220
imp 40221 89
imp 40222 89
all 40223
imp 40224 89
imp 40204 40225
imp 40226 89
imp 40200 40227
imp 40228 89
imp 1269 34824
imp 22925 40230
imp 26274 40231
imp 37994 40232
imp 40229 40233
all 40234
all 40235
all 40236
= 27088 1427
imp 40238 89
all 40239
imp 40240 89
imp 40241 1372
= 8728 1389
imp 40243 89
all 40244
imp 40245 89
= 29816 7357
imp 27133 39445
imp 40248 89
imp 40249 89
imp 40247 40250
imp 40251 89
imp 40252 89
all 40253
imp 40254 89
imp 40255 89
all 40256
imp 40257 89
imp 40258 89
all 40259
imp 40260 89
imp 40261 89
all 40262
imp 40263 89
imp 40246 40264
imp 40265 89
imp 40242 40266
imp 40267 89
imp 23006 1684
imp 26344 40269
imp 40077 40270
imp 40268 40271
all 40272
all 40273
all 40274
all 40275
spec 40013 849 40014
spec 40276 117 40277
spec 40237 384 40278
spec 40195 17 40279
spec 40152 1243 40280
spec 40109 1 40281
mp 40067 40282 5693
mp 40042 40283 5693
mp 2036 40284 5693
mp 39242 40285 39687
mp 28884 40286 5693
refl 39699
law 40288
subst 40041 39699 17 40287 40289
subst 40040 17 39699 40290 39877
subst 39885 17 39696 40037 40291
subst 39708 39710 21975 39882 40292
* 1 27769
* 117 384
* 5 40295
* 1 40296
* 384 532
* 117 40298
* 5 40299
* 1 40300
* 5 27810
* 1 40302
* 1 12634
* 132 384
* 5 40305
* 1 40306
* 132 40298
* 5 40308
* 1 40309
* 132 532
* 5 40311
* 1 40312
+ 40310 40313
+ 40307 40314
+ 40304 40315
+ 40303 40316
+ 40301 40317
+ 40297 40318
+ 40294 40319
= 1 39707
+ 40301 40303
+ 40297 40322
+ 40294 40323
+ 40316 40324
* 17 40298
* 5 40326
* 532 539
* 384 40328
* 17 40329
* 5 40330
+ 40331 28988
+ 40327 40332
+ 28985 40333
* 17 132
* 5 40335
* 17 40311
* 5 40337
* 132 40328
* 17 40339
* 5 40340
* 132 539
* 17 40342
* 5 40343
+ 40341 40344
+ 40338 40345
+ 40336 40346
+ 40334 40347
= 40348 1
+ 40303 40315
+ 40301 40350
+ 40297 40351
+ 40294 40352
+ 40304 40353
+ 40344 40333
+ 40341 40355
+ 40338 40356
+ 40336 40357
+ 28985 40358
= 40359 1
+ 40304 40352
+ 40294 40361
+ 28985 40357
+ 40336 40363
+ 40336 1
= 40364 40365
= 40363 1
+ 40304 40351
+ 40297 40368
+ 28985 40356
+ 40338 40370
+ 40338 1
= 40371 40372
= 40370 1
+ 40304 40350
+ 40301 40375
+ 28985 40355
+ 40341 40377
+ 40341 1
= 40378 40379
+ 40344 1
+ 28985 40381
+ 28985 1
+ 40344 40383
= 40382 40384
+ 29007 8
+ 5 29009
= 40386 40387
all 40388
spec 34 40304 5693
spec 40389 40303 40390
spec 40385 40315 40391
refl 40376
law 40393
subst 40380 40375 40317 40392 40394
+ 28985 40379
+ 40341 40383
= 40396 40397
spec 40389 40301 40390
spec 40398 40350 40399
subst 40374 40376 40318 40395 40400
refl 40369
law 40402
subst 40373 40368 40318 40401 40403
+ 28985 40372
+ 40338 40383
= 40405 40406
spec 40389 40297 40390
spec 40407 40351 40408
subst 40367 40369 40319 40404 40409
refl 40362
law 40411
subst 40366 40361 40319 40410 40412
+ 28985 40365
+ 40336 40383
= 40414 40415
spec 40389 40294 40390
spec 40416 40352 40417
subst 40360 40362 40320 40413 40418
+ 40315 40324
+ 40304 40420
+ 40333 40347
+ 28985 40422
= 40423 40383
= 40422 1
+ 40303 40314
+ 40301 40426
+ 40297 40427
+ 40294 40428
+ 40307 40429
+ 40344 40332
+ 40341 40431
+ 40338 40432
+ 40336 40433
+ 40327 40434
= 40435 1
+ 40307 40428
+ 40294 40437
+ 40327 40433
+ 40336 40439
= 40440 40365
= 40439 1
+ 40307 40427
+ 40297 40443
+ 40327 40432
+ 40338 40445
= 40446 40372
= 40445 1
+ 40307 40426
+ 40301 40449
+ 40327 40431
+ 40341 40451
= 40452 40379
+ 40327 40381
+ 40327 1
+ 40344 40455
= 40454 40456
* 117 40328
* 17 40458
+ 40459 8
+ 40459 1
+ 5 40461
= 40460 40462
all 40463
spec 34 40307 5693
spec 40464 40303 40465
spec 40457 40314 40466
refl 40450
law 40468
subst 40453 40449 40350 40467 40469
+ 40327 40379
+ 40341 40455
= 40471 40472
spec 40464 40301 40465
spec 40473 40426 40474
subst 40448 40450 40351 40470 40475
refl 40444
law 40477
subst 40447 40443 40351 40476 40478
+ 40327 40372
+ 40338 40455
= 40480 40481
spec 40464 40297 40465
spec 40482 40427 40483
subst 40442 40444 40352 40479 40484
refl 40438
law 40486
subst 40441 40437 40352 40485 40487
+ 40327 40365
+ 40336 40455
= 40489 40490
spec 40464 40294 40465
spec 40491 40428 40492
subst 40436 40438 40353 40488 40493
+ 40314 40324
+ 40307 40495
+ 40332 40347
+ 40327 40497
= 40498 40455
= 40497 1
+ 40303 40313
+ 40301 40501
+ 40297 40502
+ 40294 40503
+ 40310 40504
+ 40344 28988
+ 40341 40506
+ 40338 40507
+ 40336 40508
+ 40331 40509
= 40510 1
+ 40310 40503
+ 40294 40512
+ 40331 40508
+ 40336 40514
= 40515 40365
= 40514 1
+ 40310 40502
+ 40297 40518
+ 40331 40507
+ 40338 40520
= 40521 40372
= 40520 1
+ 40310 40501
+ 40301 40524
+ 40331 40506
+ 40341 40526
= 40527 40379
+ 40331 40381
+ 40331 1
+ 40344 40530
= 40529 40531
* 539 710
* 532 40533
* 117 40534
* 17 40535
+ 40536 8
+ 40536 1
+ 5 40538
= 40537 40539
all 40540
spec 34 40310 5693
spec 40541 40303 40542
spec 40532 40313 40543
refl 40525
law 40545
subst 40528 40524 40426 40544 40546
+ 40331 40379
+ 40341 40530
= 40548 40549
spec 40541 40301 40542
spec 40550 40501 40551
subst 40523 40525 40427 40547 40552
refl 40519
law 40554
subst 40522 40518 40427 40553 40555
+ 40331 40372
+ 40338 40530
= 40557 40558
spec 40541 40297 40542
spec 40559 40502 40560
subst 40517 40519 40428 40556 40561
refl 40513
law 40563
subst 40516 40512 40428 40562 40564
+ 40331 40365
+ 40336 40530
= 40566 40567
spec 40541 40294 40542
spec 40568 40503 40569
subst 40511 40513 40429 40565 40570
+ 40313 40324
+ 40310 40572
+ 28988 40347
+ 40331 40574
= 40575 40530
= 40574 1
+ 40313 40323
+ 40294 40578
+ 28988 40346
+ 40336 40580
= 40581 40365
= 40580 1
+ 40313 40322
+ 40297 40584
+ 28988 40345
+ 40338 40586
= 40587 40372
= 40586 1
+ 40313 40303
+ 40301 40590
+ 28988 40344
+ 40341 40592
= 40593 40379
+ 28988 1
+ 1 28988
= 40595 40596
spec 15 40313 5693
spec 40597 40303 40598
refl 40591
law 40600
subst 40594 40590 40501 40599 40601
+ 28988 40379
+ 40341 40595
= 40603 40604
* 117 28995
* 17 40606
+ 40607 8
+ 40607 1
+ 5 40609
= 40608 40610
all 40611
spec 34 40313 5693
spec 40612 40301 40613
spec 40605 40303 40614
subst 40589 40591 40502 40602 40615
refl 40585
law 40617
subst 40588 40584 40502 40616 40618
+ 28988 40372
+ 40338 40595
= 40620 40621
spec 40612 40297 40613
spec 40622 40322 40623
subst 40583 40585 40503 40619 40624
refl 40579
law 40626
subst 40582 40578 40503 40625 40627
+ 28988 40365
+ 40336 40595
= 40629 40630
spec 40612 40294 40613
spec 40631 40323 40632
subst 40577 40579 40504 40628 40633
refl 40573
law 40635
subst 40576 40572 40504 40634 40636
+ 40332 1
+ 40331 40595
= 40638 40639
+ 40536 5
+ 40641 1
= 40642 40537
all 40643
spec 23 40310 5693
spec 40644 40313 40645
spec 40640 40324 40646
subst 40500 40573 40505 40637 40647
subst 40500 40505 40429 40571 40648
refl 40496
law 40650
subst 40499 40495 40429 40649 40651
+ 40333 1
+ 40327 40638
= 40653 40654
+ 40459 5
+ 40656 1
= 40657 40460
all 40658
spec 23 40307 5693
spec 40659 40314 40660
spec 40655 40324 40661
subst 40425 40496 40430 40652 40662
subst 40425 40430 40353 40494 40663
refl 40421
law 40665
subst 40424 40420 40353 40664 40666
+ 40334 1
+ 28985 40653
= 40668 40669
+ 29007 5
+ 40671 1
= 40672 40386
all 40673
spec 23 40304 5693
spec 40674 40315 40675
spec 40670 40324 40676
subst 40349 40421 40354 40667 40677
subst 40349 40354 40320 40419 40678
+ 40316 39700
+ 40334 39706
= 40681 40668
= 39706 1
+ 40294 40303
* 5909 40684
+ 40336 40344
* 22744 40686
= 40687 1
+ 40297 40301
+ 40684 40689
+ 40338 40341
+ 40686 40691
= 40692 1
+ 40303 40689
+ 40294 40694
+ 40344 40691
+ 40336 40696
= 40697 40365
= 40696 1
+ 40303 40301
+ 40297 40700
+ 40344 40341
+ 40338 40702
= 40703 40372
+ 1 40344
= 40381 40705
spec 15 40303 5693
spec 40706 40301 40707
refl 40701
law 40709
subst 40704 40700 40322 40708 40710
+ 40344 40372
+ 40338 40381
= 40712 40713
* 384 710
* 117 40715
* 17 40716
+ 40717 8
+ 40717 1
+ 5 40719
= 40718 40720
all 40721
spec 34 40303 5693
spec 40722 40297 40723
spec 40714 40301 40724
subst 40699 40701 40323 40711 40725
refl 40695
law 40727
subst 40698 40694 40323 40726 40728
+ 40686 1
+ 40336 40381
= 40730 40731
* 17 40295
+ 40733 5
+ 40734 1
+ 40733 8
= 40735 40736
all 40737
spec 23 40294 5693
spec 40738 40303 40739
spec 40732 40689 40740
subst 40693 40695 40324 40729 40741
* 51 40684
* 384 40684
+ 40743 40744
* 51 40686
* 532 40686
+ 40746 40747
= 40748 1
+ 40684 40744
+ 40686 40747
= 40751 40730
= 40747 1
* 384 40294
* 384 40303
+ 40754 40755
* 532 40336
* 532 40344
+ 40757 40758
= 40759 1
+ 40297 40755
+ 40338 40758
= 40762 40372
= 40758 1
* 384 40302
* 1 40765
* 532 40343
* 5 40767
= 40768 59
= 40767 1
* 384 27810
* 5 40771
* 532 40342
* 17 40773
= 40774 70
= 40773 1
* 40295 532
* 40311 1
* 132 4773
= 40778 40779
* 4615 1
* 384 59
= 40781 40782
all 40783
spec 86 117 5693
spec 40784 384 40785
spec 40780 532 40786
* 384 117
* 40788 532
* 532 132
* 40790 539
= 40791 18609
spec 16468 117 16469
refl 40789
law 40794
subst 40792 40788 40295 40793 40795
= 1 40791
* 40790 1
* 532 4460
= 40798 40799
spec 29038 117 29039
spec 40800 532 40801
subst 40797 40789 40771 40802 40795
subst 40776 40789 40777 40796 40803
subst 40776 40777 40299 40787 40804
refl 40772
law 40806
subst 40775 40771 40299 40805 40807
* 16523 27810
spec 29051 27810 29052
* 4615 27810
* 16415 40342
* 1 40342
= 40812 40813
refl 40811
law 40815
subst 40814 4615 16523 16560 40816
= 1 40812
spec 29064 27810 29065
subst 40818 40811 40765 40819 40816
subst 40770 40811 40809 40817 40820
subst 40770 40809 40772 40810 40821
subst 40770 40772 40300 40808 40822
refl 40766
law 40824
subst 40769 40765 40300 40823 40825
* 16432 40302
* 16438 1
* 5 4773
= 40828 40829
spec 85 384 27778
spec 40830 40302 40831
* 4618 40302
* 4771 40343
* 1 40343
= 40834 40835
refl 40833
law 40837
subst 40836 4618 16432 16470 40838
= 1 40834
* 4771 1
* 532 59
= 40841 40842
spec 29038 1 29039
spec 40843 40302 40844
subst 40840 40833 40755 40845 40838
subst 40764 40833 40827 40839 40846
subst 40764 40827 40766 40832 40847
subst 40764 40766 40301 40826 40848
refl 40761
law 40850
subst 40763 40755 40301 40849 40851
+ 1 40758
= 40759 40853
= 40757 1
* 384 27769
* 1 40856
* 532 40335
* 5 40858
= 40859 59
= 40858 1
* 5 40788
* 17 40790
= 40863 70
refl 40862
law 40865
subst 40864 40788 40295 40793 40866
* 16523 117
spec 29051 117 29052
* 4615 117
* 16415 132
= 40871 12443
refl 40870
law 40873
subst 40872 4615 16523 16560 40874
= 1 40871
spec 29064 117 29065
subst 40876 40870 40856 40877 40874
subst 40861 40870 40868 40875 40878
subst 40861 40868 40862 40869 40879
subst 40861 40862 40296 40867 40880
refl 40857
law 40882
subst 40860 40856 40296 40881 40883
* 16432 27769
spec 40830 27769 40831
* 4618 27769
* 4771 40335
* 1 40335
= 40888 40889
refl 40887
law 40891
subst 40890 4618 16432 16470 40892
= 1 40888
spec 40843 27769 40844
subst 40894 40887 40754 40895 40892
subst 40855 40887 40885 40893 40896
subst 40855 40885 40857 40886 40897
subst 40855 40857 40297 40884 40898
refl 40756
law 40900
subst 40854 40754 40297 40899 40901
subst 40760 40761 40689 40852 40902
* 532 40365
+ 40757 4773
= 40904 40905
spec 21114 40294 21115
spec 40906 40303 40907
subst 40753 40756 40689 40903 40908
refl 40750
law 40910
subst 40752 40744 40689 40909 40911
+ 1 40747
= 40748 40913
= 40746 1
* 51 40294
* 51 40303
+ 40916 40917
* 51 40336
* 51 40344
+ 40919 40920
= 40921 1
+ 40294 40917
+ 40336 40920
= 40924 40365
spec 56 40303 5693
refl 40923
law 40927
subst 40925 40917 40303 40926 40928
+ 1 40920
= 40921 40930
spec 56 40294 5693
refl 40918
law 40933
subst 40931 40916 40294 40932 40934
subst 40922 40923 40684 40929 40935
* 51 40365
+ 40919 55
= 40937 40938
spec 9255 40294 9256
spec 40939 40303 40940
subst 40915 40918 40684 40936 40941
refl 40745
law 40943
subst 40914 40743 40684 40942 40944
subst 40749 40750 40690 40912 40945
spec 27879 40684 27880
subst 40688 40745 40690 40946 40947
subst 40688 40690 40324 40742 40948
* 5909 39699
* 22744 39705
= 40951 27877
= 39705 1
* 1 16438
+ 64 40954
* 40955 117
* 29199 132
= 40957 1
* 64 117
* 40954 117
+ 40959 40960
* 24594 132
* 29012 132
+ 40962 40963
= 40964 1
+ 40294 40960
+ 40336 40963
= 40967 40365
= 40963 1
* 16438 117
* 1 40970
* 16496 132
* 5 40972
= 40973 59
= 40972 1
* 5 17854
* 17 17871
= 40977 70
spec 27334 117 27335
refl 40976
law 40980
subst 40978 17854 27810 40979 40981
spec 27343 117 27344
subst 40975 40976 40302 40982 40983
refl 40971
law 40985
subst 40974 40970 40302 40984 40986
* 29012 1
* 5 27341
= 40988 40989
spec 85 16438 27778
spec 40990 117 40991
subst 40969 40971 40303 40987 40992
refl 40966
law 40994
subst 40968 40960 40303 40993 40995
+ 1 40963
= 40964 40997
* 24594 1
* 5 70
= 40999 41000
spec 85 5 27778
spec 41001 117 41002
refl 40961
law 41004
subst 40998 40959 40294 41003 41005
subst 40965 40966 40684 40996 41006
* 29199 1
+ 40999 40988
= 41008 41009
+ 12417 5
* 41011 1
+ 27233 59
= 41012 41013
all 41014
spec 80 64 5693
spec 41015 40954 41016
spec 41010 117 41017
subst 40958 40961 40684 41007 41018
= 39705 12443
= 28980 1
* 27218 1
= 29270 1
+ 59 40828
= 29274 1
+ 64 40828
+ 24594 1
= 29278 41027
= 29273 1
* 5 16467
= 29282 1
* 64 532
spec 41001 532 41002
= 29287 18609
= 70 15839
spec 66 5 5693
spec 41035 1 41036
refl 3003
law 41038
subst 41034 59 64 41037 41039
= 1 29287
spec 27239 1 27240
spec 84 532 41042
subst 41041 3003 41030 41043 41039
subst 41031 3003 41032 41040 41044
subst 41031 41032 40954 41033 41045
= 29298 70
spec 27334 1 27335
refl 40829
law 41049
subst 41047 4773 16467 41048 41050
spec 27343 1 27344
subst 41029 40829 41030 41051 41052
subst 41029 41030 40954 41046 41053
refl 41026
law 41055
subst 41028 40828 40954 41054 41056
+ 1 29273
= 29274 41058
refl 41024
law 41060
subst 41059 59 64 41037 41061
subst 41025 41026 40955 41057 41062
* 22133 1
+ 70 27341
= 41064 41065
* 140 1
+ 258 59
= 41067 41068
all 41069
spec 80 5 5693
spec 41070 16438 41071
spec 41066 1 41072
subst 41023 41024 40955 41063 41073
= 28980 64
= 21975 1
= 21975 15839
refl 1243
law 41078
subst 41077 849 22744 22820 41079
subst 41076 27412 27218 27427 41080
refl 39698
law 41082
subst 41075 1243 27218 41081 41083
subst 41021 41022 40955 41074 41084
subst 41020 39698 40955 41085 40289
subst 40953 40956 40684 41019 41086
refl 40950
law 41088
subst 40952 39699 40684 41087 41089
* 1 39705
= 39706 41091
refl 39700
law 41093
subst 41092 583 5909 27746 41094
subst 40683 40950 40685 41090 41095
subst 40683 40685 40324 40949 41096
refl 40680
law 41098
subst 40682 39700 40324 41097 41099
+ 1 39706
= 39707 41101
= 39704 1
+ 40304 40307
* 22744 41104
+ 28985 40327
* 21994 41106
= 41107 1
+ 41104 40314
+ 41106 1
+ 28985 40455
= 41110 41111
spec 40674 40307 40675
spec 41112 40314 41113
* 51 41104
* 532 41104
+ 41115 41116
* 51 41106
* 539 41106
+ 41118 41119
= 41120 1
+ 41104 41116
+ 41106 41119
= 41123 41110
= 41119 1
+ 40313 40310
spec 40597 40310 40598
* 532 40304
* 532 40307
+ 41128 41129
* 539 28985
* 539 40327
+ 41131 41132
= 41133 1
+ 40313 41129
+ 28988 41132
= 41136 40595
= 41132 1
* 532 40306
* 1 41139
* 539 40326
* 5 41141
= 41142 59
= 41141 1
* 532 40305
* 5 41145
* 539 40298
* 17 41147
= 41148 70
= 41147 1
* 132 20163
* 384 20175
= 41152 4618
spec 27334 384 27335
refl 41151
law 41155
subst 41153 20163 40298 41154 41156
* 40311 384
* 28986 1
* 384 16406
= 41159 41160
all 40843
spec 86 132 5693
spec 41162 532 41163
spec 41161 384 41164
* 40790 384
* 29221 532
= 41167 16467
spec 27334 132 27335
refl 41166
law 41170
subst 41168 40790 40311 41169 41171
= 1 41167
* 29221 1
* 539 4618
= 41174 41175
spec 27360 132 27361
spec 41176 384 41177
subst 41173 41166 41145 41178 41171
subst 41150 41166 41158 41172 41179
subst 41150 41158 41151 41165 41180
subst 41150 41151 40308 41157 41181
refl 41146
law 41183
subst 41149 41145 40308 41182 41184
* 16438 40305
spec 27343 40305 27344
* 4771 40305
* 18596 40298
* 1 40298
= 41189 41190
refl 41188
law 41192
subst 41191 4771 16438 27349 41193
= 1 41189
spec 27356 40305 27362
subst 41195 41188 41139 41196 41193
subst 41144 41188 41186 41194 41197
subst 41144 41186 41146 41187 41198
subst 41144 41146 40309 41185 41199
refl 41140
law 41201
subst 41143 41139 40309 41200 41202
* 16467 40306
* 18733 1
* 5 16406
= 41205 41206
spec 85 532 27778
spec 41207 40306 41208
* 4773 40306
* 16404 40326
* 1 40326
= 41211 41212
refl 41210
law 41214
subst 41213 4773 16467 41048 41215
= 1 41211
spec 27360 1 27361
spec 29037 40306 41218
subst 41217 41210 41129 41219 41215
subst 41138 41210 41204 41216 41220
subst 41138 41204 41140 41209 41221
subst 41138 41140 40310 41203 41222
refl 41135
law 41224
subst 41137 41129 40310 41223 41225
+ 1 41132
= 41133 41227
= 41131 1
* 532 12634
* 1 41230
* 539 12764
* 5 41232
= 41233 59
= 41232 1
* 5 40790
= 29222 70
refl 41236
law 41238
subst 41237 40790 40311 41169 41239
* 16438 132
spec 27343 132 27344
* 4771 132
* 18596 384
= 41244 16432
refl 41243
law 41246
subst 41245 4771 16438 27349 41247
= 1 41244
spec 27356 132 27362
subst 41249 41243 41230 41250 41247
subst 41235 41243 41241 41248 41251
subst 41235 41241 41236 41242 41252
subst 41235 41236 40312 41240 41253
refl 41231
law 41255
subst 41234 41230 40312 41254 41256
* 16467 12634
spec 41207 12634 41208
* 4773 12634
* 16404 12764
= 41261 27757
refl 41260
law 41263
subst 41262 4773 16467 41048 41264
= 1 41261
spec 29037 12634 41218
subst 41266 41260 41128 41267 41264
subst 41229 41260 41258 41265 41268
subst 41229 41258 41231 41259 41269
subst 41229 41231 40313 41257 41270
refl 41130
law 41272
subst 41228 41128 40313 41271 41273
subst 41134 41135 41126 41226 41274
* 539 40383
+ 41131 16406
= 41276 41277
all 18671
spec 74 532 5693
spec 41279 40304 41280
spec 41278 40307 41281
subst 41125 41130 41126 41275 41282
subst 41125 41126 40314 41127 41283
refl 41122
law 41285
subst 41124 41116 40314 41284 41286
+ 1 41119
= 41120 41288
= 41118 1
* 51 40304
* 51 40307
+ 41291 41292
* 51 28985
* 51 40327
+ 41294 41295
= 41296 1
+ 40304 41292
+ 28985 41295
= 41299 40383
spec 56 40307 5693
refl 41298
law 41302
subst 41300 41292 40307 41301 41303
+ 1 41295
= 41296 41305
spec 56 40304 5693
refl 41293
law 41308
subst 41306 41291 40304 41307 41309
subst 41297 41298 41104 41304 41310
* 51 40383
+ 41294 55
= 41312 41313
spec 9255 40304 9256
spec 41314 40307 41315
subst 41290 41293 41104 41311 41316
refl 41117
law 41318
subst 41289 41115 41104 41317 41319
subst 41121 41122 41109 41287 41320
spec 27380 41104 27381
subst 41108 41117 41109 41321 41322
subst 41108 41109 40316 41114 41323
* 22744 39696
* 21994 39703
= 41326 27378
= 39703 1
* 1 16523
+ 64 41329
* 41330 132
* 27215 384
= 41332 1
* 64 132
* 41329 132
+ 41334 41335
* 27214 384
+ 29204 41337
= 41338 1
+ 40304 41335
+ 28985 41337
= 41341 40383
= 41337 1
* 16523 132
* 1 41344
* 16528 384
* 5 41346
= 41347 59
= 41346 1
* 5 20138
* 17 20163
= 41351 70
spec 16468 132 16469
refl 41350
law 41354
subst 41352 20138 40305 41353 41355
spec 29051 132 29052
subst 41349 41350 40306 41356 41357
refl 41345
law 41359
subst 41348 41344 40306 41358 41360
* 27214 1
* 5 29049
= 41362 41363
spec 85 16523 27778
spec 41364 132 41365
subst 41343 41345 40307 41361 41366
refl 41340
law 41368
subst 41342 41335 40307 41367 41369
+ 1 41337
= 41338 41371
spec 41001 132 41002
refl 41336
law 41374
subst 41372 41334 40304 41373 41375
subst 41339 41340 41104 41370 41376
* 27215 1
+ 40999 41362
= 41378 41379
spec 41015 41329 41016
spec 41380 132 41381
subst 41333 41336 41104 41377 41382
= 39703 16432
= 39702 1
* 5 27704
= 27219 1
* 5 16432
+ 59 41388
= 27223 1
+ 64 41388
= 27227 41027
= 27222 1
* 64 384
spec 41001 384 41002
= 27243 16467
refl 1780
law 41397
subst 41396 59 64 41037 41398
= 1 27243
spec 84 384 41042
subst 41400 1780 41388 41401 41398
subst 41393 1780 41394 41399 41402
subst 41393 41394 41329 41395 41403
refl 41391
law 41405
subst 41392 41388 41329 41404 41406
+ 1 27222
= 27223 41408
refl 41389
law 41410
subst 41409 59 64 41037 41411
subst 41390 41391 41330 41407 41412
spec 27302 1 27303
spec 72 16432 41414
subst 41387 41389 41330 41413 41415
= 39702 70
= 1243 1
* 5909 1
= 27412 1
+ 55 4618
= 27414 1
+ 1 4618
= 27416 8
refl 41423
law 41425
subst 41424 4618 16432 16470 41426
= 27414 16474
refl 41421
law 41429
subst 41428 55 1 9005 41430
subst 41422 41423 27704 41427 41431
spec 27879 1 27880
subst 41420 41421 27704 41432 41433
= 1243 64
refl 39187
law 41436
subst 41435 583 5909 27746 41437
subst 41418 41419 27704 41434 41438
refl 39695
law 41440
subst 41417 39187 27704 41439 41441
subst 41385 41386 41330 41416 41442
subst 41384 39695 41330 41443 40036
subst 41328 41331 41104 41383 41444
refl 41325
law 41446
subst 41327 39696 41104 41445 41447
* 1 39703
= 39704 41449
refl 39697
law 41451
subst 41450 849 22744 22820 41452
subst 41103 41325 41105 41448 41453
subst 41103 41105 40316 41324 41454
refl 39701
law 41456
subst 41102 39697 40316 41455 41457
subst 39708 40680 40325 41100 41458
subst 39708 40325 40320 40679 41459
subst 40321 39701 40320 41460 41457
* 5 40298
* 1 41462
+ 41463 40954
+ 41329 41464
+ 64 41465
* 41466 1077
* 17 40328
* 5 41468
+ 41469 29012
+ 27214 41470
+ 24594 41471
* 41472 19214
= 41473 1
+ 40294 40304
+ 41475 40352
+ 40336 28985
+ 41477 40357
= 41478 1
+ 41477 1
= 41480 40415
spec 40738 40304 40739
spec 41481 40352 41482
subst 41479 40362 40320 40413 41483
* 64 1077
* 41465 1077
+ 41485 41486
* 24594 19214
* 41471 19214
+ 41488 41489
= 41490 1
+ 41475 41486
+ 41477 41489
= 41493 41480
= 41489 1
+ 40297 40307
+ 41496 40427
+ 40338 40327
+ 41498 40432
= 41499 1
+ 41498 1
= 41501 40481
* 117 28986
* 17 41503
+ 41504 5
+ 41505 1
+ 41504 8
= 41506 41507
all 41508
spec 23 40297 5693
spec 41509 40307 41510
spec 41502 40427 41511
subst 41500 40444 40352 40479 41512
* 41329 1077
* 41464 1077
+ 41514 41515
* 27214 19214
* 41470 19214
+ 41517 41518
= 41519 1
+ 41496 41515
+ 41498 41518
= 41522 41501
= 41518 1
+ 40301 40310
+ 41525 40501
+ 40341 40331
+ 41527 40506
= 41528 1
+ 41527 1
= 41530 40549
* 384 40533
* 117 41532
* 17 41533
+ 41534 5
+ 41535 1
+ 41534 8
= 41536 41537
all 41538
spec 23 40301 5693
spec 41539 40310 41540
spec 41531 40501 41541
subst 41529 40525 40427 40547 41542
* 41463 1077
* 40954 1077
+ 41544 41545
* 41469 19214
* 29012 19214
+ 41547 41548
= 41549 1
+ 41525 41545
+ 41527 41548
= 41552 41530
= 41548 1
* 40954 132
+ 40960 41555
+ 40963 29205
= 41557 1
+ 40303 41555
+ 40344 29205
= 41560 40381
= 29205 1
* 1 41241
= 29216 59
= 29215 1
subst 41565 41236 40312 41240 41242
refl 41563
law 41567
subst 41564 41241 40312 41566 41568
spec 40990 132 40991
subst 41562 41563 40313 41569 41570
refl 41559
law 41572
subst 41561 41555 40313 41571 41573
+ 1 29205
= 41557 41575
refl 41556
law 41577
subst 41576 40960 40303 40993 41578
subst 41558 41559 40501 41574 41579
* 29012 133
+ 40963 40988
= 41581 41582
* 29014 8
* 29014 5
+ 41585 29239
= 41584 41586
all 41587
spec 74 40954 5693
spec 41588 117 41589
spec 41583 132 41590
subst 41554 41556 40501 41580 41591
refl 41551
law 41593
subst 41553 41545 40501 41592 41594
+ 1 41548
= 41549 41596
= 41547 1
* 41463 117
* 41463 132
+ 41599 41600
* 41469 132
* 41469 384
+ 41602 41603
= 41604 1
+ 40301 41600
+ 40341 41603
= 41607 40379
= 41603 1
* 41462 132
* 1 41610
* 41468 384
* 5 41612
= 41613 59
= 41612 1
* 40298 132
* 5 41616
* 40328 384
* 17 41618
= 41619 70
= 41618 1
* 384 40311
* 532 28986
= 41623 1
* 40305 532
* 40298 1
* 384 4773
= 41626 41627
spec 41162 384 41163
spec 41628 532 41629
* 20138 532
* 20163 539
= 41632 18609
refl 41631
law 41634
subst 41633 20138 40305 41353 41635
= 1 41632
* 20163 1
* 532 4618
= 41638 41639
spec 29038 132 29039
spec 41640 532 41641
subst 41637 41631 41622 41642 41635
subst 41624 41631 41625 41636 41643
subst 41624 41625 40308 41630 41644
* 384 40790
* 532 29221
= 41647 4773
refl 41646
law 41649
subst 41648 40790 40311 41169 41650
* 40328 1
* 532 16406
= 41652 41653
spec 29038 532 29039
spec 41654 132 41655
subst 41621 41646 41622 41651 41656
subst 41621 41622 40308 41645 41657
refl 41617
law 41659
subst 41620 41616 40308 41658 41660
* 41468 1
* 17 41652
= 41662 41663
spec 27239 40298 27240
spec 41664 132 41665
subst 41615 41617 40309 41661 41666
refl 41611
law 41668
subst 41614 41610 40309 41667 41669
* 41469 1
* 5 41662
= 41671 41672
spec 85 41462 27778
spec 41673 132 41674
subst 41609 41611 40310 41670 41675
refl 41606
law 41677
subst 41608 41600 40310 41676 41678
+ 1 41603
= 41604 41680
= 41602 1
* 41462 117
* 1 41683
* 41468 132
* 5 41685
= 41686 59
= 41685 1
* 40298 117
* 5 41689
* 40328 132
* 17 41691
= 41692 70
= 41691 1
* 384 17854
* 532 17871
= 41696 4773
refl 41695
law 41698
subst 41697 17854 27810 40979 41699
spec 41654 117 41655
subst 41694 41695 40771 41700 41701
subst 41694 40771 40299 40805 41702
refl 41690
law 41704
subst 41693 41689 40299 41703 41705
spec 41664 117 41665
subst 41688 41690 40300 41706 41707
refl 41684
law 41709
subst 41687 41683 40300 41708 41710
spec 41673 117 41674
subst 41682 41684 40301 41711 41712
refl 41601
law 41714
subst 41681 41599 40301 41713 41715
subst 41605 41606 41525 41679 41716
* 41469 133
+ 41602 41671
= 41718 41719
* 117 40533
* 17 41721
* 41722 8
* 41722 5
* 41722 1
+ 41724 41725
= 41723 41726
all 41727
spec 74 41463 5693
spec 41728 117 41729
spec 41720 132 41730
subst 41598 41601 41525 41717 41731
refl 41546
law 41733
subst 41597 41544 41525 41732 41734
subst 41550 41551 41526 41595 41735
* 41470 1
+ 41671 40988
= 41737 41738
+ 41722 5
* 41740 1
+ 41725 59
= 41741 41742
all 41743
spec 80 41463 5693
spec 41744 40954 41745
spec 41739 1077 41746
subst 41524 41546 41526 41736 41747
subst 41524 41526 40427 41543 41748
refl 41521
law 41750
subst 41523 41515 40427 41749 41751
+ 1 41518
= 41519 41753
= 41517 1
* 41329 117
+ 41756 41335
* 27214 132
+ 41758 41337
= 41759 1
+ 40297 41335
+ 40338 41337
= 41762 40372
refl 41761
law 41764
subst 41763 41335 40307 41367 41765
= 41759 41371
= 41758 1
* 1 40868
* 16528 132
* 5 41770
= 41771 59
= 41770 1
subst 41773 40862 40296 40867 40869
refl 41769
law 41775
subst 41772 40868 40296 41774 41776
spec 41364 117 41365
subst 41768 41769 40297 41777 41778
refl 41757
law 41780
subst 41767 41756 40297 41779 41781
subst 41760 41761 41496 41766 41782
* 27214 133
+ 41758 41362
= 41784 41785
* 30755 8
* 30755 5
* 30755 1
+ 41788 41789
= 41787 41790
all 41791
spec 74 41329 5693
spec 41792 117 41793
spec 41786 132 41794
subst 41755 41757 41496 41783 41795
refl 41516
law 41797
subst 41754 41514 41496 41796 41798
subst 41520 41521 41497 41752 41799
* 41471 1
+ 41362 41737
= 41801 41802
+ 30755 5
* 41804 1
+ 41789 59
= 41805 41806
all 41807
spec 80 41329 5693
spec 41808 41464 41809
spec 41803 1077 41810
subst 41495 41516 41497 41800 41811
subst 41495 41497 40352 41513 41812
refl 41492
law 41814
subst 41494 41486 40352 41813 41815
+ 1 41489
= 41490 41817
= 41488 1
+ 40959 41334
+ 40962 29204
= 41821 1
+ 40294 41334
+ 40336 29204
= 41824 40365
refl 41823
law 41826
subst 41825 41334 40304 41373 41827
+ 1 29204
= 41821 41829
refl 41820
law 41831
subst 41830 40959 40294 41003 41832
subst 41822 41823 41475 41828 41833
* 24594 133
+ 40962 40999
= 41835 41836
* 12417 8
* 12417 5
+ 41839 27233
= 41838 41840
all 41841
spec 74 64 5693
spec 41842 117 41843
spec 41837 132 41844
subst 41819 41820 41475 41834 41845
refl 41487
law 41847
subst 41818 41485 41475 41846 41848
subst 41491 41492 41476 41816 41849
* 41472 1
+ 40999 41801
= 41851 41852
spec 41015 41465 41016
spec 41853 1077 41854
subst 41474 41487 41476 41850 41855
subst 41474 41476 40320 41484 41856
* 41466 1164
* 41472 1926
= 41859 41851
refl 41858
law 41861
subst 41860 1164 1077 25532 41862
* 1 1926
= 39693 41864
= 39692 1
* 27218 27704
* 22133 27218
= 41868 1
+ 41330 41464
+ 27215 1
+ 27214 1
+ 24594 41872
= 41871 41873
+ 41011 1
+ 12417 8
= 41875 41876
all 41877
spec 23 64 5693
spec 41878 41329 41879
spec 41874 41464 41880
* 16438 27704
+ 41386 41882
* 16496 27218
+ 27219 41884
= 41885 1
+ 41330 41882
+ 27215 41884
= 41888 41871
= 41884 1
+ 40954 41463
+ 29012 1
+ 1 29012
= 41892 41893
spec 15 40954 5693
spec 41894 41463 41895
* 16438 16432
+ 40828 41897
* 16496 16438
+ 29273 41899
= 41900 1
+ 40954 41897
+ 29012 41899
= 41903 41892
= 41899 1
* 5 41190
* 5 40328
* 17 41907
= 41908 1
* 64 40298
spec 41001 40298 41002
* 59 40298
* 69 40328
* 1 40328
= 41913 41914
refl 41912
law 41916
subst 41915 59 64 41037 41917
= 1 41913
spec 84 40298 41042
subst 41919 41912 41906 41920 41917
subst 41909 41912 41910 41918 41921
subst 41909 41910 41463 41911 41922
* 532 16432
* 5 41924
* 539 16438
* 17 41926
= 41927 70
= 41926 1
* 1 20163
* 5 20175
= 41931 59
refl 41930
law 41933
subst 41932 20163 40298 41154 41934
* 16467 384
spec 41207 384 41208
* 4773 384
* 16404 532
= 41939 16467
refl 41938
law 41941
subst 41940 4773 16467 41048 41942
= 1 41939
spec 29037 384 41218
subst 41944 41938 41924 41945 41942
subst 41929 41938 41936 41943 41946
subst 41929 41936 41930 41937 41947
subst 41929 41930 41190 41935 41948
refl 41925
law 41950
subst 41928 41924 41190 41949 41951
spec 27343 16432 27344
subst 41905 41925 41906 41952 41953
subst 41905 41906 41463 41923 41954
refl 41902
law 41956
subst 41904 41897 41463 41955 41957
+ 1 41899
= 41900 41959
refl 41898
law 41961
subst 41960 40828 40954 41054 41962
subst 41901 41902 41891 41958 41963
* 16496 8
+ 29273 27341
= 41965 41966
* 18619 8
* 18619 5
+ 41969 29230
= 41968 41970
all 41971
spec 74 16438 5693
spec 41972 1 41973
spec 41967 16432 41974
subst 41890 41898 41891 41964 41975
subst 41890 41891 41464 41896 41976
refl 41887
law 41978
subst 41889 41882 41464 41977 41979
+ 1 41884
= 41885 41981
refl 41883
law 41983
subst 41982 41386 41330 41416 41984
subst 41886 41887 41870 41980 41985
spec 41066 27704 41072
subst 41869 41883 41870 41986 41987
subst 41869 41870 41466 41881 41988
* 27218 39187
* 22133 1243
= 41991 41064
refl 41990
law 41993
subst 41992 39187 27704 41439 41994
* 1 1243
= 39692 41996
refl 39188
law 41998
subst 41997 1243 27218 41081 41999
subst 41866 41990 41867 41995 42000
subst 41866 41867 41466 41989 42001
refl 39189
law 42003
subst 41865 39188 41466 42002 42004
subst 39694 41858 41467 41863 42005
subst 39694 41467 40320 41857 42006
subst 39694 40320 39701 41461 42007
subst 39694 39701 21975 40293 42008
mp 39190 39691 42009
mp 39186 5693 42010
intro 42011
gen 42012
mp 28886 28887 42013
intro 42014
dne 42015
mp 39155 5693 42016
intro 42017
gen 42018
mp 28886 28887 42019
intro 42020
dne 42021
mp 39124 5693 42022
intro 42023
gen 42024
mp 28886 28887 42025
intro 42026
dne 42027
intro 42028
intro 42029
intro 42030
gen 42031
gen 42032
gen 42033
gen 42034
gen 42035
mp 1964 39099 42036
intro 42037
mp 1481 5693 5693
intro 42039
intro 42040
mp 1483 5693 42041
intro 42042
dne 42043
spec 1376 117 5693
mp 1304 42045 5693
intro 42046
mp 1378 42044 42047
= 38752 117
= 38753 132
* 4524 539
= 42051 384
* 20138 710
= 42053 532
* 20163 799
= 42055 1
= 6526 1392
imp 42057 89
all 42058
imp 42059 89
+ 1397 799
= 17 42061
imp 42062 89
all 42063
imp 42064 89
imp 42065 89
imp 42060 42066
imp 42067 89
imp 42068 89
imp 1388 42069
imp 42070 89
imp 42071 89
imp 753 42072
imp 42073 89
imp 42074 89
all 42075
imp 42076 89
imp 42077 89
all 42078
imp 42079 89
= 7589 8502
imp 42081 89
all 42082
imp 42083 89
+ 8507 1166
= 17 42085
imp 42086 89
all 42087
imp 42088 89
imp 42089 89
imp 42084 42090
imp 42091 89
imp 42092 89
imp 23072 42093
imp 42094 89
imp 42095 89
imp 753 42096
imp 42097 89
imp 42098 89
all 42099
imp 42100 89
imp 42101 89
all 42102
imp 42103 89
= 685 8502
imp 42105 89
all 42106
imp 42107 89
+ 8507 117
= 17 42109
imp 42110 89
all 42111
imp 42112 89
imp 42113 89
imp 42108 42114
imp 42115 89
imp 42116 89
imp 23072 42117
imp 42118 89
imp 42119 89
imp 753 42120
imp 42121 89
imp 42122 89
all 42123
imp 42124 89
imp 42125 89
all 42126
imp 42127 89
imp 42128 8246
imp 42104 42129
= 685 8555
imp 42131 89
all 42132
imp 42133 89
+ 8560 117
= 17 42135
imp 42136 89
all 42137
imp 42138 89
imp 42139 89
imp 42134 42140
imp 42141 89
imp 42142 89
imp 23251 42143
imp 42144 89
imp 42145 89
imp 753 42146
imp 42147 89
imp 42148 89
all 42149
imp 42150 89
imp 42151 89
all 42152
imp 42153 89
imp 42154 109
imp 23262 42155
all 42156
spec 1682 1166 5693
spec 42157 532 42158
spec 42130 17 42159
mp 42080 42160 5693
mp 1417 42161 5693
subst 6525 532 17 42162 6557
* 16432 799
= 42164 117
= 22371 1429
imp 42166 89
all 42167
imp 42168 89
+ 1434 710
= 17 42170
imp 42171 89
all 42172
imp 42173 89
imp 42174 89
imp 42169 42175
imp 42176 89
imp 42177 89
imp 1425 42178
imp 42179 89
imp 42180 89
imp 753 42181
imp 42182 89
imp 42183 89
all 42184
imp 42185 89
imp 42186 89
all 42187
imp 42188 89
= 685 1392
imp 42190 89
all 42191
imp 42192 89
+ 1397 117
= 17 42194
imp 42195 89
all 42196
imp 42197 89
imp 42198 89
imp 42193 42199
imp 42200 89
imp 42201 89
imp 1388 42202
imp 42203 89
imp 42204 89
imp 753 42205
imp 42206 89
imp 42207 89
all 42208
imp 42209 89
imp 42210 89
all 42211
imp 42212 89
imp 42213 6272
imp 42080 42214
imp 42128 109
imp 23096 42216
all 42217
spec 1682 799 5693
spec 42218 384 42219
spec 42215 5 42220
mp 42189 42221 5693
mp 1454 42222 5693
subst 6208 384 5 42223 6210
* 70 799
= 42225 117
imp 1751 14011
imp 42227 89
imp 42228 89
imp 753 42229
imp 42230 89
imp 42231 89
all 42232
imp 42233 89
imp 42234 89
all 42235
imp 42236 89
= 22371 1719
imp 42238 89
all 42239
imp 42240 89
+ 1724 710
= 17 42242
imp 42243 89
all 42244
imp 42245 89
imp 42246 89
imp 42241 42247
imp 42248 89
imp 42249 89
imp 1716 42250
imp 42251 89
imp 42252 89
imp 753 42253
imp 42254 89
imp 42255 89
all 42256
imp 42257 89
imp 42258 89
all 42259
imp 42260 89
imp 30270 8409
imp 42261 42262
imp 30227 109
imp 1454 42264
all 42265
spec 1682 539 5693
spec 42266 132 42267
spec 42263 1 42268
mp 42237 42269 5693
= 582 9874
imp 42271 89
all 42272
imp 42273 89
+ 9879 132
= 17 42275
imp 42276 89
all 42277
imp 42278 89
imp 42279 89
imp 42274 42280
imp 42281 89
imp 42282 89
imp 28384 42283
imp 42284 89
imp 42285 89
imp 753 42286
imp 42287 89
imp 42288 89
all 42289
imp 42290 89
imp 42291 89
all 42292
imp 42293 89
= 1379 7633
= 7983 22104
= 132 710
imp 42296 42297
spec 20398 539 20399
spec 42298 799 42299
= 33801 1
refl 7633
law 42302
subst 7641 7633 1166 5693 42303
subst 42301 1166 7633 42304 5693
mp 42295 42300 42305
subst 42294 117 539 42306 5693
mp 28918 42270 42307
subst 6213 132 1 42308 6215
subst 42226 1 132 42309 5693
subst 42165 5 384 42224 42310
subst 42056 17 532 42163 42311
intro 42312
mp 1456 5693 5693
intro 42314
intro 42315
mp 1458 5693 42316
intro 42317
dne 42318
mp 1456 42313 42319
intro 42320
mp 1269 5693 5693
intro 42322
intro 42323
mp 1458 5693 42324
intro 42325
dne 42326
mp 1269 42321 42327
intro 42328
mp 1459 5693 5693
intro 42330
intro 42331
mp 1461 5693 42332
intro 42333
dne 42334
mp 1459 42329 42335
intro 42336
mp 1454 5693 5693
intro 42338
intro 42339
mp 1461 5693 42340
intro 42341
dne 42342
mp 1454 42337 42343
intro 42344
mp 1462 5693 5693
intro 42346
intro 42347
mp 1464 5693 42348
intro 42349
dne 42350
mp 1462 42345 42351
intro 42352
mp 1417 5693 5693
intro 42354
intro 42355
mp 1464 5693 42356
intro 42357
dne 42358
mp 1417 42353 42359
intro 42360
mp 1465 5693 5693
intro 42362
intro 42363
mp 1467 5693 42364
intro 42365
dne 42366
mp 1465 42361 42367
intro 42368
mp 1380 5693 5693
intro 42370
intro 42371
mp 1467 5693 42372
intro 42373
dne 42374
mp 1380 42369 42375
intro 42376
mp 1468 42377 5693
mp 42054 5693 42378
intro 42379
gen 42380
mp 1470 5693 42381
intro 42382
dne 42383
mp 42052 5693 42384
intro 42385
gen 42386
mp 1473 5693 42387
intro 42388
dne 42389
mp 42050 5693 42390
intro 42391
gen 42392
mp 1476 5693 42393
intro 42394
dne 42395
mp 42049 5693 42396
intro 42397
gen 42398
mp 1479 42048 42399
intro 42400
dne 42401
intro 42402
intro 42403
intro 42404
intro 42405
intro 42406
gen 42407
gen 42408
gen 42409
gen 42410
gen 42411
gen 42412
gen 42413
mp 1695 42038 42414
intro 42415
imp 39031 5161
imp 42417 89
imp 42418 89
imp 753 42419
imp 42420 89
imp 42421 89
all 42422
imp 42423 89
imp 42424 89
all 42425
imp 42426 89
imp 39042 109
imp 42427 42428
all 42429
all 42430
imp 1682 42431
all 42432
imp 1611 109
imp 1552 42434
all 42435
all 42436
ind 1682
spec 1613 5 5693
mp 1552 42439 5693
subst 2496 51 1 39020 42440
intro 42441
intro 42442
gen 42443
gen 42444
mp 42437 42438 42445
= 17 308
imp 42447 89
imp 1269 42448
imp 42449 89
imp 42450 89
all 42451
= 174 1067
imp 42453 89
all 42454
imp 42455 89
imp 42456 777
all 42457
all 42458
imp 42459 5091
imp 42460 89
imp 42461 89
imp 753 42462
imp 42463 89
imp 42464 89
all 42465
imp 42466 89
imp 42467 89
all 42468
imp 42469 89
= 5 591
imp 42471 89
imp 28934 42472
imp 42473 89
imp 42474 89
all 42475
imp 42476 89
imp 42470 42477
spec 1653 17 5693
spec 42478 5 42479
mp 42427 42480 5693
= 17 591
imp 42482 89
imp 28934 42483
imp 42484 89
imp 42485 89
all 42486
imp 42459 5286
imp 42488 89
imp 42489 89
imp 753 42490
imp 42491 89
imp 42492 89
all 42493
imp 42494 89
imp 42495 89
all 42496
imp 42497 89
imp 4140 5390
imp 42499 89
imp 42500 89
imp 753 42501
imp 42502 89
imp 42503 89
all 42504
imp 42505 89
imp 42506 89
all 42507
imp 42508 89
= 5 39187
imp 42510 89
imp 28884 42511
imp 42512 89
imp 42513 89
all 42514
imp 42515 89
imp 42509 42516
spec 1653 117 5693
spec 42517 5 42518
mp 42498 42519 5693
= 14331 1
mp 42482 5693 5693
intro 42522
intro 42523
mp 42484 5693 42524
intro 42525
dne 42526
subst 4547 17 591 42527 6497
= 14331 39187
imp 28884 2496
imp 1201 42530
imp 28434 109
imp 2060 42532
all 42533
spec 42534 5 5693
spec 42531 1 42535
= 117 588
imp 42537 89
imp 1235 42538
intro 34640
intro 42540
mp 42539 5693 42541
intro 42542
dne 42543
mp 1235 42536 42544
mp 28934 5693 5693
intro 42546
intro 42547
mp 42484 5693 42548
intro 42549
dne 42550
mp 28934 42545 42551
refl 588
law 42553
subst 42529 5 1 42552 42554
subst 42521 591 17 42528 42555
mp 42537 5693 5693
intro 42557
intro 42558
mp 42539 5693 42559
intro 42560
dne 42561
subst 6394 588 17 42556 42562
mp 13806 5693 42563
intro 42564
gen 42565
mp 42487 42520 42566
intro 42567
dne 42568
mp 37 5693 42569
intro 42570
gen 42571
mp 42452 42481 42572
intro 42573
dne 42574
intro 42575
intro 42576
gen 42577
gen 42578
intro 42579
gen 42580
mp 42433 42446 42581
mp 1683 42416 42582
intro 42583
imp 42452 89
= 117 591
imp 42586 89
imp 28934 42587
imp 42588 89
imp 42589 89
all 42590
imp 42591 89
= 132 39187
imp 42593 89
imp 28884 42594
imp 42595 89
imp 42596 89
all 42597
imp 42598 89
spec 42597 1 5693
= 132 746
imp 42601 89
all 42602
imp 42603 89
imp 42604 89
imp 744 42605
imp 42606 89
= 532 769
imp 42608 89
all 42609
imp 42610 89
imp 42611 89
imp 767 42612
imp 42613 89
imp 14401 42614
imp 1239 42615
all 42616
all 42617
= 174 1244
imp 42619 89
all 42620
imp 42621 89
+ 1249 17
= 132 42623
imp 42624 89
all 42625
imp 42626 89
imp 42627 89
imp 42622 42628
imp 42629 89
imp 42630 89
imp 42618 42631
imp 42632 89
imp 42633 89
imp 42607 42634
imp 42635 89
imp 42636 89
all 42637
imp 42638 89
spec 28932 17 5693
= 738 6246
imp 42641 89
all 42642
imp 42643 89
+ 6251 51
= 117 42645
imp 42646 89
all 42647
imp 42648 89
imp 42649 89
imp 42644 42650
imp 42651 89
* 761 132
s 42653
= 760 42654
imp 42655 89
all 42656
imp 42657 89
* 1 42654
+ 42659 758
= 384 42660
imp 42661 89
all 42662
imp 42663 89
imp 42664 89
imp 42658 42665
imp 42666 89
imp 823 42667
imp 1629 42668
all 42669
all 42670
imp 42671 14346
imp 42672 89
imp 42673 89
imp 42652 42674
imp 42675 89
spec 42637 5 5693
mp 42652 5693 5693
= 7 404
imp 42679 89
all 42680
imp 42681 89
* 1 404
+ 42683 5
= 532 42684
imp 42685 89
all 42686
imp 42687 89
imp 42688 89
imp 42682 42689
imp 42690 89
+ 9874 1
* 910 384
s 42693
= 42692 42694
imp 42695 89
all 42696
imp 42697 89
* 1 42694
+ 42699 3746
= 532 42700
imp 42701 89
all 42702
imp 42703 89
imp 42704 89
imp 42698 42705
imp 42706 89
imp 42691 42707
imp 3531 42708
* 761 532
s 42710
= 760 42711
imp 42712 89
all 42713
imp 42714 89
* 1 42711
+ 42716 758
= 539 42717
imp 42718 89
all 42719
imp 42720 89
imp 42721 89
imp 42715 42722
imp 42723 89
imp 548 42724
imp 4137 42725
all 42726
spec 42727 5 5693
spec 42709 1 42728
imp 22379 15895
imp 3501 42730
spec 19049 532 19050
spec 42731 849 42732
mp 1629 42733 5693
mp 22366 42734 22396
mp 39028 42729 42735
mp 823 42736 5693
intro 42737
intro 42738
gen 42739
gen 42740
mp 42671 5693 42741
mp 14345 42742 5693
intro 42743
mp 42673 42678 42744
intro 42745
mp 42676 42677 42746
intro 42747
mp 42639 42640 42748
intro 42749
mp 28934 5693 42750
+ 1038 1
* 1081 17
s 42753
= 42752 42754
imp 42755 89
all 42756
imp 42757 89
* 1 42754
+ 42759 1037
= 117 42760
imp 42761 89
all 42762
imp 42763 89
imp 42764 89
imp 42758 42765
imp 42766 89
= 582 42754
imp 42768 89
all 42769
imp 42770 89
+ 42759 132
= 117 42772
imp 42773 89
all 42774
imp 42775 89
imp 42776 89
imp 42771 42777
imp 42778 89
imp 14389 6394
imp 36018 42780
= 174 15093
imp 42782 89
all 42783
imp 42784 89
+ 15098 17
= 384 42786
imp 42787 89
all 42788
imp 42789 89
imp 42790 89
imp 42785 42791
imp 42792 89
imp 15106 109
imp 42793 42794
all 42795
= 174 404
imp 42797 89
all 42798
imp 42799 89
+ 42683 17
= 532 42801
imp 42802 89
all 42803
imp 42804 89
imp 42805 89
imp 42800 42806
imp 42807 89
imp 42691 109
imp 42808 42809
all 42810
all 42811
= 539 482
imp 42813 89
all 42814
imp 42815 89
imp 42816 89
imp 480 42817
imp 42818 89
= 539 637
imp 42820 89
all 42821
imp 42822 89
imp 42823 89
imp 636 42824
imp 42825 89
imp 42826 109
imp 42819 42827
all 42828
all 42829
all 42830
spec 650 17 5693
spec 42831 5 42832
spec 42812 581 42833
spec 42796 117 42834
spec 42781 591 42835
mp 42779 42836 5693
= 7 14573
imp 42838 89
all 42839
imp 42840 89
+ 14578 5
= 132 42842
imp 42843 89
all 42844
imp 42845 89
imp 42846 89
imp 42841 42847
imp 42848 89
+ 1244 1
= 42850 14376
imp 42851 89
all 42852
imp 42853 89
+ 14381 1243
= 132 42855
imp 42856 89
all 42857
imp 42858 89
imp 42859 89
imp 42854 42860
imp 42861 89
imp 42849 42862
imp 7171 42863
imp 39028 42668
all 42865
spec 42866 132 5693
spec 42864 1 42867
spec 97 581 5693
mp 6803 42868 42869
mp 14345 42870 5693
mp 42767 42837 42871
mp 42586 42751 42872
intro 42873
mp 42589 42600 42874
intro 42875
mp 42599 5693 42876
intro 42877
gen 42878
mp 14347 14361 42879
intro 42880
dne 42881
intro 42882
mp 1615 5693 36121
intro 42884
dne 42885
mp 1013 42883 42886
intro 42887
mp 856 5693 5693
intro 42889
intro 42890
mp 1615 5693 42891
intro 42892
dne 42893
mp 856 42888 42894
intro 42895
mp 1616 5693 5693
intro 42897
intro 42898
mp 1618 5693 42899
intro 42900
dne 42901
mp 1616 42896 42902
intro 42903
mp 1618 5693 15253
intro 42905
dne 42906
mp 753 42904 42907
intro 42908
mp 1619 42909 5693
mp 42592 5693 42910
intro 42911
gen 42912
mp 1621 5693 42913
intro 42914
dne 42915
mp 42585 5693 42916
intro 42917
gen 42918
mp 1624 5693 42919
intro 42920
dne 42921
intro 42922
gen 42923
gen 42924
mp 1654 42584 42925
intro 42926
mp 1601 5693 21391
intro 42928
dne 42929
mp 1599 33952 42930
intro 42931
mp 780 5693 5693
intro 42933
intro 42934
mp 1601 5693 42935
intro 42936
dne 42937
mp 780 42932 42938
intro 42939
mp 1602 5693 5693
intro 42941
intro 42942
mp 1604 5693 42943
intro 42944
dne 42945
mp 1602 42940 42946
intro 42947
mp 1604 5693 15253
intro 42949
dne 42950
mp 753 42948 42951
intro 42952
mp 1605 42953 5693
mp 6449 5693 42954
intro 42955
gen 42956
mp 1607 5693 42957
intro 42958
dne 42959
mp 33948 5693 42960
intro 42961
gen 42962
mp 1610 5693 42963
intro 42964
dne 42965
intro 42966
gen 42967
mp 1614 42927 42968
intro 42969
mp 191 5693 15929
intro 42971
dne 42972
intro 42973
gen 42974
gen 42975
mp 1587 42970 42976
intro 42977
* 55 51
= 42979 1
= 5907 5
+ 0 17
= 42982 17
= 42979 5
imp 3418 1501
imp 1340 1561
imp 42986 89
imp 42987 89
imp 34302 42988
imp 42989 89
imp 42990 89
all 42991
imp 42992 89
imp 42993 89
all 42994
imp 42995 89
imp 42996 89
all 42997
imp 42998 89
imp 42999 89
all 43000
imp 43001 89
imp 17378 43002
imp 43003 89
imp 42985 43004
imp 43005 89
imp 42984 43006
imp 1643 43007
imp 792 43008
imp 1678 43009
imp 42983 43010
= 1503 117
imp 2922 1501
imp 2036 1561
imp 43014 89
imp 43015 89
imp 2928 43016
imp 43017 89
imp 43018 89
all 43019
imp 43020 89
imp 43021 89
all 43022
imp 43023 89
imp 43024 89
all 43025
imp 43026 89
imp 43027 89
all 43028
imp 43029 89
imp 2927 43030
imp 43031 89
imp 43013 43032
imp 43033 89
imp 1554 43034
imp 1269 43035
imp 1552 43036
imp 36799 43037
imp 43012 43038
all 43039
= 20858 132
imp 35397 1501
imp 1744 1561
imp 43043 89
imp 43044 89
imp 35399 43045
imp 43046 89
imp 43047 89
all 43048
imp 43049 89
imp 43050 89
all 43051
imp 43052 89
imp 43053 89
all 43054
imp 43055 89
imp 43056 89
all 43057
imp 43058 89
imp 18320 43059
imp 43060 89
imp 43042 43061
imp 43062 89
imp 1554 43063
imp 28934 43064
imp 1552 43065
imp 1528 43066
imp 43041 43067
all 43068
all 43069
imp 35439 1501
imp 4073 1561
imp 43072 89
imp 43073 89
imp 35445 43074
imp 43075 89
imp 43076 89
all 43077
imp 43078 89
imp 43079 89
all 43080
imp 43081 89
imp 43082 89
all 43083
imp 43084 89
imp 43085 89
all 43086
imp 43087 89
imp 35444 43088
imp 43089 89
imp 43071 43090
imp 43091 89
imp 1554 43092
imp 1269 43093
imp 1552 43094
imp 1201 43095
imp 35372 43096
all 43097
all 43098
all 43099
imp 35485 1372
imp 1552 1460
imp 43102 89
imp 43103 89
imp 1417 43104
imp 43105 89
imp 43106 89
imp 35491 43107
imp 43108 89
imp 43109 89
all 43110
imp 43111 89
imp 43112 89
all 43113
imp 43114 89
imp 43115 89
all 43116
imp 43117 89
imp 43118 89
all 43119
imp 43120 89
imp 35490 43121
imp 43122 89
imp 43101 43123
imp 43124 89
imp 1366 43125
imp 1269 43126
imp 1552 43127
imp 1340 43128
imp 34302 43129
all 43130
all 43131
all 43132
all 43133
spec 38703 0 38704
spec 43134 51 43135
spec 43100 5 43136
spec 43070 1 43137
spec 43040 51 43138
spec 43011 1 43139
spec 3 5 5693
mp 42981 43140 43141
mp 848 43142 5693
mp 792 43143 5693
mp 848 43144 5693
* 739 51
= 43146 1
= 43146 52
refl 42979
law 43149
subst 43148 55 1 9005 43150
subst 43147 52 1 27711 43151
mp 42980 43145 43152
mp 35393 5693 43153
intro 43154
gen 43155
mp 892 36745 43156
intro 43157
dne 43158
gen 43159
mp 1583 42978 43160
intro 43161
spec 186 532 5693
imp 3105 22375
imp 26244 43164
= 6526 17
imp 43166 89
all 43167
imp 43168 89
imp 113 23165
imp 43169 43170
all 43171
spec 130 849 5693
spec 43172 384 43173
spec 43165 532 43174
mp 1371 43175 5693
mp 1378 43176 42047
mp 38636 43163 43177
intro 43178
dne 43179
intro 43180
mp 1373 5693 43181
= 7540 799
imp 28434 34825
imp 43184 89
imp 43185 89
imp 2408 43186
imp 43187 89
imp 43188 89
imp 4073 43189
imp 43190 89
imp 43191 89
imp 43183 43192
imp 43193 89
imp 43194 89
all 43195
imp 43196 89
imp 43197 89
all 43198
imp 43199 89
imp 43200 89
all 43201
imp 43202 89
spec 1478 117 5693
= 6206 710
= 1367 1719
imp 43206 89
all 43207
imp 43208 89
+ 1724 539
= 17 43210
imp 43211 89
all 43212
imp 43213 89
imp 43214 89
imp 43209 43215
imp 43216 89
imp 43217 89
imp 1716 43218
imp 43219 89
imp 43220 89
imp 753 43221
imp 43222 89
imp 43223 89
all 43224
imp 43225 89
imp 43226 89
all 43227
imp 43228 89
imp 39918 89
imp 28884 43230
imp 43231 89
imp 43232 89
imp 1779 43233
imp 43234 89
imp 43235 89
imp 43229 43236
imp 43237 89
imp 43238 89
imp 43205 43239
imp 43240 89
imp 43241 89
all 43242
imp 43243 89
imp 43244 89
all 43245
imp 43246 89
spec 43201 17 5693
= 6204 539
= 4039 1754
imp 43250 89
all 43251
imp 43252 89
+ 1759 532
= 17 43254
imp 43255 89
all 43256
imp 43257 89
imp 43258 89
imp 43253 43259
imp 43260 89
imp 43261 89
imp 1751 43262
imp 43263 89
imp 43264 89
imp 753 43265
imp 43266 89
imp 43267 89
all 43268
imp 43269 89
imp 43270 89
all 43271
imp 43272 89
imp 39911 89
imp 28934 43274
imp 43275 89
imp 43276 89
imp 1340 43277
imp 43278 89
imp 43279 89
imp 43273 43280
imp 43281 89
imp 43282 89
imp 43249 43283
imp 43284 89
imp 43285 89
all 43286
imp 43287 89
spec 43245 5 5693
spec 43286 1 5693
mp 1304 5693 5693
mp 1340 5693 5693
mp 1366 42322 5693
intro 43293
mp 1858 34962 43294
intro 43295
mp 1974 43292 43296
intro 43297
mp 1977 43291 43298
intro 43299
mp 1980 43290 43300
intro 43301
mp 43288 43289 43302
intro 43303
mp 43247 43248 43304
intro 43305
mp 43203 43204 43306
intro 43307
intro 43308
mp 1481 43182 43309
intro 43310
intro 43311
intro 43312
intro 43313
intro 43314
intro 43315
gen 43316
gen 43317
gen 43318
gen 43319
gen 43320
gen 43321
gen 43322
mp 1496 43162 43323
intro 43324
mp 1163 5693 17781
spec 19049 1 19050
spec 19103 5 43327
mp 191 43328 5693
mp 209 43329 5693
mp 19128 19129 43330
intro 43331
dne 43332
intro 43333
mp 1296 43326 43334
intro 43335
intro 43336
gen 43337
gen 43338
mp 1302 43325 43339
intro 43340
imp 26533 89
spec 26532 1 5693
intro 5693
mp 1152 5693 43344
mp 122 5693 5693
intro 43346
dne 43347
intro 43348
mp 1153 43345 43349
intro 43350
mp 1156 43343 43351
intro 43352
mp 43342 5693 43353
intro 43354
gen 43355
mp 208 21064 43356
intro 43357
dne 43358
mp 1159 5693 43359
intro 43360
= 8980 5
imp 209 43362
imp 113 1162
imp 43364 89
imp 43363 43365
imp 43366 89
spec 1157 0 5693
= 10697 1
spec 218 5 21162
mp 209 43370 5693
mp 113 43371 5693
subst 43369 1 5 43372 10701
intro 43373
mp 43363 5693 43374
mp 43364 43375 17781
intro 43376
mp 43367 43368 43377
intro 43378
mp 1159 5693 43379
intro 43380
mp 205 43361 43381
intro 43382
dne 43383
gen 43384
gen 43385
mp 1161 43341 43386
intro 43387
imp 1150 1124
all 43389
imp 3412 89
all 43391
imp 43392 89
ind 1150
spec 43391 51 5693
mp 969 43395 5693
intro 43396
mp 43393 43394 43397
spec 1124 1 5693
intro 43399
gen 43400
mp 43390 43398 43401
mp 1151 43388 43402
intro 43403
imp 5044 89
all 43405
imp 43406 89
imp 1124 43407
all 43408
imp 5003 89
all 43410
imp 43411 89
ind 1124
spec 43410 0 5693
mp 992 43414 5693
intro 43415
mp 43412 43413 43416
imp 5436 89
all 43418
imp 43419 89
imp 13515 89
imp 5202 43421
spec 1120 5 5693
spec 43422 1 43423
mp 1028 43424 5693
imp 5339 89
all 43426
imp 43427 89
* 173 13
spec 43426 43429 5693
mp 1112 5693 5693
intro 43431
intro 43432
mp 1114 5693 43433
intro 43434
dne 43435
mp 1112 43430 43436
intro 43437
mp 43428 5693 43438
intro 43439
gen 43440
mp 1117 43425 43441
intro 43442
dne 43443
mp 43420 5693 43444
intro 43445
gen 43446
mp 1123 5693 43447
intro 43448
dne 43449
intro 43450
gen 43451
mp 43409 43417 43452
mp 1125 43404 43453
intro 43454
* 849 13583
s 43456
+ 43457 1
= 43458 5311
imp 43459 89
all 43460
imp 43461 89
+ 5316 43456
= 17 43463
imp 43464 89
all 43465
imp 43466 89
imp 43467 89
imp 43462 43468
imp 43469 89
imp 43470 89
imp 5308 43471
imp 43472 89
imp 43473 89
imp 909 43474
imp 43475 89
imp 43476 89
imp 753 43477
imp 43478 89
imp 43479 89
all 43480
imp 43481 89
imp 43482 89
all 43483
imp 43484 89
imp 43485 89
imp 12398 43486
imp 43487 89
imp 43488 89
all 43489
imp 43490 89
* 993 22736
s 43492
+ 43493 1
= 43494 6825
imp 43495 89
all 43496
imp 43497 89
+ 6830 43492
= 17 43499
imp 43500 89
all 43501
imp 43502 89
imp 43503 89
imp 43498 43504
imp 43505 89
imp 43506 89
imp 12978 43507
imp 43508 89
imp 43509 89
imp 909 43510
imp 43511 89
imp 43512 89
imp 753 43513
imp 43514 89
imp 43515 89
all 43516
imp 43517 89
imp 43518 89
all 43519
imp 43520 89
imp 43521 89
imp 13542 43522
imp 43523 89
imp 43524 89
all 43525
imp 43526 89
+ 117 539
* 1067 43528
s 43529
+ 43530 1
= 43531 7142
imp 43532 89
all 43533
imp 43534 89
+ 7147 43529
= 17 43536
imp 43537 89
all 43538
imp 43539 89
imp 43540 89
imp 43535 43541
imp 43542 89
imp 43543 89
imp 13032 43544
imp 43545 89
imp 43546 89
imp 909 43547
imp 43548 89
imp 43549 89
imp 753 43550
imp 43551 89
imp 43552 89
all 43553
imp 43554 89
imp 43555 89
all 43556
imp 43557 89
imp 43558 89
imp 13642 43559
imp 43560 89
imp 43561 89
all 43562
imp 43563 89
spec 43562 1 5693
= 132 902
imp 43566 89
all 43567
imp 43568 89
imp 43569 89
imp 900 43570
imp 43571 89
= 539 923
imp 43573 89
all 43574
imp 43575 89
imp 43576 89
imp 921 43577
imp 43578 89
= 539 942
imp 43580 89
all 43581
imp 43582 89
imp 43583 89
imp 940 43584
imp 43585 89
imp 43579 43586
imp 42819 43587
imp 5048 43588
all 43589
all 43590
all 43591
imp 43592 42631
imp 43593 89
imp 43594 89
imp 43572 43595
imp 43596 89
imp 43597 89
imp 42607 43598
imp 43599 89
imp 43600 89
all 43601
imp 43602 89
spec 13540 17 5693
= 236 5540
imp 43605 89
all 43606
imp 43607 89
+ 15281 0
= 117 43609
imp 43610 89
all 43611
imp 43612 89
imp 43613 89
imp 43608 43614
imp 43615 89
= 7 42694
imp 43617 89
all 43618
imp 43619 89
+ 42699 5
= 532 43621
imp 43622 89
all 43623
imp 43624 89
imp 43625 89
imp 43620 43626
imp 43627 89
* 934 384
s 43629
= 933 43630
imp 43631 89
all 43632
imp 43633 89
* 1 43630
+ 43635 931
= 532 43636
imp 43637 89
all 43638
imp 43639 89
imp 43640 89
imp 43634 43641
imp 43642 89
imp 43628 43643
imp 42808 43644
imp 1032 43645
all 43646
all 43647
all 43648
imp 43649 14346
imp 43650 89
imp 43651 89
imp 43616 43652
imp 43653 89
imp 43654 89
imp 42652 43655
imp 43656 89
spec 43601 5 5693
mp 43616 5693 5693
= 2213 1313
imp 43660 89
all 43661
imp 43662 89
* 581 532
s 43664
= 685 43665
imp 43666 89
all 43667
imp 43668 89
* 1 43665
+ 43670 117
= 539 43671
imp 43672 89
all 43673
imp 43674 89
imp 43675 89
imp 43669 43676
imp 43677 89
* 860 532
s 43679
= 7 43680
imp 43681 89
all 43682
imp 43683 89
* 1 43680
+ 43685 5
= 539 43686
imp 43687 89
all 43688
imp 43689 89
imp 43690 89
imp 43684 43691
imp 43692 89
* 5014 532
s 43694
= 14635 43695
imp 43696 89
all 43697
imp 43698 89
* 1 43695
+ 43700 14633
= 539 43701
imp 43702 89
all 43703
imp 43704 89
imp 43705 89
imp 43699 43706
imp 43707 89
imp 43693 43708
imp 43678 43709
imp 43663 43710
= 1884 1752
imp 43712 89
all 43713
imp 43714 89
* 583 539
s 43716
= 174 43717
imp 43718 89
all 43719
imp 43720 89
* 1 43717
+ 43722 17
= 710 43723
imp 43724 89
all 43725
imp 43726 89
imp 43727 89
imp 43721 43728
imp 43729 89
* 1081 539
s 43731
= 7 43732
imp 43733 89
all 43734
imp 43735 89
* 1 43732
+ 43737 5
= 710 43738
imp 43739 89
all 43740
imp 43741 89
imp 43742 89
imp 43736 43743
imp 43744 89
* 1082 539
s 43746
= 14689 43747
imp 43748 89
all 43749
imp 43750 89
* 1 43747
+ 43752 13060
= 710 43753
imp 43754 89
all 43755
imp 43756 89
imp 43757 89
imp 43751 43758
imp 43759 89
imp 43745 43760
imp 43730 43761
imp 43715 43762
all 43763
* 303 710
s 43765
= 174 43766
imp 43767 89
all 43768
imp 43769 89
* 1 43766
+ 43771 17
= 799 43772
imp 43773 89
all 43774
imp 43775 89
imp 43776 89
imp 43770 43777
imp 43778 89
* 910 710
s 43780
= 7 43781
imp 43782 89
all 43783
imp 43784 89
* 1 43781
+ 43786 5
= 799 43787
imp 43788 89
all 43789
imp 43790 89
imp 43791 89
imp 43785 43792
imp 43793 89
* 934 710
s 43795
= 933 43796
imp 43797 89
all 43798
imp 43799 89
* 1 43796
+ 43801 931
= 799 43802
imp 43803 89
all 43804
imp 43805 89
imp 43806 89
imp 43800 43807
imp 43808 89
imp 43794 43809
imp 43779 43810
imp 12581 43811
all 43812
all 43813
spec 43814 17 5693
spec 43764 5 43815
spec 43711 1 43816
= 2213 799
imp 43818 89
all 43819
imp 43820 89
imp 22389 14778
imp 43821 43822
spec 14791 539 14792
spec 43823 993 43824
mp 1032 43825 5693
spec 107 539 5693
mp 22370 43826 43827
mp 5144 43817 43828
mp 42808 43829 5693
mp 43628 43830 5693
intro 43831
intro 43832
intro 43833
gen 43834
gen 43835
gen 43836
mp 43649 5693 43837
mp 14345 43838 5693
intro 43839
mp 43651 43659 43840
intro 43841
mp 43654 42678 43842
intro 43843
mp 43657 43658 43844
intro 43845
mp 43603 43604 43846
intro 43847
mp 13542 5693 43848
= 174 2161
imp 43850 89
all 43851
imp 43852 89
imp 43853 31517
all 43854
all 43855
imp 43856 89
imp 43506 43857
imp 43858 89
imp 43859 89
all 43860
imp 43861 89
imp 43862 89
all 43863
= 174 1828
imp 43865 89
all 43866
imp 43867 89
imp 43868 720
all 43869
all 43870
imp 43871 89
imp 13044 43872
imp 43873 89
imp 43874 89
all 43875
imp 43876 89
imp 43877 89
all 43878
imp 43879 89
* 581 6217
imp 808 345
imp 703 43882
all 43883
all 43884
imp 43885 89
imp 699 43886
imp 43887 89
imp 43888 89
all 43889
imp 43890 89
imp 43891 89
all 43892
imp 43893 89
all 43894
= 1166 712
imp 43896 89
all 43897
imp 43898 89
imp 43899 89
imp 709 43900
imp 43901 89
imp 43902 345
imp 703 43903
all 43904
all 43905
imp 43906 89
imp 699 43907
imp 43908 89
imp 43909 89
all 43910
imp 43911 89
imp 43912 89
all 43913
imp 43914 89
all 43915
all 43916
spec 735 17 5693
spec 43917 5 43918
spec 43895 860 43919
spec 43880 43881 43920
* 1067 22741
s 43922
+ 43923 1
= 43924 7142
imp 43925 89
all 43926
imp 43927 89
+ 7147 43922
= 17 43929
imp 43930 89
all 43931
imp 43932 89
imp 43933 89
imp 43928 43934
imp 43935 89
imp 43936 89
imp 13032 43937
imp 43938 89
imp 43939 89
imp 909 43940
imp 43941 89
imp 43942 89
imp 753 43943
imp 43944 89
imp 43945 89
all 43946
imp 43947 89
imp 43948 89
all 43949
imp 43950 89
* 1313 30117
s 43952
+ 43953 1
= 43954 7196
imp 43955 89
all 43956
imp 43957 89
+ 7201 43952
= 17 43959
imp 43960 89
all 43961
imp 43962 89
imp 43963 89
imp 43958 43964
imp 43965 89
imp 43966 89
imp 13117 43967
imp 43968 89
imp 43969 89
imp 909 43970
imp 43971 89
imp 43972 89
imp 753 43973
imp 43974 89
imp 43975 89
all 43976
imp 43977 89
imp 43978 89
all 43979
imp 43980 89
= 117 746
imp 43982 89
all 43983
imp 43984 89
imp 43985 89
imp 744 43986
imp 43987 89
= 117 902
imp 43989 89
all 43990
imp 43991 89
imp 43992 89
imp 900 43993
imp 43994 89
= 532 923
imp 43996 89
all 43997
imp 43998 89
imp 43999 89
imp 921 44000
imp 44001 89
= 532 942
imp 44003 89
all 44004
imp 44005 89
imp 44006 89
imp 940 44007
imp 44008 89
imp 44002 44009
imp 6311 44010
imp 13028 44011
all 44012
all 44013
all 44014
= 117 43929
imp 44016 89
all 44017
imp 44018 89
imp 44019 89
imp 43928 44020
imp 44021 89
imp 44022 89
imp 44015 44023
imp 44024 89
imp 44025 89
imp 43995 44026
imp 44027 89
imp 44028 89
imp 43988 44029
imp 44030 89
imp 44031 89
all 44032
imp 44033 89
spec 43979 5 5693
spec 44032 1 5693
= 738 31670
imp 44037 89
all 44038
imp 44039 89
+ 31675 51
= 384 44041
imp 44042 89
all 44043
imp 44044 89
imp 44045 89
imp 44040 44046
imp 44047 89
= 236 4141
imp 44049 89
all 44050
imp 44051 89
= 236 1068
imp 44053 89
all 44054
imp 44055 89
* 51 384
s 44057
= 7 44058
imp 44059 89
all 44060
imp 44061 89
* 1 44058
+ 44063 5
= 532 44064
imp 44065 89
all 44066
imp 44067 89
imp 44068 89
imp 44062 44069
imp 44070 89
imp 44071 6271
imp 44056 44072
spec 43855 0 5693
spec 44073 51 44074
spec 240 849 5693
mp 44052 44075 44076
mp 44048 44077 5693
mp 753 5693 44078
= 236 9782
imp 44080 89
all 44081
imp 44082 89
* 1 9782
+ 44084 0
= 384 44085
imp 44086 89
all 44087
imp 44088 89
imp 44089 89
imp 44083 44090
imp 44091 89
= 738 4141
imp 44093 89
all 44094
imp 44095 89
= 738 1068
imp 44097 89
all 44098
imp 44099 89
= 7 5468
imp 44101 89
all 44102
imp 44103 89
* 1 5468
+ 44105 5
= 532 44106
imp 44107 89
all 44108
imp 44109 89
imp 44110 89
imp 44104 44111
imp 44112 89
imp 44113 15301
imp 44100 44114
spec 43855 51 5693
spec 44115 0 44116
= 738 6
imp 44118 89
all 44119
imp 44120 89
imp 249 44121
spec 180 51 5693
spec 44122 849 44123
mp 31665 44124 31688
mp 44096 44117 44125
mp 44092 44126 5693
mp 909 5693 44127
* 934 539
s 44129
= 933 44130
imp 44131 89
all 44132
imp 44133 89
* 1 44130
+ 44135 931
= 710 44136
imp 44137 89
all 44138
imp 44139 89
imp 44140 89
imp 44134 44141
imp 44142 89
+ 934 1
= 44144 1828
imp 44145 89
all 44146
imp 44147 89
+ 5014 1
= 44149 1898
imp 44150 89
all 44151
imp 44152 89
* 5014 710
s 44154
= 7 44155
imp 44156 89
all 44157
imp 44158 89
* 1 44155
+ 44160 5
= 799 44161
imp 44162 89
all 44163
imp 44164 89
imp 44165 89
imp 44159 44166
imp 44167 89
* 5014 384
s 44169
= 7 44170
imp 44171 89
all 44172
imp 44173 89
* 1 44170
+ 44175 5
= 532 44176
imp 44177 89
all 44178
imp 44179 89
imp 44180 89
imp 44174 44181
imp 44182 89
imp 44168 44183
imp 44153 44184
* 173 8
= 174 4205
imp 44187 89
all 44188
imp 44189 89
imp 31835 548
imp 44190 44191
all 44192
spec 44193 761 5693
spec 44185 44186 44194
= 44149 6
imp 44196 89
all 44197
imp 44198 89
imp 14778 44199
spec 180 761 5693
spec 44200 1313 44201
mp 5373 44202 5693
mp 44148 44195 44203
* 910 539
s 44205
= 7 44206
imp 44207 89
all 44208
imp 44209 89
* 1 44206
+ 44211 5
= 710 44212
imp 44213 89
all 44214
imp 44215 89
imp 44216 89
imp 44210 44217
imp 44218 89
* 581 710
s 44220
= 685 44221
imp 44222 89
all 44223
imp 44224 89
* 1 44221
+ 44226 117
= 799 44227
imp 44228 89
all 44229
imp 44230 89
imp 44231 89
imp 44225 44232
imp 44233 89
* 860 710
s 44235
= 7 44236
imp 44237 89
all 44238
imp 44239 89
* 1 44236
+ 44241 5
= 799 44242
imp 44243 89
all 44244
imp 44245 89
imp 44246 89
imp 44240 44247
imp 44248 89
= 14635 44155
imp 44250 89
all 44251
imp 44252 89
+ 44160 14633
= 799 44254
imp 44255 89
all 44256
imp 44257 89
imp 44258 89
imp 44253 44259
imp 44260 89
imp 44249 44261
imp 44234 44262
imp 31709 44263
= 1884 1427
imp 44265 89
all 44266
imp 44267 89
* 583 799
s 44269
= 174 44270
imp 44271 89
all 44272
imp 44273 89
* 1 44270
+ 44275 17
= 1166 44276
imp 44277 89
all 44278
imp 44279 89
imp 44280 89
imp 44274 44281
imp 44282 89
* 1081 799
s 44284
= 7 44285
imp 44286 89
all 44287
imp 44288 89
* 1 44285
+ 44290 5
= 1166 44291
imp 44292 89
all 44293
imp 44294 89
imp 44295 89
imp 44289 44296
imp 44297 89
* 1082 799
s 44299
= 14689 44300
imp 44301 89
all 44302
imp 44303 89
* 1 44300
+ 44305 13060
= 1166 44306
imp 44307 89
all 44308
imp 44309 89
imp 44310 89
imp 44304 44311
imp 44312 89
imp 44298 44313
imp 44283 44314
imp 44268 44315
all 44316
* 303 1166
s 44318
= 174 44319
imp 44320 89
all 44321
imp 44322 89
* 1 44319
+ 44324 17
= 1305 44325
imp 44326 89
all 44327
imp 44328 89
imp 44329 89
imp 44323 44330
imp 44331 89
* 910 1166
s 44333
= 7 44334
imp 44335 89
all 44336
imp 44337 89
* 1 44334
+ 44339 5
= 1305 44340
imp 44341 89
all 44342
imp 44343 89
imp 44344 89
imp 44338 44345
imp 44346 89
* 934 1166
s 44348
= 933 44349
imp 44350 89
all 44351
imp 44352 89
* 1 44349
+ 44354 931
= 1305 44355
imp 44356 89
all 44357
imp 44358 89
imp 44359 89
imp 44353 44360
imp 44361 89
imp 44347 44362
imp 44332 44363
imp 13913 44364
all 44365
all 44366
spec 44367 17 5693
spec 44317 5 44368
spec 44264 1 44369
mp 5373 44370 5693
all 44193
= 174 7055
imp 44373 89
all 44374
imp 44375 89
imp 31888 719
imp 44376 44377
all 44378
all 44379
= 582 1898
imp 44381 89
all 44382
imp 44383 89
= 7 44221
imp 44385 89
all 44386
imp 44387 89
+ 44226 5
= 799 44389
imp 44390 89
all 44391
imp 44392 89
imp 44393 89
imp 44388 44394
imp 44395 89
imp 31858 44396
imp 44384 44397
imp 44380 44398
= 174 7268
imp 44400 89
all 44401
imp 44402 89
imp 31911 808
imp 44403 44404
all 44405
all 44406
imp 548 31835
imp 44190 44408
imp 44407 44409
all 44410
imp 31935 31835
imp 531 44412
all 44413
all 44414
imp 719 31888
imp 816 44416
imp 44415 44417
all 44418
all 44419
imp 31974 31942
imp 531 44421
all 44422
all 44423
imp 31953 31911
imp 816 44425
imp 44424 44426
all 44427
all 44428
all 44429
* 173 1418
s 44431
= 7 44432
imp 44433 89
all 44434
imp 44435 89
* 1 44432
+ 44437 5
= 1381 44438
imp 44439 89
all 44440
imp 44441 89
imp 44442 89
imp 44436 44443
imp 44444 89
imp 44445 548
imp 531 44446
all 44447
all 44448
imp 823 31935
imp 816 44450
imp 44449 44451
all 44452
all 44453
all 44454
all 44455
= 7357 801
imp 44457 89
all 44458
imp 44459 89
imp 44460 89
imp 798 44461
imp 44462 89
imp 44463 548
imp 531 44464
all 44465
all 44466
= 1418 541
imp 44468 89
all 44469
imp 44470 89
imp 44471 89
imp 538 44472
imp 44473 89
imp 823 44474
imp 816 44475
imp 44467 44476
all 44477
all 44478
all 44479
all 44480
all 44481
spec 832 539 5693
spec 44482 532 44483
spec 44456 132 44484
spec 44430 117 44485
spec 44420 2161 44486
spec 44411 17 44487
spec 44399 5 44488
mp 44372 44489 5693
= 685 910
imp 44491 89
all 44492
imp 44493 89
= 582 860
imp 44495 89
all 44496
imp 44497 89
imp 14778 17366
imp 44498 44499
spec 32982 761 32983
spec 44500 2161 44501
spec 107 173 5693
mp 44494 44502 44503
mp 12974 44504 5693
mp 6807 44490 44505
mp 489 44506 5693
mp 32174 44371 44507
= 2213 1898
imp 44509 89
all 44510
imp 44511 89
imp 31724 44249
imp 44512 44513
imp 44380 44514
spec 44411 173 44487
spec 44515 1 44516
mp 44372 44517 5693
mp 12974 44518 5693
mp 930 44519 5693
mp 44219 44508 44520
mp 44143 44204 44521
intro 44522
imp 31734 17366
spec 272 173 5693
spec 44524 1313 44525
mp 12974 44526 5693
mp 21823 32030 44527
mp 27599 32029 44528
mp 31693 44529 5693
mp 21445 31737 44530
mp 5373 44523 44531
mp 949 5693 44532
intro 44533
* 6 2287
s 44535
+ 44536 1
s 32039
* 44538 384
s 44539
= 44537 44540
imp 44541 89
all 44542
imp 44543 89
* 1 44540
+ 44545 44535
= 532 44546
imp 44547 89
all 44548
imp 44549 89
imp 44550 89
imp 44544 44551
imp 44552 89
* 1717 19101
s 44554
+ 44555 1
s 1898
* 44557 384
s 44558
= 44556 44559
imp 44560 89
all 44561
imp 44562 89
* 1 44559
+ 44564 44554
= 532 44565
imp 44566 89
all 44567
imp 44568 89
imp 44569 89
imp 44563 44570
imp 44571 89
= 4039 32074
imp 44573 89
all 44574
imp 44575 89
+ 32079 532
= 384 44577
imp 44578 89
all 44579
imp 44580 89
imp 44581 89
imp 44576 44582
imp 44583 89
= 1367 32101
imp 44585 89
all 44586
imp 44587 89
+ 32106 539
= 532 44589
imp 44590 89
all 44591
imp 44592 89
imp 44593 89
imp 44588 44594
imp 44595 89
imp 32126 6272
imp 44596 44597
spec 32159 384 32212
spec 44598 5 44599
* 1752 539
s 44601
= 4039 44602
imp 44603 89
all 44604
imp 44605 89
* 1 44602
+ 44607 532
= 710 44608
imp 44609 89
all 44610
imp 44611 89
imp 44612 89
imp 44606 44613
imp 44614 89
= 7589 1828
imp 44616 89
all 44617
imp 44618 89
= 7904 1898
imp 44620 89
all 44621
imp 44622 89
* 1717 710
s 44624
= 7 44625
imp 44626 89
all 44627
imp 44628 89
* 1 44625
+ 44630 5
= 799 44631
imp 44632 89
all 44633
imp 44634 89
imp 44635 89
imp 44629 44636
imp 44637 89
imp 44638 32126
imp 44623 44639
spec 44193 799 5693
spec 44640 384 44641
imp 14839 14839
imp 7908 44643
= 8728 17
imp 44645 89
all 44646
imp 44647 89
= 8728 5
imp 44649 89
all 44650
imp 44651 89
imp 113 44652
imp 44648 44653
all 44654
spec 130 1313 5693
spec 44655 1313 44656
spec 44644 2161 44657
mp 7593 44658 7631
spec 107 1313 5693
mp 44619 44659 44660
mp 44619 44642 44661
mp 44615 44662 5693
mp 44584 44600 44663
mp 32087 44664 32266
* 1717 21585
s 44666
+ 44667 1
= 44668 44559
imp 44669 89
all 44670
imp 44671 89
+ 44564 44666
= 532 44673
imp 44674 89
all 44675
imp 44676 89
imp 44677 89
imp 44672 44678
imp 44679 89
* 1828 132
s 44681
= 7 44682
imp 44683 89
all 44684
imp 44685 89
* 1 44682
+ 44687 5
= 384 44688
imp 44689 89
all 44690
imp 44691 89
imp 44692 89
imp 44686 44693
imp 44694 89
= 6526 44682
imp 44696 89
all 44697
imp 44698 89
+ 44687 799
= 384 44700
imp 44701 89
all 44702
imp 44703 89
imp 44704 89
imp 44699 44705
imp 44706 89
= 7589 32059
imp 44708 89
all 44709
imp 44710 89
+ 32064 1166
= 532 44712
imp 44713 89
all 44714
imp 44715 89
imp 44716 89
imp 44711 44717
imp 44718 89
= 7 32059
imp 44720 89
all 44721
imp 44722 89
+ 32064 5
= 532 44724
imp 44725 89
all 44726
imp 44727 89
imp 44728 89
imp 44723 44729
imp 44730 89
imp 44731 32127
imp 44719 44732
* 4205 532
s 44734
= 174 44735
imp 44736 89
all 44737
imp 44738 89
* 1 44735
+ 44740 17
= 539 44741
imp 44742 89
all 44743
imp 44744 89
imp 44745 89
imp 44739 44746
imp 44747 89
= 7 44735
imp 44749 89
all 44750
imp 44751 89
+ 44740 5
= 539 44753
imp 44754 89
all 44755
imp 44756 89
imp 44757 89
imp 44752 44758
imp 44759 89
imp 44760 109
imp 44748 44761
all 44762
spec 32190 1313 32211
spec 44763 710 44764
spec 44733 1 44765
* 1828 539
s 44767
= 6526 44768
imp 44769 89
all 44770
imp 44771 89
* 1 44768
+ 44773 799
= 710 44774
imp 44775 89
all 44776
imp 44777 89
imp 44778 89
imp 44772 44779
imp 44780 89
= 29453 1828
imp 44782 89
all 44783
imp 44784 89
= 29561 1898
imp 44786 89
all 44787
imp 44788 89
* 1898 710
s 44790
= 7 44791
imp 44792 89
all 44793
imp 44794 89
* 1 44791
+ 44796 5
= 799 44797
imp 44798 89
all 44799
imp 44800 89
imp 44801 89
imp 44795 44802
imp 44803 89
imp 44804 44731
imp 44789 44805
spec 44193 1313 5693
spec 44806 710 44807
spec 97 2161 5693
mp 44785 44808 44809
mp 44781 44810 5693
mp 44707 44766 44811
= 174 32041
imp 44813 89
all 44814
imp 44815 89
+ 32046 17
= 532 44817
imp 44818 89
all 44819
imp 44820 89
imp 44821 89
imp 44816 44822
imp 44823 89
subst 44824 17 799 5693 5693
mp 44695 44812 44825
subst 44680 710 1 44826 5693
subst 44572 384 5 44665 44827
subst 44553 799 17 32055 44828
mp 949 5693 44829
intro 44830
mp 31693 44534 44831
intro 44832
dne 44833
intro 44834
intro 44835
intro 44836
gen 44837
gen 44838
gen 44839
mp 12978 5693 44840
mp 43506 44841 5693
intro 44842
mp 43509 44128 44843
intro 44844
mp 43512 44079 44845
intro 44846
mp 43515 44036 44847
intro 44848
mp 44034 44035 44849
intro 44850
intro 44851
mp 43856 5693 5693
intro 44853
intro 44854
mp 43858 5693 44855
intro 44856
dne 44857
mp 43856 44852 44858
intro 44859
mp 43506 5693 5693
intro 44861
intro 44862
mp 43858 5693 44863
intro 44864
dne 44865
mp 43506 44860 44866
intro 44867
mp 43859 44868 5693
mp 43981 5693 44869
intro 44870
gen 44871
mp 43861 5693 44872
intro 44873
dne 44874
mp 43951 5693 44875
intro 44876
gen 44877
mp 43864 43921 44878
intro 44879
dne 44880
mp 43521 43849 44881
intro 44882
mp 43524 43565 44883
intro 44884
mp 43564 5693 44885
intro 44886
gen 44887
mp 14347 14361 44888
intro 44889
dne 44890
intro 44891
mp 1015 5693 36121
intro 44893
dne 44894
mp 1013 44892 44895
intro 44896
mp 1001 5693 5693
intro 44898
intro 44899
mp 1015 5693 44900
intro 44901
dne 44902
mp 1001 44897 44903
intro 44904
mp 1016 5693 5693
intro 44906
intro 44907
mp 1018 5693 44908
intro 44909
dne 44910
mp 1016 44905 44911
intro 44912
mp 1018 5693 15237
intro 44914
dne 44915
mp 909 44913 44916
intro 44917
mp 1019 5693 5693
intro 44919
intro 44920
mp 1021 5693 44921
intro 44922
dne 44923
mp 1019 44918 44924
intro 44925
mp 1021 5693 15253
intro 44927
dne 44928
mp 753 44926 44929
intro 44930
mp 1022 44931 5693
mp 43527 5693 44932
intro 44933
gen 44934
mp 1024 5693 44935
intro 44936
dne 44937
mp 43491 5693 44938
intro 44939
gen 44940
mp 1027 5693 44941
intro 44942
dne 44943
intro 44944
gen 44945
gen 44946
mp 1121 43455 44947
intro 44948
s 737
= 44950 746
imp 44951 89
all 44952
imp 44953 89
imp 44954 89
imp 744 44955
imp 44956 89
= 44950 902
imp 44958 89
all 44959
imp 44960 89
imp 44961 89
imp 900 44962
imp 44963 89
= 44950 482
imp 44965 89
all 44966
imp 44967 89
imp 44968 89
imp 480 44969
imp 44970 89
= 44950 923
imp 44972 89
all 44973
imp 44974 89
imp 44975 89
imp 921 44976
imp 44977 89
= 44950 942
imp 44979 89
all 44980
imp 44981 89
imp 44982 89
imp 940 44983
imp 44984 89
imp 44978 44985
imp 44971 44986
imp 973 44987
all 44988
all 44989
all 44990
imp 44964 89
imp 44991 44992
imp 44993 89
imp 44994 89
imp 44964 44995
imp 44996 89
imp 44997 89
imp 44957 44998
imp 44999 89
imp 45000 89
all 45001
imp 45002 89
spec 990 44950 5693
s 10566
= 738 45005
imp 45006 89
all 45007
imp 45008 89
* 1 45005
+ 45010 51
= 44950 45011
imp 45012 89
all 45013
imp 45014 89
imp 45015 89
imp 45009 45016
imp 45017 89
* 737 51
s 45019
= 236 45020
imp 45021 89
all 45022
imp 45023 89
* 1 45020
+ 45025 0
= 44950 45026
imp 45027 89
all 45028
imp 45029 89
imp 45030 89
imp 45024 45031
imp 45032 89
* 303 51
s 45034
= 174 45035
imp 45036 89
all 45037
imp 45038 89
* 1 45035
+ 45040 17
= 44950 45041
imp 45042 89
all 45043
imp 45044 89
imp 45045 89
imp 45039 45046
imp 45047 89
* 910 51
s 45049
= 7 45050
imp 45051 89
all 45052
imp 45053 89
* 1 45050
+ 45055 5
= 44950 45056
imp 45057 89
all 45058
imp 45059 89
imp 45060 89
imp 45054 45061
imp 45062 89
* 934 51
s 45064
= 933 45065
imp 45066 89
all 45067
imp 45068 89
* 1 45065
+ 45070 931
= 44950 45071
imp 45072 89
all 45073
imp 45074 89
imp 45075 89
imp 45069 45076
imp 45077 89
imp 45063 45078
imp 45048 45079
imp 973 45080
all 45081
all 45082
all 45083
imp 45033 89
imp 45084 45085
imp 45086 89
imp 45087 89
imp 45033 45088
imp 45089 89
imp 45090 89
imp 45018 45091
imp 45092 89
spec 45001 51 5693
= 17073 45005
spec 45007 0 5693
= 1 45005
= 45005 1
= 45005 198
refl 45005
law 45100
subst 45099 10566 51 10571 45101
subst 45098 737 9647 9683 45102
subst 45097 45005 9647 45103 45101
subst 17076 9647 45005 45104 17088
mp 45095 45096 45105
intro 45106
mp 45009 5693 45107
* 51 45005
+ 45109 51
= 44950 45110
spec 45013 51 5693
= 44950 1
+ 51 9647
= 1 45110
= 45110 1
+ 9647 51
+ 9647 1
+ 51 236
= 45118 45119
spec 8968 51 8969
spec 45120 51 45121
= 45110 9178
= 45109 1
* 51 9647
= 45125 1
+ 10566 10566
= 45127 1
+ 51 10566
= 45129 236
refl 45129
law 45131
subst 45130 10566 51 10571 45132
+ 1 10566
= 45127 45134
refl 45127
law 45136
subst 45135 10566 51 10571 45137
subst 45128 45129 9647 45133 45138
spec 10674 51 10675
subst 45126 45127 9647 45139 45140
= 45109 55
refl 45109
law 45143
subst 45142 45005 9647 45103 45144
subst 45124 45125 9647 45141 45145
refl 45110
law 45147
subst 45123 45109 9647 45146 45148
subst 45116 45117 45114 45122 45149
subst 45115 45110 45114 45150 45148
s 9647
= 1 45117
= 45117 1
s 17081
= 45155 198
refl 45155
law 45157
subst 45156 17081 9647 17083 45158
addS 9647 0
law 45160
subst 45154 45155 45152 45159 45161
refl 45117
law 45163
subst 45153 45117 45152 45162 45164
= 44950 198
refl 44950
law 45167
subst 45166 737 9647 9683 45168
subst 45113 45152 45117 45165 45169
subst 45113 45117 45114 45122 45170
subst 45113 45114 45110 45151 45171
mp 45111 45112 45172
intro 45173
mp 45015 45108 45174
intro 45175
mp 45018 5693 45176
+ 51 737
= 45178 45020
spec 45022 737 5693
= 45178 1
= 1 45020
= 45020 1
= 45020 198
= 45019 1
* 9647 51
= 45186 1
spec 9666 51 9667
subst 45187 45127 9647 45139 45188
= 45019 52
refl 45019
law 45191
subst 45190 737 9647 9683 45192
subst 45185 45186 9647 45189 45193
refl 45020
law 45195
subst 45184 45019 9647 45194 45196
subst 45183 45152 45117 45165 45197
subst 45183 45117 45114 45122 45198
subst 45182 45020 45114 45199 45196
= 45178 236
refl 45178
law 45202
subst 45201 737 9647 9683 45203
subst 45181 45114 45020 45200 45204
mp 45179 45180 45205
intro 45206
mp 45024 5693 45207
* 51 45020
+ 45209 0
= 44950 45210
spec 45028 51 5693
= 1 45210
= 45210 1
+ 45114 0
add0 45114
law 45216
= 45210 8980
= 45209 1
* 51 45114
= 45220 1
+ 10566 45125
= 45222 1
+ 51 45125
= 45224 236
refl 45224
law 45226
subst 45225 45125 9647 45141 45227
+ 1 45125
= 45222 45229
refl 45222
law 45231
subst 45230 10566 51 10571 45232
subst 45223 45224 45114 45228 45233
spec 10674 9647 10675
subst 45221 45222 45114 45234 45235
= 45209 55
refl 45209
law 45238
subst 45237 45020 45114 45199 45239
subst 45219 45220 45114 45236 45240
refl 45210
law 45242
subst 45218 45209 45114 45241 45243
subst 45214 45215 45114 45217 45244
subst 45213 45210 45114 45245 45243
subst 45113 45114 45210 45246 45171
mp 45211 45212 45247
intro 45248
mp 45030 45208 45249
intro 45250
mp 45033 5693 45251
= 911 303
imp 45253 89
all 45254
imp 45255 89
spec 186 173 5693
= 2213 51
imp 45258 89
all 45259
imp 45260 89
imp 249 14778
imp 45261 45262
spec 14791 51 14792
spec 45263 173 45264
mp 973 45265 5693
mp 17358 45266 25993
mp 45256 45257 45267
intro 45268
dne 45269
intro 45270
intro 45271
intro 45272
gen 45273
gen 45274
gen 45275
mp 45084 5693 45276
mp 45033 45277 45251
intro 45278
mp 45087 45252 45279
intro 45280
mp 45090 45177 45281
intro 45282
mp 45093 45094 45283
intro 45284
mp 45003 45004 45285
intro 45286
mp 992 44949 45287
intro 45288
imp 915 44987
all 45290
all 45291
all 45292
imp 44957 89
imp 45293 45294
imp 45295 89
imp 45296 89
imp 44964 45297
imp 45298 89
imp 45299 89
imp 44957 45300
imp 45301 89
imp 45302 89
all 45303
imp 45304 89
spec 967 44950 5693
imp 915 45080
all 45307
all 45308
all 45309
imp 45018 89
imp 45310 45311
imp 45312 89
imp 45313 89
imp 45033 45314
imp 45315 89
imp 45316 89
imp 45018 45317
imp 45318 89
spec 45303 51 5693
= 2 303
imp 45321 89
all 45322
imp 45323 89
= 2213 0
imp 45325 89
all 45326
imp 45327 89
imp 102 14778
imp 45328 45329
spec 14791 0 14792
spec 45330 173 45331
mp 915 45332 5693
spec 102 173 5693
mp 45324 45333 45334
mp 45256 45257 45335
intro 45336
dne 45337
intro 45338
intro 45339
intro 45340
gen 45341
gen 45342
gen 45343
mp 45310 5693 45344
mp 45018 45345 45176
intro 45346
mp 45313 45252 45347
intro 45348
mp 45316 45177 45349
intro 45350
mp 45319 45320 45351
intro 45352
mp 45305 45306 45353
intro 45354
mp 969 45289 45355
intro 45356
imp 1625 89
all 45358
imp 45359 89
imp 893 45360
all 45361
imp 1611 89
all 45363
imp 45364 89
ind 893
spec 45363 51 5693
mp 792 45367 5693
intro 45368
mp 45365 45366 45369
imp 39042 89
all 45371
imp 45372 89
spec 45371 58 5693
s 21731
+ 45375 1
= 45376 3539
imp 45377 89
all 45378
imp 45379 89
+ 3544 21731
= 17 45381
imp 45382 89
all 45383
imp 45384 89
imp 45385 89
imp 45380 45386
imp 45387 89
imp 45388 89
imp 39031 45389
imp 45390 89
imp 45391 89
imp 753 45392
imp 45393 89
imp 45394 89
all 45395
imp 45396 89
imp 45397 89
all 45398
imp 45399 89
imp 1643 45400
spec 889 5 5693
spec 45401 1 45402
mp 848 45403 5693
mp 887 45374 45404
intro 45405
mp 45373 5693 45406
intro 45407
gen 45408
mp 892 5693 45409
intro 45410
dne 45411
intro 45412
gen 45413
mp 45362 45370 45414
mp 894 45357 45415
intro 45416
* 583 132
s 45418
+ 45419 1
= 45420 3539
imp 45421 89
all 45422
imp 45423 89
+ 3544 45418
= 17 45425
imp 45426 89
all 45427
imp 45428 89
imp 45429 89
imp 45424 45430
imp 45431 89
imp 45432 89
imp 39031 45433
imp 45434 89
imp 45435 89
imp 753 45436
imp 45437 89
imp 45438 89
all 45439
imp 45440 89
imp 45441 89
all 45442
imp 45443 89
* 849 384
s 45445
+ 45446 1
= 45447 5077
imp 45448 89
all 45449
imp 45450 89
+ 5082 45445
= 17 45452
imp 45453 89
all 45454
imp 45455 89
imp 45456 89
imp 45451 45457
imp 45458 89
imp 45459 89
imp 42459 45460
imp 45461 89
imp 45462 89
imp 753 45463
imp 45464 89
imp 45465 89
all 45466
imp 45467 89
imp 45468 89
all 45469
imp 45470 89
imp 42456 31505
all 45472
all 45473
imp 45474 89
imp 45459 45475
imp 45476 89
imp 45477 89
all 45478
imp 45479 89
imp 45480 89
all 45481
imp 4137 31517
all 45483
all 45484
imp 45485 89
imp 5389 45486
imp 45487 89
imp 45488 89
all 45489
imp 45490 89
imp 45491 89
all 45492
imp 45493 89
spec 733 303 31553
spec 45494 9641 45495
* 993 532
s 45497
+ 45498 1
= 45499 4143
imp 45500 89
all 45501
imp 45502 89
+ 4148 45497
= 17 45504
imp 45505 89
all 45506
imp 45507 89
imp 45508 89
imp 45503 45509
imp 45510 89
imp 45511 89
imp 4140 45512
imp 45513 89
imp 45514 89
imp 753 45515
imp 45516 89
imp 45517 89
all 45518
imp 45519 89
imp 45520 89
all 45521
imp 45522 89
* 1067 539
s 45524
+ 45525 1
= 45526 6707
imp 45527 89
all 45528
imp 45529 89
+ 6712 45524
= 17 45531
imp 45532 89
all 45533
imp 45534 89
imp 45535 89
imp 45530 45536
imp 45537 89
imp 45538 89
imp 22868 45539
imp 45540 89
imp 45541 89
imp 753 45542
imp 45543 89
imp 45544 89
all 45545
imp 45546 89
imp 45547 89
all 45548
imp 45549 89
= 384 769
imp 45551 89
all 45552
imp 45553 89
imp 45554 89
imp 767 45555
imp 45556 89
imp 14354 45557
imp 4137 45558
all 45559
all 45560
= 117 45504
imp 45562 89
all 45563
imp 45564 89
imp 45565 89
imp 45503 45566
imp 45567 89
imp 45568 89
imp 45561 45569
imp 45570 89
imp 45571 89
imp 43988 45572
imp 45573 89
imp 45574 89
all 45575
imp 45576 89
spec 45548 5 5693
spec 45575 1 5693
= 236 849
imp 45580 89
all 45581
imp 45582 89
imp 31665 31684
spec 45473 0 5693
spec 45584 51 45585
spec 240 384 5693
mp 45583 45586 45587
mp 14507 45588 5693
mp 753 5693 45589
= 5 539
imp 45591 89
* 761 384
s 45593
= 760 45594
imp 45595 89
all 45596
imp 45597 89
* 1 45594
+ 45599 758
= 532 45600
imp 45601 89
all 45602
imp 45603 89
imp 45604 89
imp 45598 45605
imp 45606 89
= 37674 1067
imp 45608 89
all 45609
imp 45610 89
imp 14550 930
imp 5070 45612
imp 719 31504
imp 22865 45614
all 45615
spec 45616 6 5693
spec 45613 58 45617
= 911 6
imp 45619 89
all 45620
imp 45621 89
imp 15895 45622
spec 180 6 5693
spec 45623 539 45624
mp 1239 45625 5693
mp 45611 45618 45626
= 42692 14537
imp 45628 89
all 45629
imp 45630 89
+ 14542 3746
= 539 45632
imp 45633 89
all 45634
imp 45635 89
imp 45636 89
imp 45631 45637
imp 45638 89
imp 15044 45639
imp 2629 45640
* 761 539
s 45642
= 760 45643
imp 45644 89
all 45645
imp 45646 89
* 1 45643
+ 45648 758
= 710 45649
imp 45650 89
all 45651
imp 45652 89
imp 45653 89
imp 45647 45654
imp 45655 89
imp 719 45656
imp 1170 45657
all 45658
spec 45659 5 5693
spec 45641 1 45660
mp 1239 45661 5693
all 45616
imp 2157 809
all 45664
all 45665
imp 644 15044
imp 5648 45667
imp 45666 45668
imp 1824 31836
all 45670
all 45671
imp 31504 719
imp 22865 45673
imp 45672 45674
all 45675
imp 531 31889
all 45677
all 45678
imp 816 31893
imp 45679 45680
all 45681
all 45682
= 1166 541
imp 45684 89
all 45685
imp 45686 89
imp 45687 89
imp 538 45688
imp 45689 89
imp 31911 45690
imp 531 45691
all 45692
all 45693
= 710 663
imp 45695 89
all 45696
imp 45697 89
imp 45698 89
imp 661 45699
imp 45700 89
imp 45701 31835
imp 816 45702
imp 45694 45703
all 45704
all 45705
all 45706
imp 31935 548
imp 531 45708
all 45709
all 45710
imp 823 31888
imp 816 45712
imp 45711 45713
all 45714
all 45715
all 45716
all 45717
= 1418 801
imp 45719 89
all 45720
imp 45721 89
imp 45722 89
imp 798 45723
imp 45724 89
imp 45725 548
imp 531 45726
all 45727
all 45728
= 1426 541
imp 45730 89
all 45731
imp 45732 89
imp 45733 89
imp 538 45734
imp 45735 89
imp 823 45736
imp 816 45737
imp 45729 45738
all 45739
all 45740
all 45741
all 45742
all 45743
spec 832 384 5693
spec 45744 132 45745
spec 45718 117 45746
spec 45707 17 45747
spec 45683 993 45748
spec 45676 5 45749
spec 45669 1 45750
mp 45663 45751 5693
mp 42456 45752 5693
mp 345 45753 5693
mp 31504 45662 45754
mp 45607 45627 45755
intro 45756
= 25 710
imp 45758 89
all 45759
imp 45760 89
imp 4536 15895
imp 126 45762
spec 215 5 5693
spec 45763 539 45764
spec 31304 539 31305
mp 42456 45766 5693
mp 45761 45765 45767
mp 45592 45768 5693
mp 1239 45757 45769
mp 776 5693 45770
intro 45771
s 24583
+ 45773 1
* 32039 132
s 45775
= 45774 45776
imp 45777 89
all 45778
imp 45779 89
* 1 45776
+ 45781 24583
= 384 45782
imp 45783 89
all 45784
imp 45785 89
imp 45786 89
imp 45780 45787
imp 45788 89
subst 4574 5 539 5693 6445
+ 1315 1
* 2161 132
s 45792
= 45791 45793
imp 45794 89
all 45795
imp 45796 89
* 1 45793
+ 45798 1314
= 384 45799
imp 45800 89
all 45801
imp 45802 89
imp 45803 89
imp 45797 45804
imp 45805 89
= 7 39191
imp 45807 89
all 45808
imp 45809 89
* 1 39191
+ 45811 5
= 132 45812
imp 45813 89
all 45814
imp 45815 89
imp 45816 89
imp 45810 45817
imp 45818 89
= 1367 39191
imp 45820 89
all 45821
imp 45822 89
+ 45811 539
= 132 45824
imp 45825 89
all 45826
imp 45827 89
imp 45828 89
imp 45823 45829
imp 45830 89
= 22371 39217
imp 45832 89
all 45833
imp 45834 89
* 1 39217
+ 45836 710
= 384 45837
imp 45838 89
all 45839
imp 45840 89
imp 45841 89
imp 45835 45842
imp 45843 89
= 7 39217
imp 45845 89
all 45846
imp 45847 89
+ 45836 5
= 384 45849
imp 45850 89
all 45851
imp 45852 89
imp 45853 89
imp 45848 45854
imp 45855 89
imp 45856 8246
imp 45844 45857
= 174 29334
imp 45859 89
all 45860
imp 45861 89
* 1 29334
+ 45863 17
= 532 45864
imp 45865 89
all 45866
imp 45867 89
imp 45868 89
imp 45862 45869
imp 45870 89
= 7 29334
imp 45872 89
all 45873
imp 45874 89
+ 45863 5
= 532 45876
imp 45877 89
all 45878
imp 45879 89
imp 45880 89
imp 45875 45881
imp 45882 89
imp 45883 109
imp 45871 45884
all 45885
spec 15048 539 15062
spec 45886 532 45887
spec 45858 1 45888
= 1367 15131
imp 45890 89
all 45891
imp 45892 89
+ 15136 539
= 532 45894
imp 45895 89
all 45896
imp 45897 89
imp 45898 89
imp 45893 45899
imp 45900 89
= 7 28002
imp 45902 89
all 45903
imp 45904 89
* 1 28002
+ 45906 5
= 539 45907
imp 45908 89
all 45909
imp 45910 89
imp 45911 89
imp 45905 45912
imp 45913 89
imp 45914 45856
imp 7500 45915
spec 45616 539 5693
spec 45916 532 45917
spec 97 993 5693
mp 36070 45918 45919
mp 45901 45920 5693
mp 45831 45889 45921
= 174 445
imp 45923 89
all 45924
imp 45925 89
* 1 445
+ 45927 17
= 384 45928
imp 45929 89
all 45930
imp 45931 89
imp 45932 89
imp 45926 45933
imp 45934 89
subst 45935 5 539 5693 5693
mp 45819 45922 45936
subst 45806 532 1 45937 5693
subst 45789 539 5 45790 45938
mp 776 5693 45939
intro 45940
mp 45592 45772 45941
intro 45942
dne 45943
intro 45944
intro 45945
gen 45946
gen 45947
mp 42459 5693 45948
mp 45459 45949 5693
intro 45950
mp 45462 45590 45951
intro 45952
mp 45465 45579 45953
intro 45954
mp 45577 45578 45955
intro 45956
intro 45957
mp 45474 5693 5693
intro 45959
intro 45960
mp 45476 5693 45961
intro 45962
dne 45963
mp 45474 45958 45964
intro 45965
mp 45459 5693 5693
intro 45967
intro 45968
mp 45476 5693 45969
intro 45970
dne 45971
mp 45459 45966 45972
intro 45973
mp 45477 45974 5693
mp 45550 5693 45975
intro 45976
gen 45977
mp 45479 5693 45978
intro 45979
dne 45980
mp 45523 5693 45981
intro 45982
gen 45983
mp 45482 45496 45984
intro 45985
dne 45986
intro 45987
mp 699 5693 5693
intro 45989
intro 45990
mp 838 5693 45991
intro 45992
dne 45993
mp 699 45988 45994
intro 45995
mp 836 5693 5693
intro 45997
intro 45998
mp 838 5693 45999
intro 46000
dne 46001
mp 836 45996 46002
intro 46003
mp 839 5693 5693
intro 46005
intro 46006
mp 841 5693 46007
intro 46008
dne 46009
mp 839 46004 46010
intro 46011
mp 841 5693 15253
intro 46013
dne 46014
mp 753 46012 46015
intro 46016
mp 842 46017 5693
mp 45471 5693 46018
intro 46019
gen 46020
mp 844 5693 46021
intro 46022
dne 46023
mp 45444 5693 46024
intro 46025
gen 46026
mp 847 5693 46027
intro 46028
dne 46029
intro 46030
gen 46031
gen 46032
mp 890 45417 46033
intro 46034
imp 32186 89
all 46036
imp 808 89
all 46038
imp 46039 89
= 1166 338
imp 46041 89
all 46042
imp 46043 89
imp 46044 89
imp 327 46045
imp 46046 89
imp 46047 89
all 46048
imp 46049 89
all 46050
spec 355 532 5693
spec 46051 384 46052
spec 46040 5 46053
= 174 43665
imp 46055 89
all 46056
imp 46057 89
+ 43670 17
= 539 46059
imp 46060 89
all 46061
imp 46062 89
imp 46063 89
imp 46058 46064
imp 46065 89
= 7 43665
imp 46067 89
all 46068
imp 46069 89
+ 43670 5
= 539 46071
imp 46072 89
all 46073
imp 46074 89
imp 46075 89
imp 46070 46076
imp 46077 89
imp 46078 109
imp 46066 46079
= 7 43717
imp 46081 89
all 46082
imp 46083 89
+ 43722 5
= 710 46085
imp 46086 89
all 46087
imp 46088 89
imp 46089 89
imp 46084 46090
imp 46091 89
imp 46092 109
imp 43730 46093
all 46094
= 7 43766
imp 46096 89
all 46097
imp 46098 89
+ 43771 5
= 799 46100
imp 46101 89
all 46102
imp 46103 89
imp 46104 89
imp 46099 46105
imp 46106 89
imp 46107 109
imp 43779 46108
all 46109
all 46110
= 1166 482
imp 46112 89
all 46113
imp 46114 89
imp 46115 89
imp 480 46116
imp 46117 89
= 1166 637
imp 46119 89
all 46120
imp 46121 89
imp 46122 89
imp 636 46123
imp 46124 89
imp 46125 109
imp 46118 46126
all 46127
all 46128
all 46129
spec 650 384 5693
spec 46130 132 46131
spec 46111 17 46132
spec 46095 1 46133
spec 46080 5 46134
imp 44396 46078
imp 1818 46136
imp 703 31836
all 46138
spec 46139 17 5693
spec 46137 1 46140
mp 2151 46141 5693
mp 32186 46142 5693
mp 42691 46135 46143
mp 42808 46144 5693
subst 44396 1 5 46145 5693
mp 32174 5693 46146
intro 46147
gen 46148
mp 46037 46054 46149
intro 46150
dne 46151
intro 46152
intro 46153
intro 46154
gen 46155
gen 46156
gen 46157
gen 46158
gen 46159
gen 46160
gen 46161
mp 833 46035 46162
intro 46163
= 51 746
imp 46165 89
all 46166
imp 46167 89
imp 46168 89
imp 744 46169
imp 46170 89
= 51 338
imp 46172 89
all 46173
imp 46174 89
imp 46175 89
imp 327 46176
imp 46177 89
= 51 769
imp 46179 89
all 46180
imp 46181 89
imp 46182 89
imp 767 46183
imp 46184 89
imp 46178 46185
imp 757 46186
all 46187
all 46188
imp 46171 89
imp 46189 46190
imp 46191 89
imp 46192 89
imp 46171 46193
imp 46194 89
imp 46195 89
all 46196
imp 46197 89
spec 790 51 5693
= 51 45011
imp 46200 89
all 46201
imp 46202 89
imp 46203 89
imp 45009 46204
imp 46205 89
* 173 51
s 46207
= 7 46208
imp 46209 89
all 46210
imp 46211 89
* 1 46208
+ 46213 5
= 51 46214
imp 46215 89
all 46216
imp 46217 89
imp 46218 89
imp 46212 46219
imp 46220 89
* 761 51
s 46222
= 760 46223
imp 46224 89
all 46225
imp 46226 89
* 1 46223
+ 46228 758
= 51 46229
imp 46230 89
all 46231
imp 46232 89
imp 46233 89
imp 46227 46234
imp 46235 89
imp 46221 46236
imp 757 46237
all 46238
all 46239
imp 46206 89
imp 46240 46241
imp 46242 89
imp 46243 89
imp 46206 46244
imp 46245 89
spec 46196 51 5693
* 0 45005
+ 46248 51
= 51 46249
spec 46201 0 5693
= 1 46249
= 46249 1
= 46249 9178
= 46248 1
* 0 9647
spec 49 9647 5693
= 46248 48
refl 46248
law 46259
subst 46258 45005 9647 45103 46260
subst 46255 46256 0 46257 46261
refl 46249
law 46263
subst 46254 46248 0 46262 46264
subst 46253 6499 51 6572 46265
subst 46252 46249 51 46266 46264
mp 46250 46251 46267
intro 46268
mp 46203 45108 46269
intro 46270
mp 46206 5693 46271
imp 102 15895
imp 3418 46273
spec 19049 0 19050
spec 46274 5 46275
mp 757 46276 5693
spec 102 5 5693
mp 35371 46277 46278
mp 19128 19129 46279
intro 46280
dne 46281
intro 46282
intro 46283
gen 46284
gen 46285
mp 46240 5693 46286
mp 46206 46287 46271
intro 46288
mp 46243 46272 46289
intro 46290
mp 46246 46247 46291
intro 46292
mp 46198 46199 46293
intro 46294
mp 792 46164 46295
intro 46296
imp 383 288
imp 249 46298
all 46299
= 19264 5
imp 46301 89
all 46302
imp 46303 89
imp 46304 89
imp 46300 46305
imp 46306 89
imp 46307 89
imp 249 46308
imp 46309 89
imp 46310 89
all 46311
= 34508 5
imp 46313 89
all 46314
imp 46315 89
imp 46316 89
imp 291 46317
imp 46318 89
imp 46319 89
imp 249 46320
imp 46321 89
imp 46322 89
all 46323
imp 46324 89
spec 301 118 5693
spec 46325 5 46326
imp 1629 43882
all 46328
all 46329
imp 46330 89
imp 1666 46331
imp 46332 89
imp 46333 89
all 46334
imp 46335 89
imp 46336 89
all 46337
imp 46338 89
imp 719 670
imp 703 46340
all 46341
all 46342
imp 46343 89
all 46344
imp 26490 288
imp 249 46346
all 46347
imp 808 670
imp 1629 46349
all 46350
all 46351
imp 46352 89
all 46353
imp 46354 89
imp 3202 46355
imp 46348 46356
imp 249 46357
imp 31835 670
imp 531 46359
all 46360
all 46361
imp 46362 89
all 46363
imp 46364 89
imp 3105 46365
imp 291 46366
imp 249 46367
all 46368
imp 31942 670
imp 531 46370
all 46371
all 46372
imp 46373 89
all 46374
imp 46375 89
imp 22379 46376
imp 291 46377
imp 249 46378
all 46379
all 46380
spec 683 132 5693
spec 46381 117 46382
spec 46369 17 46383
spec 46358 1 46384
mp 249 46385 5693
mp 46300 46386 5693
= 2378 16156
imp 46388 89
all 46389
imp 46390 89
= 1374 2011
imp 46392 89
all 46393
imp 46394 89
imp 46316 3202
imp 46395 46396
= 3101 17
imp 46398 89
all 46399
imp 46400 89
imp 113 3105
imp 46401 46402
all 46403
spec 130 132 5693
spec 46404 2538 46405
spec 46397 1 46406
= 2538 2538
spec 46389 5 5693
refl 2538
law 46410
mp 46408 46409 46411
intro 46412
mp 46391 46407 46413
mp 46304 46414 5693
mp 2382 46387 46415
imp 31835 345
imp 1239 46417
all 46418
all 46419
imp 46420 89
imp 5258 46421
imp 46422 89
imp 46423 89
all 46424
imp 46425 89
imp 46426 89
all 46427
imp 46428 89
= 582 45375
imp 46430 89
all 46431
imp 46432 89
* 1 45375
+ 46434 132
= 5 46435
imp 46436 89
all 46437
imp 46438 89
imp 46439 89
imp 46433 46440
imp 46441 89
= 132 31497
imp 46443 89
all 46444
imp 46445 89
imp 46446 89
imp 31495 46447
imp 46448 89
= 117 31497
imp 46450 89
all 46451
imp 46452 89
imp 46453 89
imp 31495 46454
imp 46455 89
imp 46449 46456
imp 1629 46457
all 46458
all 46459
imp 46460 89
imp 46442 46461
imp 46462 89
imp 46463 89
all 46464
imp 26490 436
imp 249 46466
all 46467
imp 20289 517
imp 249 46469
all 46470
s 21969
= 174 46472
imp 46473 89
all 46474
imp 46475 89
* 1 46472
+ 46477 17
= 5 46478
imp 46479 89
all 46480
imp 46481 89
imp 46482 89
imp 46476 46483
imp 46484 89
= 384 541
imp 46486 89
all 46487
imp 46488 89
imp 46489 89
imp 538 46490
imp 46491 89
imp 46492 555
imp 1239 46493
all 46494
all 46495
imp 46496 89
imp 46485 46497
imp 46498 89
imp 46499 89
all 46500
imp 46501 89
imp 284 46502
imp 46471 46503
imp 513 46504
imp 284 388
imp 249 46506
all 46507
= 5 42801
imp 46509 89
all 46510
imp 46511 89
imp 46512 89
imp 42800 46513
imp 46514 89
= 532 712
imp 46516 89
all 46517
imp 46518 89
imp 46519 89
imp 709 46520
imp 46521 89
= 117 712
imp 46523 89
all 46524
imp 46525 89
imp 46526 89
imp 709 46527
imp 46528 89
imp 46522 46529
imp 531 46530
all 46531
all 46532
imp 46533 89
imp 46515 46534
imp 46535 89
imp 46536 89
all 46537
imp 46538 89
imp 383 46539
imp 46508 46540
imp 379 46541
all 46542
spec 571 1 5693
spec 570 5 46544
spec 46543 117 46545
spec 46505 17 46546
mp 245 46547 5693
mp 46468 46548 5693
= 34508 17
imp 46550 89
all 46551
imp 46552 89
= 118 2011
imp 46554 89
all 46555
imp 46556 89
= 133 22730
imp 46558 89
all 46559
imp 46560 89
+ 22730 1
= 46562 5
imp 46563 89
all 46564
imp 46565 89
imp 46566 655
imp 46561 46567
spec 19712 16156 19713
spec 46568 5 46569
= 19150 16156
spec 46555 384 5693
spec 9270 384 9271
mp 46571 46572 46573
intro 46574
mp 46557 46570 46575
mp 46553 46576 5693
mp 122 46549 46577
imp 31888 345
imp 1205 46579
all 46580
all 46581
imp 46582 89
imp 13385 46583
imp 46584 89
imp 46585 89
all 46586
imp 46587 89
imp 46588 89
all 46589
imp 46590 89
spec 46589 1 5693
imp 808 46456
imp 1629 46593
all 46594
all 46595
imp 46596 89
imp 46442 46597
imp 46598 89
spec 46424 17 5693
mp 46442 5693 5693
= 384 15037
imp 46602 89
all 46603
imp 46604 89
imp 46605 89
imp 15036 46606
imp 46607 89
= 132 15037
imp 46609 89
all 46610
imp 46611 89
imp 46612 89
imp 15036 46613
imp 46614 89
imp 46608 46615
imp 3501 46616
= 384 712
imp 46618 89
all 46619
imp 46620 89
imp 46621 89
imp 709 46622
imp 46623 89
imp 46522 46624
imp 1205 46625
all 46626
spec 46627 5 5693
spec 46617 1 46628
mp 1629 46629 5693
= 7 14710
imp 46631 89
all 46632
imp 46633 89
+ 14715 5
= 1166 46635
imp 46636 89
all 46637
imp 46638 89
imp 46639 89
imp 46634 46640
imp 46641 89
imp 46642 46608
imp 3501 46643
imp 31888 46522
imp 1205 46645
all 46646
spec 46647 5 5693
spec 46644 1 46648
mp 1629 46649 5693
mp 808 46650 5693
mp 46449 46630 46651
intro 46652
intro 46653
gen 46654
gen 46655
mp 46596 46601 46656
intro 46657
mp 46599 46600 46658
intro 46659
mp 46426 46592 46660
intro 46661
intro 46662
mp 46460 5693 5693
intro 46664
intro 46665
mp 46462 5693 46666
intro 46667
dne 46668
mp 46460 46663 46669
intro 46670
intro 46601
intro 46672
mp 46462 5693 46673
intro 46674
dne 46675
mp 46442 46671 46676
intro 46677
mp 46463 46678 5693
mp 46591 5693 46679
intro 46680
gen 46681
mp 46465 46578 46682
intro 46683
dne 46684
mp 46429 5693 46685
intro 46686
gen 46687
mp 46345 46416 46688
intro 46689
dne 46690
intro 46691
mp 46304 5693 5693
intro 46693
intro 46694
mp 46306 5693 46695
intro 46696
dne 46697
mp 46304 46692 46698
intro 46699
mp 46300 5693 5693
intro 46701
intro 46702
mp 46306 5693 46703
intro 46704
dne 46705
mp 46300 46700 46706
intro 46707
mp 46307 5693 5693
intro 46709
intro 46710
mp 46309 5693 46711
intro 46712
dne 46713
mp 46307 46708 46714
intro 46715
mp 249 5693 5693
intro 46717
intro 46718
mp 46309 5693 46719
intro 46720
dne 46721
mp 249 46716 46722
intro 46723
mp 46310 46724 5693
mp 46339 5693 46725
intro 46726
gen 46727
mp 46312 46327 46728
intro 46729
dne 46730
gen 46731
gen 46732
gen 46733
gen 46734
mp 736 46297 46735
intro 46736
imp 719 46456
imp 17234 46738
all 46739
all 46740
imp 46741 89
all 46742
imp 46743 89
imp 284 46744
all 46745
spec 46745 5 5693
spec 97 5 5693
mp 38494 46747 46748
intro 46749
= 174 581
imp 46751 89
all 46752
imp 46753 89
imp 46754 46738
all 46755
all 46756
imp 46757 89
all 46758
imp 46759 89
imp 443 46760
imp 46745 46761
all 46762
imp 757 671
all 46764
all 46765
imp 46766 89
all 46767
imp 46768 89
imp 35371 46769
ind 46745
= 0 338
imp 46772 89
all 46773
imp 46774 89
imp 46775 89
imp 327 46776
imp 46777 89
imp 31504 46778
imp 757 46779
all 46780
all 46781
spec 46767 0 5693
mp 46782 46783 46286
intro 46784
intro 46785
mp 46770 46771 46786
mp 284 5693 5693
= 174 583
imp 46789 89
all 46790
imp 46791 89
imp 808 555
imp 46792 46793
all 46794
all 46795
imp 46796 89
all 46797
imp 46798 89
imp 15044 89
all 46800
imp 719 89
all 46802
imp 46803 89
= 799 338
imp 46805 89
all 46806
imp 46807 89
imp 46808 89
imp 327 46809
imp 46810 89
imp 46811 89
all 46812
imp 46813 89
all 46814
spec 355 384 5693
spec 46815 132 46816
spec 46804 5 46817
imp 31835 46529
imp 853 46819
all 46820
all 46821
imp 46822 89
all 46823
imp 46824 89
= 174 31845
imp 46826 89
all 46827
imp 46828 89
+ 31850 17
= 5 46830
imp 46831 89
all 46832
imp 46833 89
imp 46834 89
imp 46829 46835
imp 46836 89
imp 46624 46529
imp 703 46838
all 46839
all 46840
imp 46841 89
imp 46837 46842
imp 46843 89
imp 46844 89
all 46845
= 59 532
imp 46847 89
all 46848
imp 46849 89
imp 26490 46850
imp 249 46851
all 46852
* 583 532
s 46854
= 174 46855
imp 46856 89
all 46857
imp 46858 89
* 1 46855
+ 46860 17
= 5 46861
imp 46862 89
all 46863
imp 46864 89
imp 46865 89
imp 46859 46866
imp 46867 89
= 532 801
imp 46869 89
all 46870
imp 46871 89
imp 46872 89
imp 798 46873
imp 46874 89
= 117 801
imp 46876 89
all 46877
imp 46878 89
imp 46879 89
imp 798 46880
imp 46881 89
imp 46875 46882
imp 1629 46883
all 46884
all 46885
imp 46886 89
imp 46868 46887
imp 46888 89
imp 46889 89
all 46890
imp 46891 89
imp 26490 46892
imp 46853 46893
imp 4745 46894
= 59 539
imp 46896 89
all 46897
imp 46898 89
imp 284 46899
imp 249 46900
all 46901
= 5 32167
imp 46903 89
all 46904
imp 46905 89
imp 46906 89
imp 32165 46907
imp 46908 89
= 539 31828
imp 46910 89
all 46911
imp 46912 89
imp 46913 89
imp 31826 46914
imp 46915 89
= 117 31828
imp 46917 89
all 46918
imp 46919 89
imp 46920 89
imp 31826 46921
imp 46922 89
imp 46916 46923
imp 531 46924
all 46925
all 46926
imp 46927 89
imp 46909 46928
imp 46929 89
imp 46930 89
all 46931
imp 46932 89
imp 20289 46933
imp 46902 46934
imp 17585 46935
all 46936
= 710 541
imp 46938 89
all 46939
imp 46940 89
imp 46941 89
imp 538 46942
imp 46943 89
imp 46944 555
imp 531 46945
all 46946
all 46947
imp 46948 89
imp 527 46949
imp 46950 89
imp 46951 89
all 46952
imp 46953 89
imp 284 46954
imp 520 46955
imp 513 46956
all 46957
all 46958
spec 571 5 5693
spec 46959 117 46960
spec 46937 17 46961
spec 46895 1 46962
mp 379 46963 5693
imp 35810 46850
imp 249 46965
spec 46966 1 5693
mp 249 46967 5693
imp 2382 113
imp 26537 46969
spec 129 117 31262
spec 46970 384 46971
mp 383 46972 5693
mp 35579 46973 5693
mp 20289 46968 46974
intro 46975
intro 46976
gen 46977
mp 391 46964 46978
imp 22379 113
imp 45761 46980
spec 129 532 31262
spec 46981 117 46982
= 8 710
imp 46984 89
all 46985
imp 46986 89
imp 31870 46987
= 8 799
imp 46989 89
all 46990
imp 46991 89
imp 808 46992
all 46993
= 8 1166
imp 46995 89
all 46996
imp 46997 89
imp 46047 46998
all 46999
all 47000
spec 576 532 5693
spec 47001 384 47002
spec 46994 17 47003
spec 46988 1 47004
mp 15044 47005 5693
mp 35810 46983 47006
mp 24877 47007 5693
mp 383 46979 47008
imp 31888 46882
imp 39028 47010
all 47011
all 47012
imp 47013 89
all 47014
imp 47015 89
spec 47014 1 5693
imp 17538 89
= 532 46100
imp 47019 89
all 47020
imp 47021 89
imp 47022 89
imp 46099 47023
imp 47024 89
= 132 46100
imp 47026 89
all 47027
imp 47028 89
imp 47029 89
imp 46099 47030
imp 47031 89
imp 47025 47032
imp 3578 47033
= 384 31828
imp 47035 89
all 47036
imp 47037 89
imp 47038 89
imp 31826 47039
imp 47040 89
imp 46916 47041
imp 1239 47042
all 47043
spec 47044 5 5693
spec 47034 1 47045
mp 703 47046 5693
= 7 44319
imp 47048 89
all 47049
imp 47050 89
+ 44324 5
= 1305 47052
imp 47053 89
all 47054
imp 47055 89
imp 47056 89
imp 47051 47057
imp 47058 89
imp 47059 47025
imp 3578 47060
imp 31911 46916
imp 1239 47062
all 47063
spec 47064 5 5693
spec 47061 1 47065
mp 703 47066 5693
mp 31835 47067 5693
mp 46624 47047 47068
intro 47069
spec 45763 384 45764
spec 31304 384 31305
mp 853 47072 5693
mp 21659 47071 47073
mp 47018 47074 5693
mp 703 47070 47075
mp 46529 5693 47076
intro 47077
* 6 710
s 47079
= 174 47080
imp 47081 89
all 47082
imp 47083 89
* 1 47080
+ 47085 17
= 132 47086
imp 47087 89
all 47088
imp 47089 89
imp 47090 89
imp 47084 47091
imp 47092 89
subst 4574 5 384 5693 6445
* 849 799
s 47095
= 7 47096
imp 47097 89
all 47098
imp 47099 89
* 1 47096
+ 47101 5
= 1166 47102
imp 47103 89
all 47104
imp 47105 89
imp 47106 89
imp 47100 47107
imp 47108 89
* 993 710
s 47110
= 7 47111
imp 47112 89
all 47113
imp 47114 89
* 1 47111
+ 47116 5
= 132 47117
imp 47118 89
all 47119
imp 47120 89
imp 47121 89
imp 47115 47122
imp 47123 89
= 582 47096
imp 47125 89
all 47126
imp 47127 89
+ 47101 132
= 1166 47129
imp 47130 89
all 47131
imp 47132 89
imp 47133 89
imp 47128 47134
imp 47135 89
* 993 1166
s 47137
= 1174 47138
imp 47139 89
all 47140
imp 47141 89
* 1 47138
+ 47143 384
= 1305 47144
imp 47145 89
all 47146
imp 47147 89
imp 47148 89
imp 47142 47149
imp 47150 89
= 7 47138
imp 47152 89
all 47153
imp 47154 89
+ 47143 5
= 1305 47156
imp 47157 89
all 47158
imp 47159 89
imp 47160 89
imp 47155 47161
imp 47162 89
imp 47163 6394
imp 47151 47164
* 1067 1305
s 47166
= 174 47167
imp 47168 89
all 47169
imp 47170 89
* 1 47167
+ 47172 17
= 1426 47173
imp 47174 89
all 47175
imp 47176 89
imp 47177 89
imp 47171 47178
imp 47179 89
= 7 47167
imp 47181 89
all 47182
imp 47183 89
+ 47172 5
= 1426 47185
imp 47186 89
all 47187
imp 47188 89
imp 47189 89
imp 47184 47190
imp 47191 89
imp 47192 109
imp 47180 47193
all 47194
* 303 1426
s 47196
= 174 47197
imp 47198 89
all 47199
imp 47200 89
* 1 47197
+ 47202 17
= 1389 47203
imp 47204 89
all 47205
imp 47206 89
imp 47207 89
imp 47201 47208
imp 47209 89
= 7 47197
imp 47211 89
all 47212
imp 47213 89
+ 47202 5
= 1389 47215
imp 47216 89
all 47217
imp 47218 89
imp 47219 89
imp 47214 47220
imp 47221 89
imp 47222 109
imp 47210 47223
all 47224
all 47225
= 1418 482
imp 47227 89
all 47228
imp 47229 89
imp 47230 89
imp 480 47231
imp 47232 89
= 1418 637
imp 47234 89
all 47235
imp 47236 89
imp 47237 89
imp 636 47238
imp 47239 89
imp 47240 109
imp 47233 47241
all 47242
all 47243
all 47244
spec 650 799 5693
spec 47245 710 47246
spec 47226 384 47247
spec 47195 117 47248
spec 47165 1 47249
mp 47136 47250 5693
mp 47109 47251 5693
subst 47124 117 1 47252 5693
intro 47253
* 6 1166
s 47255
= 174 47256
imp 47257 89
all 47258
imp 47259 89
* 1 47256
+ 47261 17
= 1305 47262
imp 47263 89
all 47264
imp 47265 89
imp 47266 89
imp 47260 47267
imp 47268 89
subst 6208 384 5 47094 6210
subst 47269 5 384 47270 5693
mp 47109 47254 47271
subst 47093 384 5 47094 47272
mp 46529 5693 47273
intro 47274
mp 47018 47078 47275
intro 47276
dne 47277
intro 47278
intro 47279
gen 47280
gen 47281
mp 46822 47017 47282
intro 47283
intro 47284
mp 46841 5693 5693
intro 47286
intro 47287
mp 46843 5693 47288
intro 47289
dne 47290
mp 46841 47285 47291
intro 47292
mp 46837 5693 5693
intro 47294
intro 47295
mp 46843 5693 47296
intro 47297
dne 47298
mp 46837 47293 47299
intro 47300
mp 46844 47301 5693
mp 47016 5693 47302
intro 47303
gen 47304
mp 46846 47009 47305
intro 47306
dne 47307
mp 46825 5693 47308
intro 47309
gen 47310
mp 46801 46818 47311
intro 47312
dne 47313
mp 46799 5693 47314
intro 47315
gen 47316
mp 46743 46788 47317
intro 47318
dne 47319
intro 47320
spec 31261 17 31263
mp 107 47322 31265
mp 443 47323 5693
mp 284 47321 47324
intro 47325
intro 47326
gen 47327
mp 46763 46787 47328
mp 46746 46750 47329
intro 47330
intro 47331
intro 47332
gen 47333
gen 47334
gen 47335
gen 47336
mp 684 46737 47337
intro 47338
+ 490 5
= 47340 384
imp 47341 89
all 47342
imp 47343 89
imp 47344 89
imp 636 47345
imp 47346 89
+ 490 17
= 47348 384
imp 47349 89
all 47350
imp 47351 89
imp 47352 89
imp 480 47353
imp 47354 89
= 685 31845
imp 47356 89
all 47357
imp 47358 89
* 31845 1
+ 47360 117
= 47361 532
imp 47362 89
all 47363
imp 47364 89
imp 47365 89
imp 47359 47366
imp 47367 89
+ 47360 5
= 47369 532
imp 47370 89
all 47371
imp 47372 89
imp 47373 89
imp 31849 47374
imp 47375 89
imp 47376 2496
imp 47368 47377
* 46855 1
+ 47379 17
= 47380 539
imp 47381 89
all 47382
imp 47383 89
imp 47384 89
imp 46859 47385
imp 47386 89
= 7 46855
imp 47388 89
all 47389
imp 47390 89
+ 47379 5
= 47392 539
imp 47393 89
all 47394
imp 47395 89
imp 47396 89
imp 47391 47397
imp 47398 89
imp 47399 109
imp 47387 47400
all 47401
= 607 710
imp 47403 89
all 47404
imp 47405 89
imp 47406 89
imp 606 47407
imp 47408 89
= 309 710
imp 47410 89
all 47411
imp 47412 89
imp 47413 89
imp 307 47414
imp 47415 89
imp 47416 109
imp 47409 47417
all 47418
all 47419
spec 626 132 5693
spec 47420 322 47421
spec 47402 5 47422
spec 47378 1 47423
imp 31858 47376
* 534 1
+ 47426 5
= 47427 539
imp 47428 89
all 47429
imp 47430 89
imp 47431 89
imp 538 47432
imp 47433 89
imp 548 47434
all 47435
= 710 338
imp 47437 89
all 47438
imp 47439 89
imp 47440 89
imp 327 47441
imp 47442 89
= 329 710
imp 47444 89
all 47445
imp 47446 89
imp 47447 89
imp 327 47448
imp 47449 89
imp 47443 47450
all 47451
all 47452
spec 631 132 5693
spec 47453 117 47454
spec 47436 17 47455
spec 47425 5 47456
mp 489 47457 5693
mp 47355 47424 47458
spec 47425 1 47456
mp 644 47460 5693
mp 47347 47459 47461
intro 47462
intro 47463
gen 47464
gen 47465
gen 47466
gen 47467
gen 47468
mp 651 47339 47469
intro 47470
mp 327 5693 5693
intro 47472
intro 47473
mp 344 5693 47474
intro 47475
dne 47476
mp 327 5693 47477
mp 342 5693 5693
intro 47479
intro 47480
mp 344 5693 47481
intro 47482
dne 47483
spec 47350 1 5693
* 448 5
+ 47486 17
= 47487 1
subst 6213 132 338 5693 6215
= 47487 42
= 490 481
spec 66 323 5693
spec 47491 1 47492
refl 329
law 47494
subst 47490 328 337 47493 47495
subst 47488 338 132 47489 47496
mp 330 47485 47497
intro 47498
mp 47352 5693 47499
intro 47500
gen 47501
mp 341 47484 47502
intro 47503
dne 47504
mp 333 47478 47505
intro 47506
intro 47507
gen 47508
gen 47509
gen 47510
gen 47511
mp 632 47471 47512
intro 47513
imp 593 89
all 47515
+ 588 17
= 589 47517
= 7983 6217
imp 47519 13963
spec 20398 17 20399
spec 47520 588 47521
+ 14331 132
= 47523 1
+ 39187 117
+ 14331 117
= 47525 47526
= 685 583
imp 47528 89
all 47529
imp 47530 89
+ 1037 117
= 47532 532
+ 39187 132
= 47534 532
imp 47535 209
imp 47533 47536
imp 37431 47537
+ 1243 132
= 47539 539
+ 40038 384
= 47541 539
imp 47542 209
imp 47540 47543
imp 37531 47544
all 47545
= 4039 1067
imp 47547 89
all 47548
imp 47549 89
+ 1209 384
= 47551 710
+ 39883 17
= 47553 710
imp 47554 209
imp 47552 47555
imp 47550 47556
all 47557
all 47558
+ 1175 117
= 47560 799
+ 21982 17
= 47562 799
imp 47563 209
imp 47561 47564
imp 38122 47565
all 47566
all 47567
all 47568
all 20329
spec 601 384 5693
spec 47570 132 47571
spec 47569 17 47572
spec 47559 117 47573
spec 47546 1 47574
spec 47538 5 47575
mp 47531 47576 5693
mp 593 47577 5693
mp 590 47578 5693
mp 113 19017 47579
= 47523 532
= 47525 532
imp 47582 284
imp 47581 47583
imp 28606 47584
+ 1243 384
= 47586 539
+ 40038 132
= 47588 539
imp 47589 209
imp 47587 47590
imp 37953 47591
all 47592
+ 1209 532
= 47594 710
imp 47595 47555
imp 22362 47596
all 47597
all 47598
spec 47569 117 47572
spec 47599 17 47600
spec 47593 5 47601
spec 47585 1 47602
mp 587 47603 5693
mp 590 47604 5693
mp 593 47605 5693
mp 209 47580 47606
subst 4574 5 1 47607 6445
subst 4378 1 5 47608 6521
refl 47517
law 47610
subst 47527 5 1 47609 47611
= 1 47532
refl 592
law 47614
subst 47613 592 384 5693 47615
subst 6272 592 47517 47612 47616
subst 47524 384 47517 47617 5693
mp 47518 47522 47618
mp 13806 5693 47619
intro 47620
gen 47621
mp 47516 5693 47622
intro 47623
dne 47624
mp 37 5693 47625
intro 47626
gen 47627
mp 610 5693 47628
intro 47629
dne 47630
intro 47631
mp 618 5693 5693
intro 47633
intro 47634
mp 620 5693 47635
intro 47636
dne 47637
mp 618 47632 47638
intro 47639
mp 307 5693 5693
intro 47641
intro 47642
mp 620 5693 47643
intro 47644
dne 47645
mp 307 47640 47646
intro 47647
mp 621 47648 5693
intro 47649
mp 611 5693 5693
intro 47651
intro 47652
mp 613 5693 47653
intro 47654
dne 47655
mp 611 47650 47656
intro 47657
intro 20623
intro 47659
mp 613 5693 47660
intro 47661
dne 47662
mp 606 47658 47663
intro 47664
mp 614 47665 5693
intro 47666
intro 47667
gen 47668
gen 47669
gen 47670
gen 47671
mp 627 47514 47672
intro 47673
s 47523
+ 47675 1
= 47676 47523
imp 47677 89
all 47678
imp 47679 89
spec 186 589 5693
+ 47532 1
= 47682 47523
imp 47683 89
all 47684
imp 47685 89
= 47676 47532
imp 47687 89
all 47688
imp 47689 89
+ 14572 384
s 47691
+ 47692 1
+ 39709 132
= 47693 47694
imp 47695 89
all 47696
imp 47697 89
+ 47694 1
= 47699 5
imp 47700 89
all 47701
imp 47702 89
= 47693 5
imp 47704 89
all 47705
imp 47706 89
imp 47703 47707
imp 47698 47708
+ 15077 532
s 47710
+ 47711 1
= 47712 17
imp 47713 89
all 47714
imp 47715 89
= 47712 5
imp 47717 89
all 47718
imp 47719 89
imp 113 47720
imp 47716 47721
all 47722
s 589
spec 130 47724 5693
spec 47723 592 47725
spec 47709 589 47726
+ 14331 583
+ 47728 1
= 47729 47532
imp 47730 89
all 47731
imp 47732 89
= 47676 47728
imp 47734 89
all 47735
imp 47736 89
+ 14572 849
= 47693 47738
imp 47739 89
all 47740
imp 47741 89
+ 47738 1
= 47743 5
imp 47744 89
all 47745
imp 47746 89
imp 47747 47707
imp 47742 47748
+ 588 581
spec 47723 47750 47725
spec 47749 592 47751
+ 14331 581
+ 47753 1
= 47754 47728
imp 47755 89
all 47756
imp 47757 89
= 47676 47753
imp 47759 89
all 47760
imp 47761 89
+ 14572 583
= 47693 47763
imp 47764 89
all 47765
imp 47766 89
+ 47763 1
= 47768 5
imp 47769 89
all 47770
imp 47771 89
imp 47772 47707
imp 47767 47773
+ 588 303
spec 47723 47775 47725
spec 47774 47750 47776
= 47724 47775
= 47675 1
imp 47779 47707
spec 115 47724 5693
spec 47780 47775 47781
= 1 47753
addS 588 117
law 47784
refl 47775
law 47786
subst 47783 47775 47724 47785 47787
mp 47778 47782 47788
mp 47762 47777 47789
+ 14331 1
= 47791 14331
imp 47792 89
all 47793
imp 47794 89
+ 14572 1
= 47796 14572
imp 47797 89
all 47798
imp 47799 89
+ 14572 5
= 47768 47801
imp 47802 89
all 47803
imp 47804 89
imp 20459 47805
imp 47800 47806
+ 15077 1
= 47808 15077
imp 47809 89
all 47810
imp 47811 89
+ 15077 17
+ 47813 1
+ 15077 5
= 47814 47815
imp 47816 89
all 47817
imp 47818 89
imp 113 47819
imp 47812 47820
all 47821
+ 15130 1
= 47823 117
imp 47824 89
all 47825
imp 47826 89
+ 15130 17
+ 47828 1
= 47829 140
imp 47830 89
all 47831
imp 47832 89
imp 113 47833
imp 47827 47834
all 47835
all 47836
spec 149 588 5693
spec 47837 588 47838
spec 47822 303 47839
spec 47807 581 47840
spec 97 588 5693
mp 47795 47841 47842
mp 587 47843 5693
mp 47758 47790 47844
mp 47737 47752 47845
+ 1037 1
= 47847 47532
imp 47848 89
all 47849
imp 47850 89
= 47729 1037
imp 47852 89
all 47853
imp 47854 89
= 47743 39709
imp 47856 89
all 47857
imp 47858 89
+ 39709 1
= 47860 5
imp 47861 89
all 47862
imp 47863 89
imp 47864 47747
imp 47859 47865
+ 15077 993
+ 47867 1
= 47868 17
imp 47869 89
all 47870
imp 47871 89
= 47868 5
imp 47873 89
all 47874
imp 47875 89
imp 113 47876
imp 47872 47877
all 47878
spec 130 47750 5693
spec 47879 591 47880
spec 47866 592 47881
* 583 173
+ 47883 1
= 47884 1037
imp 47885 89
all 47886
imp 47887 89
= 47729 47883
imp 47889 89
all 47890
imp 47891 89
* 849 303
= 47743 47893
imp 47894 89
all 47895
imp 47896 89
+ 47893 1
= 47898 5
imp 47899 89
all 47900
imp 47901 89
imp 47902 47747
imp 47897 47903
* 581 6
spec 47879 47905 47880
spec 47904 591 47906
= 47750 47905
= 47728 1
imp 47909 47747
spec 115 47750 5693
spec 47910 47905 47911
= 1 47883
mulS 581 5
law 47914
refl 47905
law 47916
subst 47913 47905 47750 47915 47917
mp 47908 47912 47918
mp 47892 47907 47919
= 47898 1243
imp 47921 89
all 47922
imp 47923 89
imp 15895 47924
imp 7171 47925
+ 21975 1
= 47927 1209
imp 47928 89
all 47929
imp 47930 89
imp 113 47931
imp 7175 47932
all 47933
* 1067 17
+ 47935 1
= 47936 153
imp 47937 89
all 47938
imp 47939 89
imp 113 47940
imp 25406 47941
all 47942
all 47943
spec 162 581 5693
spec 47944 581 47945
spec 47934 6 47946
spec 47926 1 47947
mp 6803 47948 42869
mp 191 47949 5693
mp 47888 47920 47950
mp 47855 47882 47951
= 592 592
spec 47849 17 5693
mp 47953 47954 47615
intro 47955
mp 47851 47952 47956
mp 47733 47846 47957
mp 47690 47727 47958
= 592 589
= 47532 1
imp 47961 47703
spec 115 592 5693
spec 47962 589 47963
= 1 47523
refl 589
law 47966
subst 47965 589 384 5693 47967
subst 47961 384 589 47968 5693
mp 47960 47964 47969
mp 47686 47959 47970
mp 47680 47681 47971
intro 47972
mp 191 47973 15929
intro 47974
dne 47975
intro 47976
intro 47977
intro 47978
gen 47979
gen 47980
gen 47981
gen 47982
gen 47983
gen 47984
mp 602 47674 47985
intro 47986
imp 4378 89
spec 215 1 5693
spec 214 5 47989
mp 209 47990 21064
imp 2496 126
spec 115 5 5693
spec 47992 1 47993
subst 4378 1 5 5693 6521
mp 109 47994 47995
mp 113 5693 47996
intro 47997
mp 47988 47991 47998
intro 47999
gen 48000
gen 48001
mp 580 47987 48002
intro 48003
+ 5 337
= 48005 132
spec 26535 337 5693
* 5 448
+ 17 48008
= 48009 1
spec 15755 337 15756
subst 48010 338 132 47489 48011
mp 48006 48007 48012
intro 48013
mp 26537 5693 48014
intro 48015
gen 48016
mp 341 47484 48017
intro 48018
dne 48019
intro 48020
gen 48021
gen 48022
gen 48023
gen 48024
mp 577 48004 48025
intro 48026
* 32252 1
* 31845 17
s 48029
= 48028 48030
imp 48031 89
all 48032
imp 48033 89
imp 3000 48034
all 48035
imp 48036 89
all 48037
imp 209 388
imp 249 48039
all 48040
* 6 532
s 48042
* 48043 1
* 14522 17
s 48045
= 48044 48046
imp 48047 89
all 48048
imp 48049 89
imp 443 48050
all 48051
imp 48052 89
all 48053
imp 48054 89
imp 48041 48055
imp 379 48056
spec 462 17 5693
spec 48057 5 48058
mp 513 48059 5693
mp 520 48060 5693
+ 31850 117
= 5 48062
imp 48063 89
all 48064
imp 48065 89
imp 48066 89
imp 47359 48067
imp 48068 89
imp 719 46529
imp 703 48070
all 48071
all 48072
imp 48073 89
imp 48069 48074
imp 48075 89
imp 48076 89
all 48077
imp 48078 89
s 47486
* 447 384
+ 48081 17
* 48080 48082
+ 384 48083
= 48084 482
imp 48085 89
all 48086
imp 48087 89
imp 48088 89
imp 480 48089
imp 48090 89
* 46855 117
s 48092
* 46854 539
+ 48094 132
* 48093 48095
+ 539 48096
= 48097 541
imp 48098 89
all 48099
imp 48100 89
imp 48101 89
imp 538 48102
imp 48103 89
imp 548 48104
imp 531 48105
all 48106
all 48107
imp 48108 89
imp 48091 48109
imp 48110 89
s 328
* 322 132
+ 48113 5
* 48112 48114
+ 132 48115
spec 48077 48116 5693
= 25 447
imp 48118 89
all 48119
imp 48120 89
imp 126 31303
spec 180 5 5693
spec 48122 322 48123
= 133 447
imp 48125 89
all 48126
imp 48127 89
imp 2382 126
imp 20285 48129
spec 19195 117 19196
spec 48130 322 48131
mp 34290 48132 5693
+ 22062 1
= 48134 447
imp 48135 89
all 48136
imp 48137 89
= 133 22062
imp 48139 89
all 48140
imp 48141 89
= 2378 44057
imp 48143 89
all 48144
imp 48145 89
+ 44057 1
= 48147 5
imp 48148 89
all 48149
imp 48150 89
imp 48151 2382
imp 48146 48152
= 1374 17
imp 48154 89
all 48155
imp 48156 89
imp 113 3202
imp 48157 48158
all 48159
spec 130 117 5693
spec 48160 6275 48161
spec 48153 322 48162
= 117 6275
spec 20939 6275 20940
= 1 22062
refl 6275
law 48167
subst 48166 6275 117 22068 48168
mp 48164 48165 48169
mp 48142 48163 48170
= 48147 588
imp 48172 89
all 48173
imp 48174 89
imp 2382 48175
imp 17362 48176
= 236 583
imp 48178 89
all 48179
imp 48180 89
+ 6245 1
= 48182 1037
imp 48183 89
all 48184
imp 48185 89
imp 113 48186
imp 48181 48187
all 48188
= 48182 153
imp 48190 89
all 48191
imp 48192 89
imp 113 48193
imp 513 48194
all 48195
all 48196
spec 162 51 5693
spec 48197 173 48198
spec 48189 117 48199
spec 48177 117 48200
mp 17358 48201 25993
spec 97 117 5693
mp 19253 48202 48203
mp 48138 48171 48204
mp 48128 48133 48205
mp 48121 48124 48206
mp 480 5693 48207
* 1 48114
+ 48209 132
* 48210 323
+ 48211 5
= 48116 48212
spec 48086 48210 5693
s 490
* 48215 48082
+ 384 48216
* 1 48082
+ 48218 384
* 48219 448
+ 48220 17
= 48217 48221
s 47360
* 31844 532
+ 48224 5
* 48223 48225
+ 532 48226
* 1 48225
+ 48228 532
* 48229 31845
+ 48230 5
= 48227 48231
all 48232
s 47379
* 46854 17
+ 48235 5
* 48234 48236
+ 17 48237
* 1 48236
+ 48239 17
* 48240 46855
+ 48241 5
= 48238 48242
all 48243
all 48244
spec 475 322 5693
spec 48245 132 48246
spec 48233 5 48247
spec 48222 1 48248
mp 48213 48214 48249
intro 48250
mp 48088 48208 48251
intro 48252
mp 48091 5693 48253
= 47426 48096
imp 48255 89
all 48256
imp 48257 89
* 32161 1
= 48259 5
imp 48260 89
all 48261
imp 48262 89
= 21752 32167
imp 48264 89
all 48265
imp 48266 89
imp 48267 89
imp 32165 48268
imp 48269 89
imp 48263 48270
imp 32174 48271
+ 48224 117
* 48030 48273
= 174 44221
imp 48275 89
all 48276
imp 48277 89
+ 44226 17
= 799 48279
imp 48280 89
all 48281
imp 48282 89
imp 48283 89
imp 48278 48284
imp 48285 89
* 44221 1
= 48287 5
imp 48288 89
all 48289
imp 48290 89
= 21894 48279
imp 48292 89
all 48293
imp 48294 89
imp 48295 89
imp 48278 48296
imp 48297 89
imp 48291 48298
imp 48286 48299
all 48300
* 14710 1
= 48302 5
imp 48303 89
all 48304
imp 48305 89
= 22446 14716
imp 48307 89
all 48308
imp 48309 89
imp 48310 89
imp 14714 48311
imp 48312 89
imp 48306 48313
imp 14723 48314
all 48315
all 48316
= 1305 482
imp 48318 89
all 48319
imp 48320 89
imp 48321 89
imp 480 48322
imp 48323 89
= 32282 482
imp 48325 89
all 48326
imp 48327 89
imp 48328 89
imp 480 48329
imp 48330 89
imp 494 48331
imp 48324 48332
all 48333
all 48334
all 48335
spec 508 532 5693
spec 48336 384 48337
spec 48317 5 48338
spec 48301 1 48339
spec 48272 48274 48340
mp 548 48341 5693
= 47426 48093
imp 48343 89
all 48344
imp 48345 89
* 849 539
s 48347
* 48348 132
s 48349
= 48259 48350
imp 48351 89
all 48352
imp 48353 89
* 48350 5
= 48259 48355
imp 48356 89
all 48357
imp 48358 89
imp 48354 48359
= 48287 17
imp 48361 89
all 48362
imp 48363 89
= 48287 69
imp 48365 89
all 48366
imp 48367 89
imp 48364 48368
all 48369
spec 269 32252 5693
spec 48370 48030 48371
spec 48360 48273 48372
* 6 539
s 48374
* 48375 1
= 48376 48350
imp 48377 89
all 48378
imp 48379 89
imp 3197 48380
spec 48381 5 5693
mp 531 48382 5693
mp 48346 48373 48383
mp 48258 48342 48384
intro 48385
intro 48386
gen 48387
gen 48388
mp 48108 48254 48389
intro 48390
mp 48111 48117 48391
intro 48392
mp 48079 5693 48393
intro 48394
gen 48395
mp 48038 48061 48396
intro 48397
dne 48398
intro 48399
intro 48400
intro 48401
gen 48402
gen 48403
gen 48404
gen 48405
mp 572 48027 48406
intro 48407
mp 480 5693 5693
intro 48409
intro 48410
mp 488 5693 48411
intro 48412
dne 48413
mp 480 5693 48414
mp 486 5693 5693
intro 48416
intro 48417
mp 488 5693 48418
intro 48419
dne 48420
= 19276 48062
imp 48422 89
all 48423
imp 48424 89
= 47360 17
imp 48426 89
all 48427
+ 46860 132
= 1708 48429
imp 48430 89
all 48431
imp 48432 89
* 8 31845
+ 48434 117
= 19276 48435
spec 48431 8 5693
* 18 46855
+ 48438 132
= 6217 48439
* 5 31845
+ 48441 117
subst 6525 532 48442 5693 6557
* 17 46855
+ 48444 132
+ 48445 1
= 48446 48439
* 46855 5
= 1 48448
refl 47360
law 48450
subst 48449 47360 17 5693 48451
subst 4547 17 47360 48452 6497
+ 48445 48448
= 48454 1
* 1 40305
+ 16523 117
+ 40306 48457
+ 5 48458
+ 16432 48459
+ 48456 48460
+ 1 48461
= 1 48439
= 48439 1
+ 40306 16523
+ 5 48465
+ 16432 48466
+ 48456 48467
+ 1 48468
+ 48469 117
+ 40326 16528
+ 17 48471
+ 16438 48472
+ 41462 48473
+ 5 48474
+ 48475 132
= 48476 1
+ 48468 117
+ 1 48478
+ 48474 132
+ 5 48480
= 48481 8
= 48480 1
+ 48467 117
+ 48456 48484
+ 48473 132
+ 41462 48486
+ 41462 1
= 48487 48488
= 48486 1
+ 48466 117
+ 16432 48491
+ 48472 132
+ 16438 48493
= 48494 16443
= 48493 1
+ 48465 117
+ 5 48497
+ 48471 132
+ 17 48499
= 48500 25
+ 48471 1
+ 40326 16534
= 48502 48503
+ 40458 5
+ 48505 1
+ 40458 8
= 48506 48507
all 48508
spec 23 40306 5693
spec 48509 16523 48510
spec 48504 117 48511
refl 48498
law 48513
subst 48501 48497 48458 48512 48514
+ 48472 1
+ 17 48502
= 48516 48517
spec 15794 48465 15795
spec 48518 117 48519
subst 48496 48498 48459 48515 48520
refl 48492
law 48522
subst 48495 48491 48459 48521 48523
+ 48473 1
+ 16438 48516
= 48525 48526
spec 16501 48466 16502
spec 48527 117 48528
subst 48490 48492 48460 48524 48529
refl 48485
law 48531
subst 48489 48484 48460 48530 48532
+ 48474 1
+ 41462 48525
= 48534 48535
+ 41468 5
+ 48537 1
+ 41468 8
= 48538 48539
all 48540
spec 23 48456 5693
spec 48541 48467 48542
spec 48536 117 48543
subst 48483 48485 48461 48533 48544
refl 48479
law 48546
subst 48482 48478 48461 48545 48547
+ 48475 1
+ 5 48534
= 48549 48550
spec 22 48468 9173
spec 48551 117 48552
subst 48477 48479 48462 48548 48553
= 48439 7983
= 48438 1
+ 40305 384
+ 51 48557
* 13 48558
+ 40298 532
+ 51 48560
* 19101 48561
= 48562 1
+ 48456 16432
+ 1 48564
+ 48565 48466
+ 41462 16438
+ 5 48567
+ 48568 48472
= 48569 1
+ 48564 48466
+ 1 48571
+ 48567 48472
+ 5 48573
= 48574 8
+ 48567 1
+ 41462 16443
= 48576 48577
spec 48541 16432 48542
spec 48578 48466 48579
refl 48572
law 48581
subst 48575 48571 48468 48580 48582
+ 48568 1
+ 5 48576
= 48584 48585
spec 22 48564 9173
spec 48586 48466 48587
subst 48570 48572 48469 48583 48588
* 1 48558
* 5 48558
+ 48590 48591
* 5 48561
* 17 48561
+ 48593 48594
= 48595 1
+ 48565 48591
+ 48568 48594
= 48598 48584
= 48594 1
* 5 48557
+ 27286 48601
* 17 48560
+ 27288 48603
= 48604 1
+ 5 48601
+ 17 48603
= 48607 25
+ 40298 1
* 17 48609
+ 40326 70
= 48610 48611
spec 27302 40305 27303
spec 48612 384 48613
refl 48606
law 48615
subst 48608 48601 48465 48614 48616
+ 1 48603
= 48604 48618
refl 48602
law 48620
subst 48619 27286 5 27292 48621
subst 48605 48606 48466 48617 48622
spec 27298 48557 27304
subst 48600 48602 48466 48623 48624
refl 48597
law 48626
subst 48599 48591 48466 48625 48627
+ 1 48594
= 48595 48629
= 48593 1
* 1 48557
+ 52 48632
* 5 48560
+ 27286 48634
= 48635 1
+ 1 48632
+ 5 48634
= 48638 8
* 5 48609
+ 41462 59
= 48640 48641
spec 73 40305 27718
spec 48642 384 48643
refl 48637
law 48645
subst 48639 48632 48564 48644 48646
+ 1 48634
= 48635 48648
refl 48633
law 48650
subst 48649 52 1 27711 48651
subst 48636 48637 48565 48647 48652
spec 27717 48557 27719
subst 48631 48633 48565 48653 48654
refl 48592
law 48656
subst 48630 48590 48565 48655 48657
subst 48596 48597 48566 48628 48658
* 19101 1
+ 59 70
= 48660 48661
spec 80 1 5693
spec 79 5 48663
spec 48662 48558 48664
subst 48563 48592 48566 48659 48665
subst 48563 48566 48469 48589 48666
* 13 31845
* 19101 46855
= 48669 48660
= 46855 1
+ 48557 51
+ 48560 51
= 48673 1
+ 40305 5909
+ 40298 236
+ 51 48609
= 48676 48677
+ 40328 8
+ 40328 1
+ 5 48680
= 48679 48681
all 48682
spec 34 40305 5693
spec 48683 51 48684
spec 48678 384 48685
+ 40305 3918
+ 40298 3769
= 48688 48609
refl 48687
law 48690
subst 48689 3918 5909 27723 48691
+ 48560 1
+ 40298 1374
= 48693 48694
+ 40328 5
+ 48696 1
= 48697 48679
all 48698
spec 23 40305 5693
spec 48699 384 48700
spec 48695 51 48701
subst 48674 48687 48675 48692 48702
subst 48674 48675 48558 48686 48703
s 48557
= 1 48673
+ 48557 0
s 48707
+ 48560 0
s 48709
= 48710 198
add0 48557
law 48712
refl 48708
law 48714
subst 48711 48707 48557 48713 48715
addS 48557 0
law 48717
subst 48674 48708 48705 48716 48718
refl 48672
law 48720
subst 48706 48672 48705 48719 48721
= 46855 198
= 46854 1
* 5914 384
* 5909 532
= 48726 1
+ 384 40305
spec 18749 40305 18750
+ 44057 40305
+ 31026 40298
+ 1 40298
= 48731 48732
spec 56 384 5693
refl 48730
law 48735
subst 48733 44057 384 48734 48736
= 41419 41421
spec 9016 132 9017
spec 48738 384 48739
subst 48727 48730 48728 48737 48740
subst 48727 48728 48557 48729 48741
= 46854 16467
= 583 1
spec 16537 51 16538
= 1 3918
= 3918 1
= 27733 198
add0 132
law 48749
refl 12519
law 48751
subst 48748 3303 132 48750 48752
addS 132 0
law 48754
subst 48747 12519 581 48753 48755
refl 3755
law 48757
subst 48746 3755 581 48756 48758
subst 48744 3755 5914 48745 48759
refl 31844
law 48761
subst 48743 581 5914 48760 48762
subst 48724 48725 48557 48742 48763
refl 31845
law 48765
subst 48723 31844 48557 48764 48766
subst 48671 48705 48672 48722 48767
subst 48671 48672 48558 48704 48768
refl 48668
law 48770
subst 48670 31845 48558 48769 48771
= 48438 46860
refl 48434
law 48774
subst 48773 8 13 20829 48775
subst 48556 48668 48559 48772 48776
subst 48556 48559 48469 48667 48777
refl 48435
law 48779
subst 48555 48434 48469 48778 48780
subst 48464 48470 48462 48554 48781
subst 48463 48435 48462 48782 48780
+ 48459 48565
+ 16528 132
+ 40326 48785
+ 17 48786
+ 48787 48568
= 48788 1
+ 16432 48458
+ 48456 48790
+ 1 48791
+ 5 48792
+ 16438 48786
+ 41462 48794
+ 5 48795
+ 17 48796
= 48797 1
+ 5 48791
+ 1 48799
+ 17 48795
+ 5 48801
= 48802 8
= 48801 1
+ 5 48790
+ 48456 48805
+ 17 48794
+ 41462 48807
= 48808 48488
+ 17 16443
+ 16438 25
= 48810 48811
spec 15714 16432 15715
spec 48812 48458 48813
refl 48806
law 48815
subst 48809 48805 48460 48814 48816
+ 17 48488
+ 41462 25
= 48818 48819
spec 15714 48456 15715
spec 48820 48790 48821
subst 48804 48806 48461 48817 48822
refl 48800
law 48824
subst 48803 48799 48461 48823 48825
spec 15714 1 15715
spec 32 48791 48827
subst 48798 48800 48462 48826 48828
+ 48458 48565
+ 5 48830
+ 48786 48568
+ 17 48832
= 48833 25
= 48832 1
+ 16432 48457
+ 48456 48836
+ 1 48837
+ 40306 48838
+ 16438 48785
+ 41462 48840
+ 5 48841
+ 40326 48842
= 48843 1
+ 40306 48837
+ 1 48845
+ 40326 48841
+ 5 48847
= 48848 8
= 48847 1
+ 40306 48836
+ 48456 48851
+ 40326 48840
+ 41462 48853
= 48854 48488
+ 40326 16443
+ 40326 1
+ 16438 48857
= 48856 48858
+ 40458 1
+ 5 48860
= 48507 48861
all 48862
spec 34 40306 5693
spec 48863 16432 48864
spec 48859 48457 48865
refl 48852
law 48867
subst 48855 48851 48790 48866 48868
+ 40326 48488
+ 41462 48857
= 48870 48871
spec 48863 48456 48864
spec 48872 48836 48873
subst 48850 48852 48791 48869 48874
refl 48846
law 48876
subst 48849 48845 48791 48875 48877
+ 40326 8
+ 5 48857
= 48879 48880
spec 48863 1 48864
spec 48881 48837 48882
subst 48844 48846 48792 48878 48883
+ 48457 48565
+ 40306 48885
+ 48785 48568
+ 40326 48887
= 48888 48857
= 48887 1
+ 48456 16441
+ 1 48891
+ 16523 48892
+ 41462 16484
+ 5 48894
+ 16528 48895
= 48896 1
+ 16523 48891
+ 1 48898
+ 16528 48894
+ 5 48900
= 48901 8
= 48900 1
+ 16523 16441
+ 48456 48904
+ 16528 16484
+ 41462 48906
= 48907 48488
+ 16528 16443
+ 16438 16534
= 48909 48910
+ 5 39819
= 16549 48912
all 48913
spec 34 16523 5693
spec 48914 16432 48915
spec 48911 117 48916
refl 48905
law 48918
subst 48908 48904 48836 48917 48919
+ 16528 48488
+ 41462 16534
= 48921 48922
spec 48914 48456 48915
spec 48923 16441 48924
subst 48903 48905 48837 48920 48925
refl 48899
law 48927
subst 48902 48898 48837 48926 48928
+ 16528 8
+ 5 16534
= 48930 48931
spec 48914 1 48915
spec 48932 48891 48933
subst 48897 48899 48838 48929 48934
+ 117 48565
+ 16523 48936
+ 132 48568
+ 16528 48938
= 48939 16534
= 48938 1
+ 117 48564
+ 1 48942
+ 132 48567
+ 5 48944
= 48945 8
= 48944 1
+ 48456 16449
+ 41462 16451
= 48949 48488
refl 48948
law 48951
subst 48950 16449 16441 16454 48952
+ 132 48488
+ 41462 133
= 48954 48955
spec 22015 48456 22016
spec 48956 16432 48957
subst 48947 48948 48891 48953 48958
refl 48943
law 48960
subst 48946 48942 48891 48959 48961
spec 22015 1 22016
spec 8898 48564 48963
subst 48941 48943 48892 48962 48964
refl 48937
law 48966
subst 48940 48936 48892 48965 48967
+ 48785 1
+ 16528 133
= 48969 48970
spec 16551 117 16552
spec 48971 48565 48972
subst 48890 48937 48893 48968 48973
subst 48890 48893 48838 48935 48974
refl 48886
law 48976
subst 48889 48885 48838 48975 48977
+ 48786 1
+ 40326 48969
= 48979 48980
spec 48509 48457 48510
spec 48981 48565 48982
subst 48835 48886 48839 48978 48983
subst 48835 48839 48792 48884 48984
refl 48831
law 48986
subst 48834 48830 48792 48985 48987
+ 48787 1
+ 17 48979
= 48989 48990
spec 15794 48458 15795
spec 48991 48565 48992
subst 48789 48831 48793 48988 48993
subst 48789 48793 48462 48829 48994
+ 48459 47360
+ 48787 48448
= 48997 48989
= 48448 1
* 48558 1
* 48561 5
= 49001 1
* 48557 1
+ 55 49003
* 48560 5
+ 739 49005
= 49006 1
+ 1 49003
+ 5 49005
= 49009 8
= 49005 1
* 40305 1
+ 49012 4618
* 40298 5
+ 49014 4771
= 49015 1
+ 48456 4618
+ 41462 4771
= 49018 48488
refl 49017
law 49020
subst 49019 4618 16432 16470 49021
= 49015 16474
= 49014 1
* 132 16432
* 384 16438
= 49026 1
* 12443 384
* 16523 1
* 5 4618
= 49029 49030
spec 85 132 27778
spec 49031 384 49032
* 4460 384
* 4615 532
= 49035 16467
= 4618 16432
spec 66 132 5693
spec 49037 1 49038
refl 49034
law 49040
subst 49036 4460 12443 49039 49041
= 1 49035
spec 41162 1 41163
spec 40783 384 49044
subst 49043 49034 49025 49045 49041
subst 49027 49034 49028 49042 49046
subst 49027 49028 48456 49033 49047
* 132 4618
* 384 4771
= 49050 4618
refl 49049
law 49052
subst 49051 4618 16432 16470 49053
spec 41628 1 41629
subst 49024 49049 49025 49054 49055
subst 49024 49025 48456 49048 49056
refl 49013
law 49058
subst 49023 49012 48456 49057 49059
subst 49016 49017 48564 49022 49060
* 48560 1
+ 41626 4773
= 49062 49063
* 48696 1
+ 41652 59
= 49065 49066
all 49067
spec 80 40305 5693
spec 49068 384 49069
spec 49064 1 49070
subst 49011 49013 48564 49061 49071
refl 49008
law 49073
subst 49010 49003 48564 49072 49074
+ 1 49005
= 49006 49076
refl 49004
law 49078
subst 49077 55 1 9005 49079
subst 49007 49008 48565 49075 49080
* 48561 1
+ 55 49062
= 49082 49083
spec 9016 48557 9017
spec 49084 1 49085
subst 49002 49004 48565 49081 49086
= 48448 64
subst 49088 31845 48558 48769 48451
subst 48999 49000 48565 49087 49089
refl 48996
law 49091
subst 48998 47360 48565 49090 49092
+ 1 48448
= 48454 49094
= 48445 1
= 48445 7983
= 48444 1
= 48444 70
refl 48441
law 49100
subst 49099 31845 48558 48769 49101
subst 49098 48591 48466 48625 49102
refl 48442
law 49104
subst 49097 48441 48466 49103 49105
subst 49096 48491 48459 48521 49106
+ 48442 47360
refl 49108
law 49109
subst 49095 48442 48459 49107 49110
subst 48455 48996 48784 49093 49111
subst 48455 48784 48462 48995 49112
subst 48455 48462 48435 48783 49113
subst 48447 47360 17 48453 49114
subst 48440 48442 532 48443 49115
mp 48436 48437 49116
intro 49117
mp 48433 5693 49118
intro 49119
gen 49120
mp 48428 5693 49121
intro 49122
dne 49123
mp 48425 5693 49124
intro 49125
gen 49126
mp 485 48421 49127
intro 49128
dne 49129
mp 499 48415 49130
intro 49131
intro 49132
intro 49133
gen 49134
gen 49135
gen 49136
gen 49137
gen 49138
mp 509 48408 49139
intro 49140
* 686 4525
+ 117 49142
= 49143 1
* 1 12417
* 117 117
* 17 49146
* 1 49147
+ 5 12418
+ 49148 49149
+ 49145 49150
+ 40294 49151
+ 64 49152
* 5 4525
+ 49154 117
* 49155 581
+ 49156 17
= 1 49157
= 49157 1
+ 49148 12418
+ 49145 49160
+ 40294 49161
+ 64 49162
+ 49163 5
* 5 12637
* 132 132
* 117 49166
* 5 49167
+ 49168 12638
+ 49165 49169
+ 40336 49170
+ 24594 49171
+ 49172 17
= 49173 1
+ 49162 5
+ 64 49175
+ 49171 17
+ 24594 49177
= 49178 41027
= 49177 1
+ 49161 5
+ 40294 49181
+ 49170 17
+ 40336 49183
= 49184 40365
= 49183 1
+ 49160 5
+ 49145 49187
+ 49169 17
+ 49165 49189
+ 49165 1
= 49190 49191
= 49189 1
+ 12418 5
+ 49148 49194
+ 12638 17
+ 49168 49196
+ 49168 1
= 49197 49198
= 49196 1
+ 5 12417
+ 17 49201
+ 117 25
+ 17 118
= 49203 49204
spec 8899 5 8900
spec 49205 12417 49206
+ 17 41011
+ 12637 17
+ 117 49209
= 49210 118
spec 12789 5 12790
refl 49208
law 49213
subst 49211 41011 49201 49212 49214
spec 12797 5 12798
subst 49200 49208 49202 49215 49216
subst 49200 49202 49149 49207 49217
refl 49195
law 49219
subst 49199 49194 49149 49218 49220
+ 49169 1
+ 49168 12795
= 49222 49223
* 384 384
* 132 49225
* 17 49226
+ 49227 5
+ 49228 1
+ 49227 8
= 49229 49230
all 49231
spec 23 49148 5693
spec 49232 12418 49233
spec 49224 5 49234
subst 49193 49195 49150 49221 49235
refl 49188
law 49237
subst 49192 49187 49150 49236 49238
+ 49170 1
+ 49165 49222
= 49240 49241
* 17 40305
+ 49243 5
+ 49244 1
+ 49243 8
= 49245 49246
all 49247
spec 23 49145 5693
spec 49248 49160 49249
spec 49242 5 49250
subst 49186 49188 49151 49239 49251
refl 49182
law 49253
subst 49185 49181 49151 49252 49254
+ 49171 1
+ 40336 49240
= 49256 49257
spec 40738 49161 40739
spec 49258 5 49259
subst 49180 49182 49152 49255 49260
refl 49176
law 49262
subst 49179 49175 49152 49261 49263
+ 49172 1
+ 24594 49256
= 49265 49266
spec 41878 49162 41879
spec 49267 5 49268
subst 49174 49176 49153 49264 49269
= 49157 42
= 49156 1
+ 49145 17
+ 64 49273
* 49274 11769
+ 49165 117
+ 24594 49276
* 49277 5914
= 49278 1
+ 64 40294
+ 49280 49161
+ 24594 40336
+ 49282 1
+ 24594 40365
= 49283 49284
spec 41878 40294 41879
spec 49285 49161 49286
* 64 11769
* 49273 11769
+ 49288 49289
* 24594 5914
* 49276 5914
+ 49291 49292
= 49293 1
+ 49280 49289
+ 49282 49292
= 49296 49283
= 49292 1
+ 49145 49148
+ 49299 12418
+ 49165 49168
+ 49301 1
+ 49165 49198
= 49302 49303
spec 49248 49148 49249
spec 49304 12418 49305
* 49145 11769
* 17 11769
+ 49307 49308
* 49165 5914
* 117 5914
+ 49310 49311
= 49312 1
+ 49299 49308
+ 49301 49311
= 49315 49302
= 49311 1
+ 27288 12417
* 117 51
+ 49319 12637
= 49320 12788
spec 53 17 5693
refl 49318
law 49323
subst 49321 27288 17 49322 49324
* 117 236
+ 49319 258
= 49326 49327
spec 27276 51 27277
spec 49328 117 49329
subst 49317 49318 12418 49325 49330
refl 49314
law 49332
subst 49316 49308 12418 49331 49333
+ 1 49311
= 49312 49335
= 49310 1
* 49145 51
* 49145 117
+ 49338 49339
* 49165 51
* 49165 132
+ 49341 49342
= 49343 1
+ 49145 49339
+ 49165 49342
= 49346 49191
= 49342 1
* 12417 117
* 1 49349
* 12637 132
* 5 49351
= 49352 59
* 117 4460
= 29260 49354
spec 27257 117 27258
spec 49355 117 49356
refl 49350
law 49358
subst 49353 49349 49147 49357 49359
* 49165 1
* 5 29260
= 49361 49362
spec 85 12417 27778
spec 49363 117 49364
subst 49348 49350 49148 49360 49365
refl 49345
law 49367
subst 49347 49339 49148 49366 49368
+ 1 49342
= 49343 49370
spec 53 49145 5693
refl 49340
law 49373
subst 49371 49338 49145 49372 49374
subst 49344 49345 49299 49369 49375
* 49165 236
+ 49341 49361
= 49377 49378
* 49243 8
* 49243 5
* 49243 1
+ 49381 49382
= 49380 49383
all 49384
spec 74 49145 5693
spec 49385 51 49386
spec 49379 117 49387
subst 49337 49340 49299 49376 49388
refl 49309
law 49390
subst 49336 49307 49299 49389 49391
subst 49313 49314 49300 49334 49392
* 49276 1
+ 49361 258
= 49394 49395
* 49244 1
+ 49382 59
= 49397 49398
all 49399
spec 80 49145 5693
spec 49400 17 49401
spec 49396 11769 49402
subst 49298 49309 49300 49393 49403
subst 49298 49300 49161 49306 49404
refl 49295
law 49406
subst 49297 49289 49161 49405 49407
+ 1 49292
= 49293 49409
= 49291 1
* 64 51
+ 49412 40959
* 24594 51
+ 49414 40962
= 49415 1
+ 64 40959
+ 24594 40962
= 49418 41027
refl 49417
law 49420
subst 49419 40959 40294 41003 49421
+ 1 40962
= 49415 49423
spec 53 64 5693
refl 49413
law 49426
subst 49424 49412 64 49425 49427
subst 49416 49417 49280 49422 49428
* 24594 236
+ 49414 40999
= 49430 49431
spec 41842 51 41843
spec 49432 117 49433
subst 49411 49413 49280 49429 49434
refl 49290
law 49436
subst 49410 49288 49280 49435 49437
subst 49294 49295 49281 49408 49438
* 49277 1
+ 40999 49394
= 49440 49441
spec 41015 49273 41016
spec 49442 11769 49443
subst 49279 49290 49281 49439 49444
subst 49279 49281 49163 49287 49445
* 49274 303
* 49277 581
= 49448 49440
refl 49447
law 49450
subst 49449 303 11769 12532 49451
= 49156 28653
= 49155 1
+ 64 49145
+ 49455 17
+ 24594 49165
+ 49457 1
+ 24594 49191
= 49458 49459
spec 41878 49145 41879
spec 49460 17 49461
= 49155 6217
= 49154 1
* 1 49201
* 5 25
+ 24594 59
= 49466 49467
spec 73 5 27718
spec 49468 12417 49469
= 49154 59
= 4525 1
= 4525 42
refl 465
law 49474
subst 49473 368 12417 12446 49475
subst 49472 41011 49201 49212 49476
refl 468
law 49478
subst 49471 465 49201 49477 49479
subst 49464 49465 49455 49470 49480
refl 469
law 49482
subst 49463 468 49455 49481 49483
subst 49454 49456 49274 49462 49484
refl 470
law 49486
subst 49453 469 49274 49485 49487
subst 49272 49447 49275 49452 49488
subst 49272 49275 49163 49446 49489
refl 471
law 49491
subst 49271 470 49163 49490 49492
subst 49159 49164 49153 49270 49493
subst 49158 471 49153 49494 49492
+ 49148 49201
+ 49145 49496
+ 40294 49497
+ 64 49498
+ 17 49499
+ 17 12637
+ 49168 49501
+ 49165 49502
+ 40336 49503
+ 24594 49504
+ 117 49505
= 49506 1
+ 17 49498
+ 64 49508
+ 117 49504
+ 24594 49510
= 49511 41027
= 49510 1
+ 17 49497
+ 40294 49514
+ 117 49503
+ 40336 49516
= 49517 40365
= 49516 1
+ 17 49496
+ 49145 49520
+ 117 49502
+ 49165 49522
= 49523 49191
= 49522 1
+ 49148 49202
+ 117 49501
+ 49168 49527
= 49528 49198
refl 49526
law 49530
subst 49529 49202 49149 49207 49531
+ 117 49198
+ 49168 118
= 49533 49534
spec 8899 49148 8900
spec 49535 49201 49536
subst 49525 49526 49150 49532 49537
refl 49521
law 49539
subst 49524 49520 49150 49538 49540
+ 117 49191
+ 49165 118
= 49542 49543
spec 8899 49145 8900
spec 49544 49496 49545
subst 49519 49521 49151 49541 49546
refl 49515
law 49548
subst 49518 49514 49151 49547 49549
+ 117 40365
+ 40336 118
= 49551 49552
spec 8899 40294 8900
spec 49553 49497 49554
subst 49513 49515 49152 49550 49555
refl 49509
law 49557
subst 49512 49508 49152 49556 49558
+ 117 41027
+ 24594 118
= 49560 49561
spec 8899 64 8900
spec 49562 49498 49563
subst 49507 49509 49153 49559 49564
= 49143 118
= 49142 1
* 12632 49201
* 12636 49501
= 49569 1
+ 40294 49299
+ 64 49571
+ 49201 49572
+ 40336 49301
+ 24594 49574
+ 49501 49575
= 49576 1
+ 49148 12417
+ 49145 49578
+ 40294 49579
+ 64 49580
+ 5 49581
+ 49168 12637
+ 49165 49583
+ 40336 49584
+ 24594 49585
+ 17 49586
= 49587 1
+ 5 49580
+ 64 49589
+ 17 49585
+ 24594 49591
= 49592 41027
= 49591 1
+ 5 49579
+ 40294 49595
+ 17 49584
+ 40336 49597
= 49598 40365
= 49597 1
+ 5 49578
+ 49145 49601
+ 17 49583
+ 49165 49603
= 49604 49191
+ 17 49198
+ 49168 25
= 49606 49607
spec 15714 49148 15715
spec 49608 12417 49609
refl 49602
law 49611
subst 49605 49601 49496 49610 49612
+ 17 49191
+ 49165 25
= 49614 49615
spec 15714 49145 15715
spec 49616 49578 49617
subst 49600 49602 49497 49613 49618
refl 49596
law 49620
subst 49599 49595 49497 49619 49621
+ 17 40365
+ 40336 25
= 49623 49624
spec 15714 40294 15715
spec 49625 49579 49626
subst 49594 49596 49498 49622 49627
refl 49590
law 49629
subst 49593 49589 49498 49628 49630
+ 17 41027
+ 24594 25
= 49632 49633
spec 15714 64 15715
spec 49634 49580 49635
subst 49588 49590 49499 49631 49636
+ 12417 49572
+ 5 49638
+ 12637 49575
+ 17 49640
= 49641 25
= 49640 1
+ 12417 49571
+ 64 49644
+ 12637 49574
+ 24594 49646
= 49647 41027
= 49646 1
+ 12417 49299
+ 40294 49650
+ 12637 49301
+ 40336 49652
= 49653 40365
= 49652 1
+ 12417 49148
+ 49145 49656
+ 12637 49168
+ 49165 49658
= 49659 49191
spec 12789 49148 12790
refl 49657
law 49662
subst 49660 49656 49578 49661 49663
+ 12637 49191
+ 49165 12787
= 49665 49666
+ 40305 8
+ 40305 1
+ 5 49669
= 49668 49670
all 49671
spec 34 12417 5693
spec 49672 49145 49673
spec 49667 49148 49674
subst 49655 49657 49579 49664 49675
refl 49651
law 49677
subst 49654 49650 49579 49676 49678
+ 12637 40365
+ 40336 12787
= 49680 49681
spec 49672 40294 49673
spec 49682 49299 49683
subst 49649 49651 49580 49679 49684
refl 49645
law 49686
subst 49648 49644 49580 49685 49687
+ 12637 41027
+ 24594 12787
= 49689 49690
spec 49672 64 49673
spec 49691 49571 49692
subst 49643 49645 49581 49688 49693
refl 49639
law 49695
subst 49642 49638 49581 49694 49696
+ 49501 1
+ 17 12787
= 49698 49699
spec 15794 12417 15795
spec 49700 49572 49701
subst 49577 49639 49582 49697 49702
subst 49577 49582 49499 49637 49703
* 51 49201
* 12631 49201
+ 49705 49706
* 51 49501
* 12635 49501
+ 49708 49709
= 49710 1
+ 49201 49706
+ 49501 49709
= 49713 49698
= 49709 1
+ 40294 49148
+ 49455 49716
+ 40336 49168
+ 49457 49718
= 49719 1
+ 49145 49716
+ 64 49721
+ 49165 49718
+ 24594 49723
= 49724 41027
+ 49165 40365
+ 40336 49191
= 49726 49727
+ 49243 1
+ 5 49729
= 49246 49730
all 49731
spec 34 49145 5693
spec 49732 40294 49733
spec 49728 49148 49734
refl 49722
law 49736
subst 49725 49721 49571 49735 49737
spec 49460 49716 49461
subst 49720 49722 49572 49738 49739
* 9101 49201
+ 49465 49741
* 5 49501
* 12634 49501
+ 49743 49744
= 49745 1
+ 49455 49741
+ 49457 49744
= 49748 49458
= 49744 1
* 9101 5
* 9101 12417
+ 49751 49752
* 12634 17
* 12634 12637
+ 49754 49755
= 49756 1
+ 40294 49752
+ 40336 49755
= 49759 40365
= 49755 1
* 117 12417
* 1 49762
* 132 12637
* 5 49764
= 49765 59
= 49764 1
* 368 117
* 4524 132
= 49769 12443
refl 49768
law 49771
subst 49770 368 12417 12446 49772
= 1 49769
* 4524 1
* 132 258
= 49775 49776
spec 40784 17 40785
spec 49777 117 49778
subst 49774 49768 49762 49779 49772
subst 49767 49768 49349 49773 49780
subst 49767 49349 49147 49357 49781
refl 49763
law 49783
subst 49766 49762 49147 49782 49784
* 12634 1
* 5 4460
= 49786 49787
spec 85 117 27778
spec 49788 12417 49789
subst 49761 49763 49148 49785 49790
refl 49758
law 49792
subst 49760 49752 49148 49791 49793
+ 1 49755
= 49756 49795
= 49754 1
* 1 153
* 5 151
= 49799 59
refl 49798
law 49801
subst 49800 153 27769 28834 49802
spec 49788 5 49789
subst 49797 49798 40294 49803 49804
refl 49753
law 49806
subst 49796 49751 40294 49805 49807
subst 49757 49758 49716 49794 49808
* 12634 25
+ 49754 49786
= 49810 49811
* 12764 8
* 12764 5
+ 49814 27814
= 49813 49815
all 49816
spec 74 9101 5693
spec 49817 5 49818
spec 49812 12417 49819
subst 49750 49753 49716 49809 49820
refl 49747
law 49822
subst 49749 49741 49716 49821 49823
+ 1 49744
= 49745 49825
refl 49742
law 49827
subst 49826 49465 49455 49470 49828
subst 49746 49747 49717 49824 49829
* 12635 1
+ 59 49786
= 49831 49832
spec 79 9101 48663
spec 49833 49201 49834
subst 49715 49742 49717 49830 49835
subst 49715 49717 49572 49740 49836
refl 49712
law 49838
subst 49714 49706 49572 49837 49839
+ 1 49709
= 49710 49841
= 49708 1
+ 739 27323
* 51 12637
+ 6245 49845
= 49846 1
+ 5 27323
+ 17 49845
= 49849 25
spec 56 12417 5693
refl 49848
law 49852
subst 49850 27323 12417 49851 49853
+ 1 49845
= 49846 49855
refl 49844
law 49857
subst 49856 739 5 15731 49858
subst 49847 49848 49201 49854 49859
* 51 25
+ 6245 55
= 49861 49862
spec 9255 5 9256
spec 49863 12417 49864
subst 49843 49844 49201 49860 49865
refl 49707
law 49867
subst 49842 49705 49201 49866 49868
subst 49711 49712 49573 49840 49869
* 12636 1
+ 55 49831
= 49871 49872
spec 9016 12631 9017
spec 49873 49201 49874
subst 49570 49707 49573 49870 49875
subst 49570 49573 49499 49704 49876
* 12632 465
* 12636 4525
= 49879 49871
refl 49878
law 49881
subst 49880 465 49201 49477 49882
* 1 4525
= 49142 49884
refl 466
law 49886
subst 49885 464 12632 12738 49887
subst 49567 49878 49568 49883 49888
subst 49567 49568 49499 49877 49889
refl 467
law 49891
subst 49566 466 49499 49890 49892
subst 49144 49500 49153 49565 49893
subst 49144 49153 471 49495 49894
gen 49895
gen 49896
gen 49897
gen 49898
mp 476 49141 49899
intro 49900
imp 443 48034
all 49902
imp 49903 89
all 49904
imp 49905 89
imp 209 49906
all 49907
spec 49907 1 5693
spec 97 1 5693
mp 97 49909 49910
intro 49911
imp 307 48034
all 49913
imp 49914 89
all 49915
imp 49916 89
imp 399 49917
imp 49907 49918
all 49919
imp 1500 454
all 49921
imp 49922 89
all 49923
imp 49924 89
imp 102 49925
ind 49907
s 20298
* 49928 1
* 323 0
s 49930
= 49929 49931
imp 49932 89
all 49933
imp 49934 89
imp 1500 49935
all 49936
spec 49923 0 5693
spec 186 1 5693
imp 102 191
imp 757 49940
spec 19104 0 19105
spec 49941 1 49942
mp 1500 49943 5693
mp 102 49944 19724
mp 185 49939 49945
intro 49946
dne 49947
intro 49948
gen 49949
mp 49937 49938 49950
intro 49951
intro 49952
mp 49926 49927 49953
spec 31261 5 31263
mp 107 49955 31265
mp 399 49956 5693
mp 209 5693 49957
* 46855 17
s 49959
= 48044 49960
imp 49961 89
all 49962
imp 49963 89
imp 20592 49964
all 49965
imp 49966 89
all 49967
imp 49968 89
* 404 5
= 49970 48223
imp 49971 89
all 49972
imp 49973 89
imp 49974 89
all 49975
* 534 5
= 49977 48234
imp 49978 89
all 49979
imp 49980 89
imp 49981 89
all 49982
imp 49983 89
imp 3000 49984
imp 19253 49985
imp 46853 49986
imp 4745 49987
imp 20289 46899
imp 249 49989
all 49990
* 705 5
s 48259
= 49992 49993
imp 49994 89
all 49995
imp 49996 89
imp 49997 89
all 49998
imp 49999 89
imp 399 50000
imp 26537 50001
imp 49991 50002
imp 17585 50003
all 50004
= 59 710
imp 50006 89
all 50007
imp 50008 89
imp 383 50009
imp 249 50010
all 50011
* 794 5
* 43766 1
s 50014
= 50013 50015
imp 50016 89
all 50017
imp 50018 89
imp 50019 89
all 50020
imp 50021 89
imp 399 50022
imp 395 50023
imp 50012 50024
imp 17634 50025
all 50026
all 50027
spec 420 117 5693
spec 50028 17 50029
spec 50005 17 50030
spec 49988 5 50031
mp 379 50032 5693
mp 391 50033 5693
mp 19249 50034 19290
mp 816 50035 5693
* 48348 17
s 50037
= 48376 50038
imp 50039 89
all 50040
imp 50041 89
imp 20607 50042
all 50043
imp 50044 89
all 50045
imp 50046 89
* 47080 1
* 47111 17
s 50049
= 50048 50050
imp 50051 89
all 50052
imp 50053 89
imp 4189 50054
all 50055
imp 50056 89
all 50057
imp 50058 89
* 132 50038
+ 50060 17
* 48348 50061
s 50062
= 48376 50063
imp 50064 89
all 50065
imp 50066 89
imp 20607 50067
all 50068
* 17 48223
+ 50070 1
spec 50057 50071 5693
* 794 1
= 50073 5
imp 50074 89
all 50075
imp 50076 89
s 48448
* 48093 50078
* 117 50078
+ 50080 5
* 46855 50081
s 50082
= 1 50063
* 48348 1
s 50085
* 132 50086
+ 50087 1
* 48348 50088
s 50089
* 48350 50086
= 50090 50091
* 47111 1
s 50093
* 5 50094
+ 50095 1
* 47111 50096
s 50097
* 47111 5
s 50099
* 50100 50094
= 50098 50101
all 50102
spec 431 46855 5693
spec 50103 117 50104
spec 50092 5 50105
refl 50083
law 50107
subst 50084 50083 50079 50106 50108
imp 6220 89
* 48350 50038
= 48376 50111
imp 50112 89
all 50113
imp 50114 89
* 47111 384
s 50116
= 50073 50117
imp 50118 89
all 50119
imp 50120 89
* 50117 5
= 50073 50122
imp 50123 89
all 50124
imp 50125 89
imp 50121 50126
= 48302 17
imp 50128 89
all 50129
imp 50130 89
= 48302 69
imp 50132 89
all 50133
imp 50134 89
imp 50131 50135
all 50136
* 198 532
s 50138
spec 269 50139 5693
spec 50137 48093 50140
spec 50127 50078 50141
= 50048 50117
imp 50143 89
all 50144
imp 50145 89
imp 3197 50146
spec 50147 1 5693
spec 214 132 47989
spec 271 132 21205
mp 20607 50150 5693
mp 26490 50149 50151
mp 50110 50152 5693
mp 2376 50148 50153
mp 48380 50142 50154
mp 50115 5693 50155
intro 50156
* 47111 117
s 50158
* 50117 50159
= 50048 50160
imp 50161 89
all 50162
imp 50163 89
subst 4378 1 132 5693 6521
* 849 710
s 50166
* 50167 1
= 50168 5
imp 50169 89
all 50170
imp 50171 89
* 50078 48093
= 1 50111
* 48350 1
* 1 48350
= 50175 50176
spec 66 48093 5693
spec 50177 50078 50178
refl 50079
law 50180
subst 50174 50079 50173 50179 50181
* 43717 1
= 50183 50038
imp 50184 89
all 50185
imp 50186 89
= 50168 50159
imp 50188 89
all 50189
imp 50190 89
* 50159 5
= 50168 50192
imp 50193 89
all 50194
imp 50195 89
imp 50191 50196
* 993 799
s 50198
* 50199 1
= 50200 17
imp 50201 89
all 50202
imp 50203 89
= 50200 69
imp 50205 89
all 50206
imp 50207 89
imp 50204 50208
all 50209
spec 269 43665 5693
spec 50210 50078 50211
spec 50197 48093 50212
* 43665 17
= 50214 50078
spec 50185 17 5693
mp 50215 50216 5693
intro 50217
mp 50187 50213 50218
subst 50172 50173 50079 50182 50219
subst 50164 132 1 50165 50220
mp 50115 5693 50221
intro 50222
mp 50110 50157 50223
intro 50224
dne 50225
subst 50077 50079 50083 50109 50226
intro 50227
gen 50228
mp 50069 50072 50229
intro 50230
mp 50059 5693 50231
intro 50232
gen 50233
mp 49973 5693 50234
intro 50235
dne 50236
mp 50047 5693 50237
intro 50238
gen 50239
mp 49976 50036 50240
intro 50241
dne 50242
mp 49969 5693 50243
intro 50244
gen 50245
mp 49905 49958 50246
intro 50247
dne 50248
intro 50249
intro 50250
gen 50251
mp 49920 49954 50252
mp 49908 49912 50253
intro 50254
intro 50255
gen 50256
gen 50257
mp 463 49901 50258
intro 50259
s 153
* 17 50261
+ 50262 5
* 117 50263
s 50264
= 50265 1
* 17 17
* 5 50267
* 1 50268
+ 15839 24594
+ 50269 50270
+ 51 50271
s 368
* 50273 50261
= 1 50274
= 50274 1
+ 51 24594
+ 51 15839
* 50277 50278
+ 51 27769
* 12779 50280
= 50281 1
+ 50269 24594
+ 50278 50283
* 5 49147
+ 50285 12417
+ 50280 50286
= 50287 1
+ 15839 50283
+ 51 50289
+ 27769 50286
+ 51 50291
= 50292 236
+ 50285 1
+ 27769 50294
+ 50285 27771
= 50295 50296
+ 40335 8
+ 40335 1
+ 5 50299
= 50298 50300
all 50301
spec 34 15839 5693
spec 50302 50269 50303
spec 50297 24594 50304
refl 50290
law 50306
subst 50293 50289 50271 50305 50307
+ 50280 1
+ 51 27771
= 50309 50310
spec 8968 15839 8969
spec 50311 50283 50312
subst 50288 50290 50272 50308 50313
* 51 50278
* 24594 50278
+ 50315 50316
* 51 50280
* 12417 50280
+ 50318 50319
= 50320 1
+ 50278 50316
+ 50280 50319
= 50323 50309
= 50319 1
+ 24594 50269
+ 1 12417
= 27229 50327
spec 15 24594 5693
spec 50328 50269 50329
* 24594 15839
+ 49414 50331
* 12417 51
* 12417 27769
+ 50333 50334
= 50335 1
+ 24594 50331
+ 12417 50334
= 50338 27229
= 50334 1
* 1 50267
* 5 50341
* 5 49146
* 17 50343
= 50344 1
* 64 50267
spec 41001 50267 41002
* 59 50267
* 69 49146
* 1 49146
= 50349 50350
refl 50348
law 50352
subst 50351 59 64 41037 50353
= 1 50349
spec 84 50267 41042
subst 50355 50348 50342 50356 50353
subst 50345 50348 50346 50354 50357
subst 50345 50346 50269 50347 50358
* 17 15839
* 5 50360
* 117 27769
* 17 50362
= 50363 70
= 50362 1
* 15839 17
spec 27777 17 27779
* 70 17
* 153 117
= 50369 9101
refl 50368
law 50371
subst 50370 70 15839 19561 50372
= 1 50369
spec 27238 17 27788
subst 50374 50368 50360 50375 50372
subst 50365 50368 50366 50373 50376
subst 50365 50366 50341 50367 50377
refl 50361
law 50379
subst 50364 50360 50341 50378 50380
spec 27235 15839 27241
subst 50340 50361 50342 50381 50382
subst 50340 50342 50269 50359 50383
refl 50337
law 50385
subst 50339 50331 50269 50384 50386
+ 1 50334
= 50335 50388
spec 53 24594 5693
refl 50332
law 50391
subst 50389 49414 24594 50390 50392
subst 50336 50337 50326 50387 50393
* 12417 236
+ 50333 27233
= 50395 50396
* 12637 8
* 12637 5
+ 50399 29260
= 50398 50400
all 50401
spec 74 24594 5693
spec 50402 51 50403
spec 50397 15839 50404
subst 50325 50332 50326 50394 50405
subst 50325 50326 50283 50330 50406
refl 50322
law 50408
subst 50324 50316 50283 50407 50409
+ 1 50319
= 50320 50411
= 50318 1
* 51 15839
+ 10566 50414
* 51 27769
+ 10566 50416
= 50417 1
+ 51 50414
+ 51 50416
= 50420 236
spec 56 15839 5693
refl 50419
law 50423
subst 50421 50414 15839 50422 50424
+ 1 50416
= 50417 50426
refl 50415
law 50428
subst 50427 10566 51 10571 50429
subst 50418 50419 50278 50425 50430
spec 10674 15839 10675
subst 50413 50415 50278 50431 50432
refl 50317
law 50434
subst 50412 50315 50278 50433 50435
subst 50321 50322 50284 50410 50436
* 12779 1
+ 55 27233
= 50438 50439
spec 9016 24594 9017
spec 50440 50278 50441
subst 50282 50317 50284 50437 50442
subst 50282 50284 50272 50314 50443
* 50277 422
* 12779 50261
= 50446 50438
= 50261 1
+ 15839 51
= 27771 28510
spec 15 15839 5693
spec 50450 51 50451
s 15839
+ 27769 51
= 1 50454
= 50454 1
+ 15839 0
s 50457
+ 27769 0
s 50459
= 50460 198
add0 15839
law 50462
refl 50458
law 50464
subst 50461 50457 15839 50463 50465
addS 15839 0
law 50467
subst 50456 50458 50453 50466 50468
refl 50449
law 50470
subst 50455 50449 50453 50469 50471
= 50261 198
refl 422
law 50474
subst 50473 70 15839 19561 50475
subst 50448 50453 50449 50472 50476
subst 50448 50449 50278 50452 50477
refl 50445
law 50479
subst 50447 422 50278 50478 50480
* 1 50261
= 50274 50482
= 50273 1
+ 24594 51
spec 50328 51 50329
s 24594
= 1 12782
= 12782 1
+ 24594 0
s 50490
+ 12417 0
s 50492
= 50493 198
add0 24594
law 50495
refl 50491
law 50497
subst 50494 50490 24594 50496 50498
addS 24594 0
law 50500
subst 50489 50491 50487 50499 50501
refl 50485
law 50503
subst 50488 50485 50487 50502 50504
= 50273 198
refl 427
law 50507
subst 50506 69 24594 27246 50508
subst 50484 50487 50485 50505 50509
subst 50484 50485 50277 50486 50510
refl 428
law 50512
subst 50483 427 50277 50511 50513
subst 50276 50445 50279 50481 50514
subst 50276 50279 50272 50444 50515
subst 50275 428 50272 50516 50513
+ 50271 51
+ 27769 12417
+ 50285 50519
+ 50520 51
= 50521 1
+ 51 50270
+ 50269 50523
+ 50285 236
+ 51 50294
= 50525 50526
* 17 49167
+ 50528 8
+ 50528 1
+ 5 50530
= 50529 50531
all 50532
spec 34 50269 5693
spec 50533 51 50534
spec 50527 50270 50535
+ 50270 51
+ 50269 50537
+ 50519 51
+ 50285 50539
= 50540 50294
= 50539 1
+ 15839 50277
+ 27769 236
= 50544 50310
spec 50302 51 50303
spec 50545 24594 50546
+ 15839 50485
+ 27769 12782
= 50549 27771
refl 50548
law 50551
subst 50550 50485 50277 50486 50552
+ 50519 1
+ 27769 27229
= 50554 50555
+ 40335 5
+ 50557 1
= 50558 50298
all 50559
spec 23 15839 5693
spec 50560 24594 50561
spec 50556 51 50562
subst 50542 50548 50543 50553 50563
subst 50542 50543 50523 50547 50564
refl 50538
law 50566
subst 50541 50537 50523 50565 50567
+ 50520 1
+ 50285 50554
= 50569 50570
+ 50528 5
+ 50572 1
= 50573 50529
all 50574
spec 23 50269 5693
spec 50575 50270 50576
spec 50571 51 50577
subst 50522 50538 50524 50568 50578
subst 50522 50524 50272 50536 50579
s 50271
= 1 50521
+ 50271 0
s 50583
+ 50520 0
s 50585
= 50586 198
add0 50271
law 50588
refl 50584
law 50590
subst 50587 50583 50271 50589 50591
addS 50271 0
law 50593
subst 50522 50584 50581 50592 50594
refl 50518
law 50596
subst 50582 50518 50581 50595 50597
= 50265 198
= 50264 1
* 1 24594
+ 50601 5
+ 1 50602
* 17 50603
* 5 12417
+ 50605 17
+ 5 50606
* 117 50607
= 50608 1
* 17 50602
+ 70 50610
* 117 50606
+ 153 50612
= 50613 1
+ 15839 50610
+ 27769 50612
= 50616 27771
= 50612 1
* 17 50601
+ 50619 69
* 117 50605
+ 50621 368
= 50622 1
+ 50269 69
+ 50285 368
= 50625 50294
refl 50624
law 50627
subst 50626 69 24594 27246 50628
+ 1 368
= 50622 50630
= 50621 1
* 17 24594
* 1 50633
* 5 49762
= 50635 59
= 49762 1
* 24594 17
spec 27235 17 27241
* 69 17
= 49768 9101
refl 50640
law 50642
subst 50641 69 24594 27246 50643
= 1 49768
spec 27253 17 27259
subst 50645 50640 50633 50646 50643
subst 50637 50640 50638 50644 50647
subst 50637 50638 50268 50639 50648
refl 50634
law 50650
subst 50636 50633 50268 50649 50651
* 15839 24594
spec 27777 24594 27779
* 70 24594
* 153 12417
= 50656 49145
refl 50655
law 50658
subst 50657 70 15839 19561 50659
= 1 50656
spec 27238 24594 27788
subst 50661 50655 50619 50662 50659
subst 50632 50655 50653 50660 50663
subst 50632 50653 50634 50654 50664
subst 50632 50634 50269 50652 50665
refl 50620
law 50667
subst 50631 50619 50269 50666 50668
subst 50623 50624 50283 50629 50669
+ 50605 1
* 117 50671
+ 50621 258
= 50672 50673
spec 27276 50601 27277
spec 50674 5 50675
subst 50618 50620 50283 50670 50676
refl 50615
law 50678
subst 50617 50610 50283 50677 50679
+ 1 50612
= 50613 50681
refl 50611
law 50683
subst 50682 70 15839 19561 50684
subst 50614 50615 50289 50680 50685
spec 27301 50602 27802
subst 50609 50611 50289 50686 50687
subst 50609 50289 50271 50305 50688
= 50264 258
= 50263 1
+ 50602 1
+ 50606 5
= 50693 1
+ 50601 13
+ 50605 8
+ 5 50671
= 50696 50697
* 17 12637
+ 50699 8
+ 50699 1
+ 5 50701
= 50700 50702
all 50703
spec 34 50601 5693
spec 50704 1 50705
spec 50698 5 50706
+ 50601 8
+ 50605 18
= 50709 50671
refl 50708
law 50711
subst 50710 8 13 20829 50712
+ 50606 1
+ 50605 25
= 50714 50715
+ 50699 5
+ 50717 1
= 50718 50700
all 50719
spec 23 50601 5693
spec 50720 5 50721
spec 50716 1 50722
subst 50694 50708 50695 50713 50723
subst 50694 50695 50603 50707 50724
= 50263 13
= 50262 1
* 5 50278
* 17 50280
= 50729 1
+ 5 50601
spec 15755 50601 15756
* 5 15839
+ 27286 50733
* 17 27769
+ 27288 50735
= 50736 1
+ 5 50733
+ 17 50735
= 50739 25
= 50735 1
* 64 17
spec 41001 17 41002
* 59 17
* 69 117
= 50745 9101
refl 50744
law 50747
subst 50746 59 64 41037 50748
= 1 50745
spec 84 17 41042
subst 50750 50744 50733 50751 50748
subst 50741 50744 50742 50749 50752
subst 50741 50742 50601 50743 50753
refl 50738
law 50755
subst 50740 50733 50601 50754 50756
+ 1 50735
= 50736 50758
refl 50734
law 50760
subst 50759 27286 5 27292 50761
subst 50737 50738 50731 50757 50762
spec 27298 15839 27304
subst 50730 50734 50731 50763 50764
subst 50730 50731 50602 50732 50765
= 50262 70
refl 423
law 50768
subst 50767 422 50278 50478 50769
subst 50727 50728 50602 50766 50770
refl 424
law 50772
subst 50726 423 50602 50771 50773
subst 50691 50692 50603 50725 50774
refl 425
law 50776
subst 50690 424 50603 50775 50777
subst 50600 50604 50271 50689 50778
refl 426
law 50780
subst 50599 425 50271 50779 50781
subst 50266 50581 50518 50598 50782
subst 50266 50518 50272 50580 50783
subst 50266 50272 428 50517 50784
gen 50785
gen 50786
gen 50787
mp 432 50260 50788
intro 50789
* 14522 5
* 43665 1
s 50792
= 50791 50793
imp 50794 89
all 50795
imp 50796 89
imp 50797 89
all 50798
imp 50799 89
= 58 384
imp 50801 89
all 50802
spec 46852 198 5693
spec 240 1 5693
mp 240 50804 50805
spec 19100 117 19106
+ 198 5
= 50808 17
spec 441 5 5693
+ 6 17
= 50811 1
+ 51 13
+ 173 5
= 1 50814
= 50814 1
+ 11767 5
= 50817 1
+ 51 18
= 50819 236
refl 8966
law 50821
subst 50820 8 13 20829 50822
spec 15722 1 15723
subst 50818 8966 50813 50823 50824
= 50814 13
refl 7
law 50827
subst 50826 6 8964 15772 50828
subst 50816 8965 50813 50825 50829
subst 50815 7 50813 50830 50828
+ 236 5
spec 8967 5 10648
= 50811 42
refl 50808
law 50835
subst 50834 198 236 10711 50836
subst 50812 50832 50813 50833 50837
subst 50812 50813 7 50831 50838
subst 50812 7 17 5693 50839
mp 50809 50810 50840
intro 50841
mp 443 50807 50842
mp 2010 50843 5693
mp 3000 50806 50844
* 14604 5
s 50183
= 50846 50847
imp 50848 89
all 50849
imp 50850 89
imp 50851 89
all 50852
imp 50853 89
* 14522 1
* 14521 14521
* 14521 50856
s 50857
= 50855 50858
imp 50859 89
all 50860
= 236 14521
imp 50862 89
all 50863
imp 50864 89
spec 366 400 5693
spec 39060 384 39061
mp 17358 50867 25993
mp 17585 50868 5693
mp 50865 50866 50869
* 14659 5
s 50168
= 50871 50872
imp 50873 89
all 50874
imp 50875 89
imp 50876 89
all 50877
imp 50878 89
* 581 14603
* 21729 50880
+ 50881 5
* 14604 50882
= 50883 50847
imp 50884 89
all 50885
imp 50886 89
* 303 14521
* 3746 50888
+ 50889 1
spec 50877 50890 5693
* 14522 50890
* 43665 50889
s 50893
= 50892 50894
spec 50885 50889 5693
= 50883 1
* 14522 50889
+ 50898 50855
* 14604 50881
+ 50900 50846
= 50901 1
+ 50898 50858
* 14603 14603
* 14603 50904
s 50905
+ 50900 50906
= 50907 1
* 533 50889
s 50909
+ 50898 50910
* 32160 50881
s 50912
+ 50900 50913
= 50914 1
+ 14522 533
* 50916 50889
s 50917
+ 14604 32160
* 50919 50881
s 50920
* 1 50881
s 50922
= 50921 50923
= 1 43717
= 43717 1
+ 303 173
* 50927 532
s 50928
+ 581 303
* 50930 539
s 50931
= 50932 1
+ 14521 533
s 50934
= 1 50919
+ 14604 1
+ 14603 1
s 50938
= 50937 50939
spec 11 14521 5693
spec 50940 533 50941
refl 50916
law 50943
subst 50936 50916 50935 50942 50944
= 50932 198
* 50930 1
+ 591 308
= 50947 50948
+ 583 5
* 50950 1
+ 39187 59
= 50951 50952
all 50953
spec 80 303 5693
spec 50954 173 50955
spec 50949 532 50956
refl 50929
law 50958
subst 50946 50928 50934 50957 50959
subst 50933 50935 50916 50945 50960
s 18609
= 43717 50962
s 1696
= 1 50930
addS 303 17
law 50966
refl 50927
law 50968
subst 50965 50927 50964 50967 50969
= 583 198
+ 581 117
= 1 50972
refl 1696
law 50974
subst 50973 1696 132 5693 50975
refl 581
law 50977
subst 50971 132 1696 50976 50978
subst 48744 50964 50927 50970 50979
refl 43665
law 50981
subst 50963 581 50927 50980 50982
subst 50926 50929 50916 50961 50983
subst 50925 43665 50916 50984 50982
refl 50918
law 50986
subst 50924 50916 43665 50985 50987
+ 50898 50909
s 50989
+ 50900 50912
s 50991
= 50992 198
= 1 50920
* 50919 1
* 14604 1
* 32160 1
+ 50996 50997
= 50995 50998
+ 14659 5
* 51000 1
* 14659 1
+ 51002 59
= 51001 51003
all 51004
spec 80 14522 5693
spec 51005 533 51006
spec 50999 50889 51007
refl 50917
law 51009
subst 50994 50917 50989 51008 51010
refl 50990
law 51012
subst 50993 50989 50917 51011 51013
addS 50898 50909
law 51015
subst 50915 50990 50918 51014 51016
subst 50915 50918 50894 50988 51017
+ 50900 198
= 50907 51019
= 1 50912
= 50912 1
* 173 3746
* 532 50888
* 51023 51024
* 539 50880
* 1 51026
= 51027 50905
* 303 21729
= 1 51029
= 51029 1
* 303 758
* 581 9641
= 51033 591
refl 51032
law 51035
subst 51034 758 532 5693 51036
+ 50605 27769
+ 24594 51038
+ 5 51039
= 1 51033
= 51033 1
+ 5 24594
* 11769 51043
* 5914 12418
= 51045 1
+ 51043 51038
+ 12418 1
+ 17 27229
= 51048 51049
spec 15794 24594 15795
spec 51050 51038 51051
* 51 51043
* 117 51043
+ 51053 51054
* 51 12418
* 132 12418
+ 51056 51057
= 51058 1
+ 51043 51054
+ 12418 51057
= 51061 51048
= 51057 1
+ 27769 50605
+ 1 40335
= 50299 51065
spec 15 27769 5693
spec 51066 50605 51067
* 117 24594
+ 153 51069
* 132 12417
+ 151 51071
= 51072 1
+ 27769 51069
+ 40335 51071
= 51075 50299
= 51071 1
* 5 368
* 17 4524
= 51079 70
refl 51078
law 51081
subst 51080 368 12417 12446 51082
* 27769 17
* 40335 1
* 17 4460
= 51085 51086
spec 27239 117 27240
spec 51087 17 51088
* 153 17
* 151 117
= 51091 9101
refl 51090
law 51093
subst 51092 153 27769 28834 51094
= 1 51091
* 151 1
* 132 70
= 51097 51098
spec 40784 5 40785
spec 51099 17 51100
subst 51096 51090 51069 51101 51094
subst 51077 51090 51084 51095 51102
subst 51077 51084 51078 51089 51103
subst 51077 51078 50605 51083 51104
refl 51074
law 51106
subst 51076 51069 50605 51105 51107
+ 1 51071
= 51072 51109
refl 51070
law 51111
subst 51110 153 27769 28834 51112
subst 51073 51074 51064 51108 51113
* 132 25
+ 151 4460
= 51115 51116
spec 12899 5 12900
spec 51117 24594 51118
subst 51063 51070 51064 51114 51119
subst 51063 51064 51038 51068 51120
refl 51060
law 51122
subst 51062 51054 51038 51121 51123
+ 1 51057
= 51058 51125
= 51056 1
+ 739 27320
+ 6245 27323
= 51129 1
+ 5 27320
+ 17 27323
= 51132 25
refl 51131
law 51134
subst 51133 27320 24594 27373 51135
+ 1 27323
= 51129 51137
refl 51128
law 51139
subst 51138 739 5 15731 51140
subst 51130 51131 51043 51136 51141
spec 49863 24594 49864
subst 51127 51128 51043 51142 51143
refl 51055
law 51145
subst 51126 51053 51043 51144 51146
subst 51059 51060 51047 51124 51147
spec 12458 51043 12459
subst 51046 51055 51047 51148 51149
subst 51046 51047 51040 51052 51150
* 11769 758
* 5914 9641
= 51153 12456
= 9641 1
* 11767 5
= 12428 1
+ 739 69
= 12437 1
+ 5 69
= 12440 25
refl 51160
law 51162
subst 51161 69 24594 27246 51163
= 12437 50630
refl 51158
law 51166
subst 51165 739 5 15731 51167
subst 51159 51160 51043 51164 51168
= 12710 12713
spec 9016 17 9017
spec 51170 5 51171
subst 51157 51158 51043 51169 51172
= 9641 15839
refl 758
law 51175
subst 51174 173 11767 11849 51176
subst 51155 51156 51043 51173 51177
refl 51152
law 51179
subst 51154 758 51043 51178 51180
* 1 9641
= 51033 51182
subst 51183 303 11769 12532 51036
subst 51042 51152 51044 51181 51184
subst 51042 51044 51040 51151 51185
subst 51041 51032 51040 51186 51036
* 11767 28823
+ 17 40335
* 11769 51189
= 51190 1
+ 24594 50605
+ 28823 51192
+ 12417 50699
+ 51189 51194
= 51195 1
+ 27769 51192
+ 5 51197
+ 40335 51194
+ 17 51199
= 51200 25
= 51199 1
+ 24594 51064
+ 40335 50699
+ 12417 51204
= 51205 27229
refl 51203
law 51207
subst 51206 51064 51038 51068 51208
+ 40335 27229
+ 12417 50299
= 51210 51211
+ 40295 8
+ 40295 1
+ 5 51214
= 51213 51215
all 51216
spec 34 27769 5693
spec 51217 24594 51218
spec 51212 50605 51219
subst 51202 51203 51039 51209 51220
refl 51198
law 51222
subst 51201 51197 51039 51221 51223
+ 51189 1
+ 17 50299
= 51225 51226
spec 15794 27769 15795
spec 51227 51192 51228
subst 51196 51198 51040 51224 51229
* 51 28823
* 17 28823
+ 51231 51232
* 51 51189
* 117 51189
+ 51234 51235
= 51236 1
+ 28823 51232
+ 51189 51235
= 51239 51225
= 51235 1
+ 69 50735
* 117 40335
+ 368 51243
= 51244 1
+ 24594 50735
+ 12417 51243
= 51247 27229
= 51243 1
* 24594 117
spec 27235 117 27241
* 368 132
= 51252 12443
refl 50745
law 51254
subst 51253 69 24594 27246 51255
= 1 51252
spec 27253 117 27259
subst 51257 50745 50735 51258 51255
subst 51249 50745 51250 51256 51259
subst 51249 51250 50605 51251 51260
refl 51246
law 51262
subst 51248 50735 50605 51261 51263
+ 1 51243
= 51244 51265
refl 51242
law 51267
subst 51266 69 24594 27246 51268
subst 51245 51246 51192 51264 51269
spec 27275 27769 27278
subst 51241 51242 51192 51270 51271
refl 51238
law 51273
subst 51240 51232 51192 51272 51274
+ 1 51235
= 51236 51276
= 51234 1
+ 739 50416
* 51 40335
+ 6245 51280
= 51281 1
+ 5 50416
+ 17 51280
= 51284 25
spec 56 27769 5693
refl 51283
law 51287
subst 51285 50416 27769 51286 51288
+ 1 51280
= 51281 51290
refl 51279
law 51292
subst 51291 739 5 15731 51293
subst 51282 51283 28823 51289 51294
spec 49863 27769 49864
subst 51278 51279 28823 51295 51296
refl 51233
law 51298
subst 51277 51231 28823 51297 51299
subst 51237 51238 51193 51275 51300
spec 51170 28823 51171
subst 51191 51233 51193 51301 51302
subst 51191 51193 51040 51230 51303
* 11767 3746
* 11769 21729
= 51306 12710
refl 51305
law 51308
subst 51307 3746 28823 28850 51309
* 1 21729
= 51029 51311
refl 51023
law 51313
subst 51312 173 11767 11849 51314
subst 51031 51305 51188 51310 51315
subst 51031 51188 51040 51304 51316
subst 51031 51040 51032 51187 51317
subst 51031 51032 14521 51037 51318
subst 51030 51023 14521 51319 51314
* 14603 1
= 51321 50905
= 1 51026
= 51026 1
* 532 303
* 51325 14521
* 539 581
* 51327 14603
* 1 14603
= 51328 51329
spec 27334 303 27335
refl 51326
law 51332
subst 51330 51325 14521 51331 51333
= 1 51328
* 51327 1
* 539 591
= 51336 51337
spec 27360 303 27361
spec 51338 14521 51339
subst 51335 51326 51024 51340 51333
subst 51324 51326 50856 51334 51341
refl 51024
law 51343
subst 51323 51024 50856 51342 51344
refl 50857
law 51346
subst 51322 50856 51024 51345 51347
subst 51028 14521 51023 51320 51348
* 21729 1
* 32160 51350
* 51029 16406
= 51351 51352
* 44220 59
* 588 17662
= 51354 51355
all 51356
* 14331 59
* 1037 70
= 51358 51359
all 51360
all 51361
spec 374 173 5693
spec 51362 532 51363
spec 51357 3746 51364
spec 51353 50888 51365
subst 51022 51025 50857 51349 51366
refl 50909
law 51368
subst 51021 50909 50857 51367 51369
refl 50903
law 51371
subst 51020 50857 50909 51370 51372
subst 50908 50911 50894 51018 51373
+ 50900 1
= 50901 51375
refl 50899
law 51377
subst 51376 50855 50858 5693 51378
subst 50902 50903 50894 51374 51379
+ 50881 1
* 14604 51381
+ 50900 50996
= 51382 51383
* 14659 8
+ 50871 51002
= 51385 51386
all 51387
spec 74 14522 5693
spec 51388 50889 51389
spec 51384 1 51390
subst 50897 50899 50894 51380 51391
mp 50895 50896 51392
intro 51393
mp 50887 50891 51394
intro 51395
mp 50879 5693 51396
intro 51397
gen 51398
mp 50861 50870 51399
intro 51400
dne 51401
mp 50854 5693 51402
intro 51403
gen 51404
mp 50803 50845 51405
intro 51406
dne 51407
mp 50800 5693 51408
intro 51409
gen 51410
mp 398 5693 51411
intro 51412
dne 51413
intro 51414
intro 51415
intro 51416
intro 51417
gen 51418
gen 51419
gen 51420
gen 51421
mp 421 50790 51422
intro 51423
* 4524 69
= 51425 1
* 117 83
* 117 69
* 132 51428
= 51429 1
* 117 41000
* 151 153
= 1 51432
spec 51099 70 51100
refl 370
law 51435
subst 51433 370 51431 51434 51436
= 51429 4460
= 51428 1
* 17 153
= 1 51440
= 51440 1
= 51440 70
refl 41000
law 51444
subst 51443 70 15839 19561 51445
subst 51442 50733 50601 50754 51446
subst 51441 41000 50601 51447 51445
* 17 64
= 51069 1
* 1 69
= 51078 59
refl 51451
law 51453
subst 51452 69 24594 27246 51454
* 15839 5
spec 27777 5 27779
* 70 5
= 51090 15839
refl 51458
law 51460
subst 51459 70 15839 19561 51461
= 1 51090
spec 27238 5 27788
subst 51463 51458 51449 51464 51461
subst 51450 51458 51456 51462 51465
subst 51450 51456 51451 51457 51466
subst 51450 51451 50601 51455 51467
= 51428 258
refl 83
law 51470
subst 51469 59 64 41037 51471
subst 51439 51449 50601 51468 51472
subst 51439 50601 41000 51448 51473
refl 51427
law 51475
subst 51438 83 41000 51474 51476
subst 51430 51431 370 51437 51477
spec 49777 59 49778
subst 51426 51427 370 51478 51479
gen 51480
gen 51481
gen 51482
gen 51483
mp 375 51424 51484
intro 51485
* 17 50267
s 51487
= 1644 51488
imp 51489 89
all 51490
imp 51491 89
s 59
* 6 51493
= 51494 361
spec 51490 51493 5693
s 64
* 198 51497
* 1 1
* 1 51499
s 51500
= 51498 51501
* 6 5
s 51503
* 32039 51504
= 51505 1
+ 51499 51500
+ 51499 51507
+ 51499 51508
+ 1 51509
+ 1 51510
+ 1 51511
+ 51 51512
+ 51 51513
* 198 198
* 198 51515
s 51516
* 6 6
* 6 51518
s 51519
= 1 51520
= 51520 1
+ 51513 51
+ 359 360
+ 359 51524
+ 359 51525
+ 5 51526
+ 5 51527
+ 5 51528
+ 51 51529
+ 51530 51
= 51531 1
+ 51512 51
+ 51 51533
+ 51529 51
+ 51 51535
= 51536 236
= 51535 1
+ 51 51511
+ 1 51539
spec 9126 51511 9128
+ 51511 51
+ 1 51542
+ 51528 51
+ 5 51544
= 51545 8
= 51544 1
+ 51 51510
+ 1 51548
spec 9126 51510 9128
+ 51510 51
+ 1 51551
+ 51527 51
+ 5 51553
= 51554 8
= 51553 1
+ 51 51509
+ 1 51557
spec 9126 51509 9128
+ 51509 51
+ 1 51560
+ 51526 51
+ 5 51562
= 51563 8
= 51562 1
+ 51 51508
+ 51499 51566
+ 359 236
+ 359 1
+ 51 51569
= 51568 51570
+ 50267 8
+ 50267 1
+ 5 51573
= 51572 51574
all 51575
spec 34 51499 5693
spec 51576 51 51577
spec 51571 51508 51578
+ 51508 51
+ 51499 51580
+ 51525 51
+ 359 51582
= 51583 51569
= 51582 1
+ 51 51507
+ 51499 51586
spec 51571 51507 51578
+ 51507 51
+ 51499 51589
+ 51524 51
+ 359 51591
= 51592 51569
= 51591 1
+ 51 51500
+ 51499 51595
spec 51571 51500 51578
+ 51500 51
+ 51499 51598
+ 360 51
+ 359 51600
= 51601 51569
+ 360 1
+ 1 360
= 51603 51604
spec 15 51500 5693
spec 51605 51 51606
refl 51599
law 51608
subst 51602 51598 51595 51607 51609
+ 51524 1
+ 359 51603
= 51611 51612
+ 50267 5
+ 51614 1
= 51615 51572
all 51616
spec 23 51499 5693
spec 51617 51500 51618
spec 51613 51 51619
subst 51594 51599 51596 51610 51620
subst 51594 51596 51586 51597 51621
refl 51590
law 51623
subst 51593 51589 51586 51622 51624
+ 51525 1
+ 359 51611
= 51626 51627
spec 51617 51507 51618
spec 51628 51 51629
subst 51585 51590 51587 51625 51630
subst 51585 51587 51566 51588 51631
refl 51581
law 51633
subst 51584 51580 51566 51632 51634
+ 51526 1
+ 359 51626
= 51636 51637
spec 51617 51508 51618
spec 51638 51 51639
subst 51565 51581 51567 51635 51640
subst 51565 51567 51557 51579 51641
refl 51561
law 51643
subst 51564 51560 51557 51642 51644
+ 51527 1
+ 5 51636
= 51646 51647
spec 22 51509 9173
spec 51648 51 51649
subst 51556 51561 51558 51645 51650
subst 51556 51558 51548 51559 51651
refl 51552
law 51653
subst 51555 51551 51548 51652 51654
+ 51528 1
+ 5 51646
= 51656 51657
spec 22 51510 9173
spec 51658 51 51659
subst 51547 51552 51549 51655 51660
subst 51547 51549 51539 51550 51661
refl 51543
law 51663
subst 51546 51542 51539 51662 51664
+ 51529 1
+ 5 51656
= 51666 51667
spec 22 51511 9173
spec 51668 51 51669
subst 51538 51543 51540 51665 51670
subst 51538 51540 51513 51541 51671
refl 51534
law 51673
subst 51537 51533 51513 51672 51674
+ 51530 1
+ 51 51666
= 51676 51677
spec 8968 51512 8969
spec 51678 51 51679
subst 51532 51534 51514 51675 51680
s 51513
= 1 51531
+ 51513 0
s 51684
+ 51530 0
s 51686
= 51687 198
add0 51513
law 51689
refl 51685
law 51691
subst 51688 51684 51513 51690 51692
addS 51513 0
law 51694
subst 51532 51685 51682 51693 51695
refl 51523
law 51697
subst 51683 51523 51682 51696 51698
= 51520 198
= 51519 1
+ 1 51499
+ 1 51702
+ 51 51703
* 236 51704
+ 5 359
+ 5 51706
+ 51 51707
* 8964 51708
= 51709 1
+ 1 51508
+ 51704 51711
+ 5 51525
+ 51708 51713
= 51714 1
+ 51703 51711
+ 51 51716
+ 51707 51713
+ 51 51718
= 51719 236
= 51718 1
+ 51702 51711
+ 1 51722
+ 51706 51713
+ 5 51724
= 51725 8
= 51724 1
+ 51499 51711
+ 1 51728
+ 359 51713
+ 5 51730
= 51731 8
+ 359 8
+ 5 51569
= 51733 51734
spec 51576 1 51577
spec 51735 51508 51736
refl 51729
law 51738
subst 51732 51728 51510 51737 51739
+ 51706 1
= 51741 51734
spec 22 51499 9173
spec 51742 51711 51743
subst 51727 51729 51511 51740 51744
refl 51723
law 51746
subst 51726 51722 51511 51745 51747
+ 51707 1
+ 5 51741
= 51749 51750
spec 22 51702 9173
spec 51751 51711 51752
subst 51721 51723 51512 51748 51753
refl 51717
law 51755
subst 51720 51716 51512 51754 51756
+ 51708 1
+ 51 51749
= 51758 51759
spec 8968 51703 8969
spec 51760 51711 51761
subst 51715 51717 51513 51757 51762
* 51 51704
* 1 51704
+ 51764 51765
* 51 51708
* 5 51708
+ 51767 51768
= 51769 1
+ 51704 51765
+ 51708 51768
= 51772 51758
= 51768 1
* 1 51703
+ 52 51775
* 5 51707
+ 27286 51777
= 51778 1
+ 1 51775
+ 5 51777
= 51781 8
= 51777 1
* 1 51702
+ 51499 51784
* 5 51706
+ 359 51786
= 51787 51569
* 5 8
+ 359 59
= 51789 51790
spec 73 1 27718
spec 51791 51499 51792
refl 51785
law 51794
subst 51788 51784 51507 51793 51795
spec 51791 51702 51792
subst 51783 51785 51508 51796 51797
refl 51780
law 51799
subst 51782 51775 51508 51798 51800
+ 1 51777
= 51778 51802
refl 51776
law 51804
subst 51803 52 1 27711 51805
subst 51779 51780 51711 51801 51806
spec 27717 51703 27719
subst 51774 51776 51711 51807 51808
refl 51771
law 51810
subst 51773 51765 51711 51809 51811
+ 1 51768
= 51769 51813
= 51767 1
* 51 51703
+ 10566 51816
* 51 51707
+ 10566 51818
= 51819 1
+ 51 51816
+ 51 51818
= 51822 236
= 51818 1
* 51 51702
+ 55 51825
* 51 51706
+ 739 51827
= 51828 1
+ 1 51825
+ 5 51827
= 51831 8
= 51827 1
* 51 51499
+ 55 51834
* 51 359
+ 739 51836
= 51837 1
+ 1 51834
+ 5 51836
= 51840 8
spec 56 51499 5693
refl 51839
law 51843
subst 51841 51834 51499 51842 51844
+ 1 51836
= 51837 51846
refl 51835
law 51848
subst 51847 55 1 9005 51849
subst 51838 51839 51702 51845 51850
spec 9254 51499 9257
subst 51833 51835 51702 51851 51852
refl 51830
law 51854
subst 51832 51825 51702 51853 51855
+ 1 51827
= 51828 51857
refl 51826
law 51859
subst 51858 55 1 9005 51860
subst 51829 51830 51703 51856 51861
spec 9254 51702 9257
subst 51824 51826 51703 51862 51863
refl 51821
law 51865
subst 51823 51816 51703 51864 51866
+ 1 51818
= 51819 51868
refl 51817
law 51870
subst 51869 10566 51 10571 51871
subst 51820 51821 51704 51867 51872
spec 10674 51703 10675
subst 51815 51817 51704 51873 51874
refl 51766
law 51876
subst 51814 51764 51704 51875 51877
subst 51770 51771 51712 51812 51878
spec 9015 51704 24601
subst 51710 51766 51712 51879 51880
subst 51710 51712 51513 51763 51881
* 236 51515
* 8964 51518
= 51884 9013
= 51518 1
* 236 236
* 8964 8964
= 51888 1
+ 236 51702
spec 8967 51702 10648
* 1 236
+ 10651 51892
* 5 8964
+ 10653 51894
= 51895 1
+ 236 51892
+ 8964 51894
= 51898 8965
= 51894 1
+ 52 51499
+ 27286 359
+ 1 359
= 51902 51903
refl 51901
law 51905
subst 51904 52 1 27711 51906
spec 27717 1 27719
subst 51900 51901 51702 51907 51908
refl 51897
law 51910
subst 51899 51892 51702 51909 51911
+ 1 51894
= 51895 51913
refl 51893
law 51915
subst 51914 10651 236 10677 51916
subst 51896 51897 51890 51912 51917
spec 9015 236 24601
subst 51889 51893 51890 51918 51919
subst 51889 51890 51704 51891 51920
* 236 198
* 8964 6
= 51923 9013
refl 51922
law 51925
subst 51924 198 236 10711 51926
= 51518 10715
refl 51515
law 51929
subst 51928 198 236 10711 51930
subst 51886 51922 51887 51927 51931
subst 51886 51887 51704 51921 51932
refl 51883
law 51934
subst 51885 51515 51704 51933 51935
* 1 51518
= 51519 51937
refl 51516
law 51939
subst 51938 198 236 10711 51940
subst 51701 51883 51705 51936 51941
subst 51701 51705 51513 51882 51942
refl 51517
law 51944
subst 51700 51516 51513 51943 51945
subst 51522 51682 51523 51699 51946
subst 51522 51523 51514 51681 51947
subst 51521 51517 51514 51948 51945
+ 51 51702
* 45119 51950
+ 51 8964
+ 51 51706
* 51952 51953
= 51954 1
+ 1 51711
+ 51 51956
+ 51950 51957
+ 5 51713
+ 51 51959
+ 51953 51960
= 51961 1
+ 51702 51957
+ 51 51963
+ 51706 51960
+ 51 51965
= 51966 236
= 51965 1
+ 51499 51957
+ 1 51969
+ 359 51960
+ 5 51971
= 51972 8
= 51971 1
+ 51499 51956
+ 51 51975
+ 359 51959
+ 51 51977
= 51978 236
= 51977 1
spec 51735 51711 51736
subst 51980 51729 51511 51740 51981
refl 51976
law 51983
subst 51979 51975 51511 51982 51984
spec 51571 51956 51578
subst 51974 51976 51539 51985 51986
refl 51970
law 51988
subst 51973 51969 51539 51987 51989
spec 51742 51957 51743
subst 51968 51970 51540 51990 51991
subst 51968 51540 51513 51541 51992
refl 51964
law 51994
subst 51967 51963 51513 51993 51995
+ 51953 1
+ 51 51741
= 51997 51998
spec 8968 51702 8969
spec 51999 51957 52000
subst 51962 51964 51514 51996 52001
* 51 51950
* 236 51950
+ 52003 52004
* 51 51953
* 8964 51953
+ 52006 52007
= 52008 1
+ 51950 52004
+ 51953 52007
= 52011 51997
= 52007 1
+ 1 51507
+ 51950 52014
+ 5 51524
+ 51953 52016
= 52017 1
+ 51702 52014
+ 51 52019
+ 51706 52016
+ 51 52021
= 52022 236
= 52021 1
+ 51499 52014
+ 1 52025
+ 359 52016
+ 5 52027
= 52028 8
spec 51735 51507 51736
refl 52026
law 52031
subst 52029 52025 51711 52030 52032
spec 51742 52014 51743
subst 52024 52026 51956 52033 52034
refl 52020
law 52036
subst 52023 52019 51956 52035 52037
spec 51999 52014 52000
subst 52018 52020 51957 52038 52039
* 1 51950
+ 52003 52041
* 5 51953
+ 52006 52043
= 52044 1
+ 51950 52041
+ 51953 52043
= 52047 51997
= 52043 1
+ 52 51784
+ 27286 51786
= 52051 1
+ 1 51784
+ 5 51786
= 52054 8
refl 52053
law 52056
subst 52055 51784 51507 51793 52057
+ 1 51786
= 52051 52059
refl 52050
law 52061
subst 52060 52 1 27711 52062
subst 52052 52053 52014 52058 52063
spec 27717 51702 27719
subst 52049 52050 52014 52064 52065
refl 52046
law 52067
subst 52048 52041 52014 52066 52068
+ 1 52043
= 52044 52070
= 52006 1
+ 10566 51825
+ 10566 51827
= 52074 1
+ 51 51825
+ 51 51827
= 52077 236
refl 52076
law 52079
subst 52078 51825 51702 51853 52080
= 52074 51857
refl 52073
law 52083
subst 52082 10566 51 10571 52084
subst 52075 52076 51950 52081 52085
spec 10674 51702 10675
subst 52072 52073 51950 52086 52087
refl 52042
law 52089
subst 52071 52003 51950 52088 52090
subst 52045 52046 52015 52069 52091
spec 9015 51950 24601
subst 52013 52042 52015 52092 52093
subst 52013 52015 51957 52040 52094
refl 52010
law 52096
subst 52012 52004 51957 52095 52097
+ 1 52007
= 52008 52099
refl 52005
law 52101
subst 52100 52003 51950 52088 52102
subst 52009 52010 51958 52098 52103
* 51952 1
+ 55 9013
= 52105 52106
spec 9016 236 9017
spec 52107 51950 52108
subst 51955 52005 51958 52104 52109
subst 51955 51958 51514 52002 52110
* 198 1
s 52112
* 45119 52113
* 51952 51504
= 52115 52105
= 51504 1
+ 51702 51
+ 51706 51
= 52119 1
+ 51 51499
+ 1 52121
spec 9126 51499 9128
+ 51499 51
+ 1 52124
+ 359 51
+ 5 52126
= 52127 8
= 51569 51903
spec 15 51499 5693
spec 52129 51 52130
refl 52125
law 52132
subst 52128 52124 52121 52131 52133
spec 51742 51 51743
subst 52120 52125 52122 52134 52135
subst 52120 52122 51950 52123 52136
s 51702
= 1 52119
+ 51702 0
s 52140
+ 51706 0
s 52142
= 52143 198
add0 51702
law 52145
refl 52141
law 52147
subst 52144 52140 51702 52146 52148
addS 51702 0
law 52150
subst 52120 52141 52138 52149 52151
refl 52118
law 52153
subst 52139 52118 52138 52152 52154
= 51504 198
= 51503 1
* 236 1
* 8964 5
= 52159 1
+ 55 51499
+ 739 359
= 52162 51903
refl 52161
law 52164
subst 52163 55 1 9005 52165
spec 9015 1 24601
subst 52160 52161 51702 52166 52167
= 51503 64
refl 52112
law 52170
subst 52169 198 236 10711 52171
subst 52157 52158 51702 52168 52172
refl 52113
law 52174
subst 52156 52112 51702 52173 52175
subst 52117 52138 52118 52155 52176
subst 52117 52118 51950 52137 52177
refl 52114
law 52179
subst 52116 52113 51950 52178 52180
* 1 51504
= 51505 52182
s 198
= 32039 1
+ 236 51
+ 8964 51
= 52187 1
+ 51 9178
+ 51 4941
= 52190 236
refl 52189
law 52192
subst 52191 9178 236 9995 52193
spec 8967 51 10648
subst 52188 52189 45119 52194 52195
s 236
= 1 52187
+ 236 0
s 52199
+ 8964 0
s 52201
= 52202 198
add0 236
law 52204
refl 52200
law 52206
subst 52203 52199 236 52205 52207
addS 236 0
law 52209
subst 52188 52200 52197 52208 52210
refl 52186
law 52212
subst 52198 52186 52197 52211 52213
= 32039 198
refl 52184
law 52216
subst 52215 198 236 10711 52217
subst 52185 52197 52186 52214 52218
subst 52185 52186 45119 52196 52219
* 52184 52113
refl 52221
law 52222
subst 52183 52184 45119 52220 52223
subst 51506 52114 51951 52181 52224
subst 51506 51951 51514 52111 52225
subst 51506 51514 51517 51949 52226
subst 51502 198 5 20572 52227
mp 51495 51496 52228
intro 52229
mp 51492 5693 52230
intro 52231
gen 52232
mp 201 20565 52233
intro 52234
dne 52235
intro 52236
gen 52237
mp 367 51486 52238
intro 52239
mp 197 37098 19865
intro 52241
gen 52242
mp 358 52240 52243
intro 52244
imp 336 89
all 52246
= 47340 17
imp 52248 89
all 52249
imp 52250 89
imp 52251 89
imp 636 52252
imp 52253 89
imp 52254 89
all 52255
imp 52256 89
spec 320 24612 5693
spec 52257 17 52258
imp 644 89
all 52260
imp 52261 89
spec 52260 1 5693
imp 47347 644
* 401 1
+ 52265 5
= 52266 532
imp 52267 89
all 52268
imp 52269 89
imp 52270 89
imp 31495 52271
imp 52272 89
imp 52273 31504
all 52274
= 329 539
imp 52276 89
all 52277
imp 52278 89
imp 52279 89
imp 327 52280
imp 52281 89
= 539 338
imp 52283 89
all 52284
imp 52285 89
imp 52286 89
imp 327 52287
imp 52288 89
imp 52282 52289
all 52290
all 52291
spec 349 117 5693
spec 52292 17 52293
spec 52275 5 52294
spec 52264 1 52295
mp 336 52296 5693
mp 345 52263 52297
intro 52298
mp 52262 5693 52299
intro 52300
gen 52301
mp 52247 52259 52302
intro 52303
dne 52304
gen 52305
gen 52306
gen 52307
mp 356 52245 52308
intro 52309
mp 335 5693 47474
intro 52311
dne 52312
mp 327 5693 52313
mp 333 5693 5693
intro 52315
intro 52316
mp 335 5693 52317
intro 52318
dne 52319
spec 484 1 5693
= 1 47487
subst 52322 329 132 5693 47495
subst 8409 329 338 47496 52323
mp 339 52321 52324
intro 52325
mp 486 5693 52326
intro 52327
gen 52328
mp 332 52320 52329
intro 52330
dne 52331
mp 342 52314 52332
intro 52333
intro 52334
gen 52335
gen 52336
gen 52337
gen 52338
mp 350 52310 52339
intro 52340
= 309 173
imp 52342 89
all 52343
imp 52344 89
imp 52345 89
imp 307 52346
imp 52347 89
imp 52348 89
all 52349
imp 52350 89
imp 319 52351
all 52352
= 20577 0
imp 52354 89
all 52355
imp 52356 89
imp 52357 89
imp 20576 52358
imp 52359 89
imp 52360 89
all 52361
imp 52362 89
ind 319
+ 58 0
= 52365 0
imp 52366 89
all 52367
imp 52368 89
imp 52369 89
imp 240 52370
imp 52371 89
spec 52361 0 5693
mp 240 5693 50805
* 198 0
+ 52375 0
= 52376 0
spec 52367 0 5693
* 6 0
+ 52379 0
= 52380 1
mul0 198
law 52382
add0 52375
law 52384
subst 52381 52375 0 52383 52385
mp 52377 52378 52386
intro 52387
mp 52369 52374 52388
intro 52389
mp 52372 52373 52390
intro 52391
mp 52363 52364 52392
+ 591 5
= 52394 303
imp 52395 89
all 52396
imp 52397 89
imp 52398 89
imp 20592 52399
imp 52400 89
imp 52401 89
all 52402
imp 52403 89
mp 313 5693 5693
intro 52405
intro 52406
mp 315 5693 52407
intro 52408
dne 52409
+ 39187 5
= 52411 581
imp 52412 89
all 52413
imp 52414 89
imp 52415 89
imp 20607 52416
imp 52417 89
imp 52418 89
all 52419
imp 52420 89
= 6 303
imp 52422 89
= 37674 581
imp 52424 89
all 52425
imp 52426 89
+ 591 173
= 52428 303
imp 52429 89
all 52430
imp 52431 89
imp 52432 89
imp 52427 52433
imp 52434 89
spec 52419 6 5693
imp 12405 89
imp 52437 37730
imp 15895 52438
spec 215 6 5693
spec 52439 303 52440
mp 46754 52441 5693
mp 52423 52442 5693
mp 52427 5693 52443
+ 308 6
= 52445 173
spec 52430 1 5693
+ 588 173
= 52448 1
s 309
s 47517
= 52451 198
refl 52450
law 52453
subst 52452 309 17 5693 52454
addS 308 5
law 52456
subst 52449 52450 173 52455 52457
mp 52446 52447 52458
intro 52459
mp 52432 52444 52460
intro 52461
mp 52435 52436 52462
intro 52463
mp 52421 5693 52464
intro 52465
+ 591 0
= 52467 303
imp 52468 89
all 52469
imp 52470 89
imp 52471 89
imp 17362 52472
imp 52473 89
spec 52419 0 5693
spec 240 117 5693
mp 17362 5693 52476
* 303 198
+ 52478 0
= 52479 173
spec 52469 198 5693
+ 47905 0
= 52482 1
+ 308 303
= 47750 1
+ 64 1
+ 64 173
= 52486 52487
subst 12404 6 303 5693 13150
subst 23414 303 6 52489 23457
+ 58 6
refl 52491
law 52492
subst 52488 6 303 52490 52493
subst 52485 52445 173 52458 52494
mulS 303 1
law 52496
add0 52478
law 52498
subst 52483 52478 52484 52497 52499
subst 52483 52484 173 52495 52500
mp 52480 52481 52501
intro 52502
mp 52471 52477 52503
intro 52504
mp 52474 52475 52505
intro 52506
mp 52421 5693 52507
intro 52508
mp 52423 52466 52509
intro 52510
dne 52511
mp 52421 5693 52512
intro 52513
gen 52514
mp 312 52410 52515
intro 52516
dne 52517
intro 52518
mp 315 5693 47643
intro 52520
dne 52521
mp 307 52519 52522
mp 52404 5693 52523
intro 52524
gen 52525
mp 318 5693 52526
intro 52527
dne 52528
intro 52529
gen 52530
mp 52353 52393 52531
gen 52532
mp 321 52341 52533
intro 52534
imp 37735 288
imp 249 52536
all 52537
imp 52538 292
imp 52539 89
imp 52540 89
imp 249 52541
imp 52542 89
imp 52543 89
all 52544
imp 52545 89
imp 300 52546
all 52547
imp 4421 288
imp 249 52549
all 52550
imp 52551 205
imp 52552 89
imp 52553 89
imp 249 52554
imp 52555 89
imp 52556 89
all 52557
imp 52558 89
ind 300
= 59 173
imp 52561 89
all 52562
imp 52563 89
imp 4421 52564
imp 249 52565
all 52566
imp 107 89
imp 52567 52568
imp 52569 89
imp 52570 89
imp 240 52571
imp 52572 89
spec 52557 198 5693
= 236 0
imp 52575 89
all 52576
imp 52577 89
spec 186 0 5693
spec 17371 1 17372
spec 17370 0 52580
mp 249 52581 5693
mp 4421 52582 5693
mp 52578 52579 52583
intro 52584
dne 52585
intro 52586
intro 52587
gen 52588
mp 52567 5693 52589
mp 107 52590 31265
intro 52591
mp 52570 52374 52592
intro 52593
mp 52573 52574 52594
intro 52595
mp 52559 52560 52596
= 8 581
imp 52598 89
all 52599
imp 52600 89
imp 52601 288
imp 249 52602
all 52603
imp 655 89
imp 52604 52605
imp 52606 89
imp 52607 89
imp 249 52608
imp 52609 89
imp 52610 89
all 52611
imp 52612 89
* 5 173
= 236 52614
imp 52615 89
all 52616
imp 52617 89
* 17 303
= 59 52619
imp 52620 89
all 52621
imp 52622 89
imp 37735 52623
imp 249 52624
all 52625
= 118 52614
imp 52627 89
all 52628
imp 52629 89
imp 52630 89
imp 52626 52631
imp 52632 89
imp 52633 89
imp 52618 52634
imp 52635 89
spec 52611 10715 5693
spec 256 1 5693
spec 255 6 52638
mp 249 52639 5693
spec 240 5 5693
mp 19885 52640 52641
mp 52618 5693 52642
imp 12404 89
= 70 153
imp 52645 89
all 52646
imp 52647 89
imp 4830 52648
spec 269 1 5693
spec 268 5 52650
spec 52649 173 52651
imp 383 436
imp 249 52653
spec 52654 1 5693
mp 249 52655 5693
spec 271 17 21205
spec 214 173 47989
mp 37735 52658 5693
mp 52644 52659 5693
mp 307 52657 52660
mp 284 52656 52661
mp 288 52652 52662
mp 52623 5693 52663
intro 52664
= 64 52614
spec 52621 5 5693
= 15839 52619
subst 4378 1 173 5693 6521
= 308 11853
spec 66 173 5693
spec 52670 5 52671
subst 52668 173 1 52669 52672
mp 52666 52667 52673
intro 52674
mp 52623 5693 52675
intro 52676
mp 52644 52665 52677
intro 52678
dne 52679
intro 52680
intro 52681
gen 52682
mp 52626 5693 52683
= 8 52614
imp 52685 89
all 52686
imp 52687 89
spec 19712 1 19713
spec 19194 10715 52689
mp 126 52690 5693
spec 279 1 5693
spec 278 6 52692
mp 19885 52693 52641
mp 52688 52691 52694
mp 52630 52684 52695
intro 52696
mp 52633 52643 52697
intro 52698
mp 52636 52637 52699
intro 52700
intro 52701
mp 126 5693 5693
intro 52703
intro 52704
mp 293 5693 52705
intro 52706
dne 52707
mp 126 52702 52708
intro 52709
mp 291 5693 5693
intro 52711
intro 52712
mp 293 5693 52713
intro 52714
dne 52715
mp 291 52710 52716
intro 52717
mp 294 5693 5693
intro 52719
intro 52720
mp 296 5693 52721
intro 52722
dne 52723
mp 294 52718 52724
intro 52725
mp 296 5693 46719
intro 52727
dne 52728
mp 249 52726 52729
intro 52730
mp 297 52731 5693
mp 52613 5693 52732
intro 52733
gen 52734
mp 299 5693 52735
intro 52736
dne 52737
intro 52738
gen 52739
mp 52548 52597 52740
gen 52741
mp 302 52535 52742
intro 52743
+ 27288 1
= 52745 69
imp 52746 89
all 52747
imp 52748 89
= 25 27288
imp 52750 89
all 52751
imp 52752 89
= 118 49319
imp 52754 89
all 52755
imp 52756 89
+ 49319 1
= 52758 5
imp 52759 89
all 52760
imp 52761 89
imp 52762 126
imp 52757 52763
spec 19195 27286 19196
spec 52764 59 52765
= 5 27286
spec 47992 27286 47993
= 1 27288
refl 27286
law 52770
subst 52769 27286 5 27292 52771
mp 52767 52768 52772
mp 52753 52766 52773
= 52758 153
imp 52775 89
all 52776
imp 52777 89
imp 249 52778
imp 19249 52779
= 152 4458
imp 52781 89
all 52782
imp 52783 89
imp 113 52784
imp 19253 52785
all 52786
= 19994 153
imp 52788 89
all 52789
imp 52790 89
imp 113 52791
imp 3255 52792
all 52793
all 52794
spec 162 5 5693
spec 52795 5 52796
spec 52787 51 52797
spec 52780 1 52798
mp 38494 52799 46748
mp 249 52800 5693
mp 52749 52774 52801
intro 52802
gen 52803
gen 52804
mp 280 52744 52805
intro 52806
+ 3872 1
= 52808 4941
imp 52809 89
all 52810
imp 52811 89
= 8950 18
imp 52813 89
all 52814
imp 52815 89
imp 52816 19192
all 52817
spec 171 5 5693
spec 52818 1 52819
spec 169 51 52820
= 174 4941
imp 52822 89
all 52823
imp 52824 89
= 52808 173
imp 52826 89
all 52827
imp 52828 89
= 3764 303
imp 52830 89
all 52831
imp 52832 89
= 3764 5
imp 52834 89
all 52835
imp 52836 89
imp 15895 52837
imp 52833 52838
= 28786 17
imp 52840 89
all 52841
imp 52842 89
imp 113 28790
imp 52843 52844
all 52845
spec 130 4941 5693
spec 52846 6 52847
spec 52839 9178 52848
= 4941 6
imp 15759 52837
spec 115 4941 5693
spec 52851 6 52852
subst 12404 6 8964 15772 13150
subst 15759 8964 6 52854 15757
mp 52850 52853 52855
mp 52829 52849 52856
= 7 4941
imp 52858 89
all 52859
imp 52860 89
imp 191 15895
imp 20297 52862
spec 19049 198 19050
spec 52863 9178 52864
mp 178 52865 5693
= 198 9178
imp 10693 191
spec 115 198 5693
spec 52868 9178 52869
mp 52867 52870 25148
mp 52861 52866 52871
mp 52825 52857 52872
mp 52812 52821 52873
intro 52874
gen 52875
gen 52876
mp 273 52807 52877
intro 52878
= 4460 368
imp 52880 89
all 52881
imp 52882 89
* 117 64
= 52884 69
spec 52881 64 5693
* 132 24594
= 52887 1
* 258 5
* 4458 17
= 52890 15839
refl 52889
law 52892
subst 52891 258 17 5693 52893
= 1 52890
spec 40784 1 40785
spec 27256 5 52896
subst 52895 52889 52884 52897 52893
subst 52888 52889 69 52894 52898
mp 52885 52886 52899
intro 52900
mp 52883 5693 52901
intro 52902
gen 52903
mp 261 5693 52904
intro 52905
dne 52906
intro 52907
gen 52908
gen 52909
gen 52910
mp 270 52879 52911
intro 52912
+ 10566 1
= 52914 69
imp 52915 89
all 52916
imp 52917 89
= 236 10566
imp 52919 89
all 52920
imp 52921 89
= 52914 5
imp 52923 89
all 52924
imp 52925 89
imp 52926 249
imp 52922 52927
spec 17371 10566 17372
spec 52928 59 52929
= 51 10566
= 51 1
imp 52932 249
spec 115 51 5693
spec 52933 10566 52934
= 1 10566
refl 10566
law 52937
subst 52936 10566 51 10571 52938
mp 52931 52935 52939
mp 52922 52930 52940
= 52914 153
imp 52942 89
all 52943
imp 52944 89
imp 249 52945
imp 513 52946
= 48182 4458
imp 52948 89
all 52949
imp 52950 89
imp 113 52951
imp 379 52952
all 52953
spec 48197 5 48198
spec 52954 51 52955
spec 52947 1 52956
mp 245 52957 5693
mp 249 52958 5693
mp 52918 52941 52959
intro 52960
intro 52961
gen 52962
gen 52963
mp 257 52913 52964
intro 52965
gen 19891
mp 241 52966 52967
intro 52968
imp 122 89
= 226 225
* 117 198
= 225 52972
imp 52973 37773
imp 2010 52974
= 52972 226
imp 52976 4535
imp 19192 52977
all 52978
spec 231 5 5693
spec 52979 17 52980
spec 52975 1 52981
imp 52605 383
spec 211 17 5693
spec 52983 5 52984
mp 52970 52985 5693
mp 395 52982 52986
* 117 6
= 1 52988
refl 225
law 52990
subst 52989 225 226 5693 52991
mp 52971 52987 52992
subst 4574 5 17 52993 6445
mp 37 5693 52994
intro 52995
= 52972 225
imp 52997 13806
imp 137 52998
* 132 198
= 53000 226
imp 53001 17886
imp 19709 53002
all 53003
spec 231 17 5693
spec 53004 5 53005
spec 52999 1 53006
mp 122 53007 5693
mp 227 53008 5693
mp 37 5693 53009
intro 53010
mp 52970 52996 53011
intro 53012
dne 53013
intro 53014
gen 53015
gen 53016
gen 53017
mp 235 52969 53018
intro 53019
= 10715 0
= 132 133
subst 53022 0 1 19376 34127
subst 6394 118 17 5693 53023
intro 53024
= 52486 0
= 41027 0
imp 53027 196
spec 223 64 5693
spec 53028 1 53029
+ 24594 5
= 53031 1
= 1 52614
mulS 1 5
law 53034
refl 10715
law 53036
subst 53033 10715 52486 53035 53037
subst 53032 10715 0 5693 53038
mp 53026 53030 53039
mp 196 53025 53040
intro 53041
+ 52988 10715
+ 52988 0
= 53043 53044
+ 1 52614
= 53046 8980
= 52614 0
imp 53047 53048
+ 1 52619
= 53050 13
= 52619 5
imp 53051 53052
all 53053
spec 46 10715 5693
spec 53054 0 53055
spec 53049 52988 53056
* 132 173
+ 53058 52614
= 53059 1
* 118 6
* 2538 173
= 53062 1
* 17 6
* 117 173
= 53065 1
+ 53058 0
= 1 53067
add0 52988
law 53069
refl 53044
law 53071
subst 53068 53044 52988 53070 53072
= 1 53058
refl 52988
law 53075
subst 53074 52988 53064 5693 53076
subst 53066 52988 53044 53073 53077
= 53062 3747
refl 53061
law 53080
subst 53079 118 17 5693 53081
subst 53063 53064 53044 53078 53082
+ 27769 117
+ 64 53084
+ 1 53085
= 1 53062
* 6217 8964
* 19018 11767
= 53089 1
+ 1 64
+ 53091 53084
+ 51043 1
+ 5 41027
= 53093 53094
spec 22 64 9173
spec 53095 53084 53096
* 1 8964
* 117 8964
+ 53098 53099
* 5 11767
* 132 11767
+ 53101 53102
= 53103 1
+ 53091 53099
+ 51043 53102
= 53106 53093
= 53102 1
+ 117 27769
spec 12485 27769 12486
+ 49319 153
* 132 51
+ 53112 151
= 53113 1
+ 117 153
+ 132 151
= 53116 133
refl 53115
law 53118
subst 53117 153 27769 28834 53119
= 53113 28838
spec 53 117 5693
refl 53111
law 53123
subst 53121 49319 117 53122 53124
subst 53114 53115 53109 53120 53125
* 132 236
+ 53112 4460
= 53127 53128
spec 12899 51 12900
spec 53129 5 53130
subst 53108 53111 53109 53126 53131
subst 53108 53109 53084 53110 53132
refl 53105
law 53134
subst 53107 53099 53084 53133 53135
+ 1 53102
= 53103 53137
= 53101 1
+ 52 64
+ 27286 24594
= 53141 24596
refl 53140
law 53143
subst 53142 52 1 27711 53144
spec 27717 5 27719
subst 53139 53140 53091 53145 53146
refl 53100
law 53148
subst 53138 53098 53091 53147 53149
subst 53104 53105 53092 53136 53150
* 19018 1
+ 59 4460
= 53152 53153
spec 79 117 48663
spec 53154 8964 53155
subst 53090 53100 53092 53151 53156
subst 53090 53092 53086 53097 53157
* 6217 6
* 19018 173
= 53160 53152
refl 53159
law 53162
subst 53161 6 8964 15772 53163
spec 12485 1 12486
subst 53079 118 6217 53165 53081
subst 53063 53159 53088 53164 53166
subst 53063 53088 53086 53158 53167
subst 53087 53061 53086 53168 53081
+ 53084 53091
+ 40335 132
+ 53171 51043
= 53172 1
+ 64 117
+ 1 53174
+ 27769 53175
+ 24594 132
+ 5 53177
+ 40335 53178
= 53179 1
+ 27769 53174
+ 1 53181
+ 40335 53177
+ 5 53183
= 53184 8
+ 40335 41027
+ 24594 50299
= 53186 53187
spec 51217 64 51218
spec 53188 117 53189
refl 53182
law 53191
subst 53185 53181 53085 53190 53192
spec 51217 1 51218
spec 50301 53174 53194
subst 53180 53182 53086 53193 53195
+ 117 53091
+ 27769 53197
+ 132 51043
+ 40335 53199
= 53200 50299
= 53199 1
+ 117 64
+ 1 53203
+ 132 24594
+ 5 53205
= 53206 8
spec 12485 64 12486
refl 53204
law 53209
subst 53207 53203 53174 53208 53210
spec 8898 64 48963
subst 53202 53204 53175 53211 53212
refl 53198
law 53214
subst 53201 53197 53175 53213 53215
+ 53171 1
+ 40335 133
= 53217 53218
+ 40295 5
+ 53220 1
= 53221 51213
all 53222
spec 23 27769 5693
spec 53223 117 53224
spec 53219 53091 53225
subst 53173 53198 53176 53216 53226
subst 53173 53176 53086 53196 53227
+ 53084 10715
+ 53171 52614
= 53230 53217
= 52614 1
= 52614 59
subst 53233 6 8964 15772 53037
subst 53232 53098 53091 53147 53234
refl 53229
law 53236
subst 53231 10715 53091 53235 53237
= 53059 53046
= 53058 1
= 53058 4460
subst 53241 6 8964 15772 53076
subst 53240 53099 53084 53133 53242
refl 53043
law 53244
subst 53239 52988 53084 53243 53245
subst 53060 53229 53170 53238 53246
subst 53060 53170 53086 53228 53247
subst 53060 53086 53061 53169 53248
subst 53060 53061 53044 53083 53249
mp 53045 53057 53250
mp 53021 53042 53251
mp 13806 5693 53252
intro 53253
gen 53254
mp 121 5693 53255
intro 53256
dne 53257
intro 53258
intro 53259
gen 53260
gen 53261
gen 53262
mp 232 53020 53263
intro 53264
+ 5 198
= 53266 0
= 198 0
imp 53267 53268
imp 222 53269
all 53270
= 8980 0
imp 53272 1162
ind 222
mp 53273 53274 17781
= 9 0
nz 8
law 53277
= 2595 1
+ 17 6
= 1 53280
addS 5 1
law 53282
refl 53266
law 53284
subst 53281 53266 9 53283 53285
subst 53279 53266 0 5693 53286
mp 53276 53278 53287
intro 53288
dne 53289
intro 53290
intro 53291
gen 53292
mp 53271 53275 53293
gen 53294
mp 224 53265 53295
intro 53296
spec 45763 1 45764
mp 113 53298 5693
mp 192 53299 5693
mp 191 43328 53300
mp 209 53301 5693
mp 19128 19129 53302
intro 53303
dne 53304
intro 53305
intro 53306
gen 53307
gen 53308
mp 220 53297 53309
intro 53310
spec 2003 1 5693
= 37831 1
= 1 138
refl 140
law 53315
subst 53314 140 17 5693 53316
subst 4547 17 140 53317 6497
= 37831 133
+ 51 6217
+ 117 198
+ 132 6
= 1 53322
= 53322 1
+ 132 8964
= 53325 1
+ 51 2538
= 53327 236
refl 9041
law 53329
subst 53328 118 6217 53165 53330
spec 22747 1 22748
subst 53326 9041 53320 53331 53332
= 53322 133
refl 53321
law 53335
subst 53334 198 236 10711 53336
subst 53324 9040 53320 53333 53337
subst 53323 53321 53320 53338 53336
+ 5914 5
= 53340 1
spec 12493 1 12494
subst 53341 9041 53320 53331 53342
= 37831 13
refl 685
law 53345
subst 53344 303 11769 12532 53346
subst 53313 11784 53320 53343 53347
subst 53313 53320 53321 53339 53348
subst 53319 198 5 20572 53349
subst 53313 140 17 53318 53350
mp 1968 53312 53351
intro 53352
mp 2005 5693 53353
intro 53354
gen 53355
mp 201 37099 53356
intro 53357
dne 53358
mp 1971 5693 53359
intro 53360
= 117 118
subst 53362 0 1 19376 19382
subst 3465 25 5 5693 53363
mp 37 5693 53364
intro 53365
dne 53366
mp 1971 5693 53367
intro 53368
mp 197 53361 53369
intro 53370
dne 53371
mp 1971 5693 53372
intro 53373
gen 53374
mp 112 5693 53375
intro 53376
dne 53377
intro 53378
intro 53379
gen 53380
gen 53381
mp 216 53311 53382
intro 53383
imp 1584 3574
all 53385
imp 211 53386
all 53387
imp 102 89
imp 53389 4421
all 53390
ind 211
mp 102 5693 19724
intro 53393
dne 53394
intro 53395
gen 53396
mp 53391 53392 53397
spec 180 1 5693
spec 179 17 53399
spec 52983 1 5693
imp 655 20269
spec 180 17 5693
spec 53402 1 53403
mp 126 53404 5693
subst 17366 198 5 20572 53405
mp 1971 5693 53406
intro 53407
mp 292 53401 53408
mp 284 53400 53409
subst 52601 198 5 20572 53410
mp 36954 5693 53411
intro 53412
gen 53413
mp 201 37099 53414
intro 53415
dne 53416
mp 3574 5693 53417
intro 53418
spec 102 6 5693
subst 37735 0 1 19376 53420
mp 3574 5693 53421
intro 53422
mp 197 53419 53423
intro 53424
dne 53425
intro 53426
gen 53427
intro 53428
gen 53429
mp 53388 53398 53430
mp 212 53384 53431
intro 53432
imp 53268 89
= 6 198
imp 53435 89
all 53436
imp 53437 89
imp 53434 53438
imp 203 53439
all 53440
imp 1162 89
= 0 198
imp 53443 89
all 53444
imp 53445 89
imp 53442 53446
ind 203
mp 1162 5693 17780
intro 53449
dne 53450
intro 53451
mp 53447 53448 53452
= 198 198
spec 53436 1 5693
refl 198
law 53456
mp 53454 53455 53457
intro 53458
intro 53459
intro 53460
gen 53461
mp 53441 53453 53462
mp 204 53433 53463
intro 53464
spec 115 1 5693
spec 114 5 53466
mp 4378 53467 18458
mp 209 43329 53468
mp 19128 19129 53469
intro 53470
intro 53471
gen 53472
gen 53473
mp 195 53465 53474
intro 53475
nz 1
law 53477
= 53266 10697
+ 1 6
= 53480 8980
= 6 0
imp 53481 53482
+ 1 173
= 53484 13
= 173 5
imp 53485 53486
all 53487
spec 46 198 5693
spec 53488 0 53489
spec 53483 5 53490
= 53280 1
subst 50816 5 10697 19474 5693
+ 17 8964
= 53494 1
spec 15713 1 15716
subst 53495 8966 50813 50823 53496
= 53280 25
subst 53498 198 236 10711 53285
subst 53492 9125 50813 53497 53499
subst 53492 50813 7 50831 53500
subst 53492 7 10697 53493 53501
mp 53479 53491 53502
mp 53268 53478 53503
mp 89 5693 53504
intro 53505
gen 53506
mp 184 5693 53507
intro 53508
dne 53509
intro 53510
gen 53511
mp 187 53476 53512
intro 53513
spec 20295 1 5693
+ 303 5
= 53516 198
subst 4574 5 25 19355 6445
= 53516 1
+ 51 42
s 25
= 1 31753
= 31753 1
+ 42 51
+ 4675 51
= 53525 1
+ 1 11767
spec 9126 17 9128
+ 1 3872
+ 5 3758
= 53530 8
refl 53529
law 53532
subst 53531 3872 11767 11830 53533
spec 9189 51 9190
subst 53526 53529 53527 53534 53535
subst 53526 53527 53520 53528 53536
s 42
= 1 53525
+ 42 0
s 53540
+ 4675 0
s 53542
= 53543 198
add0 42
law 53545
refl 53541
law 53547
subst 53544 53540 42 53546 53548
addS 42 0
law 53550
subst 53526 53541 53538 53549 53551
refl 53524
law 53553
subst 53539 53524 53538 53552 53554
= 31753 198
refl 53521
law 53557
subst 53556 25 42 9272 53558
subst 53523 53538 53524 53555 53559
subst 53523 53524 53520 53537 53560
subst 53522 53521 53520 53561 53558
+ 11769 5
= 53563 1
+ 51 140
= 53565 236
refl 15712
law 53567
subst 53566 25 42 9272 53568
spec 11785 1 11786
subst 53564 15712 53520 53569 53570
= 53516 13
refl 174
law 53573
subst 53572 173 11767 11849 53574
subst 53519 15721 53520 53571 53575
subst 53519 53520 53521 53562 53576
subst 53517 25 5 53518 53577
mp 175 53515 53578
intro 53579
mp 20297 5693 53580
intro 53581
gen 53582
mp 112 5693 53583
intro 53584
dne 53585
intro 53586
gen 53587
gen 53588
mp 181 53514 53589
intro 53590
spec 135 1 5693
+ 118 5
= 53593 18
= 8950 118
= 2538 117
imp 53595 53596
= 19264 8
= 16156 5
imp 53598 53599
all 53600
spec 40 118 5693
spec 53601 17 53602
spec 53597 5 53603
+ 2538 17
= 53605 1
+ 1 4675
+ 138 5
= 1 53608
= 53608 1
+ 4614 5
= 53611 1
+ 5 6217
spec 32 117 48827
+ 17 2538
= 53615 25
refl 8907
law 53617
subst 53616 118 6217 53165 53618
+ 17 133
= 19138 53620
spec 15794 117 15795
spec 53621 1 53622
subst 53612 8907 53613 53619 53623
subst 53612 53613 53607 53614 53624
= 53608 13
refl 164
law 53627
subst 53626 140 4675 18967 53628
subst 53610 9188 53607 53625 53629
subst 53609 164 53607 53630 53628
+ 6217 5
+ 19018 17
= 53633 1
+ 1 140
+ 5 138
= 53636 8
refl 53635
law 53638
subst 53637 140 4675 18967 53639
+ 19018 1
= 53641 8897
spec 22 117 9173
spec 53642 5 53643
subst 53634 53635 53607 53640 53644
= 53605 42
refl 53593
law 53647
subst 53646 118 6217 53165 53648
subst 53606 53632 53607 53645 53649
subst 53606 53607 164 53631 53650
subst 53606 164 18 5693 53651
mp 53594 53604 53652
mp 119 53592 53653
intro 53654
mp 137 5693 53655
intro 53656
gen 53657
mp 167 5693 53658
intro 53659
dne 53660
intro 53661
gen 53662
gen 53663
gen 53664
mp 172 53591 53665
intro 53666
+ 40788 1
= 53668 151
imp 53669 89
all 53670
imp 53671 89
+ 40790 1
= 53673 40788
imp 53674 89
all 53675
imp 53676 89
+ 27769 4460
+ 40788 53678
= 53679 151
spec 53675 53678 5693
+ 40335 64
+ 40790 53682
= 53683 9101
= 1 19276
refl 495
law 53686
subst 53685 495 132 5693 53687
subst 6213 132 495 53688 6215
* 19276 5
+ 40335 53690
+ 40790 53691
* 19276 1
= 53692 53693
= 1 2538
refl 118
law 53696
subst 53695 118 17 5693 53697
subst 4547 17 118 53698 6497
= 53692 1
+ 27769 40295
+ 16432 53701
+ 64 53702
* 495 118
* 19276 2538
= 1 53705
= 53705 1
* 19025 6217
+ 17 532
* 53709 19018
= 53710 1
+ 64 27769
+ 16432 40295
+ 53712 53713
+ 24594 40335
+ 16438 40311
+ 53715 53716
= 53717 1
+ 27769 53713
+ 64 53719
+ 40335 53716
+ 24594 53721
= 53722 41027
+ 40335 16443
+ 16438 50299
= 53724 53725
spec 51217 16432 51218
spec 53726 40295 53727
refl 53720
law 53729
subst 53723 53719 53702 53728 53730
+ 53715 1
= 53732 53187
spec 41878 27769 41879
spec 53733 53713 53734
subst 53718 53720 53703 53731 53735
* 5 6217
* 384 6217
+ 53737 53738
* 17 19018
* 532 19018
+ 53740 53741
= 53742 1
+ 53712 53738
+ 53715 53741
= 53745 53732
= 53741 1
+ 4618 40788
+ 4771 40790
= 53749 1
+ 16432 40788
+ 16438 40790
= 53752 16443
refl 53751
law 53754
subst 53753 40788 40295 40793 53755
+ 1 40790
= 53749 53757
refl 53748
law 53759
subst 53758 4618 16432 16470 53760
subst 53750 53751 53713 53756 53761
* 532 8
+ 4771 4773
= 53763 53764
spec 21114 1 21115
spec 53765 117 53766
subst 53747 53748 53713 53762 53767
refl 53744
law 53769
subst 53746 53738 53713 53768 53770
+ 1 53741
= 53742 53772
= 53740 1
+ 59 27769
+ 69 40335
= 53776 51065
refl 53775
law 53778
subst 53777 59 64 41037 53779
spec 72 117 41414
subst 53774 53775 53712 53780 53781
refl 53739
law 53783
subst 53773 53737 53712 53782 53784
subst 53743 53744 53714 53771 53785
* 53709 1
+ 70 4773
= 53787 53788
spec 41070 384 41071
spec 53789 6217 53790
subst 53711 53739 53714 53786 53791
subst 53711 53714 53703 53736 53792
* 19025 118
* 53709 2538
= 53795 53787
refl 53794
law 53797
subst 53796 118 6217 53165 53798
* 1 2538
= 53705 53800
spec 18749 5 18750
refl 53704
law 53803
subst 53801 495 19025 53802 53804
subst 53707 53794 53708 53799 53805
subst 53707 53708 53703 53793 53806
subst 53706 53704 53703 53807 53804
+ 16432 27769
+ 64 53809
+ 40295 53810
+ 16438 40335
+ 24594 53812
+ 40311 53813
= 53814 1
+ 40295 53809
+ 64 53816
+ 40311 53812
+ 24594 53818
= 53819 41027
= 53818 1
+ 40295 27769
+ 16432 53822
+ 40311 40335
+ 16438 53824
= 53825 16443
+ 40311 1
+ 1 40311
= 53827 53828
spec 15 40295 5693
spec 53829 27769 53830
refl 53823
law 53832
subst 53826 53822 53701 53831 53833
+ 40311 16443
+ 16438 53827
= 53835 53836
+ 28986 8
+ 28986 1
+ 5 53839
= 53838 53840
all 53841
spec 34 40295 5693
spec 53842 16432 53843
spec 53837 27769 53844
subst 53821 53823 53702 53834 53845
refl 53817
law 53847
subst 53820 53816 53702 53846 53848
+ 40311 41027
+ 24594 53827
= 53850 53851
spec 53842 64 53843
spec 53852 53809 53853
subst 53815 53817 53703 53849 53854
* 495 1
+ 27769 53856
+ 40295 53857
+ 40311 53691
= 53859 53827
= 53691 1
+ 64 16432
+ 27769 53862
+ 24594 16438
+ 40335 53864
= 53865 1
+ 27769 16432
+ 64 53867
+ 40335 16438
+ 24594 53869
= 53870 41027
spec 51066 16432 51067
refl 53868
law 53873
subst 53871 53867 53809 53872 53874
spec 53188 16432 53189
subst 53866 53868 53810 53875 53876
= 53691 50299
= 53690 1
* 19025 1
* 53709 5
= 53881 1
+ 59 4618
+ 69 4771
= 53884 1
+ 64 4618
+ 24594 4771
= 53887 41027
refl 53886
law 53889
subst 53888 4618 16432 16470 53890
= 53884 16474
refl 53883
law 53893
subst 53892 59 64 41037 53894
subst 53885 53886 53862 53891 53895
spec 53789 1 53790
subst 53882 53883 53862 53896 53897
= 53690 64
refl 53856
law 53900
subst 53899 495 19025 53802 53901
subst 53879 53880 53862 53898 53902
refl 53857
law 53904
subst 53878 53856 53862 53903 53905
subst 53861 53863 53810 53877 53906
refl 53858
law 53908
subst 53860 53857 53810 53907 53909
+ 1 53691
= 53692 53911
+ 40788 53857
refl 53913
law 53914
subst 53912 40788 40295 40793 53915
subst 53700 53858 53811 53910 53916
subst 53700 53811 53703 53855 53917
subst 53700 53703 53704 53808 53918
subst 53694 118 17 53699 53919
subst 53684 495 132 53689 53920
mp 53680 53681 53921
intro 53922
mp 53677 5693 53923
intro 53924
gen 53925
mp 121 5693 53926
intro 53927
dne 53928
mp 53672 5693 53929
intro 53930
gen 53931
mp 136 5693 53932
intro 53933
dne 53934
intro 53935
intro 53936
gen 53937
gen 53938
gen 53939
gen 53940
mp 163 53667 53941
intro 53942
+ 1303 1
= 53944 138
imp 53945 89
all 53946
imp 53947 89
+ 6204 1
= 53949 1303
imp 53950 89
all 53951
imp 53952 89
+ 1303 8
= 53954 138
spec 53951 8 5693
+ 6204 18
= 53957 6217
= 53957 19277
= 53957 1
+ 5 13583
+ 1 53961
+ 495 118
+ 19276 2538
= 1 53964
= 53964 1
+ 19025 6217
+ 53709 19018
= 53968 1
+ 1 13583
+ 5 53970
spec 32 13583 48827
+ 384 6217
+ 5 53973
+ 532 19018
+ 17 53975
= 53976 25
= 53975 1
+ 1 1303
+ 5 6204
= 53980 8
spec 18749 117 18750
refl 53979
law 53983
subst 53981 1303 13583 53982 53984
spec 39554 1 39555
spec 18638 117 53986
subst 53978 53979 53970 53985 53987
refl 53974
law 53989
subst 53977 53973 53970 53988 53990
+ 53709 1
+ 17 1374
= 53992 53993
spec 15794 384 15795
spec 53994 6217 53995
subst 53969 53974 53971 53991 53996
subst 53969 53971 53962 53972 53997
+ 19025 118
+ 53709 2538
= 54000 53992
refl 53999
law 54002
subst 54001 118 6217 53165 54003
+ 1 2538
= 53964 54005
refl 53963
law 54007
subst 54006 495 19025 53802 54008
subst 53966 53999 53967 54004 54009
subst 53966 53967 53962 53998 54010
subst 53965 53963 53962 54011 54008
+ 13583 13
+ 19605 19101
= 54014 1
+ 1 19025
+ 117 54016
+ 5 53709
+ 132 54018
= 54019 1
+ 117 19025
+ 1 54021
+ 132 53709
+ 5 54023
= 54024 8
+ 132 25
= 54026 53620
spec 22015 5 22016
spec 54027 384 54028
refl 54022
law 54030
subst 54025 54021 53961 54029 54031
spec 8898 19025 48963
subst 54020 54022 53962 54032 54033
+ 384 13
+ 117 54035
+ 532 19101
+ 132 54037
= 54038 133
= 54037 1
+ 1 495
+ 5 19276
= 54042 8
refl 54041
law 54044
subst 54043 495 19025 53802 54045
spec 18638 5 53986
subst 54040 54041 54016 54046 54047
refl 54036
law 54049
subst 54039 54035 54016 54048 54050
+ 19605 1
+ 132 1374
= 54052 54053
spec 22180 384 22181
spec 54054 13 54055
subst 54015 54036 54017 54051 54056
subst 54015 54017 53962 54034 54057
+ 13583 8
+ 19605 18
= 54060 54052
refl 54059
law 54062
subst 54061 8 13 20829 54063
+ 1 18
= 53957 54065
refl 53954
law 54067
subst 54066 1303 13583 53982 54068
subst 53960 54059 54013 54064 54069
subst 53960 54013 53962 54058 54070
subst 53960 53962 53963 54012 54071
subst 53959 118 17 53699 54072
subst 53958 495 132 53689 54073
mp 53955 53956 54074
intro 54075
mp 53953 5693 54076
intro 54077
gen 54078
mp 121 5693 54079
intro 54080
dne 54081
mp 53948 5693 54082
intro 54083
gen 54084
mp 136 5693 54085
intro 54086
dne 54087
intro 54088
intro 54089
gen 54090
gen 54091
gen 54092
gen 54093
mp 150 53943 54094
intro 54095
= 8896 17
spec 3253 8 5693
+ 384 18
= 54099 1
= 54099 13
= 1 16156
subst 54102 2538 117 5693 46411
subst 6220 117 2538 54103 6378
+ 1 19018
+ 16156 5
= 1 54106
= 54106 1
+ 19150 5
= 54109 1
+ 5 7983
spec 32 132 48827
+ 17 495
= 54113 25
spec 16537 1 16538
refl 8897
law 54116
subst 54114 133 7983 54115 54117
+ 17 2378
= 19151 54119
spec 15794 132 15795
spec 54120 1 54121
subst 54110 8897 54111 54118 54122
subst 54110 54111 54105 54112 54123
= 54106 13
spec 16537 5 16538
refl 8950
law 54127
subst 54125 2538 19018 54126 54128
subst 54108 53641 54105 54124 54129
subst 54107 8950 54105 54130 54128
+ 132 13
+ 384 19101
= 54133 1
+ 5 16156
= 54135 8
refl 54005
law 54137
subst 54136 2538 19018 54126 54138
spec 18639 1 18640
spec 22014 5 54140
subst 54134 54005 54105 54139 54141
= 54099 2378
refl 8896
law 54144
subst 54143 8 13 20829 54145
subst 54100 54132 54105 54142 54146
subst 54100 54105 8950 54131 54147
subst 54101 2538 117 54104 54148
subst 54100 118 17 53699 54149
mp 54097 54098 54150
intro 54151
mp 3255 5693 54152
intro 54153
gen 54154
mp 121 5693 54155
intro 54156
dne 54157
mp 19192 5693 54158
intro 54159
gen 54160
mp 121 5693 54161
intro 54162
dne 54163
intro 54164
intro 54165
gen 54166
gen 54167
gen 54168
mp 131 54096 54169
intro 54170
spec 111 0 5693
= 11833 1
subst 54173 5 1 5693 15762
mp 43369 54172 54174
intro 54175
intro 54176
gen 54177
gen 54178
mp 116 54171 54179
intro 54180
= 9178 198
spec 105 51 5693
= 1 6
subst 54184 198 236 10711 53457
subst 10695 236 198 54185 9995
mp 54182 54183 54186
intro 54187
gen 54188
mp 108 54181 54189
intro 54190
spec 100 1 5693
mp 3 54192 20101
intro 54193
gen 54194
mp 103 54191 54195
intro 54196
= 8980 1
spec 95 0 5693
mp 54198 54199 10701
intro 54200
gen 54201
mp 98 54197 54202
intro 54203
= 10541 0
spec 90 0 5693
mp 54205 54206 26204
intro 54207
gen 54208
mp 93 54204 54209
intro 54210
* 69 198
* 17 226
= 54212 54213
imp 84 54214
all 54215
* 5 10541
= 1270 54217
ind 84
* 69 0
= 54220 1
= 17788 70
= 1 17784
refl 10541
law 54224
subst 54223 10541 0 26204 54225
refl 17784
law 54227
subst 54222 0 10541 54226 54228
= 1 17788
subst 54230 17784 0 17793 54228
subst 17149 17784 54217 54229 54231
mul0 59
law 54233
subst 54221 0 54217 54232 54234
mp 54218 54219 54235
* 368 6
= 54237 1
+ 82 69
* 368 5
+ 54240 368
= 54241 1
+ 83 69
+ 51428 368
= 54244 1
+ 59 5
* 17 54246
+ 69 17
* 117 54248
= 54249 258
= 1 53064
mulS 5 1
law 54252
refl 226
law 54254
subst 54251 226 54246 54253 54255
refl 54247
law 54257
subst 54250 54246 226 54256 54258
= 1 54249
* 117 4482
+ 51428 258
= 54261 54262
spec 27276 59 27277
spec 54263 5 54264
subst 54260 54247 54243 54265 54258
subst 54245 54247 54213 54259 54266
= 54241 50630
refl 54239
law 54269
subst 54268 82 83 5693 54270
subst 54242 54243 54213 54267 54271
mulS 69 1
law 54273
subst 54238 54239 54213 54272 54274
intro 54275
gen 54276
mp 54216 54236 54277
gen 54278
gen 54279
mp 87 54211 54280
intro 54281
* 2287 5
= 54283 1
* 1 18
* 5 2287
= 54286 1
+ 15839 64
+ 27769 24594
= 54289 1
+ 70 64
+ 153 24594
= 54292 19687
spec 66 1 5693
spec 65 5 54294
refl 54291
law 54296
subst 54293 64 59 54295 54297
= 54289 24596
spec 65 17 54294
refl 54288
law 54301
subst 54299 15839 70 54300 54302
subst 54290 54291 77 54298 54303
* 5 118
+ 27769 59
= 54305 54306
spec 73 17 27718
spec 54307 5 54308
subst 54287 54288 77 54304 54309
* 1 2287
= 4274 54311
spec 66 18 5693
spec 54312 1 54313
subst 54284 54285 77 54310 54314
gen 54315
gen 54316
gen 54317
mp 81 54282 54318
intro 54319
* 17 53266
+ 69 225
= 54321 54322
imp 72 54323
all 54324
* 5 8980
+ 59 17784
= 54326 54327
ind 72
* 17 10697
= 54330 1
= 69 1
+ 59 0
+ 69 0
= 54334 4482
refl 54333
law 54336
subst 54335 0 17784 54231 54337
= 1 54334
add0 59
law 54340
subst 54339 54333 59 54341 54337
subst 54332 54333 54327 54338 54342
= 54330 70
refl 54326
law 54345
subst 54344 8980 1 10701 54346
subst 54331 59 54327 54343 54347
mp 54328 54329 54348
* 117 53280
= 54350 1
* 17 9
* 117 2595
= 54353 1
+ 68 17
* 117 18
+ 54356 117
= 54357 1
+ 71 17
+ 368 153
+ 54360 117
= 54361 1
+ 70 17
+ 69 54363
+ 153 117
+ 368 54365
= 54366 4497
mulS 17 1
law 54368
subst 52989 225 54363 54369 52991
refl 54364
law 54371
subst 54367 54363 225 54370 54372
+ 54360 1
+ 368 19687
= 54374 54375
+ 20147 1
+ 4524 8
= 54377 54378
all 54379
spec 23 69 5693
spec 54380 70 54381
spec 54376 17 54382
subst 54362 54364 54322 54373 54383
= 54357 6217
refl 54355
law 54386
subst 54385 68 71 5693 54387
subst 54358 54359 54322 54384 54388
mulS 17 8
law 54390
subst 54354 54355 54322 54389 54391
= 54350 258
refl 54321
law 54394
subst 54393 53266 9 53283 54395
subst 54351 54352 54322 54392 54396
intro 54397
gen 54398
mp 54325 54349 54399
gen 54400
gen 54401
mp 75 54320 54402
intro 54403
= 226 24612
imp 65 54405
all 54406
= 10541 48
ind 65
= 17784 1
= 1 4723
refl 48
law 54412
subst 54411 48 0 18478 54413
subst 54410 0 48 54414 26204
mp 54408 54409 54415
= 53064 1
= 54248 1
= 1 24583
spec 62 1 5693
spec 61 5 54420
subst 54419 24612 24585 54421 24614
= 54248 42
refl 54246
law 54424
subst 54423 59 64 5693 54425
subst 54418 24585 24612 54422 54426
subst 54417 54246 24612 54427 54253
intro 54428
gen 54429
mp 54407 54416 54430
gen 54431
mp 67 54404 54432
intro 54433
* 6 198
+ 226 198
= 54435 54436
imp 61 54437
all 54438
+ 10541 0
= 52375 54440
ind 61
= 52379 1
= 1 17785
add0 10541
law 54445
refl 54440
law 54447
subst 54444 54440 10541 54446 54448
subst 17149 10541 54440 54449 54226
subst 54443 0 54440 54450 52383
mp 54441 54442 54451
* 173 6
= 54453 1
+ 758 173
= 54455 1
+ 60 6
+ 69 5
+ 54458 173
= 54459 1
+ 60 5
s 54461
+ 54458 17
s 54463
= 54464 1
+ 54246 1
s 54466
+ 54248 5
s 54468
= 54469 1
+ 54246 198
+ 54248 6
= 54472 53480
refl 54471
law 54474
subst 54473 54246 226 54256 54475
= 1 54472
addS 54246 1
law 54478
subst 54477 54471 54467 54479 54475
subst 54470 54471 54436 54476 54480
= 54464 198
+ 54458 1
+ 4482 5
= 54483 54484
+ 465 1
+ 4497 5
= 54486 54487
all 54488
spec 29 59 5693
spec 54489 1 54490
spec 54485 5 54491
refl 54462
law 54493
subst 54482 54461 54466 54492 54494
subst 54465 54467 54436 54481 54495
addS 60 5
law 54497
subst 54460 54462 54436 54496 54498
= 54455 53484
subst 54500 58 60 5693 52493
subst 54456 54457 54436 54499 54501
mulS 6 1
law 54503
subst 54454 52491 54436 54502 54504
intro 54505
gen 54506
mp 54439 54452 54507
gen 54508
mp 63 54434 54509
intro 54510
* 51 198
= 54512 198
imp 56 54513
all 54514
= 32872 0
ind 56
mp 54516 54517 32935
* 51 6
= 54519 1
+ 55 51
+ 739 51
= 54522 1
+ 55 0
s 54524
+ 739 0
s 54526
= 54527 1
s 55
= 740 198
refl 54529
law 54531
subst 54530 55 1 5693 54532
= 54527 198
add0 55
law 54535
refl 54525
law 54537
subst 54534 54524 55 54536 54538
subst 54528 54529 198 54533 54539
addS 55 0
law 54541
subst 54523 54525 198 54540 54542
mulS 51 1
law 54544
subst 54520 54521 198 54543 54545
intro 54546
gen 54547
mp 54515 54518 54548
mp 57 54511 54549
intro 54550
= 27286 1
+ 10541 1
+ 17784 5
= 54554 1
= 54554 13
refl 54553
law 54557
subst 54556 10541 0 26204 54558
subst 54555 2 1 20101 54559
mulS 1 0
law 54561
subst 54552 54553 1 54560 54562
gen 54563
mp 54 54551 54564
intro 54565
* 0 198
= 54567 0
imp 49 54568
all 54569
* 0 0
= 54571 0
ind 49
mul0 0
law 54574
mp 54572 54573 54575
* 0 6
= 54577 1
+ 48 0
+ 4723 0
= 54580 1
add0 48
law 54582
subst 54581 48 0 5693 54583
mulS 0 1
law 54585
subst 54578 54579 0 54584 54586
intro 54587
gen 54588
mp 54570 54576 54589
mp 50 54566 54590
intro 54591
= 118 25
imp 54593 13806
= 133 8
imp 54595 17886
all 54596
spec 40 17 5693
spec 54597 5 54598
spec 54594 1 54599
= 4675 1
spec 14 5 9994
subst 54601 13 8 54602 5693
subst 19362 42 8 54603 9272
mp 36 54600 54604
intro 54605
gen 54606
gen 54607
gen 54608
mp 47 54592 54609
intro 54610
+ 17 198
= 54612 53266
imp 54613 37
imp 38 54614
all 54615
= 10697 8980
imp 54617 109
ind 38
subst 54173 8980 1 10701 5693
subst 2496 10697 1 54620 19474
intro 54621
mp 54618 54619 54622
= 53521 9
inj 25 8
law 54625
+ 117 6
= 54627 1
subst 54628 53266 9 53283 5693
= 1 54627
addS 17 1
law 54631
refl 54612
law 54633
subst 54630 54612 53521 54632 54634
subst 53523 54612 9 54629 54635
mp 54624 54626 54636
mp 36 5693 54637
intro 54638
intro 54639
gen 54640
mp 54616 54623 54641
gen 54642
gen 54643
mp 41 54611 54644
intro 54645
+ 117 18
= 54647 1
+ 2287 5
= 54649 1
+ 19101 1
= 4665 49204
spec 15794 17 15795
spec 54652 1 54653
= 54649 13
refl 19
law 54656
subst 54655 18 19101 19111 54657
subst 54650 54651 31 54654 54658
= 1 54649
= 36852 49203
spec 8952 5 8953
spec 54661 1 54662
subst 54660 19 20 54663 54657
subst 54648 19 31 54659 54664
gen 54665
gen 54666
gen 54667
mp 35 54646 54668
intro 54669
+ 17 13
+ 140 17
= 1 54672
spec 8952 1 8953
spec 15793 5 54674
refl 26
law 54676
subst 54673 26 54671 54675 54677
= 54647 118
refl 20
law 54680
subst 54679 8 13 20829 54681
subst 54648 54671 26 54678 54682
subst 54650 20 26 54683 54663
gen 54684
gen 54685
gen 54686
mp 30 54670 54687
intro 54688
+ 18 198
+ 17 53266
= 54690 54691
imp 21 54692
all 54693
+ 8 0
+ 5 8980
= 54695 54696
ind 21
+ 18 0
= 54699 1
= 1 10697
refl 8980
law 54702
subst 54701 8980 1 10701 54703
subst 35316 1 8980 54704 19476
add0 8
law 54706
subst 54700 8 54696 54705 54707
mp 54697 54698 54708
+ 2287 6
= 54710 1
s 19
s 54649
= 54713 1
s 20
s 54647
= 54716 1
+ 17 9
+ 117 2595
= 54719 118
refl 54718
law 54721
subst 54720 9 53266 53286 54722
= 1 54719
addS 17 8
law 54725
subst 54724 54718 54715 54726 54722
subst 54717 54718 54691 54723 54727
= 54713 198
refl 54712
law 54730
subst 54729 19 20 5693 54731
subst 54714 54715 54691 54728 54732
addS 18 1
law 54734
subst 54711 54712 54691 54733 54735
intro 54736
gen 54737
mp 54694 54709 54738
gen 54739
gen 54740
mp 24 54689 54741
intro 54742
= 53266 50808
imp 14 54744
all 54745
= 8980 2
ind 14
= 1 5907
refl 2
law 54750
subst 54749 2 1 20101 54751
subst 43369 1 2 54752 10701
mp 54747 54748 54753
s 13
= 1 50811
spec 11 1 5693
spec 10 5 54757
subst 54756 50808 54755 54758 50836
= 2595 198
refl 9
law 54761
subst 54760 8 13 5693 54762
subst 53279 54755 50808 54759 54763
subst 53492 9 50808 54764 53283
intro 54765
gen 54766
mp 54746 54754 54767
gen 54768
mp 16 54743 54769
intro 54770
+ 6 198
s 53266
= 54772 54773
imp 10 54774
all 54775
+ 198 0
= 54777 10696
ind 10
+ 6 0
= 54780 1
subst 53435 1 8980 54704 53457
add0 198
law 54783
subst 54781 198 10696 54782 54784
mp 54778 54779 54785
+ 173 6
= 54787 1
s 7
s 50814
= 54790 1
s 9
s 2595
= 54793 198
refl 54792
law 54795
subst 54794 9 53266 53286 54796
= 54790 198
refl 54789
law 54799
subst 54798 7 9 5693 54800
subst 54791 54792 54773 54797 54801
addS 6 1
law 54803
subst 54788 54789 54773 54802 54804
intro 54805
gen 54806
mp 54776 54786 54807
gen 54808
mp 12 54771 54809
intro 54810
+ 0 198
= 54812 198
imp 3 54813
all 54814
= 6484 0
ind 3
mp 54816 54817 6489
+ 0 6
= 54819 1
s 2
s 5907
= 54822 198
refl 54821
law 54824
subst 54823 2 1 5693 54825
addS 0 1
law 54827
subst 54820 54821 198 54826 54828
intro 54829
gen 54830
mp 54815 54818 54831
mp 4 54811 54832"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 3
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 4
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 2
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 1
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 1
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 4
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 9
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 11
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 7
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 7
theorem result27 : part27.passed := by decide +kernel
noncomputable def part28 := take Peanis.Theory.pa part27.rest 7
theorem result28 : part28.passed := by decide +kernel
noncomputable def part29 := take Peanis.Theory.pa part28.rest 6
theorem result29 : part29.passed := by decide +kernel
noncomputable def part30 := take Peanis.Theory.pa part29.rest 2
theorem result30 : part30.passed := by decide +kernel
noncomputable def part31 := take Peanis.Theory.pa part30.rest 1
theorem result31 : part31.passed := by decide +kernel
noncomputable def part32 := take Peanis.Theory.pa part31.rest 2
theorem result32 : part32.passed := by decide +kernel
noncomputable def part33 := take Peanis.Theory.pa part32.rest 1
theorem result33 : part33.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part33.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 3 result17
    (link Peanis.Theory.pa target part17.rest 1 result18
    (link Peanis.Theory.pa target part18.rest 4 result19
    (link Peanis.Theory.pa target part19.rest 2 result20
    (link Peanis.Theory.pa target part20.rest 1 result21
    (link Peanis.Theory.pa target part21.rest 1 result22
    (link Peanis.Theory.pa target part22.rest 4 result23
    (link Peanis.Theory.pa target part23.rest 9 result24
    (link Peanis.Theory.pa target part24.rest 11 result25
    (link Peanis.Theory.pa target part25.rest 7 result26
    (link Peanis.Theory.pa target part26.rest 7 result27
    (link Peanis.Theory.pa target part27.rest 7 result28
    (link Peanis.Theory.pa target part28.rest 6 result29
    (link Peanis.Theory.pa target part29.rest 2 result30
    (link Peanis.Theory.pa target part30.rest 1 result31
    (link Peanis.Theory.pa target part31.rest 2 result32
    (link Peanis.Theory.pa target part32.rest 1 result33 bodyOk))))))))))))))))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n4) * (n5 + n6))) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + ((Nat.succ n4) * (n5 + n6)))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n6) * (n7 + n8))) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + ((Nat.succ n6) * (n7 + n8)))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n6 + n9) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = ((Nat.succ n6) + n9)) → False)) → False) → (((Nat.succ 0) + n13) = ((Nat.succ n6) + n9))) → ((((∀ n14 : Nat, (((((Nat.succ n6) + n9) + n14) = (Nat.succ 0)) → False)) → False) → (n13 = 0)) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n9) → False)) → False) → (n12 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n13) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n13) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n13) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n13) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n12) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((n6 = (n11 + n11)) → False)) → False) → (n8 = n10)) → (((((∀ n11 : Nat, ((n6 = (n11 + n11)) → False)) → False) → False) → (n8 = 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n6 + n9) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = ((Nat.succ n6) + n9)) → False)) → False) → (((Nat.succ 0) + n13) = ((Nat.succ n6) + n9))) → ((((∀ n14 : Nat, (((((Nat.succ n6) + n9) + n14) = (Nat.succ 0)) → False)) → False) → (n13 = 0)) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n9) → False)) → False) → (n12 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n13) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n13) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n13) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n13) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n12) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((n6 = (n11 + n11)) → False)) → False) → False) → (n8 = n10)) → ((((((∀ n11 : Nat, ((n6 = (n11 + n11)) → False)) → False) → False) → False) → (n8 = 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n1 + n3))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n4) * (n5 + n6))) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + ((Nat.succ n4) * (n5 + n6)))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n6) * (n7 + n8))) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + ((Nat.succ n6) * (n7 + n8)))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ n0))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((n6 + n9) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ 0) + n14) = ((Nat.succ n6) + n9))) → (((Nat.succ 0) + n13) = ((Nat.succ n6) + n9))) ∧ ((∃ n14 : Nat, ((((Nat.succ n6) + n9) + n14) = (Nat.succ 0))) → (n13 = 0))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = n9)) → (n12 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n13)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n13) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n13)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n13) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n12) = n15))))))))))))) ∧ (n10 = (n11 * n12)))))) ∧ (((∃ n11 : Nat, (n6 = (n11 + n11))) → (n8 = n10)) ∧ (((∃ n11 : Nat, (n6 = (n11 + n11))) → False) → (n8 = 0))))))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ n0))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((n6 + n9) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ 0) + n14) = ((Nat.succ n6) + n9))) → (((Nat.succ 0) + n13) = ((Nat.succ n6) + n9))) ∧ ((∃ n14 : Nat, ((((Nat.succ n6) + n9) + n14) = (Nat.succ 0))) → (n13 = 0))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = n9)) → (n12 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n13)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n13) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n13)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n13) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n12) = n15))))))))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((((∃ n11 : Nat, (n6 = (n11 + n11))) → False) → (n8 = n10)) ∧ ((((∃ n11 : Nat, (n6 = (n11 + n11))) → False) → False) → (n8 = 0))))))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n3)))))))) → (n2 = (n1 + n3)))))))))))) :=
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
