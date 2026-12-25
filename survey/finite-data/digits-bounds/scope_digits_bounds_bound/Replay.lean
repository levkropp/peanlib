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
= 84 0
imp 85 10
all 86
imp 87 10
= 25 4
imp 89 10
all 90
imp 91 10
v n5
* 24 93
s 94
= 32 95
imp 96 10
all 97
imp 98 10
* 2 95
+ 100 6
= 26 101
imp 102 10
all 103
imp 104 10
imp 105 10
imp 99 106
imp 107 10
= 93 82
= 6 2
imp 109 110
= 84 26
imp 112 10
all 113
imp 114 10
* 26 2
+ 116 14
= 117 6
imp 118 10
all 119
imp 120 10
imp 121 10
imp 30 122
imp 123 10
imp 115 124
imp 125 10
imp 111 126
imp 127 10
imp 128 10
all 129
imp 130 10
imp 49 131
imp 30 132
all 133
all 134
= 32 0
imp 136 10
all 137
imp 138 10
imp 135 139
imp 108 140
imp 92 141
imp 88 142
all 143
all 144
all 145
all 146
all 147
all 148
imp 149 10
imp 81 150
imp 151 10"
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
= 169 127
imp 717 89
all 718
imp 719 89
= 7 381
imp 721 89
all 722
imp 723 89
* 1 381
+ 725 5
= 512 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
= 364 0
imp 734 104
= 216 512
imp 736 89
all 737
imp 738 89
* 512 1
+ 740 17
= 741 5
imp 742 89
all 743
imp 744 89
imp 745 89
imp 683 746
imp 747 89
imp 739 748
imp 749 89
imp 735 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 699 755
imp 683 756
all 757
all 758
imp 759 423
imp 733 760
imp 720 761
imp 493 762
all 763
all 764
all 765
all 766
all 767
all 768
hyp
mp 716 770 770
mp 769 771 770
intro 772
intro 773
= 112 0
imp 775 104
* 127 1
+ 777 17
= 778 5
imp 779 89
all 780
imp 781 89
imp 782 89
imp 720 783
imp 784 89
imp 359 785
imp 786 89
imp 776 787
imp 788 89
imp 789 89
all 790
= 665 364
imp 792 89
all 793
imp 794 89
* 283 512
s 796
= 7 797
imp 798 89
all 799
imp 800 89
* 1 797
+ 802 5
= 519 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 801 808
imp 809 89
= 127 0
imp 811 104
= 216 364
imp 813 89
all 814
imp 815 89
* 364 1
+ 817 17
= 818 5
imp 819 89
all 820
imp 821 89
imp 822 89
imp 511 823
imp 824 89
imp 816 825
imp 826 89
imp 812 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 810 832
imp 795 833
spec 758 5 770
spec 834 1 835
mp 720 836 770
mp 733 837 770
mp 786 770 770
intro 839
intro 840
mp 788 770 841
intro 842
dne 843
mp 359 844 770
mp 720 770 770
intro 846
intro 847
mp 784 845 848
intro 849
dne 850
mp 720 770 851
intro 852
gen 853
mp 791 838 854
intro 855
dne 856
intro 857
intro 858
intro 859
intro 860
gen 861
gen 862
gen 863
gen 864
gen 865
gen 866
mp 769 774 867
intro 868
imp 363 268
imp 229 870
all 871
+ 364 17
+ 873 1
= 874 5
imp 875 89
all 876
imp 877 89
imp 878 89
imp 872 879
imp 880 89
imp 881 89
imp 229 882
imp 883 89
imp 884 89
all 885
+ 512 112
+ 887 1
= 888 5
imp 889 89
all 890
imp 891 89
imp 892 89
imp 271 893
imp 894 89
imp 895 89
imp 229 896
imp 897 89
imp 898 89
all 899
imp 900 89
spec 281 113 770
spec 901 5 902
* 563 5
s 904
= 562 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 127
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
= 169 519
imp 919 89
all 920
imp 921 89
* 168 690
s 923
= 7 924
imp 925 89
all 926
imp 927 89
v n9
* 1 924
+ 930 5
= 929 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 928 936
imp 937 89
imp 938 325
imp 922 939
all 940
all 941
imp 942 89
imp 918 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 699 650
imp 683 952
all 953
all 954
imp 955 89
all 956
+ 364 1
= 958 5
imp 959 89
all 960
imp 961 89
= 8 364
imp 963 89
all 964
imp 965 89
imp 966 268
imp 229 967
all 968
+ 512 1
= 970 5
imp 971 89
all 972
imp 973 89
imp 938 650
imp 922 975
all 976
all 977
imp 978 89
all 979
imp 980 89
imp 974 981
imp 969 982
imp 229 983
+ 519 1
= 985 5
imp 986 89
all 987
imp 988 89
* 168 929
s 990
= 7 991
imp 992 89
all 993
imp 994 89
v n10
* 1 991
+ 997 5
= 996 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 995 1003
imp 1004 89
imp 1005 650
imp 511 1006
all 1007
all 1008
imp 1009 89
all 1010
imp 1011 89
imp 989 1012
imp 271 1013
imp 229 1014
all 1015
+ 690 1
= 1017 5
imp 1018 89
all 1019
imp 1020 89
v n11
= 1022 521
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 518 1027
imp 1028 89
imp 1029 650
imp 511 1030
all 1031
all 1032
imp 1033 89
all 1034
imp 1035 89
imp 1021 1036
imp 271 1037
imp 229 1038
all 1039
all 1040
spec 663 127 770
spec 1041 112 1042
spec 1016 17 1043
spec 984 1 1044
mp 229 1045 770
mp 872 1046 770
= 958 873
imp 1048 89
all 1049
imp 1050 89
= 970 887
imp 1052 89
all 1053
imp 1054 89
imp 892 974
imp 1055 1056
= 985 17
imp 1058 89
all 1059
imp 1060 89
imp 108 989
imp 1061 1062
all 1063
+ 127 5
spec 125 127 770
spec 1064 1065 1066
spec 1057 1 1067
= 1065 1065
spec 1049 5 770
refl 1065
law 1071
mp 1069 1070 1072
intro 1073
mp 1051 1068 1074
mp 878 1075 770
mp 962 1047 1076
+ 563 1
s 512
* 1079 5
s 1080
= 1078 1081
imp 1082 89
all 1083
imp 1084 89
* 1 1081
+ 1086 364
= 17 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1085 1092
imp 1093 89
= 169 690
imp 1095 89
all 1096
imp 1097 89
imp 1005 325
imp 1098 1099
all 1100
all 1101
imp 1102 89
imp 1094 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
* 563 112
s 1112
= 562 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 127
= 5 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
= 127 726
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 724 1131
imp 1132 89
= 112 726
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 724 1138
imp 1139 89
imp 1133 1140
imp 922 1141
all 1142
all 1143
imp 1144 89
imp 1126 1145
imp 1146 89
imp 1147 89
all 1148
imp 966 416
imp 229 1150
all 1151
= 8 512
imp 1153 89
all 1154
imp 1155 89
imp 1156 497
imp 229 1157
all 1158
* 1079 127
s 1160
= 169 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 17
= 5 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
= 364 521
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 518 1179
imp 1180 89
imp 1181 535
imp 1098 1182
all 1183
all 1184
imp 1185 89
imp 1174 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 264 1191
imp 1159 1192
imp 493 1193
imp 264 368
imp 229 1195
all 1196
= 169 384
imp 1198 89
all 1199
imp 1200 89
* 1 384
+ 1202 17
= 5 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1201 1208
imp 1209 89
= 512 692
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 689 1215
imp 1216 89
= 112 692
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 689 1222
imp 1223 89
imp 1217 1224
imp 511 1225
all 1226
all 1227
imp 1228 89
imp 1210 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 363 1234
imp 1197 1235
imp 359 1236
all 1237
spec 551 1 770
spec 550 5 1239
spec 1238 112 1240
spec 1194 17 1241
mp 225 1242 770
mp 1152 1243 770
= 888 17
imp 1245 89
all 1246
imp 1247 89
= 113 887
imp 1249 89
all 1250
imp 1251 89
+ 519 127
= 128 1253
imp 1254 89
all 1255
imp 1256 89
+ 1253 1
= 1258 5
imp 1259 89
all 1260
imp 1261 89
imp 1262 635
imp 1257 1263
= 958 17
imp 1265 89
all 1266
imp 1267 89
imp 108 962
imp 1268 1269
all 1270
spec 125 17 770
spec 1271 873 1272
spec 1264 5 1273
+ 17 364
= 1275 873
spec 1250 364 770
+ 1 112
= 113 1278
spec 15 17 770
spec 1279 364 1280
mp 1276 1277 1281
intro 1282
mp 1252 1274 1283
mp 1248 1284 770
mp 117 1244 1285
+ 1079 1
s 519
* 1288 5
s 1289
= 1287 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 512
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
= 169 929
imp 1304 89
all 1305
imp 1306 89
* 168 996
s 1308
= 7 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 5
= 1022 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1322 325
imp 1307 1323
all 1324
all 1325
imp 1326 89
imp 1303 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
spec 1333 1 770
imp 938 1140
imp 922 1337
all 1338
all 1339
imp 1340 89
imp 1126 1341
imp 1342 89
spec 1106 17 770
mp 1126 770 770
= 665 690
imp 1346 89
all 1347
imp 1348 89
= 364 803
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 801 1354
imp 1355 89
= 127 803
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 801 1361
imp 1362 89
imp 1356 1363
imp 1349 1364
= 364 692
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 689 1370
imp 1371 89
imp 1217 1372
imp 1307 1373
all 1374
spec 1375 5 770
spec 1365 1 1376
mp 922 1377 770
* 283 929
s 1379
= 7 1380
imp 1381 89
all 1382
imp 1383 89
* 1 1380
+ 1385 5
= 996 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1384 1391
imp 1392 89
imp 1393 1356
imp 1349 1394
imp 1322 1217
imp 1307 1396
all 1397
spec 1398 5 770
spec 1395 1 1399
mp 922 1400 770
mp 938 1401 770
mp 1133 1378 1402
intro 1403
intro 1404
gen 1405
gen 1406
mp 1340 1345 1407
intro 1408
mp 1343 1344 1409
intro 1410
mp 1108 1336 1411
intro 1412
intro 1413
mp 1144 770 770
intro 1415
intro 1416
mp 1146 770 1417
intro 1418
dne 1419
mp 1144 1414 1420
intro 1421
intro 1345
intro 1423
mp 1146 770 1424
intro 1425
dne 1426
mp 1126 1422 1427
intro 1428
mp 1147 1429 770
mp 1335 770 1430
intro 1431
gen 1432
mp 1149 1286 1433
intro 1434
dne 1435
mp 1111 770 1436
intro 1437
gen 1438
mp 957 1077 1439
intro 1440
dne 1441
intro 1442
mp 878 770 770
intro 1444
intro 1445
mp 880 770 1446
intro 1447
dne 1448
mp 878 1443 1449
intro 1450
mp 872 770 770
intro 1452
intro 1453
mp 880 770 1454
intro 1455
dne 1456
mp 872 1451 1457
intro 1458
mp 881 770 770
intro 1460
intro 1461
mp 883 770 1462
intro 1463
dne 1464
mp 881 1459 1465
intro 1466
mp 229 770 770
intro 1468
intro 1469
mp 883 770 1470
intro 1471
dne 1472
mp 229 1467 1473
intro 1474
mp 884 1475 770
mp 951 770 1476
intro 1477
gen 1478
mp 886 903 1479
intro 1480
dne 1481
gen 1482
gen 1483
gen 1484
gen 1485
mp 716 869 1486
intro 1487
imp 699 1140
imp 720 1489
all 1490
all 1491
imp 1492 89
all 1493
imp 1494 89
imp 264 1495
all 1496
= 25 17
imp 1498 89
all 1499
imp 1500 89
spec 1496 5 770
spec 92 5 770
mp 1501 1502 1503
intro 1504
= 169 561
imp 1506 89
all 1507
imp 1508 89
imp 1509 1489
all 1510
all 1511
imp 1512 89
all 1513
imp 1514 89
imp 423 1515
imp 1496 1516
all 1517
= 2 17
imp 1519 89
all 1520
imp 1521 89
= 169 0
imp 1523 89
all 1524
imp 1525 89
imp 1526 651
all 1527
all 1528
imp 1529 89
all 1530
imp 1531 89
imp 1522 1532
ind 1496
= 0 318
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 307 1539
imp 1540 89
imp 733 1541
imp 1526 1542
all 1543
all 1544
spec 1530 0 770
= 169 17
imp 1547 89
all 1548
imp 1549 89
spec 181 5 770
= 665 0
imp 1552 89
all 1553
imp 1554 89
= 665 5
imp 1556 89
all 1557
imp 1558 89
imp 97 1559
imp 1555 1560
= 562 17
imp 1562 89
all 1563
imp 1564 89
= 562 5
imp 1566 89
all 1567
imp 1568 89
imp 108 1569
imp 1565 1570
all 1571
spec 125 6 770
spec 1572 0 1573
spec 1561 5 1574
mp 1526 1575 770
spec 97 5 770
mp 1522 1576 1577
mp 1550 1551 1578
intro 1579
dne 1580
intro 1581
intro 1582
gen 1583
gen 1584
mp 1545 1546 1585
intro 1586
intro 1587
mp 1533 1534 1588
mp 264 770 770
= 169 563
imp 1591 89
all 1592
imp 1593 89
imp 938 535
imp 1594 1595
all 1596
all 1597
imp 1598 89
all 1599
imp 1600 89
imp 810 89
all 1602
imp 699 89
all 1604
imp 1605 89
= 929 318
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 307 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
all 1616
spec 335 364 770
spec 1617 127 1618
spec 1606 5 1619
= 169 1079
imp 1621 89
all 1622
imp 1623 89
imp 1005 1224
imp 1624 1625
all 1626
all 1627
imp 1628 89
all 1629
imp 1630 89
* 561 364
s 1632
= 169 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 17
= 5 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
imp 1372 1224
imp 683 1647
all 1648
all 1649
imp 1650 89
imp 1646 1651
imp 1652 89
imp 1653 89
all 1654
= 59 512
imp 1656 89
all 1657
imp 1658 89
imp 966 1659
imp 229 1660
all 1661
* 563 512
s 1663
= 169 1664
imp 1665 89
all 1666
imp 1667 89
* 1 1664
+ 1669 17
= 5 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
= 512 931
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 928 1682
imp 1683 89
= 112 931
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 928 1689
imp 1690 89
imp 1684 1691
imp 922 1692
all 1693
all 1694
imp 1695 89
imp 1677 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 966 1701
imp 1662 1702
imp 816 1703
= 59 519
imp 1705 89
all 1706
imp 1707 89
imp 264 1708
imp 229 1709
all 1710
* 283 519
s 1712
= 169 1713
imp 1714 89
all 1715
imp 1716 89
* 1 1713
+ 1718 17
= 5 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1717 1724
imp 1725 89
= 519 998
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 995 1731
imp 1732 89
= 112 998
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 995 1738
imp 1739 89
imp 1733 1740
imp 511 1741
all 1742
all 1743
imp 1744 89
imp 1726 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1156 1750
imp 1711 1751
imp 739 1752
all 1753
= 690 521
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 518 1759
imp 1760 89
imp 1761 535
imp 511 1762
all 1763
all 1764
imp 1765 89
imp 507 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 264 1771
imp 500 1772
imp 493 1773
all 1774
all 1775
spec 551 5 770
spec 1776 112 1777
spec 1754 17 1778
spec 1704 1 1779
mp 359 1780 770
= 8 519
imp 1782 89
all 1783
imp 1784 89
imp 1785 1659
imp 229 1786
spec 1787 1 770
mp 229 1788 770
= 128 512
imp 1790 89
all 1791
imp 1792 89
= 25 364
imp 1794 89
all 1795
imp 1796 89
imp 962 108
imp 1797 1798
spec 125 1 770
spec 124 112 1800
spec 1799 364 1801
mp 363 1802 770
mp 1793 1803 770
mp 1156 1789 1804
intro 1805
intro 1806
gen 1807
mp 371 1781 1808
= 985 127
imp 1810 89
all 1811
imp 1812 89
= 25 690
imp 1814 89
all 1815
imp 1816 89
imp 1021 108
imp 1817 1818
spec 124 512 1800
spec 1819 112 1820
* 561 519
s 1822
= 7 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 5
= 690 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
= 8 690
imp 1837 89
all 1838
imp 1839 89
imp 1836 1840
= 8 929
imp 1842 89
all 1843
imp 1844 89
imp 938 1845
all 1846
= 996 318
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 307 1852
imp 1853 89
= 8 996
imp 1855 89
all 1856
imp 1857 89
imp 1854 1858
all 1859
all 1860
spec 556 512 770
spec 1861 364 1862
spec 1847 17 1863
spec 1841 1 1864
mp 810 1865 770
mp 1785 1821 1866
mp 1813 1867 770
mp 363 1809 1868
= 169 1288
imp 1870 89
all 1871
imp 1872 89
imp 1322 1691
imp 1873 1874
all 1875
all 1876
imp 1877 89
all 1878
imp 1879 89
spec 1878 1 770
= 5 364
imp 1882 89
= 665 519
imp 1884 89
all 1885
imp 1886 89
* 283 690
s 1888
= 7 1889
imp 1890 89
all 1891
imp 1892 89
* 1 1889
+ 1894 5
= 512 1895
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1893 1900
imp 1901 89
= 127 1895
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1893 1907
imp 1908 89
imp 1902 1909
imp 1887 1910
= 364 998
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 995 1916
imp 1917 89
imp 1733 1918
imp 1098 1919
all 1920
spec 1921 5 770
spec 1911 1 1922
mp 683 1923 770
* 283 996
s 1925
= 7 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 5
= 1022 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
imp 1939 1902
imp 1887 1940
* 168 1022
s 1942
= 7 1943
imp 1944 89
all 1945
imp 1946 89
v n12
* 1 1943
+ 1949 5
= 1948 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1947 1955
imp 1956 89
imp 1957 1733
imp 1098 1958
all 1959
spec 1960 5 770
spec 1941 1 1961
mp 683 1962 770
mp 1005 1963 770
mp 1372 1924 1964
intro 1965
= 25 512
imp 1967 89
all 1968
imp 1969 89
= 17 1
imp 1971 89
imp 1972 1559
imp 121 1973
spec 210 5 770
spec 1974 364 1975
= 665 6
imp 1977 89
all 1978
imp 1979 89
imp 1980 121
spec 252 5 770
spec 1981 364 1982
mp 1624 1983 770
mp 1970 1976 1984
mp 1883 1985 770
mp 683 1966 1986
mp 1224 770 1987
intro 1988
* 6 690
s 1990
= 169 1991
imp 1992 89
all 1993
imp 1994 89
* 1 1991
+ 1996 17
= 127 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1995 2002
imp 2003 89
= 1 17
refl 5
law 2006
subst 2005 5 364 770 2007
* 1079 929
s 2009
= 7 2010
imp 2011 89
all 2012
imp 2013 89
* 1 2010
+ 2015 5
= 996 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2014 2021
imp 2022 89
* 1288 690
s 2024
= 7 2025
imp 2026 89
all 2027
imp 2028 89
* 1 2025
+ 2030 5
= 127 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2029 2036
imp 2037 89
= 562 2010
imp 2039 89
all 2040
imp 2041 89
+ 2015 127
= 996 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2042 2048
imp 2049 89
* 1288 996
s 2051
= 1078 2052
imp 2053 89
all 2054
imp 2055 89
* 1 2052
+ 2057 364
= 1022 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2056 2063
imp 2064 89
= 7 2052
imp 2066 89
all 2067
imp 2068 89
+ 2057 5
= 1022 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2069 2075
imp 2076 89
= 127 1
imp 2077 2078
imp 2065 2079
s 690
* 2081 1022
s 2082
= 169 2083
imp 2084 89
all 2085
imp 2086 89
* 1 2083
+ 2088 17
= 1948 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2087 2094
imp 2095 89
= 7 2083
imp 2097 89
all 2098
imp 2099 89
+ 2088 5
= 1948 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2100 2106
imp 2107 89
imp 2108 104
imp 2096 2109
all 2110
* 283 1948
s 2112
= 169 2113
imp 2114 89
all 2115
imp 2116 89
v n13
* 1 2113
+ 2119 17
= 2118 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2117 2125
imp 2126 89
= 7 2113
imp 2128 89
all 2129
imp 2130 89
+ 2119 5
= 2118 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 2139 104
imp 2127 2140
all 2141
all 2142
v n14
= 2144 462
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 460 2149
imp 2150 89
= 2144 617
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 616 2156
imp 2157 89
imp 2158 104
imp 2151 2159
all 2160
all 2161
all 2162
spec 630 929 770
spec 2163 690 2164
spec 2143 364 2165
spec 2111 112 2166
spec 2080 1 2167
mp 2050 2168 770
mp 2023 2169 770
subst 2038 112 1 2170 770
intro 2171
* 6 996
s 2173
= 169 2174
imp 2175 89
all 2176
imp 2177 89
* 1 2174
+ 2179 17
= 1022 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2178 2185
imp 2186 89
= 1 512
refl 364
law 2189
subst 2188 364 5 2008 2190
subst 2187 5 364 2191 770
mp 2023 2172 2192
subst 2004 364 5 2008 2193
mp 1224 770 2194
intro 2195
mp 1883 1989 2196
intro 2197
dne 2198
intro 2199
intro 2200
gen 2201
gen 2202
mp 1628 1881 2203
intro 2204
intro 2205
mp 1650 770 770
intro 2207
intro 2208
mp 1652 770 2209
intro 2210
dne 2211
mp 1650 2206 2212
intro 2213
mp 1646 770 770
intro 2215
intro 2216
mp 1652 770 2217
intro 2218
dne 2219
mp 1646 2214 2220
intro 2221
mp 1653 2222 770
mp 1880 770 2223
intro 2224
gen 2225
mp 1655 1869 2226
intro 2227
dne 2228
mp 1631 770 2229
intro 2230
gen 2231
mp 1603 1620 2232
intro 2233
dne 2234
mp 1601 770 2235
intro 2236
gen 2237
mp 1494 1590 2238
intro 2239
dne 2240
intro 2241
= 25 168
imp 2243 89
all 2244
imp 2245 89
imp 186 108
imp 2246 2247
spec 124 193 1800
spec 2248 17 2249
spec 102 1 770
mp 102 2250 2251
mp 423 2252 770
mp 264 2242 2253
intro 2254
intro 2255
gen 2256
mp 1518 1589 2257
mp 1497 1505 2258
intro 2259
intro 2260
intro 2261
gen 2262
gen 2263
gen 2264
gen 2265
mp 664 1488 2266
intro 2267
+ 470 5
= 2269 364
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 616 2274
imp 2275 89
+ 470 17
= 2277 364
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 460 2282
imp 2283 89
= 665 1633
imp 2285 89
all 2286
imp 2287 89
* 1633 1
+ 2289 112
= 2290 512
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2288 2295
imp 2296 89
= 7 1633
imp 2298 89
all 2299
imp 2300 89
+ 2289 5
= 2302 512
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2301 2307
imp 2308 89
imp 2309 1971
imp 2297 2310
* 1664 1
+ 2312 17
= 2313 519
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 1668 2318
imp 2319 89
= 7 1664
imp 2321 89
all 2322
imp 2323 89
+ 2312 5
= 2325 519
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2324 2330
imp 2331 89
imp 2332 104
imp 2320 2333
all 2334
= 587 690
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 586 2340
imp 2341 89
= 289 690
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 287 2347
imp 2348 89
imp 2349 104
imp 2342 2350
all 2351
all 2352
spec 606 127 770
spec 2353 302 2354
spec 2335 5 2355
spec 2311 1 2356
+ 1638 5
= 512 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2301 2363
imp 2364 89
imp 2365 2309
* 514 1
+ 2367 5
= 2368 519
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 518 2373
imp 2374 89
imp 528 2375
all 2376
= 690 318
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 307 2382
imp 2383 89
= 309 690
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 307 2389
imp 2390 89
imp 2384 2391
all 2392
all 2393
spec 611 127 770
spec 2394 112 2395
spec 2377 17 2396
spec 2366 5 2397
mp 469 2398 770
mp 2284 2357 2399
spec 2366 1 2397
mp 624 2401 770
mp 2276 2400 2402
intro 2403
intro 2404
gen 2405
gen 2406
gen 2407
gen 2408
gen 2409
mp 631 2268 2410
intro 2411
mp 307 770 770
intro 2413
intro 2414
mp 324 770 2415
intro 2416
dne 2417
mp 307 770 2418
mp 322 770 770
intro 2420
intro 2421
mp 324 770 2422
intro 2423
dne 2424
spec 2279 1 770
* 428 5
+ 2427 17
= 2428 1
= 1 364
refl 127
law 2431
subst 2430 127 318 770 2432
= 2428 42
= 470 461
spec 66 303 770
spec 2435 1 2436
refl 309
law 2438
subst 2434 308 317 2437 2439
subst 2429 318 127 2433 2440
mp 310 2426 2441
intro 2442
mp 2281 770 2443
intro 2444
gen 2445
mp 321 2425 2446
intro 2447
dne 2448
mp 313 2419 2449
intro 2450
intro 2451
gen 2452
gen 2453
gen 2454
gen 2455
mp 612 2412 2456
intro 2457
imp 573 89
all 2459
= 112 17
+ 568 17
= 569 2462
+ 1 127
= 2464 1278
= 127 112
imp 2465 2466
+ 1 364
= 2468 13
= 364 5
imp 2469 2470
all 2471
spec 46 112 770
spec 2472 17 2473
spec 2467 568 2474
* 563 17
+ 2476 127
= 2477 1
= 512 1
* 563 1
+ 2480 112
+ 2476 112
= 2481 2482
= 1 5
imp 264 1971
imp 121 2485
spec 214 5 770
spec 2486 1 2487
= 665 563
imp 2489 89
all 2490
imp 2491 89
= 562 1079
imp 2493 89
all 2494
imp 2495 89
+ 904 112
= 2497 512
+ 2480 127
= 2499 512
imp 2500 204
imp 2498 2501
imp 2496 2502
= 1078 1288
imp 2504 89
all 2505
imp 2506 89
+ 1080 127
= 2508 519
* 1079 1
+ 2510 364
= 2511 519
imp 2512 204
imp 2509 2513
imp 2507 2514
all 2515
= 1287 2081
imp 2517 89
all 2518
imp 2519 89
+ 1289 364
= 2521 690
* 1288 1
+ 2523 17
= 2524 690
imp 2525 204
imp 2522 2526
imp 2520 2527
all 2528
all 2529
s 929
= 562 2531
imp 2532 89
all 2533
imp 2534 89
* 2081 5
+ 2536 112
= 2537 929
* 2081 1
+ 2539 17
= 2540 929
imp 2541 204
imp 2538 2542
imp 2535 2543
all 2544
all 2545
all 2546
= 569 996
= 572 996
imp 2549 204
imp 2548 2550
imp 567 2551
all 2552
all 2553
all 2554
all 2555
spec 581 364 770
spec 2556 127 2557
spec 2547 17 2558
spec 2530 112 2559
spec 2516 1 2560
spec 2503 5 2561
mp 2492 2562 770
mp 573 2563 770
mp 570 2564 770
mp 108 2488 2565
= 1078 1079
imp 2567 89
all 2568
imp 2569 89
= 2477 512
= 2481 512
imp 2572 264
imp 2571 2573
imp 2570 2574
= 1287 1288
imp 2576 89
all 2577
imp 2578 89
+ 1080 364
= 2580 519
+ 2510 127
= 2582 519
imp 2583 204
imp 2581 2584
imp 2579 2585
all 2586
+ 1288 1
= 2588 2081
imp 2589 89
all 2590
imp 2591 89
+ 1289 512
= 2593 690
imp 2594 2526
imp 2592 2595
all 2596
all 2597
spec 2547 112 2558
spec 2598 17 2599
spec 2587 5 2600
spec 2575 1 2601
mp 567 2602 770
mp 570 2603 770
mp 573 2604 770
mp 204 2566 2605
subst 2005 5 1 2606 2007
refl 1
law 2608
subst 2484 1 5 2607 2609
refl 2462
law 2611
subst 2483 5 1 2610 2612
= 1 2497
refl 572
law 2615
subst 2614 572 364 770 2616
subst 2479 572 2462 2613 2617
subst 2478 364 2462 2618 770
mp 2463 2475 2619
mp 2461 770 2620
intro 2621
gen 2622
mp 2460 770 2623
intro 2624
dne 2625
mp 37 770 2626
intro 2627
gen 2628
mp 590 770 2629
intro 2630
dne 2631
intro 2632
mp 598 770 770
intro 2634
intro 2635
mp 600 770 2636
intro 2637
dne 2638
mp 598 2633 2639
intro 2640
mp 287 770 770
intro 2642
intro 2643
mp 600 770 2644
intro 2645
dne 2646
mp 287 2641 2647
intro 2648
mp 601 2649 770
intro 2650
mp 591 770 770
intro 2652
intro 2653
mp 593 770 2654
intro 2655
dne 2656
mp 591 2651 2657
intro 2658
mp 586 770 770
intro 2660
intro 2661
mp 593 770 2662
intro 2663
dne 2664
mp 586 2659 2665
intro 2666
mp 594 2667 770
intro 2668
intro 2669
gen 2670
gen 2671
gen 2672
gen 2673
mp 607 2458 2674
intro 2675
s 2477
+ 2677 1
= 2678 2477
imp 2679 89
all 2680
imp 2681 89
spec 181 569 770
+ 2497 1
= 2684 2477
imp 2685 89
all 2686
imp 2687 89
= 2678 2497
imp 2689 89
all 2690
imp 2691 89
* 1079 112
+ 2693 364
s 2694
+ 2695 1
* 1079 17
+ 2697 127
= 2696 2698
imp 2699 89
all 2700
imp 2701 89
+ 2698 1
= 2703 5
imp 2704 89
all 2705
imp 2706 89
= 2696 5
imp 2708 89
all 2709
imp 2710 89
imp 2707 2711
imp 2702 2712
* 1288 127
+ 2714 512
s 2715
+ 2716 1
= 2717 17
imp 2718 89
all 2719
imp 2720 89
= 2717 5
imp 2722 89
all 2723
imp 2724 89
imp 108 2725
imp 2721 2726
all 2727
s 569
spec 125 2729 770
spec 2728 572 2730
spec 2713 569 2731
+ 2476 563
+ 2733 1
= 2734 2497
imp 2735 89
all 2736
imp 2737 89
= 2678 2733
imp 2739 89
all 2740
imp 2741 89
+ 2693 1079
= 2696 2743
imp 2744 89
all 2745
imp 2746 89
+ 2743 1
= 2748 5
imp 2749 89
all 2750
imp 2751 89
imp 2752 2711
imp 2747 2753
+ 568 561
spec 2728 2755 2730
spec 2754 572 2756
+ 2476 561
+ 2758 1
= 2759 2733
imp 2760 89
all 2761
imp 2762 89
= 2678 2758
imp 2764 89
all 2765
imp 2766 89
+ 2693 563
= 2696 2768
imp 2769 89
all 2770
imp 2771 89
+ 2768 1
= 2773 5
imp 2774 89
all 2775
imp 2776 89
imp 2777 2711
imp 2772 2778
+ 568 283
spec 2728 2780 2730
spec 2779 2755 2781
= 2729 2780
= 2677 1
imp 2784 2711
spec 110 2729 770
spec 2785 2780 2786
= 1 2758
addS 568 112
law 2789
refl 2780
law 2791
subst 2788 2780 2729 2790 2792
mp 2783 2787 2793
mp 2767 2782 2794
+ 2476 1
= 2796 2476
imp 2797 89
all 2798
imp 2799 89
+ 2693 1
= 2801 2693
imp 2802 89
all 2803
imp 2804 89
= 1078 5
imp 2806 89
all 2807
imp 2808 89
+ 2693 5
= 2773 2810
imp 2811 89
all 2812
imp 2813 89
imp 2809 2814
imp 2805 2815
+ 2714 1
= 2817 2714
imp 2818 89
all 2819
imp 2820 89
+ 2714 17
+ 2822 1
+ 2714 5
= 2823 2824
imp 2825 89
all 2826
imp 2827 89
imp 108 2828
imp 2821 2829
all 2830
* 2081 364
+ 2832 1
= 2833 112
imp 2834 89
all 2835
imp 2836 89
+ 2832 17
+ 2838 1
= 2839 135
imp 2840 89
all 2841
imp 2842 89
imp 108 2843
imp 2837 2844
all 2845
all 2846
spec 144 568 770
spec 2847 568 2848
spec 2831 283 2849
spec 2816 561 2850
spec 92 568 770
mp 2800 2851 2852
mp 567 2853 770
mp 2763 2795 2854
mp 2742 2757 2855
+ 904 1
= 2857 2497
imp 2858 89
all 2859
imp 2860 89
= 2734 904
imp 2862 89
all 2863
imp 2864 89
= 2748 2697
imp 2866 89
all 2867
imp 2868 89
+ 2697 1
= 2870 5
imp 2871 89
all 2872
imp 2873 89
imp 2874 2752
imp 2869 2875
+ 2714 1288
+ 2877 1
= 2878 17
imp 2879 89
all 2880
imp 2881 89
= 2878 5
imp 2883 89
all 2884
imp 2885 89
imp 108 2886
imp 2882 2887
all 2888
spec 125 2755 770
spec 2889 571 2890
spec 2876 572 2891
* 563 168
+ 2893 1
= 2894 904
imp 2895 89
all 2896
imp 2897 89
= 2734 2893
imp 2899 89
all 2900
imp 2901 89
* 1079 283
= 2748 2903
imp 2904 89
all 2905
imp 2906 89
+ 2903 1
= 2908 5
imp 2909 89
all 2910
imp 2911 89
imp 2912 2752
imp 2907 2913
* 561 6
spec 2889 2915 2890
spec 2914 571 2916
= 2755 2915
= 2733 1
imp 2919 2752
spec 110 2755 770
spec 2920 2915 2921
= 1 2893
mulS 561 5
law 2924
refl 2915
law 2926
subst 2923 2915 2755 2925 2927
mp 2918 2922 2928
mp 2902 2917 2929
= 1078 563
imp 2931 89
all 2932
imp 2933 89
= 1287 1079
imp 2935 89
all 2936
imp 2937 89
= 2908 1080
imp 2939 89
all 2940
imp 2941 89
imp 1559 2942
imp 2938 2943
= 2588 1288
imp 2945 89
all 2946
imp 2947 89
* 1288 17
+ 2949 1
= 2950 1289
imp 2951 89
all 2952
imp 2953 89
imp 108 2954
imp 2948 2955
all 2956
+ 2081 1
= 2958 112
imp 2959 89
all 2960
imp 2961 89
* 2081 17
+ 2963 1
= 2964 148
imp 2965 89
all 2966
imp 2967 89
imp 108 2968
imp 2962 2969
all 2970
all 2971
spec 157 561 770
spec 2972 561 2973
spec 2957 6 2974
spec 2944 1 2975
spec 92 561 770
mp 2934 2976 2977
mp 186 2978 770
mp 2898 2930 2979
mp 2865 2892 2980
= 572 572
spec 2859 17 770
mp 2982 2983 2616
intro 2984
mp 2861 2981 2985
mp 2738 2856 2986
mp 2692 2732 2987
= 572 569
= 2497 1
imp 2990 2707
spec 110 572 770
spec 2991 569 2992
= 1 2477
refl 569
law 2995
subst 2994 569 364 770 2996
subst 2990 364 569 2997 770
mp 2989 2993 2998
mp 2688 2988 2999
mp 2682 2683 3000
intro 3001
imp 204 89
spec 559 1 770
spec 558 5 3004
mp 3003 3005 770
mp 186 3002 3006
intro 3007
dne 3008
intro 3009
intro 3010
intro 3011
gen 3012
gen 3013
gen 3014
gen 3015
gen 3016
gen 3017
mp 582 2676 3018
intro 3019
imp 2484 89
spec 210 1 770
spec 209 5 3022
imp 272 264
spec 206 5 770
spec 3024 1 3025
mp 200 3026 770
mp 204 3023 3027
imp 1971 121
spec 110 5 770
spec 3029 1 3030
subst 2484 1 5 770 2609
mp 104 3031 3032
mp 108 770 3033
intro 3034
mp 3021 3028 3035
intro 3036
gen 3037
gen 3038
mp 560 3020 3039
intro 3040
+ 5 317
= 3042 127
spec 1795 317 770
* 5 428
+ 17 3045
= 3046 1
= 25 42
spec 15 5 770
spec 3048 317 3049
subst 3047 318 127 2433 3050
mp 3043 3044 3051
intro 3052
mp 1797 770 3053
intro 3054
gen 3055
mp 321 2425 3056
intro 3057
dne 3058
intro 3059
gen 3060
gen 3061
gen 3062
gen 3063
mp 557 3041 3064
intro 3065
= 7 127
imp 3067 89
all 3068
imp 3069 89
* 6 364
s 3071
* 3072 1
* 1633 17
s 3074
= 3073 3075
imp 3076 89
all 3077
imp 3078 89
imp 3070 3079
all 3080
imp 3081 89
all 3082
imp 204 368
imp 229 3084
all 3085
* 6 512
s 3087
* 3088 1
* 797 17
s 3090
= 3089 3091
imp 3092 89
all 3093
imp 3094 89
imp 423 3095
all 3096
imp 3097 89
all 3098
imp 3099 89
imp 3086 3100
imp 359 3101
spec 442 17 770
spec 3102 5 3103
mp 493 3104 770
mp 500 3105 770
+ 1638 112
= 5 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 2288 3112
imp 3113 89
imp 699 1224
imp 683 3115
all 3116
all 3117
imp 3118 89
imp 3114 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
s 2427
* 427 364
+ 3126 17
* 3125 3127
+ 364 3128
= 3129 462
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 460 3134
imp 3135 89
* 1664 112
s 3137
* 1663 519
+ 3139 127
* 3138 3140
+ 519 3141
= 3142 521
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 518 3147
imp 3148 89
imp 528 3149
imp 511 3150
all 3151
all 3152
imp 3153 89
imp 3136 3154
imp 3155 89
s 308
* 302 127
+ 3158 5
* 3157 3159
+ 127 3160
spec 3122 3161 770
= 25 427
imp 3163 89
all 3164
imp 3165 89
imp 121 1980
spec 175 5 770
spec 3167 302 3168
= 128 427
imp 3170 89
all 3171
imp 3172 89
= 25 127
imp 3174 89
all 3175
imp 3176 89
= 113 364
imp 3178 89
all 3179
imp 3180 89
imp 962 121
imp 3181 3182
= 128 17
imp 3184 89
all 3185
imp 3186 89
imp 108 635
imp 3187 3188
all 3189
spec 125 5 770
spec 3190 112 3191
spec 3183 302 3192
mp 3177 3193 770
* 51 127
+ 3195 1
= 3196 427
imp 3197 89
all 3198
imp 3199 89
= 128 3195
imp 3201 89
all 3202
imp 3203 89
* 51 364
= 958 3205
imp 3206 89
all 3207
imp 3208 89
+ 3205 1
= 3210 5
imp 3211 89
all 3212
imp 3213 89
imp 3214 962
imp 3209 3215
= 970 17
imp 3217 89
all 3218
imp 3219 89
imp 108 974
imp 3220 3221
all 3222
* 51 112
spec 125 112 770
spec 3223 3224 3225
spec 3216 302 3226
= 112 3224
imp 2078 962
spec 110 112 770
spec 3229 3224 3230
= 1 3195
spec 56 112 770
refl 3224
law 3234
subst 3232 3224 112 3233 3235
mp 3228 3231 3236
mp 3204 3227 3237
= 128 127
imp 3239 89
all 3240
imp 3241 89
= 216 283
imp 3243 89
all 3244
imp 3245 89
= 216 561
imp 3247 89
all 3248
imp 3249 89
= 3210 568
imp 3251 89
all 3252
imp 3253 89
imp 962 3254
imp 3250 3255
= 216 563
imp 3257 89
all 3258
imp 3259 89
* 51 17
+ 3261 1
= 3262 904
imp 3263 89
all 3264
imp 3265 89
imp 108 3266
imp 3260 3267
all 3268
= 3262 148
imp 3270 89
all 3271
imp 3272 89
imp 108 3273
imp 493 3274
all 3275
all 3276
spec 157 51 770
spec 3277 168 3278
spec 3269 112 3279
spec 3256 112 3280
spec 220 17 770
mp 3246 3281 3282
spec 92 112 770
mp 3242 3283 3284
mp 3200 3238 3285
mp 3173 3194 3286
mp 3166 3169 3287
mp 460 770 3288
* 1 3159
+ 3290 127
* 3291 303
+ 3292 5
= 3161 3293
spec 3131 3291 770
s 470
* 3296 3127
+ 364 3297
* 1 3127
+ 3299 364
* 3300 428
+ 3301 17
= 3298 3302
s 2289
* 1632 512
+ 3305 5
* 3304 3306
+ 512 3307
* 1 3306
+ 3309 512
* 3310 1633
+ 3311 5
= 3308 3312
all 3313
s 2312
* 1663 17
+ 3316 5
* 3315 3317
+ 17 3318
* 1 3317
+ 3320 17
* 3321 1664
+ 3322 5
= 3319 3323
all 3324
all 3325
spec 455 302 770
spec 3326 127 3327
spec 3314 5 3328
spec 3303 1 3329
mp 3294 3295 3330
intro 3331
mp 3133 3289 3332
intro 3333
mp 3136 770 3334
= 2367 3141
imp 3336 89
all 3337
imp 3338 89
= 690 1719
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 1717 3344
imp 3345 89
* 1713 1
= 3347 5
imp 3348 89
all 3349
imp 3350 89
+ 690 5
= 3352 1719
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 1717 3357
imp 3358 89
imp 3351 3359
imp 3346 3360
+ 3305 112
* 3075 3362
* 561 690
s 3364
= 169 3365
imp 3366 89
all 3367
imp 3368 89
* 1 3365
+ 3370 17
= 929 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3369 3376
imp 3377 89
* 3365 1
= 3379 5
imp 3380 89
all 3381
imp 3382 89
+ 929 5
= 3384 3371
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3369 3389
imp 3390 89
imp 3383 3391
imp 3378 3392
all 3393
= 169 1380
imp 3395 89
all 3396
imp 3397 89
+ 1385 17
= 996 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3398 3404
imp 3405 89
* 1380 1
= 3407 5
imp 3408 89
all 3409
imp 3410 89
+ 996 5
= 3412 3399
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3398 3417
imp 3418 89
imp 3411 3419
imp 3406 3420
all 3421
all 3422
= 1022 462
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 460 3428
imp 3429 89
+ 1022 5
= 3431 462
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 460 3436
imp 3437 89
imp 474 3438
imp 3430 3439
all 3440
all 3441
all 3442
spec 488 512 770
spec 3443 364 3444
spec 3423 5 3445
spec 3394 1 3446
spec 3361 3363 3447
mp 528 3448 770
= 2367 3138
imp 3450 89
all 3451
imp 3452 89
* 1079 519
s 3454
* 3455 127
s 3456
= 3347 3457
imp 3458 89
all 3459
imp 3460 89
* 3457 5
= 3347 3462
imp 3463 89
all 3464
imp 3465 89
imp 3461 3466
= 3379 17
imp 3468 89
all 3469
imp 3470 89
= 3379 69
imp 3472 89
all 3473
imp 3474 89
imp 3471 3475
all 3476
spec 249 3072 770
spec 3477 3075 3478
spec 3467 3362 3479
= 7 512
imp 3481 89
all 3482
imp 3483 89
* 6 519
s 3485
* 3486 1
= 3487 3457
imp 3488 89
all 3489
imp 3490 89
imp 3484 3491
spec 3492 5 770
mp 511 3493 770
mp 3453 3480 3494
mp 3339 3449 3495
intro 3496
intro 3497
gen 3498
gen 3499
mp 3153 3335 3500
intro 3501
mp 3156 3162 3502
intro 3503
mp 3124 770 3504
intro 3505
gen 3506
mp 3083 3106 3507
intro 3508
dne 3509
intro 3510
intro 3511
intro 3512
gen 3513
gen 3514
gen 3515
gen 3516
mp 552 3066 3517
intro 3518
mp 460 770 770
intro 3520
intro 3521
mp 468 770 3522
intro 3523
dne 3524
mp 460 770 3525
mp 466 770 770
intro 3527
intro 3528
mp 468 770 3529
intro 3530
dne 3531
+ 512 17
= 3533 3107
imp 3534 89
all 3535
imp 3536 89
= 2289 17
imp 3538 89
all 3539
+ 519 112
+ 1669 127
= 3541 3542
imp 3543 89
all 3544
imp 3545 89
* 8 1633
+ 3547 112
= 3533 3548
spec 3544 8 770
* 18 1664
+ 3551 127
= 1278 3552
* 5 1633
+ 3554 112
= 1 519
refl 512
law 3557
subst 3556 512 3555 770 3558
* 17 1664
+ 3560 127
+ 3561 1
= 3562 3552
= 1 112
* 1664 5
= 1 3565
refl 2289
law 3567
subst 3566 2289 17 770 3568
refl 17
law 3570
subst 3564 17 2289 3569 3571
+ 3561 3565
= 3573 1
* 127 364
* 1 3575
* 1 364
* 5 3575
* 5 364
+ 3579 112
+ 3578 3580
+ 5 3581
+ 3577 3582
+ 3576 3583
+ 1 3584
= 1 3552
= 3552 1
+ 3578 3579
+ 5 3588
+ 3577 3589
+ 3576 3590
+ 1 3591
+ 3592 112
* 364 512
* 5 3594
* 5 512
* 17 3594
* 17 512
+ 3597 3598
+ 17 3599
+ 3596 3600
+ 3595 3601
+ 5 3602
+ 3603 127
= 3604 1
+ 3591 112
+ 1 3606
+ 3602 127
+ 5 3608
= 3609 8
= 3608 1
+ 3590 112
+ 3576 3612
+ 3601 127
+ 3595 3614
+ 3595 1
= 3615 3616
= 3614 1
+ 3589 112
+ 3577 3619
+ 3600 127
+ 3596 3621
+ 3596 1
= 3622 3623
= 3621 1
+ 3588 112
+ 5 3626
+ 3599 127
+ 17 3628
= 3629 25
+ 3599 1
+ 3598 1
+ 3597 3632
= 3631 3633
* 512 519
* 112 3635
+ 3636 5
+ 3637 1
+ 3636 8
= 3638 3639
all 3640
spec 23 3578 770
spec 3641 3579 3642
spec 3634 112 3643
refl 3627
law 3645
subst 3630 3626 3581 3644 3646
+ 3600 1
+ 17 3631
= 3648 3649
+ 112 8
= 159 3651
all 3652
spec 23 5 770
spec 3653 3588 3654
spec 3650 112 3655
subst 3625 3627 3582 3647 3656
refl 3620
law 3658
subst 3624 3619 3582 3657 3659
+ 3601 1
+ 3596 3648
= 3661 3662
* 17 519
+ 3664 5
+ 3665 1
+ 3664 8
= 3666 3667
all 3668
spec 23 3577 770
spec 3669 3589 3670
spec 3663 112 3671
subst 3618 3620 3583 3660 3672
refl 3613
law 3674
subst 3617 3612 3583 3673 3675
+ 3602 1
+ 3595 3661
= 3677 3678
* 17 3635
+ 3680 5
+ 3681 1
+ 3680 8
= 3682 3683
all 3684
spec 23 3576 770
spec 3685 3590 3686
spec 3679 112 3687
subst 3611 3613 3584 3676 3688
refl 3607
law 3690
subst 3610 3606 3584 3689 3691
+ 3603 1
+ 5 3677
= 3693 3694
spec 23 1 770
spec 22 3591 3696
spec 3695 112 3697
subst 3605 3607 3585 3692 3698
= 3552 2464
= 3551 1
+ 3575 364
+ 51 3702
* 13 3703
+ 5 17
+ 3594 512
+ 51 3706
* 3705 3707
= 3708 1
+ 3576 3577
+ 1 3710
+ 3711 3589
+ 3595 3596
+ 5 3713
+ 3714 3600
= 3715 1
+ 3710 3589
+ 1 3717
+ 3713 3600
+ 5 3719
= 3720 8
+ 3713 1
+ 3595 3623
= 3722 3723
spec 3685 3577 3686
spec 3724 3589 3725
refl 3718
law 3727
subst 3721 3717 3591 3726 3728
+ 3714 1
+ 5 3722
= 3730 3731
spec 22 3710 3696
spec 3732 3589 3733
subst 3716 3718 3592 3729 3734
* 1 3703
* 5 3703
+ 3736 3737
* 5 3707
* 17 3707
+ 3739 3740
= 3741 1
+ 3711 3737
+ 3714 3740
= 3744 3730
= 3740 1
* 5 51
* 5 3702
+ 3747 3748
* 17 51
* 17 3706
+ 3750 3751
= 3752 1
+ 5 3748
+ 17 3751
= 3755 25
+ 3594 1
* 17 3757
+ 3597 70
= 3758 3759
* 112 8
+ 148 238
= 3761 3762
all 3763
spec 74 5 770
spec 3764 3575 3765
spec 3760 364 3766
refl 3754
law 3768
subst 3756 3748 3588 3767 3769
+ 1 3751
= 3752 3771
spec 53 5 770
refl 3749
law 3774
subst 3772 3747 5 3773 3775
subst 3753 3754 3589 3770 3776
* 17 216
+ 3750 70
= 3778 3779
spec 3764 51 3765
spec 3780 3702 3781
subst 3746 3749 3589 3777 3782
refl 3743
law 3784
subst 3745 3737 3589 3783 3785
+ 1 3740
= 3741 3787
= 3739 1
* 1 3702
+ 52 3790
* 5 3706
+ 3747 3792
= 3793 1
+ 1 3790
+ 5 3792
= 3796 8
* 5 3757
+ 3595 59
= 3798 3799
spec 74 1 770
spec 73 3575 3801
spec 3800 364 3802
refl 3795
law 3804
subst 3797 3790 3710 3803 3805
+ 1 3792
= 3793 3807
spec 53 1 770
refl 3791
law 3810
subst 3808 52 1 3809 3811
subst 3794 3795 3711 3806 3812
* 5 216
+ 3747 59
= 3814 3815
spec 73 51 3801
spec 3816 3702 3817
subst 3789 3791 3711 3813 3818
refl 3738
law 3820
subst 3788 3736 3711 3819 3821
subst 3742 3743 3712 3786 3822
* 3705 1
+ 59 70
= 3824 3825
spec 80 1 770
spec 79 5 3827
spec 3826 3703 3828
subst 3709 3738 3712 3823 3829
subst 3709 3712 3592 3735 3830
* 13 1633
* 3705 1664
= 3833 3824
= 1664 1
+ 3702 51
+ 3706 51
= 3837 1
+ 51 364
+ 3575 3839
+ 3594 216
+ 51 3757
= 3841 3842
+ 3635 8
+ 3635 1
+ 5 3845
= 3844 3846
all 3847
spec 34 3575 770
spec 3848 51 3849
spec 3843 364 3850
+ 364 51
+ 3575 3852
+ 512 51
+ 3594 3854
= 3855 3757
+ 1 512
= 970 3857
spec 15 364 770
spec 3858 51 3859
refl 3853
law 3861
subst 3856 3852 3839 3860 3862
+ 3706 1
+ 3594 970
= 3864 3865
+ 3635 5
+ 3867 1
= 3868 3844
all 3869
spec 23 3575 770
spec 3870 364 3871
spec 3866 51 3872
subst 3838 3853 3840 3863 3873
subst 3838 3840 3703 3851 3874
s 3702
= 1 3837
+ 3702 0
s 3878
+ 3706 0
s 3880
= 3881 193
add0 3702
law 3883
refl 3879
law 3885
subst 3882 3878 3702 3884 3886
addS 3702 0
law 3888
subst 3838 3879 3876 3887 3889
refl 3836
law 3891
subst 3877 3836 3876 3890 3892
= 1664 193
= 1663 1
+ 51 127
* 3896 364
* 3839 512
= 3898 1
+ 364 3575
spec 3858 3575 3859
+ 3205 3575
* 51 512
+ 3903 3594
+ 1 3594
= 3904 3905
spec 56 364 770
refl 3902
law 3908
subst 3906 3205 364 3907 3909
* 3839 1
+ 55 817
= 3911 3912
+ 51 5
* 3914 1
+ 55 59
= 3915 3916
all 3917
spec 80 51 770
spec 3918 127 3919
spec 3913 364 3920
subst 3899 3902 3900 3910 3921
subst 3899 3900 3702 3901 3922
* 1 512
= 1663 3924
= 563 1
+ 127 51
= 958 2468
spec 15 127 770
spec 3928 51 3929
= 1 3852
= 3852 1
+ 127 0
s 3933
+ 364 0
s 3935
= 3936 193
add0 127
law 3938
refl 3934
law 3940
subst 3937 3933 127 3939 3941
addS 127 0
law 3943
subst 3932 3934 561 3942 3944
refl 3927
law 3946
subst 3931 3927 561 3945 3947
subst 3926 3927 3896 3930 3948
refl 1632
law 3950
subst 3925 561 3896 3949 3951
subst 3895 3897 3702 3923 3952
refl 1633
law 3954
subst 3894 1632 3702 3953 3955
subst 3835 3876 3836 3893 3956
subst 3835 3836 3703 3875 3957
refl 3832
law 3959
subst 3834 1633 3703 3958 3960
= 3551 1669
spec 3048 1 3049
refl 3547
law 3964
subst 3962 8 13 3963 3965
subst 3701 3832 3704 3961 3966
subst 3701 3704 3592 3831 3967
refl 3548
law 3969
subst 3700 3547 3592 3968 3970
subst 3587 3593 3585 3699 3971
subst 3586 3548 3585 3972 3970
+ 3582 3711
+ 3598 127
+ 3597 3975
+ 17 3976
+ 3977 3714
= 3978 1
+ 3577 3581
+ 3576 3980
+ 1 3981
+ 5 3982
+ 3596 3976
+ 3595 3984
+ 5 3985
+ 17 3986
= 3987 1
+ 5 3981
+ 1 3989
+ 17 3985
+ 5 3991
= 3992 8
= 3991 1
+ 5 3980
+ 3576 3995
+ 17 3984
+ 3595 3997
= 3998 3616
+ 17 3623
+ 3596 25
= 4000 4001
+ 5 113
= 3651 4003
all 4004
spec 34 5 770
spec 4005 3577 4006
spec 4002 3581 4007
refl 3996
law 4009
subst 3999 3995 3583 4008 4010
+ 17 3616
+ 3595 25
= 4012 4013
spec 4005 3576 4006
spec 4014 3980 4015
subst 3994 3996 3584 4011 4016
refl 3990
law 4018
subst 3993 3989 3584 4017 4019
spec 4005 1 4006
spec 32 3981 4021
subst 3988 3990 3585 4020 4022
+ 3581 3711
+ 5 4024
+ 3976 3714
+ 17 4026
= 4027 25
= 4026 1
+ 3577 3580
+ 3576 4030
+ 1 4031
+ 3578 4032
+ 3596 3975
+ 3595 4034
+ 5 4035
+ 3597 4036
= 4037 1
+ 3578 4031
+ 1 4039
+ 3597 4035
+ 5 4041
= 4042 8
= 4041 1
+ 3578 4030
+ 3576 4045
+ 3597 4034
+ 3595 4047
= 4048 3616
+ 3597 3623
+ 3597 1
+ 3596 4051
= 4050 4052
+ 3636 1
+ 5 4054
= 3639 4055
all 4056
spec 34 3578 770
spec 4057 3577 4058
spec 4053 3580 4059
refl 4046
law 4061
subst 4049 4045 3980 4060 4062
+ 3597 3616
+ 3595 4051
= 4064 4065
spec 4057 3576 4058
spec 4066 4030 4067
subst 4044 4046 3981 4063 4068
refl 4040
law 4070
subst 4043 4039 3981 4069 4071
+ 3597 8
+ 5 4051
= 4073 4074
spec 4057 1 4058
spec 4075 4031 4076
subst 4038 4040 3982 4072 4077
+ 3580 3711
+ 3578 4079
+ 3975 3714
+ 3597 4081
= 4082 4051
= 4081 1
+ 3577 112
+ 3576 4085
+ 1 4086
+ 3579 4087
+ 3596 127
+ 3595 4089
+ 5 4090
+ 3598 4091
= 4092 1
+ 3579 4086
+ 1 4094
+ 3598 4090
+ 5 4096
= 4097 8
= 4096 1
+ 3579 4085
+ 3576 4100
+ 3598 4089
+ 3595 4102
= 4103 3616
+ 3598 3623
+ 3596 3632
= 4105 4106
* 112 519
+ 4108 8
+ 4108 1
+ 5 4110
= 4109 4111
all 4112
spec 34 3579 770
spec 4113 3577 4114
spec 4107 112 4115
refl 4101
law 4117
subst 4104 4100 4030 4116 4118
+ 3598 3616
+ 3595 3632
= 4120 4121
spec 4113 3576 4114
spec 4122 4085 4123
subst 4099 4101 4031 4119 4124
refl 4095
law 4126
subst 4098 4094 4031 4125 4127
+ 3598 8
+ 5 3632
= 4129 4130
spec 4113 1 4114
spec 4131 4086 4132
subst 4093 4095 4032 4128 4133
+ 112 3711
+ 3579 4135
+ 127 3714
+ 3598 4137
= 4138 3632
= 4137 1
+ 112 3710
+ 1 4141
+ 127 3713
+ 5 4143
= 4144 8
= 4143 1
+ 112 3577
+ 3576 4147
+ 127 3596
+ 3595 4149
= 4150 3616
= 128 2464
spec 15 112 770
spec 4152 3577 4153
refl 4148
law 4155
subst 4151 4147 4085 4154 4156
+ 127 3616
+ 3595 128
= 4158 4159
+ 364 8
+ 5 958
= 4161 4162
all 4163
spec 34 112 770
spec 4164 3576 4165
spec 4160 3577 4166
subst 4146 4148 4086 4157 4167
refl 4142
law 4169
subst 4145 4141 4086 4168 4170
+ 127 8
+ 5 128
= 4172 4173
spec 4164 1 4165
spec 4174 3710 4175
subst 4140 4142 4087 4171 4176
refl 4136
law 4178
subst 4139 4135 4087 4177 4179
+ 3975 1
+ 3598 128
= 4181 4182
+ 4108 5
+ 4184 1
= 4185 4109
all 4186
spec 23 3579 770
spec 4187 112 4188
spec 4183 3711 4189
subst 4084 4136 4088 4180 4190
subst 4084 4088 4032 4134 4191
refl 4080
law 4193
subst 4083 4079 4032 4192 4194
+ 3976 1
+ 3597 4181
= 4196 4197
spec 3641 3580 3642
spec 4198 3711 4199
subst 4029 4080 4033 4195 4200
subst 4029 4033 3982 4078 4201
refl 4025
law 4203
subst 4028 4024 3982 4202 4204
+ 3977 1
+ 17 4196
= 4206 4207
spec 3653 3581 3654
spec 4208 3711 4209
subst 3979 4025 3983 4205 4210
subst 3979 3983 3585 4023 4211
+ 3582 2289
+ 3977 3565
= 4214 4206
= 3565 1
* 3703 1
* 3707 5
= 4218 1
* 3702 1
+ 55 4220
* 51 5
* 3706 5
+ 4222 4223
= 4224 1
+ 1 4220
+ 5 4223
= 4227 8
= 4223 1
* 3575 1
+ 4230 817
* 3594 5
* 512 5
+ 4232 4233
= 4234 1
+ 3576 817
+ 3595 4233
= 4237 3616
= 740 3924
spec 66 364 770
spec 4239 1 4240
refl 4236
law 4242
subst 4238 817 3577 4241 4243
+ 1 4233
= 4234 4245
= 4232 1
* 127 3577
* 364 3596
= 4249 1
* 1 127
* 4251 364
* 3579 1
* 5 817
= 4253 4254
spec 86 1 770
spec 85 127 4256
spec 4255 364 4257
* 777 364
* 364 5
* 4260 512
= 4261 3924
= 817 3577
spec 66 127 770
spec 4263 1 4264
refl 4259
law 4266
subst 4262 777 4251 4265 4267
= 1 4261
* 4260 1
* 364 59
= 4270 4271
* 4233 1
* 512 59
= 4273 4274
all 4275
spec 86 127 770
spec 4276 1 4277
spec 4272 364 4278
subst 4269 4259 4248 4279 4267
subst 4250 4259 4252 4268 4280
subst 4250 4252 3576 4258 4281
* 127 817
* 364 4233
= 4284 817
refl 4283
law 4286
subst 4285 817 3577 4241 4287
* 3594 1
* 364 740
= 4289 4290
spec 4276 364 4277
spec 4291 1 4292
subst 4247 4283 4248 4288 4293
subst 4247 4248 3576 4282 4294
refl 4231
law 4296
subst 4246 4230 3576 4295 4297
subst 4235 4236 3710 4244 4298
* 3706 1
+ 4289 740
= 4300 4301
* 3867 1
* 3635 1
+ 4304 59
= 4303 4305
all 4306
spec 80 3575 770
spec 4307 364 4308
spec 4302 1 4309
subst 4229 4231 3710 4299 4310
refl 4226
law 4312
subst 4228 4220 3710 4311 4313
+ 1 4223
= 4224 4315
spec 56 1 770
refl 4221
law 4318
subst 4316 55 1 4317 4319
subst 4225 4226 3711 4314 4320
* 3707 1
+ 55 4300
= 4322 4323
spec 3918 3702 3919
spec 4324 1 4325
subst 4219 4221 3711 4321 4326
= 3565 64
subst 4328 1633 3703 3958 3568
subst 4216 4217 3711 4327 4329
refl 4213
law 4331
subst 4215 2289 3711 4330 4332
+ 1 3565
= 3573 4334
= 3561 1
= 3561 2464
= 3560 1
= 3560 70
refl 3554
law 4340
subst 4339 1633 3703 3958 4341
subst 4338 3737 3589 3783 4342
refl 3555
law 4344
subst 4337 3554 3589 4343 4345
subst 4336 3619 3582 3657 4346
+ 3555 2289
refl 4348
law 4349
subst 4335 3555 3582 4347 4350
subst 3574 4213 3974 4333 4351
subst 3574 3974 3585 4212 4352
subst 3574 3585 3548 3973 4353
subst 3563 2289 17 3572 4354
subst 3553 3555 512 3559 4355
mp 3549 3550 4356
intro 4357
mp 3546 770 4358
intro 4359
gen 4360
mp 3540 770 4361
intro 4362
dne 4363
mp 3537 770 4364
intro 4365
gen 4366
mp 465 3532 4367
intro 4368
dne 4369
mp 479 3526 4370
intro 4371
intro 4372
intro 4373
gen 4374
gen 4375
gen 4376
gen 4377
gen 4378
mp 489 3519 4379
intro 4380
* 127 112
+ 4382 17
* 666 4383
+ 112 4384
= 4385 1
* 5 112
* 1 4387
* 17 112
* 1 4389
* 112 112
* 17 4391
* 1 4392
+ 17 4389
+ 5 4394
+ 4393 4395
+ 4390 4396
+ 4388 4397
+ 64 4398
* 5 4383
+ 4400 112
* 4401 561
+ 4402 17
= 1 4403
= 4403 1
+ 4393 4394
+ 4390 4406
+ 4388 4407
+ 64 4408
+ 4409 5
* 5 17
* 17 127
* 5 4412
* 112 127
* 5 4414
* 127 127
* 112 4416
* 5 4417
+ 112 4414
+ 4418 4419
+ 4415 4420
+ 4413 4421
+ 4411 4422
+ 4423 17
= 4424 1
+ 4408 5
+ 64 4426
+ 4422 17
+ 4411 4428
+ 4411 1
= 4429 4430
= 4428 1
+ 4407 5
+ 4388 4433
+ 4421 17
+ 4413 4435
+ 4413 1
= 4436 4437
= 4435 1
+ 4406 5
+ 4390 4440
+ 4420 17
+ 4415 4442
+ 4415 1
= 4443 4444
= 4442 1
+ 4394 5
+ 4393 4447
+ 4419 17
+ 4418 4449
+ 4418 1
= 4450 4451
= 4449 1
+ 5 4389
+ 17 4454
+ 112 25
+ 17 113
= 4456 4457
all 4174
spec 34 17 770
spec 4459 5 4460
spec 4458 4389 4461
+ 4389 5
+ 17 4463
+ 4414 17
+ 112 4465
= 4466 113
+ 4414 1
+ 1 4414
= 4468 4469
spec 15 4389 770
spec 4470 5 4471
refl 4464
law 4473
subst 4467 4463 4454 4472 4474
+ 4419 1
+ 112 4468
= 4476 4477
+ 1065 1
= 4479 4172
all 4480
spec 23 17 770
spec 4481 4389 4482
spec 4478 5 4483
subst 4453 4464 4455 4475 4484
subst 4453 4455 4395 4462 4485
refl 4448
law 4487
subst 4452 4447 4395 4486 4488
+ 4420 1
+ 4418 4476
= 4490 4491
* 364 364
* 127 4493
* 17 4494
+ 4495 5
+ 4496 1
+ 4495 8
= 4497 4498
all 4499
spec 23 4393 770
spec 4500 4394 4501
spec 4492 5 4502
subst 4446 4448 4396 4489 4503
refl 4441
law 4505
subst 4445 4440 4396 4504 4506
+ 4421 1
+ 4415 4490
= 4508 4509
* 17 3575
+ 4511 5
+ 4512 1
+ 4511 8
= 4513 4514
all 4515
spec 23 4390 770
spec 4516 4406 4517
spec 4510 5 4518
subst 4439 4441 4397 4507 4519
refl 4434
law 4521
subst 4438 4433 4397 4520 4522
+ 4422 1
+ 4413 4508
= 4524 4525
* 112 364
* 17 4527
+ 4528 5
+ 4529 1
+ 4528 8
= 4530 4531
all 4532
spec 23 4388 770
spec 4533 4407 4534
spec 4526 5 4535
subst 4432 4434 4398 4523 4536
refl 4427
law 4538
subst 4431 4426 4398 4537 4539
+ 4423 1
+ 4411 4524
= 4541 4542
+ 4463 1
+ 4389 8
= 4544 4545
all 4546
spec 23 64 770
spec 4547 4408 4548
spec 4543 5 4549
subst 4425 4427 4399 4540 4550
= 4403 42
= 4402 1
+ 4390 17
+ 64 4554
+ 51 112
* 4555 4556
+ 4415 112
+ 4411 4558
* 4559 3896
= 4560 1
+ 64 4388
+ 4562 4407
+ 4411 4413
+ 4564 1
+ 4411 4437
= 4565 4566
spec 4547 4388 4548
spec 4567 4407 4568
* 64 4556
* 4554 4556
+ 4570 4571
* 4411 3896
* 4558 3896
+ 4573 4574
= 4575 1
+ 4562 4571
+ 4564 4574
= 4578 4565
= 4574 1
+ 4390 4393
+ 4581 4394
+ 4415 4418
+ 4583 1
+ 4415 4451
= 4584 4585
spec 4516 4393 4517
spec 4586 4394 4587
* 4390 4556
* 17 4556
+ 4589 4590
* 4415 3896
* 112 3896
+ 4592 4593
= 4594 1
+ 4581 4590
+ 4583 4593
= 4597 4584
= 4593 1
+ 3750 4389
* 112 51
+ 4601 4414
= 4602 4469
spec 53 17 770
refl 4600
law 4605
subst 4603 3750 17 4604 4606
* 112 216
+ 4601 238
= 4608 4609
* 127 8
* 127 5
+ 4612 777
= 4611 4613
all 4614
spec 74 17 770
spec 4615 51 4616
spec 4610 112 4617
subst 4599 4600 4394 4607 4618
refl 4596
law 4620
subst 4598 4590 4394 4619 4621
+ 1 4593
= 4594 4623
= 4592 1
* 4390 51
* 4390 112
+ 4626 4627
* 4415 51
* 4415 127
+ 4629 4630
= 4631 1
+ 4390 4627
+ 4415 4630
= 4634 4444
= 4630 1
* 4389 112
* 1 4637
* 4414 127
* 5 4639
= 4640 59
* 4414 1
* 112 777
= 4642 4643
* 4612 1
* 127 59
= 4645 4646
all 4647
spec 86 17 770
spec 4648 112 4649
spec 4644 112 4650
refl 4638
law 4652
subst 4641 4637 4392 4651 4653
* 4415 1
* 5 4642
= 4655 4656
spec 85 4389 4256
spec 4657 112 4658
subst 4636 4638 4393 4654 4659
refl 4633
law 4661
subst 4635 4627 4393 4660 4662
+ 1 4630
= 4631 4664
spec 53 4390 770
refl 4628
law 4667
subst 4665 4626 4390 4666 4668
subst 4632 4633 4581 4663 4669
* 4415 216
+ 4629 4655
= 4671 4672
* 4511 8
* 4511 5
* 4511 1
+ 4675 4676
= 4674 4677
all 4678
spec 74 4390 770
spec 4679 51 4680
spec 4673 112 4681
subst 4625 4628 4581 4670 4682
refl 4591
law 4684
subst 4624 4589 4581 4683 4685
subst 4595 4596 4582 4622 4686
* 4558 1
+ 4655 238
= 4688 4689
* 4512 1
+ 4676 59
= 4691 4692
all 4693
spec 80 4390 770
spec 4694 17 4695
spec 4690 4556 4696
subst 4580 4591 4582 4687 4697
subst 4580 4582 4407 4588 4698
refl 4577
law 4700
subst 4579 4571 4407 4699 4701
+ 1 4574
= 4575 4703
= 4573 1
* 64 51
* 64 112
+ 4706 4707
* 4411 51
* 4411 127
+ 4709 4710
= 4711 1
+ 64 4707
+ 4411 4710
= 4714 4430
* 4411 1
* 5 70
= 4716 4717
spec 85 5 4256
spec 4718 112 4719
refl 4713
law 4721
subst 4715 4707 4388 4720 4722
+ 1 4710
= 4711 4724
spec 53 64 770
refl 4708
law 4727
subst 4725 4706 64 4726 4728
subst 4712 4713 4562 4723 4729
* 4411 216
+ 4709 4716
= 4731 4732
* 4389 8
* 4389 5
* 4389 1
+ 4735 4736
= 4734 4737
all 4738
spec 74 64 770
spec 4739 51 4740
spec 4733 112 4741
subst 4705 4708 4562 4730 4742
refl 4572
law 4744
subst 4704 4570 4562 4743 4745
subst 4576 4577 4563 4702 4746
* 4559 1
+ 4716 4688
= 4748 4749
* 4463 1
+ 4736 59
= 4751 4752
all 4753
spec 80 64 770
spec 4754 4554 4755
spec 4750 4556 4756
subst 4561 4572 4563 4747 4757
subst 4561 4563 4409 4569 4758
* 4555 283
* 4559 561
= 4761 4748
= 561 1
+ 112 51
spec 4152 51 4153
= 1 3927
= 3927 1
+ 112 0
s 4768
= 3934 193
add0 112
law 4771
refl 4769
law 4773
subst 4770 4768 112 4772 4774
addS 112 0
law 4776
subst 4767 4769 283 4775 4777
refl 4764
law 4779
subst 4766 4764 283 4778 4780
subst 4763 4764 4556 4765 4781
refl 4760
law 4783
subst 4762 283 4556 4782 4784
* 1 561
= 4402 4786
= 4401 1
+ 64 4390
+ 4789 17
+ 4411 4415
+ 4791 1
+ 4411 4444
= 4792 4793
spec 4547 4390 4548
spec 4794 17 4795
= 4401 1278
= 4400 1
* 1 4454
* 5 25
+ 4411 59
= 4800 4801
spec 73 5 3801
spec 4802 4389 4803
= 4400 59
= 4383 1
= 4383 42
= 777 4251
spec 66 112 770
spec 4808 17 4809
refl 445
law 4811
subst 4807 348 4389 4810 4812
subst 4806 4463 4454 4472 4813
refl 448
law 4815
subst 4805 445 4454 4814 4816
subst 4798 4799 4789 4804 4817
refl 449
law 4819
subst 4797 448 4789 4818 4820
subst 4788 4790 4555 4796 4821
refl 450
law 4823
subst 4787 449 4555 4822 4824
subst 4553 4760 4557 4785 4825
subst 4553 4557 4409 4759 4826
refl 451
law 4828
subst 4552 450 4409 4827 4829
subst 4405 4410 4399 4551 4830
subst 4404 451 4399 4831 4829
+ 4393 4454
+ 4390 4833
+ 4388 4834
+ 64 4835
+ 17 4836
+ 17 4414
+ 4418 4838
+ 4415 4839
+ 4413 4840
+ 4411 4841
+ 112 4842
= 4843 1
+ 17 4835
+ 64 4845
+ 112 4841
+ 4411 4847
= 4848 4430
= 4847 1
+ 17 4834
+ 4388 4851
+ 112 4840
+ 4413 4853
= 4854 4437
= 4853 1
+ 17 4833
+ 4390 4857
+ 112 4839
+ 4415 4859
= 4860 4444
= 4859 1
+ 4393 4455
+ 112 4838
+ 4418 4864
= 4865 4451
refl 4863
law 4867
subst 4866 4455 4395 4462 4868
+ 112 4451
+ 4418 113
= 4870 4871
spec 4459 4393 4460
spec 4872 4454 4873
subst 4862 4863 4396 4869 4874
refl 4858
law 4876
subst 4861 4857 4396 4875 4877
+ 112 4444
+ 4415 113
= 4879 4880
spec 4459 4390 4460
spec 4881 4833 4882
subst 4856 4858 4397 4878 4883
refl 4852
law 4885
subst 4855 4851 4397 4884 4886
+ 112 4437
+ 4413 113
= 4888 4889
spec 4459 4388 4460
spec 4890 4834 4891
subst 4850 4852 4398 4887 4892
refl 4846
law 4894
subst 4849 4845 4398 4893 4895
+ 112 4430
+ 4411 113
= 4897 4898
spec 4459 64 4460
spec 4899 4835 4900
subst 4844 4846 4399 4896 4901
= 4385 113
= 4384 1
* 1 112
+ 1 4905
+ 51 4906
* 4907 4454
* 5 127
+ 5 4909
+ 51 4910
* 4911 4838
= 4912 1
+ 4388 4581
+ 64 4914
+ 4454 4915
+ 4413 4583
+ 4411 4917
+ 4838 4918
= 4919 1
+ 4393 4389
+ 4390 4921
+ 4388 4922
+ 64 4923
+ 5 4924
+ 4418 4414
+ 4415 4926
+ 4413 4927
+ 4411 4928
+ 17 4929
= 4930 1
+ 5 4923
+ 64 4932
+ 17 4928
+ 4411 4934
= 4935 4430
= 4934 1
+ 5 4922
+ 4388 4938
+ 17 4927
+ 4413 4940
= 4941 4437
= 4940 1
+ 5 4921
+ 4390 4944
+ 17 4926
+ 4415 4946
= 4947 4444
+ 17 4451
+ 4418 25
= 4949 4950
spec 4005 4393 4006
spec 4951 4389 4952
refl 4945
law 4954
subst 4948 4944 4833 4953 4955
+ 17 4444
+ 4415 25
= 4957 4958
spec 4005 4390 4006
spec 4959 4921 4960
subst 4943 4945 4834 4956 4961
refl 4939
law 4963
subst 4942 4938 4834 4962 4964
+ 17 4437
+ 4413 25
= 4966 4967
spec 4005 4388 4006
spec 4968 4922 4969
subst 4937 4939 4835 4965 4970
refl 4933
law 4972
subst 4936 4932 4835 4971 4973
+ 17 4430
+ 4411 25
= 4975 4976
spec 4005 64 4006
spec 4977 4923 4978
subst 4931 4933 4836 4974 4979
+ 4389 4915
+ 5 4981
+ 4414 4918
+ 17 4983
= 4984 25
= 4983 1
+ 4389 4914
+ 64 4987
+ 4414 4917
+ 4411 4989
= 4990 4430
= 4989 1
+ 4389 4581
+ 4388 4993
+ 4414 4583
+ 4413 4995
= 4996 4437
= 4995 1
+ 4389 4393
+ 4390 4999
+ 4414 4418
+ 4415 5001
= 5002 4444
spec 4470 4393 4471
refl 5000
law 5005
subst 5003 4999 4921 5004 5006
+ 4414 4444
+ 4415 4468
= 5008 5009
+ 3575 8
+ 3575 1
+ 5 5012
= 5011 5013
all 5014
spec 34 4389 770
spec 5015 4390 5016
spec 5010 4393 5017
subst 4998 5000 4922 5007 5018
refl 4994
law 5020
subst 4997 4993 4922 5019 5021
+ 4414 4437
+ 4413 4468
= 5023 5024
spec 5015 4388 5016
spec 5025 4581 5026
subst 4992 4994 4923 5022 5027
refl 4988
law 5029
subst 4991 4987 4923 5028 5030
+ 4414 4430
+ 4411 4468
= 5032 5033
spec 5015 64 5016
spec 5034 4914 5035
subst 4986 4988 4924 5031 5036
refl 4982
law 5038
subst 4985 4981 4924 5037 5039
+ 4838 1
+ 17 4468
= 5041 5042
spec 3653 4389 3654
spec 5043 4915 5044
subst 4920 4982 4925 5040 5045
subst 4920 4925 4836 4980 5046
* 51 4454
* 4906 4454
+ 5048 5049
* 51 4838
* 4910 4838
+ 5051 5052
= 5053 1
+ 4454 5049
+ 4838 5052
= 5056 5041
= 5052 1
+ 4388 4393
+ 4789 5059
+ 4413 4418
+ 4791 5061
= 5062 1
+ 4390 5059
+ 64 5064
+ 4415 5061
+ 4411 5066
= 5067 4430
+ 4415 4437
+ 4413 4444
= 5069 5070
+ 4511 1
+ 5 5072
= 4514 5073
all 5074
spec 34 4390 770
spec 5075 4388 5076
spec 5071 4393 5077
refl 5065
law 5079
subst 5068 5064 4914 5078 5080
spec 4794 5059 4795
subst 5063 5065 4915 5081 5082
* 4905 4454
+ 4799 5084
* 5 4838
* 4909 4838
+ 5086 5087
= 5088 1
+ 4789 5084
+ 4791 5087
= 5091 4792
= 5087 1
* 4905 5
* 4905 4389
+ 5094 5095
* 4909 17
* 4909 4414
+ 5097 5098
= 5099 1
+ 4388 5095
+ 4413 5098
= 5102 4437
= 5098 1
* 112 4389
* 1 5105
* 127 4414
* 5 5107
= 5108 59
= 5107 1
* 348 112
* 4382 127
= 5112 4251
refl 5111
law 5114
subst 5113 348 4389 4810 5115
= 1 5112
* 4382 1
* 127 238
= 5118 5119
all 4272
spec 86 112 770
spec 5121 17 5122
spec 5120 112 5123
subst 5117 5111 5105 5124 5115
subst 5110 5111 4637 5116 5125
subst 5110 4637 4392 4651 5126
refl 5106
law 5128
subst 5109 5105 4392 5127 5129
* 4909 1
* 5 777
= 5131 5132
spec 85 112 4256
spec 5133 4389 5134
subst 5104 5106 4393 5130 5135
refl 5101
law 5137
subst 5103 5095 4393 5136 5138
+ 1 5098
= 5099 5140
= 5097 1
* 1 148
* 5 146
= 5144 59
spec 4808 5 4809
refl 5143
law 5147
subst 5145 148 4387 5146 5148
spec 5133 5 5134
subst 5142 5143 4388 5149 5150
refl 5096
law 5152
subst 5141 5094 4388 5151 5153
subst 5100 5101 5059 5139 5154
* 4909 25
+ 5097 5131
= 5156 5157
* 17 364
* 5159 8
* 5159 5
* 5159 1
+ 5161 5162
= 5160 5163
all 5164
spec 74 4905 770
spec 5165 5 5166
spec 5158 4389 5167
subst 5093 5096 5059 5155 5168
refl 5090
law 5170
subst 5092 5084 5059 5169 5171
+ 1 5087
= 5088 5173
refl 5085
law 5175
subst 5174 4799 4789 4804 5176
subst 5089 5090 5060 5172 5177
* 4910 1
+ 59 5131
= 5179 5180
spec 79 4905 3827
spec 5181 4454 5182
subst 5058 5085 5060 5178 5183
subst 5058 5060 4915 5083 5184
refl 5055
law 5186
subst 5057 5049 4915 5185 5187
+ 1 5052
= 5053 5189
= 5051 1
* 51 4389
+ 4222 5192
* 51 4414
+ 3261 5194
= 5195 1
+ 5 5192
+ 17 5194
= 5198 25
spec 56 4389 770
refl 5197
law 5201
subst 5199 5192 4389 5200 5202
+ 1 5194
= 5195 5204
spec 56 5 770
refl 5193
law 5207
subst 5205 4222 5 5206 5208
subst 5196 5197 4454 5203 5209
* 51 25
+ 3261 55
= 5211 5212
* 51 8
+ 4222 55
= 5214 5215
all 5216
spec 74 51 770
spec 5217 5 5218
spec 5213 4389 5219
subst 5191 5193 4454 5210 5220
refl 5050
law 5222
subst 5190 5048 4454 5221 5223
subst 5054 5055 4916 5188 5224
* 4911 1
+ 55 5179
= 5226 5227
spec 3918 4906 3919
spec 5228 4454 5229
subst 4913 5050 4916 5225 5230
subst 4913 4916 4836 5047 5231
* 4907 445
* 4911 4383
= 5234 5226
refl 5233
law 5236
subst 5235 445 4454 4814 5237
* 1 4383
= 4384 5239
= 666 1
+ 4906 51
+ 4910 51
= 5243 1
+ 51 4905
+ 1 5245
+ 5 216
+ 51 8
= 5247 5248
spec 34 1 770
spec 33 51 5250
spec 5249 4905 5251
+ 4905 51
+ 1 5253
+ 4909 51
+ 5 5255
= 5256 8
+ 4909 1
+ 1 4909
= 5258 5259
spec 15 4905 770
spec 5260 51 5261
refl 5254
law 5263
subst 5257 5253 5245 5262 5264
+ 4910 1
+ 5 5258
= 5266 5267
spec 22 4905 3696
spec 5268 51 5269
subst 5244 5254 5246 5265 5270
subst 5244 5246 4907 5252 5271
s 4906
= 1 5243
+ 4906 0
s 5275
+ 4910 0
s 5277
= 5278 193
add0 4906
law 5280
refl 5276
law 5282
subst 5279 5275 4906 5281 5283
addS 4906 0
law 5285
subst 5244 5276 5273 5284 5286
refl 5242
law 5288
subst 5274 5242 5273 5287 5289
= 666 193
= 568 1
* 4556 1
* 3896 5
= 5294 1
+ 55 238
+ 4222 4612
= 5297 1
+ 1 238
+ 5 4612
= 5300 8
spec 4808 1 4809
refl 5299
law 5303
subst 5301 238 4905 5302 5304
+ 1 4612
= 5297 5306
refl 5296
law 5308
subst 5307 55 1 4317 5309
subst 5298 5299 4906 5305 5310
* 3896 1
+ 55 777
= 5312 5313
spec 3918 112 3919
spec 5314 1 5315
subst 5295 5296 4906 5311 5316
= 568 64
refl 288
law 5319
subst 5318 283 4556 4782 5320
subst 5292 5293 4906 5317 5321
refl 444
law 5323
subst 5291 288 4906 5322 5324
subst 5241 5273 5242 5290 5325
subst 5241 5242 4907 5272 5326
refl 446
law 5328
subst 5240 444 4907 5327 5329
subst 4904 5233 4908 5238 5330
subst 4904 4908 4836 5232 5331
refl 447
law 5333
subst 4903 446 4836 5332 5334
subst 4386 4837 4399 4902 5335
subst 4386 4399 451 4832 5336
gen 5337
gen 5338
gen 5339
gen 5340
mp 456 4381 5341
intro 5342
imp 423 3079
all 5344
imp 5345 89
all 5346
imp 5347 89
imp 204 5348
all 5349
spec 5349 1 770
spec 92 1 770
mp 92 5351 5352
intro 5353
imp 287 3079
all 5355
imp 5356 89
all 5357
imp 5358 89
imp 379 5359
imp 5349 5360
all 5361
= 7 0
imp 5363 89
all 5364
imp 5365 89
imp 5366 434
all 5367
imp 5368 89
all 5369
imp 5370 89
imp 97 5371
ind 5349
* 6 112
s 5374
* 5375 1
* 303 0
s 5377
= 5376 5378
imp 5379 89
all 5380
imp 5381 89
imp 5366 5382
all 5383
spec 5369 0 770
spec 181 1 770
imp 97 186
imp 1526 5387
= 665 17
imp 5389 89
all 5390
imp 5391 89
imp 108 1559
imp 5392 5393
all 5394
spec 125 193 770
spec 5395 0 5396
spec 5388 1 5397
mp 5366 5398 770
spec 97 1 770
mp 97 5399 5400
mp 180 5386 5401
intro 5402
dne 5403
intro 5404
gen 5405
mp 5384 5385 5406
intro 5407
intro 5408
mp 5372 5373 5409
spec 2248 5 2249
mp 102 5411 2251
mp 379 5412 770
mp 204 770 5413
= 7 561
imp 5415 89
all 5416
imp 5417 89
* 1664 17
s 5419
= 3089 5420
imp 5421 89
all 5422
imp 5423 89
imp 5418 5424
all 5425
imp 5426 89
all 5427
imp 5428 89
* 384 5
= 5430 3304
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
= 169 112
imp 5437 89
all 5438
imp 5439 89
= 113 112
imp 5441 89
all 5442
imp 5443 89
* 514 5
= 5445 3315
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 3070 5452
imp 3242 5453
imp 1662 5454
imp 816 5455
imp 1156 1708
imp 229 5457
all 5458
* 685 5
s 3347
= 5460 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 379 5468
imp 1797 5469
imp 5459 5470
imp 739 5471
all 5472
= 216 519
imp 5474 89
all 5475
imp 5476 89
= 59 690
imp 5478 89
all 5479
imp 5480 89
imp 363 5481
imp 229 5482
all 5483
* 924 5
* 1889 1
s 5486
= 5485 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 379 5494
imp 375 5495
imp 5484 5496
imp 5477 5497
all 5498
all 5499
spec 400 112 770
spec 5500 17 5501
spec 5473 17 5502
spec 5456 5 5503
mp 359 5504 770
mp 371 5505 770
spec 92 17 770
mp 5444 5506 5507
mp 5440 5508 770
= 7 563
imp 5510 89
all 5511
imp 5512 89
* 3455 17
s 5514
= 3487 5515
imp 5516 89
all 5517
imp 5518 89
imp 5513 5519
all 5520
imp 5521 89
all 5522
imp 5523 89
= 7 1079
imp 5525 89
all 5526
imp 5527 89
* 1991 1
* 2025 17
s 5530
= 5529 5531
imp 5532 89
all 5533
imp 5534 89
imp 5528 5535
all 5536
imp 5537 89
all 5538
imp 5539 89
* 127 5515
+ 5541 17
* 3455 5542
s 5543
= 3487 5544
imp 5545 89
all 5546
imp 5547 89
imp 5513 5548
all 5549
* 17 3304
+ 5551 1
spec 5538 5552 770
* 924 1
= 5554 5
imp 5555 89
all 5556
imp 5557 89
s 3565
* 3138 5559
* 112 5559
+ 5561 5
* 1664 5562
s 5563
= 1 5544
* 3455 1
s 5566
* 127 5567
+ 5568 1
* 3455 5569
s 5570
* 3457 5567
= 5571 5572
* 2025 1
s 5574
* 5 5575
+ 5576 1
* 2025 5577
s 5578
* 2025 5
s 5580
* 5581 5575
= 5579 5582
all 5583
spec 411 1664 770
spec 5584 112 5585
spec 5573 5 5586
refl 5564
law 5588
subst 5565 5564 5560 5587 5589
= 1 127
imp 5591 89
* 3457 5515
= 3487 5593
imp 5594 89
all 5595
imp 5596 89
* 2025 364
s 5598
= 5554 5599
imp 5600 89
all 5601
imp 5602 89
* 5599 5
= 5554 5604
imp 5605 89
all 5606
imp 5607 89
imp 5603 5608
= 3407 17
imp 5610 89
all 5611
imp 5612 89
= 3407 69
imp 5614 89
all 5615
imp 5616 89
imp 5613 5617
all 5618
* 193 512
s 5620
spec 249 5621 770
spec 5619 3138 5622
spec 5609 5559 5623
= 7 364
imp 5625 89
all 5626
imp 5627 89
= 5529 5599
imp 5629 89
all 5630
imp 5631 89
imp 3484 5632
spec 5633 1 770
spec 209 127 3022
spec 252 1 770
spec 251 127 5636
mp 5513 5637 770
mp 966 5635 5638
mp 5592 5639 770
mp 5628 5634 5640
mp 3491 5624 5641
mp 5597 770 5642
intro 5643
* 2025 112
s 5645
* 5599 5646
= 5529 5647
imp 5648 89
all 5649
imp 5650 89
subst 2484 1 127 770 2609
* 1079 690
s 5653
* 5654 1
= 5655 5
imp 5656 89
all 5657
imp 5658 89
* 5559 3138
= 1 5593
* 3457 1
* 1 3457
= 5662 5663
spec 66 3138 770
spec 5664 5559 5665
refl 5560
law 5667
subst 5661 5560 5660 5666 5668
* 563 519
s 5670
* 5671 1
= 5672 5515
imp 5673 89
all 5674
imp 5675 89
= 5655 5646
imp 5677 89
all 5678
imp 5679 89
* 5646 5
= 5655 5681
imp 5682 89
all 5683
imp 5684 89
imp 5680 5685
* 1288 929
s 5687
* 5688 1
= 5689 17
imp 5690 89
all 5691
imp 5692 89
= 5689 69
imp 5694 89
all 5695
imp 5696 89
imp 5693 5697
all 5698
* 561 512
s 5700
spec 249 5701 770
spec 5699 5559 5702
spec 5686 3138 5703
* 5701 17
= 5705 5559
spec 5674 17 770
mp 5706 5707 770
intro 5708
mp 5676 5704 5709
subst 5659 5660 5560 5669 5710
subst 5651 127 1 5652 5711
mp 5597 770 5712
intro 5713
mp 5592 5644 5714
intro 5715
dne 5716
subst 5558 5560 5564 5590 5717
intro 5718
gen 5719
mp 5550 5553 5720
intro 5721
mp 5540 770 5722
intro 5723
gen 5724
mp 5433 770 5725
intro 5726
dne 5727
mp 5524 770 5728
intro 5729
gen 5730
mp 5436 5509 5731
intro 5732
dne 5733
mp 5429 770 5734
intro 5735
gen 5736
mp 5347 5414 5737
intro 5738
dne 5739
intro 5740
intro 5741
gen 5742
mp 5362 5410 5743
mp 5350 5354 5744
intro 5745
intro 5746
gen 5747
gen 5748
mp 443 5343 5749
intro 5750
s 148
* 17 5752
+ 5753 5
* 112 5754
s 5755
= 5756 1
* 17 17
* 5 5758
* 1 5759
* 1 17
+ 5761 4411
+ 5760 5762
+ 51 5763
s 348
* 5765 5752
= 1 5766
= 5766 1
+ 51 4411
+ 51 5761
* 5769 5770
+ 51 4389
+ 51 4387
* 5772 5773
= 5774 1
+ 5760 4411
+ 5770 5776
* 5 4392
+ 5778 4389
+ 5773 5779
= 5780 1
+ 5761 5776
+ 51 5782
+ 4387 5779
+ 51 5784
= 5785 216
+ 5778 1
+ 4387 5787
+ 4387 1
+ 5778 5789
= 5788 5790
+ 4412 8
+ 4412 1
+ 5 5793
= 5792 5794
all 5795
spec 34 5761 770
spec 5796 5760 5797
spec 5791 4411 5798
refl 5783
law 5800
subst 5786 5782 5763 5799 5801
+ 5773 1
+ 51 5789
= 5803 5804
+ 3914 1
= 5806 5248
all 5807
spec 23 51 770
spec 5808 5761 5809
spec 5805 5776 5810
subst 5781 5783 5764 5802 5811
* 51 5770
* 4411 5770
+ 5813 5814
* 51 5773
* 4389 5773
+ 5816 5817
= 5818 1
+ 5770 5814
+ 5773 5817
= 5821 5803
= 5817 1
+ 4411 5760
+ 4389 1
+ 1 4389
= 5825 5826
spec 15 4411 770
spec 5827 5760 5828
* 4411 5761
+ 4709 5830
* 4389 51
* 4389 4387
+ 5832 5833
= 5834 1
+ 4411 5830
+ 4389 5833
= 5837 5825
= 5833 1
* 1 5758
* 5 5840
* 5 4391
* 17 5842
= 5843 1
* 64 5758
spec 4718 5758 4719
* 59 5758
* 69 4391
* 1 4391
= 5848 5849
= 70 5761
spec 66 5 770
spec 5851 1 5852
refl 5847
law 5854
subst 5850 59 64 5853 5855
= 1 5848
* 148 1
* 112 59
= 5858 5859
all 5860
spec 86 5 770
spec 5861 1 5862
spec 84 5758 5863
subst 5857 5847 5841 5864 5855
subst 5844 5847 5845 5856 5865
subst 5844 5845 5760 5846 5866
* 17 5761
* 5 5868
* 112 4387
* 17 5870
= 5871 70
= 5870 1
* 5761 17
* 4387 1
* 5 238
= 5875 5876
spec 85 17 4256
spec 5877 17 5878
* 70 17
* 148 112
= 5881 4905
= 238 4905
spec 66 17 770
spec 5883 1 5884
refl 5880
law 5886
subst 5882 70 5761 5885 5887
= 1 5881
spec 4648 1 4649
spec 5860 17 5890
subst 5889 5880 5868 5891 5887
subst 5873 5880 5874 5888 5892
subst 5873 5874 5840 5879 5893
refl 5869
law 5895
subst 5872 5868 5840 5894 5896
* 17 238
= 4736 5898
spec 5861 17 5862
spec 5899 5761 5900
subst 5839 5869 5841 5897 5901
subst 5839 5841 5760 5867 5902
refl 5836
law 5904
subst 5838 5830 5760 5903 5905
+ 1 5833
= 5834 5907
spec 53 4411 770
refl 5831
law 5910
subst 5908 4709 4411 5909 5911
subst 5835 5836 5824 5906 5912
* 4389 216
+ 5832 4736
= 5914 5915
* 4414 8
* 4414 5
+ 5918 4642
= 5917 5919
all 5920
spec 74 4411 770
spec 5921 51 5922
spec 5916 5761 5923
subst 5823 5831 5824 5913 5924
subst 5823 5824 5776 5829 5925
refl 5820
law 5927
subst 5822 5814 5776 5926 5928
+ 1 5817
= 5818 5930
= 5816 1
* 51 51
* 51 5761
+ 5933 5934
* 51 4387
+ 5933 5936
= 5937 1
+ 51 5934
+ 51 5936
= 5940 216
spec 56 5761 770
refl 5939
law 5943
subst 5941 5934 5761 5942 5944
+ 1 5936
= 5937 5946
spec 56 51 770
refl 5935
law 5949
subst 5947 5933 51 5948 5950
subst 5938 5939 5770 5945 5951
* 51 216
+ 5933 55
= 5953 5954
spec 5217 51 5218
spec 5955 5761 5956
subst 5932 5935 5770 5952 5957
refl 5815
law 5959
subst 5931 5813 5770 5958 5960
subst 5819 5820 5777 5929 5961
* 5772 1
+ 55 4736
= 5963 5964
spec 3918 4411 3919
spec 5965 5770 5966
subst 5775 5815 5777 5962 5967
subst 5775 5777 5764 5812 5968
* 5769 402
* 5772 5752
= 5971 5963
= 5752 1
+ 5761 51
+ 1 4387
= 5789 5975
spec 15 5761 770
spec 5976 51 5977
s 5761
+ 4387 51
= 1 5980
= 5980 1
+ 5761 0
s 5983
+ 4387 0
s 5985
= 5986 193
add0 5761
law 5988
refl 5984
law 5990
subst 5987 5983 5761 5989 5991
addS 5761 0
law 5993
subst 5982 5984 5979 5992 5994
refl 5974
law 5996
subst 5981 5974 5979 5995 5997
= 5752 193
refl 402
law 6000
subst 5999 70 5761 5885 6001
subst 5973 5979 5974 5998 6002
subst 5973 5974 5770 5978 6003
refl 5970
law 6005
subst 5972 402 5770 6004 6006
* 1 5752
= 5766 6008
= 5765 1
+ 4411 51
spec 5827 51 5828
s 4411
+ 4389 51
= 1 6014
= 6014 1
+ 4411 0
s 6017
+ 4389 0
s 6019
= 6020 193
add0 4411
law 6022
refl 6018
law 6024
subst 6021 6017 4411 6023 6025
addS 4411 0
law 6027
subst 6016 6018 6013 6026 6028
refl 6011
law 6030
subst 6015 6011 6013 6029 6031
= 5765 193
spec 5883 5 5884
refl 407
law 6035
subst 6033 69 4411 6034 6036
subst 6010 6013 6011 6032 6037
subst 6010 6011 5769 6012 6038
refl 408
law 6040
subst 6009 407 5769 6039 6041
subst 5768 5970 5771 6007 6042
subst 5768 5771 5764 5969 6043
subst 5767 408 5764 6044 6041
+ 5763 51
+ 4387 4389
+ 5778 6047
+ 6048 51
= 6049 1
+ 51 5762
+ 5760 6051
+ 5778 216
+ 51 5787
= 6053 6054
* 17 4417
+ 6056 8
+ 6056 1
+ 5 6058
= 6057 6059
all 6060
spec 34 5760 770
spec 6061 51 6062
spec 6055 5762 6063
+ 5762 51
+ 5760 6065
+ 6047 51
+ 5778 6067
= 6068 5787
= 6067 1
+ 5761 5769
+ 4387 216
= 6072 5804
spec 5796 51 5797
spec 6073 4411 6074
+ 5761 6011
+ 4387 6014
= 6077 5789
refl 6076
law 6079
subst 6078 6011 5769 6012 6080
+ 6047 1
+ 4387 5825
= 6082 6083
+ 4412 5
+ 6085 1
= 6086 5792
all 6087
spec 23 5761 770
spec 6088 4411 6089
spec 6084 51 6090
subst 6070 6076 6071 6081 6091
subst 6070 6071 6051 6075 6092
refl 6066
law 6094
subst 6069 6065 6051 6093 6095
+ 6048 1
+ 5778 6082
= 6097 6098
+ 6056 5
+ 6100 1
= 6101 6057
all 6102
spec 23 5760 770
spec 6103 5762 6104
spec 6099 51 6105
subst 6050 6066 6052 6096 6106
subst 6050 6052 5764 6064 6107
s 5763
= 1 6049
+ 5763 0
s 6111
+ 6048 0
s 6113
= 6114 193
add0 5763
law 6116
refl 6112
law 6118
subst 6115 6111 5763 6117 6119
addS 5763 0
law 6121
subst 6050 6112 6109 6120 6122
refl 6046
law 6124
subst 6110 6046 6109 6123 6125
= 5756 193
= 5755 1
* 1 4411
+ 6129 5
+ 1 6130
* 17 6131
* 5 4389
+ 6133 17
+ 5 6134
* 112 6135
= 6136 1
* 17 6130
+ 70 6138
* 112 6134
+ 148 6140
= 6141 1
+ 5761 6138
+ 4387 6140
= 6144 5789
= 6140 1
* 17 6129
+ 6147 69
* 112 6133
+ 6149 348
= 6150 1
+ 5760 69
+ 5778 348
= 6153 5787
refl 6152
law 6155
subst 6154 69 4411 6034 6156
+ 1 348
= 6150 6158
= 6149 1
* 17 4411
* 1 6161
* 5 5105
= 6163 59
= 5105 1
* 4411 17
spec 5899 17 5900
* 69 17
= 5111 4905
refl 6168
law 6170
subst 6169 69 4411 6034 6171
= 1 5111
* 348 1
* 112 70
= 6174 6175
spec 4648 5 4649
spec 6176 17 6177
subst 6173 6168 6161 6178 6171
subst 6165 6168 6166 6172 6179
subst 6165 6166 5759 6167 6180
refl 6162
law 6182
subst 6164 6161 5759 6181 6183
* 5761 4411
spec 5877 4411 5878
* 70 4411
* 148 4389
= 6188 4390
refl 6187
law 6190
subst 6189 70 5761 5885 6191
= 1 6188
spec 5860 4411 5890
subst 6193 6187 6147 6194 6191
subst 6160 6187 6185 6192 6195
subst 6160 6185 6162 6186 6196
subst 6160 6162 5760 6184 6197
refl 6148
law 6199
subst 6159 6147 5760 6198 6200
subst 6151 6152 5776 6157 6201
+ 6133 1
* 112 6203
+ 6149 238
= 6204 6205
spec 4615 6129 4616
spec 6206 5 6207
subst 6146 6148 5776 6202 6208
refl 6143
law 6210
subst 6145 6138 5776 6209 6211
+ 1 6140
= 6141 6213
refl 6139
law 6215
subst 6214 70 5761 5885 6216
subst 6142 6143 5782 6212 6217
spec 4615 1 4616
spec 3763 6130 6219
subst 6137 6139 5782 6218 6220
subst 6137 5782 5763 5799 6221
= 5755 238
= 5754 1
+ 6130 1
+ 6134 5
= 6226 1
+ 6129 13
+ 6133 8
+ 5 6203
= 6229 6230
* 17 4414
+ 6232 8
+ 6232 1
+ 5 6234
= 6233 6235
all 6236
spec 34 6129 770
spec 6237 1 6238
spec 6231 5 6239
+ 6129 8
+ 6133 18
= 6242 6203
refl 6241
law 6244
subst 6243 8 13 3963 6245
+ 6134 1
+ 6133 25
= 6247 6248
+ 6232 5
+ 6250 1
= 6251 6233
all 6252
spec 23 6129 770
spec 6253 5 6254
spec 6249 1 6255
subst 6227 6241 6228 6246 6256
subst 6227 6228 6131 6240 6257
= 5754 13
= 5753 1
* 5 5770
* 17 5773
= 6262 1
+ 5 6129
spec 3048 6129 3049
* 5 5761
+ 3747 6266
* 17 4387
+ 3750 6268
= 6269 1
+ 5 6266
+ 17 6268
= 6272 25
= 6268 1
* 64 17
spec 4718 17 4719
* 59 17
* 69 112
= 6278 4905
refl 6277
law 6280
subst 6279 59 64 5853 6281
= 1 6278
spec 84 17 5863
subst 6283 6277 6266 6284 6281
subst 6274 6277 6275 6282 6285
subst 6274 6275 6129 6276 6286
refl 6271
law 6288
subst 6273 6266 6129 6287 6289
+ 1 6268
= 6269 6291
refl 6267
law 6293
subst 6292 3747 5 3773 6294
subst 6270 6271 6264 6290 6295
spec 3780 5761 3781
subst 6263 6267 6264 6296 6297
subst 6263 6264 6130 6265 6298
= 5753 70
refl 403
law 6301
subst 6300 402 5770 6004 6302
subst 6260 6261 6130 6299 6303
refl 404
law 6305
subst 6259 403 6130 6304 6306
subst 6224 6225 6131 6258 6307
refl 405
law 6309
subst 6223 404 6131 6308 6310
subst 6128 6132 5763 6222 6311
refl 406
law 6313
subst 6127 405 5763 6312 6314
subst 5757 6109 6046 6126 6315
subst 5757 6046 5764 6108 6316
subst 5757 5764 408 6045 6317
gen 6318
gen 6319
gen 6320
mp 412 5751 6321
intro 6322
* 797 5
* 5701 1
s 6325
= 6324 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
= 58 364
imp 6334 89
all 6335
spec 1661 193 770
spec 220 1 770
mp 220 6337 6338
= 113 127
imp 6340 89
all 6341
imp 6342 89
imp 635 186
imp 720 6344
spec 5395 17 5396
spec 6345 112 6346
+ 193 5
= 6348 17
spec 421 5 770
+ 6 17
= 6351 1
+ 51 13
+ 168 5
= 1 6354
= 6354 1
+ 51 17
+ 6357 5
= 6358 1
+ 51 18
= 6360 216
refl 5248
law 6362
subst 6361 8 13 3963 6363
+ 6357 1
+ 51 25
= 6365 6366
spec 5808 5 5809
spec 6367 1 6368
subst 6359 5248 6353 6364 6369
= 6354 13
= 168 1
+ 5 51
spec 3048 51 3049
+ 17 51
= 1 6375
= 6375 1
+ 5 0
s 6378
+ 17 0
s 6380
= 6381 193
add0 5
law 6383
refl 6379
law 6385
subst 6382 6378 5 6384 6386
addS 5 0
law 6388
subst 6377 6379 6 6387 6389
refl 6373
law 6391
subst 6376 6373 6 6390 6392
subst 6372 6373 3914 6374 6393
refl 7
law 6395
subst 6371 6 3914 6394 6396
subst 6356 5806 6353 6370 6397
subst 6355 7 6353 6398 6396
+ 216 5
spec 5808 1 5809
spec 5807 5 6401
= 6351 42
= 6 1
+ 1 51
spec 15 1 770
spec 14 51 6406
= 1 6373
= 6373 1
+ 1 0
s 6410
= 6379 193
add0 1
law 6413
refl 6411
law 6415
subst 6412 6410 1 6414 6416
addS 1 0
law 6418
subst 6409 6411 193 6417 6419
refl 6405
law 6421
subst 6408 6405 193 6420 6422
subst 6404 6405 216 6407 6423
refl 6348
law 6425
subst 6403 193 216 6424 6426
subst 6352 6400 6353 6402 6427
subst 6352 6353 7 6399 6428
subst 6352 7 17 770 6429
mp 6349 6350 6430
intro 6431
mp 423 6347 6432
mp 6343 6433 770
mp 3070 6339 6434
* 1823 5
s 5672
= 6436 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
* 797 1
* 796 796
* 796 6446
s 6447
= 6445 6448
imp 6449 89
all 6450
= 216 796
imp 6452 89
all 6453
imp 6454 89
spec 346 380 770
= 216 568
imp 6457 89
all 6458
imp 6459 89
imp 229 6460
imp 3250 6461
spec 236 168 770
spec 6462 364 6463
mp 3246 6464 3282
mp 739 6465 770
mp 6455 6456 6466
* 563 690
s 6468
* 6469 5
s 5655
= 6470 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
* 561 17
* 561 1822
* 6479 6480
+ 6481 5
* 1823 6482
= 6483 6437
imp 6484 89
all 6485
imp 6486 89
* 283 5
* 283 796
* 6488 6489
+ 6490 1
spec 6476 6491 770
* 797 6491
* 5701 6490
s 6494
= 6493 6495
spec 6485 6490 770
= 6483 1
* 797 6490
+ 6499 6445
* 1823 6481
+ 6501 6436
= 6502 1
+ 6499 6448
* 1822 1822
* 1822 6505
s 6506
+ 6501 6507
= 6508 1
* 513 6490
s 6510
+ 6499 6511
* 1712 6481
s 6513
+ 6501 6514
= 6515 1
+ 797 513
* 6517 6490
s 6518
+ 1823 1712
* 6520 6481
s 6521
* 1 6481
s 6523
= 6522 6524
= 1 5671
= 5671 1
+ 283 168
* 6528 512
s 6529
+ 561 283
* 6531 519
s 6532
= 6533 1
+ 796 513
s 6535
= 1 6520
+ 1823 1
+ 1822 1
s 6539
= 6538 6540
spec 11 796 770
spec 6541 513 6542
refl 6517
law 6544
subst 6537 6517 6536 6543 6545
= 6533 193
* 6531 1
+ 571 288
= 6548 6549
+ 563 5
* 6551 1
+ 2480 59
= 6552 6553
all 6554
spec 80 283 770
spec 6555 168 6556
spec 6550 512 6557
refl 6530
law 6559
subst 6547 6529 6535 6558 6560
subst 6534 6536 6517 6546 6561
* 1 519
s 6563
= 5671 6564
+ 283 17
s 6566
= 1 6531
addS 283 17
law 6569
refl 6528
law 6571
subst 6568 6528 6567 6570 6572
= 563 193
+ 561 112
= 1 6575
refl 6566
law 6577
subst 6576 6566 127 770 6578
refl 561
law 6580
subst 6574 127 6566 6579 6581
subst 3926 6567 6528 6573 6582
refl 5701
law 6584
subst 6565 561 6528 6583 6585
subst 6527 6530 6517 6562 6586
subst 6526 5701 6517 6587 6585
refl 6519
law 6589
subst 6525 6517 5701 6588 6590
+ 6499 6510
s 6592
+ 6501 6513
s 6594
= 6595 193
= 1 6521
* 6520 1
* 1823 1
* 1712 1
+ 6599 6600
= 6598 6601
+ 6469 5
* 6603 1
* 6469 1
+ 6605 59
= 6604 6606
all 6607
spec 80 797 770
spec 6608 513 6609
spec 6602 6490 6610
refl 6518
law 6612
subst 6597 6518 6592 6611 6613
refl 6593
law 6615
subst 6596 6592 6518 6614 6616
addS 6499 6510
law 6618
subst 6516 6593 6519 6617 6619
subst 6516 6519 6495 6591 6620
+ 6501 193
= 6508 6622
= 1 6513
= 6513 1
* 168 6488
* 512 6489
* 6626 6627
* 519 6480
* 1 6629
= 6630 6506
* 283 6479
= 1 6632
= 6632 1
* 168 5
* 283 6635
* 283 17
* 561 6637
= 6638 571
refl 6636
law 6640
subst 6639 6635 512 770 6641
+ 6133 4387
+ 4411 6643
+ 5 6644
= 1 6638
= 6638 1
+ 5 4411
* 4556 6648
* 3896 4394
= 6650 1
+ 6648 6643
+ 4394 1
+ 17 5825
= 6653 6654
spec 3653 4411 3654
spec 6655 6643 6656
* 51 6648
* 112 6648
+ 6658 6659
* 51 4394
* 127 4394
+ 6661 6662
= 6663 1
+ 6648 6659
+ 4394 6662
= 6666 6653
= 6662 1
+ 4387 6133
+ 1 4412
= 5793 6670
spec 15 4387 770
spec 6671 6133 6672
* 112 4411
+ 148 6674
* 127 4389
+ 146 6676
= 6677 1
+ 4387 6674
+ 4412 6676
= 6680 5793
= 6676 1
* 5 348
* 17 4382
= 6684 70
refl 6683
law 6686
subst 6685 348 4389 4810 6687
* 4387 17
* 4412 1
* 17 777
= 6690 6691
spec 5861 112 5862
spec 6692 17 6693
* 148 17
* 146 112
= 6696 4905
refl 6695
law 6698
subst 6697 148 4387 5146 6699
= 1 6696
* 146 1
* 127 70
= 6702 6703
spec 5121 5 5122
spec 6704 17 6705
subst 6701 6695 6674 6706 6699
subst 6682 6695 6689 6700 6707
subst 6682 6689 6683 6694 6708
subst 6682 6683 6133 6688 6709
refl 6679
law 6711
subst 6681 6674 6133 6710 6712
+ 1 6676
= 6677 6714
refl 6675
law 6716
subst 6715 148 4387 5146 6717
subst 6678 6679 6669 6713 6718
* 127 25
+ 146 777
= 6720 6721
* 364 8
+ 4260 817
= 6723 6724
all 6725
spec 74 112 770
spec 6726 5 6727
spec 6722 4411 6728
subst 6668 6675 6669 6719 6729
subst 6668 6669 6643 6673 6730
refl 6665
law 6732
subst 6667 6659 6643 6731 6733
+ 1 6662
= 6663 6735
= 6661 1
* 51 4411
+ 4222 6738
+ 3261 5192
= 6740 1
+ 5 6738
+ 17 5192
= 6743 25
spec 56 4411 770
refl 6742
law 6746
subst 6744 6738 4411 6745 6747
+ 1 5192
= 6740 6749
refl 6739
law 6751
subst 6750 4222 5 5206 6752
subst 6741 6742 6648 6748 6753
spec 5213 4411 5219
subst 6737 6739 6648 6754 6755
refl 6660
law 6757
subst 6736 6658 6648 6756 6758
subst 6664 6665 6652 6734 6759
spec 5314 6648 5315
subst 6651 6660 6652 6760 6761
subst 6651 6652 6645 6657 6762
* 4556 6635
* 3896 6637
= 6765 5312
= 6637 1
* 6357 5
* 4556 17
= 6769 1
+ 4222 69
+ 3261 348
= 6772 1
+ 5 69
+ 17 348
= 6775 25
refl 6774
law 6777
subst 6776 69 4411 6034 6778
= 6772 6158
refl 6771
law 6781
subst 6780 4222 5 5206 6782
subst 6773 6774 6648 6779 6783
= 5293 5296
spec 3918 17 3919
spec 6785 5 6786
subst 6770 6771 6648 6784 6787
= 6637 5761
= 283 1
spec 1279 51 1280
= 1 4764
= 4764 1
= 4769 193
add0 17
law 6795
refl 6381
law 6797
subst 6794 6380 17 6796 6798
addS 17 0
law 6800
subst 6793 6381 168 6799 6801
refl 6375
law 6803
subst 6792 6375 168 6802 6804
subst 6790 6375 6357 6791 6805
refl 6635
law 6807
subst 6789 168 6357 6806 6808
subst 6767 6768 6648 6788 6809
refl 6764
law 6811
subst 6766 6635 6648 6810 6812
* 1 6637
= 6638 6814
subst 6815 283 4556 4782 6641
subst 6647 6764 6649 6813 6816
subst 6647 6649 6645 6763 6817
subst 6646 6636 6645 6818 6641
+ 5 4387
* 6357 6820
+ 17 4412
* 4556 6822
= 6823 1
+ 4411 6133
+ 6820 6825
+ 4389 6232
+ 6822 6827
= 6828 1
+ 4387 6825
+ 5 6830
+ 4412 6827
+ 17 6832
= 6833 25
= 6832 1
+ 4411 6669
+ 4412 6232
+ 4389 6837
= 6838 5825
refl 6836
law 6840
subst 6839 6669 6643 6673 6841
+ 4412 5825
+ 4389 5793
= 6843 6844
+ 4527 8
+ 4527 1
+ 5 6847
= 6846 6848
all 6849
spec 34 4387 770
spec 6850 4411 6851
spec 6845 6133 6852
subst 6835 6836 6644 6842 6853
refl 6831
law 6855
subst 6834 6830 6644 6854 6856
+ 6822 1
+ 17 5793
= 6858 6859
spec 3653 4387 3654
spec 6860 6825 6861
subst 6829 6831 6645 6857 6862
* 51 6820
* 17 6820
+ 6864 6865
* 51 6822
* 112 6822
+ 6867 6868
= 6869 1
+ 6820 6865
+ 6822 6868
= 6872 6858
= 6868 1
+ 69 6268
* 112 4412
+ 348 6876
= 6877 1
+ 4411 6268
+ 4389 6876
= 6880 5825
= 6876 1
* 4411 112
spec 5899 112 5900
* 348 127
= 6885 4251
refl 6278
law 6887
subst 6886 69 4411 6034 6888
= 1 6885
spec 6176 112 6177
subst 6890 6278 6268 6891 6888
subst 6882 6278 6883 6889 6892
subst 6882 6883 6133 6884 6893
refl 6879
law 6895
subst 6881 6268 6133 6894 6896
+ 1 6876
= 6877 6898
refl 6875
law 6900
subst 6899 69 4411 6034 6901
subst 6878 6879 6825 6897 6902
* 112 25
+ 348 238
= 6904 6905
spec 4615 5 4616
spec 6906 4387 6907
subst 6874 6875 6825 6903 6908
refl 6871
law 6910
subst 6873 6865 6825 6909 6911
+ 1 6868
= 6869 6913
= 6867 1
+ 4222 5936
* 51 4412
+ 3261 6917
= 6918 1
+ 5 5936
+ 17 6917
= 6921 25
spec 56 4387 770
refl 6920
law 6924
subst 6922 5936 4387 6923 6925
+ 1 6917
= 6918 6927
refl 6916
law 6929
subst 6928 4222 5 5206 6930
subst 6919 6920 6820 6926 6931
spec 5213 4387 5219
subst 6915 6916 6820 6932 6933
refl 6866
law 6935
subst 6914 6864 6820 6934 6936
subst 6870 6871 6826 6912 6937
spec 6785 6820 6786
subst 6824 6866 6826 6938 6939
subst 6824 6826 6645 6863 6940
* 6357 6488
* 4556 6479
= 6943 5293
= 6479 1
* 4556 5
* 3896 17
= 6947 1
+ 4222 148
+ 3261 146
= 6950 1
+ 5 148
+ 17 146
= 6953 25
refl 6952
law 6955
subst 6954 148 4387 5146 6956
+ 1 146
= 6950 6958
refl 6949
law 6960
subst 6959 4222 5 5206 6961
subst 6951 6952 6820 6957 6962
spec 5314 5 5315
subst 6948 6949 6820 6963 6964
= 6479 5761
refl 6488
law 6967
subst 6966 283 4556 4782 6968
subst 6945 6946 6820 6965 6969
refl 6942
law 6971
subst 6944 6488 6820 6970 6972
* 1 6479
= 6632 6974
refl 6626
law 6976
subst 6975 168 6357 6806 6977
subst 6634 6942 6821 6973 6978
subst 6634 6821 6645 6941 6979
subst 6634 6645 6636 6819 6980
subst 6634 6636 796 6642 6981
subst 6633 6626 796 6982 6977
* 1822 1
= 6984 6506
= 1 6629
= 6629 1
* 512 283
* 6988 796
* 519 561
* 6990 1822
* 1 1822
= 6991 6992
* 519 1
= 6994 6563
spec 66 512 770
spec 6995 283 6996
refl 6989
law 6998
subst 6993 6988 796 6997 6999
= 1 6991
* 6990 1
* 519 571
= 7002 7003
* 690 5
* 7005 1
* 690 59
= 7006 7007
all 7008
spec 86 512 770
spec 7009 283 7010
spec 7004 796 7011
subst 7001 6989 6627 7012 6999
subst 6987 6989 6446 7000 7013
refl 6627
law 7015
subst 6986 6627 6446 7014 7016
refl 6447
law 7018
subst 6985 6446 6627 7017 7019
subst 6631 796 6626 6983 7020
* 6479 1
* 1712 7022
* 6632 6994
= 7023 7024
* 3364 59
* 690 1
* 568 7027
= 7026 7028
all 7029
* 2476 59
* 904 70
= 7031 7032
all 7033
all 7034
spec 354 168 770
spec 7035 512 7036
spec 7030 6488 7037
spec 7025 6489 7038
subst 6625 6628 6447 7021 7039
refl 6510
law 7041
subst 6624 6510 6447 7040 7042
refl 6504
law 7044
subst 6623 6447 6510 7043 7045
subst 6509 6512 6495 6621 7046
+ 6501 1
= 6502 7048
refl 6500
law 7050
subst 7049 6445 6448 770 7051
subst 6503 6504 6495 7047 7052
+ 6481 1
* 1823 7054
+ 6501 6599
= 7055 7056
* 6469 8
+ 6470 6605
= 7058 7059
all 7060
spec 74 797 770
spec 7061 6490 7062
spec 7057 1 7063
subst 6498 6500 6495 7053 7064
mp 6496 6497 7065
intro 7066
mp 6487 6492 7067
intro 7068
mp 6478 770 7069
intro 7070
gen 7071
mp 6451 6467 7072
intro 7073
dne 7074
mp 6444 770 7075
intro 7076
gen 7077
mp 6336 6435 7078
intro 7079
dne 7080
mp 6333 770 7081
intro 7082
gen 7083
mp 378 770 7084
intro 7085
dne 7086
intro 7087
intro 7088
intro 7089
intro 7090
gen 7091
gen 7092
gen 7093
gen 7094
mp 401 6323 7095
intro 7096
* 4382 69
= 7098 1
* 112 83
* 112 69
* 127 7101
= 7102 1
* 112 4717
* 146 148
= 1 7105
spec 6704 70 6705
refl 350
law 7108
subst 7106 350 7104 7107 7109
= 7102 777
= 7101 1
* 17 148
= 1 7113
= 7113 1
= 7113 70
refl 4717
law 7117
subst 7116 70 5761 5885 7118
subst 7115 6266 6129 6287 7119
subst 7114 4717 6129 7120 7118
* 17 64
= 6674 1
* 1 69
= 6683 59
refl 7124
law 7126
subst 7125 69 4411 6034 7127
* 5761 5
spec 5877 5 5878
* 70 5
= 6695 5761
refl 7131
law 7133
subst 7132 70 5761 5885 7134
= 1 6695
spec 5860 5 5890
subst 7136 7131 7122 7137 7134
subst 7123 7131 7129 7135 7138
subst 7123 7129 7124 7130 7139
subst 7123 7124 6129 7128 7140
= 7101 238
refl 83
law 7143
subst 7142 59 64 5853 7144
subst 7112 7122 6129 7141 7145
subst 7112 6129 4717 7121 7146
refl 7100
law 7148
subst 7111 83 4717 7147 7149
subst 7103 7104 350 7110 7150
spec 5120 59 5123
subst 7099 7100 350 7151 7152
gen 7153
gen 7154
gen 7155
gen 7156
mp 355 7097 7157
intro 7158
spec 337 1 770
mp 229 7160 770
* 168 1
* 17 5758
s 7163
= 7162 7164
imp 7165 89
all 7166
imp 7167 89
s 59
* 6 7169
= 7170 341
spec 7166 7169 770
s 64
* 193 7173
* 1 1
* 1 7175
s 7176
= 7174 7177
subst 2005 5 193 770 2007
s 6
* 6 5
s 7181
* 7180 7182
= 7183 1
+ 7175 7176
+ 7175 7185
+ 7175 7186
+ 1 7187
+ 1 7188
+ 1 7189
+ 51 7190
+ 51 7191
* 193 193
* 193 7193
s 7194
* 6 6
* 6 7196
s 7197
= 1 7198
= 7198 1
+ 7191 51
+ 339 340
+ 339 7202
+ 339 7203
+ 5 7204
+ 5 7205
+ 5 7206
+ 51 7207
+ 7208 51
= 7209 1
+ 7190 51
+ 51 7211
+ 7207 51
+ 51 7213
= 7214 216
= 7213 1
+ 51 7189
+ 1 7217
spec 5249 7189 5251
+ 7189 51
+ 1 7220
+ 7206 51
+ 5 7222
= 7223 8
= 7222 1
+ 51 7188
+ 1 7226
spec 5249 7188 5251
+ 7188 51
+ 1 7229
+ 7205 51
+ 5 7231
= 7232 8
= 7231 1
+ 51 7187
+ 1 7235
spec 5249 7187 5251
+ 7187 51
+ 1 7238
+ 7204 51
+ 5 7240
= 7241 8
= 7240 1
+ 51 7186
+ 7175 7244
+ 339 216
+ 339 1
+ 51 7247
= 7246 7248
+ 5758 8
+ 5758 1
+ 5 7251
= 7250 7252
all 7253
spec 34 7175 770
spec 7254 51 7255
spec 7249 7186 7256
+ 7186 51
+ 7175 7258
+ 7203 51
+ 339 7260
= 7261 7247
= 7260 1
+ 51 7185
+ 7175 7264
spec 7249 7185 7256
+ 7185 51
+ 7175 7267
+ 7202 51
+ 339 7269
= 7270 7247
= 7269 1
+ 51 7176
+ 7175 7273
spec 7249 7176 7256
+ 7176 51
+ 7175 7276
+ 340 51
+ 339 7278
= 7279 7247
+ 340 1
+ 1 340
= 7281 7282
spec 15 7176 770
spec 7283 51 7284
refl 7277
law 7286
subst 7280 7276 7273 7285 7287
+ 7202 1
+ 339 7281
= 7289 7290
+ 5758 5
+ 7292 1
= 7293 7250
all 7294
spec 23 7175 770
spec 7295 7176 7296
spec 7291 51 7297
subst 7272 7277 7274 7288 7298
subst 7272 7274 7264 7275 7299
refl 7268
law 7301
subst 7271 7267 7264 7300 7302
+ 7203 1
+ 339 7289
= 7304 7305
spec 7295 7185 7296
spec 7306 51 7307
subst 7263 7268 7265 7303 7308
subst 7263 7265 7244 7266 7309
refl 7259
law 7311
subst 7262 7258 7244 7310 7312
+ 7204 1
+ 339 7304
= 7314 7315
spec 7295 7186 7296
spec 7316 51 7317
subst 7243 7259 7245 7313 7318
subst 7243 7245 7235 7257 7319
refl 7239
law 7321
subst 7242 7238 7235 7320 7322
+ 7205 1
+ 5 7314
= 7324 7325
spec 22 7187 3696
spec 7326 51 7327
subst 7234 7239 7236 7323 7328
subst 7234 7236 7226 7237 7329
refl 7230
law 7331
subst 7233 7229 7226 7330 7332
+ 7206 1
+ 5 7324
= 7334 7335
spec 22 7188 3696
spec 7336 51 7337
subst 7225 7230 7227 7333 7338
subst 7225 7227 7217 7228 7339
refl 7221
law 7341
subst 7224 7220 7217 7340 7342
+ 7207 1
+ 5 7334
= 7344 7345
spec 22 7189 3696
spec 7346 51 7347
subst 7216 7221 7218 7343 7348
subst 7216 7218 7191 7219 7349
refl 7212
law 7351
subst 7215 7211 7191 7350 7352
+ 7208 1
+ 51 7344
= 7354 7355
spec 5808 7190 5809
spec 7356 51 7357
subst 7210 7212 7192 7353 7358
s 7191
= 1 7209
+ 7191 0
s 7362
+ 7208 0
s 7364
= 7365 193
add0 7191
law 7367
refl 7363
law 7369
subst 7366 7362 7191 7368 7370
addS 7191 0
law 7372
subst 7210 7363 7360 7371 7373
refl 7201
law 7375
subst 7361 7201 7360 7374 7376
= 7198 193
= 7197 1
+ 1 7175
+ 1 7380
+ 51 7381
* 216 7382
+ 5 339
+ 5 7384
+ 51 7385
* 3914 7386
= 7387 1
+ 1 7186
+ 7382 7389
+ 5 7203
+ 7386 7391
= 7392 1
+ 7381 7389
+ 51 7394
+ 7385 7391
+ 51 7396
= 7397 216
= 7396 1
+ 7380 7389
+ 1 7400
+ 7384 7391
+ 5 7402
= 7403 8
= 7402 1
+ 7175 7389
+ 1 7406
+ 339 7391
+ 5 7408
= 7409 8
+ 339 8
+ 5 7247
= 7411 7412
spec 7254 1 7255
spec 7413 7186 7414
refl 7407
law 7416
subst 7410 7406 7188 7415 7417
+ 7384 1
= 7419 7412
spec 22 7175 3696
spec 7420 7389 7421
subst 7405 7407 7189 7418 7422
refl 7401
law 7424
subst 7404 7400 7189 7423 7425
+ 7385 1
+ 5 7419
= 7427 7428
spec 22 7380 3696
spec 7429 7389 7430
subst 7399 7401 7190 7426 7431
refl 7395
law 7433
subst 7398 7394 7190 7432 7434
+ 7386 1
+ 51 7427
= 7436 7437
spec 5808 7381 5809
spec 7438 7389 7439
subst 7393 7395 7191 7435 7440
* 51 7382
* 1 7382
+ 7442 7443
* 51 7386
* 5 7386
+ 7445 7446
= 7447 1
+ 7382 7443
+ 7386 7446
= 7450 7436
= 7446 1
* 1 7381
+ 52 7453
* 5 7385
+ 3747 7455
= 7456 1
+ 1 7453
+ 5 7455
= 7459 8
= 7455 1
* 1 7380
+ 7175 7462
* 5 7384
+ 339 7464
= 7465 7247
* 5 8
+ 339 59
= 7467 7468
spec 73 1 3801
spec 7469 7175 7470
refl 7463
law 7472
subst 7466 7462 7185 7471 7473
spec 7469 7380 7470
subst 7461 7463 7186 7474 7475
refl 7458
law 7477
subst 7460 7453 7186 7476 7478
+ 1 7455
= 7456 7480
refl 7454
law 7482
subst 7481 52 1 3809 7483
subst 7457 7458 7389 7479 7484
spec 3816 7381 3817
subst 7452 7454 7389 7485 7486
refl 7449
law 7488
subst 7451 7443 7389 7487 7489
+ 1 7446
= 7447 7491
= 7445 1
* 51 7381
+ 5933 7494
* 51 7385
+ 5933 7496
= 7497 1
+ 51 7494
+ 51 7496
= 7500 216
= 7496 1
* 51 7380
+ 55 7503
* 51 7384
+ 4222 7505
= 7506 1
+ 1 7503
+ 5 7505
= 7509 8
= 7505 1
* 51 7175
+ 55 7512
* 51 339
+ 4222 7514
= 7515 1
+ 1 7512
+ 5 7514
= 7518 8
spec 56 7175 770
refl 7517
law 7521
subst 7519 7512 7175 7520 7522
+ 1 7514
= 7515 7524
refl 7513
law 7526
subst 7525 55 1 4317 7527
subst 7516 7517 7380 7523 7528
spec 5217 1 5218
spec 5216 7175 7530
subst 7511 7513 7380 7529 7531
refl 7508
law 7533
subst 7510 7503 7380 7532 7534
+ 1 7505
= 7506 7536
refl 7504
law 7538
subst 7537 55 1 4317 7539
subst 7507 7508 7381 7535 7540
spec 5216 7380 7530
subst 7502 7504 7381 7541 7542
refl 7499
law 7544
subst 7501 7494 7381 7543 7545
+ 1 7496
= 7497 7547
refl 7495
law 7549
subst 7548 5933 51 5948 7550
subst 7498 7499 7382 7546 7551
spec 5955 7381 5956
subst 7493 7495 7382 7552 7553
refl 7444
law 7555
subst 7492 7442 7382 7554 7556
subst 7448 7449 7390 7490 7557
spec 3918 1 3919
spec 3917 7382 7559
subst 7388 7444 7390 7558 7560
subst 7388 7390 7191 7441 7561
* 216 7193
* 3914 7196
= 7564 3915
= 7196 1
* 216 216
* 3914 3914
= 7568 1
+ 216 7380
spec 5807 7380 6401
* 1 216
+ 5953 7572
* 51 3914
* 5 3914
+ 7574 7575
= 7576 1
+ 216 7572
+ 3914 7575
= 7579 5806
= 7575 1
+ 52 7175
+ 3747 339
+ 1 339
= 7583 7584
refl 7582
law 7586
subst 7585 52 1 3809 7587
spec 3816 1 3817
subst 7581 7582 7380 7588 7589
refl 7578
law 7591
subst 7580 7572 7380 7590 7592
+ 1 7575
= 7576 7594
= 7574 1
+ 5933 4222
= 7597 1
+ 51 55
+ 51 4222
= 7600 216
refl 7599
law 7602
subst 7601 55 1 4317 7603
+ 1 4222
= 7597 7605
refl 5954
law 7607
subst 7606 5933 51 5948 7608
subst 7598 7599 216 7604 7609
spec 5955 1 5956
subst 7596 5954 216 7610 7611
refl 7573
law 7613
subst 7595 5953 216 7612 7614
subst 7577 7578 7570 7593 7615
spec 3917 216 7559
subst 7569 7573 7570 7616 7617
subst 7569 7570 7382 7571 7618
* 216 193
* 3914 6
= 7621 3915
refl 7620
law 7623
subst 7622 193 216 6424 7624
* 1 6
= 7196 7626
refl 7193
law 7628
subst 7627 193 216 6424 7629
subst 7566 7620 7567 7625 7630
subst 7566 7567 7382 7619 7631
refl 7563
law 7633
subst 7565 7193 7382 7632 7634
* 1 7196
= 7197 7636
refl 7194
law 7638
subst 7637 193 216 6424 7639
subst 7379 7563 7383 7635 7640
subst 7379 7383 7191 7562 7641
refl 7195
law 7643
subst 7378 7194 7191 7642 7644
subst 7200 7360 7201 7377 7645
subst 7200 7201 7192 7359 7646
subst 7199 7195 7192 7647 7644
+ 51 216
+ 51 7380
* 7649 7650
+ 51 3914
+ 51 7384
* 7652 7653
= 7654 1
+ 1 7389
+ 51 7656
+ 7650 7657
+ 5 7391
+ 51 7659
+ 7653 7660
= 7661 1
+ 7380 7657
+ 51 7663
+ 7384 7660
+ 51 7665
= 7666 216
= 7665 1
+ 7175 7657
+ 1 7669
+ 339 7660
+ 5 7671
= 7672 8
= 7671 1
+ 7175 7656
+ 51 7675
+ 339 7659
+ 51 7677
= 7678 216
= 7677 1
spec 7413 7389 7414
subst 7680 7407 7189 7418 7681
refl 7676
law 7683
subst 7679 7675 7189 7682 7684
spec 7249 7656 7256
subst 7674 7676 7217 7685 7686
refl 7670
law 7688
subst 7673 7669 7217 7687 7689
spec 7420 7657 7421
subst 7668 7670 7218 7690 7691
subst 7668 7218 7191 7219 7692
refl 7664
law 7694
subst 7667 7663 7191 7693 7695
+ 7653 1
+ 51 7419
= 7697 7698
spec 5808 7380 5809
spec 7699 7657 7700
subst 7662 7664 7192 7696 7701
* 51 7650
* 216 7650
+ 7703 7704
* 51 7653
* 3914 7653
+ 7706 7707
= 7708 1
+ 7650 7704
+ 7653 7707
= 7711 7697
= 7707 1
+ 1 7185
+ 7650 7714
+ 5 7202
+ 7653 7716
= 7717 1
+ 7380 7714
+ 51 7719
+ 7384 7716
+ 51 7721
= 7722 216
= 7721 1
+ 7175 7714
+ 1 7725
+ 339 7716
+ 5 7727
= 7728 8
spec 7413 7185 7414
refl 7726
law 7731
subst 7729 7725 7389 7730 7732
spec 7420 7714 7421
subst 7724 7726 7656 7733 7734
refl 7720
law 7736
subst 7723 7719 7656 7735 7737
spec 7699 7714 7700
subst 7718 7720 7657 7738 7739
* 1 7650
+ 7703 7741
* 5 7653
+ 7706 7743
= 7744 1
+ 7650 7741
+ 7653 7743
= 7747 7697
= 7743 1
+ 52 7462
+ 3747 7464
= 7751 1
+ 1 7462
+ 5 7464
= 7754 8
refl 7753
law 7756
subst 7755 7462 7185 7471 7757
+ 1 7464
= 7751 7759
refl 7750
law 7761
subst 7760 52 1 3809 7762
subst 7752 7753 7714 7758 7763
spec 3816 7380 3817
subst 7749 7750 7714 7764 7765
refl 7746
law 7767
subst 7748 7741 7714 7766 7768
+ 1 7743
= 7744 7770
= 7706 1
+ 5933 7503
+ 5933 7505
= 7774 1
+ 51 7503
+ 51 7505
= 7777 216
refl 7776
law 7779
subst 7778 7503 7380 7532 7780
= 7774 7536
refl 7773
law 7783
subst 7782 5933 51 5948 7784
subst 7775 7776 7650 7781 7785
spec 5955 7380 5956
subst 7772 7773 7650 7786 7787
refl 7742
law 7789
subst 7771 7703 7650 7788 7790
subst 7745 7746 7715 7769 7791
spec 3917 7650 7559
subst 7713 7742 7715 7792 7793
subst 7713 7715 7657 7740 7794
refl 7710
law 7796
subst 7712 7704 7657 7795 7797
+ 1 7707
= 7708 7799
refl 7705
law 7801
subst 7800 7703 7650 7788 7802
subst 7709 7710 7658 7798 7803
* 7652 1
+ 55 3915
= 7805 7806
spec 3918 216 3919
spec 7807 7650 7808
subst 7655 7705 7658 7804 7809
subst 7655 7658 7192 7702 7810
* 193 1
s 7812
* 7649 7813
* 7652 7182
= 7815 7805
= 7182 1
+ 7380 51
+ 7384 51
= 7819 1
+ 51 7175
+ 1 7821
spec 5249 7175 5251
+ 7175 51
+ 1 7824
+ 339 51
+ 5 7826
= 7827 8
= 7247 7584
spec 15 7175 770
spec 7829 51 7830
refl 7825
law 7832
subst 7828 7824 7821 7831 7833
spec 7420 51 7421
subst 7820 7825 7822 7834 7835
subst 7820 7822 7650 7823 7836
s 7380
= 1 7819
+ 7380 0
s 7840
+ 7384 0
s 7842
= 7843 193
add0 7380
law 7845
refl 7841
law 7847
subst 7844 7840 7380 7846 7848
addS 7380 0
law 7850
subst 7820 7841 7838 7849 7851
refl 7818
law 7853
subst 7839 7818 7838 7852 7854
= 7182 193
= 7181 1
* 216 1
* 3914 5
= 7859 1
+ 55 7175
+ 4222 339
= 7862 7584
refl 7861
law 7864
subst 7863 55 1 4317 7865
spec 3917 1 7559
subst 7860 7861 7380 7866 7867
= 7181 64
refl 7812
law 7870
subst 7869 193 216 6424 7871
subst 7857 7858 7380 7868 7872
refl 7813
law 7874
subst 7856 7812 7380 7873 7875
subst 7817 7838 7818 7855 7876
subst 7817 7818 7650 7837 7877
refl 7814
law 7879
subst 7816 7813 7650 7878 7880
* 1 7182
= 7183 7882
s 193
= 7180 1
+ 216 51
+ 3914 51
= 7887 1
+ 51 6405
+ 51 6373
= 7890 216
refl 7889
law 7892
subst 7891 6405 216 6407 7893
spec 5807 51 6401
subst 7888 7889 7649 7894 7895
s 216
= 1 7887
+ 216 0
s 7899
+ 3914 0
s 7901
= 7902 193
add0 216
law 7904
refl 7900
law 7906
subst 7903 7899 216 7905 7907
addS 216 0
law 7909
subst 7888 7900 7897 7908 7910
refl 7886
law 7912
subst 7898 7886 7897 7911 7913
= 7180 193
refl 7884
law 7916
subst 7915 193 216 6424 7917
subst 7885 7897 7886 7914 7918
subst 7885 7886 7649 7896 7919
* 7884 7813
refl 7921
law 7922
subst 7883 7884 7649 7920 7923
subst 7184 7814 7651 7881 7924
subst 7184 7651 7192 7811 7925
subst 7184 7192 7195 7648 7926
subst 7178 193 5 7179 7927
mp 7171 7172 7928
intro 7929
mp 7168 770 7930
intro 7931
gen 7932
mp 196 7161 7933
intro 7934
dne 7935
intro 7936
gen 7937
mp 347 7159 7938
intro 7939
spec 198 1 770
= 0 1
imp 7942 89
imp 229 7943
spec 189 0 770
spec 7944 1 7945
mp 229 7946 770
subst 2484 1 0 770 2609
mp 7942 7947 7948
intro 7949
mp 192 7941 7950
intro 7951
gen 7952
mp 338 7940 7953
intro 7954
imp 316 89
all 7956
= 2269 17
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 616 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
* 193 5
spec 300 7968 770
spec 7967 17 7969
imp 624 89
all 7971
imp 7972 89
spec 7971 1 770
imp 2276 624
* 381 1
+ 7976 5
= 7977 512
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 724 7982
imp 7983 89
imp 7984 733
all 7985
= 309 519
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 307 7991
imp 7992 89
= 519 318
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 307 7998
imp 7999 89
imp 7993 8000
all 8001
all 8002
spec 329 112 770
spec 8003 17 8004
spec 7986 5 8005
spec 7975 1 8006
mp 316 8007 770
mp 325 7974 8008
intro 8009
mp 7973 770 8010
intro 8011
gen 8012
mp 7957 7970 8013
intro 8014
dne 8015
gen 8016
gen 8017
gen 8018
mp 336 7955 8019
intro 8020
mp 315 770 2415
intro 8022
dne 8023
mp 307 770 8024
mp 313 770 770
intro 8026
intro 8027
mp 315 770 8028
intro 8029
dne 8030
spec 464 1 770
= 364 1
= 1 2428
subst 8034 309 127 770 2439
subst 8033 309 318 2440 8035
mp 319 8032 8036
intro 8037
mp 466 770 8038
intro 8039
gen 8040
mp 312 8031 8041
intro 8042
dne 8043
mp 322 8025 8044
intro 8045
intro 8046
gen 8047
gen 8048
gen 8049
gen 8050
mp 330 8021 8051
intro 8052
= 289 168
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 287 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 299 8063
all 8064
= 7 168
imp 8066 89
all 8067
imp 8068 89
+ 7162 5
= 8070 0
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8069 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
ind 299
+ 58 0
= 8082 0
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 220 8087
imp 8088 89
spec 8078 0 770
mp 220 770 6338
* 193 0
+ 8092 0
= 8093 0
spec 8084 0 770
* 6 0
+ 8096 0
= 8097 1
mul0 193
law 8099
add0 8092
law 8101
subst 8098 8092 0 8100 8102
mp 8094 8095 8103
intro 8104
mp 8086 8091 8105
intro 8106
mp 8089 8090 8107
intro 8108
mp 8080 8081 8109
+ 571 5
= 8111 283
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 5418 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
mp 293 770 770
intro 8122
intro 8123
mp 295 770 8124
intro 8125
dne 8126
+ 2480 5
= 8128 561
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 5513 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
= 6 283
imp 8139 89
s 168
+ 8141 1
= 8142 561
imp 8143 89
all 8144
imp 8145 89
+ 571 168
= 8147 283
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8146 8152
imp 8153 89
spec 8136 6 770
imp 6372 89
s 283
+ 8157 1
= 8158 5
imp 8159 89
all 8160
imp 8161 89
imp 8156 8162
imp 1559 8163
spec 210 6 770
spec 8164 283 8165
mp 1509 8166 770
mp 8140 8167 770
mp 8146 770 8168
+ 288 6
= 8170 168
spec 8149 1 770
+ 568 168
= 8173 1
s 289
s 2462
= 8176 193
refl 8175
law 8178
subst 8177 289 17 770 8179
addS 288 5
law 8181
subst 8174 8175 168 8180 8182
mp 8171 8172 8183
intro 8184
mp 8151 8169 8185
intro 8186
mp 8154 8155 8187
intro 8188
mp 8138 770 8189
intro 8190
+ 571 0
= 8192 283
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 3250 8197
imp 8198 89
spec 8136 0 770
spec 220 112 770
mp 3250 770 8201
* 283 193
+ 8203 0
= 8204 168
spec 8194 193 770
+ 2915 0
= 8207 1
+ 288 283
= 2755 1
+ 64 1
+ 64 168
= 8211 8212
= 1 561
= 1 168
refl 6
law 8216
subst 8215 6 283 770 8217
refl 283
law 8219
subst 8214 283 6 8218 8220
+ 58 6
refl 8222
law 8223
subst 8213 6 283 8221 8224
subst 8210 8170 168 8183 8225
mulS 283 1
law 8227
add0 8203
law 8229
subst 8208 8203 8209 8228 8230
subst 8208 8209 168 8226 8231
mp 8205 8206 8232
intro 8233
mp 8196 8202 8234
intro 8235
mp 8199 8200 8236
intro 8237
mp 8138 770 8238
intro 8239
mp 8140 8191 8240
intro 8241
dne 8242
mp 8138 770 8243
intro 8244
gen 8245
mp 292 8127 8246
intro 8247
dne 8248
intro 8249
mp 295 770 2644
intro 8251
dne 8252
mp 287 8250 8253
mp 8121 770 8254
intro 8255
gen 8256
mp 298 770 8257
intro 8258
dne 8259
intro 8260
gen 8261
mp 8065 8110 8262
gen 8263
mp 301 8053 8264
intro 8265
= 8 283
imp 8267 89
all 8268
imp 8269 89
imp 8270 268
imp 229 8271
all 8272
imp 8273 272
imp 8274 89
imp 8275 89
imp 229 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 280 8281
all 8282
= 8 0
imp 8284 89
all 8285
imp 8286 89
imp 8287 268
imp 229 8288
all 8289
imp 8290 200
imp 8291 89
imp 8292 89
imp 229 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
ind 280
= 59 168
imp 8300 89
all 8301
imp 8302 89
imp 8287 8303
imp 229 8304
all 8305
imp 102 89
imp 8306 8307
imp 8308 89
imp 8309 89
imp 220 8310
imp 8311 89
spec 8296 193 770
= 216 0
imp 8314 89
all 8315
imp 8316 89
spec 181 0 770
imp 108 229
imp 225 8319
all 8320
spec 125 51 770
spec 8321 1 8322
spec 8320 0 8323
mp 229 8324 770
mp 8287 8325 770
mp 8317 8318 8326
intro 8327
dne 8328
intro 8329
intro 8330
gen 8331
mp 8306 770 8332
mp 102 8333 2251
intro 8334
mp 8309 8091 8335
intro 8336
mp 8312 8313 8337
intro 8338
mp 8298 8299 8339
= 8 561
imp 8341 89
all 8342
imp 8343 89
imp 8344 268
imp 229 8345
all 8346
imp 635 89
imp 8347 8348
imp 8349 89
imp 8350 89
imp 229 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
* 5 168
= 216 8357
imp 8358 89
all 8359
imp 8360 89
* 17 283
= 59 8362
imp 8363 89
all 8364
imp 8365 89
imp 8270 8366
imp 229 8367
all 8368
= 113 8357
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8369 8374
imp 8375 89
imp 8376 89
imp 8361 8377
imp 8378 89
spec 8354 7626 770
= 216 168
imp 8381 89
all 8382
imp 8383 89
spec 236 1 770
spec 235 6 8385
mp 229 8386 770
spec 220 5 770
mp 8384 8387 8388
mp 8361 770 8389
imp 8215 89
= 70 112
imp 8392 89
all 8393
imp 8394 89
= 70 148
imp 8396 89
all 8397
imp 8398 89
imp 8395 8399
spec 249 1 770
spec 248 5 8401
spec 8400 168 8402
imp 363 416
imp 229 8404
spec 8405 1 770
mp 229 8406 770
spec 251 17 5636
spec 209 168 3022
mp 8270 8409 770
mp 8391 8410 770
mp 287 8408 8411
mp 264 8407 8412
mp 268 8403 8413
mp 8366 770 8414
intro 8415
= 64 8357
spec 8364 5 770
= 5761 8362
subst 2484 1 168 770 2609
* 1 283
= 288 8421
spec 66 168 770
spec 8422 5 8423
subst 8419 168 1 8420 8424
mp 8417 8418 8425
intro 8426
mp 8366 770 8427
intro 8428
mp 8391 8416 8429
intro 8430
dne 8431
intro 8432
intro 8433
gen 8434
mp 8369 770 8435
= 8 8357
imp 8437 89
all 8438
imp 8439 89
spec 1271 1 1272
spec 3189 7626 8441
mp 121 8442 770
spec 259 1 770
spec 258 6 8444
mp 8384 8445 8388
mp 8440 8443 8446
mp 8373 8436 8447
intro 8448
mp 8376 8390 8449
intro 8450
mp 8379 8380 8451
intro 8452
intro 8453
mp 121 770 770
intro 8455
intro 8456
mp 273 770 8457
intro 8458
dne 8459
mp 121 8454 8460
intro 8461
mp 271 770 770
intro 8463
intro 8464
mp 273 770 8465
intro 8466
dne 8467
mp 271 8462 8468
intro 8469
mp 274 770 770
intro 8471
intro 8472
mp 276 770 8473
intro 8474
dne 8475
mp 274 8470 8476
intro 8477
mp 276 770 1470
intro 8479
dne 8480
mp 229 8478 8481
intro 8482
mp 277 8483 770
mp 8356 770 8484
intro 8485
gen 8486
mp 279 770 8487
intro 8488
dne 8489
intro 8490
gen 8491
mp 8283 8340 8492
gen 8493
mp 282 8266 8494
intro 8495
+ 3750 1
= 8497 69
imp 8498 89
all 8499
imp 8500 89
= 25 3750
imp 8502 89
all 8503
imp 8504 89
= 113 4601
imp 8506 89
all 8507
imp 8508 89
+ 4601 1
= 8510 5
imp 8511 89
all 8512
imp 8513 89
imp 8514 121
imp 8509 8515
spec 3190 3747 3191
spec 8516 59 8517
= 5 3747
spec 3029 3747 3030
= 1 3750
refl 3747
law 8522
subst 8521 3747 5 3773 8523
mp 8519 8520 8524
mp 8505 8518 8525
= 8510 148
imp 8527 89
all 8528
imp 8529 89
imp 229 8530
imp 5444 8531
= 147 4612
imp 8533 89
all 8534
imp 8535 89
imp 108 8536
imp 3242 8537
all 8538
= 958 112
imp 8540 89
all 8541
imp 8542 89
* 364 17
+ 8544 1
= 8545 148
imp 8546 89
all 8547
imp 8548 89
imp 108 8549
imp 8543 8550
all 8551
all 8552
spec 157 5 770
spec 8553 5 8554
spec 8539 51 8555
spec 8532 1 8556
mp 1501 8557 1503
mp 229 8558 770
mp 8501 8526 8559
intro 8560
gen 8561
gen 8562
mp 260 8496 8563
intro 8564
+ 6375 1
= 8566 6373
imp 8567 89
all 8568
imp 8569 89
= 4479 18
imp 8571 89
all 8572
imp 8573 89
imp 8574 3187
all 8575
spec 166 5 770
spec 8576 1 8577
spec 164 51 8578
= 169 6373
imp 8580 89
all 8581
imp 8582 89
= 8566 168
imp 8584 89
all 8585
imp 8586 89
+ 4764 1
= 8588 283
imp 8589 89
all 8590
imp 8591 89
= 8588 5
imp 8593 89
all 8594
imp 8595 89
imp 1559 8596
imp 8592 8597
+ 3927 1
= 8599 17
imp 8600 89
all 8601
imp 8602 89
= 8599 5
imp 8604 89
all 8605
imp 8606 89
imp 108 8607
imp 8603 8608
all 8609
spec 125 6373 770
spec 8610 6 8611
spec 8598 6405 8612
= 6373 6
imp 6377 8596
spec 110 6373 770
spec 8615 6 8616
subst 8215 6 3914 6394 8217
subst 6377 3914 6 8618 6374
mp 8614 8617 8619
mp 8587 8613 8620
= 7 6373
imp 8622 89
all 8623
imp 8624 89
= 665 168
imp 8626 89
all 8627
imp 8628 89
imp 186 1559
imp 8629 8630
spec 1572 193 1573
spec 8631 6405 8632
mp 173 8633 770
= 193 6405
imp 6404 186
spec 110 193 770
spec 8636 6405 8637
subst 6408 6405 216 6407 6422
subst 6404 216 6405 8639 6424
mp 8635 8638 8640
mp 8625 8634 8641
mp 8583 8621 8642
mp 8570 8579 8643
intro 8644
gen 8645
gen 8646
mp 253 8565 8647
intro 8648
= 777 348
imp 8650 89
all 8651
imp 8652 89
* 112 64
= 8654 69
spec 8651 64 770
* 127 4411
= 8657 1
* 238 5
* 4612 17
= 8660 5761
refl 8659
law 8662
subst 8661 238 17 770 8663
= 1 8660
spec 5121 1 5122
spec 4647 5 8666
subst 8665 8659 8654 8667 8663
subst 8658 8659 69 8664 8668
mp 8655 8656 8669
intro 8670
mp 8653 770 8671
intro 8672
gen 8673
mp 241 770 8674
intro 8675
dne 8676
intro 8677
gen 8678
gen 8679
gen 8680
mp 250 8649 8681
intro 8682
+ 5933 1
= 8684 69
imp 8685 89
all 8686
imp 8687 89
= 216 5933
imp 8689 89
all 8690
imp 8691 89
= 8684 5
imp 8693 89
all 8694
imp 8695 89
imp 8696 229
imp 8692 8697
spec 8321 5933 8322
spec 8698 59 8699
= 51 5933
= 51 1
imp 8702 229
spec 110 51 770
spec 8703 5933 8704
= 1 5933
refl 5933
law 8707
subst 8706 5933 51 5948 8708
mp 8701 8705 8709
mp 8692 8700 8710
= 8684 148
imp 8712 89
all 8713
imp 8714 89
imp 229 8715
imp 493 8716
= 3262 4612
imp 8718 89
all 8719
imp 8720 89
imp 108 8721
imp 359 8722
all 8723
spec 3277 5 3278
spec 8724 51 8725
spec 8717 1 8726
mp 225 8727 770
mp 229 8728 770
mp 8688 8711 8729
intro 8730
intro 8731
gen 8732
gen 8733
mp 237 8683 8734
intro 8735
imp 97 220
spec 175 0 770
spec 8737 1 8738
mp 97 8739 5400
gen 8740
mp 221 8736 8741
intro 8742
spec 1572 1 1573
spec 5394 5 8744
spec 1974 1 1975
mp 108 8746 770
mp 187 8747 770
mp 186 8745 8748
mp 204 8749 770
mp 1550 1551 8750
intro 8751
dne 8752
intro 8753
intro 8754
gen 8755
gen 8756
mp 215 8743 8757
intro 8758
mp 192 7941 770
= 562 112
imp 8761 89
all 8762
imp 8763 89
spec 8762 1 770
+ 561 5
= 8766 1
= 1 133
refl 135
law 8769
subst 8768 135 17 770 8770
subst 3564 17 135 8771 3571
= 8766 128
+ 51 1278
+ 112 193
+ 127 6
= 1 8776
= 8776 1
+ 112 216
+ 127 3914
= 8780 1
+ 51 113
+ 51 1065
= 8783 216
spec 4152 1 4153
refl 8782
law 8786
subst 8784 113 1278 8785 8787
+ 127 216
+ 51 128
= 8789 8790
spec 4164 51 4165
spec 8791 1 8792
subst 8781 8782 8774 8788 8793
= 8776 128
refl 8775
law 8796
subst 8795 193 216 6424 8797
subst 8778 8779 8774 8794 8798
subst 8777 8775 8774 8799 8797
+ 4556 1
+ 3896 5
= 8802 1
+ 3896 1
= 8804 8790
spec 5808 112 5809
spec 8805 1 8806
subst 8803 8782 8774 8788 8807
= 8766 13
refl 665
law 8810
subst 8809 283 4556 4782 8811
subst 8767 8801 8774 8808 8812
subst 8767 8774 8775 8800 8813
subst 8773 193 5 7179 8814
subst 8767 135 17 8772 8815
mp 5389 8765 8816
intro 8817
mp 8764 770 8818
intro 8819
gen 8820
mp 196 8760 8821
intro 8822
dne 8823
mp 5392 770 8824
intro 8825
= 112 1
= 112 113
= 1 4768
refl 6380
law 8830
subst 8829 6380 17 6796 8831
subst 8828 0 1 7948 8832
subst 8827 25 5 770 8833
mp 37 770 8834
intro 8835
dne 8836
mp 5392 770 8837
intro 8838
mp 192 8826 8839
intro 8840
dne 8841
mp 5392 770 8842
intro 8843
gen 8844
mp 107 770 8845
intro 8846
dne 8847
intro 8848
intro 8849
gen 8850
gen 8851
mp 211 8759 8852
intro 8853
imp 186 89
= 8 168
imp 8856 89
all 8857
imp 8858 89
imp 8855 8859
all 8860
imp 206 8861
all 8862
imp 97 89
imp 8864 8287
all 8865
ind 206
mp 97 770 5400
intro 8868
dne 8869
intro 8870
gen 8871
mp 8866 8867 8872
= 25 283
imp 8874 89
all 8875
imp 8876 89
spec 175 1 770
spec 174 17 8878
imp 8348 363
spec 8880 1 770
= 562 6
imp 8882 89
all 8883
imp 8884 89
imp 635 8885
spec 175 17 770
spec 8886 1 8887
mp 121 8888 770
subst 1569 193 5 7179 8889
mp 5392 770 8890
intro 8891
mp 272 8881 8892
mp 264 8879 8893
subst 8344 193 5 7179 8894
mp 8877 770 8895
intro 8896
gen 8897
mp 196 8760 8898
intro 8899
dne 8900
mp 8859 770 8901
intro 8902
spec 97 6 770
subst 8270 0 1 7948 8904
mp 8859 770 8905
intro 8906
mp 192 8903 8907
intro 8908
dne 8909
intro 8910
gen 8911
intro 8912
gen 8913
mp 8863 8873 8914
mp 207 8854 8915
intro 8916
= 193 0
imp 8918 89
= 6 193
imp 8920 89
all 8921
imp 8922 89
imp 8919 8923
imp 198 8924
all 8925
= 0 0
imp 8927 89
= 0 193
imp 8929 89
all 8930
imp 8931 89
imp 8928 8932
ind 198
refl 0
law 8935
mp 8927 770 8936
intro 8937
dne 8938
intro 8939
mp 8933 8934 8940
= 193 193
spec 8921 1 770
refl 193
law 8944
mp 8942 8943 8945
intro 8946
intro 8947
intro 8948
gen 8949
mp 8926 8941 8950
mp 199 8917 8951
intro 8952
mp 186 8745 770
spec 110 1 770
spec 109 5 8955
subst 2005 5 1 770 2007
mp 2484 8956 8957
mp 204 8954 8958
mp 1550 1551 8959
intro 8960
intro 8961
gen 8962
gen 8963
mp 190 8953 8964
intro 8965
nz 1
law 8967
+ 5 193
= 8969 6378
+ 1 6
= 8971 6410
= 6 0
imp 8972 8973
+ 1 168
= 8975 13
= 168 5
imp 8976 8977
all 8978
spec 46 193 770
spec 8979 0 8980
spec 8974 5 8981
+ 17 6
= 8983 1
= 1 6380
refl 6378
law 8986
subst 8985 6378 5 6384 8987
subst 6356 5 6378 8988 770
+ 17 3914
= 8990 1
+ 17 216
= 8992 6366
spec 4005 51 4006
spec 8993 1 8994
subst 8991 5248 6353 6364 8995
= 8983 25
refl 8969
law 8998
subst 8997 193 216 6424 8999
subst 8984 5247 6353 8996 9000
subst 8984 6353 7 6399 9001
subst 8984 7 6378 8989 9002
mp 8970 8982 9003
mp 8918 8968 9004
mp 89 770 9005
intro 9006
gen 9007
mp 179 770 9008
intro 9009
dne 9010
intro 9011
gen 9012
mp 182 8966 9013
intro 9014
spec 8627 1 770
+ 283 5
= 9017 193
= 1 135
refl 25
law 9020
subst 9019 25 5 770 9021
subst 2005 5 25 9022 2007
= 9017 1
+ 51 42
s 25
s 135
= 1 9027
= 9027 1
+ 42 51
+ 5 112
+ 9031 51
= 9032 1
+ 1 6357
spec 5249 17 5251
+ 1 6375
+ 5 4764
= 9037 8
refl 9036
law 9039
subst 9038 6375 6357 6791 9040
+ 9031 1
= 9042 4003
spec 22 17 3696
spec 9043 51 9044
subst 9033 9036 9034 9041 9045
subst 9033 9034 9025 9035 9046
s 42
= 1 9032
+ 42 0
s 9050
+ 9031 0
s 9052
= 9053 193
add0 42
law 9055
refl 9051
law 9057
subst 9054 9050 42 9056 9058
addS 42 0
law 9060
subst 9033 9051 9048 9059 9061
refl 9030
law 9063
subst 9049 9030 9048 9062 9064
= 9027 193
spec 1279 1 1280
refl 9026
law 9068
subst 9066 25 42 9067 9069
subst 9029 9048 9030 9065 9070
subst 9029 9030 9025 9047 9071
subst 9028 9026 9025 9072 9069
+ 4556 5
= 9074 1
+ 51 135
= 9076 216
refl 6366
law 9078
subst 9077 25 42 9067 9079
= 8801 8782
spec 5808 17 5809
spec 9081 1 9082
subst 9075 6366 9025 9080 9083
= 9017 13
refl 169
law 9086
subst 9085 168 6357 6806 9087
subst 9024 6365 9025 9084 9088
subst 9024 9025 9026 9073 9089
subst 9018 25 5 9023 9090
mp 170 9016 9091
intro 9092
mp 8629 770 9093
intro 9094
gen 9095
mp 107 770 9096
intro 9097
dne 9098
intro 9099
gen 9100
gen 9101
mp 176 9015 9102
intro 9103
spec 130 1 770
+ 113 5
= 9106 18
= 4479 113
= 1065 112
imp 9108 9109
= 874 8
= 873 5
imp 9111 9112
all 9113
spec 40 113 770
spec 9114 17 9115
spec 9110 5 9116
+ 1065 17
= 9118 1
+ 1 9031
+ 133 5
= 1 9121
= 9121 1
+ 17 127
+ 9124 5
= 9125 1
+ 5 1278
spec 32 112 4021
+ 17 1065
= 9129 25
refl 4003
law 9131
subst 9130 113 1278 8785 9132
+ 9124 1
+ 17 128
= 9134 9135
spec 3653 112 3654
spec 9136 1 9137
subst 9126 4003 9127 9133 9138
subst 9126 9127 9120 9128 9139
= 9121 13
spec 4152 5 4153
refl 159
law 9143
subst 9141 135 9031 9142 9144
subst 9123 9042 9120 9140 9145
subst 9122 159 9120 9146 9144
+ 1278 5
+ 5 127
+ 9149 17
= 9150 1
+ 1 135
+ 5 133
= 9153 8
refl 9152
law 9155
subst 9154 135 9031 9142 9156
+ 9149 1
= 9158 4173
spec 22 112 3696
spec 9159 5 9160
subst 9151 9152 9120 9157 9161
= 9118 42
refl 9106
law 9164
subst 9163 113 1278 8785 9165
subst 9119 9148 9120 9162 9166
subst 9119 9120 159 9147 9167
subst 9119 159 18 770 9168
mp 9107 9117 9169
mp 114 9105 9170
intro 9171
mp 132 770 9172
intro 9173
gen 9174
mp 162 770 9175
intro 9176
dne 9177
intro 9178
gen 9179
gen 9180
gen 9181
mp 167 9104 9182
intro 9183
* 364 112
+ 9185 1
= 9186 146
imp 9187 89
all 9188
imp 9189 89
* 512 127
+ 9191 1
= 9192 9185
imp 9193 89
all 9194
imp 9195 89
+ 4387 777
+ 9185 9197
= 9198 146
spec 9194 9197 770
+ 4412 64
+ 9191 9201
= 9202 4905
= 1 3533
refl 475
law 9205
subst 9204 475 127 770 9206
subst 2430 127 475 9207 2432
* 3533 5
+ 4412 9209
+ 9191 9210
* 3533 1
= 9211 9212
= 1 1065
refl 113
law 9215
subst 9214 113 17 770 9216
subst 3564 17 113 9217 3571
= 9211 1
+ 4387 4527
+ 3577 9220
+ 64 9221
* 475 113
* 3533 1065
= 1 9224
= 9224 1
+ 5 364
* 9227 1278
+ 17 512
* 9229 9149
= 9230 1
+ 64 4387
+ 3577 4527
+ 9232 9233
+ 4411 4412
* 127 512
+ 3596 9236
+ 9235 9237
= 9238 1
+ 4387 9233
+ 64 9240
+ 4412 9237
+ 4411 9242
= 9243 4430
+ 4412 3623
+ 3596 5793
= 9245 9246
spec 6850 3577 6851
spec 9247 4527 9248
refl 9241
law 9250
subst 9244 9240 9221 9249 9251
+ 9235 1
+ 4411 5793
= 9253 9254
spec 4547 4387 4548
spec 9255 9233 9256
subst 9239 9241 9222 9252 9257
* 5 1278
* 364 1278
+ 9259 9260
* 17 9149
* 512 9149
+ 9262 9263
= 9264 1
+ 9232 9260
+ 9235 9263
= 9267 9253
= 9263 1
+ 817 9185
+ 4233 9191
= 9271 1
+ 3577 9185
+ 3596 9191
= 9274 3623
spec 4239 112 4240
refl 9273
law 9277
subst 9275 9185 4527 9276 9278
+ 1 9191
= 9271 9280
refl 9270
law 9282
subst 9281 817 3577 4241 9283
subst 9272 9273 9233 9279 9284
* 512 8
+ 4233 740
= 9286 9287
* 519 8
* 519 5
+ 9290 6994
= 9289 9291
all 9292
spec 74 364 770
spec 9293 1 9294
spec 9288 112 9295
subst 9269 9270 9233 9285 9296
refl 9266
law 9298
subst 9268 9260 9233 9297 9299
+ 1 9263
= 9264 9301
= 9262 1
+ 59 4387
+ 69 4412
= 9305 6670
refl 9304
law 9307
subst 9306 59 64 5853 9308
spec 3764 1 3765
spec 72 112 9310
subst 9303 9304 9232 9309 9311
refl 9261
law 9313
subst 9302 9259 9232 9312 9314
subst 9265 9266 9234 9300 9315
* 9229 1
+ 70 740
= 9317 9318
* 135 1
+ 238 59
= 9320 9321
all 9322
spec 80 5 770
spec 9323 364 9324
spec 9319 1278 9325
subst 9231 9261 9234 9316 9326
subst 9231 9234 9222 9258 9327
* 9227 113
* 9229 1065
= 9330 9317
refl 9329
law 9332
subst 9331 113 1278 8785 9333
* 1 1065
= 9224 9335
spec 3858 5 3859
refl 9223
law 9338
subst 9336 475 9227 9337 9339
subst 9226 9329 9228 9334 9340
subst 9226 9228 9222 9328 9341
subst 9225 9223 9222 9342 9339
+ 3577 4387
+ 64 9344
+ 4527 9345
+ 3596 4412
+ 4411 9347
+ 9236 9348
= 9349 1
+ 4527 9344
+ 64 9351
+ 9236 9347
+ 4411 9353
= 9354 4430
= 9353 1
+ 4527 4387
+ 3577 9357
+ 9236 4412
+ 3596 9359
= 9360 3623
+ 9236 1
+ 1 9236
= 9362 9363
spec 15 4527 770
spec 9364 4387 9365
refl 9358
law 9367
subst 9361 9357 9220 9366 9368
+ 9236 3623
+ 3596 9362
= 9370 9371
* 364 519
+ 9373 8
+ 9373 1
+ 5 9375
= 9374 9376
all 9377
spec 34 4527 770
spec 9378 3577 9379
spec 9372 4387 9380
subst 9356 9358 9221 9369 9381
refl 9352
law 9383
subst 9355 9351 9221 9382 9384
+ 9236 4430
+ 4411 9362
= 9386 9387
spec 9378 64 9379
spec 9388 9344 9389
subst 9350 9352 9222 9385 9390
* 475 1
+ 4387 9392
+ 4527 9393
+ 9236 9210
= 9395 9362
= 9210 1
+ 64 3577
+ 4387 9398
+ 4411 3596
+ 4412 9400
= 9401 1
+ 4387 3577
+ 64 9403
+ 4412 3596
+ 4411 9405
= 9406 4430
spec 6671 3577 6672
refl 9404
law 9409
subst 9407 9403 9344 9408 9410
+ 4412 4430
= 9412 9254
spec 6850 64 6851
spec 9413 3577 9414
subst 9402 9404 9345 9411 9415
= 9210 5793
= 9209 1
* 9227 1
* 9229 5
= 9420 1
+ 59 817
+ 69 4233
= 9423 1
+ 64 817
+ 4411 4233
= 9426 4430
refl 9425
law 9428
subst 9427 817 3577 4241 9429
= 9423 4245
refl 9422
law 9432
subst 9431 59 64 5853 9433
subst 9424 9425 9398 9430 9434
spec 9319 1 9325
subst 9421 9422 9398 9435 9436
= 9209 64
refl 9392
law 9439
subst 9438 475 9227 9337 9440
subst 9418 9419 9398 9437 9441
refl 9393
law 9443
subst 9417 9392 9398 9442 9444
subst 9397 9399 9345 9416 9445
refl 9394
law 9447
subst 9396 9393 9345 9446 9448
+ 1 9210
= 9211 9450
+ 9185 9393
refl 9452
law 9453
subst 9451 9185 4527 9276 9454
subst 9219 9394 9346 9449 9455
subst 9219 9346 9222 9391 9456
subst 9219 9222 9223 9343 9457
subst 9213 113 17 9218 9458
subst 9203 475 127 9208 9459
mp 9199 9200 9460
intro 9461
mp 9196 770 9462
intro 9463
gen 9464
mp 116 770 9465
intro 9466
dne 9467
mp 9190 770 9468
intro 9469
gen 9470
mp 131 770 9471
intro 9472
dne 9473
intro 9474
intro 9475
gen 9476
gen 9477
gen 9478
gen 9479
mp 158 9184 9480
intro 9481
+ 364 112
+ 9483 1
= 9484 133
imp 9485 89
all 9486
imp 9487 89
+ 512 127
+ 9489 1
= 9490 9483
imp 9491 89
all 9492
imp 9493 89
+ 9483 8
= 9495 133
spec 9492 8 770
+ 9489 18
= 9498 1278
+ 3533 1
= 9498 9500
= 9498 1
+ 112 364
+ 5 9503
+ 1 9504
+ 475 113
+ 3533 1065
= 1 9507
= 9507 1
+ 9227 1278
+ 9229 9149
= 9511 1
+ 1 9503
+ 5 9513
spec 32 9503 4021
+ 364 1278
+ 5 9516
+ 512 9149
+ 17 9518
= 9519 25
= 9518 1
+ 1 9483
+ 5 9489
= 9523 8
spec 3858 112 3859
refl 9522
law 9526
subst 9524 9483 9503 9525 9527
+ 512 8
+ 5 970
= 9529 9530
+ 519 8
+ 5 985
= 9532 9533
all 9534
spec 34 364 770
spec 9535 1 9536
spec 9531 112 9537
subst 9521 9522 9513 9528 9538
refl 9517
law 9540
subst 9520 9516 9513 9539 9541
+ 9229 1
+ 17 970
= 9543 9544
spec 3653 364 3654
spec 9545 1278 9546
subst 9512 9517 9514 9542 9547
subst 9512 9514 9505 9515 9548
+ 9227 113
+ 9229 1065
= 9551 9543
refl 9550
law 9553
subst 9552 113 1278 8785 9554
+ 1 1065
= 9507 9556
refl 9506
law 9558
subst 9557 475 9227 9337 9559
subst 9509 9550 9510 9555 9560
subst 9509 9510 9505 9549 9561
subst 9508 9506 9505 9562 9559
+ 9503 13
+ 127 512
+ 9565 3705
= 9566 1
+ 1 9227
+ 112 9568
+ 5 9229
+ 127 9570
= 9571 1
+ 112 9227
+ 1 9573
+ 127 9229
+ 5 9575
= 9576 8
+ 127 25
= 9578 9135
spec 4164 5 4165
spec 9579 364 9580
refl 9574
law 9582
subst 9577 9573 9504 9581 9583
spec 4174 9227 4175
subst 9572 9574 9505 9584 9585
+ 364 13
+ 112 9587
+ 512 3705
+ 127 9589
= 9590 128
= 9589 1
+ 1 475
+ 5 3533
= 9594 8
refl 9593
law 9596
subst 9595 475 9227 9337 9597
spec 9531 5 9537
subst 9592 9593 9568 9598 9599
refl 9588
law 9601
subst 9591 9587 9568 9600 9602
+ 9565 1
+ 127 970
= 9604 9605
+ 475 1
= 9607 4161
all 9608
spec 23 112 770
spec 9609 364 9610
spec 9606 13 9611
subst 9567 9588 9569 9603 9612
subst 9567 9569 9505 9586 9613
+ 9503 8
+ 9565 18
= 9616 9604
refl 9615
law 9618
subst 9617 8 13 3963 9619
+ 1 18
= 9498 9621
refl 9495
law 9623
subst 9622 9483 9503 9525 9624
subst 9502 9615 9564 9620 9625
subst 9502 9564 9505 9614 9626
subst 9502 9505 9506 9563 9627
subst 9501 113 17 9218 9628
subst 9499 475 127 9208 9629
mp 9496 9497 9630
intro 9631
mp 9494 770 9632
intro 9633
gen 9634
mp 116 770 9635
intro 9636
dne 9637
mp 9488 770 9638
intro 9639
gen 9640
mp 131 770 9641
intro 9642
dne 9643
intro 9644
intro 9645
gen 9646
gen 9647
gen 9648
gen 9649
mp 145 9482 9650
intro 9651
= 4172 17
spec 8541 8 770
+ 364 18
= 9655 1
= 9655 13
= 1 873
subst 9658 1065 112 770 1072
refl 112
law 9660
subst 5591 112 1065 9659 9661
+ 1 9149
+ 873 5
= 1 9664
= 9664 1
+ 1275 5
= 9667 1
+ 5 2464
spec 32 127 4021
+ 17 475
= 9671 25
spec 3928 1 3929
refl 4173
law 9674
subst 9672 128 2464 9673 9675
+ 1275 1
+ 17 958
= 9677 9678
spec 3653 127 3654
spec 9679 1 9680
subst 9668 4173 9669 9676 9681
subst 9668 9669 9663 9670 9682
= 9664 13
spec 3928 5 3929
refl 4479
law 9686
subst 9684 1065 9149 9685 9687
subst 9666 9158 9663 9683 9688
subst 9665 4479 9663 9689 9687
+ 127 13
+ 364 3705
= 9692 1
+ 5 873
= 9694 8
refl 9556
law 9696
subst 9695 1065 9149 9685 9697
all 9531
spec 34 127 770
spec 9699 1 9700
spec 4163 5 9701
subst 9693 9556 9663 9698 9702
= 9655 958
refl 4172
law 9705
subst 9704 8 13 3963 9706
subst 9656 9691 9663 9703 9707
subst 9656 9663 4479 9690 9708
subst 9657 1065 112 9662 9709
subst 9656 113 17 9218 9710
mp 9653 9654 9711
intro 9712
mp 8543 770 9713
intro 9714
gen 9715
mp 116 770 9716
intro 9717
dne 9718
mp 3187 770 9719
intro 9720
gen 9721
mp 116 770 9722
intro 9723
dne 9724
intro 9725
intro 9726
gen 9727
gen 9728
gen 9729
mp 126 9652 9730
intro 9731
= 6378 1
spec 106 0 770
= 6380 1
subst 9735 5 1 770 6384
mp 9733 9734 9736
intro 9737
intro 9738
gen 9739
gen 9740
mp 111 9732 9741
intro 9742
= 6405 193
spec 100 51 770
= 1 6
subst 9746 193 216 6424 8945
subst 6409 216 193 9747 6407
mp 9744 9745 9748
intro 9749
gen 9750
mp 103 9743 9751
intro 9752
spec 95 1 770
spec 3 1 770
mp 3 9754 9755
intro 9756
gen 9757
mp 98 9753 9758
intro 9759
= 6410 1
spec 90 0 770
mp 9761 9762 6414
intro 9763
gen 9764
mp 93 9760 9765
intro 9766
* 69 193
* 5 193
* 17 9769
= 9768 9770
imp 84 9771
all 9772
* 59 0
* 1 0
* 5 9775
= 9774 9776
ind 84
* 69 0
= 9779 1
* 5 0
* 17 0
= 9782 70
= 1 9781
mul0 1
law 9785
refl 9775
law 9787
subst 9784 9775 0 9786 9788
refl 9781
law 9790
subst 9783 0 9775 9789 9791
= 1 9782
mul0 5
law 9794
subst 9793 9781 0 9795 9791
subst 7942 9781 9776 9792 9796
mul0 59
law 9798
subst 9780 0 9776 9797 9799
mp 9777 9778 9800
* 348 6
= 9802 1
+ 82 69
* 348 5
+ 9805 348
= 9806 1
+ 83 69
+ 7101 348
= 9809 1
+ 59 5
* 17 9811
+ 69 17
* 112 9813
= 9814 238
* 17 6
= 1 9816
mulS 5 1
law 9818
refl 9769
law 9820
subst 9817 9769 9811 9819 9821
refl 9812
law 9823
subst 9815 9811 9769 9822 9824
= 1 9814
+ 69 1
* 112 9827
+ 7101 238
= 9828 9829
spec 4615 59 4616
spec 9830 5 9831
subst 9826 9812 9808 9832 9824
subst 9810 9812 9770 9825 9833
= 9806 6158
refl 9804
law 9836
subst 9835 82 83 770 9837
subst 9807 9808 9770 9834 9838
mulS 69 1
law 9840
subst 9803 9804 9770 9839 9841
intro 9842
gen 9843
mp 9773 9801 9844
gen 9845
gen 9846
mp 87 9767 9847
intro 9848
+ 112 17
* 9850 5
= 9851 1
* 1 18
* 5 9850
= 9854 1
+ 5761 64
+ 4387 4411
= 9857 1
+ 70 64
+ 148 4411
+ 148 1
= 9860 9861
spec 66 1 770
spec 65 5 9863
refl 9859
law 9865
subst 9862 64 59 9864 9866
+ 1 4411
= 9857 9868
spec 65 17 9863
refl 9856
law 9871
subst 9869 5761 70 9870 9872
subst 9858 9859 77 9867 9873
* 5 113
+ 4387 59
= 9875 9876
spec 73 17 3801
spec 9877 5 9878
subst 9855 9856 77 9874 9879
* 9850 1
* 1 9850
= 9881 9882
spec 66 18 770
spec 9883 1 9884
subst 9852 9853 77 9880 9885
gen 9886
gen 9887
gen 9888
mp 81 9849 9889
intro 9890
* 17 8969
* 17 193
+ 69 9893
= 9892 9894
imp 72 9895
all 9896
* 5 6410
+ 59 9781
= 9898 9899
ind 72
* 17 6378
= 9902 1
= 69 1
+ 59 0
+ 69 0
= 9906 9827
refl 9905
law 9908
subst 9907 0 9781 9796 9909
= 1 9906
add0 59
law 9912
subst 9911 9905 59 9913 9909
subst 9904 9905 9899 9910 9914
= 9902 70
refl 9898
law 9917
subst 9916 6410 1 6414 9918
subst 9903 59 9899 9915 9919
mp 9900 9901 9920
* 112 8983
= 9922 1
* 17 9
s 18
* 112 9925
= 9926 1
+ 68 17
* 112 18
+ 9929 112
= 9930 1
+ 71 17
+ 348 148
+ 9933 112
= 9934 1
+ 70 17
+ 69 9936
+ 148 112
+ 348 9938
+ 348 1
= 9939 9940
* 112 6
= 1 9942
mulS 17 1
law 9944
refl 9893
law 9946
subst 9943 9893 9936 9945 9947
refl 9937
law 9949
subst 9941 9936 9893 9948 9950
+ 9933 1
+ 348 9861
= 9952 9953
+ 4382 5
+ 9955 1
+ 4382 8
= 9956 9957
all 9958
spec 23 69 770
spec 9959 70 9960
spec 9954 17 9961
subst 9935 9937 9894 9951 9962
= 9930 1278
refl 9928
law 9965
subst 9964 68 71 770 9966
subst 9931 9932 9894 9963 9967
mulS 17 8
law 9969
subst 9927 9928 9894 9968 9970
= 9922 238
addS 5 1
law 9973
refl 9892
law 9975
subst 9972 8969 9 9974 9976
subst 9923 9924 9894 9971 9977
intro 9978
gen 9979
mp 9897 9921 9980
gen 9981
gen 9982
mp 75 9891 9983
intro 9984
= 9769 7968
imp 65 9986
all 9987
= 9775 48
ind 65
= 9781 1
* 0 5
= 1 9992
spec 49 1 770
refl 48
law 9995
subst 9993 48 0 9994 9996
subst 9991 0 48 9997 9786
mp 9989 9990 9998
= 9816 1
= 9813 1
+ 64 5
* 6 17
= 1 10003
spec 62 1 770
spec 61 5 10005
refl 7968
law 10007
subst 10004 7968 10002 10006 10008
= 9813 42
refl 9811
law 10011
subst 10010 59 64 770 10012
subst 10001 10002 7968 10009 10013
subst 10000 9811 7968 10014 9819
intro 10015
gen 10016
mp 9988 9999 10017
gen 10018
mp 67 9985 10019
intro 10020
* 6 193
+ 9769 193
= 10022 10023
imp 61 10024
all 10025
+ 9775 0
= 8092 10027
ind 61
= 8096 1
+ 9781 0
= 1 10031
add0 9775
law 10033
refl 10027
law 10035
subst 10032 10027 9775 10034 10036
subst 7942 9775 10027 10037 9789
subst 10030 0 10027 10038 8100
mp 10028 10029 10039
* 168 6
= 10041 1
+ 6635 168
= 10043 1
+ 60 6
+ 69 5
+ 10046 168
= 10047 1
+ 60 5
s 10049
+ 10046 17
s 10051
= 10052 1
+ 9811 1
s 10054
+ 9813 5
s 10056
= 10057 1
+ 9811 193
+ 9813 6
= 10060 8971
refl 10059
law 10062
subst 10061 9811 9769 9822 10063
= 1 10060
addS 9811 1
law 10066
subst 10065 10059 10055 10067 10063
subst 10058 10059 10023 10064 10068
= 10052 193
+ 10046 1
+ 9827 5
= 10071 10072
+ 445 1
+ 9940 5
= 10074 10075
all 10076
spec 29 59 770
spec 10077 1 10078
spec 10073 5 10079
refl 10050
law 10081
subst 10070 10049 10054 10080 10082
subst 10053 10055 10023 10069 10083
addS 60 5
law 10085
subst 10048 10050 10023 10084 10086
= 10043 8975
subst 10088 58 60 770 8224
subst 10044 10045 10023 10087 10089
mulS 6 1
law 10091
subst 10042 8222 10023 10090 10092
intro 10093
gen 10094
mp 10026 10040 10095
gen 10096
mp 63 10021 10097
intro 10098
* 51 193
= 10100 193
imp 56 10101
all 10102
* 51 0
= 10104 0
ind 56
mul0 51
law 10107
mp 10105 10106 10108
* 51 6
= 10110 1
+ 55 51
+ 4222 51
= 10113 1
+ 55 0
s 10115
+ 4222 0
s 10117
= 10118 1
s 55
s 4222
= 10121 193
refl 10120
law 10123
subst 10122 55 1 770 10124
= 10118 193
add0 55
law 10127
refl 10116
law 10129
subst 10126 10115 55 10128 10130
subst 10119 10120 193 10125 10131
addS 55 0
law 10133
subst 10114 10116 193 10132 10134
mulS 51 1
law 10136
subst 10111 10112 193 10135 10137
intro 10138
gen 10139
mp 10103 10109 10140
mp 57 10099 10141
intro 10142
= 3747 1
+ 9775 1
+ 9781 5
= 10146 1
= 10146 13
refl 10145
law 10149
subst 10148 9775 0 9786 10150
subst 10147 2 1 9755 10151
mulS 1 0
law 10153
subst 10144 10145 1 10152 10154
gen 10155
mp 54 10143 10156
intro 10157
* 0 193
= 10159 0
imp 49 10160
all 10161
* 0 0
= 10163 0
ind 49
mul0 0
law 10166
mp 10164 10165 10167
* 0 6
= 10169 1
+ 48 0
+ 9992 0
= 10172 1
add0 48
law 10174
subst 10173 48 0 770 10175
mulS 0 1
law 10177
subst 10170 10171 0 10176 10178
intro 10179
gen 10180
mp 10162 10168 10181
mp 50 10158 10182
intro 10183
= 113 25
imp 10185 2461
= 128 8
= 127 5
imp 10187 10188
all 10189
spec 40 17 770
spec 10190 5 10191
spec 10186 1 10192
= 135 1
= 9031 1
spec 14 5 6406
subst 10195 13 8 10196 770
subst 10194 42 8 10197 9067
mp 36 10193 10198
intro 10199
gen 10200
gen 10201
gen 10202
mp 47 10184 10203
intro 10204
+ 17 193
= 10206 8969
imp 10207 37
imp 38 10208
all 10209
= 6378 6410
imp 10211 104
ind 38
subst 9735 6410 1 6414 770
subst 1971 6378 1 10214 8988
intro 10215
mp 10212 10213 10216
= 9026 9
inj 25 8
law 10219
+ 112 6
= 10221 1
subst 10222 8969 9 9974 770
= 1 10221
addS 17 1
law 10225
refl 10206
law 10227
subst 10224 10206 9026 10226 10228
subst 9029 10206 9 10223 10229
mp 10218 10220 10230
mp 36 770 10231
intro 10232
intro 10233
gen 10234
mp 10210 10217 10235
gen 10236
gen 10237
mp 41 10205 10238
intro 10239
+ 112 18
= 10241 1
+ 9850 5
= 10243 1
+ 3705 1
+ 17 112
+ 10246 1
= 10247 4457
spec 3653 17 3654
spec 10248 1 10249
= 10243 13
spec 1279 5 1280
refl 19
law 10253
subst 10251 18 3705 10252 10254
subst 10244 10245 31 10250 10255
= 1 10243
+ 9850 1
= 10258 4456
spec 4481 5 4482
spec 10259 1 10260
subst 10257 19 20 10261 10254
subst 10242 19 31 10256 10262
gen 10263
gen 10264
gen 10265
mp 35 10240 10266
intro 10267
+ 17 13
+ 135 17
= 1 10270
spec 4481 1 4482
spec 3652 5 10272
refl 26
law 10274
subst 10271 26 10269 10273 10275
= 10241 113
refl 20
law 10278
subst 10277 8 13 3963 10279
subst 10242 10269 26 10276 10280
subst 10244 20 26 10281 10261
gen 10282
gen 10283
gen 10284
mp 30 10268 10285
intro 10286
+ 18 193
+ 17 8969
= 10288 10289
imp 21 10290
all 10291
+ 8 0
+ 5 6410
= 10293 10294
ind 21
+ 18 0
= 10297 1
= 18 25
= 1 6378
refl 6410
law 10301
subst 10300 6410 1 6414 10302
refl 8
law 10304
subst 10299 1 6410 10303 10305
add0 8
law 10307
subst 10298 8 10294 10306 10308
mp 10295 10296 10309
+ 9850 6
= 10311 1
s 19
s 10243
= 10314 1
s 20
s 10241
= 10317 1
+ 17 9
+ 112 9925
= 10320 113
= 1 8983
subst 10322 8969 9 9974 8999
refl 10319
law 10324
subst 10321 9 8969 10323 10325
= 1 10320
addS 17 8
law 10328
subst 10327 10319 10316 10329 10325
subst 10318 10319 10289 10326 10330
= 10314 193
refl 10313
law 10333
subst 10332 19 20 770 10334
subst 10315 10316 10289 10331 10335
addS 18 1
law 10337
subst 10312 10313 10289 10336 10338
intro 10339
gen 10340
mp 10292 10310 10341
gen 10342
gen 10343
mp 24 10287 10344
intro 10345
= 8969 6348
imp 14 10347
all 10348
= 6410 2
ind 14
+ 0 5
= 1 10352
refl 2
law 10354
subst 10353 2 1 9755 10355
subst 9733 1 2 10356 6414
mp 10350 10351 10357
= 9925 1
s 13
= 1 6351
spec 11 1 770
spec 10 5 10362
subst 10361 6348 10360 10363 6426
= 9925 193
refl 9
law 10366
subst 10365 8 13 770 10367
subst 10359 10360 6348 10364 10368
subst 8984 9 6348 10369 9974
intro 10370
gen 10371
mp 10349 10358 10372
gen 10373
mp 16 10346 10374
intro 10375
+ 6 193
s 8969
= 10377 10378
imp 10 10379
all 10380
+ 193 0
= 10382 6411
ind 10
+ 6 0
= 10385 1
subst 8920 1 6410 10303 8945
add0 193
law 10388
subst 10386 193 6411 10387 10389
mp 10383 10384 10390
+ 168 6
= 10392 1
s 7
s 6354
= 10395 1
s 9
s 9925
= 10398 193
refl 10397
law 10400
subst 10399 9 8969 10323 10401
= 10395 193
refl 10394
law 10404
subst 10403 7 9 770 10405
subst 10396 10397 10378 10402 10406
addS 6 1
law 10408
subst 10393 10394 10378 10407 10409
intro 10410
gen 10411
mp 10381 10391 10412
gen 10413
mp 12 10376 10414
intro 10415
+ 0 193
= 10417 193
imp 3 10418
all 10419
+ 0 0
= 10421 0
ind 3
add0 0
law 10424
mp 10422 10423 10425
+ 0 6
= 10427 1
s 2
s 10352
= 10430 193
refl 10429
law 10432
subst 10431 2 1 770 10433
addS 0 1
law 10435
subst 10428 10429 193 10434 10436
intro 10437
gen 10438
mp 10420 10426 10439
mp 4 10416 10440"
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
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((((n3 = 0) → (n7 = n8)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n3) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((∀ n9 : Nat, ((((n3 * n9) + n7) = n8) → False)) → False) → False)) → False)) → False)) → False) → False)) → False))))) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (∃ n8 : Nat, (((n3 = 0) → (n7 = n8)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n3)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) ∧ (∃ n9 : Nat, (((n3 * n9) + n7) = n8)))))))))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n3))))))))))))) :=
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
