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
* 83 33
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 40 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
v n5
* 83 100
s 101
= 84 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 82
= 26 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
* 5 33
s 116
= 25 117
imp 118 10
all 119
imp 120 10
* 2 117
+ 122 14
= 40 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 121 128
imp 129 10
* 5 100
s 131
= 32 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 6
= 26 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
= 3 33
imp 146 10
all 147
imp 148 10
v n10
* 1 150
s 151
= 25 152
imp 153 10
all 154
imp 155 10
v n11
* 2 152
+ 158 14
= 157 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 156 164
imp 165 10
* 1 40
s 167
= 32 168
imp 169 10
all 170
imp 171 10
v n9
* 2 168
+ 174 6
= 173 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 172 180
imp 181 10
= 33 82
= 14 82
imp 183 184
= 84 40
imp 186 10
all 187
imp 188 10
= 32 173
imp 190 10
all 191
imp 192 10
* 40 0
+ 194 2
= 195 6
imp 196 10
imp 193 197
imp 198 10
imp 199 10
all 200
imp 201 10
imp 189 202
imp 203 10
imp 185 204
imp 205 10
= 6 2
imp 183 207
= 25 40
imp 209 10
all 210
imp 211 10
* 40 2
+ 213 14
= 214 6
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
imp 189 221
imp 222 10
imp 208 223
imp 224 10
* 40 4
+ 14 226
s 227
+ 228 2
s 100
s 230
v n12
* 231 232
s 233
= 229 234
imp 235 10
all 236
imp 237 10
v n13
* 2 234
+ 240 227
= 239 241
imp 242 10
all 243
imp 244 10
imp 245 10
imp 238 246
imp 247 10
* 231 150
s 249
= 32 250
imp 251 10
all 252
imp 253 10
* 2 250
+ 255 6
= 157 256
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
imp 263 10
imp 248 264
imp 265 10
imp 266 10
imp 225 267
imp 268 10
imp 269 10
imp 206 270
imp 271 10
imp 272 10
all 273
imp 274 10
imp 275 10
all 276
imp 277 10
imp 182 278
imp 166 279
imp 149 280
all 281
all 282
all 283
imp 284 207
imp 145 285
imp 130 286
imp 115 287
imp 99 288
all 289
all 290
all 291
all 292
all 293
all 294
all 295
all 296
* 83 0
s 298
= 84 299
imp 300 10
all 301
imp 302 10
* 2 299
+ 304 82
= 4 305
imp 306 10
all 307
imp 308 10
imp 309 10
imp 303 310
imp 311 10
= 25 4
imp 313 10
all 314
imp 315 10
* 24 100
s 317
= 32 318
imp 319 10
all 320
imp 321 10
* 2 318
+ 323 6
= 26 324
imp 325 10
all 326
imp 327 10
imp 328 10
imp 322 329
imp 330 10
* 83 6
+ 83 332
s 333
+ 334 2
s 24
* 336 100
s 337
= 335 338
imp 339 10
all 340
imp 341 10
* 2 338
+ 343 333
= 26 344
imp 345 10
all 346
imp 347 10
imp 348 10
imp 342 349
imp 350 10
imp 331 351
imp 316 352
all 353
all 354
= 2 6
imp 355 356
imp 64 357
imp 312 358
all 359
all 360
all 361
all 362
* 82 82
+ 2 364
= 365 2
all 366
= 84 0
imp 368 10
all 369
imp 370 10
= 100 82
imp 372 207
= 84 26
imp 374 10
all 375
imp 376 10
* 26 2
+ 378 14
= 379 6
imp 380 10
all 381
imp 382 10
imp 383 10
imp 30 384
imp 385 10
imp 377 386
imp 387 10
imp 373 388
imp 389 10
imp 390 10
all 391
imp 392 10
imp 49 393
imp 30 394
all 395
all 396
= 32 0
imp 398 10
all 399
imp 400 10
imp 397 401
imp 331 402
imp 316 403
imp 371 404
all 405
all 406
all 407
all 408
all 409
all 410
s 83
+ 412 2
= 413 102
imp 414 10
all 415
imp 416 10
+ 107 83
= 26 418
imp 419 10
all 420
imp 421 10
imp 422 10
imp 417 423
imp 424 10
= 32 33
imp 426 10
all 427
imp 428 10
* 33 0
+ 6 430
s 431
+ 432 2
s 5
* 434 157
s 435
= 433 436
imp 437 10
all 438
imp 439 10
* 2 436
+ 441 431
= 232 442
imp 443 10
all 444
imp 445 10
imp 446 10
imp 440 447
imp 448 10
* 14 33
s 450
+ 451 2
* 434 173
s 453
= 452 454
imp 455 10
all 456
imp 457 10
* 2 454
+ 459 450
= 150 460
imp 461 10
all 462
imp 463 10
imp 464 10
imp 458 465
imp 466 10
imp 467 10
imp 449 468
imp 469 10
imp 470 10
imp 429 471
imp 472 10
imp 473 10
all 474
imp 475 10
imp 182 476
imp 166 477
imp 149 478
all 479
all 480
all 481
= 25 6
imp 483 10
all 484
imp 485 10
imp 482 486
imp 145 487
imp 130 488
imp 425 489
imp 99 490
all 491
all 492
all 493
all 494
all 495
all 496
all 497
all 498
imp 499 10
imp 411 500
imp 501 10
imp 502 10
imp 367 503
imp 504 10
imp 505 10
imp 363 506
imp 507 10
imp 508 10
imp 297 509
imp 510 10
imp 511 10
imp 81 512
imp 513 10"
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
= 665 364
imp 717 89
all 718
imp 719 89
* 127 112
+ 721 17
= 722 364
imp 723 89
imp 720 724
imp 725 89
= 7 364
imp 727 89
all 728
imp 729 89
* 127 5
+ 731 1
= 732 364
imp 733 89
imp 730 734
imp 735 89
= 112 5
= 17 1
imp 738 89
imp 737 739
imp 740 89
imp 736 741
imp 726 742
all 743
all 744
all 745
all 746
all 747
all 748
= 17 0
= 5 0
imp 750 751
= 7 127
imp 753 89
all 754
imp 755 89
+ 348 1
= 757 127
imp 758 89
imp 756 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 493 764
imp 765 89
imp 752 766
imp 767 89
= 1 112
imp 750 769
+ 238 5
= 771 127
imp 772 89
all 773
imp 774 89
imp 775 89
imp 423 776
imp 777 89
imp 493 778
imp 779 89
imp 770 780
imp 781 89
+ 69 1
= 783 112
imp 784 89
imp 423 785
imp 786 89
imp 782 787
imp 768 788
imp 493 789
all 790
all 791
all 792
all 793
imp 782 784
imp 768 795
all 796
all 797
all 798
all 799
* 51 519
s 801
= 216 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 0
= 690 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
* 51 364
s 816
= 216 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 0
= 512 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
* 561 519
s 831
= 169 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 17
= 690 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
* 561 364
s 846
= 7 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 5
= 512 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 665 519
imp 861 89
all 862
imp 863 89
v n10
* 283 865
s 866
= 169 867
imp 868 89
all 869
imp 870 89
v n11
* 1 867
+ 873 17
= 872 874
imp 875 89
all 876
imp 877 89
imp 878 89
imp 871 879
imp 880 89
* 283 690
s 882
= 7 883
imp 884 89
all 885
imp 886 89
v n9
* 1 883
+ 889 5
= 888 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 887 895
imp 896 89
= 519 0
imp 898 750
= 216 690
imp 900 89
all 901
imp 902 89
= 7 888
imp 904 89
all 905
imp 906 89
* 690 112
+ 908 1
= 909 5
imp 910 89
imp 907 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 903 916
imp 917 89
imp 899 918
imp 919 89
imp 898 104
= 169 690
imp 922 89
all 923
imp 924 89
* 690 1
+ 926 17
= 927 5
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 903 934
imp 935 89
imp 921 936
imp 937 89
* 690 127
+ 17 939
s 940
+ 941 1
s 563
v n12
* 943 944
s 945
= 942 946
imp 947 89
all 948
imp 949 89
v n13
* 1 946
+ 952 940
= 951 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 950 958
imp 959 89
* 943 865
s 961
= 7 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 5
= 872 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 960 976
imp 977 89
imp 978 89
imp 938 979
imp 980 89
imp 981 89
imp 920 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 897 990
imp 881 991
imp 864 992
all 993
all 994
all 995
imp 996 104
imp 860 997
imp 845 998
imp 830 999
imp 815 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
* 51 112
s 1010
= 216 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 0
= 127 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
= 169 127
imp 1025 89
all 1026
imp 1027 89
= 7 381
imp 1029 89
all 1030
imp 1031 89
* 1 381
+ 1033 5
= 512 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 51 5
+ 51 1042
s 1043
+ 1044 1
s 168
* 1046 364
s 1047
= 1045 1048
imp 1049 89
all 1050
imp 1051 89
* 1 1048
+ 1053 1043
= 512 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1052 1059
imp 1060 89
imp 1041 1061
imp 1028 1062
all 1063
all 1064
= 1 5
imp 1065 1066
imp 325 1067
imp 1024 1068
all 1069
all 1070
all 1071
all 1072
* 0 0
+ 1 1074
= 1075 1
all 1076
= 364 0
imp 1078 104
= 216 512
imp 1080 89
all 1081
imp 1082 89
* 512 1
+ 1084 17
= 1085 5
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 683 1090
imp 1091 89
imp 1083 1092
imp 1093 89
imp 1079 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 699 1099
imp 683 1100
all 1101
all 1102
imp 1103 423
imp 1041 1104
imp 1028 1105
imp 493 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112
= 562 112
imp 1114 89
all 1115
imp 1116 89
s 133
+ 1118 1
= 1119 135
imp 1120 89
all 1121
imp 1122 89
imp 108 1123
imp 1117 1124
all 1125
all 1126
all 1127
all 1128
s 51
+ 1130 1
= 1131 817
imp 1132 89
all 1133
imp 1134 89
+ 822 51
= 512 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1135 1141
imp 1142 89
= 7 519
imp 1144 89
all 1145
imp 1146 89
* 519 112
+ 5 1148
s 1149
+ 1150 1
s 561
* 1152 872
s 1153
= 1151 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 1149
= 944 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
* 17 519
s 1168
+ 1169 1
* 1152 888
s 1171
= 1170 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 1168
= 865 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1167 1186
imp 1187 89
imp 1188 89
imp 1147 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 897 1194
imp 881 1195
imp 864 1196
all 1197
all 1198
all 1199
imp 1200 186
imp 860 1201
imp 845 1202
imp 1143 1203
imp 815 1204
all 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
imp 1213 89
imp 1113 1214
imp 1215 89
imp 1216 89
imp 1077 1217
imp 1218 89
imp 1219 89
imp 1073 1220
imp 1221 89
imp 1222 89
imp 1009 1223
imp 1224 89
hyp
mp 716 1226 1226
mp 1009 1226 1226
mp 1073 1226 1226
mp 1077 1226 1226
mp 1113 1226 1226
mp 1213 1231 1226
intro 1232
mp 1216 1230 1233
intro 1234
mp 1219 1229 1235
intro 1236
mp 1222 1228 1237
intro 1238
mp 1225 1227 1239
intro 1240
intro 1241
= 8 364
imp 1243 89
all 1244
imp 1245 89
imp 897 186
imp 881 1247
all 1248
all 1249
imp 1246 1250
all 1251
* 563 690
s 1253
= 665 1254
imp 1255 89
all 1256
imp 1257 89
* 1 1254
+ 1259 112
= 888 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1258 1265
imp 1266 89
* 563 512
s 1268
= 7 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 5
= 519 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
= 665 5
imp 1283 89
all 1284
imp 1285 89
imp 1282 1286
imp 1267 1287
s 512
* 1289 888
s 1290
= 169 1291
imp 1292 89
all 1293
imp 1294 89
* 1 1291
+ 1296 17
= 865 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1295 1302
imp 1303 89
* 1289 519
s 1305
= 7 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 5
= 690 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
imp 1319 186
imp 1304 1320
all 1321
= 128 127
imp 1323 89
all 1324
imp 1325 89
spec 1251 112 1226
spec 92 112 1226
mp 1326 1327 1328
spec 1322 5 1329
spec 1288 1 1330
mp 845 1331 1226
mp 860 1332 1226
intro 1333
s 283
* 1335 865
s 1336
= 169 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 17
= 872 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
* 1335 690
s 1351
= 7 1352
imp 1353 89
all 1354
imp 1355 89
* 1 1352
+ 1357 5
= 888 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1356 1363
imp 1364 89
imp 1365 186
imp 1350 1366
all 1367
all 1368
imp 730 1369
imp 1251 1370
all 1371
= 2 127
imp 1373 89
all 1374
imp 1375 89
* 51 888
s 1377
= 169 1378
imp 1379 89
all 1380
imp 1381 89
* 1 1378
+ 1383 17
= 865 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
= 7 802
imp 1392 89
all 1393
imp 1394 89
+ 807 5
= 690 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
imp 1403 186
imp 1391 1404
all 1405
all 1406
imp 1376 1407
ind 1251
= 1131 802
imp 1410 89
all 1411
imp 1412 89
+ 807 51
= 690 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1413 1419
imp 1420 89
* 51 690
s 1422
= 1131 1423
imp 1424 89
all 1425
imp 1426 89
* 1 1423
+ 1428 51
= 888 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1427 1434
imp 1435 89
= 7 1423
imp 1437 89
all 1438
imp 1439 89
+ 1428 5
= 888 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1440 1446
imp 1447 89
= 51 1
imp 1448 1449
imp 1436 1450
= 7 1378
imp 1452 89
all 1453
imp 1454 89
+ 1383 5
= 865 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1455 1461
imp 1462 89
imp 1463 104
imp 1391 1464
all 1465
= 7 867
imp 1467 89
all 1468
imp 1469 89
+ 873 5
= 872 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1470 1476
imp 1477 89
imp 1478 104
imp 881 1479
all 1480
all 1481
= 944 462
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 460 1487
imp 1488 89
= 944 617
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 616 1494
imp 1495 89
imp 1496 104
imp 1489 1497
all 1498
all 1499
all 1500
spec 630 519 1226
spec 1501 512 1502
spec 1482 0 1503
spec 1466 51 1504
spec 1451 1 1505
mp 1421 1506 1226
mp 1403 1507 1226
= 7 51
imp 1509 89
all 1510
imp 1511 89
= 216 1378
imp 1513 89
all 1514
imp 1515 89
+ 1383 0
= 865 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
* 51 865
s 1525
= 216 1526
imp 1527 89
all 1528
imp 1529 89
* 1 1526
+ 1531 0
= 872 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1530 1537
imp 1538 89
= 7 1526
imp 1540 89
all 1541
imp 1542 89
+ 1531 5
= 872 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1550 89
= 0 1
imp 1551 1552
imp 1539 1553
* 51 872
s 1555
= 169 1556
imp 1557 89
all 1558
imp 1559 89
* 1 1556
+ 1561 17
= 944 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1560 1567
imp 1568 89
= 7 1556
imp 1570 89
all 1571
imp 1572 89
+ 1561 5
= 944 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1573 1579
imp 1580 89
imp 1581 104
imp 1569 1582
all 1583
* 283 944
s 1585
= 169 1586
imp 1587 89
all 1588
imp 1589 89
* 1 1586
+ 1591 17
= 951 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1590 1597
imp 1598 89
= 7 1586
imp 1600 89
all 1601
imp 1602 89
+ 1591 5
= 951 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1603 1609
imp 1610 89
imp 1611 104
imp 1599 1612
all 1613
all 1614
v n14
= 1616 462
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 460 1621
imp 1622 89
= 1616 617
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 616 1628
imp 1629 89
imp 1630 104
imp 1623 1631
all 1632
all 1633
all 1634
spec 630 888 1226
spec 1635 690 1636
spec 1615 0 1637
spec 1584 0 1638
spec 1554 5 1639
mp 1524 1640 1226
mp 1391 1641 1226
spec 220 0 1226
subst 1512 0 5 1642 1643
subst 1286 51 1 1508 1644
intro 1645
intro 1646
gen 1647
gen 1648
intro 1649
mp 1408 1409 1650
* 561 872
s 1652
= 7 1653
imp 1654 89
all 1655
imp 1656 89
* 1 1653
+ 1658 5
= 944 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1657 1664
imp 1665 89
imp 1666 89
all 1667
* 168 944
s 1669
= 7 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 5
= 951 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
= 1616 318
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 307 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
all 1696
spec 335 865 1226
spec 1697 888 1698
spec 1686 17 1699
= 665 17
imp 1701 89
all 1702
imp 1703 89
* 563 865
s 1705
= 7 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 5
= 872 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
all 1720
* 168 872
s 1722
= 7 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 5
= 944 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
= 951 318
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 307 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
all 1749
spec 335 888 1226
spec 1750 690 1751
spec 1739 112 1752
* 888 112
+ 5 1754
s 1755
+ 1756 1
s 1289
* 1758 951
s 1759
= 1757 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 1755
= 1616 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
* 17 888
s 1774
+ 1775 1
* 1758 872
s 1777
= 1776 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 1774
= 944 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
imp 1791 89
imp 1773 1792
imp 1793 89
imp 1794 89
imp 907 1795
imp 1796 89
imp 1797 89
all 1798
* 563 944
s 1800
= 169 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 17
= 951 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
+ 563 1
= 1815 888
imp 1816 89
all 1817
imp 1818 89
+ 1289 1
= 1820 865
imp 1821 89
all 1822
imp 1823 89
* 1289 951
s 1825
= 665 1826
imp 1827 89
all 1828
imp 1829 89
* 1 1826
+ 1831 112
= 1616 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1830 1837
imp 1838 89
* 1289 872
s 1840
= 7 1841
imp 1842 89
all 1843
imp 1844 89
* 1 1841
+ 1846 5
= 944 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1845 1852
imp 1853 89
= 7 865
imp 1855 89
all 1856
imp 1857 89
* 865 127
+ 5 1859
s 1860
+ 1861 1
s 519
s 1863
* 1864 1616
s 1865
= 1862 1866
imp 1867 89
all 1868
imp 1869 89
v n15
* 1 1866
+ 1872 1860
= 1871 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1870 1878
imp 1879 89
* 17 865
s 1881
+ 1882 1
* 1864 944
s 1884
= 1883 1885
imp 1886 89
all 1887
imp 1888 89
* 1 1885
+ 1890 1881
= 951 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1889 1896
imp 1897 89
imp 1898 89
imp 1880 1899
imp 1900 89
imp 1901 89
imp 1858 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1854 1907
imp 1839 1908
imp 1824 1909
+ 1863 1
= 1911 872
imp 1912 89
all 1913
imp 1914 89
* 1863 1616
s 1916
= 169 1917
imp 1918 89
all 1919
imp 1920 89
* 1 1917
+ 1922 17
= 1871 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1921 1928
imp 1929 89
* 1863 944
s 1931
= 7 1932
imp 1933 89
all 1934
imp 1935 89
* 1 1932
+ 1937 5
= 951 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1936 1943
imp 1944 89
= 7 872
imp 1946 89
all 1947
imp 1948 89
* 872 112
+ 5 1950
s 1951
+ 1952 1
s 690
s 1954
* 1955 1871
s 1956
= 1953 1957
imp 1958 89
all 1959
imp 1960 89
v n16
* 1 1957
+ 1963 1951
= 1962 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1961 1969
imp 1970 89
* 17 872
s 1972
+ 1973 1
* 1955 951
s 1975
= 1974 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1972
= 1616 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1971 1990
imp 1991 89
imp 1992 89
imp 1949 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1945 1998
imp 1930 1999
imp 1915 2000
all 2001
= 665 944
imp 2003 89
all 2004
imp 2005 89
* 283 1871
s 2007
= 169 2008
imp 2009 89
all 2010
imp 2011 89
* 1 2008
+ 2013 17
= 1962 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
* 283 951
s 2022
= 7 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 5
= 1616 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
= 7 944
imp 2037 89
all 2038
imp 2039 89
* 944 112
+ 5 2041
s 2042
+ 2043 1
* 1152 1962
s 2045
= 2044 2046
imp 2047 89
all 2048
imp 2049 89
v n17
* 1 2046
+ 2052 2042
= 2051 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2050 2058
imp 2059 89
* 17 944
s 2061
+ 2062 1
* 1152 1616
s 2064
= 2063 2065
imp 2066 89
all 2067
imp 2068 89
* 1 2065
+ 2070 2061
= 1871 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 2069 2076
imp 2077 89
imp 2078 89
imp 2060 2079
imp 2080 89
imp 2081 89
imp 2040 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2036 2087
imp 2021 2088
imp 2006 2089
all 2090
all 2091
spec 2092 127 1226
spec 2002 5 2093
spec 1910 1 2094
mp 1819 2095 1226
mp 1814 2096 1226
mp 1719 2097 1226
= 1815 127
imp 2099 89
all 2100
imp 2101 89
= 1820 5
imp 2103 89
all 2104
imp 2105 89
* 5 690
= 562 1778
imp 2108 89
all 2109
imp 2110 89
+ 1783 127
= 944 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
* 112 865
s 2120
+ 2121 1
= 2122 1885
imp 2123 89
all 2124
imp 2125 89
+ 1890 2120
= 951 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
= 7 1885
imp 2135 89
all 2136
imp 2137 89
+ 1890 5
= 951 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
= 1774 1
imp 2146 2147
imp 2134 2148
= 169 1976
imp 2150 89
all 2151
imp 2152 89
+ 1981 17
= 1616 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2153 2159
imp 2160 89
= 7 1976
imp 2162 89
all 2163
imp 2164 89
+ 1981 5
= 1616 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2165 2171
imp 2172 89
imp 2173 104
imp 2161 2174
all 2175
* 283 1616
s 2177
= 169 2178
imp 2179 89
all 2180
imp 2181 89
* 1 2178
+ 2183 17
= 1871 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2182 2189
imp 2190 89
= 7 2178
imp 2192 89
all 2193
imp 2194 89
+ 2183 5
= 1871 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2195 2201
imp 2202 89
imp 2203 104
imp 2191 2204
all 2205
all 2206
= 1962 462
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 460 2212
imp 2213 89
= 1962 617
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 616 2219
imp 2220 89
imp 2221 104
imp 2214 2222
all 2223
all 2224
all 2225
spec 630 872 1226
spec 2226 865 2227
spec 2207 563 2228
spec 2176 2107 2229
spec 2149 112 2230
mp 1791 2231 1226
mp 2119 2232 1226
= 7 2120
imp 2234 89
all 2235
imp 2236 89
* 690 17
+ 1 2238
= 1815 1760
imp 2240 89
all 2241
imp 2242 89
+ 1765 364
= 1616 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
+ 17 1859
s 2252
+ 2253 1
= 2254 1866
imp 2255 89
all 2256
imp 2257 89
+ 1872 2252
= 1871 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
= 7 1866
imp 2267 89
all 2268
imp 2269 89
+ 1872 5
= 1871 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
= 1755 1
imp 2278 2279
imp 2266 2280
= 169 1957
imp 2282 89
all 2283
imp 2284 89
+ 1963 17
= 1962 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2285 2291
imp 2292 89
= 7 1957
imp 2294 89
all 2295
imp 2296 89
+ 1963 5
= 1962 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2297 2303
imp 2304 89
imp 2305 104
imp 2293 2306
all 2307
* 283 1962
s 2309
= 169 2310
imp 2311 89
all 2312
imp 2313 89
* 1 2310
+ 2315 17
= 2051 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2314 2321
imp 2322 89
= 7 2310
imp 2324 89
all 2325
imp 2326 89
+ 2315 5
= 2051 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2334 89
imp 2335 104
imp 2323 2336
all 2337
all 2338
v n18
= 2340 462
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 460 2345
imp 2346 89
= 2340 617
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 616 2352
imp 2353 89
imp 2354 104
imp 2347 2355
all 2356
all 2357
all 2358
spec 630 951 1226
spec 2359 944 2360
spec 2339 563 2361
spec 2308 2239 2362
spec 2281 127 2363
mp 1773 2364 1226
mp 2251 2365 1226
* 283 888
+ 2367 1
= 2368 1774
imp 2369 89
all 2370
imp 2371 89
= 1757 2367
imp 2373 89
all 2374
imp 2375 89
* 561 865
= 2254 2377
imp 2378 89
all 2379
imp 2380 89
+ 2377 1
= 2382 5
imp 2383 89
all 2384
imp 2385 89
= 2254 5
imp 2387 89
all 2388
imp 2389 89
imp 2386 2390
imp 2381 2391
* 872 364
+ 112 2393
s 2394
+ 2395 1
= 2396 17
imp 2397 89
all 2398
imp 2399 89
= 2396 5
imp 2401 89
all 2402
imp 2403 89
imp 108 2404
imp 2400 2405
all 2406
* 168 690
s 2239
spec 125 2409 1226
spec 2407 2408 2410
spec 2392 2107 2411
= 1757 1756
imp 2413 89
all 2414
imp 2415 89
= 2254 2253
imp 2417 89
all 2418
imp 2419 89
imp 2390 2390
imp 2420 2421
spec 2407 2409 2410
spec 2422 2408 2423
= 2409 2409
= 1756 1
imp 2426 2390
spec 110 2409 1226
spec 2427 2409 2428
refl 2409
law 2430
mp 2425 2429 2431
mp 2416 2424 2432
+ 888 1754
+ 2434 1
= 2435 2367
imp 2436 89
all 2437
imp 2438 89
= 1757 2434
imp 2440 89
all 2441
imp 2442 89
+ 865 1859
= 2254 2444
imp 2445 89
all 2446
imp 2447 89
+ 2444 1
= 2449 5
imp 2450 89
all 2451
imp 2452 89
imp 2453 2390
imp 2448 2454
+ 690 2238
spec 2407 2456 2410
spec 2455 2408 2457
+ 1754 1
= 2459 1754
imp 2460 89
all 2461
imp 2462 89
= 169 865
imp 2464 89
all 2465
imp 2466 89
+ 1859 1
= 2468 5
imp 2469 89
all 2470
imp 2471 89
+ 865 5
= 2254 2473
imp 2474 89
all 2475
imp 2476 89
imp 2472 2477
imp 2467 2478
= 665 872
imp 2480 89
all 2481
imp 2482 89
+ 112 17
s 2484
+ 2485 1
+ 872 5
= 2486 2487
imp 2488 89
all 2489
imp 2490 89
imp 108 2491
imp 2483 2492
all 2493
spec 1128 1 1226
spec 1127 690 2495
spec 2494 2238 2496
spec 2479 2238 2497
mp 907 2498 1226
spec 92 2238 1226
mp 2463 2499 2500
mp 2443 2458 2501
= 2456 2408
= 2434 1
imp 2504 2453
spec 110 2456 1226
spec 2505 2408 2506
* 17 690
+ 2508 690
= 1 2367
= 2367 1
+ 51 17
* 2512 690
+ 51 112
* 2514 888
= 2515 1
+ 690 2508
+ 888 1
+ 1 888
= 2518 2519
spec 15 690 1226
spec 2520 2508 2521
+ 1422 2508
* 112 888
+ 1377 2524
+ 1 2524
= 2525 2526
spec 56 690 1226
refl 2523
law 2529
subst 2527 1422 690 2528 2530
* 2514 1
+ 55 238
= 2532 2533
+ 51 5
* 2535 1
+ 55 59
= 2536 2537
all 2538
spec 80 51 1226
spec 2539 17 2540
spec 2534 690 2541
subst 2516 2523 2517 2531 2542
subst 2516 2517 2509 2522 2543
* 1 888
= 2367 2545
= 283 1
+ 17 51
+ 1 112
= 113 2549
spec 15 17 1226
spec 2550 51 2551
+ 112 51
= 1 2553
= 2553 1
+ 17 0
s 2556
+ 112 0
s 2558
= 2559 193
add0 17
law 2561
refl 2557
law 2563
subst 2560 2556 17 2562 2564
addS 17 0
law 2566
subst 2555 2557 168 2565 2567
refl 2548
law 2569
subst 2554 2548 168 2568 2570
subst 2547 2548 2512 2552 2571
refl 2408
law 2573
subst 2546 168 2512 2572 2574
subst 2511 2513 2509 2544 2575
subst 2510 2408 2509 2576 2574
= 2434 2518
* 888 1
= 2579 2545
spec 66 690 1226
spec 2580 17 2581
refl 2456
law 2583
subst 2578 2238 2508 2582 2584
subst 2504 2517 2509 2522 2585
subst 2504 2509 2408 2577 2586
mp 2503 2507 2587
mp 2439 2502 2588
mp 2376 2433 2589
mp 2376 2412 2590
= 2518 888
imp 2592 89
all 2593
imp 2594 89
+ 865 1
= 2596 5
imp 2597 89
all 2598
imp 2599 89
= 2382 148
imp 2601 89
all 2602
imp 2603 89
imp 2600 2604
imp 1117 2605
* 563 17
+ 2607 1
= 2608 731
imp 2609 89
all 2610
imp 2611 89
imp 108 2612
imp 2102 2613
all 2614
= 1820 112
imp 2616 89
all 2617
imp 2618 89
* 1289 17
+ 2620 1
= 2621 148
imp 2622 89
all 2623
imp 2624 89
imp 108 2625
imp 2619 2626
all 2627
all 2628
spec 157 168 1226
spec 2629 5 2630
spec 2615 690 2631
spec 2606 690 2632
= 169 1841
imp 2634 89
all 2635
imp 2636 89
+ 1846 17
= 944 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2637 2643
imp 2644 89
= 562 1917
imp 2646 89
all 2647
imp 2648 89
+ 1922 127
= 1871 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2649 2655
imp 2656 89
= 562 5
imp 2658 89
all 2659
imp 2660 89
imp 1945 2661
imp 2657 2662
* 1954 1871
s 2664
= 169 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 17
= 1962 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
* 1954 951
s 2679
= 7 2680
imp 2681 89
all 2682
imp 2683 89
* 1 2680
+ 2685 5
= 1616 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2684 2691
imp 2692 89
imp 2693 186
imp 2678 2694
all 2695
+ 512 1
= 2697 865
imp 2698 89
all 2699
imp 2700 89
= 2697 1289
imp 2702 89
all 2703
imp 2704 89
+ 519 1
= 2706 1863
imp 2707 89
all 2708
imp 2709 89
= 1911 5
imp 2711 89
all 2712
imp 2713 89
= 2706 5
imp 2715 89
all 2716
imp 2717 89
imp 2714 2718
imp 2710 2719
+ 690 1
= 2721 17
imp 2722 89
all 2723
imp 2724 89
= 2721 5
imp 2726 89
all 2727
imp 2728 89
imp 108 2729
imp 2725 2730
all 2731
spec 125 364 1226
spec 2732 563 2733
spec 2720 888 2734
spec 102 364 1226
mp 2705 2735 2736
mp 1824 2737 1226
mp 2701 1226 2738
spec 2696 17 2739
spec 2663 5 2740
mp 1839 2741 1226
mp 2645 2742 1226
mp 1704 2633 2743
spec 92 690 1226
mp 2595 2744 2745
mp 2372 2591 2746
subst 2237 2239 127 2366 2747
subst 2106 2107 112 2233 2748
intro 2749
mp 1791 1226 1226
intro 2751
intro 2752
mp 1793 1226 2753
intro 2754
dne 2755
mp 1791 2750 2756
intro 2757
mp 1773 1226 1226
intro 2759
intro 2760
mp 1793 1226 2761
intro 2762
dne 2763
mp 1773 2758 2764
intro 2765
mp 1794 1226 1226
intro 2767
intro 2768
mp 1796 1226 2769
intro 2770
dne 2771
mp 1794 2766 2772
intro 2773
mp 907 1226 1226
intro 2775
intro 2776
mp 1796 1226 2777
intro 2778
dne 2779
mp 907 2774 2780
intro 2781
mp 1797 2782 1226
mp 2102 1226 2783
intro 2784
gen 2785
mp 1799 2098 2786
intro 2787
dne 2788
mp 1117 1226 2789
intro 2790
gen 2791
mp 1721 1753 2792
intro 2793
dne 2794
mp 1704 1226 2795
intro 2796
gen 2797
mp 1668 1700 2798
intro 2799
dne 2800
intro 2801
intro 2802
gen 2803
gen 2804
intro 2805
intro 2806
gen 2807
mp 1372 1651 2808
mp 1252 1334 2809
intro 2810
intro 2811
intro 2812
intro 2813
intro 2814
gen 2815
gen 2816
gen 2817
gen 2818
gen 2819
gen 2820
gen 2821
gen 2822
mp 1213 1242 2823
intro 2824
+ 561 17
+ 2826 1
= 2827 135
imp 2828 89
all 2829
imp 2830 89
= 1119 2826
imp 2832 89
all 2833
imp 2834 89
+ 364 112
s 2836
+ 2837 1
+ 563 112
= 2838 2839
imp 2840 89
all 2841
imp 2842 89
+ 2839 1
= 2844 5
imp 2845 89
all 2846
imp 2847 89
= 2838 5
imp 2849 89
all 2850
imp 2851 89
imp 2848 2852
imp 2843 2853
+ 512 127
s 2855
+ 2856 1
= 2857 17
imp 2858 89
all 2859
imp 2860 89
= 2857 5
imp 2862 89
all 2863
imp 2864 89
imp 108 2865
imp 2861 2866
all 2867
+ 283 5
s 135
spec 125 2870 1226
spec 2868 2869 2871
spec 2854 25 2872
= 2870 2869
= 1118 1
imp 2875 2852
spec 110 2870 1226
spec 2876 2869 2877
= 1 2826
s 128
= 562 2880
spec 11 112 1226
spec 2881 5 2882
refl 2869
law 2884
subst 2879 2869 2870 2883 2885
mp 2874 2878 2886
mp 2835 2873 2887
+ 127 5
= 2844 2889
imp 2890 89
all 2891
imp 2892 89
imp 121 2893
imp 2102 2894
= 1820 364
imp 2896 89
all 2897
imp 2898 89
+ 1289 17
+ 2900 1
= 2901 475
imp 2902 89
all 2903
imp 2904 89
imp 108 2905
imp 2899 2906
all 2907
= 1911 112
imp 2909 89
all 2910
imp 2911 89
+ 1863 17
+ 2913 1
= 2914 135
imp 2915 89
all 2916
imp 2917 89
imp 108 2918
imp 2912 2919
all 2920
all 2921
spec 144 283 1226
spec 2922 17 2923
spec 2908 5 2924
spec 2895 1 2925
mp 1117 2926 1226
mp 108 2927 1226
mp 2831 2888 2928
intro 2929
intro 2930
gen 2931
gen 2932
gen 2933
gen 2934
mp 1129 2825 2935
intro 2936
= 112 0
imp 2938 104
* 127 1
+ 2940 17
= 2941 5
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 1028 2946
imp 2947 89
imp 359 2948
imp 2949 89
imp 2939 2950
imp 2951 89
imp 2952 89
all 2953
* 283 512
s 2955
= 7 2956
imp 2957 89
all 2958
imp 2959 89
* 1 2956
+ 2961 5
= 519 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2960 2967
imp 2968 89
= 127 0
imp 2970 104
= 216 364
imp 2972 89
all 2973
imp 2974 89
* 364 1
+ 2976 17
= 2977 5
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 511 2982
imp 2983 89
imp 2975 2984
imp 2985 89
imp 2971 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2969 2991
imp 720 2992
spec 1102 5 1226
spec 2993 1 2994
mp 1028 2995 1226
mp 1041 2996 1226
mp 2949 1226 1226
intro 2998
intro 2999
mp 2951 1226 3000
intro 3001
dne 3002
mp 359 3003 1226
mp 1028 1226 1226
intro 3005
intro 3006
mp 2947 3004 3007
intro 3008
dne 3009
mp 1028 1226 3010
intro 3011
gen 3012
mp 2954 2997 3013
intro 3014
dne 3015
intro 3016
intro 3017
intro 3018
intro 3019
gen 3020
gen 3021
gen 3022
gen 3023
gen 3024
gen 3025
mp 1113 2937 3026
intro 3027
+ 5 1074
= 3029 1
+ 1 0
add0 1
law 3032
= 3029 8
mul0 0
law 3035
refl 1075
law 3037
subst 3034 1074 0 3036 3038
subst 3030 3031 1 3033 3039
gen 3040
mp 1077 3028 3041
intro 3042
= 7 425
imp 3044 89
all 3045
imp 3046 89
* 1 425
+ 3048 5
= 364 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
imp 264 3056
all 3057
= 169 303
imp 3059 89
all 3060
imp 3061 89
+ 317 17
= 127 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3062 3068
imp 3069 89
= 169 847
imp 3071 89
all 3072
imp 3073 89
+ 852 17
= 512 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3074 3080
imp 3081 89
imp 860 104
imp 3082 3083
all 3084
= 169 2956
imp 3086 89
all 3087
imp 3088 89
+ 2961 17
= 519 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3089 3095
imp 3096 89
imp 2969 104
imp 3097 3098
all 3099
all 3100
= 690 462
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 460 3106
imp 3107 89
= 690 617
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 616 3113
imp 3114 89
imp 3115 104
imp 3108 3116
all 3117
all 3118
all 3119
spec 630 112 1226
spec 3120 17 3121
spec 3101 5 3122
spec 3085 1 3123
spec 626 5 3124
mp 325 3125 1226
= 25 17
imp 3127 89
all 3128
imp 3129 89
spec 3057 5 1226
spec 92 5 1226
mp 3130 3131 3132
mp 3070 3126 3133
intro 3134
s 6
+ 3136 1
* 3136 127
s 3138
= 3137 3139
imp 3140 89
all 3141
imp 3142 89
* 1 3139
+ 3144 6
= 364 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3143 3150
imp 3151 89
imp 423 3152
imp 3057 3153
all 3154
= 2 17
imp 3156 89
all 3157
imp 3158 89
imp 3159 1024
ind 3057
intro 1226
mp 3160 3161 3162
= 7 1048
imp 3164 89
all 3165
imp 3166 89
+ 1053 5
= 512 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
+ 51 55
= 1043 1
= 1 6
= 6 1
+ 1 51
spec 15 1 1226
spec 14 51 3181
+ 5 51
= 1 3183
= 3183 1
s 3031
+ 5 0
s 3187
= 3188 193
refl 3186
law 3190
subst 3189 3031 1 3033 3191
addS 1 0
law 3193
subst 3185 3186 193 3192 3194
refl 3180
law 3196
subst 3184 3180 193 3195 3197
subst 3179 3180 216 3182 3198
refl 193
law 3200
subst 3178 193 216 3199 3201
= 1043 216
spec 56 1 1226
refl 3176
law 3205
subst 3203 55 1 3204 3206
subst 3177 216 193 3202 3207
* 1046 512
s 3209
= 1045 3210
imp 3211 89
all 3212
imp 3213 89
* 1 3210
+ 3215 1043
= 519 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3214 3221
imp 3222 89
imp 528 3223
imp 511 3224
all 3225
spec 3226 1 1226
spec 1063 1 3227
mp 423 3228 1226
= 25 168
imp 3230 89
all 3231
imp 3232 89
imp 186 108
imp 3233 3234
spec 125 1 1226
spec 124 193 3236
spec 3235 17 3237
spec 102 1 1226
mp 102 3238 3239
mp 423 3240 1226
mp 264 1226 3241
mp 3056 3229 3242
subst 3175 3176 193 3208 3243
intro 3244
intro 3245
gen 3246
mp 3155 3163 3247
mp 3058 3135 3248
intro 3249
intro 3250
intro 3251
gen 3252
gen 3253
gen 3254
gen 3255
mp 1073 3043 3256
intro 3257
imp 897 104
imp 881 3259
all 3260
all 3261
imp 1246 3262
all 3263
imp 1282 738
imp 1267 3265
imp 1319 104
imp 1304 3267
all 3268
spec 3263 112 1226
mp 1326 3270 1328
spec 3269 5 3271
spec 3266 1 3272
mp 845 3273 1226
mp 860 3274 1226
intro 3275
imp 1365 104
imp 1350 3277
all 3278
all 3279
imp 730 3280
imp 3263 3281
all 3282
imp 1403 104
imp 1391 3284
all 3285
all 3286
imp 1376 3287
ind 3263
= 169 1423
imp 3290 89
all 3291
imp 3292 89
+ 1428 17
= 888 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 1448 104
imp 3301 3302
spec 1466 1 1504
spec 3303 0 3304
mp 1403 3305 1226
mp 815 3306 1226
refl 1
law 3308
subst 1066 1 0 3307 3309
= 665 1526
imp 3311 89
all 3312
imp 3313 89
+ 1531 112
= 872 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 1551 738
imp 3322 3323
spec 1584 5 1638
spec 3324 0 3325
mp 1391 3326 1226
mp 1524 3327 1226
subst 738 0 1 3310 3328
intro 3329
intro 3330
gen 3331
gen 3332
intro 3333
mp 3288 3289 3334
= 112 17
= 888 0
imp 3337 750
= 216 865
imp 3339 89
all 3340
imp 3341 89
* 865 112
+ 3343 1
= 3344 5
imp 3345 89
imp 1949 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3342 3351
imp 3352 89
imp 3338 3353
imp 3354 89
imp 3337 104
* 865 1
+ 3357 17
= 3358 5
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 2467 3363
imp 3364 89
imp 3342 3365
imp 3366 89
imp 3356 3367
imp 3368 89
imp 2146 89
imp 2266 3370
imp 3371 89
imp 3372 89
imp 3369 3373
imp 3374 89
imp 3375 89
imp 3355 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
= 865 0
imp 3384 750
= 216 872
imp 3386 89
all 3387
imp 3388 89
+ 1950 1
= 3390 5
imp 3391 89
imp 2040 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3389 3397
imp 3398 89
imp 3385 3399
imp 3400 89
imp 3384 104
= 169 872
imp 3403 89
all 3404
imp 3405 89
* 872 1
+ 3407 17
= 3408 5
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3389 3415
imp 3416 89
imp 3402 3417
imp 3418 89
+ 17 2393
s 3420
+ 3421 1
= 3422 1957
imp 3423 89
all 3424
imp 3425 89
+ 1963 3420
= 1962 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3426 3432
imp 3433 89
imp 2173 89
imp 3434 3435
imp 3436 89
imp 3437 89
imp 3419 3438
imp 3439 89
imp 3440 89
imp 3401 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 1854 3449
imp 1839 3450
imp 1824 3451
= 872 0
imp 3453 750
= 216 944
imp 3455 89
all 3456
imp 3457 89
= 7 951
imp 3459 89
all 3460
imp 3461 89
+ 2041 1
= 3463 5
imp 3464 89
imp 3462 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3458 3470
imp 3471 89
imp 3454 3472
imp 3473 89
imp 3453 104
= 169 944
imp 3476 89
all 3477
imp 3478 89
* 944 1
+ 3480 17
= 3481 5
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3479 3486
imp 3487 89
imp 3458 3488
imp 3489 89
imp 3475 3490
imp 3491 89
* 944 127
+ 17 3493
s 3494
+ 3495 1
s 888
s 3497
* 3498 1962
s 3499
= 3496 3500
imp 3501 89
all 3502
imp 3503 89
* 1 3500
+ 3505 3494
= 2051 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3504 3511
imp 3512 89
* 3498 1616
s 3514
= 7 3515
imp 3516 89
all 3517
imp 3518 89
* 1 3515
+ 3520 5
= 1871 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3519 3526
imp 3527 89
imp 3528 89
imp 3513 3529
imp 3530 89
imp 3531 89
imp 3492 3532
imp 3533 89
imp 3534 89
imp 3474 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 1945 3543
imp 1930 3544
imp 1915 3545
all 3546
= 944 0
imp 3548 750
= 216 951
imp 3550 89
all 3551
imp 3552 89
= 7 1616
imp 3554 89
all 3555
imp 3556 89
* 951 112
+ 3558 1
= 3559 5
imp 3560 89
imp 3557 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3553 3566
imp 3567 89
imp 3549 3568
imp 3569 89
imp 3548 104
= 169 951
imp 3572 89
all 3573
imp 3574 89
* 951 1
+ 3576 17
= 3577 5
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3575 3582
imp 3583 89
imp 3553 3584
imp 3585 89
imp 3571 3586
imp 3587 89
* 951 127
+ 17 3589
s 3590
+ 3591 1
* 943 2051
s 3593
= 3592 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 3590
= 2340 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
* 943 1871
s 3608
= 7 3609
imp 3610 89
all 3611
imp 3612 89
* 1 3609
+ 3614 5
= 1962 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3613 3620
imp 3621 89
imp 3622 89
imp 3607 3623
imp 3624 89
imp 3625 89
imp 3588 3626
imp 3627 89
imp 3628 89
imp 3570 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 2036 3637
imp 2021 3638
imp 2006 3639
all 3640
all 3641
spec 3642 127 1226
spec 3547 5 3643
spec 3452 1 3644
mp 1819 3645 1226
mp 1814 3646 1226
mp 1719 3647 1226
= 127 112
= 364 127
= 512 1
= 2252 1
* 888 17
+ 5 3653
+ 17 3343
= 3655 1
+ 3653 5
+ 3343 17
= 3658 1
= 1815 1885
imp 3660 89
all 3661
imp 3662 89
+ 1890 364
= 951 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3663 3669
imp 3670 89
= 169 3515
imp 3672 89
all 3673
imp 3674 89
+ 3520 17
= 1871 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3675 3681
imp 3682 89
imp 3528 104
imp 3683 3684
all 3685
= 7 2008
imp 3687 89
all 3688
imp 3689 89
+ 2013 5
= 1962 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3690 3696
imp 3697 89
imp 3698 104
imp 2021 3699
all 3700
all 3701
= 2051 462
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 460 3707
imp 3708 89
= 2051 617
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 616 3714
imp 3715 89
imp 3716 104
imp 3709 3717
all 3718
all 3719
all 3720
spec 630 944 1226
spec 3721 872 3722
spec 3702 1289 3723
spec 3686 1 3724
spec 2175 127 3725
mp 2146 3726 1226
mp 3671 3727 1226
imp 3384 2938
* 872 127
+ 3730 1
= 3731 17
imp 3732 89
imp 2040 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3389 3738
imp 3739 89
imp 3729 3740
imp 3741 89
imp 3384 1066
+ 3407 5
= 3744 17
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 1949 3749
imp 3750 89
imp 3389 3751
imp 3752 89
imp 3743 3753
imp 3754 89
imp 3755 3345
imp 3742 3756
imp 3453 751
* 944 17
+ 3759 1
= 3760 112
imp 3761 89
imp 3462 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3458 3767
imp 3768 89
imp 3758 3769
imp 3770 89
= 1 17
imp 3453 3772
+ 3480 5
= 3774 112
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 2040 3779
imp 3780 89
imp 3458 3781
imp 3782 89
imp 3773 3783
imp 3784 89
* 872 5
+ 3786 1
= 3787 17
imp 3785 3788
imp 3771 3789
all 3790
spec 799 1 1226
spec 798 888 3792
spec 3791 17 3793
spec 3757 5 3794
mp 3355 3795 1226
mp 3369 3796 1226
subst 3659 1 127 3728 3797
+ 5 1774
= 1 3658
+ 1774 5
+ 2120 1
+ 1 2120
= 3802 3803
spec 15 1774 1226
spec 3804 5 3805
= 3658 42
* 1 865
= 3357 3808
spec 66 888 1226
spec 3809 17 3810
refl 3657
law 3812
subst 3807 3653 1774 3811 3813
subst 3659 3801 3799 3806 3814
subst 3800 3657 3799 3815 3813
= 3655 25
refl 3654
law 3818
subst 3817 3653 1774 3811 3819
subst 3656 3799 3657 3816 3820
subst 3656 3657 127 3798 3821
+ 17 3357
= 3823 3655
= 1 127
= 665 1932
imp 3826 89
all 3827
imp 3828 89
+ 1937 112
= 951 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3829 3835
imp 3836 89
= 1815 2665
imp 3838 89
all 3839
imp 3840 89
+ 2670 364
= 1962 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
= 127 1
imp 2693 3850
imp 3849 3851
* 3497 1962
s 3853
= 169 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 17
= 2051 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
* 3497 1616
s 3868
= 7 3869
imp 3870 89
all 3871
imp 3872 89
* 1 3869
+ 3874 5
= 1871 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3873 3880
imp 3881 89
imp 3882 104
imp 3867 3883
all 3884
= 2706 872
imp 3886 89
all 3887
imp 3888 89
= 2721 1954
imp 3890 89
all 3891
imp 3892 89
+ 1954 1
= 3894 5
imp 3895 89
all 3896
imp 3897 89
imp 3898 2729
imp 3893 3899
= 2518 17
imp 3901 89
all 3902
imp 3903 89
= 2518 5
imp 3905 89
all 3906
imp 3907 89
imp 108 3908
imp 3904 3909
all 3910
spec 125 512 1226
spec 3911 1289 3912
spec 3900 865 3913
spec 102 512 1226
mp 2710 3914 3915
mp 1915 3916 1226
mp 3889 1226 3917
spec 3885 112 3918
spec 3852 17 3919
mp 2657 3920 1226
mp 3837 3921 1226
refl 112
law 3923
subst 3825 112 17 3922 3924
subst 3824 17 112 3925 3819
subst 3652 3654 127 3822 3926
= 1820 1866
imp 3928 89
all 3929
imp 3930 89
+ 1872 512
= 1871 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3931 3937
imp 3938 89
= 1911 1957
imp 3940 89
all 3941
imp 3942 89
+ 1963 519
= 1962 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3943 3949
imp 3950 89
imp 2305 3651
imp 3951 3952
= 169 3500
imp 3954 89
all 3955
imp 3956 89
+ 3505 17
= 2051 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3957 3963
imp 3964 89
= 7 3500
imp 3966 89
all 3967
imp 3968 89
+ 3505 5
= 2051 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3969 3975
imp 3976 89
imp 3977 104
imp 3965 3978
all 3979
* 283 2051
s 3981
= 169 3982
imp 3983 89
all 3984
imp 3985 89
* 1 3982
+ 3987 17
= 2340 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3986 3993
imp 3994 89
= 7 3982
imp 3996 89
all 3997
imp 3998 89
+ 3987 5
= 2340 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3999 4005
imp 4006 89
imp 4007 104
imp 3995 4008
all 4009
all 4010
v n19
= 4012 462
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 460 4017
imp 4018 89
= 4012 617
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 616 4024
imp 4025 89
imp 4026 104
imp 4019 4027
all 4028
all 4029
all 4030
spec 630 1616 1226
spec 4031 951 4032
spec 4011 1289 4033
spec 3980 364 4034
spec 3953 1755 4035
mp 3939 4036 1226
mp 2266 4037 1226
subst 3651 1755 127 3927 4038
intro 4039
mp 2146 1226 1226
intro 4041
intro 4042
mp 3371 1226 4043
intro 4044
dne 4045
mp 2146 4040 4046
intro 4047
mp 2266 1226 1226
intro 4049
intro 4050
mp 3371 1226 4051
intro 4052
dne 4053
mp 2266 4048 4054
intro 4055
mp 3372 1226 1226
intro 4057
intro 4058
mp 3374 1226 4059
intro 4060
dne 4061
mp 3372 4056 4062
intro 4063
mp 3369 1226 1226
intro 4065
intro 4066
mp 3374 1226 4067
intro 4068
dne 4069
mp 3369 4064 4070
intro 4071
mp 3375 1226 1226
intro 4073
intro 4074
mp 3377 1226 4075
intro 4076
dne 4077
mp 3375 4072 4078
intro 4079
mp 3355 1226 1226
intro 4081
intro 4082
mp 3377 1226 4083
intro 4084
dne 4085
mp 3355 4080 4086
intro 4087
mp 3378 4088 1226
mp 3650 1226 4089
intro 4090
gen 4091
mp 3380 1226 4092
intro 4093
dne 4094
mp 3649 1226 4095
intro 4096
gen 4097
mp 3383 3648 4098
intro 4099
dne 4100
mp 3336 1226 4101
intro 4102
gen 4103
mp 1721 1753 4104
intro 4105
dne 4106
mp 37 1226 4107
intro 4108
gen 4109
mp 1668 1700 4110
intro 4111
dne 4112
intro 4113
intro 4114
gen 4115
gen 4116
intro 4117
intro 4118
gen 4119
mp 3283 3335 4120
mp 3264 3276 4121
intro 4122
intro 4123
intro 4124
intro 4125
intro 4126
gen 4127
gen 4128
gen 4129
gen 4130
gen 4131
gen 4132
gen 4133
gen 4134
mp 1009 3258 4135
intro 4136
imp 750 89
imp 2938 750
+ 721 1
= 4140 364
imp 4141 89
imp 730 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 359 4147
imp 4148 89
imp 4139 4149
imp 4150 89
imp 2938 3825
+ 2940 5
= 4153 364
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 756 4158
imp 4159 89
imp 359 4160
imp 4161 89
imp 4152 4162
imp 4163 89
imp 4164 761
imp 4151 4165
imp 359 4166
imp 2970 751
= 7 512
imp 4169 89
all 4170
imp 4171 89
* 364 17
+ 4173 1
= 4174 512
imp 4175 89
imp 4172 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 2975 4181
imp 4182 89
imp 4168 4183
imp 4184 89
= 1 364
imp 2970 4186
+ 2976 5
= 4188 512
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 730 4193
imp 4194 89
imp 2975 4195
imp 4196 89
imp 4187 4197
imp 4198 89
imp 4199 736
imp 4185 4200
imp 2975 4201
all 4202
= 757 519
imp 4204 89
imp 756 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 493 4210
imp 4211 89
imp 752 4212
imp 4213 89
= 1 512
imp 750 4215
= 771 519
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 423 4221
imp 4222 89
imp 493 4223
imp 4224 89
imp 4216 4225
imp 4226 89
= 783 512
imp 4228 89
imp 423 4229
imp 4230 89
imp 4227 4231
imp 4214 4232
imp 493 4233
all 4234
all 4235
spec 793 112 1226
spec 4236 17 4237
spec 4203 5 4238
spec 4167 1 4239
= 0 17
imp 4241 89
= 2 112
imp 4243 89
all 4244
imp 4245 89
imp 1552 89
imp 4247 229
imp 97 4248
spec 210 0 1226
spec 4249 17 4250
spec 97 17 1226
mp 4246 4251 4252
refl 0
law 4254
subst 191 0 17 1226 4255
mp 750 1226 4256
intro 4257
mp 4242 4253 4258
mp 493 4240 4259
mp 768 4260 1226
mp 782 4261 1226
mp 784 1226 1226
intro 4263
intro 4264
mp 786 4262 4265
intro 4266
dne 4267
mp 784 1226 4268
intro 4269
= 445 1
mp 770 1226 1226
intro 4272
intro 4273
mp 781 1226 4274
intro 4275
dne 4276
mp 750 4277 1226
spec 3 1 1226
= 445 13
= 348 1
* 0 5
spec 49 5 1226
* 1 17
= 348 4284
refl 69
law 4286
subst 4285 17 0 1226 4287
subst 4281 4282 0 4283 4288
refl 783
law 4290
subst 4280 69 0 4289 4291
subst 4271 2 1 4279 4292
subst 4271 1 112 4278 4293
mp 784 1226 4294
intro 4295
mp 4138 4270 4296
intro 4297
dne 4298
intro 4299
intro 4300
gen 4301
gen 4302
gen 4303
gen 4304
mp 800 4137 4305
intro 4306
mp 765 1226 1226
intro 4308
intro 4309
mp 767 1226 4310
intro 4311
dne 4312
mp 493 4313 1226
= 445 127
imp 4315 89
imp 1028 4316
imp 4317 89
= 2941 364
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 1028 4323
imp 4324 89
imp 720 4320
imp 4326 89
* 364 127
+ 4328 1
= 4329 512
imp 4330 89
imp 4172 4331
imp 4332 89
= 112 1
= 5 17
imp 4335 89
imp 4334 4336
+ 721 5
= 4338 364
imp 4339 89
imp 511 4340
imp 4341 89
= 665 512
imp 4343 89
all 4344
imp 4345 89
+ 4328 17
= 4347 512
imp 4348 89
imp 4346 4349
imp 4350 89
* 364 5
+ 4352 1
= 4353 512
imp 4354 89
imp 4172 4355
imp 4356 89
= 127 5
imp 4358 739
imp 4359 89
imp 4357 4360
imp 4351 4361
= 562 519
imp 4363 89
all 4364
imp 4365 89
* 512 364
+ 4367 112
= 4368 519
imp 4369 89
imp 4366 4370
imp 4371 89
* 512 5
+ 4373 1
= 4374 519
imp 4375 89
imp 1147 4376
imp 4377 89
= 364 5
imp 4334 89
imp 4379 4380
imp 4381 89
imp 4378 4382
imp 4372 4383
all 4384
= 665 690
imp 4386 89
all 4387
imp 4388 89
* 519 512
+ 4390 17
= 4391 690
imp 4392 89
imp 4389 4393
imp 4394 89
= 7 690
imp 4396 89
all 4397
imp 4398 89
* 519 5
+ 4400 1
= 4401 690
imp 4402 89
imp 4399 4403
imp 4404 89
= 512 5
imp 4406 739
imp 4407 89
imp 4405 4408
imp 4395 4409
all 4410
all 4411
= 665 888
imp 4413 89
all 4414
imp 4415 89
+ 908 17
= 4417 888
imp 4418 89
imp 4416 4419
imp 4420 89
* 690 5
+ 4422 1
= 4423 888
imp 4424 89
imp 907 4425
imp 4426 89
imp 4427 741
imp 4421 4428
all 4429
all 4430
all 4431
= 722 865
imp 4433 89
imp 720 4434
imp 4435 89
= 732 865
imp 4437 89
imp 730 4438
imp 4439 89
imp 4440 741
imp 4436 4441
all 4442
all 4443
all 4444
all 4445
spec 748 364 1226
spec 4446 127 4447
spec 4432 112 4448
spec 4412 5 4449
spec 4385 1 4450
spec 4362 17 4451
mp 4342 4452 1226
mp 4327 4453 1226
mp 4335 1226 1226
intro 4455
intro 4456
mp 4337 4454 4457
intro 4458
dne 4459
subst 4333 5 17 4460 1226
intro 4461
mp 720 1226 1226
mp 4319 4463 1226
intro 4464
mp 4327 4462 4465
mp 726 1226 4466
intro 4467
gen 4468
mp 4321 1226 4469
intro 4470
dne 4471
intro 4472
mp 4322 1226 1226
intro 4474
intro 4475
mp 4324 1226 4476
intro 4477
dne 4478
mp 4322 4473 4479
intro 4480
mp 4324 1226 3007
intro 4482
dne 4483
mp 1028 4481 4484
intro 4485
= 5 127
imp 2938 4487
imp 359 4325
imp 4489 89
imp 4488 4490
mp 4489 1226 1226
intro 4492
intro 4493
mp 4491 1226 4494
intro 4495
dne 4496
mp 359 4497 1226
mp 4325 4486 4498
intro 4499
mp 758 1226 1226
intro 4501
intro 4502
mp 760 1226 4503
intro 4504
dne 4505
mp 758 4500 4506
intro 4507
mp 756 1226 1226
intro 4509
intro 4510
mp 760 1226 4511
intro 4512
dne 4513
mp 756 4508 4514
intro 4515
mp 761 4516 1226
mp 4318 1226 4517
intro 4518
gen 4519
mp 763 4314 4520
intro 4521
dne 4522
intro 4523
intro 4524
intro 4525
gen 4526
gen 4527
gen 4528
gen 4529
mp 794 4307 4530
intro 4531
= 364 193
imp 4533 89
all 4534
spec 337 127 1226
= 216 283
imp 4537 89
all 4538
imp 4539 89
= 216 561
imp 4541 89
all 4542
imp 4543 89
imp 2661 229
imp 4544 4545
imp 108 229
imp 225 4547
all 4548
spec 125 51 1226
spec 4549 168 4550
spec 4546 127 4551
imp 97 220
spec 175 0 1226
spec 4553 17 4554
mp 4246 4555 4252
mp 4540 4552 4556
intro 4463
intro 4558
mp 725 1226 4559
intro 4560
dne 4561
mp 720 4557 4562
mp 2975 4536 4563
= 127 17
imp 737 89
imp 4565 4566
imp 4567 89
= 562 6
imp 4569 89
all 4570
imp 4571 89
* 193 127
+ 4573 112
= 4574 512
imp 4575 89
imp 4572 4576
imp 4577 89
* 193 17
+ 4579 5
= 4580 512
imp 4581 89
imp 173 4582
imp 4583 89
= 113 364
imp 4585 89
all 4586
imp 4587 89
+ 364 1
= 4589 112
imp 4590 89
all 4591
imp 4592 89
= 2697 5
imp 4594 89
all 4595
imp 4596 89
= 8 512
imp 4598 89
all 4599
imp 4600 89
= 364 1
imp 4601 4602
imp 4597 4603
spec 214 127 1226
spec 4604 17 4605
= 665 168
imp 4607 89
all 4608
imp 4609 89
* 6 112
+ 4611 17
= 4612 519
+ 58 127
= 4614 519
imp 4615 363
imp 4613 4616
imp 4610 4617
= 562 283
imp 4619 89
all 4620
imp 4621 89
* 168 5
+ 4623 112
= 4624 690
* 168 1
+ 4626 364
= 4627 690
imp 4628 204
imp 4625 4629
imp 4622 4630
all 4631
= 1815 561
imp 4633 89
all 4634
imp 4635 89
* 283 5
+ 4637 127
= 4638 888
= 587 888
imp 4640 204
imp 4639 4641
imp 4636 4642
all 4643
all 4644
= 569 865
= 572 865
imp 4647 204
imp 4646 4648
imp 567 4649
all 4650
all 4651
all 4652
= 569 872
= 572 872
imp 4655 204
imp 4654 4656
imp 567 4657
all 4658
all 4659
all 4660
all 4661
spec 581 512 1226
spec 4662 1 4663
spec 4653 5 4664
spec 4645 112 4665
spec 4632 17 4666
spec 4618 127 4667
mp 173 4668 1226
mp 4581 4669 1226
mp 4575 4670 1226
mp 4593 4606 4671
= 1815 168
imp 4673 89
all 4674
imp 4675 89
* 6 364
+ 4677 127
= 4678 519
+ 58 17
= 4680 519
imp 4681 4601
imp 4679 4682
imp 4676 4683
= 1820 283
imp 4685 89
all 4686
imp 4687 89
+ 4623 364
= 4689 690
+ 4626 112
= 4691 690
imp 4692 204
imp 4690 4693
imp 4688 4694
all 4695
= 1911 561
imp 4697 89
all 4698
imp 4699 89
+ 4637 512
= 4701 888
imp 4702 4641
imp 4700 4703
all 4704
all 4705
spec 4653 112 4664
spec 4706 5 4707
spec 4696 127 4708
spec 4684 17 4709
mp 4572 4710 1226
mp 4575 4711 1226
mp 4581 4712 1226
mp 4588 4672 4713
mp 4565 1226 4714
+ 4573 5
= 4574 4716
+ 1 127
= 4718 42
imp 4719 4565
+ 1 364
= 4721 13
imp 4722 4379
all 4723
spec 46 112 1226
spec 4724 5 4725
spec 4720 4573 4726
= 4678 1
= 519 1
= 4612 4680
refl 127
law 4731
subst 4186 127 17 4714 4732
refl 4580
law 4734
subst 4730 17 127 4733 4735
= 1 4612
subst 4737 4580 512 1226 4735
subst 4729 4580 4716 4736 4738
subst 4728 512 4716 4739 1226
mp 4717 4727 4740
mp 737 4715 4741
intro 4742
intro 4743
mp 4581 1226 1226
intro 4745
intro 4746
mp 4583 1226 4747
intro 4748
dne 4749
mp 4581 4744 4750
intro 4751
mp 173 1226 1226
intro 4753
intro 4754
mp 4583 1226 4755
intro 4756
dne 4757
mp 173 4752 4758
intro 4759
* 1 112
+ 4761 17
= 4762 519
imp 4763 89
imp 1286 4764
imp 4765 89
subst 4766 364 193 1226 1226
mp 4584 4760 4767
intro 4768
mp 4575 1226 1226
intro 4770
intro 4771
mp 4577 1226 4772
intro 4773
dne 4774
mp 4575 4769 4775
intro 4776
mp 4572 1226 1226
intro 4778
intro 4779
mp 4577 1226 4780
intro 4781
dne 4782
mp 4572 4777 4783
intro 4784
= 1815 5
imp 4786 89
all 4787
imp 4788 89
* 1 364
+ 4790 127
= 4791 519
imp 4792 89
imp 4789 4793
imp 4794 89
subst 4795 364 193 1226 1226
mp 4578 4785 4796
mp 4568 1226 4797
intro 4798
gen 4799
mp 4535 4564 4800
intro 4801
dne 4802
intro 4803
intro 4804
gen 4805
gen 4806
gen 4807
gen 4808
gen 4809
gen 4810
mp 749 4532 4811
intro 4812
imp 363 268
imp 229 4814
all 4815
+ 364 17
+ 4817 1
= 4818 5
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4816 4823
imp 4824 89
imp 4825 89
imp 229 4826
imp 4827 89
imp 4828 89
all 4829
+ 512 112
+ 4831 1
= 4832 5
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 271 4837
imp 4838 89
imp 4839 89
imp 229 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
spec 281 113 1226
spec 4845 5 4846
* 563 5
s 4848
= 562 4849
imp 4850 89
all 4851
imp 4852 89
* 1 4849
+ 4854 127
= 17 4855
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 4853 4860
imp 4861 89
= 169 519
imp 4863 89
all 4864
imp 4865 89
s 2408
= 7 4867
imp 4868 89
all 4869
imp 4870 89
* 1 4867
+ 4872 5
= 888 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4871 4878
imp 4879 89
imp 4880 325
imp 4866 4881
all 4882
all 4883
imp 4884 89
imp 4862 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 699 650
imp 683 4894
all 4895
all 4896
imp 4897 89
all 4898
= 4589 5
imp 4900 89
all 4901
imp 4902 89
imp 1246 268
imp 229 4904
all 4905
imp 4880 650
imp 4866 4907
all 4908
all 4909
imp 4910 89
all 4911
imp 4912 89
imp 4597 4913
imp 4906 4914
imp 229 4915
* 168 888
s 4917
= 7 4918
imp 4919 89
all 4920
imp 4921 89
* 1 4918
+ 4923 5
= 865 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
imp 4931 650
imp 511 4932
all 4933
all 4934
imp 4935 89
all 4936
imp 4937 89
imp 2718 4938
imp 271 4939
imp 229 4940
all 4941
= 872 521
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 518 4947
imp 4948 89
imp 4949 650
imp 511 4950
all 4951
all 4952
imp 4953 89
all 4954
imp 4955 89
imp 2729 4956
imp 271 4957
imp 229 4958
all 4959
all 4960
spec 663 127 1226
spec 4961 112 4962
spec 4942 17 4963
spec 4916 1 4964
mp 229 4965 1226
mp 4816 4966 1226
= 4589 4817
imp 4968 89
all 4969
imp 4970 89
= 2697 4831
imp 4972 89
all 4973
imp 4974 89
imp 4836 4597
imp 4975 4976
= 2706 17
imp 4978 89
all 4979
imp 4980 89
imp 108 2718
imp 4981 4982
all 4983
spec 125 127 1226
spec 4984 2889 4985
spec 4977 1 4986
= 2889 2889
spec 4969 5 1226
refl 2889
law 4990
mp 4988 4989 4991
intro 4992
mp 4971 4987 4993
mp 4822 4994 1226
mp 4903 4967 4995
* 1289 5
s 4997
= 1815 4998
imp 4999 89
all 5000
imp 5001 89
* 1 4998
+ 5003 364
= 17 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5002 5009
imp 5010 89
imp 4931 325
imp 925 5012
all 5013
all 5014
imp 5015 89
imp 5011 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
* 563 112
s 5025
= 562 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 127
= 5 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
= 127 1034
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 1032 5044
imp 5045 89
= 112 1034
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 1032 5051
imp 5052 89
imp 5046 5053
imp 4866 5054
all 5055
all 5056
imp 5057 89
imp 5039 5058
imp 5059 89
imp 5060 89
all 5061
imp 1246 416
imp 229 5063
all 5064
imp 4601 497
imp 229 5066
all 5067
* 1289 127
s 5069
= 169 5070
imp 5071 89
all 5072
imp 5073 89
* 1 5070
+ 5075 17
= 5 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5074 5081
imp 5082 89
= 364 521
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 518 5088
imp 5089 89
imp 5090 535
imp 925 5091
all 5092
all 5093
imp 5094 89
imp 5083 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 264 5100
imp 5068 5101
imp 493 5102
imp 264 368
imp 229 5104
all 5105
= 169 384
imp 5107 89
all 5108
imp 5109 89
* 1 384
+ 5111 17
= 5 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
= 512 692
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 689 5124
imp 5125 89
= 112 692
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 689 5131
imp 5132 89
imp 5126 5133
imp 511 5134
all 5135
all 5136
imp 5137 89
imp 5119 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 363 5143
imp 5106 5144
imp 359 5145
all 5146
spec 551 1 1226
spec 550 5 5148
spec 5147 112 5149
spec 5103 17 5150
mp 225 5151 1226
mp 5065 5152 1226
= 4832 17
imp 5154 89
all 5155
imp 5156 89
= 113 4831
imp 5158 89
all 5159
imp 5160 89
+ 519 127
= 128 5162
imp 5163 89
all 5164
imp 5165 89
+ 5162 1
= 5167 5
imp 5168 89
all 5169
imp 5170 89
imp 5171 635
imp 5166 5172
= 4589 17
imp 5174 89
all 5175
imp 5176 89
imp 108 4903
imp 5177 5178
all 5179
spec 125 17 1226
spec 5180 4817 5181
spec 5173 5 5182
+ 17 364
= 5184 4817
spec 5159 364 1226
spec 2550 364 2551
mp 5185 5186 5187
intro 5188
mp 5161 5183 5189
mp 5157 5190 1226
mp 117 5153 5191
* 1863 5
s 5193
= 1820 5194
imp 5195 89
all 5196
imp 5197 89
* 1 5194
+ 5199 512
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5198 5205
imp 5206 89
= 169 888
imp 5208 89
all 5209
imp 5210 89
* 168 865
s 5212
= 7 5213
imp 5214 89
all 5215
imp 5216 89
* 1 5213
+ 5218 5
= 872 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5217 5224
imp 5225 89
imp 5226 325
imp 5211 5227
all 5228
all 5229
imp 5230 89
imp 5207 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
spec 5237 1 1226
imp 4880 5053
imp 4866 5241
all 5242
all 5243
imp 5244 89
imp 5039 5245
imp 5246 89
spec 5019 17 1226
mp 5039 1226 1226
= 364 2962
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 2960 5254
imp 5255 89
= 127 2962
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 2960 5261
imp 5262 89
imp 5256 5263
imp 4389 5264
= 364 692
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 689 5270
imp 5271 89
imp 5126 5272
imp 5211 5273
all 5274
spec 5275 5 1226
spec 5265 1 5276
mp 4866 5277 1226
s 2367
= 7 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 5
= 865 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
imp 5292 5256
imp 4389 5293
imp 5226 5126
imp 5211 5295
all 5296
spec 5297 5 1226
spec 5294 1 5298
mp 4866 5299 1226
mp 4880 5300 1226
mp 5046 5278 5301
intro 5302
intro 5303
gen 5304
gen 5305
mp 5244 5249 5306
intro 5307
mp 5247 5248 5308
intro 5309
mp 5021 5240 5310
intro 5311
intro 5312
mp 5057 1226 1226
intro 5314
intro 5315
mp 5059 1226 5316
intro 5317
dne 5318
mp 5057 5313 5319
intro 5320
intro 5249
intro 5322
mp 5059 1226 5323
intro 5324
dne 5325
mp 5039 5321 5326
intro 5327
mp 5060 5328 1226
mp 5239 1226 5329
intro 5330
gen 5331
mp 5062 5192 5332
intro 5333
dne 5334
mp 5024 1226 5335
intro 5336
gen 5337
mp 4899 4996 5338
intro 5339
dne 5340
intro 5341
mp 4822 1226 1226
intro 5343
intro 5344
mp 4824 1226 5345
intro 5346
dne 5347
mp 4822 5342 5348
intro 5349
mp 4816 1226 1226
intro 5351
intro 5352
mp 4824 1226 5353
intro 5354
dne 5355
mp 4816 5350 5356
intro 5357
mp 4825 1226 1226
intro 5359
intro 5360
mp 4827 1226 5361
intro 5362
dne 5363
mp 4825 5358 5364
intro 5365
mp 229 1226 1226
intro 5367
intro 5368
mp 4827 1226 5369
intro 5370
dne 5371
mp 229 5366 5372
intro 5373
mp 4828 5374 1226
mp 4893 1226 5375
intro 5376
gen 5377
mp 4830 4847 5378
intro 5379
dne 5380
gen 5381
gen 5382
gen 5383
gen 5384
mp 716 4813 5385
intro 5386
imp 699 5053
imp 1028 5388
all 5389
all 5390
imp 5391 89
all 5392
imp 5393 89
imp 264 5394
all 5395
spec 5395 5 1226
mp 3130 5397 3132
intro 5398
= 169 561
imp 5400 89
all 5401
imp 5402 89
imp 5403 5388
all 5404
all 5405
imp 5406 89
all 5407
imp 5408 89
imp 423 5409
imp 5395 5410
all 5411
= 169 0
imp 5413 89
all 5414
imp 5415 89
imp 5416 651
all 5417
all 5418
imp 5419 89
all 5420
imp 5421 89
imp 3159 5422
ind 5395
= 0 318
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 307 5429
imp 5430 89
imp 1041 5431
imp 5416 5432
all 5433
all 5434
spec 5420 0 1226
= 169 17
imp 5437 89
all 5438
imp 5439 89
spec 181 5 1226
= 665 0
imp 5442 89
all 5443
imp 5444 89
imp 97 1286
imp 5445 5446
= 562 17
imp 5448 89
all 5449
imp 5450 89
imp 108 2661
imp 5451 5452
all 5453
spec 125 6 1226
spec 5454 0 5455
spec 5447 5 5456
mp 5416 5457 1226
spec 97 5 1226
mp 3159 5458 5459
mp 5440 5441 5460
intro 5461
dne 5462
intro 5463
intro 5464
gen 5465
gen 5466
mp 5435 5436 5467
intro 5468
intro 5469
mp 5423 5424 5470
mp 264 1226 1226
= 169 563
imp 5473 89
all 5474
imp 5475 89
imp 4880 535
imp 5476 5477
all 5478
all 5479
imp 5480 89
all 5481
imp 5482 89
imp 2969 89
all 5484
imp 699 89
all 5486
imp 5487 89
= 888 318
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 307 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
all 5498
spec 335 364 1226
spec 5499 127 5500
spec 5488 5 5501
= 169 1289
imp 5503 89
all 5504
imp 5505 89
imp 4931 5133
imp 5506 5507
all 5508
all 5509
imp 5510 89
all 5511
imp 5512 89
= 5 3075
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 3074 5518
imp 5519 89
imp 5272 5133
imp 683 5521
all 5522
all 5523
imp 5524 89
imp 5520 5525
imp 5526 89
imp 5527 89
all 5528
= 59 512
imp 5530 89
all 5531
imp 5532 89
imp 1246 5533
imp 229 5534
all 5535
= 169 1269
imp 5537 89
all 5538
imp 5539 89
+ 1274 17
= 5 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5540 5546
imp 5547 89
= 512 4873
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 4871 5553
imp 5554 89
= 112 4873
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 4871 5560
imp 5561 89
imp 5555 5562
imp 4866 5563
all 5564
all 5565
imp 5566 89
imp 5548 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 1246 5572
imp 5536 5573
imp 2975 5574
= 59 519
imp 5576 89
all 5577
imp 5578 89
imp 264 5579
imp 229 5580
all 5581
* 283 519
s 5583
= 169 5584
imp 5585 89
all 5586
imp 5587 89
* 1 5584
+ 5589 17
= 5 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5588 5595
imp 5596 89
= 519 4924
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 4922 5602
imp 5603 89
= 112 4924
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 4922 5609
imp 5610 89
imp 5604 5611
imp 511 5612
all 5613
all 5614
imp 5615 89
imp 5597 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 4601 5621
imp 5582 5622
imp 1083 5623
all 5624
= 690 521
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 518 5630
imp 5631 89
imp 5632 535
imp 511 5633
all 5634
all 5635
imp 5636 89
imp 507 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 264 5642
imp 500 5643
imp 493 5644
all 5645
all 5646
spec 551 5 1226
spec 5647 112 5648
spec 5625 17 5649
spec 5575 1 5650
mp 359 5651 1226
= 8 519
imp 5653 89
all 5654
imp 5655 89
imp 5656 5533
imp 229 5657
spec 5658 1 1226
mp 229 5659 1226
= 128 512
imp 5661 89
all 5662
imp 5663 89
= 25 364
imp 5665 89
all 5666
imp 5667 89
imp 4903 108
imp 5668 5669
spec 124 112 3236
spec 5670 364 5671
mp 363 5672 1226
mp 5664 5673 1226
mp 4601 5660 5674
intro 5675
intro 5676
gen 5677
mp 371 5652 5678
= 2706 127
imp 5680 89
all 5681
imp 5682 89
= 25 690
imp 5684 89
all 5685
imp 5686 89
imp 2729 108
imp 5687 5688
spec 124 512 3236
spec 5689 112 5690
= 7 832
imp 5692 89
all 5693
imp 5694 89
+ 837 5
= 690 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5695 5701
imp 5702 89
= 8 690
imp 5704 89
all 5705
imp 5706 89
imp 5703 5707
= 8 888
imp 5709 89
all 5710
imp 5711 89
imp 4880 5712
all 5713
= 865 318
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 307 5719
imp 5720 89
= 8 865
imp 5722 89
all 5723
imp 5724 89
imp 5721 5725
all 5726
all 5727
spec 556 512 1226
spec 5728 364 5729
spec 5714 17 5730
spec 5708 1 5731
mp 2969 5732 1226
mp 5656 5691 5733
mp 5683 5734 1226
mp 363 5679 5735
= 169 1863
imp 5737 89
all 5738
imp 5739 89
imp 5226 5562
imp 5740 5741
all 5742
all 5743
imp 5744 89
all 5745
imp 5746 89
spec 5745 1 1226
= 5 364
imp 5749 89
= 512 890
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 887 5755
imp 5756 89
= 127 890
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 887 5762
imp 5763 89
imp 5757 5764
imp 864 5765
= 364 4924
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 4922 5771
imp 5772 89
imp 5604 5773
imp 925 5774
all 5775
spec 5776 5 1226
spec 5766 1 5777
mp 683 5778 1226
imp 1478 5757
imp 864 5780
imp 1736 5604
imp 925 5782
all 5783
spec 5784 5 1226
spec 5781 1 5785
mp 683 5786 1226
mp 4931 5787 1226
mp 5272 5779 5788
intro 5789
= 25 512
imp 5791 89
all 5792
imp 5793 89
imp 739 1286
imp 121 5795
spec 210 5 1226
spec 5796 364 5797
= 665 6
imp 5799 89
all 5800
imp 5801 89
imp 5802 121
spec 252 5 1226
spec 5803 364 5804
mp 5506 5805 1226
mp 5794 5798 5806
mp 5750 5807 1226
mp 683 5790 5808
mp 5133 1226 5809
intro 5810
* 6 690
s 5812
= 169 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 17
= 127 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
refl 5
law 5827
subst 3772 5 364 1226 5828
= 7 1291
imp 5830 89
all 5831
imp 5832 89
+ 1296 5
= 865 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5833 5839
imp 5840 89
* 1863 690
s 5842
= 7 5843
imp 5844 89
all 5845
imp 5846 89
* 1 5843
+ 5848 5
= 127 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5847 5854
imp 5855 89
= 562 1291
imp 5857 89
all 5858
imp 5859 89
+ 1296 127
= 865 5861
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 5860 5866
imp 5867 89
* 1863 865
s 5869
= 1815 5870
imp 5871 89
all 5872
imp 5873 89
* 1 5870
+ 5875 364
= 872 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
= 7 5870
imp 5884 89
all 5885
imp 5886 89
+ 5875 5
= 872 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5887 5893
imp 5894 89
imp 5895 3850
imp 5883 5896
* 1954 872
s 5898
= 169 5899
imp 5900 89
all 5901
imp 5902 89
* 1 5899
+ 5904 17
= 944 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5903 5910
imp 5911 89
= 7 5899
imp 5913 89
all 5914
imp 5915 89
+ 5904 5
= 944 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
imp 5924 104
imp 5912 5925
all 5926
spec 1615 364 1637
spec 5927 112 5928
spec 5897 1 5929
mp 5868 5930 1226
mp 5841 5931 1226
subst 5856 112 1 5932 1226
intro 5933
* 6 865
s 5935
= 169 5936
imp 5937 89
all 5938
imp 5939 89
* 1 5936
+ 5941 17
= 872 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5940 5947
imp 5948 89
refl 364
law 5950
subst 4215 364 5 5829 5951
subst 5949 5 364 5952 1226
mp 5841 5934 5953
subst 5826 364 5 5829 5954
mp 5133 1226 5955
intro 5956
mp 5750 5811 5957
intro 5958
dne 5959
intro 5960
intro 5961
gen 5962
gen 5963
mp 5510 5748 5964
intro 5965
intro 5966
mp 5524 1226 1226
intro 5968
intro 5969
mp 5526 1226 5970
intro 5971
dne 5972
mp 5524 5967 5973
intro 5974
mp 5520 1226 1226
intro 5976
intro 5977
mp 5526 1226 5978
intro 5979
dne 5980
mp 5520 5975 5981
intro 5982
mp 5527 5983 1226
mp 5747 1226 5984
intro 5985
gen 5986
mp 5529 5736 5987
intro 5988
dne 5989
mp 5513 1226 5990
intro 5991
gen 5992
mp 5485 5502 5993
intro 5994
dne 5995
mp 5483 1226 5996
intro 5997
gen 5998
mp 5393 5472 5999
intro 6000
dne 6001
intro 6002
mp 264 6003 3241
intro 6004
intro 6005
gen 6006
mp 5412 5471 6007
mp 5396 5399 6008
intro 6009
intro 6010
intro 6011
gen 6012
gen 6013
gen 6014
gen 6015
mp 664 5387 6016
intro 6017
+ 470 5
= 6019 364
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 616 6024
imp 6025 89
+ 470 17
= 6027 364
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 460 6032
imp 6033 89
= 665 847
imp 6035 89
all 6036
imp 6037 89
* 847 1
+ 6039 112
= 6040 512
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6038 6045
imp 6046 89
+ 6039 5
= 6048 512
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 851 6053
imp 6054 89
imp 6055 738
imp 6047 6056
* 1269 1
+ 6058 17
= 6059 519
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 5540 6064
imp 6065 89
+ 6058 5
= 6067 519
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 1273 6072
imp 6073 89
imp 6074 104
imp 6066 6075
all 6076
= 587 690
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 586 6082
imp 6083 89
= 289 690
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 287 6089
imp 6090 89
imp 6091 104
imp 6084 6092
all 6093
all 6094
spec 606 127 1226
spec 6095 302 6096
spec 6077 5 6097
spec 6057 1 6098
imp 860 6055
* 514 1
+ 6101 5
= 6102 519
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 518 6107
imp 6108 89
imp 528 6109
all 6110
= 690 318
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 307 6116
imp 6117 89
= 309 690
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 307 6123
imp 6124 89
imp 6118 6125
all 6126
all 6127
spec 611 127 1226
spec 6128 112 6129
spec 6111 17 6130
spec 6100 5 6131
mp 469 6132 1226
mp 6034 6099 6133
spec 6100 1 6131
mp 624 6135 1226
mp 6026 6134 6136
intro 6137
intro 6138
gen 6139
gen 6140
gen 6141
gen 6142
gen 6143
mp 631 6018 6144
intro 6145
mp 307 1226 1226
intro 6147
intro 6148
mp 324 1226 6149
intro 6150
dne 6151
mp 307 1226 6152
mp 322 1226 1226
intro 6154
intro 6155
mp 324 1226 6156
intro 6157
dne 6158
spec 6029 1 1226
* 428 5
+ 6161 17
= 6162 1
subst 4186 127 318 1226 4732
= 6162 42
= 470 461
spec 66 303 1226
spec 6166 1 6167
refl 309
law 6169
subst 6165 308 317 6168 6170
subst 6163 318 127 6164 6171
mp 310 6160 6172
intro 6173
mp 6031 1226 6174
intro 6175
gen 6176
mp 321 6159 6177
intro 6178
dne 6179
mp 313 6153 6180
intro 6181
intro 6182
gen 6183
gen 6184
gen 6185
gen 6186
mp 612 6146 6187
intro 6188
imp 573 89
all 6190
+ 568 17
= 569 6192
= 4718 2549
imp 6194 3649
spec 4724 17 4725
spec 6195 568 6196
+ 2607 127
= 6198 1
* 563 1
+ 6200 112
+ 2607 112
= 6201 6202
imp 264 738
imp 121 6204
spec 214 5 1226
spec 6205 1 6206
= 665 563
imp 6208 89
all 6209
imp 6210 89
= 562 1289
imp 6212 89
all 6213
imp 6214 89
+ 4848 112
= 6216 512
+ 6200 127
= 6218 512
imp 6219 204
imp 6217 6220
imp 6215 6221
= 1815 1863
imp 6223 89
all 6224
imp 6225 89
+ 4997 127
= 6227 519
* 1289 1
+ 6229 364
= 6230 519
imp 6231 204
imp 6228 6232
imp 6226 6233
all 6234
= 1820 1954
imp 6236 89
all 6237
imp 6238 89
+ 5193 364
= 6240 690
* 1863 1
+ 6242 17
= 6243 690
imp 6244 204
imp 6241 6245
imp 6239 6246
all 6247
all 6248
= 562 3497
imp 6250 89
all 6251
imp 6252 89
* 1954 5
+ 6254 112
= 6255 888
* 1954 1
+ 6257 17
= 6258 888
imp 6259 204
imp 6256 6260
imp 6253 6261
all 6262
all 6263
all 6264
all 4653
spec 581 364 1226
spec 6266 127 6267
spec 6265 17 6268
spec 6249 112 6269
spec 6235 1 6270
spec 6222 5 6271
mp 6211 6272 1226
mp 573 6273 1226
mp 570 6274 1226
mp 108 6207 6275
= 1815 1289
imp 6277 89
all 6278
imp 6279 89
= 6198 512
= 6201 512
imp 6282 264
imp 6281 6283
imp 6280 6284
= 1820 1863
imp 6286 89
all 6287
imp 6288 89
+ 4997 364
= 6290 519
+ 6229 127
= 6292 519
imp 6293 204
imp 6291 6294
imp 6289 6295
all 6296
= 1911 1954
imp 6298 89
all 6299
imp 6300 89
+ 5193 512
= 6302 690
imp 6303 6245
imp 6301 6304
all 6305
all 6306
spec 6265 112 6268
spec 6307 17 6308
spec 6297 5 6309
spec 6285 1 6310
mp 567 6311 1226
mp 570 6312 1226
mp 573 6313 1226
mp 204 6276 6314
subst 3772 5 1 6315 5828
subst 1066 1 5 6316 3309
refl 6192
law 6318
subst 6203 5 1 6317 6319
= 1 6216
refl 572
law 6322
subst 6321 572 364 1226 6323
subst 3651 572 6192 6320 6324
subst 6199 364 6192 6325 1226
mp 6193 6197 6326
mp 3336 1226 6327
intro 6328
gen 6329
mp 6191 1226 6330
intro 6331
dne 6332
mp 37 1226 6333
intro 6334
gen 6335
mp 590 1226 6336
intro 6337
dne 6338
intro 6339
mp 598 1226 1226
intro 6341
intro 6342
mp 600 1226 6343
intro 6344
dne 6345
mp 598 6340 6346
intro 6347
mp 287 1226 1226
intro 6349
intro 6350
mp 600 1226 6351
intro 6352
dne 6353
mp 287 6348 6354
intro 6355
mp 601 6356 1226
intro 6357
mp 591 1226 1226
intro 6359
intro 6360
mp 593 1226 6361
intro 6362
dne 6363
mp 591 6358 6364
intro 6365
mp 586 1226 1226
intro 6367
intro 6368
mp 593 1226 6369
intro 6370
dne 6371
mp 586 6366 6372
intro 6373
mp 594 6374 1226
intro 6375
intro 6376
gen 6377
gen 6378
gen 6379
gen 6380
mp 607 6189 6381
intro 6382
s 6198
+ 6384 1
= 6385 6198
imp 6386 89
all 6387
imp 6388 89
spec 181 569 1226
+ 6216 1
= 6391 6198
imp 6392 89
all 6393
imp 6394 89
= 6385 6216
imp 6396 89
all 6397
imp 6398 89
* 1289 112
+ 6400 364
s 6401
+ 6402 1
+ 2620 127
= 6403 6404
imp 6405 89
all 6406
imp 6407 89
+ 6404 1
= 6409 5
imp 6410 89
all 6411
imp 6412 89
= 6403 5
imp 6414 89
all 6415
imp 6416 89
imp 6413 6417
imp 6408 6418
* 1863 127
+ 6420 512
s 6421
+ 6422 1
= 6423 17
imp 6424 89
all 6425
imp 6426 89
= 6423 5
imp 6428 89
all 6429
imp 6430 89
imp 108 6431
imp 6427 6432
all 6433
s 569
spec 125 6435 1226
spec 6434 572 6436
spec 6419 569 6437
+ 2607 563
+ 6439 1
= 6440 6216
imp 6441 89
all 6442
imp 6443 89
= 6385 6439
imp 6445 89
all 6446
imp 6447 89
+ 6400 1289
= 6403 6449
imp 6450 89
all 6451
imp 6452 89
+ 6449 1
= 6454 5
imp 6455 89
all 6456
imp 6457 89
imp 6458 6417
imp 6453 6459
+ 568 561
spec 6434 6461 6436
spec 6460 572 6462
+ 2607 561
+ 6464 1
= 6465 6439
imp 6466 89
all 6467
imp 6468 89
= 6385 6464
imp 6470 89
all 6471
imp 6472 89
+ 6400 563
= 6403 6474
imp 6475 89
all 6476
imp 6477 89
+ 6474 1
= 6479 5
imp 6480 89
all 6481
imp 6482 89
imp 6483 6417
imp 6478 6484
+ 568 283
spec 6434 6486 6436
spec 6485 6461 6487
= 6435 6486
= 6384 1
imp 6490 6417
spec 110 6435 1226
spec 6491 6486 6492
= 1 6464
addS 568 112
law 6495
refl 6486
law 6497
subst 6494 6486 6435 6496 6498
mp 6489 6493 6499
mp 6473 6488 6500
= 2608 2607
imp 6502 89
all 6503
imp 6504 89
+ 6400 1
= 6506 6400
imp 6507 89
all 6508
imp 6509 89
+ 6400 5
= 6479 6511
imp 6512 89
all 6513
imp 6514 89
imp 4789 6515
imp 6510 6516
+ 6420 1
= 6518 6420
imp 6519 89
all 6520
imp 6521 89
+ 6420 17
+ 6523 1
+ 6420 5
= 6524 6525
imp 6526 89
all 6527
imp 6528 89
imp 108 6529
imp 6522 6530
all 6531
* 1954 364
+ 6533 1
= 6534 112
imp 6535 89
all 6536
imp 6537 89
+ 6533 17
+ 6539 1
= 6540 135
imp 6541 89
all 6542
imp 6543 89
imp 108 6544
imp 6538 6545
all 6546
all 6547
spec 144 568 1226
spec 6548 568 6549
spec 6532 283 6550
spec 6517 561 6551
spec 92 568 1226
mp 6505 6552 6553
mp 567 6554 1226
mp 6469 6501 6555
mp 6448 6463 6556
+ 4848 1
= 6558 6216
imp 6559 89
all 6560
imp 6561 89
= 6440 4848
imp 6563 89
all 6564
imp 6565 89
= 6454 2620
imp 6567 89
all 6568
imp 6569 89
= 2621 5
imp 6571 89
all 6572
imp 6573 89
imp 6574 6458
imp 6570 6575
+ 6420 1863
+ 6577 1
= 6578 17
imp 6579 89
all 6580
imp 6581 89
= 6578 5
imp 6583 89
all 6584
imp 6585 89
imp 108 6586
imp 6582 6587
all 6588
spec 125 6461 1226
spec 6589 571 6590
spec 6576 572 6591
* 563 168
+ 6593 1
= 6594 4848
imp 6595 89
all 6596
imp 6597 89
= 6440 6593
imp 6599 89
all 6600
imp 6601 89
* 1289 283
= 6454 6603
imp 6604 89
all 6605
imp 6606 89
+ 6603 1
= 6608 5
imp 6609 89
all 6610
imp 6611 89
imp 6612 6458
imp 6607 6613
* 561 6
spec 6589 6615 6590
spec 6614 571 6616
= 6461 6615
= 6439 1
imp 6619 6458
spec 110 6461 1226
spec 6620 6615 6621
= 1 6593
mulS 561 5
law 6624
refl 6615
law 6626
subst 6623 6615 6461 6625 6627
mp 6618 6622 6628
mp 6602 6617 6629
= 1815 563
imp 6631 89
all 6632
imp 6633 89
= 1820 1289
imp 6635 89
all 6636
imp 6637 89
= 6608 4997
imp 6639 89
all 6640
imp 6641 89
imp 1286 6642
imp 6638 6643
= 1911 1863
imp 6645 89
all 6646
imp 6647 89
* 1863 17
+ 6649 1
= 6650 5193
imp 6651 89
all 6652
imp 6653 89
imp 108 6654
imp 6648 6655
all 6656
= 3894 112
imp 6658 89
all 6659
imp 6660 89
* 1954 17
+ 6662 1
= 6663 148
imp 6664 89
all 6665
imp 6666 89
imp 108 6667
imp 6661 6668
all 6669
all 6670
spec 157 561 1226
spec 6671 561 6672
spec 6657 6 6673
spec 6644 1 6674
spec 92 561 1226
mp 6634 6675 6676
mp 186 6677 1226
mp 6598 6630 6678
mp 6566 6592 6679
= 572 572
spec 6560 17 1226
mp 6681 6682 6323
intro 6683
mp 6562 6680 6684
mp 6444 6557 6685
mp 6399 6438 6686
= 572 569
= 6216 1
imp 6689 6413
spec 110 572 1226
spec 6690 569 6691
= 1 6198
refl 569
law 6694
subst 6693 569 364 1226 6695
subst 6689 364 569 6696 1226
mp 6688 6692 6697
mp 6395 6687 6698
mp 6389 6390 6699
intro 6700
imp 204 89
spec 559 1 1226
spec 558 5 6703
mp 6702 6704 1226
mp 186 6701 6705
intro 6706
dne 6707
intro 6708
intro 6709
intro 6710
gen 6711
gen 6712
gen 6713
gen 6714
gen 6715
gen 6716
mp 582 6383 6717
intro 6718
imp 1066 89
spec 210 1 1226
spec 209 5 6721
imp 272 264
spec 206 5 1226
spec 6723 1 6724
mp 200 6725 1226
mp 204 6722 6726
imp 738 121
spec 110 5 1226
spec 6728 1 6729
subst 1066 1 5 1226 3309
mp 104 6730 6731
mp 108 1226 6732
intro 6733
mp 6720 6727 6734
intro 6735
gen 6736
gen 6737
mp 560 6719 6738
intro 6739
+ 5 317
= 6741 127
spec 5666 317 1226
* 5 428
+ 17 6744
= 6745 1
= 25 42
spec 15 5 1226
spec 6747 317 6748
subst 6746 318 127 6164 6749
mp 6742 6743 6750
intro 6751
mp 5668 1226 6752
intro 6753
gen 6754
mp 321 6159 6755
intro 6756
dne 6757
intro 6758
gen 6759
gen 6760
gen 6761
gen 6762
mp 557 6740 6763
intro 6764
s 4677
* 6766 1
* 847 17
s 6768
= 6767 6769
imp 6770 89
all 6771
imp 6772 89
imp 756 6773
all 6774
imp 6775 89
all 6776
imp 204 368
imp 229 6778
all 6779
* 6 512
s 6781
* 6782 1
* 2956 17
s 6784
= 6783 6785
imp 6786 89
all 6787
imp 6788 89
imp 423 6789
all 6790
imp 6791 89
all 6792
imp 6793 89
imp 6780 6794
imp 359 6795
spec 442 17 1226
spec 6796 5 6797
mp 493 6798 1226
mp 500 6799 1226
+ 852 112
= 5 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6038 6806
imp 6807 89
imp 699 5133
imp 683 6809
all 6810
all 6811
imp 6812 89
imp 6808 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
s 6161
* 427 364
+ 6820 17
* 6819 6821
+ 364 6822
= 6823 462
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 460 6828
imp 6829 89
* 1269 112
s 6831
* 1268 519
+ 6833 127
* 6832 6834
+ 519 6835
= 6836 521
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 518 6841
imp 6842 89
imp 528 6843
imp 511 6844
all 6845
all 6846
imp 6847 89
imp 6830 6848
imp 6849 89
s 308
* 302 127
+ 6852 5
* 6851 6853
+ 127 6854
spec 6816 6855 1226
= 25 427
imp 6857 89
all 6858
imp 6859 89
imp 121 5802
spec 175 5 1226
spec 6861 302 6862
= 128 427
imp 6864 89
all 6865
imp 6866 89
= 25 127
imp 6868 89
all 6869
imp 6870 89
imp 4903 121
imp 4588 6872
= 128 17
imp 6874 89
all 6875
imp 6876 89
imp 108 635
imp 6877 6878
all 6879
spec 125 5 1226
spec 6880 112 6881
spec 6873 302 6882
mp 6871 6883 1226
* 51 127
+ 6885 1
= 6886 427
imp 6887 89
all 6888
imp 6889 89
= 128 6885
imp 6891 89
all 6892
imp 6893 89
= 4589 816
imp 6895 89
all 6896
imp 6897 89
+ 816 1
= 6899 5
imp 6900 89
all 6901
imp 6902 89
imp 6903 4903
imp 6898 6904
= 2697 17
imp 6906 89
all 6907
imp 6908 89
imp 108 4597
imp 6909 6910
all 6911
spec 125 112 1226
spec 6912 1010 6913
spec 6905 302 6914
= 112 1010
imp 3850 4903
spec 110 112 1226
spec 6917 1010 6918
= 1 6885
spec 56 112 1226
refl 1010
law 6922
subst 6920 1010 112 6921 6923
mp 6916 6919 6924
mp 6894 6915 6925
= 6899 568
imp 6927 89
all 6928
imp 6929 89
imp 4903 6930
imp 4544 6931
= 216 563
imp 6933 89
all 6934
imp 6935 89
* 51 17
+ 6937 1
= 6938 4848
imp 6939 89
all 6940
imp 6941 89
imp 108 6942
imp 6936 6943
all 6944
= 6938 148
imp 6946 89
all 6947
imp 6948 89
imp 108 6949
imp 493 6950
all 6951
all 6952
spec 157 51 1226
spec 6953 168 6954
spec 6945 112 6955
spec 6932 112 6956
spec 220 17 1226
mp 4540 6957 6958
mp 1326 6959 1328
mp 6890 6926 6960
mp 6867 6884 6961
mp 6860 6863 6962
mp 460 1226 6963
* 1 6853
+ 6965 127
* 6966 303
+ 6967 5
= 6855 6968
spec 6825 6966 1226
s 470
* 6971 6821
+ 364 6972
* 1 6821
+ 6974 364
* 6975 428
+ 6976 17
= 6973 6977
s 6039
* 846 512
+ 6980 5
* 6979 6981
+ 512 6982
* 1 6981
+ 6984 512
* 6985 847
+ 6986 5
= 6983 6987
all 6988
s 6058
* 1268 17
+ 6991 5
* 6990 6992
+ 17 6993
* 1 6992
+ 6995 17
* 6996 1269
+ 6997 5
= 6994 6998
all 6999
all 7000
spec 455 302 1226
spec 7001 127 7002
spec 6989 5 7003
spec 6978 1 7004
mp 6969 6970 7005
intro 7006
mp 6827 6964 7007
intro 7008
mp 6830 1226 7009
= 6101 6835
imp 7011 89
all 7012
imp 7013 89
= 690 5590
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 5588 7019
imp 7020 89
* 5584 1
= 7022 5
imp 7023 89
all 7024
imp 7025 89
+ 690 5
= 7027 5590
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 5588 7032
imp 7033 89
imp 7026 7034
imp 7021 7035
+ 6980 112
* 6769 7037
* 561 690
s 7039
= 169 7040
imp 7041 89
all 7042
imp 7043 89
* 1 7040
+ 7045 17
= 888 7046
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 7044 7051
imp 7052 89
* 7040 1
= 7054 5
imp 7055 89
all 7056
imp 7057 89
+ 888 5
= 7059 7046
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7044 7064
imp 7065 89
imp 7058 7066
imp 7053 7067
all 7068
= 169 5279
imp 7070 89
all 7071
imp 7072 89
+ 5284 17
= 865 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 7073 7079
imp 7080 89
* 5279 1
= 7082 5
imp 7083 89
all 7084
imp 7085 89
= 2473 7074
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7073 7091
imp 7092 89
imp 7086 7093
imp 7081 7094
all 7095
all 7096
= 872 462
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 460 7102
imp 7103 89
= 2487 462
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 460 7109
imp 7110 89
imp 474 7111
imp 7104 7112
all 7113
all 7114
all 7115
spec 488 512 1226
spec 7116 364 7117
spec 7097 5 7118
spec 7069 1 7119
spec 7036 7038 7120
mp 528 7121 1226
= 6101 6832
imp 7123 89
all 7124
imp 7125 89
* 1306 127
s 7127
= 7022 7128
imp 7129 89
all 7130
imp 7131 89
* 7128 5
= 7022 7133
imp 7134 89
all 7135
imp 7136 89
imp 7132 7137
= 7054 17
imp 7139 89
all 7140
imp 7141 89
= 7054 69
imp 7143 89
all 7144
imp 7145 89
imp 7142 7146
all 7147
spec 249 6766 1226
spec 7148 6769 7149
spec 7138 7037 7150
* 6 519
s 7152
* 7153 1
= 7154 7128
imp 7155 89
all 7156
imp 7157 89
imp 4172 7158
spec 7159 5 1226
mp 511 7160 1226
mp 7126 7151 7161
mp 7014 7122 7162
intro 7163
intro 7164
gen 7165
gen 7166
mp 6847 7010 7167
intro 7168
mp 6850 6856 7169
intro 7170
mp 6818 1226 7171
intro 7172
gen 7173
mp 6777 6800 7174
intro 7175
dne 7176
intro 7177
intro 7178
intro 7179
gen 7180
gen 7181
gen 7182
gen 7183
mp 552 6765 7184
intro 7185
mp 460 1226 1226
intro 7187
intro 7188
mp 468 1226 7189
intro 7190
dne 7191
mp 460 1226 7192
mp 466 1226 1226
intro 7194
intro 7195
mp 468 1226 7196
intro 7197
dne 7198
+ 512 17
= 7200 6801
imp 7201 89
all 7202
imp 7203 89
= 6039 17
imp 7205 89
all 7206
+ 519 112
+ 1274 127
= 7208 7209
imp 7210 89
all 7211
imp 7212 89
* 8 847
+ 7214 112
= 7200 7215
spec 7211 8 1226
* 18 1269
+ 7218 127
= 2549 7219
* 5 847
+ 7221 112
= 1 519
refl 512
law 7224
subst 7223 512 7222 1226 7225
* 17 1269
+ 7227 127
+ 7228 1
= 7229 7219
* 1269 5
= 1 7231
refl 6039
law 7233
subst 7232 6039 17 1226 7234
refl 17
law 7236
subst 769 17 6039 7235 7237
+ 7228 7231
= 7239 1
* 127 364
* 1 7241
* 5 7241
* 5 364
+ 7244 112
+ 7243 7245
+ 5 7246
+ 4790 7247
+ 7242 7248
+ 1 7249
= 1 7219
= 7219 1
+ 7243 7244
+ 5 7253
+ 4790 7254
+ 7242 7255
+ 1 7256
+ 7257 112
* 364 512
* 5 7259
* 5 512
* 17 7259
* 17 512
+ 7262 7263
+ 17 7264
+ 7261 7265
+ 7260 7266
+ 5 7267
+ 7268 127
= 7269 1
+ 7256 112
+ 1 7271
+ 7267 127
+ 5 7273
= 7274 8
= 7273 1
+ 7255 112
+ 7242 7277
+ 7266 127
+ 7260 7279
+ 7260 1
= 7280 7281
= 7279 1
+ 7254 112
+ 4790 7284
+ 7265 127
+ 7261 7286
+ 7261 1
= 7287 7288
= 7286 1
+ 7253 112
+ 5 7291
+ 7264 127
+ 17 7293
= 7294 25
+ 7264 1
+ 7263 1
+ 7262 7297
= 7296 7298
* 512 519
* 112 7300
+ 7301 5
+ 7302 1
+ 7301 8
= 7303 7304
all 7305
spec 23 7243 1226
spec 7306 7244 7307
spec 7299 112 7308
refl 7292
law 7310
subst 7295 7291 7246 7309 7311
+ 7265 1
+ 17 7296
= 7313 7314
+ 112 8
= 159 7316
all 7317
spec 23 5 1226
spec 7318 7253 7319
spec 7315 112 7320
subst 7290 7292 7247 7312 7321
refl 7285
law 7323
subst 7289 7284 7247 7322 7324
+ 7266 1
+ 7261 7313
= 7326 7327
+ 1168 5
+ 7329 1
+ 1168 8
= 7330 7331
all 7332
spec 23 4790 1226
spec 7333 7254 7334
spec 7328 112 7335
subst 7283 7285 7248 7325 7336
refl 7278
law 7338
subst 7282 7277 7248 7337 7339
+ 7267 1
+ 7260 7326
= 7341 7342
* 17 7300
+ 7344 5
+ 7345 1
+ 7344 8
= 7346 7347
all 7348
spec 23 7242 1226
spec 7349 7255 7350
spec 7343 112 7351
subst 7276 7278 7249 7340 7352
refl 7272
law 7354
subst 7275 7271 7249 7353 7355
+ 7268 1
+ 5 7341
= 7357 7358
spec 23 1 1226
spec 22 7256 7360
spec 7359 112 7361
subst 7270 7272 7250 7356 7362
= 7219 4718
= 7218 1
+ 7241 364
+ 51 7366
* 13 7367
+ 5 17
+ 7259 512
+ 51 7370
* 7369 7371
= 7372 1
+ 7242 4790
+ 1 7374
+ 7375 7254
+ 7260 7261
+ 5 7377
+ 7378 7265
= 7379 1
+ 7374 7254
+ 1 7381
+ 7377 7265
+ 5 7383
= 7384 8
+ 7377 1
+ 7260 7288
= 7386 7387
spec 7349 4790 7350
spec 7388 7254 7389
refl 7382
law 7391
subst 7385 7381 7256 7390 7392
+ 7378 1
+ 5 7386
= 7394 7395
spec 22 7374 7360
spec 7396 7254 7397
subst 7380 7382 7257 7393 7398
* 1 7367
* 5 7367
+ 7400 7401
* 5 7371
* 17 7371
+ 7403 7404
= 7405 1
+ 7375 7401
+ 7378 7404
= 7408 7394
= 7404 1
* 5 51
* 5 7366
+ 7411 7412
* 17 51
* 17 7370
+ 7414 7415
= 7416 1
+ 5 7412
+ 17 7415
= 7419 25
+ 7259 1
* 17 7421
+ 7262 70
= 7422 7423
* 112 8
+ 148 238
= 7425 7426
all 7427
spec 74 5 1226
spec 7428 7241 7429
spec 7424 364 7430
refl 7418
law 7432
subst 7420 7412 7253 7431 7433
+ 1 7415
= 7416 7435
spec 53 5 1226
refl 7413
law 7438
subst 7436 7411 5 7437 7439
subst 7417 7418 7254 7434 7440
* 17 216
+ 7414 70
= 7442 7443
spec 7428 51 7429
spec 7444 7366 7445
subst 7410 7413 7254 7441 7446
refl 7407
law 7448
subst 7409 7401 7254 7447 7449
+ 1 7404
= 7405 7451
= 7403 1
* 1 7366
+ 52 7454
* 5 7370
+ 7411 7456
= 7457 1
+ 1 7454
+ 5 7456
= 7460 8
* 5 7421
+ 7260 59
= 7462 7463
spec 74 1 1226
spec 73 7241 7465
spec 7464 364 7466
refl 7459
law 7468
subst 7461 7454 7374 7467 7469
+ 1 7456
= 7457 7471
spec 53 1 1226
refl 7455
law 7474
subst 7472 52 1 7473 7475
subst 7458 7459 7375 7470 7476
* 5 216
+ 7411 59
= 7478 7479
spec 73 51 7465
spec 7480 7366 7481
subst 7453 7455 7375 7477 7482
refl 7402
law 7484
subst 7452 7400 7375 7483 7485
subst 7406 7407 7376 7450 7486
* 7369 1
+ 59 70
= 7488 7489
spec 80 1 1226
spec 79 5 7491
spec 7490 7367 7492
subst 7373 7402 7376 7487 7493
subst 7373 7376 7257 7399 7494
* 13 847
* 7369 1269
= 7497 7488
= 1269 1
+ 7366 51
+ 7370 51
= 7501 1
+ 51 364
+ 7241 7503
+ 7259 216
+ 51 7421
= 7505 7506
+ 7300 8
+ 7300 1
+ 5 7509
= 7508 7510
all 7511
spec 34 7241 1226
spec 7512 51 7513
spec 7507 364 7514
+ 364 51
+ 7241 7516
+ 512 51
+ 7259 7518
= 7519 7421
+ 1 512
= 2697 7521
spec 15 364 1226
spec 7522 51 7523
refl 7517
law 7525
subst 7520 7516 7503 7524 7526
+ 7370 1
+ 7259 2697
= 7528 7529
+ 7300 5
+ 7531 1
= 7532 7508
all 7533
spec 23 7241 1226
spec 7534 364 7535
spec 7530 51 7536
subst 7502 7517 7504 7527 7537
subst 7502 7504 7367 7515 7538
s 7366
= 1 7501
+ 7366 0
s 7542
+ 7370 0
s 7544
= 7545 193
add0 7366
law 7547
refl 7543
law 7549
subst 7546 7542 7366 7548 7550
addS 7366 0
law 7552
subst 7502 7543 7540 7551 7553
refl 7500
law 7555
subst 7541 7500 7540 7554 7556
= 1269 193
= 1268 1
+ 51 127
* 7560 364
* 7503 512
= 7562 1
+ 364 7241
spec 7522 7241 7523
+ 816 7241
* 51 512
+ 7567 7259
+ 1 7259
= 7568 7569
spec 56 364 1226
refl 7566
law 7572
subst 7570 816 364 7571 7573
* 7503 1
+ 55 2976
= 7575 7576
spec 2539 127 2540
spec 7577 364 7578
subst 7563 7566 7564 7574 7579
subst 7563 7564 7366 7565 7580
* 1 512
= 1268 7582
= 563 1
+ 127 51
= 4589 4721
spec 15 127 1226
spec 7586 51 7587
= 1 7516
= 7516 1
+ 127 0
s 7591
+ 364 0
s 7593
= 7594 193
add0 127
law 7596
refl 7592
law 7598
subst 7595 7591 127 7597 7599
addS 127 0
law 7601
subst 7590 7592 561 7600 7602
refl 7585
law 7604
subst 7589 7585 561 7603 7605
subst 7584 7585 7560 7588 7606
refl 846
law 7608
subst 7583 561 7560 7607 7609
subst 7559 7561 7366 7581 7610
refl 847
law 7612
subst 7558 846 7366 7611 7613
subst 7499 7540 7500 7557 7614
subst 7499 7500 7367 7539 7615
refl 7496
law 7617
subst 7498 847 7367 7616 7618
= 7218 1274
spec 6747 1 6748
refl 7214
law 7622
subst 7620 8 13 7621 7623
subst 7365 7496 7368 7619 7624
subst 7365 7368 7257 7495 7625
refl 7215
law 7627
subst 7364 7214 7257 7626 7628
subst 7252 7258 7250 7363 7629
subst 7251 7215 7250 7630 7628
+ 7247 7375
+ 7263 127
+ 7262 7633
+ 17 7634
+ 7635 7378
= 7636 1
+ 4790 7246
+ 7242 7638
+ 1 7639
+ 5 7640
+ 7261 7634
+ 7260 7642
+ 5 7643
+ 17 7644
= 7645 1
+ 5 7639
+ 1 7647
+ 17 7643
+ 5 7649
= 7650 8
= 7649 1
+ 5 7638
+ 7242 7653
+ 17 7642
+ 7260 7655
= 7656 7281
+ 17 7288
+ 7261 25
= 7658 7659
+ 5 113
= 7316 7661
all 7662
spec 34 5 1226
spec 7663 4790 7664
spec 7660 7246 7665
refl 7654
law 7667
subst 7657 7653 7248 7666 7668
+ 17 7281
+ 7260 25
= 7670 7671
spec 7663 7242 7664
spec 7672 7638 7673
subst 7652 7654 7249 7669 7674
refl 7648
law 7676
subst 7651 7647 7249 7675 7677
spec 7663 1 7664
spec 32 7639 7679
subst 7646 7648 7250 7678 7680
+ 7246 7375
+ 5 7682
+ 7634 7378
+ 17 7684
= 7685 25
= 7684 1
+ 4790 7245
+ 7242 7688
+ 1 7689
+ 7243 7690
+ 7261 7633
+ 7260 7692
+ 5 7693
+ 7262 7694
= 7695 1
+ 7243 7689
+ 1 7697
+ 7262 7693
+ 5 7699
= 7700 8
= 7699 1
+ 7243 7688
+ 7242 7703
+ 7262 7692
+ 7260 7705
= 7706 7281
+ 7262 7288
+ 7262 1
+ 7261 7709
= 7708 7710
+ 7301 1
+ 5 7712
= 7304 7713
all 7714
spec 34 7243 1226
spec 7715 4790 7716
spec 7711 7245 7717
refl 7704
law 7719
subst 7707 7703 7638 7718 7720
+ 7262 7281
+ 7260 7709
= 7722 7723
spec 7715 7242 7716
spec 7724 7688 7725
subst 7702 7704 7639 7721 7726
refl 7698
law 7728
subst 7701 7697 7639 7727 7729
+ 7262 8
+ 5 7709
= 7731 7732
spec 7715 1 7716
spec 7733 7689 7734
subst 7696 7698 7640 7730 7735
+ 7245 7375
+ 7243 7737
+ 7633 7378
+ 7262 7739
= 7740 7709
= 7739 1
+ 4790 112
+ 7242 7743
+ 1 7744
+ 7244 7745
+ 7261 127
+ 7260 7747
+ 5 7748
+ 7263 7749
= 7750 1
+ 7244 7744
+ 1 7752
+ 7263 7748
+ 5 7754
= 7755 8
= 7754 1
+ 7244 7743
+ 7242 7758
+ 7263 7747
+ 7260 7760
= 7761 7281
+ 7263 7288
+ 7261 7297
= 7763 7764
* 112 519
+ 7766 8
+ 7766 1
+ 5 7768
= 7767 7769
all 7770
spec 34 7244 1226
spec 7771 4790 7772
spec 7765 112 7773
refl 7759
law 7775
subst 7762 7758 7688 7774 7776
+ 7263 7281
+ 7260 7297
= 7778 7779
spec 7771 7242 7772
spec 7780 7743 7781
subst 7757 7759 7689 7777 7782
refl 7753
law 7784
subst 7756 7752 7689 7783 7785
+ 7263 8
+ 5 7297
= 7787 7788
spec 7771 1 7772
spec 7789 7744 7790
subst 7751 7753 7690 7786 7791
+ 112 7375
+ 7244 7793
+ 127 7378
+ 7263 7795
= 7796 7297
= 7795 1
+ 112 7374
+ 1 7799
+ 127 7377
+ 5 7801
= 7802 8
= 7801 1
+ 112 4790
+ 7242 7805
+ 127 7261
+ 7260 7807
= 7808 7281
= 128 4718
spec 15 112 1226
spec 7810 4790 7811
refl 7806
law 7813
subst 7809 7805 7743 7812 7814
+ 127 7281
+ 7260 128
= 7816 7817
+ 364 8
+ 5 4589
= 7819 7820
all 7821
spec 34 112 1226
spec 7822 7242 7823
spec 7818 4790 7824
subst 7804 7806 7744 7815 7825
refl 7800
law 7827
subst 7803 7799 7744 7826 7828
+ 127 8
+ 5 128
= 7830 7831
spec 7822 1 7823
spec 7832 7374 7833
subst 7798 7800 7745 7829 7834
refl 7794
law 7836
subst 7797 7793 7745 7835 7837
+ 7633 1
+ 7263 128
= 7839 7840
+ 7766 5
+ 7842 1
= 7843 7767
all 7844
spec 23 7244 1226
spec 7845 112 7846
spec 7841 7375 7847
subst 7742 7794 7746 7838 7848
subst 7742 7746 7690 7792 7849
refl 7738
law 7851
subst 7741 7737 7690 7850 7852
+ 7634 1
+ 7262 7839
= 7854 7855
spec 7306 7245 7307
spec 7856 7375 7857
subst 7687 7738 7691 7853 7858
subst 7687 7691 7640 7736 7859
refl 7683
law 7861
subst 7686 7682 7640 7860 7862
+ 7635 1
+ 17 7854
= 7864 7865
spec 7318 7246 7319
spec 7866 7375 7867
subst 7637 7683 7641 7863 7868
subst 7637 7641 7250 7681 7869
+ 7247 6039
+ 7635 7231
= 7872 7864
= 7231 1
* 7367 1
* 7371 5
= 7876 1
* 7366 1
+ 55 7878
* 7370 5
+ 1042 7880
= 7881 1
+ 1 7878
+ 5 7880
= 7884 8
= 7880 1
* 7241 1
+ 7887 2976
* 7259 5
+ 7889 4373
= 7890 1
+ 7242 2976
+ 7260 4373
= 7893 7281
= 1084 7582
spec 66 364 1226
spec 7895 1 7896
refl 7892
law 7898
subst 7894 2976 4790 7897 7899
+ 1 4373
= 7890 7901
= 7889 1
* 127 4790
* 364 7261
= 7905 1
* 1 127
* 7907 364
* 7244 1
* 5 2976
= 7909 7910
spec 86 1 1226
spec 85 127 7912
spec 7911 364 7913
* 2940 364
* 4352 512
= 7916 7582
= 2976 4790
spec 66 127 1226
spec 7918 1 7919
refl 7915
law 7921
subst 7917 2940 7907 7920 7922
= 1 7916
* 4352 1
* 364 59
= 7925 7926
* 4373 1
* 512 59
= 7928 7929
all 7930
spec 86 127 1226
spec 7931 1 7932
spec 7927 364 7933
subst 7924 7915 7904 7934 7922
subst 7906 7915 7908 7923 7935
subst 7906 7908 7242 7914 7936
* 127 2976
* 364 4373
= 7939 2976
refl 7938
law 7941
subst 7940 2976 4790 7897 7942
* 7259 1
* 364 1084
= 7944 7945
spec 7931 364 7932
spec 7946 1 7947
subst 7903 7938 7904 7943 7948
subst 7903 7904 7242 7937 7949
refl 7888
law 7951
subst 7902 7887 7242 7950 7952
subst 7891 7892 7374 7900 7953
* 7370 1
+ 7944 1084
= 7955 7956
* 7531 1
* 7300 1
+ 7959 59
= 7958 7960
all 7961
spec 80 7241 1226
spec 7962 364 7963
spec 7957 1 7964
subst 7886 7888 7374 7954 7965
refl 7883
law 7967
subst 7885 7878 7374 7966 7968
+ 1 7880
= 7881 7970
refl 7879
law 7972
subst 7971 55 1 3204 7973
subst 7882 7883 7375 7969 7974
* 7371 1
+ 55 7955
= 7976 7977
spec 2539 7366 2540
spec 7978 1 7979
subst 7877 7879 7375 7975 7980
= 7231 64
subst 7982 847 7367 7616 7234
subst 7874 7875 7375 7981 7983
refl 7871
law 7985
subst 7873 6039 7375 7984 7986
+ 1 7231
= 7239 7988
= 7228 1
= 7228 4718
= 7227 1
= 7227 70
refl 7221
law 7994
subst 7993 847 7367 7616 7995
subst 7992 7401 7254 7447 7996
refl 7222
law 7998
subst 7991 7221 7254 7997 7999
subst 7990 7284 7247 7322 8000
+ 7222 6039
refl 8002
law 8003
subst 7989 7222 7247 8001 8004
subst 7240 7871 7632 7987 8005
subst 7240 7632 7250 7870 8006
subst 7240 7250 7215 7631 8007
subst 7230 6039 17 7238 8008
subst 7220 7222 512 7226 8009
mp 7216 7217 8010
intro 8011
mp 7213 1226 8012
intro 8013
gen 8014
mp 7207 1226 8015
intro 8016
dne 8017
mp 7204 1226 8018
intro 8019
gen 8020
mp 465 7199 8021
intro 8022
dne 8023
mp 479 7193 8024
intro 8025
intro 8026
intro 8027
gen 8028
gen 8029
gen 8030
gen 8031
gen 8032
mp 489 7186 8033
intro 8034
* 666 722
+ 112 8036
= 8037 1
* 5 112
* 1 8039
* 17 112
* 1 8041
* 112 112
* 17 8043
* 1 8044
+ 17 8041
+ 5 8046
+ 8045 8047
+ 8042 8048
+ 8040 8049
+ 64 8050
* 5 722
+ 8052 112
* 8053 561
+ 8054 17
= 1 8055
= 8055 1
+ 8045 8046
+ 8042 8058
+ 8040 8059
+ 64 8060
+ 8061 5
* 5 17
* 17 127
* 5 8064
* 112 127
* 5 8066
* 127 127
* 112 8068
* 5 8069
+ 112 8066
+ 8070 8071
+ 8067 8072
+ 8065 8073
+ 8063 8074
+ 8075 17
= 8076 1
+ 8060 5
+ 64 8078
+ 8074 17
+ 8063 8080
+ 8063 1
= 8081 8082
= 8080 1
+ 8059 5
+ 8040 8085
+ 8073 17
+ 8065 8087
+ 8065 1
= 8088 8089
= 8087 1
+ 8058 5
+ 8042 8092
+ 8072 17
+ 8067 8094
+ 8067 1
= 8095 8096
= 8094 1
+ 8046 5
+ 8045 8099
+ 8071 17
+ 8070 8101
+ 8070 1
= 8102 8103
= 8101 1
+ 5 8041
+ 17 8106
+ 112 25
+ 17 113
= 8108 8109
all 7832
spec 34 17 1226
spec 8111 5 8112
spec 8110 8041 8113
+ 8041 5
+ 17 8115
+ 8066 17
+ 112 8117
= 8118 113
+ 8066 1
+ 1 8066
= 8120 8121
spec 15 8041 1226
spec 8122 5 8123
refl 8116
law 8125
subst 8119 8115 8106 8124 8126
+ 8071 1
+ 112 8120
= 8128 8129
+ 2889 1
= 8131 7830
all 8132
spec 23 17 1226
spec 8133 8041 8134
spec 8130 5 8135
subst 8105 8116 8107 8127 8136
subst 8105 8107 8047 8114 8137
refl 8100
law 8139
subst 8104 8099 8047 8138 8140
+ 8072 1
+ 8070 8128
= 8142 8143
* 364 364
* 127 8145
* 17 8146
+ 8147 5
+ 8148 1
+ 8147 8
= 8149 8150
all 8151
spec 23 8045 1226
spec 8152 8046 8153
spec 8144 5 8154
subst 8098 8100 8048 8141 8155
refl 8093
law 8157
subst 8097 8092 8048 8156 8158
+ 8073 1
+ 8067 8142
= 8160 8161
* 17 7241
+ 8163 5
+ 8164 1
+ 8163 8
= 8165 8166
all 8167
spec 23 8042 1226
spec 8168 8058 8169
spec 8162 5 8170
subst 8091 8093 8049 8159 8171
refl 8086
law 8173
subst 8090 8085 8049 8172 8174
+ 8074 1
+ 8065 8160
= 8176 8177
* 112 364
* 17 8179
+ 8180 5
+ 8181 1
+ 8180 8
= 8182 8183
all 8184
spec 23 8040 1226
spec 8185 8059 8186
spec 8178 5 8187
subst 8084 8086 8050 8175 8188
refl 8079
law 8190
subst 8083 8078 8050 8189 8191
+ 8075 1
+ 8063 8176
= 8193 8194
+ 8115 1
+ 8041 8
= 8196 8197
all 8198
spec 23 64 1226
spec 8199 8060 8200
spec 8195 5 8201
subst 8077 8079 8051 8192 8202
= 8055 42
= 8054 1
+ 8042 17
+ 64 8206
* 8207 2514
+ 8067 112
+ 8063 8209
* 8210 7560
= 8211 1
+ 64 8040
+ 8213 8059
+ 8063 8065
+ 8215 1
+ 8063 8089
= 8216 8217
spec 8199 8040 8200
spec 8218 8059 8219
* 64 2514
* 8206 2514
+ 8221 8222
* 8063 7560
* 8209 7560
+ 8224 8225
= 8226 1
+ 8213 8222
+ 8215 8225
= 8229 8216
= 8225 1
+ 8042 8045
+ 8232 8046
+ 8067 8070
+ 8234 1
+ 8067 8103
= 8235 8236
spec 8168 8045 8169
spec 8237 8046 8238
* 8042 2514
* 17 2514
+ 8240 8241
* 8067 7560
* 112 7560
+ 8243 8244
= 8245 1
+ 8232 8241
+ 8234 8244
= 8248 8235
= 8244 1
+ 7414 8041
* 112 51
+ 8252 8066
= 8253 8121
spec 53 17 1226
refl 8251
law 8256
subst 8254 7414 17 8255 8257
* 112 216
+ 8252 238
= 8259 8260
* 127 8
+ 731 2940
= 8262 8263
all 8264
spec 74 17 1226
spec 8265 51 8266
spec 8261 112 8267
subst 8250 8251 8046 8258 8268
refl 8247
law 8270
subst 8249 8241 8046 8269 8271
+ 1 8244
= 8245 8273
= 8243 1
* 8042 51
* 8042 112
+ 8276 8277
* 8067 51
* 8067 127
+ 8279 8280
= 8281 1
+ 8042 8277
+ 8067 8280
= 8284 8096
= 8280 1
* 8041 112
* 1 8287
* 8066 127
* 5 8289
= 8290 59
* 8066 1
* 112 2940
= 8292 8293
* 731 1
* 127 59
= 8295 8296
all 8297
spec 86 17 1226
spec 8298 112 8299
spec 8294 112 8300
refl 8288
law 8302
subst 8291 8287 8044 8301 8303
* 8067 1
* 5 8292
= 8305 8306
spec 85 8041 7912
spec 8307 112 8308
subst 8286 8288 8045 8304 8309
refl 8283
law 8311
subst 8285 8277 8045 8310 8312
+ 1 8280
= 8281 8314
spec 53 8042 1226
refl 8278
law 8317
subst 8315 8276 8042 8316 8318
subst 8282 8283 8232 8313 8319
* 8067 216
+ 8279 8305
= 8321 8322
* 8163 8
* 8163 5
* 8163 1
+ 8325 8326
= 8324 8327
all 8328
spec 74 8042 1226
spec 8329 51 8330
spec 8323 112 8331
subst 8275 8278 8232 8320 8332
refl 8242
law 8334
subst 8274 8240 8232 8333 8335
subst 8246 8247 8233 8272 8336
* 8209 1
+ 8305 238
= 8338 8339
* 8164 1
+ 8326 59
= 8341 8342
all 8343
spec 80 8042 1226
spec 8344 17 8345
spec 8340 2514 8346
subst 8231 8242 8233 8337 8347
subst 8231 8233 8059 8239 8348
refl 8228
law 8350
subst 8230 8222 8059 8349 8351
+ 1 8225
= 8226 8353
= 8224 1
* 64 51
* 64 112
+ 8356 8357
* 8063 51
* 8063 127
+ 8359 8360
= 8361 1
+ 64 8357
+ 8063 8360
= 8364 8082
* 8063 1
* 5 70
= 8366 8367
spec 85 5 7912
spec 8368 112 8369
refl 8363
law 8371
subst 8365 8357 8040 8370 8372
+ 1 8360
= 8361 8374
spec 53 64 1226
refl 8358
law 8377
subst 8375 8356 64 8376 8378
subst 8362 8363 8213 8373 8379
* 8063 216
+ 8359 8366
= 8381 8382
* 8041 8
* 8041 5
* 8041 1
+ 8385 8386
= 8384 8387
all 8388
spec 74 64 1226
spec 8389 51 8390
spec 8383 112 8391
subst 8355 8358 8213 8380 8392
refl 8223
law 8394
subst 8354 8221 8213 8393 8395
subst 8227 8228 8214 8352 8396
* 8210 1
+ 8366 8338
= 8398 8399
* 8115 1
+ 8386 59
= 8401 8402
all 8403
spec 80 64 1226
spec 8404 8206 8405
spec 8400 2514 8406
subst 8212 8223 8214 8397 8407
subst 8212 8214 8061 8220 8408
* 8207 283
* 8210 561
= 8411 8398
= 561 1
spec 7810 51 7811
= 1 7585
= 7585 1
= 7592 193
add0 112
law 8418
refl 2559
law 8420
subst 8417 2558 112 8419 8421
addS 112 0
law 8423
subst 8416 2559 283 8422 8424
refl 2553
law 8426
subst 8415 2553 283 8425 8427
subst 8413 2553 2514 8414 8428
refl 8410
law 8430
subst 8412 283 2514 8429 8431
* 1 561
= 8054 8433
= 8053 1
+ 64 8042
+ 8436 17
+ 8063 8067
+ 8438 1
+ 8063 8096
= 8439 8440
spec 8199 8042 8200
spec 8441 17 8442
= 8053 2549
= 8052 1
* 1 8106
* 5 25
+ 8063 59
= 8447 8448
spec 73 5 7465
spec 8449 8041 8450
= 8052 59
= 722 1
= 722 42
= 2940 7907
spec 66 112 1226
spec 8455 17 8456
refl 445
law 8458
subst 8454 348 8041 8457 8459
subst 8453 8115 8106 8124 8460
refl 448
law 8462
subst 8452 445 8106 8461 8463
subst 8445 8446 8436 8451 8464
refl 449
law 8466
subst 8444 448 8436 8465 8467
subst 8435 8437 8207 8443 8468
refl 450
law 8470
subst 8434 449 8207 8469 8471
subst 8205 8410 8208 8432 8472
subst 8205 8208 8061 8409 8473
refl 451
law 8475
subst 8204 450 8061 8474 8476
subst 8057 8062 8051 8203 8477
subst 8056 451 8051 8478 8476
+ 8045 8106
+ 8042 8480
+ 8040 8481
+ 64 8482
+ 17 8483
+ 17 8066
+ 8070 8485
+ 8067 8486
+ 8065 8487
+ 8063 8488
+ 112 8489
= 8490 1
+ 17 8482
+ 64 8492
+ 112 8488
+ 8063 8494
= 8495 8082
= 8494 1
+ 17 8481
+ 8040 8498
+ 112 8487
+ 8065 8500
= 8501 8089
= 8500 1
+ 17 8480
+ 8042 8504
+ 112 8486
+ 8067 8506
= 8507 8096
= 8506 1
+ 8045 8107
+ 112 8485
+ 8070 8511
= 8512 8103
refl 8510
law 8514
subst 8513 8107 8047 8114 8515
+ 112 8103
+ 8070 113
= 8517 8518
spec 8111 8045 8112
spec 8519 8106 8520
subst 8509 8510 8048 8516 8521
refl 8505
law 8523
subst 8508 8504 8048 8522 8524
+ 112 8096
+ 8067 113
= 8526 8527
spec 8111 8042 8112
spec 8528 8480 8529
subst 8503 8505 8049 8525 8530
refl 8499
law 8532
subst 8502 8498 8049 8531 8533
+ 112 8089
+ 8065 113
= 8535 8536
spec 8111 8040 8112
spec 8537 8481 8538
subst 8497 8499 8050 8534 8539
refl 8493
law 8541
subst 8496 8492 8050 8540 8542
+ 112 8082
+ 8063 113
= 8544 8545
spec 8111 64 8112
spec 8546 8482 8547
subst 8491 8493 8051 8543 8548
= 8037 113
= 8036 1
+ 1 4761
+ 51 8552
* 8553 8106
* 5 127
+ 5 8555
+ 51 8556
* 8557 8485
= 8558 1
+ 8040 8232
+ 64 8560
+ 8106 8561
+ 8065 8234
+ 8063 8563
+ 8485 8564
= 8565 1
+ 8045 8041
+ 8042 8567
+ 8040 8568
+ 64 8569
+ 5 8570
+ 8070 8066
+ 8067 8572
+ 8065 8573
+ 8063 8574
+ 17 8575
= 8576 1
+ 5 8569
+ 64 8578
+ 17 8574
+ 8063 8580
= 8581 8082
= 8580 1
+ 5 8568
+ 8040 8584
+ 17 8573
+ 8065 8586
= 8587 8089
= 8586 1
+ 5 8567
+ 8042 8590
+ 17 8572
+ 8067 8592
= 8593 8096
+ 17 8103
+ 8070 25
= 8595 8596
spec 7663 8045 7664
spec 8597 8041 8598
refl 8591
law 8600
subst 8594 8590 8480 8599 8601
+ 17 8096
+ 8067 25
= 8603 8604
spec 7663 8042 7664
spec 8605 8567 8606
subst 8589 8591 8481 8602 8607
refl 8585
law 8609
subst 8588 8584 8481 8608 8610
+ 17 8089
+ 8065 25
= 8612 8613
spec 7663 8040 7664
spec 8614 8568 8615
subst 8583 8585 8482 8611 8616
refl 8579
law 8618
subst 8582 8578 8482 8617 8619
+ 17 8082
+ 8063 25
= 8621 8622
spec 7663 64 7664
spec 8623 8569 8624
subst 8577 8579 8483 8620 8625
+ 8041 8561
+ 5 8627
+ 8066 8564
+ 17 8629
= 8630 25
= 8629 1
+ 8041 8560
+ 64 8633
+ 8066 8563
+ 8063 8635
= 8636 8082
= 8635 1
+ 8041 8232
+ 8040 8639
+ 8066 8234
+ 8065 8641
= 8642 8089
= 8641 1
+ 8041 8045
+ 8042 8645
+ 8066 8070
+ 8067 8647
= 8648 8096
spec 8122 8045 8123
refl 8646
law 8651
subst 8649 8645 8567 8650 8652
+ 8066 8096
+ 8067 8120
= 8654 8655
+ 7241 8
+ 7241 1
+ 5 8658
= 8657 8659
all 8660
spec 34 8041 1226
spec 8661 8042 8662
spec 8656 8045 8663
subst 8644 8646 8568 8653 8664
refl 8640
law 8666
subst 8643 8639 8568 8665 8667
+ 8066 8089
+ 8065 8120
= 8669 8670
spec 8661 8040 8662
spec 8671 8232 8672
subst 8638 8640 8569 8668 8673
refl 8634
law 8675
subst 8637 8633 8569 8674 8676
+ 8066 8082
+ 8063 8120
= 8678 8679
spec 8661 64 8662
spec 8680 8560 8681
subst 8632 8634 8570 8677 8682
refl 8628
law 8684
subst 8631 8627 8570 8683 8685
+ 8485 1
+ 17 8120
= 8687 8688
spec 7318 8041 7319
spec 8689 8561 8690
subst 8566 8628 8571 8686 8691
subst 8566 8571 8483 8626 8692
* 51 8106
* 8552 8106
+ 8694 8695
* 51 8485
* 8556 8485
+ 8697 8698
= 8699 1
+ 8106 8695
+ 8485 8698
= 8702 8687
= 8698 1
+ 8040 8045
+ 8436 8705
+ 8065 8070
+ 8438 8707
= 8708 1
+ 8042 8705
+ 64 8710
+ 8067 8707
+ 8063 8712
= 8713 8082
+ 8067 8089
+ 8065 8096
= 8715 8716
+ 8163 1
+ 5 8718
= 8166 8719
all 8720
spec 34 8042 1226
spec 8721 8040 8722
spec 8717 8045 8723
refl 8711
law 8725
subst 8714 8710 8560 8724 8726
spec 8441 8705 8442
subst 8709 8711 8561 8727 8728
* 4761 8106
+ 8446 8730
* 5 8485
* 8555 8485
+ 8732 8733
= 8734 1
+ 8436 8730
+ 8438 8733
= 8737 8439
= 8733 1
* 4761 5
* 4761 8041
+ 8740 8741
* 8555 17
* 8555 8066
+ 8743 8744
= 8745 1
+ 8040 8741
+ 8065 8744
= 8748 8089
= 8744 1
* 112 8041
* 1 8751
* 127 8066
* 5 8753
= 8754 59
= 8753 1
* 348 112
* 721 127
= 8758 7907
refl 8757
law 8760
subst 8759 348 8041 8457 8761
= 1 8758
* 721 1
* 127 238
= 8764 8765
all 7927
spec 86 112 1226
spec 8767 17 8768
spec 8766 112 8769
subst 8763 8757 8751 8770 8761
subst 8756 8757 8287 8762 8771
subst 8756 8287 8044 8301 8772
refl 8752
law 8774
subst 8755 8751 8044 8773 8775
* 8555 1
* 5 2940
= 8777 8778
spec 85 112 7912
spec 8779 8041 8780
subst 8750 8752 8045 8776 8781
refl 8747
law 8783
subst 8749 8741 8045 8782 8784
+ 1 8744
= 8745 8786
= 8743 1
* 1 148
* 5 146
= 8790 59
spec 8455 5 8456
refl 8789
law 8793
subst 8791 148 8039 8792 8794
spec 8779 5 8780
subst 8788 8789 8040 8795 8796
refl 8742
law 8798
subst 8787 8740 8040 8797 8799
subst 8746 8747 8705 8785 8800
* 8555 25
+ 8743 8777
= 8802 8803
* 17 364
* 8805 8
* 8805 5
* 8805 1
+ 8807 8808
= 8806 8809
all 8810
spec 74 4761 1226
spec 8811 5 8812
spec 8804 8041 8813
subst 8739 8742 8705 8801 8814
refl 8736
law 8816
subst 8738 8730 8705 8815 8817
+ 1 8733
= 8734 8819
refl 8731
law 8821
subst 8820 8446 8436 8451 8822
subst 8735 8736 8706 8818 8823
* 8556 1
+ 59 8777
= 8825 8826
spec 79 4761 7491
spec 8827 8106 8828
subst 8704 8731 8706 8824 8829
subst 8704 8706 8561 8729 8830
refl 8701
law 8832
subst 8703 8695 8561 8831 8833
+ 1 8698
= 8699 8835
= 8697 1
* 51 8041
+ 1042 8838
* 51 8066
+ 6937 8840
= 8841 1
+ 5 8838
+ 17 8840
= 8844 25
spec 56 8041 1226
refl 8843
law 8847
subst 8845 8838 8041 8846 8848
+ 1 8840
= 8841 8850
spec 56 5 1226
refl 8839
law 8853
subst 8851 1042 5 8852 8854
subst 8842 8843 8106 8849 8855
* 51 25
+ 6937 55
= 8857 8858
* 51 8
+ 1042 55
= 8860 8861
all 8862
spec 74 51 1226
spec 8863 5 8864
spec 8859 8041 8865
subst 8837 8839 8106 8856 8866
refl 8696
law 8868
subst 8836 8694 8106 8867 8869
subst 8700 8701 8562 8834 8870
* 8557 1
+ 55 8825
= 8872 8873
spec 2539 8552 2540
spec 8874 8106 8875
subst 8559 8696 8562 8871 8876
subst 8559 8562 8483 8693 8877
* 8553 445
* 8557 722
= 8880 8872
refl 8879
law 8882
subst 8881 445 8106 8461 8883
* 1 722
= 8036 8885
= 666 1
+ 8552 51
+ 8556 51
= 8889 1
+ 51 4761
+ 1 8891
+ 5 216
+ 51 8
= 8893 8894
spec 34 1 1226
spec 33 51 8896
spec 8895 4761 8897
+ 4761 51
+ 1 8899
+ 8555 51
+ 5 8901
= 8902 8
+ 8555 1
+ 1 8555
= 8904 8905
spec 15 4761 1226
spec 8906 51 8907
refl 8900
law 8909
subst 8903 8899 8891 8908 8910
+ 8556 1
+ 5 8904
= 8912 8913
spec 22 4761 7360
spec 8914 51 8915
subst 8890 8900 8892 8911 8916
subst 8890 8892 8553 8898 8917
s 8552
= 1 8889
+ 8552 0
s 8921
+ 8556 0
s 8923
= 8924 193
add0 8552
law 8926
refl 8922
law 8928
subst 8925 8921 8552 8927 8929
addS 8552 0
law 8931
subst 8890 8922 8919 8930 8932
refl 8888
law 8934
subst 8920 8888 8919 8933 8935
= 666 193
= 568 1
* 7560 5
= 8939 1
+ 1042 731
= 8941 1
+ 1 238
+ 5 731
= 8944 8
spec 8455 1 8456
refl 8943
law 8947
subst 8945 238 4761 8946 8948
+ 1 731
= 8941 8950
refl 2533
law 8952
subst 8951 55 1 3204 8953
subst 8942 8943 8552 8949 8954
* 7560 1
+ 55 2940
= 8956 8957
spec 2539 112 2540
spec 8958 1 8959
subst 8940 2533 8552 8955 8960
= 568 64
refl 288
law 8963
subst 8962 283 2514 8429 8964
subst 8938 2532 8552 8961 8965
refl 444
law 8967
subst 8937 288 8552 8966 8968
subst 8887 8919 8888 8936 8969
subst 8887 8888 8553 8918 8970
refl 446
law 8972
subst 8886 444 8553 8971 8973
subst 8551 8879 8554 8884 8974
subst 8551 8554 8483 8878 8975
refl 447
law 8977
subst 8550 446 8483 8976 8978
subst 8038 8484 8051 8549 8979
subst 8038 8051 451 8479 8980
gen 8981
gen 8982
gen 8983
gen 8984
mp 456 8035 8985
intro 8986
imp 423 6773
all 8988
imp 8989 89
all 8990
imp 8991 89
imp 204 8992
all 8993
spec 8993 1 1226
spec 92 1 1226
mp 92 8995 8996
intro 8997
imp 287 6773
all 8999
imp 9000 89
all 9001
imp 9002 89
imp 379 9003
imp 8993 9004
all 9005
= 7 0
imp 9007 89
all 9008
imp 9009 89
imp 9010 434
all 9011
imp 9012 89
all 9013
imp 9014 89
imp 97 9015
ind 8993
s 4611
* 9018 1
* 303 0
s 9020
= 9019 9021
imp 9022 89
all 9023
imp 9024 89
imp 9010 9025
all 9026
spec 9013 0 1226
spec 181 1 1226
imp 97 186
imp 5416 9030
imp 108 1286
imp 1704 9032
all 9033
spec 125 193 1226
spec 9034 0 9035
spec 9031 1 9036
mp 9010 9037 1226
spec 97 1 1226
mp 97 9038 9039
mp 180 9029 9040
intro 9041
dne 9042
intro 9043
gen 9044
mp 9027 9028 9045
intro 9046
intro 9047
mp 9016 9017 9048
spec 3235 5 3237
mp 102 9050 3239
mp 379 9051 1226
mp 204 1226 9052
= 7 561
imp 9054 89
all 9055
imp 9056 89
* 1269 17
s 9058
= 6783 9059
imp 9060 89
all 9061
imp 9062 89
imp 9057 9063
all 9064
imp 9065 89
all 9066
imp 9067 89
* 384 5
= 9069 6979
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
= 169 112
imp 9076 89
all 9077
imp 9078 89
= 113 112
imp 9080 89
all 9081
imp 9082 89
* 514 5
= 9084 6990
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 756 9091
imp 1326 9092
imp 5536 9093
imp 2975 9094
imp 4601 5579
imp 229 9096
all 9097
* 685 5
s 7022
= 9099 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 379 9107
imp 5668 9108
imp 9098 9109
imp 1083 9110
all 9111
= 216 519
imp 9113 89
all 9114
imp 9115 89
= 59 690
imp 9117 89
all 9118
imp 9119 89
imp 363 9120
imp 229 9121
all 9122
* 4867 5
* 883 1
s 9125
= 9124 9126
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 379 9133
imp 375 9134
imp 9123 9135
imp 9116 9136
all 9137
all 9138
spec 400 112 1226
spec 9139 17 9140
spec 9112 17 9141
spec 9095 5 9142
mp 359 9143 1226
mp 371 9144 1226
spec 92 17 1226
mp 9083 9145 9146
mp 9079 9147 1226
= 7 563
imp 9149 89
all 9150
imp 9151 89
* 1306 17
s 9153
= 7154 9154
imp 9155 89
all 9156
imp 9157 89
imp 9152 9158
all 9159
imp 9160 89
all 9161
imp 9162 89
= 7 1289
imp 9164 89
all 9165
imp 9166 89
* 5813 1
* 5843 17
s 9169
= 9168 9170
imp 9171 89
all 9172
imp 9173 89
imp 9167 9174
all 9175
imp 9176 89
all 9177
imp 9178 89
* 127 9154
+ 9180 17
* 1306 9181
s 9182
= 7154 9183
imp 9184 89
all 9185
imp 9186 89
imp 9152 9187
all 9188
* 17 6979
+ 9190 1
spec 9177 9191 1226
* 4867 1
= 9193 5
imp 9194 89
all 9195
imp 9196 89
s 7231
* 6832 9198
* 112 9198
+ 9200 5
* 1269 9201
s 9202
= 1 9183
* 1306 1
s 9205
* 127 9206
+ 9207 1
* 1306 9208
s 9209
* 7128 9206
= 9210 9211
* 5843 1
s 9213
* 5 9214
+ 9215 1
* 5843 9216
s 9217
* 5843 5
s 9219
* 9220 9214
= 9218 9221
all 9222
spec 411 1269 1226
spec 9223 112 9224
spec 9212 5 9225
refl 9203
law 9227
subst 9204 9203 9199 9226 9228
imp 3825 89
* 7128 9154
= 7154 9231
imp 9232 89
all 9233
imp 9234 89
* 5843 364
s 9236
= 9193 9237
imp 9238 89
all 9239
imp 9240 89
* 9237 5
= 9193 9242
imp 9243 89
all 9244
imp 9245 89
imp 9241 9246
= 7082 17
imp 9248 89
all 9249
imp 9250 89
= 7082 69
imp 9252 89
all 9253
imp 9254 89
imp 9251 9255
all 9256
* 193 512
s 9258
spec 249 9259 1226
spec 9257 6832 9260
spec 9247 9198 9261
= 9168 9237
imp 9263 89
all 9264
imp 9265 89
imp 4172 9266
spec 9267 1 1226
spec 209 127 6721
spec 252 1 1226
spec 251 127 9270
mp 9152 9271 1226
mp 1246 9269 9272
mp 9230 9273 1226
mp 730 9268 9274
mp 7158 9262 9275
mp 9235 1226 9276
intro 9277
* 5843 112
s 9279
* 9237 9280
= 9168 9281
imp 9282 89
all 9283
imp 9284 89
subst 1066 1 127 1226 3309
* 1289 690
s 9287
* 9288 1
= 9289 5
imp 9290 89
all 9291
imp 9292 89
* 9198 6832
= 1 9231
* 7128 1
* 1 7128
= 9296 9297
spec 66 6832 1226
spec 9298 9198 9299
refl 9199
law 9301
subst 9295 9199 9294 9300 9302
* 563 519
s 9304
* 9305 1
= 9306 9154
imp 9307 89
all 9308
imp 9309 89
= 9289 9280
imp 9311 89
all 9312
imp 9313 89
* 9280 5
= 9289 9315
imp 9316 89
all 9317
imp 9318 89
imp 9314 9319
* 1863 888
s 9321
* 9322 1
= 9323 17
imp 9324 89
all 9325
imp 9326 89
= 9323 69
imp 9328 89
all 9329
imp 9330 89
imp 9327 9331
all 9332
* 561 512
s 9334
spec 249 9335 1226
spec 9333 9198 9336
spec 9320 6832 9337
* 9335 17
= 9339 9198
spec 9308 17 1226
mp 9340 9341 1226
intro 9342
mp 9310 9338 9343
subst 9293 9294 9199 9303 9344
subst 9285 127 1 9286 9345
mp 9235 1226 9346
intro 9347
mp 9230 9278 9348
intro 9349
dne 9350
subst 9197 9199 9203 9229 9351
intro 9352
gen 9353
mp 9189 9192 9354
intro 9355
mp 9179 1226 9356
intro 9357
gen 9358
mp 9072 1226 9359
intro 9360
dne 9361
mp 9163 1226 9362
intro 9363
gen 9364
mp 9075 9148 9365
intro 9366
dne 9367
mp 9068 1226 9368
intro 9369
gen 9370
mp 8991 9053 9371
intro 9372
dne 9373
intro 9374
intro 9375
gen 9376
mp 9006 9049 9377
mp 8994 8998 9378
intro 9379
intro 9380
gen 9381
gen 9382
mp 443 8987 9383
intro 9384
s 148
* 17 9386
+ 9387 5
* 112 9388
s 9389
= 9390 1
* 17 17
* 5 9392
* 1 9393
+ 4284 8063
+ 9394 9395
+ 51 9396
s 348
* 9398 9386
= 1 9399
= 9399 1
+ 51 8063
+ 51 4284
* 9402 9403
+ 51 8041
+ 51 8039
* 9405 9406
= 9407 1
+ 9394 8063
+ 9403 9409
* 5 8044
+ 9411 8041
+ 9406 9412
= 9413 1
+ 4284 9409
+ 51 9415
+ 8039 9412
+ 51 9417
= 9418 216
+ 9411 1
+ 8039 9420
+ 8039 1
+ 9411 9422
= 9421 9423
+ 8064 8
+ 8064 1
+ 5 9426
= 9425 9427
all 9428
spec 34 4284 1226
spec 9429 9394 9430
spec 9424 8063 9431
refl 9416
law 9433
subst 9419 9415 9396 9432 9434
+ 9406 1
+ 51 9422
= 9436 9437
+ 2535 1
= 9439 8894
all 9440
spec 23 51 1226
spec 9441 4284 9442
spec 9438 9409 9443
subst 9414 9416 9397 9435 9444
* 51 9403
* 8063 9403
+ 9446 9447
* 51 9406
* 8041 9406
+ 9449 9450
= 9451 1
+ 9403 9447
+ 9406 9450
= 9454 9436
= 9450 1
+ 8063 9394
+ 8041 1
+ 1 8041
= 9458 9459
spec 15 8063 1226
spec 9460 9394 9461
* 8063 4284
+ 8359 9463
* 8041 51
* 8041 8039
+ 9465 9466
= 9467 1
+ 8063 9463
+ 8041 9466
= 9470 9458
= 9466 1
* 1 9392
* 5 9473
* 5 8043
* 17 9475
= 9476 1
* 64 9392
spec 8368 9392 8369
* 59 9392
* 69 8043
* 1 8043
= 9481 9482
= 70 4284
spec 66 5 1226
spec 9484 1 9485
refl 9480
law 9487
subst 9483 59 64 9486 9488
= 1 9481
* 148 1
* 112 59
= 9491 9492
all 9493
spec 86 5 1226
spec 9494 1 9495
spec 84 9392 9496
subst 9490 9480 9474 9497 9488
subst 9477 9480 9478 9489 9498
subst 9477 9478 9394 9479 9499
* 17 4284
* 5 9501
* 112 8039
* 17 9503
= 9504 70
= 9503 1
* 4284 17
* 8039 1
* 5 238
= 9508 9509
spec 85 17 7912
spec 9510 17 9511
* 70 17
* 148 112
= 9514 4761
= 238 4761
spec 66 17 1226
spec 9516 1 9517
refl 9513
law 9519
subst 9515 70 4284 9518 9520
= 1 9514
spec 8298 1 8299
spec 9493 17 9523
subst 9522 9513 9501 9524 9520
subst 9506 9513 9507 9521 9525
subst 9506 9507 9473 9512 9526
refl 9502
law 9528
subst 9505 9501 9473 9527 9529
* 17 238
= 8386 9531
spec 9494 17 9495
spec 9532 4284 9533
subst 9472 9502 9474 9530 9534
subst 9472 9474 9394 9500 9535
refl 9469
law 9537
subst 9471 9463 9394 9536 9538
+ 1 9466
= 9467 9540
spec 53 8063 1226
refl 9464
law 9543
subst 9541 8359 8063 9542 9544
subst 9468 9469 9457 9539 9545
* 8041 216
+ 9465 8386
= 9547 9548
* 8066 8
* 8066 5
+ 9551 8292
= 9550 9552
all 9553
spec 74 8063 1226
spec 9554 51 9555
spec 9549 4284 9556
subst 9456 9464 9457 9546 9557
subst 9456 9457 9409 9462 9558
refl 9453
law 9560
subst 9455 9447 9409 9559 9561
+ 1 9450
= 9451 9563
= 9449 1
* 51 51
* 51 4284
+ 9566 9567
* 51 8039
+ 9566 9569
= 9570 1
+ 51 9567
+ 51 9569
= 9573 216
spec 56 4284 1226
refl 9572
law 9576
subst 9574 9567 4284 9575 9577
+ 1 9569
= 9570 9579
spec 56 51 1226
refl 9568
law 9582
subst 9580 9566 51 9581 9583
subst 9571 9572 9403 9578 9584
* 51 216
+ 9566 55
= 9586 9587
spec 8863 51 8864
spec 9588 4284 9589
subst 9565 9568 9403 9585 9590
refl 9448
law 9592
subst 9564 9446 9403 9591 9593
subst 9452 9453 9410 9562 9594
* 9405 1
+ 55 8386
= 9596 9597
spec 2539 8063 2540
spec 9598 9403 9599
subst 9408 9448 9410 9595 9600
subst 9408 9410 9397 9445 9601
* 9402 402
* 9405 9386
= 9604 9596
= 9386 1
+ 4284 51
+ 1 8039
= 9422 9608
spec 15 4284 1226
spec 9609 51 9610
s 4284
+ 8039 51
= 1 9613
= 9613 1
+ 4284 0
s 9616
+ 8039 0
s 9618
= 9619 193
add0 4284
law 9621
refl 9617
law 9623
subst 9620 9616 4284 9622 9624
addS 4284 0
law 9626
subst 9615 9617 9612 9625 9627
refl 9607
law 9629
subst 9614 9607 9612 9628 9630
= 9386 193
refl 402
law 9633
subst 9632 70 4284 9518 9634
subst 9606 9612 9607 9631 9635
subst 9606 9607 9403 9611 9636
refl 9603
law 9638
subst 9605 402 9403 9637 9639
* 1 9386
= 9399 9641
= 9398 1
+ 8063 51
spec 9460 51 9461
s 8063
+ 8041 51
= 1 9647
= 9647 1
+ 8063 0
s 9650
+ 8041 0
s 9652
= 9653 193
add0 8063
law 9655
refl 9651
law 9657
subst 9654 9650 8063 9656 9658
addS 8063 0
law 9660
subst 9649 9651 9646 9659 9661
refl 9644
law 9663
subst 9648 9644 9646 9662 9664
= 9398 193
spec 9516 5 9517
refl 407
law 9668
subst 9666 69 8063 9667 9669
subst 9643 9646 9644 9665 9670
subst 9643 9644 9402 9645 9671
refl 408
law 9673
subst 9642 407 9402 9672 9674
subst 9401 9603 9404 9640 9675
subst 9401 9404 9397 9602 9676
subst 9400 408 9397 9677 9674
+ 9396 51
+ 8039 8041
+ 9411 9680
+ 9681 51
= 9682 1
+ 51 9395
+ 9394 9684
+ 9411 216
+ 51 9420
= 9686 9687
* 17 8069
+ 9689 8
+ 9689 1
+ 5 9691
= 9690 9692
all 9693
spec 34 9394 1226
spec 9694 51 9695
spec 9688 9395 9696
+ 9395 51
+ 9394 9698
+ 9680 51
+ 9411 9700
= 9701 9420
= 9700 1
+ 4284 9402
+ 8039 216
= 9705 9437
spec 9429 51 9430
spec 9706 8063 9707
+ 4284 9644
+ 8039 9647
= 9710 9422
refl 9709
law 9712
subst 9711 9644 9402 9645 9713
+ 9680 1
+ 8039 9458
= 9715 9716
+ 8064 5
+ 9718 1
= 9719 9425
all 9720
spec 23 4284 1226
spec 9721 8063 9722
spec 9717 51 9723
subst 9703 9709 9704 9714 9724
subst 9703 9704 9684 9708 9725
refl 9699
law 9727
subst 9702 9698 9684 9726 9728
+ 9681 1
+ 9411 9715
= 9730 9731
+ 9689 5
+ 9733 1
= 9734 9690
all 9735
spec 23 9394 1226
spec 9736 9395 9737
spec 9732 51 9738
subst 9683 9699 9685 9729 9739
subst 9683 9685 9397 9697 9740
s 9396
= 1 9682
+ 9396 0
s 9744
+ 9681 0
s 9746
= 9747 193
add0 9396
law 9749
refl 9745
law 9751
subst 9748 9744 9396 9750 9752
addS 9396 0
law 9754
subst 9683 9745 9742 9753 9755
refl 9679
law 9757
subst 9743 9679 9742 9756 9758
= 9390 193
= 9389 1
* 1 8063
+ 9762 5
+ 1 9763
* 17 9764
* 5 8041
+ 9766 17
+ 5 9767
* 112 9768
= 9769 1
* 17 9763
+ 70 9771
* 112 9767
+ 148 9773
= 9774 1
+ 4284 9771
+ 8039 9773
= 9777 9422
= 9773 1
* 17 9762
+ 9780 69
* 112 9766
+ 9782 348
= 9783 1
+ 9394 69
+ 9411 348
= 9786 9420
refl 9785
law 9788
subst 9787 69 8063 9667 9789
+ 1 348
= 9783 9791
= 9782 1
* 17 8063
* 1 9794
* 5 8751
= 9796 59
= 8751 1
* 8063 17
spec 9532 17 9533
* 69 17
= 8757 4761
refl 9801
law 9803
subst 9802 69 8063 9667 9804
= 1 8757
* 348 1
* 112 70
= 9807 9808
spec 8298 5 8299
spec 9809 17 9810
subst 9806 9801 9794 9811 9804
subst 9798 9801 9799 9805 9812
subst 9798 9799 9393 9800 9813
refl 9795
law 9815
subst 9797 9794 9393 9814 9816
* 4284 8063
spec 9510 8063 9511
* 70 8063
* 148 8041
= 9821 8042
refl 9820
law 9823
subst 9822 70 4284 9518 9824
= 1 9821
spec 9493 8063 9523
subst 9826 9820 9780 9827 9824
subst 9793 9820 9818 9825 9828
subst 9793 9818 9795 9819 9829
subst 9793 9795 9394 9817 9830
refl 9781
law 9832
subst 9792 9780 9394 9831 9833
subst 9784 9785 9409 9790 9834
+ 9766 1
* 112 9836
+ 9782 238
= 9837 9838
spec 8265 9762 8266
spec 9839 5 9840
subst 9779 9781 9409 9835 9841
refl 9776
law 9843
subst 9778 9771 9409 9842 9844
+ 1 9773
= 9774 9846
refl 9772
law 9848
subst 9847 70 4284 9518 9849
subst 9775 9776 9415 9845 9850
spec 8265 1 8266
spec 7427 9763 9852
subst 9770 9772 9415 9851 9853
subst 9770 9415 9396 9432 9854
= 9389 238
= 9388 1
+ 9763 1
+ 9767 5
= 9859 1
+ 9762 13
+ 9766 8
+ 5 9836
= 9862 9863
* 17 8066
+ 9865 8
+ 9865 1
+ 5 9867
= 9866 9868
all 9869
spec 34 9762 1226
spec 9870 1 9871
spec 9864 5 9872
+ 9762 8
+ 9766 18
= 9875 9836
refl 9874
law 9877
subst 9876 8 13 7621 9878
+ 9767 1
+ 9766 25
= 9880 9881
+ 9865 5
+ 9883 1
= 9884 9866
all 9885
spec 23 9762 1226
spec 9886 5 9887
spec 9882 1 9888
subst 9860 9874 9861 9879 9889
subst 9860 9861 9764 9873 9890
= 9388 13
= 9387 1
* 5 9403
* 17 9406
= 9895 1
+ 5 9762
spec 6747 9762 6748
* 5 4284
+ 7411 9899
* 17 8039
+ 7414 9901
= 9902 1
+ 5 9899
+ 17 9901
= 9905 25
= 9901 1
* 64 17
spec 8368 17 8369
* 59 17
* 69 112
= 9911 4761
refl 9910
law 9913
subst 9912 59 64 9486 9914
= 1 9911
spec 84 17 9496
subst 9916 9910 9899 9917 9914
subst 9907 9910 9908 9915 9918
subst 9907 9908 9762 9909 9919
refl 9904
law 9921
subst 9906 9899 9762 9920 9922
+ 1 9901
= 9902 9924
refl 9900
law 9926
subst 9925 7411 5 7437 9927
subst 9903 9904 9897 9923 9928
spec 7444 4284 7445
subst 9896 9900 9897 9929 9930
subst 9896 9897 9763 9898 9931
= 9387 70
refl 403
law 9934
subst 9933 402 9403 9637 9935
subst 9893 9894 9763 9932 9936
refl 404
law 9938
subst 9892 403 9763 9937 9939
subst 9857 9858 9764 9891 9940
refl 405
law 9942
subst 9856 404 9764 9941 9943
subst 9761 9765 9396 9855 9944
refl 406
law 9946
subst 9760 405 9396 9945 9947
subst 9391 9742 9679 9759 9948
subst 9391 9679 9397 9741 9949
subst 9391 9397 408 9678 9950
gen 9951
gen 9952
gen 9953
mp 412 9385 9954
intro 9955
* 2956 5
* 9335 1
s 9958
= 9957 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
= 58 364
imp 9967 89
all 9968
spec 5535 193 1226
spec 220 1 1226
mp 220 9970 9971
= 113 127
imp 9973 89
all 9974
imp 9975 89
imp 635 186
imp 1028 9977
spec 9034 17 9035
spec 9978 112 9979
+ 193 5
= 9981 17
spec 421 5 1226
+ 6 17
= 9984 1
+ 51 13
+ 168 5
= 1 9987
= 9987 1
+ 2512 5
= 9990 1
+ 51 18
= 9992 216
refl 8894
law 9994
subst 9993 8 13 7621 9995
+ 2512 1
+ 51 25
= 9997 9998
spec 9441 5 9442
spec 9999 1 10000
subst 9991 8894 9986 9996 10001
= 9987 13
= 168 1
spec 6747 51 6748
= 1 2548
= 2548 1
= 2557 193
add0 5
law 10009
refl 3188
law 10011
subst 10008 3187 5 10010 10012
addS 5 0
law 10014
subst 10007 3188 6 10013 10015
refl 3183
law 10017
subst 10006 3183 6 10016 10018
subst 10004 3183 2535 10005 10019
refl 7
law 10021
subst 10003 6 2535 10020 10022
subst 9989 9439 9986 10002 10023
subst 9988 7 9986 10024 10022
+ 216 5
spec 9441 1 9442
spec 9440 5 10027
= 9984 42
refl 9981
law 10030
subst 10029 193 216 3199 10031
subst 9985 10026 9986 10028 10032
subst 9985 9986 7 10025 10033
subst 9985 7 17 1226 10034
mp 9982 9983 10035
intro 10036
mp 423 9980 10037
mp 9976 10038 1226
mp 756 9972 10039
* 832 5
s 9306
= 10041 10042
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
* 2956 1
* 2955 2955
* 2955 10051
s 10052
= 10050 10053
imp 10054 89
all 10055
= 216 2955
imp 10057 89
all 10058
imp 10059 89
spec 346 380 1226
= 216 568
imp 10062 89
all 10063
imp 10064 89
imp 229 10065
imp 4544 10066
spec 236 168 1226
spec 10067 364 10068
mp 4540 10069 6958
mp 1083 10070 1226
mp 10060 10061 10071
* 1254 5
s 9289
= 10073 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
* 561 17
* 561 831
* 10082 10083
+ 10084 5
* 832 10085
= 10086 10042
imp 10087 89
all 10088
imp 10089 89
* 283 2955
* 4637 10091
+ 10092 1
spec 10079 10093 1226
* 2956 10093
* 9335 10092
s 10096
= 10095 10097
spec 10088 10092 1226
= 10086 1
* 2956 10092
+ 10101 10050
* 832 10084
+ 10103 10041
= 10104 1
+ 10101 10053
* 831 831
* 831 10107
s 10108
+ 10103 10109
= 10110 1
* 513 10092
s 10112
+ 10101 10113
* 5583 10084
s 10115
+ 10103 10116
= 10117 1
+ 2956 513
* 10119 10092
s 10120
+ 832 5583
* 10122 10084
s 10123
* 1 10084
s 10125
= 10124 10126
= 1 9305
= 9305 1
+ 283 168
* 10130 512
s 10131
+ 561 283
* 10133 519
s 10134
= 10135 1
+ 2955 513
s 10137
= 1 10122
+ 832 1
+ 831 1
s 10141
= 10140 10142
spec 11 2955 1226
spec 10143 513 10144
refl 10119
law 10146
subst 10139 10119 10138 10145 10147
= 10135 193
* 10133 1
+ 571 288
= 10150 10151
+ 563 5
* 10153 1
+ 6200 59
= 10154 10155
all 10156
spec 80 283 1226
spec 10157 168 10158
spec 10152 512 10159
refl 10132
law 10161
subst 10149 10131 10137 10160 10162
subst 10136 10138 10119 10148 10163
* 1 519
s 10165
= 9305 10166
+ 283 17
s 10168
= 1 10133
addS 283 17
law 10171
refl 10130
law 10173
subst 10170 10130 10169 10172 10174
= 563 193
+ 561 112
= 1 10177
refl 10168
law 10179
subst 10178 10168 127 1226 10180
refl 561
law 10182
subst 10176 127 10168 10181 10183
subst 7584 10169 10130 10175 10184
refl 9335
law 10186
subst 10167 561 10130 10185 10187
subst 10129 10132 10119 10164 10188
subst 10128 9335 10119 10189 10187
refl 10121
law 10191
subst 10127 10119 9335 10190 10192
+ 10101 10112
s 10194
+ 10103 10115
s 10196
= 10197 193
= 1 10123
* 10122 1
* 832 1
* 5583 1
+ 10201 10202
= 10200 10203
+ 1254 5
* 10205 1
* 1254 1
+ 10207 59
= 10206 10208
all 10209
spec 80 2956 1226
spec 10210 513 10211
spec 10204 10092 10212
refl 10120
law 10214
subst 10199 10120 10194 10213 10215
refl 10195
law 10217
subst 10198 10194 10120 10216 10218
addS 10101 10112
law 10220
subst 10118 10195 10121 10219 10221
subst 10118 10121 10097 10193 10222
+ 10103 193
= 10110 10224
= 1 10115
= 10115 1
* 168 4637
* 512 10091
* 10228 10229
* 519 10083
* 1 10231
= 10232 10108
* 283 10082
= 1 10234
= 10234 1
* 283 4623
* 283 17
* 561 10238
= 10239 571
refl 10237
law 10241
subst 10240 4623 512 1226 10242
+ 9766 8039
+ 8063 10244
+ 5 10245
= 1 10239
= 10239 1
+ 5 8063
* 2514 10249
* 7560 8046
= 10251 1
+ 10249 10244
+ 8046 1
+ 17 9458
= 10254 10255
spec 7318 8063 7319
spec 10256 10244 10257
* 51 10249
* 112 10249
+ 10259 10260
* 51 8046
* 127 8046
+ 10262 10263
= 10264 1
+ 10249 10260
+ 8046 10263
= 10267 10254
= 10263 1
+ 8039 9766
+ 1 8064
= 9426 10271
spec 15 8039 1226
spec 10272 9766 10273
* 112 8063
+ 148 10275
* 127 8041
+ 146 10277
= 10278 1
+ 8039 10275
+ 8064 10277
= 10281 9426
= 10277 1
* 5 348
* 17 721
= 10285 70
refl 10284
law 10287
subst 10286 348 8041 8457 10288
* 8039 17
* 8064 1
* 17 2940
= 10291 10292
spec 9494 112 9495
spec 10293 17 10294
* 148 17
* 146 112
= 10297 4761
refl 10296
law 10299
subst 10298 148 8039 8792 10300
= 1 10297
* 146 1
* 127 70
= 10303 10304
spec 8767 5 8768
spec 10305 17 10306
subst 10302 10296 10275 10307 10300
subst 10283 10296 10290 10301 10308
subst 10283 10290 10284 10295 10309
subst 10283 10284 9766 10289 10310
refl 10280
law 10312
subst 10282 10275 9766 10311 10313
+ 1 10277
= 10278 10315
refl 10276
law 10317
subst 10316 148 8039 8792 10318
subst 10279 10280 10270 10314 10319
* 127 25
+ 146 2940
= 10321 10322
* 364 8
+ 4352 2976
= 10324 10325
all 10326
spec 74 112 1226
spec 10327 5 10328
spec 10323 8063 10329
subst 10269 10276 10270 10320 10330
subst 10269 10270 10244 10274 10331
refl 10266
law 10333
subst 10268 10260 10244 10332 10334
+ 1 10263
= 10264 10336
= 10262 1
* 51 8063
+ 1042 10339
+ 6937 8838
= 10341 1
+ 5 10339
+ 17 8838
= 10344 25
spec 56 8063 1226
refl 10343
law 10347
subst 10345 10339 8063 10346 10348
+ 1 8838
= 10341 10350
refl 10340
law 10352
subst 10351 1042 5 8852 10353
subst 10342 10343 10249 10349 10354
spec 8859 8063 8865
subst 10338 10340 10249 10355 10356
refl 10261
law 10358
subst 10337 10259 10249 10357 10359
subst 10265 10266 10253 10335 10360
spec 8958 10249 8959
subst 10252 10261 10253 10361 10362
subst 10252 10253 10246 10258 10363
* 2514 4623
* 7560 10238
= 10366 8956
= 10238 1
* 2512 5
* 2514 17
= 10370 1
+ 1042 69
+ 6937 348
= 10373 1
+ 5 69
+ 17 348
= 10376 25
refl 10375
law 10378
subst 10377 69 8063 9667 10379
= 10373 9791
refl 10372
law 10382
subst 10381 1042 5 8852 10383
subst 10374 10375 10249 10380 10384
spec 2534 5 2541
subst 10371 10372 10249 10385 10386
= 10238 4284
refl 4623
law 10389
subst 10388 168 2512 2572 10390
subst 10368 10369 10249 10387 10391
refl 10365
law 10393
subst 10367 4623 10249 10392 10394
* 1 10238
= 10239 10396
subst 10397 283 2514 8429 10242
subst 10248 10365 10250 10395 10398
subst 10248 10250 10246 10364 10399
subst 10247 10237 10246 10400 10242
+ 5 8039
* 2512 10402
+ 17 8064
* 2514 10404
= 10405 1
+ 8063 9766
+ 10402 10407
+ 8041 9865
+ 10404 10409
= 10410 1
+ 8039 10407
+ 5 10412
+ 8064 10409
+ 17 10414
= 10415 25
= 10414 1
+ 8063 10270
+ 8064 9865
+ 8041 10419
= 10420 9458
refl 10418
law 10422
subst 10421 10270 10244 10274 10423
+ 8064 9458
+ 8041 9426
= 10425 10426
+ 8179 8
+ 8179 1
+ 5 10429
= 10428 10430
all 10431
spec 34 8039 1226
spec 10432 8063 10433
spec 10427 9766 10434
subst 10417 10418 10245 10424 10435
refl 10413
law 10437
subst 10416 10412 10245 10436 10438
+ 10404 1
+ 17 9426
= 10440 10441
spec 7318 8039 7319
spec 10442 10407 10443
subst 10411 10413 10246 10439 10444
* 51 10402
* 17 10402
+ 10446 10447
* 51 10404
* 112 10404
+ 10449 10450
= 10451 1
+ 10402 10447
+ 10404 10450
= 10454 10440
= 10450 1
+ 69 9901
* 112 8064
+ 348 10458
= 10459 1
+ 8063 9901
+ 8041 10458
= 10462 9458
= 10458 1
* 8063 112
spec 9532 112 9533
* 348 127
= 10467 7907
refl 9911
law 10469
subst 10468 69 8063 9667 10470
= 1 10467
spec 9809 112 9810
subst 10472 9911 9901 10473 10470
subst 10464 9911 10465 10471 10474
subst 10464 10465 9766 10466 10475
refl 10461
law 10477
subst 10463 9901 9766 10476 10478
+ 1 10458
= 10459 10480
refl 10457
law 10482
subst 10481 69 8063 9667 10483
subst 10460 10461 10407 10479 10484
* 112 25
+ 348 238
= 10486 10487
spec 8265 5 8266
spec 10488 8039 10489
subst 10456 10457 10407 10485 10490
refl 10453
law 10492
subst 10455 10447 10407 10491 10493
+ 1 10450
= 10451 10495
= 10449 1
+ 1042 9569
* 51 8064
+ 6937 10499
= 10500 1
+ 5 9569
+ 17 10499
= 10503 25
spec 56 8039 1226
refl 10502
law 10506
subst 10504 9569 8039 10505 10507
+ 1 10499
= 10500 10509
refl 10498
law 10511
subst 10510 1042 5 8852 10512
subst 10501 10502 10402 10508 10513
spec 8859 8039 8865
subst 10497 10498 10402 10514 10515
refl 10448
law 10517
subst 10496 10446 10402 10516 10518
subst 10452 10453 10408 10494 10519
spec 2534 10402 2541
subst 10406 10448 10408 10520 10521
subst 10406 10408 10246 10445 10522
* 2512 4637
* 2514 10082
= 10525 2532
= 10082 1
* 2514 5
* 7560 17
= 10529 1
+ 1042 148
+ 6937 146
= 10532 1
+ 5 148
+ 17 146
= 10535 25
refl 10534
law 10537
subst 10536 148 8039 8792 10538
+ 1 146
= 10532 10540
refl 10531
law 10542
subst 10541 1042 5 8852 10543
subst 10533 10534 10402 10539 10544
spec 8958 5 8959
subst 10530 10531 10402 10545 10546
= 10082 4284
refl 4637
law 10549
subst 10548 283 2514 8429 10550
subst 10527 10528 10402 10547 10551
refl 10524
law 10553
subst 10526 4637 10402 10552 10554
* 1 10082
= 10234 10556
refl 10228
law 10558
subst 10557 168 2512 2572 10559
subst 10236 10524 10403 10555 10560
subst 10236 10403 10246 10523 10561
subst 10236 10246 10237 10401 10562
subst 10236 10237 2955 10243 10563
subst 10235 10228 2955 10564 10559
* 831 1
= 10566 10108
= 1 10231
= 10231 1
* 512 283
* 10570 2955
* 519 561
* 10572 831
* 1 831
= 10573 10574
* 519 1
= 10576 10165
spec 66 512 1226
spec 10577 283 10578
refl 10571
law 10580
subst 10575 10570 2955 10579 10581
= 1 10573
* 10572 1
* 519 571
= 10584 10585
* 4422 1
* 690 59
= 10587 10588
all 10589
spec 86 512 1226
spec 10590 283 10591
spec 10586 2955 10592
subst 10583 10571 10229 10593 10581
subst 10569 10571 10051 10582 10594
refl 10229
law 10596
subst 10568 10229 10051 10595 10597
refl 10052
law 10599
subst 10567 10051 10229 10598 10600
subst 10233 2955 10228 10565 10601
* 10082 1
* 5583 10603
* 10234 10576
= 10604 10605
* 7039 59
* 568 926
= 10607 10608
all 10609
* 2607 59
* 4848 70
= 10611 10612
all 10613
all 10614
spec 354 168 1226
spec 10615 512 10616
spec 10610 4637 10617
spec 10606 10091 10618
subst 10227 10230 10052 10602 10619
refl 10112
law 10621
subst 10226 10112 10052 10620 10622
refl 10106
law 10624
subst 10225 10052 10112 10623 10625
subst 10111 10114 10097 10223 10626
+ 10103 1
= 10104 10628
refl 10102
law 10630
subst 10629 10050 10053 1226 10631
subst 10105 10106 10097 10627 10632
+ 10084 1
* 832 10634
+ 10103 10201
= 10635 10636
* 1254 8
+ 10073 10207
= 10638 10639
all 10640
spec 74 2956 1226
spec 10641 10092 10642
spec 10637 1 10643
subst 10100 10102 10097 10633 10644
mp 10098 10099 10645
intro 10646
mp 10090 10094 10647
intro 10648
mp 10081 1226 10649
intro 10650
gen 10651
mp 10056 10072 10652
intro 10653
dne 10654
mp 10049 1226 10655
intro 10656
gen 10657
mp 9969 10040 10658
intro 10659
dne 10660
mp 9966 1226 10661
intro 10662
gen 10663
mp 378 1226 10664
intro 10665
dne 10666
intro 10667
intro 10668
intro 10669
intro 10670
gen 10671
gen 10672
gen 10673
gen 10674
mp 401 9956 10675
intro 10676
* 721 69
= 10678 1
* 112 83
* 112 69
* 127 10681
= 10682 1
* 112 8367
* 146 148
= 1 10685
spec 10305 70 10306
refl 350
law 10688
subst 10686 350 10684 10687 10689
= 10682 2940
= 10681 1
* 17 148
= 1 10693
= 10693 1
= 10693 70
refl 8367
law 10697
subst 10696 70 4284 9518 10698
subst 10695 9899 9762 9920 10699
subst 10694 8367 9762 10700 10698
* 17 64
= 10275 1
* 1 69
= 10284 59
refl 10704
law 10706
subst 10705 69 8063 9667 10707
* 4284 5
spec 9510 5 9511
* 70 5
= 10296 4284
refl 10711
law 10713
subst 10712 70 4284 9518 10714
= 1 10296
spec 9493 5 9523
subst 10716 10711 10702 10717 10714
subst 10703 10711 10709 10715 10718
subst 10703 10709 10704 10710 10719
subst 10703 10704 9762 10708 10720
= 10681 238
refl 83
law 10723
subst 10722 59 64 9486 10724
subst 10692 10702 9762 10721 10725
subst 10692 9762 8367 10701 10726
refl 10680
law 10728
subst 10691 83 8367 10727 10729
subst 10683 10684 350 10690 10730
spec 8766 59 8769
subst 10679 10680 350 10731 10732
gen 10733
gen 10734
gen 10735
gen 10736
mp 355 10677 10737
intro 10738
spec 337 1 1226
mp 229 10740 1226
* 17 9392
s 10742
= 4626 10743
imp 10744 89
all 10745
imp 10746 89
s 59
* 6 10748
= 10749 341
spec 10745 10748 1226
s 64
* 193 10752
* 1 1
* 1 10754
s 10755
= 10753 10756
subst 3772 5 193 1226 5828
* 6 5
s 10759
* 3136 10760
= 10761 1
+ 10754 10755
+ 10754 10763
+ 10754 10764
+ 1 10765
+ 1 10766
+ 1 10767
+ 51 10768
+ 51 10769
* 193 193
* 193 10771
s 10772
* 6 6
* 6 10774
s 10775
= 1 10776
= 10776 1
+ 10769 51
+ 339 340
+ 339 10780
+ 339 10781
+ 5 10782
+ 5 10783
+ 5 10784
+ 51 10785
+ 10786 51
= 10787 1
+ 10768 51
+ 51 10789
+ 10785 51
+ 51 10791
= 10792 216
= 10791 1
+ 51 10767
+ 1 10795
spec 8895 10767 8897
+ 10767 51
+ 1 10798
+ 10784 51
+ 5 10800
= 10801 8
= 10800 1
+ 51 10766
+ 1 10804
spec 8895 10766 8897
+ 10766 51
+ 1 10807
+ 10783 51
+ 5 10809
= 10810 8
= 10809 1
+ 51 10765
+ 1 10813
spec 8895 10765 8897
+ 10765 51
+ 1 10816
+ 10782 51
+ 5 10818
= 10819 8
= 10818 1
+ 51 10764
+ 10754 10822
+ 339 216
+ 339 1
+ 51 10825
= 10824 10826
+ 9392 8
+ 9392 1
+ 5 10829
= 10828 10830
all 10831
spec 34 10754 1226
spec 10832 51 10833
spec 10827 10764 10834
+ 10764 51
+ 10754 10836
+ 10781 51
+ 339 10838
= 10839 10825
= 10838 1
+ 51 10763
+ 10754 10842
spec 10827 10763 10834
+ 10763 51
+ 10754 10845
+ 10780 51
+ 339 10847
= 10848 10825
= 10847 1
+ 51 10755
+ 10754 10851
spec 10827 10755 10834
+ 10755 51
+ 10754 10854
+ 340 51
+ 339 10856
= 10857 10825
+ 340 1
+ 1 340
= 10859 10860
spec 15 10755 1226
spec 10861 51 10862
refl 10855
law 10864
subst 10858 10854 10851 10863 10865
+ 10780 1
+ 339 10859
= 10867 10868
+ 9392 5
+ 10870 1
= 10871 10828
all 10872
spec 23 10754 1226
spec 10873 10755 10874
spec 10869 51 10875
subst 10850 10855 10852 10866 10876
subst 10850 10852 10842 10853 10877
refl 10846
law 10879
subst 10849 10845 10842 10878 10880
+ 10781 1
+ 339 10867
= 10882 10883
spec 10873 10763 10874
spec 10884 51 10885
subst 10841 10846 10843 10881 10886
subst 10841 10843 10822 10844 10887
refl 10837
law 10889
subst 10840 10836 10822 10888 10890
+ 10782 1
+ 339 10882
= 10892 10893
spec 10873 10764 10874
spec 10894 51 10895
subst 10821 10837 10823 10891 10896
subst 10821 10823 10813 10835 10897
refl 10817
law 10899
subst 10820 10816 10813 10898 10900
+ 10783 1
+ 5 10892
= 10902 10903
spec 22 10765 7360
spec 10904 51 10905
subst 10812 10817 10814 10901 10906
subst 10812 10814 10804 10815 10907
refl 10808
law 10909
subst 10811 10807 10804 10908 10910
+ 10784 1
+ 5 10902
= 10912 10913
spec 22 10766 7360
spec 10914 51 10915
subst 10803 10808 10805 10911 10916
subst 10803 10805 10795 10806 10917
refl 10799
law 10919
subst 10802 10798 10795 10918 10920
+ 10785 1
+ 5 10912
= 10922 10923
spec 22 10767 7360
spec 10924 51 10925
subst 10794 10799 10796 10921 10926
subst 10794 10796 10769 10797 10927
refl 10790
law 10929
subst 10793 10789 10769 10928 10930
+ 10786 1
+ 51 10922
= 10932 10933
spec 9441 10768 9442
spec 10934 51 10935
subst 10788 10790 10770 10931 10936
s 10769
= 1 10787
+ 10769 0
s 10940
+ 10786 0
s 10942
= 10943 193
add0 10769
law 10945
refl 10941
law 10947
subst 10944 10940 10769 10946 10948
addS 10769 0
law 10950
subst 10788 10941 10938 10949 10951
refl 10779
law 10953
subst 10939 10779 10938 10952 10954
= 10776 193
= 10775 1
+ 1 10754
+ 1 10958
+ 51 10959
* 216 10960
+ 5 339
+ 5 10962
+ 51 10963
* 2535 10964
= 10965 1
+ 1 10764
+ 10960 10967
+ 5 10781
+ 10964 10969
= 10970 1
+ 10959 10967
+ 51 10972
+ 10963 10969
+ 51 10974
= 10975 216
= 10974 1
+ 10958 10967
+ 1 10978
+ 10962 10969
+ 5 10980
= 10981 8
= 10980 1
+ 10754 10967
+ 1 10984
+ 339 10969
+ 5 10986
= 10987 8
+ 339 8
+ 5 10825
= 10989 10990
spec 10832 1 10833
spec 10991 10764 10992
refl 10985
law 10994
subst 10988 10984 10766 10993 10995
+ 10962 1
= 10997 10990
spec 22 10754 7360
spec 10998 10967 10999
subst 10983 10985 10767 10996 11000
refl 10979
law 11002
subst 10982 10978 10767 11001 11003
+ 10963 1
+ 5 10997
= 11005 11006
spec 22 10958 7360
spec 11007 10967 11008
subst 10977 10979 10768 11004 11009
refl 10973
law 11011
subst 10976 10972 10768 11010 11012
+ 10964 1
+ 51 11005
= 11014 11015
spec 9441 10959 9442
spec 11016 10967 11017
subst 10971 10973 10769 11013 11018
* 51 10960
* 1 10960
+ 11020 11021
* 51 10964
* 5 10964
+ 11023 11024
= 11025 1
+ 10960 11021
+ 10964 11024
= 11028 11014
= 11024 1
* 1 10959
+ 52 11031
* 5 10963
+ 7411 11033
= 11034 1
+ 1 11031
+ 5 11033
= 11037 8
= 11033 1
* 1 10958
+ 10754 11040
* 5 10962
+ 339 11042
= 11043 10825
* 5 8
+ 339 59
= 11045 11046
spec 73 1 7465
spec 11047 10754 11048
refl 11041
law 11050
subst 11044 11040 10763 11049 11051
spec 11047 10958 11048
subst 11039 11041 10764 11052 11053
refl 11036
law 11055
subst 11038 11031 10764 11054 11056
+ 1 11033
= 11034 11058
refl 11032
law 11060
subst 11059 52 1 7473 11061
subst 11035 11036 10967 11057 11062
spec 7480 10959 7481
subst 11030 11032 10967 11063 11064
refl 11027
law 11066
subst 11029 11021 10967 11065 11067
+ 1 11024
= 11025 11069
= 11023 1
* 51 10959
+ 9566 11072
* 51 10963
+ 9566 11074
= 11075 1
+ 51 11072
+ 51 11074
= 11078 216
= 11074 1
* 51 10958
+ 55 11081
* 51 10962
+ 1042 11083
= 11084 1
+ 1 11081
+ 5 11083
= 11087 8
= 11083 1
* 51 10754
+ 55 11090
* 51 339
+ 1042 11092
= 11093 1
+ 1 11090
+ 5 11092
= 11096 8
spec 56 10754 1226
refl 11095
law 11099
subst 11097 11090 10754 11098 11100
+ 1 11092
= 11093 11102
refl 11091
law 11104
subst 11103 55 1 3204 11105
subst 11094 11095 10958 11101 11106
spec 8863 1 8864
spec 8862 10754 11108
subst 11089 11091 10958 11107 11109
refl 11086
law 11111
subst 11088 11081 10958 11110 11112
+ 1 11083
= 11084 11114
refl 11082
law 11116
subst 11115 55 1 3204 11117
subst 11085 11086 10959 11113 11118
spec 8862 10958 11108
subst 11080 11082 10959 11119 11120
refl 11077
law 11122
subst 11079 11072 10959 11121 11123
+ 1 11074
= 11075 11125
refl 11073
law 11127
subst 11126 9566 51 9581 11128
subst 11076 11077 10960 11124 11129
spec 9588 10959 9589
subst 11071 11073 10960 11130 11131
refl 11022
law 11133
subst 11070 11020 10960 11132 11134
subst 11026 11027 10968 11068 11135
spec 2539 1 2540
spec 2538 10960 11137
subst 10966 11022 10968 11136 11138
subst 10966 10968 10769 11019 11139
* 216 10771
* 2535 10774
= 11142 2536
= 10774 1
* 216 216
* 2535 2535
= 11146 1
+ 216 10958
spec 9440 10958 10027
* 1 216
+ 9586 11150
* 51 2535
* 5 2535
+ 11152 11153
= 11154 1
+ 216 11150
+ 2535 11153
= 11157 9439
= 11153 1
+ 52 10754
+ 7411 339
+ 1 339
= 11161 11162
refl 11160
law 11164
subst 11163 52 1 7473 11165
spec 7480 1 7481
subst 11159 11160 10958 11166 11167
refl 11156
law 11169
subst 11158 11150 10958 11168 11170
+ 1 11153
= 11154 11172
= 11152 1
+ 9566 1042
= 11175 1
+ 1 1042
= 11175 11177
refl 9587
law 11179
subst 11178 9566 51 9581 11180
subst 11176 3176 216 3207 11181
spec 9588 1 9589
subst 11174 9587 216 11182 11183
refl 11151
law 11185
subst 11173 9586 216 11184 11186
subst 11155 11156 11148 11171 11187
spec 2538 216 11137
subst 11147 11151 11148 11188 11189
subst 11147 11148 10960 11149 11190
* 216 193
* 2535 6
= 11193 2536
refl 11192
law 11195
subst 11194 193 216 3199 11196
* 1 6
= 10774 11198
refl 10771
law 11200
subst 11199 193 216 3199 11201
subst 11144 11192 11145 11197 11202
subst 11144 11145 10960 11191 11203
refl 11141
law 11205
subst 11143 10771 10960 11204 11206
* 1 10774
= 10775 11208
refl 10772
law 11210
subst 11209 193 216 3199 11211
subst 10957 11141 10961 11207 11212
subst 10957 10961 10769 11140 11213
refl 10773
law 11215
subst 10956 10772 10769 11214 11216
subst 10778 10938 10779 10955 11217
subst 10778 10779 10770 10937 11218
subst 10777 10773 10770 11219 11216
+ 51 216
+ 51 10958
* 11221 11222
+ 51 2535
+ 51 10962
* 11224 11225
= 11226 1
+ 1 10967
+ 51 11228
+ 11222 11229
+ 5 10969
+ 51 11231
+ 11225 11232
= 11233 1
+ 10958 11229
+ 51 11235
+ 10962 11232
+ 51 11237
= 11238 216
= 11237 1
+ 10754 11229
+ 1 11241
+ 339 11232
+ 5 11243
= 11244 8
= 11243 1
+ 10754 11228
+ 51 11247
+ 339 11231
+ 51 11249
= 11250 216
= 11249 1
spec 10991 10967 10992
subst 11252 10985 10767 10996 11253
refl 11248
law 11255
subst 11251 11247 10767 11254 11256
spec 10827 11228 10834
subst 11246 11248 10795 11257 11258
refl 11242
law 11260
subst 11245 11241 10795 11259 11261
spec 10998 11229 10999
subst 11240 11242 10796 11262 11263
subst 11240 10796 10769 10797 11264
refl 11236
law 11266
subst 11239 11235 10769 11265 11267
+ 11225 1
+ 51 10997
= 11269 11270
spec 9441 10958 9442
spec 11271 11229 11272
subst 11234 11236 10770 11268 11273
* 51 11222
* 216 11222
+ 11275 11276
* 51 11225
* 2535 11225
+ 11278 11279
= 11280 1
+ 11222 11276
+ 11225 11279
= 11283 11269
= 11279 1
+ 1 10763
+ 11222 11286
+ 5 10780
+ 11225 11288
= 11289 1
+ 10958 11286
+ 51 11291
+ 10962 11288
+ 51 11293
= 11294 216
= 11293 1
+ 10754 11286
+ 1 11297
+ 339 11288
+ 5 11299
= 11300 8
spec 10991 10763 10992
refl 11298
law 11303
subst 11301 11297 10967 11302 11304
spec 10998 11286 10999
subst 11296 11298 11228 11305 11306
refl 11292
law 11308
subst 11295 11291 11228 11307 11309
spec 11271 11286 11272
subst 11290 11292 11229 11310 11311
* 1 11222
+ 11275 11313
* 5 11225
+ 11278 11315
= 11316 1
+ 11222 11313
+ 11225 11315
= 11319 11269
= 11315 1
+ 52 11040
+ 7411 11042
= 11323 1
+ 1 11040
+ 5 11042
= 11326 8
refl 11325
law 11328
subst 11327 11040 10763 11049 11329
+ 1 11042
= 11323 11331
refl 11322
law 11333
subst 11332 52 1 7473 11334
subst 11324 11325 11286 11330 11335
spec 7480 10958 7481
subst 11321 11322 11286 11336 11337
refl 11318
law 11339
subst 11320 11313 11286 11338 11340
+ 1 11315
= 11316 11342
= 11278 1
+ 9566 11081
+ 9566 11083
= 11346 1
+ 51 11081
+ 51 11083
= 11349 216
refl 11348
law 11351
subst 11350 11081 10958 11110 11352
= 11346 11114
refl 11345
law 11355
subst 11354 9566 51 9581 11356
subst 11347 11348 11222 11353 11357
spec 9588 10958 9589
subst 11344 11345 11222 11358 11359
refl 11314
law 11361
subst 11343 11275 11222 11360 11362
subst 11317 11318 11287 11341 11363
spec 2538 11222 11137
subst 11285 11314 11287 11364 11365
subst 11285 11287 11229 11312 11366
refl 11282
law 11368
subst 11284 11276 11229 11367 11369
+ 1 11279
= 11280 11371
refl 11277
law 11373
subst 11372 11275 11222 11360 11374
subst 11281 11282 11230 11370 11375
* 11224 1
+ 55 2536
= 11377 11378
spec 2539 216 2540
spec 11379 11222 11380
subst 11227 11277 11230 11376 11381
subst 11227 11230 10770 11274 11382
* 193 1
s 11384
* 11221 11385
* 11224 10760
= 11387 11377
= 10760 1
+ 10958 51
+ 10962 51
= 11391 1
+ 51 10754
+ 1 11393
spec 8895 10754 8897
+ 10754 51
+ 1 11396
+ 339 51
+ 5 11398
= 11399 8
= 10825 11162
spec 15 10754 1226
spec 11401 51 11402
refl 11397
law 11404
subst 11400 11396 11393 11403 11405
spec 10998 51 10999
subst 11392 11397 11394 11406 11407
subst 11392 11394 11222 11395 11408
s 10958
= 1 11391
+ 10958 0
s 11412
+ 10962 0
s 11414
= 11415 193
add0 10958
law 11417
refl 11413
law 11419
subst 11416 11412 10958 11418 11420
addS 10958 0
law 11422
subst 11392 11413 11410 11421 11423
refl 11390
law 11425
subst 11411 11390 11410 11424 11426
= 10760 193
= 10759 1
* 216 1
* 2535 5
= 11431 1
+ 55 10754
+ 1042 339
= 11434 11162
refl 11433
law 11436
subst 11435 55 1 3204 11437
spec 2538 1 11137
subst 11432 11433 10958 11438 11439
= 10759 64
refl 11384
law 11442
subst 11441 193 216 3199 11443
subst 11429 11430 10958 11440 11444
refl 11385
law 11446
subst 11428 11384 10958 11445 11447
subst 11389 11410 11390 11427 11448
subst 11389 11390 11222 11409 11449
refl 11386
law 11451
subst 11388 11385 11222 11450 11452
* 1 10760
= 10761 11454
s 193
= 3136 1
+ 216 51
+ 2535 51
= 11459 1
+ 51 3180
+ 51 3183
= 11462 216
refl 11461
law 11464
subst 11463 3180 216 3182 11465
spec 9440 51 10027
subst 11460 11461 11221 11466 11467
s 216
= 1 11459
+ 216 0
s 11471
+ 2535 0
s 11473
= 11474 193
add0 216
law 11476
refl 11472
law 11478
subst 11475 11471 216 11477 11479
addS 216 0
law 11481
subst 11460 11472 11469 11480 11482
refl 11458
law 11484
subst 11470 11458 11469 11483 11485
= 3136 193
refl 11456
law 11488
subst 11487 193 216 3199 11489
subst 11457 11469 11458 11486 11490
subst 11457 11458 11221 11468 11491
* 11456 11385
refl 11493
law 11494
subst 11455 11456 11221 11492 11495
subst 10762 11386 11223 11453 11496
subst 10762 11223 10770 11383 11497
subst 10762 10770 10773 11220 11498
subst 10757 193 5 10758 11499
mp 10750 10751 11500
intro 11501
mp 10747 1226 11502
intro 11503
gen 11504
mp 196 10741 11505
intro 11506
dne 11507
intro 11508
gen 11509
mp 347 10739 11510
intro 11511
spec 198 1 1226
imp 229 4247
spec 189 0 1226
spec 11514 1 11515
mp 229 11516 1226
subst 1066 1 0 1226 3309
mp 1552 11517 11518
intro 11519
mp 192 11513 11520
intro 11521
gen 11522
mp 338 11512 11523
intro 11524
imp 316 89
all 11526
= 6019 17
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 616 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
* 193 5
spec 300 11538 1226
spec 11537 17 11539
imp 624 89
all 11541
imp 11542 89
spec 11541 1 1226
imp 6026 624
* 381 1
+ 11546 5
= 11547 512
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 1032 11552
imp 11553 89
imp 11554 1041
all 11555
= 309 519
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
imp 307 11561
imp 11562 89
= 519 318
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 307 11568
imp 11569 89
imp 11563 11570
all 11571
all 11572
spec 329 112 1226
spec 11573 17 11574
spec 11556 5 11575
spec 11545 1 11576
mp 316 11577 1226
mp 325 11544 11578
intro 11579
mp 11543 1226 11580
intro 11581
gen 11582
mp 11527 11540 11583
intro 11584
dne 11585
gen 11586
gen 11587
gen 11588
mp 336 11525 11589
intro 11590
mp 315 1226 6149
intro 11592
dne 11593
mp 307 1226 11594
mp 313 1226 1226
intro 11596
intro 11597
mp 315 1226 11598
intro 11599
dne 11600
spec 464 1 1226
= 1 6162
subst 11603 309 127 1226 6170
subst 4602 309 318 6171 11604
mp 319 11602 11605
intro 11606
mp 466 1226 11607
intro 11608
gen 11609
mp 312 11601 11610
intro 11611
dne 11612
mp 322 11595 11613
intro 11614
intro 11615
gen 11616
gen 11617
gen 11618
gen 11619
mp 330 11591 11620
intro 11621
= 289 168
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 287 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 299 11632
all 11633
= 7 168
imp 11635 89
all 11636
imp 11637 89
+ 4626 5
= 11639 0
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
imp 11638 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
ind 299
+ 58 0
= 11651 0
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
imp 220 11656
imp 11657 89
spec 11647 0 1226
mp 220 1226 9971
* 193 0
+ 11661 0
= 11662 0
spec 11653 0 1226
* 6 0
+ 11665 0
= 11666 1
mul0 193
law 11668
add0 11661
law 11670
subst 11667 11661 0 11669 11671
mp 11663 11664 11672
intro 11673
mp 11655 11660 11674
intro 11675
mp 11658 11659 11676
intro 11677
mp 11649 11650 11678
+ 571 5
= 11680 283
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
imp 9057 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
mp 293 1226 1226
intro 11691
intro 11692
mp 295 1226 11693
intro 11694
dne 11695
+ 6200 5
= 11697 561
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 9152 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
= 6 283
imp 11708 89
+ 1046 1
= 11710 561
imp 11711 89
all 11712
imp 11713 89
+ 571 168
= 11715 283
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
imp 11714 11720
imp 11721 89
spec 11705 6 1226
imp 10004 89
+ 1335 1
= 11725 5
imp 11726 89
all 11727
imp 11728 89
imp 11724 11729
imp 1286 11730
spec 210 6 1226
spec 11731 283 11732
mp 5403 11733 1226
mp 11709 11734 1226
mp 11714 1226 11735
+ 288 6
= 11737 168
spec 11717 1 1226
+ 568 168
= 11740 1
s 289
s 6192
= 11743 193
refl 11742
law 11745
subst 11744 289 17 1226 11746
addS 288 5
law 11748
subst 11741 11742 168 11747 11749
mp 11738 11739 11750
intro 11751
mp 11719 11736 11752
intro 11753
mp 11722 11723 11754
intro 11755
mp 11707 1226 11756
intro 11757
+ 571 0
= 11759 283
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
imp 4544 11764
imp 11765 89
spec 11705 0 1226
spec 220 112 1226
mp 4544 1226 11768
* 283 193
+ 11770 0
= 11771 168
spec 11761 193 1226
+ 6615 0
= 11774 1
+ 288 283
= 6461 1
+ 64 1
+ 64 168
= 11778 11779
= 1 561
= 1 168
refl 6
law 11783
subst 11782 6 283 1226 11784
refl 283
law 11786
subst 11781 283 6 11785 11787
+ 58 6
refl 11789
law 11790
subst 11780 6 283 11788 11791
subst 11777 11737 168 11750 11792
mulS 283 1
law 11794
add0 11770
law 11796
subst 11775 11770 11776 11795 11797
subst 11775 11776 168 11793 11798
mp 11772 11773 11799
intro 11800
mp 11763 11769 11801
intro 11802
mp 11766 11767 11803
intro 11804
mp 11707 1226 11805
intro 11806
mp 11709 11758 11807
intro 11808
dne 11809
mp 11707 1226 11810
intro 11811
gen 11812
mp 292 11696 11813
intro 11814
dne 11815
intro 11816
mp 295 1226 6351
intro 11818
dne 11819
mp 287 11817 11820
mp 11690 1226 11821
intro 11822
gen 11823
mp 298 1226 11824
intro 11825
dne 11826
intro 11827
gen 11828
mp 11634 11679 11829
gen 11830
mp 301 11622 11831
intro 11832
= 8 283
imp 11834 89
all 11835
imp 11836 89
imp 11837 268
imp 229 11838
all 11839
imp 11840 272
imp 11841 89
imp 11842 89
imp 229 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 280 11848
all 11849
= 8 0
imp 11851 89
all 11852
imp 11853 89
imp 11854 268
imp 229 11855
all 11856
imp 11857 200
imp 11858 89
imp 11859 89
imp 229 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
ind 280
= 59 168
imp 11867 89
all 11868
imp 11869 89
imp 11854 11870
imp 229 11871
all 11872
imp 102 89
imp 11873 11874
imp 11875 89
imp 11876 89
imp 220 11877
imp 11878 89
spec 11863 193 1226
= 216 0
imp 11881 89
all 11882
imp 11883 89
spec 181 0 1226
spec 4549 1 4550
spec 4548 0 11886
mp 229 11887 1226
mp 11854 11888 1226
mp 11884 11885 11889
intro 11890
dne 11891
intro 11892
intro 11893
gen 11894
mp 11873 1226 11895
mp 102 11896 3239
intro 11897
mp 11876 11660 11898
intro 11899
mp 11879 11880 11900
intro 11901
mp 11865 11866 11902
= 8 561
imp 11904 89
all 11905
imp 11906 89
imp 11907 268
imp 229 11908
all 11909
imp 635 89
imp 11910 11911
imp 11912 89
imp 11913 89
imp 229 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
* 5 168
= 216 11920
imp 11921 89
all 11922
imp 11923 89
* 17 283
= 59 11925
imp 11926 89
all 11927
imp 11928 89
imp 11837 11929
imp 229 11930
all 11931
= 113 11920
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
imp 11932 11937
imp 11938 89
imp 11939 89
imp 11924 11940
imp 11941 89
spec 11917 11198 1226
= 216 168
imp 11944 89
all 11945
imp 11946 89
spec 236 1 1226
spec 235 6 11948
mp 229 11949 1226
spec 220 5 1226
mp 11947 11950 11951
mp 11924 1226 11952
imp 11782 89
= 70 112
imp 11955 89
all 11956
imp 11957 89
= 70 148
imp 11959 89
all 11960
imp 11961 89
imp 11958 11962
spec 249 1 1226
spec 248 5 11964
spec 11963 168 11965
imp 363 416
imp 229 11967
spec 11968 1 1226
mp 229 11969 1226
spec 251 17 9270
spec 209 168 6721
mp 11837 11972 1226
mp 11954 11973 1226
mp 287 11971 11974
mp 264 11970 11975
mp 268 11966 11976
mp 11929 1226 11977
intro 11978
= 64 11920
spec 11927 5 1226
= 4284 11925
subst 1066 1 168 1226 3309
* 1 283
= 288 11984
spec 66 168 1226
spec 11985 5 11986
subst 11982 168 1 11983 11987
mp 11980 11981 11988
intro 11989
mp 11929 1226 11990
intro 11991
mp 11954 11979 11992
intro 11993
dne 11994
intro 11995
intro 11996
gen 11997
mp 11932 1226 11998
= 8 11920
imp 12000 89
all 12001
imp 12002 89
spec 5180 1 5181
spec 6879 11198 12004
mp 121 12005 1226
spec 259 1 1226
spec 258 6 12007
mp 11947 12008 11951
mp 12003 12006 12009
mp 11936 11999 12010
intro 12011
mp 11939 11953 12012
intro 12013
mp 11942 11943 12014
intro 12015
intro 12016
mp 121 1226 1226
intro 12018
intro 12019
mp 273 1226 12020
intro 12021
dne 12022
mp 121 12017 12023
intro 12024
mp 271 1226 1226
intro 12026
intro 12027
mp 273 1226 12028
intro 12029
dne 12030
mp 271 12025 12031
intro 12032
mp 274 1226 1226
intro 12034
intro 12035
mp 276 1226 12036
intro 12037
dne 12038
mp 274 12033 12039
intro 12040
mp 276 1226 5369
intro 12042
dne 12043
mp 229 12041 12044
intro 12045
mp 277 12046 1226
mp 11919 1226 12047
intro 12048
gen 12049
mp 279 1226 12050
intro 12051
dne 12052
intro 12053
gen 12054
mp 11850 11903 12055
gen 12056
mp 282 11833 12057
intro 12058
+ 7414 1
= 12060 69
imp 12061 89
all 12062
imp 12063 89
= 25 7414
imp 12065 89
all 12066
imp 12067 89
= 113 8252
imp 12069 89
all 12070
imp 12071 89
+ 8252 1
= 12073 5
imp 12074 89
all 12075
imp 12076 89
imp 12077 121
imp 12072 12078
spec 6880 7411 6881
spec 12079 59 12080
= 5 7411
spec 6728 7411 6729
= 1 7414
refl 7411
law 12085
subst 12084 7411 5 7437 12086
mp 12082 12083 12087
mp 12068 12081 12088
= 12073 148
imp 12090 89
all 12091
imp 12092 89
imp 229 12093
imp 9083 12094
= 147 731
imp 12096 89
all 12097
imp 12098 89
imp 108 12099
imp 1326 12100
all 12101
= 4174 148
imp 12103 89
all 12104
imp 12105 89
imp 108 12106
imp 4593 12107
all 12108
all 12109
spec 157 5 1226
spec 12110 5 12111
spec 12102 51 12112
spec 12095 1 12113
mp 3130 12114 3132
mp 229 12115 1226
mp 12064 12089 12116
intro 12117
gen 12118
gen 12119
mp 260 12059 12120
intro 12121
+ 2548 1
= 12123 3183
imp 12124 89
all 12125
imp 12126 89
= 8131 18
imp 12128 89
all 12129
imp 12130 89
imp 12131 6877
all 12132
spec 166 5 1226
spec 12133 1 12134
spec 164 51 12135
= 169 3183
imp 12137 89
all 12138
imp 12139 89
= 12123 168
imp 12141 89
all 12142
imp 12143 89
+ 2553 1
= 12145 283
imp 12146 89
all 12147
imp 12148 89
= 12145 5
imp 12150 89
all 12151
imp 12152 89
imp 1286 12153
imp 12149 12154
+ 7585 1
= 12156 17
imp 12157 89
all 12158
imp 12159 89
= 12156 5
imp 12161 89
all 12162
imp 12163 89
imp 108 12164
imp 12160 12165
all 12166
spec 125 3183 1226
spec 12167 6 12168
spec 12155 3180 12169
= 3183 6
imp 10007 12153
spec 110 3183 1226
spec 12172 6 12173
subst 11782 6 2535 10020 11784
subst 10007 2535 6 12175 10005
mp 12171 12174 12176
mp 12144 12170 12177
= 7 3183
imp 12179 89
all 12180
imp 12181 89
imp 186 1286
imp 4610 12183
spec 5454 193 5455
spec 12184 3180 12185
mp 173 12186 1226
= 193 3180
imp 3179 186
spec 110 193 1226
spec 12189 3180 12190
subst 3184 3180 216 3182 3197
subst 3179 216 3180 12192 3199
mp 12188 12191 12193
mp 12182 12187 12194
mp 12140 12178 12195
mp 12127 12136 12196
intro 12197
gen 12198
gen 12199
mp 253 12122 12200
intro 12201
= 2940 348
imp 12203 89
all 12204
imp 12205 89
* 112 64
= 12207 69
spec 12204 64 1226
* 127 8063
= 12210 1
* 238 5
* 731 17
= 12213 4284
refl 12212
law 12215
subst 12214 238 17 1226 12216
= 1 12213
spec 8767 1 8768
spec 8297 5 12219
subst 12218 12212 12207 12220 12216
subst 12211 12212 69 12217 12221
mp 12208 12209 12222
intro 12223
mp 12206 1226 12224
intro 12225
gen 12226
mp 241 1226 12227
intro 12228
dne 12229
intro 12230
gen 12231
gen 12232
gen 12233
mp 250 12202 12234
intro 12235
+ 9566 1
= 12237 69
imp 12238 89
all 12239
imp 12240 89
= 216 9566
imp 12242 89
all 12243
imp 12244 89
= 12237 5
imp 12246 89
all 12247
imp 12248 89
imp 12249 229
imp 12245 12250
spec 4549 9566 4550
spec 12251 59 12252
= 51 9566
imp 1449 229
spec 110 51 1226
spec 12255 9566 12256
= 1 9566
refl 9566
law 12259
subst 12258 9566 51 9581 12260
mp 12254 12257 12261
mp 12245 12253 12262
= 12237 148
imp 12264 89
all 12265
imp 12266 89
imp 229 12267
imp 493 12268
= 6938 731
imp 12270 89
all 12271
imp 12272 89
imp 108 12273
imp 359 12274
all 12275
spec 6953 5 6954
spec 12276 51 12277
spec 12269 1 12278
mp 225 12279 1226
mp 229 12280 1226
mp 12241 12263 12281
intro 12282
intro 12283
gen 12284
gen 12285
mp 237 12236 12286
intro 12287
spec 4553 1 4554
mp 97 12289 9039
gen 12290
mp 221 12288 12291
intro 12292
spec 5454 1 5455
spec 9033 5 12294
spec 5796 1 5797
mp 108 12296 1226
mp 187 12297 1226
mp 186 12295 12298
mp 204 12299 1226
mp 5440 5441 12300
intro 12301
dne 12302
intro 12303
intro 12304
gen 12305
gen 12306
mp 215 12293 12307
intro 12308
mp 192 11513 1226
spec 1115 1 1226
+ 561 5
= 12312 1
= 1 133
refl 135
law 12315
subst 12314 135 17 1226 12316
subst 769 17 135 12317 7237
= 12312 128
+ 51 2549
+ 112 193
+ 127 6
= 1 12322
= 12322 1
+ 112 216
+ 127 2535
= 12326 1
+ 51 113
+ 51 2889
= 12329 216
spec 7810 1 7811
refl 12328
law 12332
subst 12330 113 2549 12331 12333
+ 127 216
+ 51 128
= 12335 12336
spec 7822 51 7823
spec 12337 1 12338
subst 12327 12328 12320 12334 12339
= 12322 128
refl 12321
law 12342
subst 12341 193 216 3199 12343
subst 12324 12325 12320 12340 12344
subst 12323 12321 12320 12345 12343
+ 2514 1
+ 7560 5
= 12348 1
+ 7560 1
= 12350 12336
spec 9441 112 9442
spec 12351 1 12352
subst 12349 12328 12320 12334 12353
= 12312 13
refl 665
law 12356
subst 12355 283 2514 8429 12357
subst 12313 12347 12320 12354 12358
subst 12313 12320 12321 12346 12359
subst 12319 193 5 10758 12360
subst 12313 135 17 12318 12361
mp 1701 12311 12362
intro 12363
mp 1117 1226 12364
intro 12365
gen 12366
mp 196 12310 12367
intro 12368
dne 12369
mp 1704 1226 12370
intro 12371
= 112 113
= 1 2558
refl 2556
law 12375
subst 12374 2556 17 2562 12376
subst 12373 0 1 11518 12377
subst 4334 25 5 1226 12378
mp 37 1226 12379
intro 12380
dne 12381
mp 1704 1226 12382
intro 12383
mp 192 12372 12384
intro 12385
dne 12386
mp 1704 1226 12387
intro 12388
gen 12389
mp 107 1226 12390
intro 12391
dne 12392
intro 12393
intro 12394
gen 12395
gen 12396
mp 211 12309 12397
intro 12398
imp 186 89
= 8 168
imp 12401 89
all 12402
imp 12403 89
imp 12400 12404
all 12405
imp 206 12406
all 12407
imp 97 89
imp 12409 11854
all 12410
ind 206
mp 97 1226 9039
intro 12413
dne 12414
intro 12415
gen 12416
mp 12411 12412 12417
= 25 283
imp 12419 89
all 12420
imp 12421 89
spec 175 1 1226
spec 174 17 12423
imp 11911 363
spec 12425 1 1226
imp 635 4572
spec 175 17 1226
spec 12427 1 12428
mp 121 12429 1226
subst 2661 193 5 10758 12430
mp 1704 1226 12431
intro 12432
mp 272 12426 12433
mp 264 12424 12434
subst 11907 193 5 10758 12435
mp 12422 1226 12436
intro 12437
gen 12438
mp 196 12310 12439
intro 12440
dne 12441
mp 12404 1226 12442
intro 12443
spec 97 6 1226
subst 11837 0 1 11518 12445
mp 12404 1226 12446
intro 12447
mp 192 12444 12448
intro 12449
dne 12450
intro 12451
gen 12452
intro 12453
gen 12454
mp 12408 12418 12455
mp 207 12399 12456
intro 12457
= 193 0
imp 12459 89
= 6 193
imp 12461 89
all 12462
imp 12463 89
imp 12460 12464
imp 198 12465
all 12466
= 0 0
imp 12468 89
= 0 193
imp 12470 89
all 12471
imp 12472 89
imp 12469 12473
ind 198
mp 12468 1226 4255
intro 12476
dne 12477
intro 12478
mp 12474 12475 12479
= 193 193
spec 12462 1 1226
mp 12481 12482 3201
intro 12483
intro 12484
intro 12485
gen 12486
mp 12467 12480 12487
mp 199 12458 12488
intro 12489
mp 186 12295 1226
spec 110 1 1226
spec 109 5 12492
subst 3772 5 1 1226 5828
mp 1066 12493 12494
mp 204 12491 12495
mp 5440 5441 12496
intro 12497
intro 12498
gen 12499
gen 12500
mp 190 12490 12501
intro 12502
nz 1
law 12504
+ 5 193
= 12506 3187
+ 1 6
= 12508 3031
= 6 0
imp 12509 12510
+ 1 168
= 12512 13
= 168 5
imp 12513 12514
all 12515
spec 46 193 1226
spec 12516 0 12517
spec 12511 5 12518
+ 17 6
= 12520 1
= 1 2556
refl 3187
law 12523
subst 12522 3187 5 10010 12524
subst 9989 5 3187 12525 1226
+ 17 2535
= 12527 1
+ 17 216
= 12529 9998
spec 7663 51 7664
spec 12530 1 12531
subst 12528 8894 9986 9996 12532
= 12520 25
refl 12506
law 12535
subst 12534 193 216 3199 12536
subst 12521 8893 9986 12533 12537
subst 12521 9986 7 10025 12538
subst 12521 7 3187 12526 12539
mp 12507 12519 12540
mp 12459 12505 12541
mp 89 1226 12542
intro 12543
gen 12544
mp 179 1226 12545
intro 12546
dne 12547
intro 12548
gen 12549
mp 182 12503 12550
intro 12551
spec 4608 1 1226
= 2869 193
= 1 135
refl 25
law 12556
subst 12555 25 5 1226 12557
subst 3772 5 25 12558 5828
= 2869 1
+ 51 42
s 25
= 1 2870
= 2870 1
+ 42 51
+ 5 112
+ 12566 51
= 12567 1
+ 1 2512
spec 8895 17 8897
+ 1 2548
+ 5 2553
= 12572 8
refl 12571
law 12574
subst 12573 2548 2512 2552 12575
+ 12566 1
= 12577 7661
spec 22 17 7360
spec 12578 51 12579
subst 12568 12571 12569 12576 12580
subst 12568 12569 12561 12570 12581
s 42
= 1 12567
+ 42 0
s 12585
+ 12566 0
s 12587
= 12588 193
add0 42
law 12590
refl 12586
law 12592
subst 12589 12585 42 12591 12593
addS 42 0
law 12595
subst 12568 12586 12583 12594 12596
refl 12565
law 12598
subst 12584 12565 12583 12597 12599
= 2870 193
spec 2550 1 2551
refl 12562
law 12603
subst 12601 25 42 12602 12604
subst 12564 12583 12565 12600 12605
subst 12564 12565 12561 12582 12606
subst 12563 12562 12561 12607 12604
+ 2514 5
= 12609 1
+ 51 135
= 12611 216
refl 9998
law 12613
subst 12612 25 42 12602 12614
= 12347 12328
spec 9441 17 9442
spec 12616 1 12617
subst 12610 9998 12561 12615 12618
= 2869 13
refl 169
law 12621
subst 12620 168 2512 2572 12622
subst 12560 9997 12561 12619 12623
subst 12560 12561 12562 12608 12624
subst 12554 25 5 12559 12625
mp 170 12553 12626
intro 12627
mp 4610 1226 12628
intro 12629
gen 12630
mp 107 1226 12631
intro 12632
dne 12633
intro 12634
gen 12635
gen 12636
mp 176 12552 12637
intro 12638
spec 130 1 1226
+ 113 5
= 12641 18
= 8131 113
= 2889 112
imp 12643 12644
= 4818 8
= 4817 5
imp 12646 12647
all 12648
spec 40 113 1226
spec 12649 17 12650
spec 12645 5 12651
+ 2889 17
= 12653 1
+ 1 12566
+ 133 5
= 1 12656
= 12656 1
+ 17 127
+ 12659 5
= 12660 1
+ 5 2549
spec 32 112 7679
+ 17 2889
= 12664 25
refl 7661
law 12666
subst 12665 113 2549 12331 12667
+ 12659 1
+ 17 128
= 12669 12670
spec 7318 112 7319
spec 12671 1 12672
subst 12661 7661 12662 12668 12673
subst 12661 12662 12655 12663 12674
= 12656 13
spec 7810 5 7811
refl 159
law 12678
subst 12676 135 12566 12677 12679
subst 12658 12577 12655 12675 12680
subst 12657 159 12655 12681 12679
+ 2549 5
+ 5 127
+ 12684 17
= 12685 1
+ 1 135
+ 5 133
= 12688 8
refl 12687
law 12690
subst 12689 135 12566 12677 12691
+ 12684 1
= 12693 7831
spec 22 112 7360
spec 12694 5 12695
subst 12686 12687 12655 12692 12696
= 12653 42
refl 12641
law 12699
subst 12698 113 2549 12331 12700
subst 12654 12683 12655 12697 12701
subst 12654 12655 159 12682 12702
subst 12654 159 18 1226 12703
mp 12642 12652 12704
mp 114 12640 12705
intro 12706
mp 132 1226 12707
intro 12708
gen 12709
mp 162 1226 12710
intro 12711
dne 12712
intro 12713
gen 12714
gen 12715
gen 12716
mp 167 12639 12717
intro 12718
* 364 112
+ 12720 1
= 12721 146
imp 12722 89
all 12723
imp 12724 89
* 512 127
+ 12726 1
= 12727 12720
imp 12728 89
all 12729
imp 12730 89
+ 8039 2940
+ 12720 12732
= 12733 146
spec 12729 12732 1226
+ 8064 64
+ 12726 12736
= 12737 4761
= 1 7200
refl 475
law 12740
subst 12739 475 127 1226 12741
subst 4186 127 475 12742 4732
* 7200 5
+ 8064 12744
+ 12726 12745
* 7200 1
= 12746 12747
= 1 2889
refl 113
law 12750
subst 12749 113 17 1226 12751
subst 769 17 113 12752 7237
= 12746 1
+ 8039 8179
+ 4790 12755
+ 64 12756
* 475 113
* 7200 2889
= 1 12759
= 12759 1
+ 5 364
* 12762 2549
+ 17 512
* 12764 12684
= 12765 1
+ 64 8039
+ 4790 8179
+ 12767 12768
+ 8063 8064
* 127 512
+ 7261 12771
+ 12770 12772
= 12773 1
+ 8039 12768
+ 64 12775
+ 8064 12772
+ 8063 12777
= 12778 8082
+ 8064 7288
+ 7261 9426
= 12780 12781
spec 10432 4790 10433
spec 12782 8179 12783
refl 12776
law 12785
subst 12779 12775 12756 12784 12786
+ 12770 1
+ 8063 9426
= 12788 12789
spec 8199 8039 8200
spec 12790 12768 12791
subst 12774 12776 12757 12787 12792
* 5 2549
* 364 2549
+ 12794 12795
* 17 12684
* 512 12684
+ 12797 12798
= 12799 1
+ 12767 12795
+ 12770 12798
= 12802 12788
= 12798 1
+ 2976 12720
+ 4373 12726
= 12806 1
+ 4790 12720
+ 7261 12726
= 12809 7288
spec 7895 112 7896
refl 12808
law 12812
subst 12810 12720 8179 12811 12813
+ 1 12726
= 12806 12815
refl 12805
law 12817
subst 12816 2976 4790 7897 12818
subst 12807 12808 12768 12814 12819
* 512 8
+ 4373 1084
= 12821 12822
* 519 8
+ 4400 10576
= 12824 12825
all 12826
spec 74 364 1226
spec 12827 1 12828
spec 12823 112 12829
subst 12804 12805 12768 12820 12830
refl 12801
law 12832
subst 12803 12795 12768 12831 12833
+ 1 12798
= 12799 12835
= 12797 1
+ 59 8039
+ 69 8064
= 12839 10271
refl 12838
law 12841
subst 12840 59 64 9486 12842
spec 7428 1 7429
spec 72 112 12844
subst 12837 12838 12767 12843 12845
refl 12796
law 12847
subst 12836 12794 12767 12846 12848
subst 12800 12801 12769 12834 12849
* 12764 1
+ 70 1084
= 12851 12852
* 135 1
+ 238 59
= 12854 12855
all 12856
spec 80 5 1226
spec 12857 364 12858
spec 12853 2549 12859
subst 12766 12796 12769 12850 12860
subst 12766 12769 12757 12793 12861
* 12762 113
* 12764 2889
= 12864 12851
refl 12863
law 12866
subst 12865 113 2549 12331 12867
* 1 2889
= 12759 12869
spec 7522 5 7523
refl 12758
law 12872
subst 12870 475 12762 12871 12873
subst 12761 12863 12763 12868 12874
subst 12761 12763 12757 12862 12875
subst 12760 12758 12757 12876 12873
+ 4790 8039
+ 64 12878
+ 8179 12879
+ 7261 8064
+ 8063 12881
+ 12771 12882
= 12883 1
+ 8179 12878
+ 64 12885
+ 12771 12881
+ 8063 12887
= 12888 8082
= 12887 1
+ 8179 8039
+ 4790 12891
+ 12771 8064
+ 7261 12893
= 12894 7288
+ 12771 1
+ 1 12771
= 12896 12897
spec 15 8179 1226
spec 12898 8039 12899
refl 12892
law 12901
subst 12895 12891 12755 12900 12902
+ 12771 7288
+ 7261 12896
= 12904 12905
* 364 519
+ 12907 8
+ 12907 1
+ 5 12909
= 12908 12910
all 12911
spec 34 8179 1226
spec 12912 4790 12913
spec 12906 8039 12914
subst 12890 12892 12756 12903 12915
refl 12886
law 12917
subst 12889 12885 12756 12916 12918
+ 12771 8082
+ 8063 12896
= 12920 12921
spec 12912 64 12913
spec 12922 12878 12923
subst 12884 12886 12757 12919 12924
* 475 1
+ 8039 12926
+ 8179 12927
+ 12771 12745
= 12929 12896
= 12745 1
+ 64 4790
+ 8039 12932
+ 8063 7261
+ 8064 12934
= 12935 1
+ 8039 4790
+ 64 12937
+ 8064 7261
+ 8063 12939
= 12940 8082
spec 10272 4790 10273
refl 12938
law 12943
subst 12941 12937 12878 12942 12944
+ 8064 8082
= 12946 12789
spec 10432 64 10433
spec 12947 4790 12948
subst 12936 12938 12879 12945 12949
= 12745 9426
= 12744 1
* 12762 1
* 12764 5
= 12954 1
+ 59 2976
+ 69 4373
= 12957 1
+ 64 2976
+ 8063 4373
= 12960 8082
refl 12959
law 12962
subst 12961 2976 4790 7897 12963
= 12957 7901
refl 12956
law 12966
subst 12965 59 64 9486 12967
subst 12958 12959 12932 12964 12968
spec 12853 1 12859
subst 12955 12956 12932 12969 12970
= 12744 64
refl 12926
law 12973
subst 12972 475 12762 12871 12974
subst 12952 12953 12932 12971 12975
refl 12927
law 12977
subst 12951 12926 12932 12976 12978
subst 12931 12933 12879 12950 12979
refl 12928
law 12981
subst 12930 12927 12879 12980 12982
+ 1 12745
= 12746 12984
+ 12720 12927
refl 12986
law 12987
subst 12985 12720 8179 12811 12988
subst 12754 12928 12880 12983 12989
subst 12754 12880 12757 12925 12990
subst 12754 12757 12758 12877 12991
subst 12748 113 17 12753 12992
subst 12738 475 127 12743 12993
mp 12734 12735 12994
intro 12995
mp 12731 1226 12996
intro 12997
gen 12998
mp 116 1226 12999
intro 13000
dne 13001
mp 12725 1226 13002
intro 13003
gen 13004
mp 131 1226 13005
intro 13006
dne 13007
intro 13008
intro 13009
gen 13010
gen 13011
gen 13012
gen 13013
mp 158 12719 13014
intro 13015
+ 2836 1
= 13017 133
imp 13018 89
all 13019
imp 13020 89
+ 2855 1
= 13022 2836
imp 13023 89
all 13024
imp 13025 89
+ 2836 8
= 13027 133
spec 13024 8 1226
+ 2855 18
= 13030 2549
+ 7200 1
= 13030 13032
= 13030 1
+ 112 364
+ 5 13035
+ 1 13036
+ 475 113
+ 7200 2889
= 1 13039
= 13039 1
+ 12762 2549
+ 12764 12684
= 13043 1
+ 1 13035
+ 5 13045
spec 32 13035 7679
+ 364 2549
+ 5 13048
+ 512 12684
+ 17 13050
= 13051 25
= 13050 1
+ 1 2836
+ 5 2855
= 13055 8
spec 7522 112 7523
refl 13054
law 13058
subst 13056 2836 13035 13057 13059
+ 512 8
+ 5 2697
= 13061 13062
+ 519 8
+ 5 2706
= 13064 13065
all 13066
spec 34 364 1226
spec 13067 1 13068
spec 13063 112 13069
subst 13053 13054 13045 13060 13070
refl 13049
law 13072
subst 13052 13048 13045 13071 13073
+ 12764 1
+ 17 2697
= 13075 13076
spec 7318 364 7319
spec 13077 2549 13078
subst 13044 13049 13046 13074 13079
subst 13044 13046 13037 13047 13080
+ 12762 113
+ 12764 2889
= 13083 13075
refl 13082
law 13085
subst 13084 113 2549 12331 13086
+ 1 2889
= 13039 13088
refl 13038
law 13090
subst 13089 475 12762 12871 13091
subst 13041 13082 13042 13087 13092
subst 13041 13042 13037 13081 13093
subst 13040 13038 13037 13094 13091
+ 13035 13
+ 127 512
+ 13097 7369
= 13098 1
+ 1 12762
+ 112 13100
+ 5 12764
+ 127 13102
= 13103 1
+ 112 12762
+ 1 13105
+ 127 12764
+ 5 13107
= 13108 8
+ 127 25
= 13110 12670
spec 7822 5 7823
spec 13111 364 13112
refl 13106
law 13114
subst 13109 13105 13036 13113 13115
spec 7832 12762 7833
subst 13104 13106 13037 13116 13117
+ 364 13
+ 112 13119
+ 512 7369
+ 127 13121
= 13122 128
= 13121 1
+ 1 475
+ 5 7200
= 13126 8
refl 13125
law 13128
subst 13127 475 12762 12871 13129
spec 13063 5 13069
subst 13124 13125 13100 13130 13131
refl 13120
law 13133
subst 13123 13119 13100 13132 13134
+ 13097 1
+ 127 2697
= 13136 13137
+ 475 1
= 13139 7819
all 13140
spec 23 112 1226
spec 13141 364 13142
spec 13138 13 13143
subst 13099 13120 13101 13135 13144
subst 13099 13101 13037 13118 13145
+ 13035 8
+ 13097 18
= 13148 13136
refl 13147
law 13150
subst 13149 8 13 7621 13151
+ 1 18
= 13030 13153
refl 13027
law 13155
subst 13154 2836 13035 13057 13156
subst 13034 13147 13096 13152 13157
subst 13034 13096 13037 13146 13158
subst 13034 13037 13038 13095 13159
subst 13033 113 17 12753 13160
subst 13031 475 127 12743 13161
mp 13028 13029 13162
intro 13163
mp 13026 1226 13164
intro 13165
gen 13166
mp 116 1226 13167
intro 13168
dne 13169
mp 13021 1226 13170
intro 13171
gen 13172
mp 131 1226 13173
intro 13174
dne 13175
intro 13176
intro 13177
gen 13178
gen 13179
gen 13180
gen 13181
mp 145 13016 13182
intro 13183
= 7830 17
spec 4591 8 1226
+ 364 18
= 13187 1
= 13187 13
= 1 4817
subst 13190 2889 112 1226 4991
subst 3825 112 2889 13191 3924
+ 1 12684
+ 4817 5
= 1 13194
= 13194 1
+ 5184 5
= 13197 1
+ 5 4718
spec 32 127 7679
+ 17 475
= 13201 25
spec 7586 1 7587
refl 7831
law 13204
subst 13202 128 4718 13203 13205
+ 5184 1
+ 17 4589
= 13207 13208
spec 7318 127 7319
spec 13209 1 13210
subst 13198 7831 13199 13206 13211
subst 13198 13199 13193 13200 13212
= 13194 13
spec 7586 5 7587
refl 8131
law 13216
subst 13214 2889 12684 13215 13217
subst 13196 12693 13193 13213 13218
subst 13195 8131 13193 13219 13217
+ 127 13
+ 364 7369
= 13222 1
+ 5 4817
= 13224 8
refl 13088
law 13226
subst 13225 2889 12684 13215 13227
all 13063
spec 34 127 1226
spec 13229 1 13230
spec 7821 5 13231
subst 13223 13088 13193 13228 13232
= 13187 4589
refl 7830
law 13235
subst 13234 8 13 7621 13236
subst 13188 13221 13193 13233 13237
subst 13188 13193 8131 13220 13238
subst 13189 2889 112 13192 13239
subst 13188 113 17 12753 13240
mp 13185 13186 13241
intro 13242
mp 4593 1226 13243
intro 13244
gen 13245
mp 116 1226 13246
intro 13247
dne 13248
mp 6877 1226 13249
intro 13250
gen 13251
mp 116 1226 13252
intro 13253
dne 13254
intro 13255
intro 13256
gen 13257
gen 13258
gen 13259
mp 126 13184 13260
intro 13261
= 3187 1
spec 106 0 1226
= 2556 1
subst 13265 5 1 1226 10010
mp 13263 13264 13266
intro 13267
intro 13268
gen 13269
gen 13270
mp 111 13262 13271
intro 13272
= 3180 193
spec 100 51 1226
subst 3185 216 193 3202 3182
mp 13274 13275 13276
intro 13277
gen 13278
mp 103 13273 13279
intro 13280
spec 95 1 1226
mp 3 13282 4279
intro 13283
gen 13284
mp 98 13281 13285
intro 13286
= 3031 1
spec 90 0 1226
mp 13288 13289 3033
intro 13290
gen 13291
mp 93 13287 13292
intro 13293
* 69 193
* 5 193
* 17 13296
= 13295 13297
imp 84 13298
all 13299
* 59 0
* 1 0
* 5 13302
= 13301 13303
ind 84
* 69 0
= 13306 1
* 5 0
* 17 0
= 13309 70
= 1 13308
mul0 1
law 13312
refl 13302
law 13314
subst 13311 13302 0 13313 13315
refl 13308
law 13317
subst 13310 0 13302 13316 13318
= 1 13309
mul0 5
law 13321
subst 13320 13308 0 13322 13318
subst 1552 13308 13303 13319 13323
mul0 59
law 13325
subst 13307 0 13303 13324 13326
mp 13304 13305 13327
* 348 6
= 13329 1
+ 82 69
* 348 5
+ 13332 348
= 13333 1
+ 83 69
+ 10681 348
= 13336 1
+ 59 5
* 17 13338
+ 69 17
* 112 13340
= 13341 238
* 17 6
= 1 13343
mulS 5 1
law 13345
refl 13296
law 13347
subst 13344 13296 13338 13346 13348
refl 13339
law 13350
subst 13342 13338 13296 13349 13351
= 1 13341
* 112 783
+ 10681 238
= 13354 13355
spec 8265 59 8266
spec 13356 5 13357
subst 13353 13339 13335 13358 13351
subst 13337 13339 13297 13352 13359
= 13333 9791
refl 13331
law 13362
subst 13361 82 83 1226 13363
subst 13334 13335 13297 13360 13364
mulS 69 1
law 13366
subst 13330 13331 13297 13365 13367
intro 13368
gen 13369
mp 13300 13328 13370
gen 13371
gen 13372
mp 87 13294 13373
intro 13374
* 2484 5
= 13376 1
* 1 18
* 5 2484
= 13379 1
+ 4284 64
+ 8039 8063
= 13382 1
+ 70 64
+ 148 8063
+ 148 1
= 13385 13386
spec 66 1 1226
spec 65 5 13388
refl 13384
law 13390
subst 13387 64 59 13389 13391
+ 1 8063
= 13382 13393
spec 65 17 13388
refl 13381
law 13396
subst 13394 4284 70 13395 13397
subst 13383 13384 77 13392 13398
* 5 113
+ 8039 59
= 13400 13401
spec 73 17 7465
spec 13402 5 13403
subst 13380 13381 77 13399 13404
* 2484 1
* 1 2484
= 13406 13407
spec 66 18 1226
spec 13408 1 13409
subst 13377 13378 77 13405 13410
gen 13411
gen 13412
gen 13413
mp 81 13375 13414
intro 13415
* 17 12506
* 17 193
+ 69 13418
= 13417 13419
imp 72 13420
all 13421
* 5 3031
+ 59 13308
= 13423 13424
ind 72
* 17 3187
= 13427 1
= 69 1
+ 59 0
+ 69 0
= 13431 783
refl 13430
law 13433
subst 13432 0 13308 13323 13434
= 1 13431
add0 59
law 13437
subst 13436 13430 59 13438 13434
subst 13429 13430 13424 13435 13439
= 13427 70
refl 13423
law 13442
subst 13441 3031 1 3033 13443
subst 13428 59 13424 13440 13444
mp 13425 13426 13445
* 112 12520
= 13447 1
* 17 9
s 18
* 112 13450
= 13451 1
+ 68 17
* 112 18
+ 13454 112
= 13455 1
+ 71 17
+ 348 148
+ 13458 112
= 13459 1
+ 70 17
+ 69 13461
+ 148 112
+ 348 13463
= 13464 757
* 112 6
= 1 13466
mulS 17 1
law 13468
refl 13418
law 13470
subst 13467 13418 13461 13469 13471
refl 13462
law 13473
subst 13465 13461 13418 13472 13474
+ 13458 1
+ 348 13386
= 13476 13477
+ 4338 1
+ 721 8
= 13479 13480
all 13481
spec 23 69 1226
spec 13482 70 13483
spec 13478 17 13484
subst 13460 13462 13419 13475 13485
= 13455 2549
refl 13453
law 13488
subst 13487 68 71 1226 13489
subst 13456 13457 13419 13486 13490
mulS 17 8
law 13492
subst 13452 13453 13419 13491 13493
= 13447 238
addS 5 1
law 13496
refl 13417
law 13498
subst 13495 12506 9 13497 13499
subst 13448 13449 13419 13494 13500
intro 13501
gen 13502
mp 13422 13446 13503
gen 13504
gen 13505
mp 75 13416 13506
intro 13507
= 13296 11538
imp 65 13509
all 13510
= 13302 48
ind 65
= 13308 1
= 1 4282
spec 49 1 1226
refl 48
law 13517
subst 13515 48 0 13516 13518
subst 13514 0 48 13519 13313
mp 13512 13513 13520
= 13343 1
= 13340 1
+ 64 5
* 6 17
= 1 13525
spec 62 1 1226
spec 61 5 13527
refl 11538
law 13529
subst 13526 11538 13524 13528 13530
= 13340 42
refl 13338
law 13533
subst 13532 59 64 1226 13534
subst 13523 13524 11538 13531 13535
subst 13522 13338 11538 13536 13346
intro 13537
gen 13538
mp 13511 13521 13539
gen 13540
mp 67 13508 13541
intro 13542
* 6 193
+ 13296 193
= 13544 13545
imp 61 13546
all 13547
+ 13302 0
= 11661 13549
ind 61
= 11665 1
+ 13308 0
= 1 13553
add0 13302
law 13555
refl 13549
law 13557
subst 13554 13549 13302 13556 13558
subst 1552 13302 13549 13559 13316
subst 13552 0 13549 13560 11669
mp 13550 13551 13561
* 168 6
= 13563 1
+ 4623 168
= 13565 1
+ 60 6
+ 69 5
+ 13568 168
= 13569 1
+ 60 5
s 13571
+ 13568 17
s 13573
= 13574 1
+ 13338 1
s 13576
+ 13340 5
s 13578
= 13579 1
+ 13338 193
+ 13340 6
= 13582 12508
refl 13581
law 13584
subst 13583 13338 13296 13349 13585
= 1 13582
addS 13338 1
law 13588
subst 13587 13581 13577 13589 13585
subst 13580 13581 13545 13586 13590
= 13574 193
+ 13568 1
+ 783 5
= 13593 13594
+ 445 1
+ 757 5
= 13596 13597
all 13598
spec 29 59 1226
spec 13599 1 13600
spec 13595 5 13601
refl 13572
law 13603
subst 13592 13571 13576 13602 13604
subst 13575 13577 13545 13591 13605
addS 60 5
law 13607
subst 13570 13572 13545 13606 13608
= 13565 12512
subst 13610 58 60 1226 11791
subst 13566 13567 13545 13609 13611
mulS 6 1
law 13613
subst 13564 11789 13545 13612 13614
intro 13615
gen 13616
mp 13548 13562 13617
gen 13618
mp 63 13543 13619
intro 13620
* 51 193
= 13622 193
imp 56 13623
all 13624
* 51 0
= 13626 0
ind 56
mul0 51
law 13629
mp 13627 13628 13630
* 51 6
= 13632 1
+ 55 51
+ 1042 51
= 13635 1
+ 55 0
s 13637
+ 1042 0
s 13639
= 13640 1
s 55
s 1042
= 13643 193
refl 13642
law 13645
subst 13644 55 1 1226 13646
= 13640 193
add0 55
law 13649
refl 13638
law 13651
subst 13648 13637 55 13650 13652
subst 13641 13642 193 13647 13653
addS 55 0
law 13655
subst 13636 13638 193 13654 13656
mulS 51 1
law 13658
subst 13633 13634 193 13657 13659
intro 13660
gen 13661
mp 13625 13631 13662
mp 57 13621 13663
intro 13664
= 7411 1
+ 13302 1
+ 13308 5
= 13668 1
= 13668 13
refl 13667
law 13671
subst 13670 13302 0 13313 13672
subst 13669 2 1 4279 13673
mulS 1 0
law 13675
subst 13666 13667 1 13674 13676
gen 13677
mp 54 13665 13678
intro 13679
* 0 193
= 13681 0
imp 49 13682
all 13683
= 1074 0
ind 49
mp 13685 13686 3036
* 0 6
= 13688 1
+ 48 0
+ 4282 0
= 13691 1
add0 48
law 13693
subst 13692 48 0 1226 13694
mulS 0 1
law 13696
subst 13689 13690 0 13695 13697
intro 13698
gen 13699
mp 13684 13687 13700
mp 50 13680 13701
intro 13702
= 113 25
imp 13704 3336
= 128 8
imp 13706 4358
all 13707
spec 40 17 1226
spec 13708 5 13709
spec 13705 1 13710
= 135 1
= 12566 1
spec 14 5 3181
subst 13713 13 8 13714 1226
subst 13712 42 8 13715 12602
mp 36 13711 13716
intro 13717
gen 13718
gen 13719
gen 13720
mp 47 13703 13721
intro 13722
+ 17 193
= 13724 12506
imp 13725 37
imp 38 13726
all 13727
= 3187 3031
imp 13729 104
ind 38
subst 13265 3031 1 3033 1226
subst 738 3187 1 13732 12525
intro 13733
mp 13730 13731 13734
= 12562 9
inj 25 8
law 13737
+ 112 6
= 13739 1
subst 13740 12506 9 13497 1226
= 1 13739
addS 17 1
law 13743
refl 13724
law 13745
subst 13742 13724 12562 13744 13746
subst 12564 13724 9 13741 13747
mp 13736 13738 13748
mp 36 1226 13749
intro 13750
intro 13751
gen 13752
mp 13728 13735 13753
gen 13754
gen 13755
mp 41 13723 13756
intro 13757
+ 112 18
= 13759 1
+ 2484 5
= 13761 1
+ 7369 1
+ 17 112
+ 13764 1
= 13765 8109
spec 7318 17 7319
spec 13766 1 13767
= 13761 13
spec 2550 5 2551
refl 19
law 13771
subst 13769 18 7369 13770 13772
subst 13762 13763 31 13768 13773
= 1 13761
+ 2484 1
= 13776 8108
spec 8133 5 8134
spec 13777 1 13778
subst 13775 19 20 13779 13772
subst 13760 19 31 13774 13780
gen 13781
gen 13782
gen 13783
mp 35 13758 13784
intro 13785
+ 17 13
+ 135 17
= 1 13788
spec 8133 1 8134
spec 7317 5 13790
refl 26
law 13792
subst 13789 26 13787 13791 13793
= 13759 113
refl 20
law 13796
subst 13795 8 13 7621 13797
subst 13760 13787 26 13794 13798
subst 13762 20 26 13799 13779
gen 13800
gen 13801
gen 13802
mp 30 13786 13803
intro 13804
+ 18 193
+ 17 12506
= 13806 13807
imp 21 13808
all 13809
+ 8 0
+ 5 3031
= 13811 13812
ind 21
+ 18 0
= 13815 1
= 18 25
= 1 3187
refl 3031
law 13819
subst 13818 3031 1 3033 13820
refl 8
law 13822
subst 13817 1 3031 13821 13823
add0 8
law 13825
subst 13816 8 13812 13824 13826
mp 13813 13814 13827
+ 2484 6
= 13829 1
s 19
s 13761
= 13832 1
s 20
s 13759
= 13835 1
+ 17 9
+ 112 13450
= 13838 113
= 1 12520
subst 13840 12506 9 13497 12536
refl 13837
law 13842
subst 13839 9 12506 13841 13843
= 1 13838
addS 17 8
law 13846
subst 13845 13837 13834 13847 13843
subst 13836 13837 13807 13844 13848
= 13832 193
refl 13831
law 13851
subst 13850 19 20 1226 13852
subst 13833 13834 13807 13849 13853
addS 18 1
law 13855
subst 13830 13831 13807 13854 13856
intro 13857
gen 13858
mp 13810 13828 13859
gen 13860
gen 13861
mp 24 13805 13862
intro 13863
= 12506 9981
imp 14 13865
all 13866
= 3031 2
ind 14
+ 0 5
= 1 13870
refl 2
law 13872
subst 13871 2 1 4279 13873
subst 13263 1 2 13874 3033
mp 13868 13869 13875
= 13450 1
s 13
= 1 9984
spec 11 1 1226
spec 10 5 13880
subst 13879 9981 13878 13881 10031
= 13450 193
refl 9
law 13884
subst 13883 8 13 1226 13885
subst 13877 13878 9981 13882 13886
subst 12521 9 9981 13887 13497
intro 13888
gen 13889
mp 13867 13876 13890
gen 13891
mp 16 13864 13892
intro 13893
+ 6 193
s 12506
= 13895 13896
imp 10 13897
all 13898
+ 193 0
= 13900 3186
ind 10
+ 6 0
= 13903 1
subst 12461 1 3031 13821 3201
add0 193
law 13906
subst 13904 193 3186 13905 13907
mp 13901 13902 13908
+ 168 6
= 13910 1
s 7
s 9987
= 13913 1
s 9
s 13450
= 13916 193
refl 13915
law 13918
subst 13917 9 12506 13841 13919
= 13913 193
refl 13912
law 13922
subst 13921 7 9 1226 13923
subst 13914 13915 13896 13920 13924
addS 6 1
law 13926
subst 13911 13912 13896 13925 13927
intro 13928
gen 13929
mp 13899 13909 13930
gen 13931
mp 12 13894 13932
intro 13933
+ 0 193
= 13935 193
imp 3 13936
all 13937
+ 0 0
= 13939 0
ind 3
add0 0
law 13942
mp 13940 13941 13943
+ 0 6
= 13945 1
s 2
s 13870
= 13948 193
refl 13947
law 13950
subst 13949 2 1 1226 13951
addS 0 1
law 13953
subst 13946 13947 193 13952 13954
intro 13955
gen 13956
mp 13938 13944 13957
mp 4 13934 13958"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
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
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((n5 = 0) → (n10 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((((n5 * n10) + n13) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((n5 = 0) → (n11 = n12)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n11) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = n7)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))) → False)) → False) → False)) → False))))) → (n3 = n2)))))))) → ((((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((((n3 = 0) → (n7 = n8)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n3) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((∀ n9 : Nat, ((((n3 * n9) + n7) = n8) → False)) → False) → False)) → False)) → False)) → False) → False)) → False))))) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n5) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n7) → False)) → False)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (∃ n12 : Nat, ((((n5 = 0) → (n10 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) ∧ (((n5 * n10) + n13) = n12))))) ∧ ((((n5 = 0) → (n11 = n12)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n11) = n12))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12))))))))))))))) → (n6 = n7)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))))))))) → (n3 = n2)))))))) ∧ ((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (∃ n8 : Nat, (((n3 = 0) → (n7 = n8)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n3)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) ∧ (∃ n9 : Nat, (((n3 * n9) + n7) = n8)))))))))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n5)) ∧ (((∃ n12 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5)))))))))))))) → (∃ n8 : Nat, (((Nat.succ n6) + n8) = n7)))))))))))))))))))) :=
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
