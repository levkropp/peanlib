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
* 83 40
s 84
= 3 85
imp 86 10
all 87
imp 88 10
v n9
* 2 85
+ 91 0
= 90 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 89 97
imp 98 10
s 83
+ 100 2
* 83 26
s 102
= 101 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 83
= 33 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
v n5
s 117
* 118 40
s 119
= 25 120
imp 121 10
all 122
imp 123 10
* 2 120
+ 125 14
= 90 126
imp 127 10
all 128
imp 129 10
imp 130 10
imp 124 131
imp 132 10
* 118 26
s 134
= 32 135
imp 136 10
all 137
imp 138 10
* 2 135
+ 140 6
= 33 141
imp 142 10
all 143
imp 144 10
imp 145 10
imp 139 146
imp 147 10
= 3 40
imp 149 10
all 150
imp 151 10
v n11
* 1 153
s 154
= 25 155
imp 156 10
all 157
imp 158 10
v n12
* 2 155
+ 161 14
= 160 162
imp 163 10
all 164
imp 165 10
imp 166 10
imp 159 167
imp 168 10
* 1 90
s 170
= 32 171
imp 172 10
all 173
imp 174 10
v n10
* 2 171
+ 177 6
= 176 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 175 183
imp 184 10
* 40 0
* 6 33
+ 186 187
s 188
+ 189 2
s 5
* 191 160
s 192
= 190 193
imp 194 10
all 195
imp 196 10
v n13
* 2 193
+ 199 188
= 198 200
imp 201 10
all 202
imp 203 10
imp 204 10
imp 197 205
imp 206 10
* 14 40
+ 208 6
s 209
+ 210 2
* 191 176
s 212
= 211 213
imp 214 10
all 215
imp 216 10
* 2 213
+ 218 209
= 153 219
imp 220 10
all 221
imp 222 10
imp 223 10
imp 217 224
imp 225 10
imp 226 10
imp 207 227
imp 228 10
imp 229 10
all 230
imp 231 10
imp 185 232
imp 169 233
imp 152 234
all 235
all 236
all 237
* 2 14
= 6 239
imp 238 240
imp 148 241
imp 133 242
imp 116 243
imp 99 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
all 253
+ 83 2
= 255 4
imp 256 10
all 257
imp 258 10
= 0 82
= 6 82
imp 260 261
= 32 117
imp 263 10
all 264
imp 265 10
* 4 14
+ 267 2
* 4 0
= 268 269
imp 270 10
imp 266 271
imp 272 10
imp 273 10
all 274
imp 275 10
imp 259 276
imp 277 10
imp 262 278
imp 279 10
* 0 14
= 2 281
imp 260 282
= 32 4
imp 284 10
all 285
imp 286 10
* 4 2
+ 288 6
= 289 269
imp 290 10
all 291
imp 292 10
imp 293 10
imp 287 294
imp 295 10
imp 259 296
imp 297 10
imp 283 298
imp 299 10
= 6 14
= 2 82
imp 302 10
imp 301 303
imp 304 10
imp 300 305
imp 280 306
imp 259 307
all 308
all 309
all 310
all 311
imp 312 10
imp 254 313
imp 314 10
imp 315 10
imp 81 316
imp 317 10"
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
* 51 690
s 717
= 665 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 112
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
s 51
+ 733 1
* 51 512
s 735
= 734 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 51
= 519 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
* 563 690
s 750
= 169 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 17
= 723 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
* 563 512
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 519 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
= 665 690
imp 780 89
all 781
imp 782 89
v n11
* 283 784
s 785
= 169 786
imp 787 89
all 788
imp 789 89
v n12
* 1 786
+ 792 17
= 791 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 790 798
imp 799 89
* 283 723
s 801
= 7 802
imp 803 89
all 804
imp 805 89
v n10
* 1 802
+ 808 5
= 807 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 806 814
imp 815 89
* 690 112
* 5 519
+ 817 818
s 819
+ 820 1
s 561
* 822 791
s 823
= 821 824
imp 825 89
all 826
imp 827 89
v n13
* 1 824
+ 830 819
= 829 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 828 836
imp 837 89
* 17 690
+ 839 5
s 840
+ 841 1
* 822 807
s 843
= 842 844
imp 845 89
all 846
imp 847 89
* 1 844
+ 849 840
= 784 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 848 855
imp 856 89
imp 857 89
imp 838 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 816 863
imp 800 864
imp 783 865
all 866
all 867
all 868
* 1 17
= 5 870
imp 869 871
imp 779 872
imp 764 873
imp 749 874
imp 732 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
all 883
all 884
= 665 364
imp 886 89
all 887
imp 888 89
* 127 112
+ 890 17
= 891 364
imp 892 89
imp 889 893
imp 894 89
= 7 364
imp 896 89
all 897
imp 898 89
* 127 5
+ 900 1
= 901 364
imp 902 89
imp 899 903
imp 904 89
= 112 5
= 17 1
imp 907 89
imp 906 908
imp 909 89
imp 905 910
imp 895 911
all 912
all 913
all 914
all 915
all 916
all 917
= 17 0
= 5 0
imp 919 920
= 7 127
imp 922 89
all 923
imp 924 89
+ 348 1
= 926 127
imp 927 89
imp 925 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 493 933
imp 934 89
imp 921 935
imp 936 89
imp 919 191
+ 148 1
= 939 127
imp 940 89
imp 925 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 493 946
imp 947 89
imp 938 948
imp 949 89
imp 950 104
imp 937 951
all 952
all 953
all 954
all 955
+ 69 1
= 957 112
imp 958 89
imp 423 959
imp 960 89
imp 961 937
all 962
all 963
all 964
all 965
= 5 112
imp 919 967
= 169 112
imp 969 89
all 970
imp 971 89
+ 238 17
= 973 127
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 493 980
imp 981 89
imp 968 982
imp 983 89
= 1 112
imp 919 985
+ 238 5
= 987 127
imp 988 89
all 989
imp 990 89
imp 991 89
imp 423 992
imp 993 89
imp 493 994
imp 995 89
imp 986 996
imp 997 89
imp 998 104
imp 984 999
all 1000
all 1001
all 1002
all 1003
imp 961 998
all 1005
all 1006
all 1007
all 1008
= 112 0
imp 1010 920
= 147 890
imp 1012 89
imp 899 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 359 1018
imp 1019 89
imp 1011 1020
imp 1021 89
= 1 348
imp 1010 1023
* 127 1
+ 1025 5
= 1026 890
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 925 1031
imp 1032 89
imp 359 1033
imp 1034 89
imp 1024 1035
imp 1036 89
= 5 17
imp 1038 192
imp 1039 89
imp 1037 1040
imp 1022 1041
imp 359 1042
all 1043
all 1044
all 1045
all 1046
imp 1047 89
imp 885 1048
imp 1049 89
hyp
mp 716 1051 1051
mp 885 1051 1051
mp 1047 1053 1051
intro 1054
mp 1050 1052 1055
intro 1056
intro 1057
imp 1010 919
+ 890 1
= 1060 890
imp 1061 89
imp 899 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 359 1067
imp 1068 89
imp 1059 1069
imp 1070 89
= 127 0
imp 1072 919
= 216 364
imp 1074 89
all 1075
imp 1076 89
= 7 512
imp 1078 89
all 1079
imp 1080 89
* 364 112
+ 1082 1
* 364 127
= 1083 1084
imp 1085 89
imp 1081 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1077 1091
imp 1092 89
imp 1073 1093
imp 1094 89
imp 1072 191
* 364 5
+ 1097 1
= 1098 1084
imp 1099 89
imp 1081 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1077 1105
imp 1106 89
imp 1096 1107
imp 1108 89
imp 1109 907
imp 1095 1110
= 364 0
imp 1112 920
= 216 512
imp 1114 89
all 1115
imp 1116 89
= 7 519
imp 1118 89
all 1119
imp 1120 89
* 512 17
+ 1122 1
* 512 364
= 1123 1124
imp 1125 89
imp 1121 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1117 1131
imp 1132 89
imp 1113 1133
imp 1134 89
imp 1112 191
* 512 5
+ 1137 1
= 1138 1124
imp 1139 89
imp 1121 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1117 1145
imp 1146 89
imp 1136 1147
imp 1148 89
imp 1149 104
imp 1135 1150
all 1151
* 519 512
= 926 1153
imp 1154 89
imp 925 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 493 1160
imp 1161 89
imp 921 1162
imp 1163 89
= 939 1153
imp 1165 89
imp 925 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 493 1171
imp 1172 89
imp 938 1173
imp 1174 89
imp 1175 104
imp 1164 1176
all 1177
all 1178
spec 955 348 1051
spec 1179 112 1180
spec 1152 5 1181
spec 1111 17 1182
mp 1022 1183 1051
+ 348 0
= 1185 348
imp 1186 89
imp 359 1187
imp 1188 89
imp 1072 1010
+ 1084 1
= 1191 1084
imp 1192 89
imp 1081 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1077 1198
imp 1199 89
imp 1190 1200
imp 1201 89
imp 1064 1202
imp 1102 1135
all 1204
= 957 1124
imp 1206 89
imp 423 1207
imp 1208 89
imp 1209 1164
all 1210
all 1211
spec 965 348 1051
spec 1212 112 1213
spec 1205 17 1214
spec 1203 0 1215
mp 359 1051 1051
+ 890 0
= 1218 1
* 17 112
= 1 890
* 1 127
= 1025 1222
spec 66 112 1051
spec 1223 17 1224
refl 348
law 1226
subst 1221 348 1220 1225 1227
+ 1220 0
add0 1220
law 1230
+ 1 0
= 1218 1232
refl 1185
law 1234
subst 1233 348 1220 1225 1235
subst 1219 1229 1220 1231 1236
subst 1219 1220 348 1228 1237
mp 1186 1217 1238
intro 1239
mp 1189 1216 1240
mp 1071 1184 1241
mp 1038 1051 1242
= 0 348
imp 1010 1244
+ 1025 0
= 1246 890
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 359 1251
imp 1252 89
imp 359 1253
imp 1254 89
imp 1245 1255
imp 1256 89
= 5 890
imp 1072 1258
* 364 1
+ 1260 17
= 1261 1084
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 511 1266
imp 1267 89
imp 1077 1268
imp 1269 89
imp 1259 1270
imp 1271 89
imp 1072 1221
+ 1260 5
= 1274 1084
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 899 1279
imp 1280 89
imp 1077 1281
imp 1282 89
imp 1273 1283
imp 1284 89
imp 1285 104
imp 1272 1286
= 5 1084
imp 1112 1288
* 512 1
+ 1290 17
= 1291 1124
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 683 1296
imp 1297 89
imp 1117 1298
imp 1299 89
imp 1289 1300
imp 1301 89
= 1 1084
imp 1112 1303
+ 1290 5
= 1305 1124
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1081 1310
imp 1311 89
imp 1117 1312
imp 1313 89
imp 1304 1314
imp 1315 89
imp 1316 104
imp 1302 1317
all 1318
= 5 1124
imp 919 1320
= 973 1153
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 972 1326
imp 1327 89
imp 493 1328
imp 1329 89
imp 1321 1330
imp 1331 89
= 1 1124
imp 919 1333
= 987 1153
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 423 1339
imp 1340 89
imp 493 1341
imp 1342 89
imp 1334 1343
imp 1344 89
imp 1345 104
imp 1332 1346
all 1347
all 1348
spec 1003 348 1051
spec 1349 112 1350
spec 1319 1 1351
spec 1287 0 1352
mp 1037 1353 1051
imp 1064 1285
imp 1102 1316
all 1356
imp 1209 1345
all 1358
all 1359
spec 1008 348 1051
spec 1360 112 1361
spec 1357 17 1362
spec 1355 0 1363
mp 1189 1364 1240
mp 1257 1354 1365
mp 191 1243 1366
intro 1367
intro 1368
intro 1369
intro 1370
gen 1371
gen 1372
gen 1373
gen 1374
mp 1047 1058 1375
intro 1376
= 0 17
= 0 1
imp 1379 89
imp 229 1380
spec 189 0 1051
spec 1381 17 1382
= 216 168
imp 1384 89
all 1385
imp 1386 89
imp 186 229
imp 1387 1388
imp 108 229
imp 225 1390
all 1391
spec 125 51 1051
spec 1392 193 1393
spec 1389 17 1394
imp 97 220
spec 175 0 1051
spec 1396 1 1397
spec 97 1 1051
mp 97 1398 1399
mp 220 1395 1400
mp 423 1051 1051
intro 1402
intro 1403
mp 960 1051 1404
intro 1405
dne 1406
mp 423 1401 1407
mp 493 1383 1408
refl 17
law 1410
subst 985 17 0 1051 1411
mp 1378 1409 1412
intro 1413
dne 1414
intro 1415
mp 986 1051 1416
mp 423 1051 1407
spec 989 5 1051
mp 958 1051 1051
intro 1420
intro 1421
mp 960 1051 1422
intro 1423
dne 1424
mp 958 1419 1425
intro 1426
mp 991 1418 1427
intro 1428
intro 1429
mp 995 1417 1430
intro 1431
intro 1432
gen 1433
gen 1434
gen 1435
gen 1436
mp 1009 1377 1437
intro 1438
imp 919 89
= 665 127
imp 1441 89
all 1442
imp 1443 89
imp 1444 975
imp 1445 89
= 169 127
imp 1447 89
all 1448
imp 1449 89
+ 1025 17
= 1451 364
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1450 1456
imp 1457 89
= 112 17
imp 889 1453
imp 1460 89
imp 1459 89
imp 104 1462
= 562 364
imp 1464 89
all 1465
imp 1466 89
+ 900 112
= 1468 364
imp 1469 89
imp 1467 1470
imp 1471 89
+ 563 1
= 1473 512
imp 1474 89
all 1475
imp 1476 89
* 364 17
+ 1478 127
= 1479 512
imp 1480 89
imp 1477 1481
imp 1482 89
= 1098 512
imp 1484 89
imp 1081 1485
imp 1486 89
= 127 1
imp 1488 89
imp 37 1489
imp 1490 89
imp 1487 1491
imp 1483 1492
s 512
+ 1494 1
= 1495 519
imp 1496 89
all 1497
imp 1498 89
* 512 112
+ 1500 364
= 1501 519
imp 1502 89
imp 1499 1503
imp 1504 89
= 1138 519
imp 1506 89
imp 1121 1507
imp 1508 89
= 364 1
imp 1510 89
imp 906 1511
imp 1512 89
imp 1509 1513
imp 1505 1514
all 1515
* 519 127
+ 1517 17
= 1518 690
imp 1519 89
imp 783 1520
imp 1521 89
= 7 690
imp 1523 89
all 1524
imp 1525 89
* 519 5
+ 1527 1
= 1528 690
imp 1529 89
imp 1526 1530
imp 1531 89
= 127 5
imp 1533 908
imp 1534 89
imp 1532 1535
imp 1522 1536
all 1537
all 1538
= 665 723
imp 1540 89
all 1541
imp 1542 89
+ 817 17
= 1544 723
imp 1545 89
imp 1543 1546
imp 1547 89
= 7 723
imp 1549 89
all 1550
imp 1551 89
* 690 5
+ 1553 1
= 1554 723
imp 1555 89
imp 1552 1556
imp 1557 89
imp 1558 910
imp 1548 1559
all 1560
all 1561
all 1562
= 891 807
imp 1564 89
imp 889 1565
imp 1566 89
= 901 807
imp 1568 89
imp 899 1569
imp 1570 89
imp 1571 910
imp 1567 1572
all 1573
all 1574
all 1575
all 1576
spec 917 364 1051
spec 1577 127 1578
spec 1563 5 1579
spec 1539 112 1580
spec 1516 1 1581
spec 1493 17 1582
mp 1472 1583 1051
mp 1461 1584 1051
mp 1459 1051 1051
intro 1586
intro 1587
mp 1463 1585 1588
intro 1589
dne 1590
intro 1591
mp 889 1051 1051
mp 1452 1593 1051
intro 1594
mp 1461 1592 1595
mp 1459 1051 1596
intro 1597
gen 1598
mp 1454 1051 1599
intro 1600
dne 1601
intro 1602
mp 1455 1051 1051
intro 1604
intro 1605
mp 1457 1051 1606
intro 1607
dne 1608
mp 1455 1603 1609
intro 1610
mp 1450 1051 1051
intro 1612
intro 1613
mp 1457 1051 1614
intro 1615
dne 1616
mp 1450 1611 1617
intro 1618
= 5 127
imp 1010 1620
imp 359 1458
imp 1622 89
imp 1621 1623
mp 1622 1051 1051
intro 1625
intro 1626
mp 1624 1051 1627
intro 1628
dne 1629
= 0 112
imp 1631 89
= 2 127
imp 1633 89
all 1634
imp 1635 89
imp 1380 229
imp 97 1637
spec 210 0 1051
spec 1638 112 1639
spec 97 112 1051
mp 1636 1640 1641
refl 0
law 1643
subst 191 0 112 1051 1644
mp 1010 1051 1645
intro 1646
mp 1632 1642 1647
mp 359 1630 1648
mp 1458 1619 1649
intro 1650
mp 1444 1051 1051
mp 974 1652 1051
intro 1653
mp 1446 1651 1654
mp 37 1051 1655
intro 1656
gen 1657
mp 976 1051 1658
intro 1659
dne 1660
intro 1661
mp 977 1051 1051
intro 1663
intro 1664
mp 979 1051 1665
intro 1666
dne 1667
mp 977 1662 1668
intro 1669
mp 972 1051 1051
intro 1671
intro 1672
mp 979 1051 1673
intro 1674
dne 1675
mp 972 1670 1676
intro 1677
mp 981 1051 1051
intro 1679
intro 1680
mp 983 1051 1681
intro 1682
dne 1683
imp 1378 89
= 2 112
imp 1686 89
all 1687
imp 1688 89
spec 1638 17 1639
spec 97 17 1051
mp 1689 1690 1691
subst 191 0 17 1051 1644
mp 919 1051 1693
intro 1694
mp 1685 1692 1695
mp 493 1684 1696
mp 980 1678 1697
mp 104 1051 1698
intro 1699
= 1 5
mp 986 1051 1051
intro 1702
intro 1703
mp 997 1051 1704
intro 1705
dne 1706
mp 919 1707 1051
refl 1
law 1709
subst 1701 1 112 1708 1710
mp 968 1051 1051
intro 1712
intro 1713
mp 983 1051 1714
intro 1715
dne 1716
mp 919 1717 1051
subst 907 112 1 1711 1718
mp 104 1051 1719
intro 1720
mp 1440 1700 1721
intro 1722
dne 1723
intro 1724
intro 1725
gen 1726
gen 1727
gen 1728
gen 1729
mp 1004 1439 1730
intro 1731
mp 921 1051 1416
spec 931 1 1051
mp 961 1734 1051
intro 1735
intro 1736
mp 934 1733 1737
intro 1738
intro 1739
gen 1740
gen 1741
gen 1742
gen 1743
mp 966 1732 1744
intro 1745
mp 934 1051 1051
intro 1747
intro 1748
mp 936 1051 1749
intro 1750
dne 1751
mp 493 1752 1696
= 147 364
imp 1754 89
imp 899 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 359 1760
imp 1761 89
imp 1011 1762
mp 1761 1051 1051
intro 1764
intro 1765
mp 1763 1051 1766
intro 1767
dne 1768
mp 359 1769 1648
imp 1459 187
+ 890 5
= 1772 364
imp 1773 89
imp 511 1774
imp 1775 89
= 665 512
imp 1777 89
all 1778
imp 1779 89
+ 1084 17
= 1781 512
imp 1782 89
imp 1780 1783
imp 1784 89
= 1083 512
imp 1786 89
imp 1081 1787
imp 1788 89
= 127 112
imp 1790 908
imp 1791 89
imp 1789 1792
imp 1785 1793
= 562 519
imp 1795 89
all 1796
imp 1797 89
+ 1124 112
= 1799 519
imp 1800 89
imp 1798 1801
imp 1802 89
= 364 5
= 112 1
imp 1805 89
imp 1804 1806
imp 1807 89
imp 1509 1808
imp 1803 1809
all 1810
+ 1153 17
= 1812 690
imp 1813 89
imp 783 1814
imp 1815 89
= 512 5
imp 1817 908
imp 1818 89
imp 1532 1819
imp 1816 1820
all 1821
all 1822
spec 1563 112 1579
spec 1823 5 1824
spec 1811 17 1825
spec 1794 1 1826
mp 1776 1827 1051
mp 1757 1828 1051
mp 1771 1829 1588
intro 1830
dne 1831
intro 1832
mp 1754 1051 1051
intro 1834
intro 1835
mp 1756 1051 1836
intro 1837
dne 1838
mp 1754 1833 1839
intro 1840
mp 899 1051 1051
intro 1842
intro 1843
mp 1756 1051 1844
intro 1845
dne 1846
mp 899 1841 1847
intro 1848
mp 1757 1849 1051
mp 1459 1051 1850
intro 1851
gen 1852
mp 1759 1770 1853
intro 1854
dne 1855
intro 1856
mp 927 1051 1051
intro 1858
intro 1859
mp 929 1051 1860
intro 1861
dne 1862
mp 927 1857 1863
intro 1864
mp 925 1051 1051
intro 1866
intro 1867
mp 929 1051 1868
intro 1869
dne 1870
mp 925 1865 1871
intro 1872
mp 930 1873 1051
mp 37 1051 1874
intro 1875
gen 1876
mp 932 1753 1877
intro 1878
dne 1879
mp 104 1051 1880
intro 1881
mp 938 1051 1051
intro 1883
intro 1884
mp 949 1051 1885
intro 1886
dne 1887
mp 919 1888 1051
subst 1701 1 0 1889 1710
mp 921 1051 1051
intro 1891
intro 1892
mp 936 1051 1893
intro 1894
dne 1895
mp 919 1896 1051
subst 907 0 1 1890 1897
mp 104 1051 1898
intro 1899
mp 1440 1882 1900
intro 1901
dne 1902
intro 1903
intro 1904
gen 1905
gen 1906
gen 1907
gen 1908
mp 956 1746 1909
intro 1910
= 364 193
imp 1912 89
all 1913
spec 337 127 1051
= 216 283
imp 1916 89
all 1917
imp 1918 89
= 216 561
imp 1920 89
all 1921
imp 1922 89
= 562 5
imp 1924 89
all 1925
imp 1926 89
imp 1927 229
imp 1923 1928
spec 1392 168 1393
spec 1929 127 1930
spec 1396 17 1397
mp 1689 1932 1691
mp 1919 1931 1933
intro 1593
intro 1935
mp 894 1051 1936
intro 1937
dne 1938
mp 889 1934 1939
mp 1077 1915 1940
= 127 17
imp 906 89
imp 1942 1943
imp 1944 89
= 562 6
imp 1946 89
all 1947
imp 1948 89
* 193 127
+ 1950 112
= 1951 512
imp 1952 89
imp 1949 1953
imp 1954 89
* 193 17
+ 1956 5
= 1957 512
imp 1958 89
imp 173 1959
imp 1960 89
= 113 364
imp 1962 89
all 1963
imp 1964 89
+ 364 1
= 1966 112
imp 1967 89
all 1968
imp 1969 89
+ 512 1
= 1971 5
imp 1972 89
all 1973
imp 1974 89
= 8 512
imp 1976 89
all 1977
imp 1978 89
imp 1979 1510
imp 1975 1980
spec 214 127 1051
spec 1981 17 1982
= 665 168
imp 1984 89
all 1985
imp 1986 89
* 6 112
+ 1988 17
= 1989 519
+ 58 127
= 1991 519
imp 1992 363
imp 1990 1993
imp 1987 1994
= 562 283
imp 1996 89
all 1997
imp 1998 89
* 168 5
+ 2000 112
= 2001 690
* 168 1
+ 2003 364
= 2004 690
imp 2005 204
imp 2002 2006
imp 1999 2007
all 2008
= 1473 561
imp 2010 89
all 2011
imp 2012 89
* 283 5
+ 2014 127
= 2015 723
= 587 723
imp 2017 204
imp 2016 2018
imp 2013 2019
all 2020
all 2021
= 569 807
= 572 807
imp 2024 204
imp 2023 2025
imp 567 2026
all 2027
all 2028
all 2029
= 569 784
= 572 784
imp 2032 204
imp 2031 2033
imp 567 2034
all 2035
all 2036
all 2037
all 2038
spec 581 512 1051
spec 2039 1 2040
spec 2030 5 2041
spec 2022 112 2042
spec 2009 17 2043
spec 1995 127 2044
mp 173 2045 1051
mp 1958 2046 1051
mp 1952 2047 1051
mp 1970 1983 2048
= 1473 168
imp 2050 89
all 2051
imp 2052 89
* 6 364
+ 2054 127
= 2055 519
+ 58 17
= 2057 519
imp 2058 1979
imp 2056 2059
imp 2053 2060
= 1495 283
imp 2062 89
all 2063
imp 2064 89
+ 2000 364
= 2066 690
+ 2003 112
= 2068 690
imp 2069 204
imp 2067 2070
imp 2065 2071
all 2072
s 519
+ 2074 1
= 2075 561
imp 2076 89
all 2077
imp 2078 89
+ 2014 512
= 2080 723
imp 2081 2018
imp 2079 2082
all 2083
all 2084
spec 2030 112 2041
spec 2085 5 2086
spec 2073 127 2087
spec 2061 17 2088
mp 1949 2089 1051
mp 1952 2090 1051
mp 1958 2091 1051
mp 1965 2049 2092
mp 1942 1051 2093
+ 1950 5
= 1951 2095
+ 1 127
= 2097 42
imp 2098 1942
+ 1 364
= 2100 13
imp 2101 1804
all 2102
spec 46 112 1051
spec 2103 5 2104
spec 2099 1950 2105
= 2055 1
= 519 1
= 1989 2057
= 1 364
refl 127
law 2111
subst 2110 127 17 2093 2112
refl 1957
law 2114
subst 2109 17 127 2113 2115
= 1 1989
subst 2117 1957 512 1051 2115
subst 2108 1957 2095 2116 2118
subst 2107 512 2095 2119 1051
mp 2096 2106 2120
mp 906 2094 2121
intro 2122
intro 2123
mp 1958 1051 1051
intro 2125
intro 2126
mp 1960 1051 2127
intro 2128
dne 2129
mp 1958 2124 2130
intro 2131
mp 173 1051 1051
intro 2133
intro 2134
mp 1960 1051 2135
intro 2136
dne 2137
mp 173 2132 2138
intro 2139
= 665 5
imp 2141 89
all 2142
imp 2143 89
* 1 112
+ 2145 17
= 2146 519
imp 2147 89
imp 2144 2148
imp 2149 89
subst 2150 364 193 1051 1051
mp 1961 2140 2151
intro 2152
mp 1952 1051 1051
intro 2154
intro 2155
mp 1954 1051 2156
intro 2157
dne 2158
mp 1952 2153 2159
intro 2160
mp 1949 1051 1051
intro 2162
intro 2163
mp 1954 1051 2164
intro 2165
dne 2166
mp 1949 2161 2167
intro 2168
= 1473 5
imp 2170 89
all 2171
imp 2172 89
* 1 364
+ 2174 127
= 2175 519
imp 2176 89
imp 2173 2177
imp 2178 89
subst 2179 364 193 1051 1051
mp 1955 2169 2180
mp 1945 1051 2181
intro 2182
gen 2183
mp 1914 1941 2184
intro 2185
dne 2186
intro 2187
intro 2188
gen 2189
gen 2190
gen 2191
gen 2192
gen 2193
gen 2194
mp 918 1911 2195
intro 2196
= 5 2174
imp 816 2198
imp 800 2199
all 2200
all 2201
imp 1979 2202
all 2203
* 1494 723
s 2205
= 665 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 112
= 807 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
* 1494 519
s 2220
= 7 2221
imp 2222 89
all 2223
imp 2224 89
* 1 2221
+ 2226 5
= 690 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
= 17 2145
imp 2234 2235
imp 2219 2236
* 2074 807
s 2238
= 169 2239
imp 2240 89
all 2241
imp 2242 89
* 1 2239
+ 2244 17
= 784 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2243 2250
imp 2251 89
* 2074 690
s 2253
= 7 2254
imp 2255 89
all 2256
imp 2257 89
* 1 2254
+ 2259 5
= 723 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2258 2265
imp 2266 89
= 5 1222
imp 2267 2268
imp 2252 2269
all 2270
= 1966 364
imp 2272 89
all 2273
imp 2274 89
spec 2203 127 1051
spec 92 127 1051
mp 2275 2276 2277
spec 2271 5 2278
spec 2237 1 2279
mp 764 2280 1051
mp 779 2281 1051
intro 2282
s 283
* 2284 784
s 2285
= 169 2286
imp 2287 89
all 2288
imp 2289 89
* 1 2286
+ 2291 17
= 791 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2290 2297
imp 2298 89
* 2284 723
s 2300
= 7 2301
imp 2302 89
all 2303
imp 2304 89
* 1 2301
+ 2306 5
= 807 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2305 2312
imp 2313 89
imp 2314 2198
imp 2299 2315
all 2316
all 2317
imp 1081 2318
imp 2203 2319
all 2320
= 2 364
imp 2322 89
all 2323
imp 2324 89
* 51 807
s 2326
= 169 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 17
= 784 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
= 7 718
imp 2341 89
all 2342
imp 2343 89
+ 724 5
= 723 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2344 2350
imp 2351 89
imp 2352 2268
imp 2340 2353
all 2354
all 2355
imp 2325 2356
ind 2203
= 17 2174
= 734 718
imp 2360 89
all 2361
imp 2362 89
+ 724 51
= 723 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
* 51 723
s 2372
= 734 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 51
= 807 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
= 7 2373
imp 2387 89
all 2388
imp 2389 89
+ 2378 5
= 807 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2390 2396
imp 2397 89
= 51 1
imp 2398 2399
imp 2386 2400
= 7 2327
imp 2402 89
all 2403
imp 2404 89
+ 2332 5
= 784 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2405 2411
imp 2412 89
imp 2413 104
imp 2340 2414
all 2415
= 7 786
imp 2417 89
all 2418
imp 2419 89
+ 792 5
= 791 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2420 2426
imp 2427 89
imp 2428 104
imp 800 2429
all 2430
all 2431
= 829 462
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 460 2437
imp 2438 89
= 829 617
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 616 2444
imp 2445 89
imp 2446 104
imp 2439 2447
all 2448
all 2449
all 2450
spec 630 690 1051
spec 2451 519 2452
spec 2432 0 2453
spec 2416 51 2454
spec 2401 1 2455
mp 2371 2456 1051
mp 2352 2457 1051
* 51 364
= 1 2459
= 1473 2327
imp 2461 89
all 2462
imp 2463 89
+ 2332 364
= 784 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2464 2470
imp 2471 89
* 51 784
s 2473
= 1495 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 512
= 791 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
= 7 2474
imp 2488 89
all 2489
imp 2490 89
+ 2479 5
= 791 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2491 2497
imp 2498 89
imp 2499 1510
imp 2487 2500
* 51 791
s 2502
= 169 2503
imp 2504 89
all 2505
imp 2506 89
* 1 2503
+ 2508 17
= 829 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
= 7 2503
imp 2517 89
all 2518
imp 2519 89
+ 2508 5
= 829 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2520 2526
imp 2527 89
imp 2528 104
imp 2516 2529
all 2530
* 283 829
s 2532
= 169 2533
imp 2534 89
all 2535
imp 2536 89
v n14
* 1 2533
+ 2539 17
= 2538 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2537 2545
imp 2546 89
= 7 2533
imp 2548 89
all 2549
imp 2550 89
+ 2539 5
= 2538 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2551 2557
imp 2558 89
imp 2559 104
imp 2547 2560
all 2561
all 2562
v n15
= 2564 462
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 460 2569
imp 2570 89
= 2564 617
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 616 2576
imp 2577 89
imp 2578 104
imp 2571 2579
all 2580
all 2581
all 2582
spec 630 807 1051
spec 2583 723 2584
spec 2563 0 2585
spec 2531 127 2586
spec 2501 5 2587
mp 2472 2588 1051
mp 2340 2589 1051
* 51 127
spec 56 127 1051
refl 2591
law 2593
subst 2460 2591 127 2592 2594
subst 2460 127 5 2590 2595
subst 2359 51 1 2458 2596
intro 2597
intro 2598
gen 2599
gen 2600
intro 2601
mp 2357 2358 2602
* 561 791
s 2604
= 7 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 5
= 829 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
imp 2618 89
all 2619
* 168 829
s 2621
= 7 2622
imp 2623 89
all 2624
imp 2625 89
* 1 2622
+ 2627 5
= 2538 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
= 2564 318
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 307 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
all 2648
spec 335 784 1051
spec 2649 807 2650
spec 2638 17 2651
* 5 512
= 17 2653
* 563 784
s 2655
= 7 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 5
= 791 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
all 2670
* 168 791
s 2672
= 7 2673
imp 2674 89
all 2675
imp 2676 89
* 1 2673
+ 2678 5
= 829 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2677 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
= 2538 318
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 307 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
all 2699
spec 335 807 1051
spec 2700 723 2701
spec 2689 112 2702
* 17 519
= 112 2704
* 807 112
* 5 723
+ 2706 2707
s 2708
+ 2709 1
s 1494
* 2711 2538
s 2712
= 2710 2713
imp 2714 89
all 2715
imp 2716 89
* 1 2713
+ 2718 2708
= 2564 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2717 2724
imp 2725 89
* 17 807
+ 2727 5
s 2728
+ 2729 1
* 2711 791
s 2731
= 2730 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 2728
= 829 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
imp 2745 89
imp 2726 2746
imp 2747 89
imp 2748 89
all 2749
* 563 829
s 2751
= 169 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 17
= 2538 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
= 1473 807
imp 2766 89
all 2767
imp 2768 89
= 1495 784
imp 2770 89
all 2771
imp 2772 89
* 1494 2538
s 2774
= 665 2775
imp 2776 89
all 2777
imp 2778 89
* 1 2775
+ 2780 112
= 2564 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2779 2786
imp 2787 89
* 1494 791
s 2789
= 7 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 5
= 829 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
* 784 127
* 5 807
+ 2804 2805
s 2806
+ 2807 1
s 2074
* 2809 2564
s 2810
= 2808 2811
imp 2812 89
all 2813
imp 2814 89
v n16
* 1 2811
+ 2817 2806
= 2816 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2815 2823
imp 2824 89
* 17 784
+ 2826 5
s 2827
+ 2828 1
* 2809 829
s 2830
= 2829 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 2827
= 2538 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
imp 2844 89
imp 2825 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2803 2850
imp 2788 2851
imp 2773 2852
= 2075 791
imp 2854 89
all 2855
imp 2856 89
* 2074 2564
s 2858
= 169 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 17
= 2816 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
* 2074 829
s 2873
= 7 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 5
= 2538 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
* 791 112
* 5 784
+ 2888 2889
s 2890
+ 2891 1
s 690
s 2893
* 2894 2816
s 2895
= 2892 2896
imp 2897 89
all 2898
imp 2899 89
v n17
* 1 2896
+ 2902 2890
= 2901 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2900 2908
imp 2909 89
* 17 791
+ 2911 5
s 2912
+ 2913 1
* 2894 2538
s 2915
= 2914 2916
imp 2917 89
all 2918
imp 2919 89
* 1 2916
+ 2921 2912
= 2564 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
imp 2929 89
imp 2910 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2887 2935
imp 2872 2936
imp 2857 2937
all 2938
= 665 829
imp 2940 89
all 2941
imp 2942 89
* 283 2816
s 2944
= 169 2945
imp 2946 89
all 2947
imp 2948 89
* 1 2945
+ 2950 17
= 2901 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2949 2956
imp 2957 89
* 283 2538
s 2959
= 7 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 5
= 2564 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
* 829 112
* 5 791
+ 2974 2975
s 2976
+ 2977 1
* 822 2901
s 2979
= 2978 2980
imp 2981 89
all 2982
imp 2983 89
v n18
* 1 2980
+ 2986 2976
= 2985 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2984 2992
imp 2993 89
* 17 829
+ 2995 5
s 2996
+ 2997 1
* 822 2564
s 2999
= 2998 3000
imp 3001 89
all 3002
imp 3003 89
* 1 3000
+ 3005 2996
= 2816 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3004 3011
imp 3012 89
imp 3013 89
imp 2994 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 2973 3019
imp 2958 3020
imp 2943 3021
all 3022
all 3023
spec 3024 127 1051
spec 2939 5 3025
spec 2853 1 3026
mp 2769 3027 1051
mp 2765 3028 1051
mp 2669 3029 1051
* 112 690
= 127 3031
* 1 723
= 364 3033
+ 2707 1
= 562 2732
imp 3036 89
all 3037
imp 3038 89
+ 2737 127
= 829 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3039 3045
imp 3046 89
* 112 784
+ 3048 17
s 3049
+ 3050 1
= 3051 2831
imp 3052 89
all 3053
imp 3054 89
+ 2836 3049
= 2538 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3055 3061
imp 3062 89
= 7 2831
imp 3064 89
all 3065
imp 3066 89
+ 2836 5
= 2538 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3067 3073
imp 3074 89
= 2728 1
imp 3075 3076
imp 3063 3077
= 169 2916
imp 3079 89
all 3080
imp 3081 89
+ 2921 17
= 2564 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3082 3088
imp 3089 89
= 7 2916
imp 3091 89
all 3092
imp 3093 89
+ 2921 5
= 2564 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3094 3100
imp 3101 89
imp 3102 104
imp 3090 3103
all 3104
* 283 2564
s 3106
= 169 3107
imp 3108 89
all 3109
imp 3110 89
* 1 3107
+ 3112 17
= 2816 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3111 3118
imp 3119 89
= 7 3107
imp 3121 89
all 3122
imp 3123 89
+ 3112 5
= 2816 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3124 3130
imp 3131 89
imp 3132 104
imp 3120 3133
all 3134
all 3135
= 2901 462
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 460 3141
imp 3142 89
= 2901 617
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 616 3148
imp 3149 89
imp 3150 104
imp 3143 3151
all 3152
all 3153
all 3154
spec 630 791 1051
spec 3155 784 3156
spec 3136 563 3157
spec 3105 3035 3158
spec 3078 112 3159
mp 2745 3160 1051
mp 3047 3161 1051
* 2728 723
= 1 3163
* 723 17
* 1 690
+ 3165 3166
= 1473 2713
imp 3168 89
all 3169
imp 3170 89
+ 2718 364
= 2564 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
+ 2804 2727
s 3180
+ 3181 1
= 3182 2811
imp 3183 89
all 3184
imp 3185 89
+ 2817 3180
= 2816 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
= 7 2811
imp 3195 89
all 3196
imp 3197 89
+ 2817 5
= 2816 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
= 2708 1
imp 3206 3207
imp 3194 3208
= 169 2896
imp 3210 89
all 3211
imp 3212 89
+ 2902 17
= 2901 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3213 3219
imp 3220 89
= 7 2896
imp 3222 89
all 3223
imp 3224 89
+ 2902 5
= 2901 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3225 3231
imp 3232 89
imp 3233 104
imp 3221 3234
all 3235
* 283 2901
s 3237
= 169 3238
imp 3239 89
all 3240
imp 3241 89
* 1 3238
+ 3243 17
= 2985 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
= 7 3238
imp 3252 89
all 3253
imp 3254 89
+ 3243 5
= 2985 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3255 3261
imp 3262 89
imp 3263 104
imp 3251 3264
all 3265
all 3266
v n19
= 3268 462
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 460 3273
imp 3274 89
= 3268 617
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 616 3280
imp 3281 89
imp 3282 104
imp 3275 3283
all 3284
all 3285
all 3286
spec 630 2538 1051
spec 3287 829 3288
spec 3267 563 3289
spec 3236 3167 3290
spec 3209 127 3291
mp 2726 3292 1051
mp 3179 3293 1051
* 807 1
+ 3295 2707
= 3296 3163
* 5 690
= 169 2790
imp 3299 89
all 3300
imp 3301 89
+ 2795 17
= 829 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3302 3308
imp 3309 89
= 562 2859
imp 3311 89
all 3312
imp 3313 89
+ 2864 127
= 2816 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
= 112 3033
imp 2887 3323
imp 3322 3324
* 2893 2816
s 3326
= 169 3327
imp 3328 89
all 3329
imp 3330 89
* 1 3327
+ 3332 17
= 2901 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3331 3338
imp 3339 89
* 2893 2538
s 3341
= 7 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 5
= 2564 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
* 1 807
= 5 3356
imp 3355 3357
imp 3340 3358
all 3359
= 1971 784
imp 3361 89
all 3362
imp 3363 89
= 1971 1494
imp 3365 89
all 3366
imp 3367 89
+ 519 1
= 3369 2074
imp 3370 89
all 3371
imp 3372 89
= 2075 5
imp 3374 89
all 3375
imp 3376 89
= 3369 5
imp 3378 89
all 3379
imp 3380 89
imp 3377 3381
imp 3373 3382
+ 690 1
= 3384 17
imp 3385 89
all 3386
imp 3387 89
= 3384 5
imp 3389 89
all 3390
imp 3391 89
imp 108 3392
imp 3388 3393
all 3394
spec 125 364 1051
spec 3395 563 3396
spec 3383 807 3397
spec 102 364 1051
mp 3368 3398 3399
mp 2773 3400 1051
mp 3364 1051 3401
spec 3360 17 3402
spec 3325 5 3403
mp 2788 3404 1051
mp 3310 3405 1051
subst 985 17 3298 3406 1411
* 17 723
* 807 3408
+ 3409 2707
= 3410 1
* 690 723
* 5 3412
+ 3166 3413
* 3035 690
= 3163 1
+ 1 2707
* 3417 690
+ 5 2727
* 3419 723
= 3420 1
* 2707 690
+ 3166 3422
* 2727 723
+ 2707 3424
= 3425 3035
= 3424 1
* 723 690
* 5 3428
* 807 723
* 17 3430
= 3431 70
= 3295 3356
spec 66 723 1051
spec 3433 690 3434
refl 3429
law 3436
subst 3432 3428 3412 3435 3437
* 2727 1
* 17 3295
= 3439 3440
* 148 1
* 112 59
= 3442 3443
all 3444
spec 86 5 1051
spec 3445 723 3446
spec 3441 690 3447
subst 3427 3429 3413 3438 3448
refl 3423
law 3450
subst 3426 3422 3413 3449 3451
* 3419 1
+ 59 3439
= 3453 3454
spec 80 1 1051
spec 79 2707 3456
spec 3455 690 3457
subst 3421 3423 3414 3452 3458
= 3163 3033
+ 2727 1
+ 1 2727
= 3461 3462
spec 15 2707 1051
spec 3463 1 3464
refl 3415
law 3466
subst 3460 3035 3417 3465 3467
subst 3416 3418 3414 3459 3468
subst 3164 3415 3414 3469 3467
+ 3413 3166
* 723 807
* 17 3472
+ 3473 1
+ 1 3473
= 3474 3475
spec 15 3413 1051
spec 3476 3166 3477
= 3410 3417
* 723 3298
= 3409 1
* 723 5
* 3482 690
* 807 17
* 3484 723
= 3485 3033
spec 3433 5 3434
refl 3483
law 3488
subst 3486 3482 2707 3487 3489
= 1 3485
* 3484 1
* 807 70
= 3492 3493
* 784 5
* 3495 1
* 784 59
= 3496 3497
all 3498
spec 86 723 1051
spec 3499 5 3500
spec 3494 690 3501
subst 3491 3483 3480 3502 3489
subst 3481 3483 3422 3490 3503
subst 3481 3422 3429 3448 3504
subst 3481 3429 3413 3438 3505
+ 3480 3166
refl 3507
law 3508
subst 3479 3480 3413 3506 3509
subst 3411 3471 3414 3478 3510
subst 3411 3414 3415 3470 3511
subst 3297 3298 17 3407 3512
subst 3164 3167 127 3294 3513
subst 3034 3035 112 3162 3514
intro 3515
mp 2745 1051 1051
intro 3517
intro 3518
mp 2747 1051 3519
intro 3520
dne 3521
mp 2745 3516 3522
intro 3523
mp 2726 1051 1051
intro 3525
intro 3526
mp 2747 1051 3527
intro 3528
dne 3529
mp 2726 3524 3530
intro 3531
mp 2748 3532 1051
mp 3032 1051 3533
intro 3534
gen 3535
mp 2750 3030 3536
intro 3537
dne 3538
mp 2705 1051 3539
intro 3540
gen 3541
mp 2671 2703 3542
intro 3543
dne 3544
mp 2654 1051 3545
intro 3546
gen 3547
mp 2620 2652 3548
intro 3549
dne 3550
intro 3551
intro 3552
gen 3553
gen 3554
intro 3555
intro 3556
gen 3557
mp 2321 2603 3558
mp 2204 2283 3559
intro 3560
intro 3561
intro 3562
intro 3563
intro 3564
gen 3565
gen 3566
gen 3567
gen 3568
gen 3569
gen 3570
gen 3571
gen 3572
gen 3573
mp 885 2197 3574
intro 3575
imp 363 268
imp 229 3577
all 3578
+ 364 17
+ 3580 1
= 3581 5
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
imp 3588 89
imp 229 3589
imp 3590 89
imp 3591 89
all 3592
+ 512 112
+ 3594 1
= 3595 5
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 271 3600
imp 3601 89
imp 3602 89
imp 229 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
spec 281 113 1051
spec 3608 5 3609
* 563 5
s 3611
= 562 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 127
= 17 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
= 169 519
imp 3626 89
all 3627
imp 3628 89
* 168 690
s 3630
= 7 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 5
= 723 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
imp 3644 325
imp 3629 3645
all 3646
all 3647
imp 3648 89
imp 3625 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 699 650
imp 683 3658
all 3659
all 3660
imp 3661 89
all 3662
= 1966 5
imp 3664 89
all 3665
imp 3666 89
= 8 364
imp 3668 89
all 3669
imp 3670 89
imp 3671 268
imp 229 3672
all 3673
imp 3644 650
imp 3629 3675
all 3676
all 3677
imp 3678 89
all 3679
imp 3680 89
imp 1975 3681
imp 3674 3682
imp 229 3683
* 168 723
s 3685
= 7 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 5
= 807 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 650
imp 511 3700
all 3701
all 3702
imp 3703 89
all 3704
imp 3705 89
imp 3381 3706
imp 271 3707
imp 229 3708
all 3709
= 784 521
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 518 3715
imp 3716 89
imp 3717 650
imp 511 3718
all 3719
all 3720
imp 3721 89
all 3722
imp 3723 89
imp 3392 3724
imp 271 3725
imp 229 3726
all 3727
all 3728
spec 663 127 1051
spec 3729 112 3730
spec 3710 17 3731
spec 3684 1 3732
mp 229 3733 1051
mp 3579 3734 1051
= 1966 3580
imp 3736 89
all 3737
imp 3738 89
= 1971 3594
imp 3740 89
all 3741
imp 3742 89
imp 3599 1975
imp 3743 3744
= 3369 17
imp 3746 89
all 3747
imp 3748 89
imp 108 3381
imp 3749 3750
all 3751
+ 127 5
spec 125 127 1051
spec 3752 3753 3754
spec 3745 1 3755
= 3753 3753
spec 3737 5 1051
refl 3753
law 3759
mp 3757 3758 3760
intro 3761
mp 3739 3756 3762
mp 3585 3763 1051
mp 3667 3735 3764
* 1494 5
s 3766
= 1473 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 364
= 17 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
= 169 690
imp 3781 89
all 3782
imp 3783 89
imp 3699 325
imp 3784 3785
all 3786
all 3787
imp 3788 89
imp 3780 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
* 563 112
s 3798
= 562 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 127
= 5 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
= 7 381
imp 3813 89
all 3814
imp 3815 89
* 1 381
+ 3817 5
= 127 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
= 112 3818
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3816 3830
imp 3831 89
imp 3825 3832
imp 3629 3833
all 3834
all 3835
imp 3836 89
imp 3812 3837
imp 3838 89
imp 3839 89
all 3840
imp 3671 416
imp 229 3842
all 3843
imp 1979 497
imp 229 3845
all 3846
* 1494 127
s 3848
= 169 3849
imp 3850 89
all 3851
imp 3852 89
* 1 3849
+ 3854 17
= 5 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3853 3860
imp 3861 89
= 364 521
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 518 3867
imp 3868 89
imp 3869 535
imp 3784 3870
all 3871
all 3872
imp 3873 89
imp 3862 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 264 3879
imp 3847 3880
imp 493 3881
imp 264 368
imp 229 3883
all 3884
= 169 384
imp 3886 89
all 3887
imp 3888 89
* 1 384
+ 3890 17
= 5 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
= 512 692
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 689 3903
imp 3904 89
= 112 692
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 689 3910
imp 3911 89
imp 3905 3912
imp 511 3913
all 3914
all 3915
imp 3916 89
imp 3898 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 363 3922
imp 3885 3923
imp 359 3924
all 3925
spec 551 1 1051
spec 550 5 3927
spec 3926 112 3928
spec 3882 17 3929
mp 225 3930 1051
mp 3844 3931 1051
= 3595 17
imp 3933 89
all 3934
imp 3935 89
= 113 3594
imp 3937 89
all 3938
imp 3939 89
+ 519 127
= 128 3941
imp 3942 89
all 3943
imp 3944 89
+ 3941 1
= 3946 5
imp 3947 89
all 3948
imp 3949 89
imp 3950 635
imp 3945 3951
= 1966 17
imp 3953 89
all 3954
imp 3955 89
imp 108 3667
imp 3956 3957
all 3958
spec 125 17 1051
spec 3959 3580 3960
spec 3952 5 3961
+ 17 364
= 3963 3580
spec 3938 364 1051
+ 1 112
= 113 3966
spec 15 17 1051
spec 3967 364 3968
mp 3964 3965 3969
intro 3970
mp 3940 3962 3971
mp 3936 3972 1051
mp 117 3932 3973
* 2074 5
s 3975
= 1495 3976
imp 3977 89
all 3978
imp 3979 89
* 1 3976
+ 3981 512
= 17 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3980 3987
imp 3988 89
= 169 723
imp 3990 89
all 3991
imp 3992 89
* 168 807
s 3994
= 7 3995
imp 3996 89
all 3997
imp 3998 89
* 1 3995
+ 4000 5
= 784 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 3999 4006
imp 4007 89
imp 4008 325
imp 3993 4009
all 4010
all 4011
imp 4012 89
imp 3989 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
spec 4019 1 1051
imp 3644 3832
imp 3629 4023
all 4024
all 4025
imp 4026 89
imp 3812 4027
imp 4028 89
spec 3792 17 1051
mp 3812 1051 1051
* 283 512
s 4032
= 7 4033
imp 4034 89
all 4035
imp 4036 89
* 1 4033
+ 4038 5
= 364 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4037 4044
imp 4045 89
= 127 4039
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4037 4051
imp 4052 89
imp 4046 4053
imp 783 4054
= 364 692
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 689 4060
imp 4061 89
imp 3905 4062
imp 3993 4063
all 4064
spec 4065 5 1051
spec 4055 1 4066
mp 3629 4067 1051
imp 816 4046
imp 783 4069
imp 4008 3905
imp 3993 4071
all 4072
spec 4073 5 1051
spec 4070 1 4074
mp 3629 4075 1051
mp 3644 4076 1051
mp 3825 4068 4077
intro 4078
intro 4079
gen 4080
gen 4081
mp 4026 4031 4082
intro 4083
mp 4029 4030 4084
intro 4085
mp 3794 4022 4086
intro 4087
intro 4088
mp 3836 1051 1051
intro 4090
intro 4091
mp 3838 1051 4092
intro 4093
dne 4094
mp 3836 4089 4095
intro 4096
intro 4031
intro 4098
mp 3838 1051 4099
intro 4100
dne 4101
mp 3812 4097 4102
intro 4103
mp 3839 4104 1051
mp 4021 1051 4105
intro 4106
gen 4107
mp 3841 3974 4108
intro 4109
dne 4110
mp 3797 1051 4111
intro 4112
gen 4113
mp 3663 3765 4114
intro 4115
dne 4116
intro 4117
mp 3585 1051 1051
intro 4119
intro 4120
mp 3587 1051 4121
intro 4122
dne 4123
mp 3585 4118 4124
intro 4125
mp 3579 1051 1051
intro 4127
intro 4128
mp 3587 1051 4129
intro 4130
dne 4131
mp 3579 4126 4132
intro 4133
mp 3588 1051 1051
intro 4135
intro 4136
mp 3590 1051 4137
intro 4138
dne 4139
mp 3588 4134 4140
intro 4141
mp 229 1051 1051
intro 4143
intro 4144
mp 3590 1051 4145
intro 4146
dne 4147
mp 229 4142 4148
intro 4149
mp 3591 4150 1051
mp 3657 1051 4151
intro 4152
gen 4153
mp 3593 3610 4154
intro 4155
dne 4156
gen 4157
gen 4158
gen 4159
gen 4160
mp 716 3576 4161
intro 4162
imp 699 3832
imp 1450 4164
all 4165
all 4166
imp 4167 89
all 4168
imp 4169 89
imp 264 4170
all 4171
= 25 17
imp 4173 89
all 4174
imp 4175 89
spec 4171 5 1051
spec 92 5 1051
mp 4176 4177 4178
intro 4179
= 169 561
imp 4181 89
all 4182
imp 4183 89
imp 4184 4164
all 4185
all 4186
imp 4187 89
all 4188
imp 4189 89
imp 423 4190
imp 4171 4191
all 4192
= 2 17
imp 4194 89
all 4195
imp 4196 89
= 169 0
imp 4198 89
all 4199
imp 4200 89
imp 4201 651
all 4202
all 4203
imp 4204 89
all 4205
imp 4206 89
imp 4197 4207
ind 4171
= 512 3818
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 3816 4214
imp 4215 89
= 0 318
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 307 4221
imp 4222 89
imp 4216 4223
imp 4201 4224
all 4225
all 4226
spec 4205 0 1051
= 169 17
imp 4229 89
all 4230
imp 4231 89
spec 181 5 1051
= 665 0
imp 4234 89
all 4235
imp 4236 89
imp 97 2144
imp 4237 4238
= 562 17
imp 4240 89
all 4241
imp 4242 89
imp 108 1927
imp 4243 4244
all 4245
spec 125 6 1051
spec 4246 0 4247
spec 4239 5 4248
mp 4201 4249 1051
spec 97 5 1051
mp 4197 4250 4251
mp 4232 4233 4252
intro 4253
dne 4254
intro 4255
intro 4256
gen 4257
gen 4258
mp 4227 4228 4259
intro 4260
intro 4261
mp 4208 4209 4262
mp 264 1051 1051
= 169 563
imp 4265 89
all 4266
imp 4267 89
imp 3644 535
imp 4268 4269
all 4270
all 4271
imp 4272 89
all 4273
imp 4274 89
= 519 4039
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4037 4280
imp 4281 89
imp 4282 89
all 4283
imp 699 89
all 4285
imp 4286 89
= 723 318
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 307 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
all 4297
spec 335 364 1051
spec 4298 127 4299
spec 4287 5 4300
= 169 1494
imp 4302 89
all 4303
imp 4304 89
imp 3699 3912
imp 4305 4306
all 4307
all 4308
imp 4309 89
all 4310
imp 4311 89
* 561 364
s 4313
= 169 4314
imp 4315 89
all 4316
imp 4317 89
* 1 4314
+ 4319 17
= 5 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4318 4325
imp 4326 89
imp 4062 3912
imp 683 4328
all 4329
all 4330
imp 4331 89
imp 4327 4332
imp 4333 89
imp 4334 89
all 4335
= 59 512
imp 4337 89
all 4338
imp 4339 89
imp 3671 4340
imp 229 4341
all 4342
= 169 766
imp 4344 89
all 4345
imp 4346 89
+ 771 17
= 5 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4347 4353
imp 4354 89
= 512 3637
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 3635 4360
imp 4361 89
= 112 3637
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 3635 4367
imp 4368 89
imp 4362 4369
imp 3629 4370
all 4371
all 4372
imp 4373 89
imp 4355 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 3671 4379
imp 4343 4380
imp 1077 4381
= 59 519
imp 4383 89
all 4384
imp 4385 89
imp 264 4386
imp 229 4387
all 4388
* 283 519
s 4390
= 169 4391
imp 4392 89
all 4393
imp 4394 89
* 1 4391
+ 4396 17
= 5 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4395 4402
imp 4403 89
= 519 3692
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 3690 4409
imp 4410 89
= 112 3692
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 3690 4416
imp 4417 89
imp 4411 4418
imp 511 4419
all 4420
all 4421
imp 4422 89
imp 4404 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 1979 4428
imp 4389 4429
imp 1117 4430
all 4431
= 690 521
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 518 4437
imp 4438 89
imp 4439 535
imp 511 4440
all 4441
all 4442
imp 4443 89
imp 507 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 264 4449
imp 500 4450
imp 493 4451
all 4452
all 4453
spec 551 5 1051
spec 4454 112 4455
spec 4432 17 4456
spec 4382 1 4457
mp 359 4458 1051
= 8 519
imp 4460 89
all 4461
imp 4462 89
imp 4463 4340
imp 229 4464
spec 4465 1 1051
mp 229 4466 1051
= 128 512
imp 4468 89
all 4469
imp 4470 89
= 25 364
imp 4472 89
all 4473
imp 4474 89
imp 3667 108
imp 4475 4476
spec 125 1 1051
spec 124 112 4478
spec 4477 364 4479
mp 363 4480 1051
mp 4471 4481 1051
mp 1979 4467 4482
intro 4483
intro 4484
gen 4485
mp 371 4459 4486
= 3369 127
imp 4488 89
all 4489
imp 4490 89
= 25 690
imp 4492 89
all 4493
imp 4494 89
imp 3392 108
imp 4495 4496
spec 124 512 4478
spec 4497 112 4498
* 561 519
s 4500
= 7 4501
imp 4502 89
all 4503
imp 4504 89
* 1 4501
+ 4506 5
= 690 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4505 4512
imp 4513 89
= 8 690
imp 4515 89
all 4516
imp 4517 89
imp 4514 4518
= 8 723
imp 4520 89
all 4521
imp 4522 89
imp 3644 4523
all 4524
= 807 318
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 307 4530
imp 4531 89
= 8 807
imp 4533 89
all 4534
imp 4535 89
imp 4532 4536
all 4537
all 4538
spec 556 512 1051
spec 4539 364 4540
spec 4525 17 4541
spec 4519 1 4542
mp 4282 4543 1051
mp 4463 4499 4544
mp 4491 4545 1051
mp 363 4487 4546
= 169 2074
imp 4548 89
all 4549
imp 4550 89
imp 4008 4369
imp 4551 4552
all 4553
all 4554
imp 4555 89
all 4556
imp 4557 89
spec 4556 1 1051
= 5 364
imp 4560 89
= 665 519
imp 4562 89
all 4563
imp 4564 89
* 283 690
s 4566
= 7 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 5
= 512 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
= 127 4573
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4571 4585
imp 4586 89
imp 4580 4587
imp 4565 4588
= 364 3692
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 3690 4594
imp 4595 89
imp 4411 4596
imp 3784 4597
all 4598
spec 4599 5 1051
spec 4589 1 4600
mp 683 4601 1051
* 283 807
s 4603
= 7 4604
imp 4605 89
all 4606
imp 4607 89
* 1 4604
+ 4609 5
= 784 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4608 4615
imp 4616 89
imp 4617 4580
imp 4565 4618
* 168 784
s 4620
= 7 4621
imp 4622 89
all 4623
imp 4624 89
* 1 4621
+ 4626 5
= 791 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4625 4632
imp 4633 89
imp 4634 4411
imp 3784 4635
all 4636
spec 4637 5 1051
spec 4619 1 4638
mp 683 4639 1051
mp 3699 4640 1051
mp 4062 4602 4641
intro 4642
= 25 512
imp 4644 89
all 4645
imp 4646 89
imp 908 2144
imp 121 4648
spec 210 5 1051
spec 4649 364 4650
= 665 6
imp 4652 89
all 4653
imp 4654 89
imp 4655 121
spec 252 5 1051
spec 4656 364 4657
mp 4305 4658 1051
mp 4647 4651 4659
mp 4561 4660 1051
mp 683 4643 4661
mp 3912 1051 4662
intro 4663
* 6 690
s 4665
= 169 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 17
= 127 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
= 1 17
refl 5
law 4681
subst 4680 5 364 1051 4682
= 7 2206
imp 4684 89
all 4685
imp 4686 89
+ 2211 5
= 807 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
= 127 2260
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 2258 4700
imp 4701 89
= 562 2206
imp 4703 89
all 4704
imp 4705 89
+ 2211 127
= 807 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4706 4712
imp 4713 89
= 1473 2239
imp 4715 89
all 4716
imp 4717 89
+ 2244 364
= 784 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 4718 4724
imp 4725 89
= 7 2239
imp 4727 89
all 4728
imp 4729 89
+ 2244 5
= 784 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4730 4736
imp 4737 89
imp 4738 1488
imp 4726 4739
* 2893 784
s 4741
= 169 4742
imp 4743 89
all 4744
imp 4745 89
* 1 4742
+ 4747 17
= 791 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4746 4753
imp 4754 89
= 7 4742
imp 4756 89
all 4757
imp 4758 89
+ 4747 5
= 791 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4759 4765
imp 4766 89
imp 4767 104
imp 4755 4768
all 4769
* 283 791
s 4771
= 169 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 17
= 829 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
= 7 4772
imp 4786 89
all 4787
imp 4788 89
+ 4777 5
= 829 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4789 4795
imp 4796 89
imp 4797 104
imp 4785 4798
all 4799
all 4800
= 2538 462
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 460 4806
imp 4807 89
= 2538 617
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 616 4813
imp 4814 89
imp 4815 104
imp 4808 4816
all 4817
all 4818
all 4819
spec 630 723 1051
spec 4820 690 4821
spec 4801 364 4822
spec 4770 112 4823
spec 4740 1 4824
mp 4714 4825 1051
mp 4695 4826 1051
subst 4702 112 1 4827 1051
intro 4828
* 6 807
s 4830
= 169 4831
imp 4832 89
all 4833
imp 4834 89
* 1 4831
+ 4836 17
= 784 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4835 4842
imp 4843 89
= 1 512
refl 364
law 4846
subst 4845 364 5 4683 4847
subst 4844 5 364 4848 1051
mp 4695 4829 4849
subst 4679 364 5 4683 4850
mp 3912 1051 4851
intro 4852
mp 4561 4664 4853
intro 4854
dne 4855
intro 4856
intro 4857
gen 4858
gen 4859
mp 4309 4559 4860
intro 4861
intro 4862
mp 4331 1051 1051
intro 4864
intro 4865
mp 4333 1051 4866
intro 4867
dne 4868
mp 4331 4863 4869
intro 4870
mp 4327 1051 1051
intro 4872
intro 4873
mp 4333 1051 4874
intro 4875
dne 4876
mp 4327 4871 4877
intro 4878
mp 4334 4879 1051
mp 4558 1051 4880
intro 4881
gen 4882
mp 4336 4547 4883
intro 4884
dne 4885
mp 4312 1051 4886
intro 4887
gen 4888
mp 4284 4301 4889
intro 4890
dne 4891
mp 4275 1051 4892
intro 4893
gen 4894
mp 4169 4264 4895
intro 4896
dne 4897
intro 4898
= 25 168
imp 4900 89
all 4901
imp 4902 89
imp 186 108
imp 4903 4904
spec 124 193 4478
spec 4905 17 4906
spec 102 1 1051
mp 102 4907 4908
mp 423 4909 1051
mp 264 4899 4910
intro 4911
intro 4912
gen 4913
mp 4193 4263 4914
mp 4172 4180 4915
intro 4916
intro 4917
intro 4918
gen 4919
gen 4920
gen 4921
gen 4922
mp 664 4163 4923
intro 4924
+ 470 5
= 4926 364
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 616 4931
imp 4932 89
+ 470 17
= 4934 364
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 460 4939
imp 4940 89
= 665 4314
imp 4942 89
all 4943
imp 4944 89
* 4314 1
+ 4946 112
= 4947 512
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 4945 4952
imp 4953 89
= 7 4314
imp 4955 89
all 4956
imp 4957 89
+ 4946 5
= 4959 512
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4958 4964
imp 4965 89
imp 4966 907
imp 4954 4967
* 766 1
+ 4969 17
= 4970 519
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4347 4975
imp 4976 89
+ 4969 5
= 4978 519
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 770 4983
imp 4984 89
imp 4985 104
imp 4977 4986
all 4987
= 587 690
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 586 4993
imp 4994 89
= 289 690
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 287 5000
imp 5001 89
imp 5002 104
imp 4995 5003
all 5004
all 5005
spec 606 127 1051
spec 5006 302 5007
spec 4988 5 5008
spec 4968 1 5009
+ 4319 5
= 512 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 4958 5016
imp 5017 89
imp 5018 4966
* 514 1
+ 5020 5
= 5021 519
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 518 5026
imp 5027 89
imp 528 5028
all 5029
= 690 318
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 307 5035
imp 5036 89
= 309 690
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 307 5042
imp 5043 89
imp 5037 5044
all 5045
all 5046
spec 611 127 1051
spec 5047 112 5048
spec 5030 17 5049
spec 5019 5 5050
mp 469 5051 1051
mp 4941 5010 5052
spec 5019 1 5050
mp 624 5054 1051
mp 4933 5053 5055
intro 5056
intro 5057
gen 5058
gen 5059
gen 5060
gen 5061
gen 5062
mp 631 4925 5063
intro 5064
mp 307 1051 1051
intro 5066
intro 5067
mp 324 1051 5068
intro 5069
dne 5070
mp 307 1051 5071
mp 322 1051 1051
intro 5073
intro 5074
mp 324 1051 5075
intro 5076
dne 5077
spec 4936 1 1051
* 428 5
+ 5080 17
= 5081 1
subst 2110 127 318 1051 2112
= 5081 42
= 470 461
spec 66 303 1051
spec 5085 1 5086
refl 309
law 5088
subst 5084 308 317 5087 5089
subst 5082 318 127 5083 5090
mp 310 5079 5091
intro 5092
mp 4938 1051 5093
intro 5094
gen 5095
mp 321 5078 5096
intro 5097
dne 5098
mp 313 5072 5099
intro 5100
intro 5101
gen 5102
gen 5103
gen 5104
gen 5105
mp 612 5065 5106
intro 5107
imp 573 89
all 5109
+ 568 17
= 569 5111
= 2097 3966
imp 5113 1790
spec 2103 17 2104
spec 5114 568 5115
* 563 17
+ 5117 127
= 5118 1
= 512 1
* 563 1
+ 5121 112
+ 5117 112
= 5122 5123
imp 264 907
imp 121 5125
spec 214 5 1051
spec 5126 1 5127
= 665 563
imp 5129 89
all 5130
imp 5131 89
= 562 1494
imp 5133 89
all 5134
imp 5135 89
+ 3611 112
= 5137 512
+ 5121 127
= 5139 512
imp 5140 204
imp 5138 5141
imp 5136 5142
= 1473 2074
imp 5144 89
all 5145
imp 5146 89
+ 3766 127
= 5148 519
* 1494 1
+ 5150 364
= 5151 519
imp 5152 204
imp 5149 5153
imp 5147 5154
all 5155
= 1495 2893
imp 5157 89
all 5158
imp 5159 89
+ 3975 364
= 5161 690
* 2074 1
+ 5163 17
= 5164 690
imp 5165 204
imp 5162 5166
imp 5160 5167
all 5168
all 5169
s 723
= 562 5171
imp 5172 89
all 5173
imp 5174 89
* 2893 5
+ 5176 112
= 5177 723
* 2893 1
+ 5179 17
= 5180 723
imp 5181 204
imp 5178 5182
imp 5175 5183
all 5184
all 5185
all 5186
all 2030
spec 581 364 1051
spec 5188 127 5189
spec 5187 17 5190
spec 5170 112 5191
spec 5156 1 5192
spec 5143 5 5193
mp 5132 5194 1051
mp 573 5195 1051
mp 570 5196 1051
mp 108 5128 5197
= 1473 1494
imp 5199 89
all 5200
imp 5201 89
= 5118 512
= 5122 512
imp 5204 264
imp 5203 5205
imp 5202 5206
= 1495 2074
imp 5208 89
all 5209
imp 5210 89
+ 3766 364
= 5212 519
+ 5150 127
= 5214 519
imp 5215 204
imp 5213 5216
imp 5211 5217
all 5218
= 2075 2893
imp 5220 89
all 5221
imp 5222 89
+ 3975 512
= 5224 690
imp 5225 5166
imp 5223 5226
all 5227
all 5228
spec 5187 112 5190
spec 5229 17 5230
spec 5219 5 5231
spec 5207 1 5232
mp 567 5233 1051
mp 570 5234 1051
mp 573 5235 1051
mp 204 5198 5236
subst 4680 5 1 5237 4682
subst 1701 1 5 5238 1710
refl 5111
law 5240
subst 5124 5 1 5239 5241
= 1 5137
refl 572
law 5244
subst 5243 572 364 1051 5245
subst 5120 572 5111 5242 5246
subst 5119 364 5111 5247 1051
mp 5112 5116 5248
mp 1459 1051 5249
intro 5250
gen 5251
mp 5110 1051 5252
intro 5253
dne 5254
mp 37 1051 5255
intro 5256
gen 5257
mp 590 1051 5258
intro 5259
dne 5260
intro 5261
mp 598 1051 1051
intro 5263
intro 5264
mp 600 1051 5265
intro 5266
dne 5267
mp 598 5262 5268
intro 5269
mp 287 1051 1051
intro 5271
intro 5272
mp 600 1051 5273
intro 5274
dne 5275
mp 287 5270 5276
intro 5277
mp 601 5278 1051
intro 5279
mp 591 1051 1051
intro 5281
intro 5282
mp 593 1051 5283
intro 5284
dne 5285
mp 591 5280 5286
intro 5287
mp 586 1051 1051
intro 5289
intro 5290
mp 593 1051 5291
intro 5292
dne 5293
mp 586 5288 5294
intro 5295
mp 594 5296 1051
intro 5297
intro 5298
gen 5299
gen 5300
gen 5301
gen 5302
mp 607 5108 5303
intro 5304
s 5118
+ 5306 1
= 5307 5118
imp 5308 89
all 5309
imp 5310 89
spec 181 569 1051
+ 5137 1
= 5313 5118
imp 5314 89
all 5315
imp 5316 89
= 5307 5137
imp 5318 89
all 5319
imp 5320 89
* 1494 112
+ 5322 364
s 5323
+ 5324 1
* 1494 17
+ 5326 127
= 5325 5327
imp 5328 89
all 5329
imp 5330 89
+ 5327 1
= 5332 5
imp 5333 89
all 5334
imp 5335 89
= 5325 5
imp 5337 89
all 5338
imp 5339 89
imp 5336 5340
imp 5331 5341
* 2074 127
+ 5343 512
s 5344
+ 5345 1
= 5346 17
imp 5347 89
all 5348
imp 5349 89
= 5346 5
imp 5351 89
all 5352
imp 5353 89
imp 108 5354
imp 5350 5355
all 5356
s 569
spec 125 5358 1051
spec 5357 572 5359
spec 5342 569 5360
+ 5117 563
+ 5362 1
= 5363 5137
imp 5364 89
all 5365
imp 5366 89
= 5307 5362
imp 5368 89
all 5369
imp 5370 89
+ 5322 1494
= 5325 5372
imp 5373 89
all 5374
imp 5375 89
+ 5372 1
= 5377 5
imp 5378 89
all 5379
imp 5380 89
imp 5381 5340
imp 5376 5382
+ 568 561
spec 5357 5384 5359
spec 5383 572 5385
+ 5117 561
+ 5387 1
= 5388 5362
imp 5389 89
all 5390
imp 5391 89
= 5307 5387
imp 5393 89
all 5394
imp 5395 89
+ 5322 563
= 5325 5397
imp 5398 89
all 5399
imp 5400 89
+ 5397 1
= 5402 5
imp 5403 89
all 5404
imp 5405 89
imp 5406 5340
imp 5401 5407
+ 568 283
spec 5357 5409 5359
spec 5408 5384 5410
= 5358 5409
= 5306 1
imp 5413 5340
spec 110 5358 1051
spec 5414 5409 5415
= 1 5387
addS 568 112
law 5418
refl 5409
law 5420
subst 5417 5409 5358 5419 5421
mp 5412 5416 5422
mp 5396 5411 5423
+ 5117 1
= 5425 5117
imp 5426 89
all 5427
imp 5428 89
+ 5322 1
= 5430 5322
imp 5431 89
all 5432
imp 5433 89
+ 5322 5
= 5402 5435
imp 5436 89
all 5437
imp 5438 89
imp 2173 5439
imp 5434 5440
+ 5343 1
= 5442 5343
imp 5443 89
all 5444
imp 5445 89
+ 5343 17
+ 5447 1
+ 5343 5
= 5448 5449
imp 5450 89
all 5451
imp 5452 89
imp 108 5453
imp 5446 5454
all 5455
* 2893 364
+ 5457 1
= 5458 112
imp 5459 89
all 5460
imp 5461 89
+ 5457 17
+ 5463 1
= 5464 135
imp 5465 89
all 5466
imp 5467 89
imp 108 5468
imp 5462 5469
all 5470
all 5471
spec 144 568 1051
spec 5472 568 5473
spec 5456 283 5474
spec 5441 561 5475
spec 92 568 1051
mp 5429 5476 5477
mp 567 5478 1051
mp 5392 5424 5479
mp 5371 5386 5480
+ 3611 1
= 5482 5137
imp 5483 89
all 5484
imp 5485 89
= 5363 3611
imp 5487 89
all 5488
imp 5489 89
= 5377 5326
imp 5491 89
all 5492
imp 5493 89
+ 5326 1
= 5495 5
imp 5496 89
all 5497
imp 5498 89
imp 5499 5381
imp 5494 5500
+ 5343 2074
+ 5502 1
= 5503 17
imp 5504 89
all 5505
imp 5506 89
= 5503 5
imp 5508 89
all 5509
imp 5510 89
imp 108 5511
imp 5507 5512
all 5513
spec 125 5384 1051
spec 5514 571 5515
spec 5501 572 5516
* 563 168
+ 5518 1
= 5519 3611
imp 5520 89
all 5521
imp 5522 89
= 5363 5518
imp 5524 89
all 5525
imp 5526 89
* 1494 283
= 5377 5528
imp 5529 89
all 5530
imp 5531 89
+ 5528 1
= 5533 5
imp 5534 89
all 5535
imp 5536 89
imp 5537 5381
imp 5532 5538
* 561 6
spec 5514 5540 5515
spec 5539 571 5541
= 5384 5540
= 5362 1
imp 5544 5381
spec 110 5384 1051
spec 5545 5540 5546
= 1 5518
mulS 561 5
law 5549
refl 5540
law 5551
subst 5548 5540 5384 5550 5552
mp 5543 5547 5553
mp 5527 5542 5554
= 1473 563
imp 5556 89
all 5557
imp 5558 89
= 1495 1494
imp 5560 89
all 5561
imp 5562 89
= 5533 3766
imp 5564 89
all 5565
imp 5566 89
imp 2144 5567
imp 5563 5568
= 2075 2074
imp 5570 89
all 5571
imp 5572 89
* 2074 17
+ 5574 1
= 5575 3975
imp 5576 89
all 5577
imp 5578 89
imp 108 5579
imp 5573 5580
all 5581
+ 2893 1
= 5583 112
imp 5584 89
all 5585
imp 5586 89
* 2893 17
+ 5588 1
= 5589 148
imp 5590 89
all 5591
imp 5592 89
imp 108 5593
imp 5587 5594
all 5595
all 5596
spec 157 561 1051
spec 5597 561 5598
spec 5582 6 5599
spec 5569 1 5600
spec 92 561 1051
mp 5559 5601 5602
mp 186 5603 1051
mp 5523 5555 5604
mp 5490 5517 5605
= 572 572
spec 5484 17 1051
mp 5607 5608 5245
intro 5609
mp 5486 5606 5610
mp 5367 5481 5611
mp 5321 5361 5612
= 572 569
= 5137 1
imp 5615 5336
spec 110 572 1051
spec 5616 569 5617
= 1 5118
refl 569
law 5620
subst 5619 569 364 1051 5621
subst 5615 364 569 5622 1051
mp 5614 5618 5623
mp 5317 5613 5624
mp 5311 5312 5625
intro 5626
imp 204 89
spec 559 1 1051
spec 558 5 5629
mp 5628 5630 1051
mp 186 5627 5631
intro 5632
dne 5633
intro 5634
intro 5635
intro 5636
gen 5637
gen 5638
gen 5639
gen 5640
gen 5641
gen 5642
mp 582 5305 5643
intro 5644
imp 1701 89
spec 210 1 1051
spec 209 5 5647
imp 272 264
spec 206 5 1051
spec 5649 1 5650
mp 200 5651 1051
mp 204 5648 5652
imp 907 121
spec 110 5 1051
spec 5654 1 5655
subst 1701 1 5 1051 1710
mp 104 5656 5657
mp 108 1051 5658
intro 5659
mp 5646 5653 5660
intro 5661
gen 5662
gen 5663
mp 560 5645 5664
intro 5665
+ 5 317
= 5667 127
spec 4473 317 1051
* 5 428
+ 17 5670
= 5671 1
= 25 42
spec 15 5 1051
spec 5673 317 5674
subst 5672 318 127 5083 5675
mp 5668 5669 5676
intro 5677
mp 4475 1051 5678
intro 5679
gen 5680
mp 321 5078 5681
intro 5682
dne 5683
intro 5684
gen 5685
gen 5686
gen 5687
gen 5688
mp 557 5666 5689
intro 5690
s 2054
* 5692 1
* 4314 17
s 5694
= 5693 5695
imp 5696 89
all 5697
imp 5698 89
imp 925 5699
all 5700
imp 5701 89
all 5702
imp 204 368
imp 229 5704
all 5705
* 6 512
s 5707
* 5708 1
* 4033 17
s 5710
= 5709 5711
imp 5712 89
all 5713
imp 5714 89
imp 423 5715
all 5716
imp 5717 89
all 5718
imp 5719 89
imp 5706 5720
imp 359 5721
spec 442 17 1051
spec 5722 5 5723
mp 493 5724 1051
mp 500 5725 1051
+ 4319 112
= 5 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 4945 5732
imp 5733 89
imp 699 3912
imp 683 5735
all 5736
all 5737
imp 5738 89
imp 5734 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
s 5080
* 427 364
+ 5746 17
* 5745 5747
+ 364 5748
= 5749 462
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 460 5754
imp 5755 89
* 766 112
s 5757
* 765 519
+ 5759 127
* 5758 5760
+ 519 5761
= 5762 521
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 518 5767
imp 5768 89
imp 528 5769
imp 511 5770
all 5771
all 5772
imp 5773 89
imp 5756 5774
imp 5775 89
s 308
* 302 127
+ 5778 5
* 5777 5779
+ 127 5780
spec 5742 5781 1051
= 25 427
imp 5783 89
all 5784
imp 5785 89
imp 121 4655
spec 175 5 1051
spec 5787 302 5788
= 128 427
imp 5790 89
all 5791
imp 5792 89
= 25 127
imp 5794 89
all 5795
imp 5796 89
imp 3667 121
imp 1965 5798
= 128 17
imp 5800 89
all 5801
imp 5802 89
imp 108 635
imp 5803 5804
all 5805
spec 125 5 1051
spec 5806 112 5807
spec 5799 302 5808
mp 5797 5809 1051
+ 2591 1
= 5811 427
imp 5812 89
all 5813
imp 5814 89
= 128 2591
imp 5816 89
all 5817
imp 5818 89
= 1966 2459
imp 5820 89
all 5821
imp 5822 89
+ 2459 1
= 5824 5
imp 5825 89
all 5826
imp 5827 89
imp 5828 3667
imp 5823 5829
= 1971 17
imp 5831 89
all 5832
imp 5833 89
imp 108 1975
imp 5834 5835
all 5836
* 51 112
spec 125 112 1051
spec 5837 5838 5839
spec 5830 302 5840
= 112 5838
imp 1488 3667
spec 110 112 1051
spec 5843 5838 5844
= 1 2591
spec 56 112 1051
refl 5838
law 5848
subst 5846 5838 112 5847 5849
mp 5842 5845 5850
mp 5819 5841 5851
= 128 127
imp 5853 89
all 5854
imp 5855 89
= 5824 568
imp 5857 89
all 5858
imp 5859 89
imp 3667 5860
imp 1923 5861
= 216 563
imp 5863 89
all 5864
imp 5865 89
* 51 17
+ 5867 1
= 5868 3611
imp 5869 89
all 5870
imp 5871 89
imp 108 5872
imp 5866 5873
all 5874
= 5868 148
imp 5876 89
all 5877
imp 5878 89
imp 108 5879
imp 493 5880
all 5881
all 5882
spec 157 51 1051
spec 5883 168 5884
spec 5875 112 5885
spec 5862 112 5886
spec 220 17 1051
mp 1919 5887 5888
spec 92 112 1051
mp 5856 5889 5890
mp 5815 5852 5891
mp 5793 5810 5892
mp 5786 5789 5893
mp 460 1051 5894
* 1 5779
+ 5896 127
* 5897 303
+ 5898 5
= 5781 5899
spec 5751 5897 1051
s 470
* 5902 5747
+ 364 5903
* 1 5747
+ 5905 364
* 5906 428
+ 5907 17
= 5904 5908
s 4946
* 4313 512
+ 5911 5
* 5910 5912
+ 512 5913
* 1 5912
+ 5915 512
* 5916 4314
+ 5917 5
= 5914 5918
all 5919
s 4969
* 765 17
+ 5922 5
* 5921 5923
+ 17 5924
* 1 5923
+ 5926 17
* 5927 766
+ 5928 5
= 5925 5929
all 5930
all 5931
spec 455 302 1051
spec 5932 127 5933
spec 5920 5 5934
spec 5909 1 5935
mp 5900 5901 5936
intro 5937
mp 5753 5895 5938
intro 5939
mp 5756 1051 5940
= 5020 5761
imp 5942 89
all 5943
imp 5944 89
= 690 4397
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 4395 5950
imp 5951 89
* 4391 1
= 5953 5
imp 5954 89
all 5955
imp 5956 89
+ 690 5
= 5958 4397
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 4395 5963
imp 5964 89
imp 5957 5965
imp 5952 5966
+ 5911 112
* 5695 5968
* 561 690
s 5970
= 169 5971
imp 5972 89
all 5973
imp 5974 89
* 1 5971
+ 5976 17
= 723 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5975 5982
imp 5983 89
* 5971 1
= 5985 5
imp 5986 89
all 5987
imp 5988 89
+ 723 5
= 5990 5977
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5975 5995
imp 5996 89
imp 5989 5997
imp 5984 5998
all 5999
= 169 802
imp 6001 89
all 6002
imp 6003 89
+ 808 17
= 807 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6004 6010
imp 6011 89
* 802 1
= 6013 5
imp 6014 89
all 6015
imp 6016 89
+ 807 5
= 6018 6005
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6004 6023
imp 6024 89
imp 6017 6025
imp 6012 6026
all 6027
all 6028
= 784 462
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 460 6034
imp 6035 89
+ 784 5
= 6037 462
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 460 6042
imp 6043 89
imp 474 6044
imp 6036 6045
all 6046
all 6047
all 6048
spec 488 512 1051
spec 6049 364 6050
spec 6029 5 6051
spec 6000 1 6052
spec 5967 5969 6053
mp 528 6054 1051
= 5020 5758
imp 6056 89
all 6057
imp 6058 89
* 2221 127
s 6060
= 5953 6061
imp 6062 89
all 6063
imp 6064 89
* 6061 5
= 5953 6066
imp 6067 89
all 6068
imp 6069 89
imp 6065 6070
= 5985 17
imp 6072 89
all 6073
imp 6074 89
= 5985 69
imp 6076 89
all 6077
imp 6078 89
imp 6075 6079
all 6080
spec 249 5692 1051
spec 6081 5695 6082
spec 6071 5968 6083
* 6 519
s 6085
* 6086 1
= 6087 6061
imp 6088 89
all 6089
imp 6090 89
imp 1081 6091
spec 6092 5 1051
mp 511 6093 1051
mp 6059 6084 6094
mp 5945 6055 6095
intro 6096
intro 6097
gen 6098
gen 6099
mp 5773 5941 6100
intro 6101
mp 5776 5782 6102
intro 6103
mp 5744 1051 6104
intro 6105
gen 6106
mp 5703 5726 6107
intro 6108
dne 6109
intro 6110
intro 6111
intro 6112
gen 6113
gen 6114
gen 6115
gen 6116
mp 552 5691 6117
intro 6118
mp 460 1051 1051
intro 6120
intro 6121
mp 468 1051 6122
intro 6123
dne 6124
mp 460 1051 6125
mp 466 1051 1051
intro 6127
intro 6128
mp 468 1051 6129
intro 6130
dne 6131
+ 512 17
= 6133 5727
imp 6134 89
all 6135
imp 6136 89
= 4946 17
imp 6138 89
all 6139
+ 519 112
+ 771 127
= 6141 6142
imp 6143 89
all 6144
imp 6145 89
* 8 4314
+ 6147 112
= 6133 6148
spec 6144 8 1051
* 18 766
+ 6151 127
= 3966 6152
* 5 4314
+ 6154 112
= 1 519
refl 512
law 6157
subst 6156 512 6155 1051 6158
* 17 766
+ 6160 127
+ 6161 1
= 6162 6152
* 766 5
= 1 6164
refl 4946
law 6166
subst 6165 4946 17 1051 6167
subst 985 17 4946 6168 1411
+ 6161 6164
= 6170 1
* 127 364
* 1 6172
* 5 6172
* 5 364
+ 6175 112
+ 6174 6176
+ 5 6177
+ 2174 6178
+ 6173 6179
+ 1 6180
= 1 6152
= 6152 1
+ 6174 6175
+ 5 6184
+ 2174 6185
+ 6173 6186
+ 1 6187
+ 6188 112
* 364 512
* 5 6190
* 17 6190
* 17 512
+ 6192 6193
+ 17 6194
+ 2653 6195
+ 6191 6196
+ 5 6197
+ 6198 127
= 6199 1
+ 6187 112
+ 1 6201
+ 6197 127
+ 5 6203
= 6204 8
= 6203 1
+ 6186 112
+ 6173 6207
+ 6196 127
+ 6191 6209
+ 6191 1
= 6210 6211
= 6209 1
+ 6185 112
+ 2174 6214
+ 6195 127
+ 2653 6216
+ 2653 1
= 6217 6218
= 6216 1
+ 6184 112
+ 5 6221
+ 6194 127
+ 17 6223
= 6224 25
+ 6194 1
+ 6193 1
+ 6192 6227
= 6226 6228
* 512 519
* 112 6230
+ 6231 5
+ 6232 1
+ 6231 8
= 6233 6234
all 6235
spec 23 6174 1051
spec 6236 6175 6237
spec 6229 112 6238
refl 6222
law 6240
subst 6225 6221 6177 6239 6241
+ 6195 1
+ 17 6226
= 6243 6244
+ 112 8
= 159 6246
all 6247
spec 23 5 1051
spec 6248 6184 6249
spec 6245 112 6250
subst 6220 6222 6178 6242 6251
refl 6215
law 6253
subst 6219 6214 6178 6252 6254
+ 6196 1
+ 2653 6243
= 6256 6257
+ 2704 5
+ 6259 1
+ 2704 8
= 6260 6261
all 6262
spec 23 2174 1051
spec 6263 6185 6264
spec 6258 112 6265
subst 6213 6215 6179 6255 6266
refl 6208
law 6268
subst 6212 6207 6179 6267 6269
+ 6197 1
+ 6191 6256
= 6271 6272
* 17 6230
+ 6274 5
+ 6275 1
+ 6274 8
= 6276 6277
all 6278
spec 23 6173 1051
spec 6279 6186 6280
spec 6273 112 6281
subst 6206 6208 6180 6270 6282
refl 6202
law 6284
subst 6205 6201 6180 6283 6285
+ 6198 1
+ 5 6271
= 6287 6288
spec 23 1 1051
spec 22 6187 6290
spec 6289 112 6291
subst 6200 6202 6181 6286 6292
= 6152 2097
= 6151 1
+ 6172 364
+ 51 6296
* 13 6297
+ 5 17
+ 6190 512
+ 51 6300
* 6299 6301
= 6302 1
+ 6173 2174
+ 1 6304
+ 6305 6185
+ 6191 2653
+ 5 6307
+ 6308 6195
= 6309 1
+ 6304 6185
+ 1 6311
+ 6307 6195
+ 5 6313
= 6314 8
+ 6307 1
+ 6191 6218
= 6316 6317
spec 6279 2174 6280
spec 6318 6185 6319
refl 6312
law 6321
subst 6315 6311 6187 6320 6322
+ 6308 1
+ 5 6316
= 6324 6325
spec 22 6304 6290
spec 6326 6185 6327
subst 6310 6312 6188 6323 6328
* 1 6297
* 5 6297
+ 6330 6331
* 5 6301
* 17 6301
+ 6333 6334
= 6335 1
+ 6305 6331
+ 6308 6334
= 6338 6324
= 6334 1
* 5 51
* 5 6296
+ 6341 6342
* 17 51
* 17 6300
+ 6344 6345
= 6346 1
+ 5 6342
+ 17 6345
= 6349 25
+ 6190 1
* 17 6351
+ 6192 70
= 6352 6353
* 112 8
+ 148 238
= 6355 6356
all 6357
spec 74 5 1051
spec 6358 6172 6359
spec 6354 364 6360
refl 6348
law 6362
subst 6350 6342 6184 6361 6363
+ 1 6345
= 6346 6365
spec 53 5 1051
refl 6343
law 6368
subst 6366 6341 5 6367 6369
subst 6347 6348 6185 6364 6370
* 17 216
+ 6344 70
= 6372 6373
spec 6358 51 6359
spec 6374 6296 6375
subst 6340 6343 6185 6371 6376
refl 6337
law 6378
subst 6339 6331 6185 6377 6379
+ 1 6334
= 6335 6381
= 6333 1
* 1 6296
+ 52 6384
* 5 6300
+ 6341 6386
= 6387 1
+ 1 6384
+ 5 6386
= 6390 8
* 5 6351
+ 6191 59
= 6392 6393
spec 74 1 1051
spec 73 6172 6395
spec 6394 364 6396
refl 6389
law 6398
subst 6391 6384 6304 6397 6399
+ 1 6386
= 6387 6401
spec 53 1 1051
refl 6385
law 6404
subst 6402 52 1 6403 6405
subst 6388 6389 6305 6400 6406
* 5 216
+ 6341 59
= 6408 6409
spec 73 51 6395
spec 6410 6296 6411
subst 6383 6385 6305 6407 6412
refl 6332
law 6414
subst 6382 6330 6305 6413 6415
subst 6336 6337 6306 6380 6416
* 6299 1
+ 59 70
= 6418 6419
spec 79 5 3456
spec 6420 6297 6421
subst 6303 6332 6306 6417 6422
subst 6303 6306 6188 6329 6423
* 13 4314
* 6299 766
= 6426 6418
= 766 1
+ 6296 51
+ 6300 51
= 6430 1
+ 51 364
+ 6172 6432
+ 6190 216
+ 51 6351
= 6434 6435
+ 6230 8
+ 6230 1
+ 5 6438
= 6437 6439
all 6440
spec 34 6172 1051
spec 6441 51 6442
spec 6436 364 6443
+ 364 51
+ 6172 6445
+ 512 51
+ 6190 6447
= 6448 6351
+ 1 512
= 1971 6450
spec 15 364 1051
spec 6451 51 6452
refl 6446
law 6454
subst 6449 6445 6432 6453 6455
+ 6300 1
+ 6190 1971
= 6457 6458
+ 6230 5
+ 6460 1
= 6461 6437
all 6462
spec 23 6172 1051
spec 6463 364 6464
spec 6459 51 6465
subst 6431 6446 6433 6456 6466
subst 6431 6433 6297 6444 6467
s 6296
= 1 6430
+ 6296 0
s 6471
+ 6300 0
s 6473
= 6474 193
add0 6296
law 6476
refl 6472
law 6478
subst 6475 6471 6296 6477 6479
addS 6296 0
law 6481
subst 6431 6472 6469 6480 6482
refl 6429
law 6484
subst 6470 6429 6469 6483 6485
= 766 193
= 765 1
+ 51 127
* 6489 364
* 6432 512
= 6491 1
+ 364 6172
spec 6451 6172 6452
+ 2459 6172
+ 735 6190
+ 1 6190
= 6496 6497
spec 56 364 1051
refl 6495
law 6500
subst 6498 2459 364 6499 6501
* 6432 1
+ 55 1260
= 6503 6504
+ 51 5
* 6506 1
+ 55 59
= 6507 6508
all 6509
spec 80 51 1051
spec 6510 127 6511
spec 6505 364 6512
subst 6492 6495 6493 6502 6513
subst 6492 6493 6296 6494 6514
* 1 512
= 765 6516
= 563 1
+ 127 51
= 1966 2100
spec 15 127 1051
spec 6520 51 6521
= 1 6445
= 6445 1
+ 127 0
s 6525
+ 364 0
s 6527
= 6528 193
add0 127
law 6530
refl 6526
law 6532
subst 6529 6525 127 6531 6533
addS 127 0
law 6535
subst 6524 6526 561 6534 6536
refl 6519
law 6538
subst 6523 6519 561 6537 6539
subst 6518 6519 6489 6522 6540
refl 4313
law 6542
subst 6517 561 6489 6541 6543
subst 6488 6490 6296 6515 6544
refl 4314
law 6546
subst 6487 4313 6296 6545 6547
subst 6428 6469 6429 6486 6548
subst 6428 6429 6297 6468 6549
refl 6425
law 6551
subst 6427 4314 6297 6550 6552
= 6151 771
spec 5673 1 5674
refl 6147
law 6556
subst 6554 8 13 6555 6557
subst 6295 6425 6298 6553 6558
subst 6295 6298 6188 6424 6559
refl 6148
law 6561
subst 6294 6147 6188 6560 6562
subst 6183 6189 6181 6293 6563
subst 6182 6148 6181 6564 6562
+ 6178 6305
+ 6193 127
+ 6192 6567
+ 17 6568
+ 6569 6308
= 6570 1
+ 2174 6177
+ 6173 6572
+ 1 6573
+ 5 6574
+ 2653 6568
+ 6191 6576
+ 5 6577
+ 17 6578
= 6579 1
+ 5 6573
+ 1 6581
+ 17 6577
+ 5 6583
= 6584 8
= 6583 1
+ 5 6572
+ 6173 6587
+ 17 6576
+ 6191 6589
= 6590 6211
+ 17 6218
+ 2653 25
= 6592 6593
+ 5 113
= 6246 6595
all 6596
spec 34 5 1051
spec 6597 2174 6598
spec 6594 6177 6599
refl 6588
law 6601
subst 6591 6587 6179 6600 6602
+ 17 6211
+ 6191 25
= 6604 6605
spec 6597 6173 6598
spec 6606 6572 6607
subst 6586 6588 6180 6603 6608
refl 6582
law 6610
subst 6585 6581 6180 6609 6611
spec 6597 1 6598
spec 32 6573 6613
subst 6580 6582 6181 6612 6614
+ 6177 6305
+ 5 6616
+ 6568 6308
+ 17 6618
= 6619 25
= 6618 1
+ 2174 6176
+ 6173 6622
+ 1 6623
+ 6174 6624
+ 2653 6567
+ 6191 6626
+ 5 6627
+ 6192 6628
= 6629 1
+ 6174 6623
+ 1 6631
+ 6192 6627
+ 5 6633
= 6634 8
= 6633 1
+ 6174 6622
+ 6173 6637
+ 6192 6626
+ 6191 6639
= 6640 6211
+ 6192 6218
+ 6192 1
+ 2653 6643
= 6642 6644
+ 6231 1
+ 5 6646
= 6234 6647
all 6648
spec 34 6174 1051
spec 6649 2174 6650
spec 6645 6176 6651
refl 6638
law 6653
subst 6641 6637 6572 6652 6654
+ 6192 6211
+ 6191 6643
= 6656 6657
spec 6649 6173 6650
spec 6658 6622 6659
subst 6636 6638 6573 6655 6660
refl 6632
law 6662
subst 6635 6631 6573 6661 6663
+ 6192 8
+ 5 6643
= 6665 6666
spec 6649 1 6650
spec 6667 6623 6668
subst 6630 6632 6574 6664 6669
+ 6176 6305
+ 6174 6671
+ 6567 6308
+ 6192 6673
= 6674 6643
= 6673 1
+ 2174 112
+ 6173 6677
+ 1 6678
+ 6175 6679
+ 2653 127
+ 6191 6681
+ 5 6682
+ 6193 6683
= 6684 1
+ 6175 6678
+ 1 6686
+ 6193 6682
+ 5 6688
= 6689 8
= 6688 1
+ 6175 6677
+ 6173 6692
+ 6193 6681
+ 6191 6694
= 6695 6211
+ 6193 6218
+ 2653 6227
= 6697 6698
* 112 519
+ 6700 8
+ 6700 1
+ 5 6702
= 6701 6703
all 6704
spec 34 6175 1051
spec 6705 2174 6706
spec 6699 112 6707
refl 6693
law 6709
subst 6696 6692 6622 6708 6710
+ 6193 6211
+ 6191 6227
= 6712 6713
spec 6705 6173 6706
spec 6714 6677 6715
subst 6691 6693 6623 6711 6716
refl 6687
law 6718
subst 6690 6686 6623 6717 6719
+ 6193 8
+ 5 6227
= 6721 6722
spec 6705 1 6706
spec 6723 6678 6724
subst 6685 6687 6624 6720 6725
+ 112 6305
+ 6175 6727
+ 127 6308
+ 6193 6729
= 6730 6227
= 6729 1
+ 112 6304
+ 1 6733
+ 127 6307
+ 5 6735
= 6736 8
= 6735 1
+ 112 2174
+ 6173 6739
+ 127 2653
+ 6191 6741
= 6742 6211
= 128 2097
spec 15 112 1051
spec 6744 2174 6745
refl 6740
law 6747
subst 6743 6739 6677 6746 6748
+ 127 6211
+ 6191 128
= 6750 6751
+ 364 8
+ 5 1966
= 6753 6754
all 6755
spec 34 112 1051
spec 6756 6173 6757
spec 6752 2174 6758
subst 6738 6740 6678 6749 6759
refl 6734
law 6761
subst 6737 6733 6678 6760 6762
+ 127 8
+ 5 128
= 6764 6765
spec 6756 1 6757
spec 6766 6304 6767
subst 6732 6734 6679 6763 6768
refl 6728
law 6770
subst 6731 6727 6679 6769 6771
+ 6567 1
+ 6193 128
= 6773 6774
+ 6700 5
+ 6776 1
= 6777 6701
all 6778
spec 23 6175 1051
spec 6779 112 6780
spec 6775 6305 6781
subst 6676 6728 6680 6772 6782
subst 6676 6680 6624 6726 6783
refl 6672
law 6785
subst 6675 6671 6624 6784 6786
+ 6568 1
+ 6192 6773
= 6788 6789
spec 6236 6176 6237
spec 6790 6305 6791
subst 6621 6672 6625 6787 6792
subst 6621 6625 6574 6670 6793
refl 6617
law 6795
subst 6620 6616 6574 6794 6796
+ 6569 1
+ 17 6788
= 6798 6799
spec 6248 6177 6249
spec 6800 6305 6801
subst 6571 6617 6575 6797 6802
subst 6571 6575 6181 6615 6803
+ 6178 4946
+ 6569 6164
= 6806 6798
= 6164 1
* 6297 1
* 6301 5
= 6810 1
* 6296 1
+ 55 6812
* 51 5
* 6300 5
+ 6814 6815
= 6816 1
+ 1 6812
+ 5 6815
= 6819 8
= 6815 1
* 6172 1
+ 6822 1260
* 6190 5
+ 6824 1137
= 6825 1
+ 6173 1260
+ 6191 1137
= 6828 6211
= 1290 6516
spec 66 364 1051
spec 6830 1 6831
refl 6827
law 6833
subst 6829 1260 2174 6832 6834
+ 1 1137
= 6825 6836
= 6824 1
* 127 2174
* 364 2653
= 6840 1
* 1222 364
* 6175 1
* 5 1260
= 6843 6844
spec 86 1 1051
spec 85 127 6846
spec 6845 364 6847
* 1025 364
* 1097 512
= 6850 6516
= 1260 2174
spec 66 127 1051
spec 6852 1 6853
refl 6849
law 6855
subst 6851 1025 1222 6854 6856
= 1 6850
* 1097 1
* 364 59
= 6859 6860
* 1137 1
* 512 59
= 6862 6863
all 6864
spec 86 127 1051
spec 6865 1 6866
spec 6861 364 6867
subst 6858 6849 6839 6868 6856
subst 6841 6849 6842 6857 6869
subst 6841 6842 6173 6848 6870
* 127 1260
* 364 1137
= 6873 1260
refl 6872
law 6875
subst 6874 1260 2174 6832 6876
* 6190 1
* 364 1290
= 6878 6879
spec 6865 364 6866
spec 6880 1 6881
subst 6838 6872 6839 6877 6882
subst 6838 6839 6173 6871 6883
refl 6823
law 6885
subst 6837 6822 6173 6884 6886
subst 6826 6827 6304 6835 6887
* 6300 1
+ 6878 1290
= 6889 6890
* 6460 1
* 6230 1
+ 6893 59
= 6892 6894
all 6895
spec 80 6172 1051
spec 6896 364 6897
spec 6891 1 6898
subst 6821 6823 6304 6888 6899
refl 6818
law 6901
subst 6820 6812 6304 6900 6902
+ 1 6815
= 6816 6904
spec 56 1 1051
refl 6813
law 6907
subst 6905 55 1 6906 6908
subst 6817 6818 6305 6903 6909
* 6301 1
+ 55 6889
= 6911 6912
spec 6510 6296 6511
spec 6913 1 6914
subst 6811 6813 6305 6910 6915
= 6164 64
subst 6917 4314 6297 6550 6167
subst 6808 6809 6305 6916 6918
refl 6805
law 6920
subst 6807 4946 6305 6919 6921
+ 1 6164
= 6170 6923
= 6161 1
= 6161 2097
= 6160 1
= 6160 70
refl 6154
law 6929
subst 6928 4314 6297 6550 6930
subst 6927 6331 6185 6377 6931
refl 6155
law 6933
subst 6926 6154 6185 6932 6934
subst 6925 6214 6178 6252 6935
+ 6155 4946
refl 6937
law 6938
subst 6924 6155 6178 6936 6939
subst 6171 6805 6566 6922 6940
subst 6171 6566 6181 6804 6941
subst 6171 6181 6148 6565 6942
subst 6163 4946 17 6169 6943
subst 6153 6155 512 6159 6944
mp 6149 6150 6945
intro 6946
mp 6146 1051 6947
intro 6948
gen 6949
mp 6140 1051 6950
intro 6951
dne 6952
mp 6137 1051 6953
intro 6954
gen 6955
mp 465 6132 6956
intro 6957
dne 6958
mp 479 6126 6959
intro 6960
intro 6961
intro 6962
gen 6963
gen 6964
gen 6965
gen 6966
gen 6967
mp 489 6119 6968
intro 6969
* 666 891
+ 112 6971
= 6972 1
* 5 112
* 1 6974
* 1 1220
* 112 112
* 17 6977
* 1 6978
+ 17 1220
+ 5 6980
+ 6979 6981
+ 6976 6982
+ 6975 6983
+ 64 6984
* 5 891
+ 6986 112
* 6987 561
+ 6988 17
= 1 6989
= 6989 1
+ 6979 6980
+ 6976 6992
+ 6975 6993
+ 64 6994
+ 6995 5
* 5 17
* 17 127
* 5 6998
* 112 127
* 5 7000
* 127 127
* 112 7002
* 5 7003
+ 112 7000
+ 7004 7005
+ 7001 7006
+ 6999 7007
+ 6997 7008
+ 7009 17
= 7010 1
+ 6994 5
+ 64 7012
+ 7008 17
+ 6997 7014
+ 6997 1
= 7015 7016
= 7014 1
+ 6993 5
+ 6975 7019
+ 7007 17
+ 6999 7021
+ 6999 1
= 7022 7023
= 7021 1
+ 6992 5
+ 6976 7026
+ 7006 17
+ 7001 7028
+ 7001 1
= 7029 7030
= 7028 1
+ 6980 5
+ 6979 7033
+ 7005 17
+ 7004 7035
+ 7004 1
= 7036 7037
= 7035 1
+ 5 1220
+ 17 7040
+ 112 25
+ 17 113
= 7042 7043
all 6766
spec 34 17 1051
spec 7045 5 7046
spec 7044 1220 7047
+ 1220 5
+ 17 7049
+ 7000 17
+ 112 7051
= 7052 113
+ 7000 1
+ 1 7000
= 7054 7055
spec 15 1220 1051
spec 7056 5 7057
refl 7050
law 7059
subst 7053 7049 7040 7058 7060
+ 7005 1
+ 112 7054
= 7062 7063
+ 3753 1
= 7065 6764
all 7066
spec 23 17 1051
spec 7067 1220 7068
spec 7064 5 7069
subst 7039 7050 7041 7061 7070
subst 7039 7041 6981 7048 7071
refl 7034
law 7073
subst 7038 7033 6981 7072 7074
+ 7006 1
+ 7004 7062
= 7076 7077
* 364 364
* 127 7079
* 17 7080
+ 7081 5
+ 7082 1
+ 7081 8
= 7083 7084
all 7085
spec 23 6979 1051
spec 7086 6980 7087
spec 7078 5 7088
subst 7032 7034 6982 7075 7089
refl 7027
law 7091
subst 7031 7026 6982 7090 7092
+ 7007 1
+ 7001 7076
= 7094 7095
* 17 6172
+ 7097 5
+ 7098 1
+ 7097 8
= 7099 7100
all 7101
spec 23 6976 1051
spec 7102 6992 7103
spec 7096 5 7104
subst 7025 7027 6983 7093 7105
refl 7020
law 7107
subst 7024 7019 6983 7106 7108
+ 7008 1
+ 6999 7094
= 7110 7111
* 112 364
* 17 7113
+ 7114 5
+ 7115 1
+ 7114 8
= 7116 7117
all 7118
spec 23 6975 1051
spec 7119 6993 7120
spec 7112 5 7121
subst 7018 7020 6984 7109 7122
refl 7013
law 7124
subst 7017 7012 6984 7123 7125
+ 7009 1
+ 6997 7110
= 7127 7128
+ 7049 1
+ 1220 8
= 7130 7131
all 7132
spec 23 64 1051
spec 7133 6994 7134
spec 7129 5 7135
subst 7011 7013 6985 7126 7136
= 6989 42
= 6988 1
+ 6976 17
+ 64 7140
+ 51 112
* 7141 7142
+ 7001 112
+ 6997 7144
* 7145 6489
= 7146 1
+ 64 6975
+ 7148 6993
+ 6997 6999
+ 7150 1
+ 6997 7023
= 7151 7152
spec 7133 6975 7134
spec 7153 6993 7154
* 64 7142
* 7140 7142
+ 7156 7157
* 6997 6489
* 7144 6489
+ 7159 7160
= 7161 1
+ 7148 7157
+ 7150 7160
= 7164 7151
= 7160 1
+ 6976 6979
+ 7167 6980
+ 7001 7004
+ 7169 1
+ 7001 7037
= 7170 7171
spec 7102 6979 7103
spec 7172 6980 7173
* 6976 7142
* 17 7142
+ 7175 7176
* 7001 6489
* 112 6489
+ 7178 7179
= 7180 1
+ 7167 7176
+ 7169 7179
= 7183 7170
= 7179 1
+ 6344 1220
* 112 51
+ 7187 7000
= 7188 7055
spec 53 17 1051
refl 7186
law 7191
subst 7189 6344 17 7190 7192
* 112 216
+ 7187 238
= 7194 7195
* 127 8
+ 900 1025
= 7197 7198
all 7199
spec 74 17 1051
spec 7200 51 7201
spec 7196 112 7202
subst 7185 7186 6980 7193 7203
refl 7182
law 7205
subst 7184 7176 6980 7204 7206
+ 1 7179
= 7180 7208
= 7178 1
* 6976 51
* 6976 112
+ 7211 7212
* 7001 51
* 7001 127
+ 7214 7215
= 7216 1
+ 6976 7212
+ 7001 7215
= 7219 7030
= 7215 1
* 1220 112
* 1 7222
* 7000 127
* 5 7224
= 7225 59
* 7000 1
* 112 1025
= 7227 7228
* 900 1
* 127 59
= 7230 7231
all 7232
spec 86 17 1051
spec 7233 112 7234
spec 7229 112 7235
refl 7223
law 7237
subst 7226 7222 6978 7236 7238
* 7001 1
* 5 7227
= 7240 7241
spec 85 1220 6846
spec 7242 112 7243
subst 7221 7223 6979 7239 7244
refl 7218
law 7246
subst 7220 7212 6979 7245 7247
+ 1 7215
= 7216 7249
spec 53 6976 1051
refl 7213
law 7252
subst 7250 7211 6976 7251 7253
subst 7217 7218 7167 7248 7254
* 7001 216
+ 7214 7240
= 7256 7257
* 7097 8
* 7097 5
* 7097 1
+ 7260 7261
= 7259 7262
all 7263
spec 74 6976 1051
spec 7264 51 7265
spec 7258 112 7266
subst 7210 7213 7167 7255 7267
refl 7177
law 7269
subst 7209 7175 7167 7268 7270
subst 7181 7182 7168 7207 7271
* 7144 1
+ 7240 238
= 7273 7274
* 7098 1
+ 7261 59
= 7276 7277
all 7278
spec 80 6976 1051
spec 7279 17 7280
spec 7275 7142 7281
subst 7166 7177 7168 7272 7282
subst 7166 7168 6993 7174 7283
refl 7163
law 7285
subst 7165 7157 6993 7284 7286
+ 1 7160
= 7161 7288
= 7159 1
* 64 51
* 64 112
+ 7291 7292
* 6997 51
* 6997 127
+ 7294 7295
= 7296 1
+ 64 7292
+ 6997 7295
= 7299 7016
* 6997 1
* 5 70
= 7301 7302
spec 85 5 6846
spec 7303 112 7304
refl 7298
law 7306
subst 7300 7292 6975 7305 7307
+ 1 7295
= 7296 7309
spec 53 64 1051
refl 7293
law 7312
subst 7310 7291 64 7311 7313
subst 7297 7298 7148 7308 7314
* 6997 216
+ 7294 7301
= 7316 7317
* 1220 8
* 1220 5
* 1220 1
+ 7320 7321
= 7319 7322
all 7323
spec 74 64 1051
spec 7324 51 7325
spec 7318 112 7326
subst 7290 7293 7148 7315 7327
refl 7158
law 7329
subst 7289 7156 7148 7328 7330
subst 7162 7163 7149 7287 7331
* 7145 1
+ 7301 7273
= 7333 7334
* 7049 1
+ 7321 59
= 7336 7337
all 7338
spec 80 64 1051
spec 7339 7140 7340
spec 7335 7142 7341
subst 7147 7158 7149 7332 7342
subst 7147 7149 6995 7155 7343
* 7141 283
* 7145 561
= 7346 7333
= 561 1
+ 112 51
spec 6744 51 6745
= 1 6519
= 6519 1
+ 112 0
s 7353
= 6526 193
add0 112
law 7356
refl 7354
law 7358
subst 7355 7353 112 7357 7359
addS 112 0
law 7361
subst 7352 7354 283 7360 7362
refl 7349
law 7364
subst 7351 7349 283 7363 7365
subst 7348 7349 7142 7350 7366
refl 7345
law 7368
subst 7347 283 7142 7367 7369
* 1 561
= 6988 7371
= 6987 1
+ 64 6976
+ 7374 17
+ 6997 7001
+ 7376 1
+ 6997 7030
= 7377 7378
spec 7133 6976 7134
spec 7379 17 7380
= 6987 3966
= 6986 1
* 1 7040
* 5 25
+ 6997 59
= 7385 7386
spec 73 5 6395
spec 7387 1220 7388
= 6986 59
= 891 1
= 891 42
refl 445
law 7393
subst 7392 348 1220 1225 7394
subst 7391 7049 7040 7058 7395
refl 448
law 7397
subst 7390 445 7040 7396 7398
subst 7383 7384 7374 7389 7399
refl 449
law 7401
subst 7382 448 7374 7400 7402
subst 7373 7375 7141 7381 7403
refl 450
law 7405
subst 7372 449 7141 7404 7406
subst 7139 7345 7143 7370 7407
subst 7139 7143 6995 7344 7408
refl 451
law 7410
subst 7138 450 6995 7409 7411
subst 6991 6996 6985 7137 7412
subst 6990 451 6985 7413 7411
+ 6979 7040
+ 6976 7415
+ 6975 7416
+ 64 7417
+ 17 7418
+ 17 7000
+ 7004 7420
+ 7001 7421
+ 6999 7422
+ 6997 7423
+ 112 7424
= 7425 1
+ 17 7417
+ 64 7427
+ 112 7423
+ 6997 7429
= 7430 7016
= 7429 1
+ 17 7416
+ 6975 7433
+ 112 7422
+ 6999 7435
= 7436 7023
= 7435 1
+ 17 7415
+ 6976 7439
+ 112 7421
+ 7001 7441
= 7442 7030
= 7441 1
+ 6979 7041
+ 112 7420
+ 7004 7446
= 7447 7037
refl 7445
law 7449
subst 7448 7041 6981 7048 7450
+ 112 7037
+ 7004 113
= 7452 7453
spec 7045 6979 7046
spec 7454 7040 7455
subst 7444 7445 6982 7451 7456
refl 7440
law 7458
subst 7443 7439 6982 7457 7459
+ 112 7030
+ 7001 113
= 7461 7462
spec 7045 6976 7046
spec 7463 7415 7464
subst 7438 7440 6983 7460 7465
refl 7434
law 7467
subst 7437 7433 6983 7466 7468
+ 112 7023
+ 6999 113
= 7470 7471
spec 7045 6975 7046
spec 7472 7416 7473
subst 7432 7434 6984 7469 7474
refl 7428
law 7476
subst 7431 7427 6984 7475 7477
+ 112 7016
+ 6997 113
= 7479 7480
spec 7045 64 7046
spec 7481 7417 7482
subst 7426 7428 6985 7478 7483
= 6972 113
= 6971 1
+ 1 2145
+ 51 7487
* 7488 7040
* 5 127
+ 5 7490
+ 51 7491
* 7492 7420
= 7493 1
+ 6975 7167
+ 64 7495
+ 7040 7496
+ 6999 7169
+ 6997 7498
+ 7420 7499
= 7500 1
+ 6979 1220
+ 6976 7502
+ 6975 7503
+ 64 7504
+ 5 7505
+ 7004 7000
+ 7001 7507
+ 6999 7508
+ 6997 7509
+ 17 7510
= 7511 1
+ 5 7504
+ 64 7513
+ 17 7509
+ 6997 7515
= 7516 7016
= 7515 1
+ 5 7503
+ 6975 7519
+ 17 7508
+ 6999 7521
= 7522 7023
= 7521 1
+ 5 7502
+ 6976 7525
+ 17 7507
+ 7001 7527
= 7528 7030
+ 17 7037
+ 7004 25
= 7530 7531
spec 6597 6979 6598
spec 7532 1220 7533
refl 7526
law 7535
subst 7529 7525 7415 7534 7536
+ 17 7030
+ 7001 25
= 7538 7539
spec 6597 6976 6598
spec 7540 7502 7541
subst 7524 7526 7416 7537 7542
refl 7520
law 7544
subst 7523 7519 7416 7543 7545
+ 17 7023
+ 6999 25
= 7547 7548
spec 6597 6975 6598
spec 7549 7503 7550
subst 7518 7520 7417 7546 7551
refl 7514
law 7553
subst 7517 7513 7417 7552 7554
+ 17 7016
+ 6997 25
= 7556 7557
spec 6597 64 6598
spec 7558 7504 7559
subst 7512 7514 7418 7555 7560
+ 1220 7496
+ 5 7562
+ 7000 7499
+ 17 7564
= 7565 25
= 7564 1
+ 1220 7495
+ 64 7568
+ 7000 7498
+ 6997 7570
= 7571 7016
= 7570 1
+ 1220 7167
+ 6975 7574
+ 7000 7169
+ 6999 7576
= 7577 7023
= 7576 1
+ 1220 6979
+ 6976 7580
+ 7000 7004
+ 7001 7582
= 7583 7030
spec 7056 6979 7057
refl 7581
law 7586
subst 7584 7580 7502 7585 7587
+ 7000 7030
+ 7001 7054
= 7589 7590
+ 6172 8
+ 6172 1
+ 5 7593
= 7592 7594
all 7595
spec 34 1220 1051
spec 7596 6976 7597
spec 7591 6979 7598
subst 7579 7581 7503 7588 7599
refl 7575
law 7601
subst 7578 7574 7503 7600 7602
+ 7000 7023
+ 6999 7054
= 7604 7605
spec 7596 6975 7597
spec 7606 7167 7607
subst 7573 7575 7504 7603 7608
refl 7569
law 7610
subst 7572 7568 7504 7609 7611
+ 7000 7016
+ 6997 7054
= 7613 7614
spec 7596 64 7597
spec 7615 7495 7616
subst 7567 7569 7505 7612 7617
refl 7563
law 7619
subst 7566 7562 7505 7618 7620
+ 7420 1
+ 17 7054
= 7622 7623
spec 6248 1220 6249
spec 7624 7496 7625
subst 7501 7563 7506 7621 7626
subst 7501 7506 7418 7561 7627
* 51 7040
* 7487 7040
+ 7629 7630
* 51 7420
* 7491 7420
+ 7632 7633
= 7634 1
+ 7040 7630
+ 7420 7633
= 7637 7622
= 7633 1
+ 6975 6979
+ 7374 7640
+ 6999 7004
+ 7376 7642
= 7643 1
+ 6976 7640
+ 64 7645
+ 7001 7642
+ 6997 7647
= 7648 7016
+ 7001 7023
+ 6999 7030
= 7650 7651
+ 7097 1
+ 5 7653
= 7100 7654
all 7655
spec 34 6976 1051
spec 7656 6975 7657
spec 7652 6979 7658
refl 7646
law 7660
subst 7649 7645 7495 7659 7661
spec 7379 7640 7380
subst 7644 7646 7496 7662 7663
* 2145 7040
+ 7384 7665
* 5 7420
* 7490 7420
+ 7667 7668
= 7669 1
+ 7374 7665
+ 7376 7668
= 7672 7377
= 7668 1
* 2145 5
* 2145 1220
+ 7675 7676
* 7490 17
* 7490 7000
+ 7678 7679
= 7680 1
+ 6975 7676
+ 6999 7679
= 7683 7023
= 7679 1
* 112 1220
* 1 7686
* 127 7000
* 5 7688
= 7689 59
= 7688 1
* 348 112
* 890 127
= 7693 1222
refl 7692
law 7695
subst 7694 348 1220 1225 7696
= 1 7693
* 890 1
* 127 238
= 7699 7700
all 6861
spec 86 112 1051
spec 7702 17 7703
spec 7701 112 7704
subst 7698 7692 7686 7705 7696
subst 7691 7692 7222 7697 7706
subst 7691 7222 6978 7236 7707
refl 7687
law 7709
subst 7690 7686 6978 7708 7710
* 7490 1
* 5 1025
= 7712 7713
spec 85 112 6846
spec 7714 1220 7715
subst 7685 7687 6979 7711 7716
refl 7682
law 7718
subst 7684 7676 6979 7717 7719
+ 1 7679
= 7680 7721
= 7678 1
* 1 148
* 5 146
= 7725 59
spec 1223 5 1224
refl 7724
law 7728
subst 7726 148 6974 7727 7729
spec 7714 5 7715
subst 7723 7724 6975 7730 7731
refl 7677
law 7733
subst 7722 7675 6975 7732 7734
subst 7681 7682 7640 7720 7735
* 7490 25
+ 7678 7712
= 7737 7738
* 17 364
* 7740 8
* 7740 5
* 7740 1
+ 7742 7743
= 7741 7744
all 7745
spec 74 2145 1051
spec 7746 5 7747
spec 7739 1220 7748
subst 7674 7677 7640 7736 7749
refl 7671
law 7751
subst 7673 7665 7640 7750 7752
+ 1 7668
= 7669 7754
refl 7666
law 7756
subst 7755 7384 7374 7389 7757
subst 7670 7671 7641 7753 7758
* 7491 1
+ 59 7712
= 7760 7761
spec 79 2145 3456
spec 7762 7040 7763
subst 7639 7666 7641 7759 7764
subst 7639 7641 7496 7664 7765
refl 7636
law 7767
subst 7638 7630 7496 7766 7768
+ 1 7633
= 7634 7770
= 7632 1
* 51 1220
+ 6814 7773
* 51 7000
+ 5867 7775
= 7776 1
+ 5 7773
+ 17 7775
= 7779 25
spec 56 1220 1051
refl 7778
law 7782
subst 7780 7773 1220 7781 7783
+ 1 7775
= 7776 7785
spec 56 5 1051
refl 7774
law 7788
subst 7786 6814 5 7787 7789
subst 7777 7778 7040 7784 7790
* 51 25
+ 5867 55
= 7792 7793
* 51 8
+ 6814 55
= 7795 7796
all 7797
spec 74 51 1051
spec 7798 5 7799
spec 7794 1220 7800
subst 7772 7774 7040 7791 7801
refl 7631
law 7803
subst 7771 7629 7040 7802 7804
subst 7635 7636 7497 7769 7805
* 7492 1
+ 55 7760
= 7807 7808
spec 6510 7487 6511
spec 7809 7040 7810
subst 7494 7631 7497 7806 7811
subst 7494 7497 7418 7628 7812
* 7488 445
* 7492 891
= 7815 7807
refl 7814
law 7817
subst 7816 445 7040 7396 7818
* 1 891
= 6971 7820
= 666 1
+ 7487 51
+ 7491 51
= 7824 1
+ 51 2145
+ 1 7826
+ 5 216
+ 51 8
= 7828 7829
spec 34 1 1051
spec 33 51 7831
spec 7830 2145 7832
+ 2145 51
+ 1 7834
+ 7490 51
+ 5 7836
= 7837 8
+ 7490 1
+ 1 7490
= 7839 7840
spec 15 2145 1051
spec 7841 51 7842
refl 7835
law 7844
subst 7838 7834 7826 7843 7845
+ 7491 1
+ 5 7839
= 7847 7848
spec 22 2145 6290
spec 7849 51 7850
subst 7825 7835 7827 7846 7851
subst 7825 7827 7488 7833 7852
s 7487
= 1 7824
+ 7487 0
s 7856
+ 7491 0
s 7858
= 7859 193
add0 7487
law 7861
refl 7857
law 7863
subst 7860 7856 7487 7862 7864
addS 7487 0
law 7866
subst 7825 7857 7854 7865 7867
refl 7823
law 7869
subst 7855 7823 7854 7868 7870
= 666 193
= 568 1
* 7142 1
* 6489 5
= 7875 1
+ 55 238
+ 6814 900
= 7878 1
+ 1 238
+ 5 900
= 7881 8
spec 1223 1 1224
refl 7880
law 7884
subst 7882 238 2145 7883 7885
+ 1 900
= 7878 7887
refl 7877
law 7889
subst 7888 55 1 6906 7890
subst 7879 7880 7487 7886 7891
* 6489 1
+ 55 1025
= 7893 7894
spec 6510 112 6511
spec 7895 1 7896
subst 7876 7877 7487 7892 7897
= 568 64
refl 288
law 7900
subst 7899 283 7142 7367 7901
subst 7873 7874 7487 7898 7902
refl 444
law 7904
subst 7872 288 7487 7903 7905
subst 7822 7854 7823 7871 7906
subst 7822 7823 7488 7853 7907
refl 446
law 7909
subst 7821 444 7488 7908 7910
subst 7486 7814 7489 7819 7911
subst 7486 7489 7418 7813 7912
refl 447
law 7914
subst 7485 446 7418 7913 7915
subst 6973 7419 6985 7484 7916
subst 6973 6985 451 7414 7917
gen 7918
gen 7919
gen 7920
gen 7921
mp 456 6970 7922
intro 7923
imp 423 5699
all 7925
imp 7926 89
all 7927
imp 7928 89
imp 204 7929
all 7930
spec 7930 1 1051
spec 92 1 1051
mp 92 7932 7933
intro 7934
imp 287 5699
all 7936
imp 7937 89
all 7938
imp 7939 89
imp 379 7940
imp 7930 7941
all 7942
= 7 0
imp 7944 89
all 7945
imp 7946 89
imp 7947 434
all 7948
imp 7949 89
all 7950
imp 7951 89
imp 97 7952
ind 7930
s 1988
* 7955 1
* 303 0
s 7957
= 7956 7958
imp 7959 89
all 7960
imp 7961 89
imp 7947 7962
all 7963
spec 7950 0 1051
spec 181 1 1051
imp 97 186
imp 4201 7967
= 665 17
imp 7969 89
all 7970
imp 7971 89
imp 108 2144
imp 7972 7973
all 7974
spec 125 193 1051
spec 7975 0 7976
spec 7968 1 7977
mp 7947 7978 1051
mp 97 7979 1399
mp 180 7966 7980
intro 7981
dne 7982
intro 7983
gen 7984
mp 7964 7965 7985
intro 7986
intro 7987
mp 7953 7954 7988
spec 4905 5 4906
mp 102 7990 4908
mp 379 7991 1051
mp 204 1051 7992
= 7 561
imp 7994 89
all 7995
imp 7996 89
* 766 17
s 7998
= 5709 7999
imp 8000 89
all 8001
imp 8002 89
imp 7997 8003
all 8004
imp 8005 89
all 8006
imp 8007 89
* 384 5
= 8009 5910
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
= 113 112
imp 8016 89
all 8017
imp 8018 89
* 514 5
= 8020 5921
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 925 8027
imp 5856 8028
imp 4343 8029
imp 1077 8030
imp 1979 4386
imp 229 8032
all 8033
* 685 5
s 5953
= 8035 8036
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 379 8043
imp 4475 8044
imp 8034 8045
imp 1117 8046
all 8047
= 216 519
imp 8049 89
all 8050
imp 8051 89
= 59 690
imp 8053 89
all 8054
imp 8055 89
imp 363 8056
imp 229 8057
all 8058
* 3631 5
* 4567 1
s 8061
= 8060 8062
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 379 8069
imp 375 8070
imp 8059 8071
imp 8052 8072
all 8073
all 8074
spec 400 112 1051
spec 8075 17 8076
spec 8048 17 8077
spec 8031 5 8078
mp 359 8079 1051
mp 371 8080 1051
spec 92 17 1051
mp 8019 8081 8082
mp 972 8083 1051
= 7 563
imp 8085 89
all 8086
imp 8087 89
* 2221 17
s 8089
= 6087 8090
imp 8091 89
all 8092
imp 8093 89
imp 8088 8094
all 8095
imp 8096 89
all 8097
imp 8098 89
= 7 1494
imp 8100 89
all 8101
imp 8102 89
* 4666 1
* 2254 17
s 8105
= 8104 8106
imp 8107 89
all 8108
imp 8109 89
imp 8103 8110
all 8111
imp 8112 89
all 8113
imp 8114 89
* 127 8090
+ 8116 17
* 2221 8117
s 8118
= 6087 8119
imp 8120 89
all 8121
imp 8122 89
imp 8088 8123
all 8124
* 17 5910
+ 8126 1
spec 8113 8127 1051
* 3631 1
= 8129 5
imp 8130 89
all 8131
imp 8132 89
s 6164
* 5758 8134
* 112 8134
+ 8136 5
* 766 8137
s 8138
= 1 8119
* 2221 1
s 8141
* 127 8142
+ 8143 1
* 2221 8144
s 8145
* 6061 8142
= 8146 8147
* 2254 1
s 8149
* 5 8150
+ 8151 1
* 2254 8152
s 8153
* 2254 5
s 8155
* 8156 8150
= 8154 8157
all 8158
spec 411 766 1051
spec 8159 112 8160
spec 8148 5 8161
refl 8139
law 8163
subst 8140 8139 8135 8162 8164
= 1 127
imp 8166 89
* 6061 8090
= 6087 8168
imp 8169 89
all 8170
imp 8171 89
* 2254 364
s 8173
= 8129 8174
imp 8175 89
all 8176
imp 8177 89
* 8174 5
= 8129 8179
imp 8180 89
all 8181
imp 8182 89
imp 8178 8183
= 6013 17
imp 8185 89
all 8186
imp 8187 89
= 6013 69
imp 8189 89
all 8190
imp 8191 89
imp 8188 8192
all 8193
* 193 512
s 8195
spec 249 8196 1051
spec 8194 5758 8197
spec 8184 8134 8198
= 8104 8174
imp 8200 89
all 8201
imp 8202 89
imp 1081 8203
spec 8204 1 1051
spec 209 127 5647
spec 252 1 1051
spec 251 127 8207
mp 8088 8208 1051
mp 3671 8206 8209
mp 8167 8210 1051
mp 899 8205 8211
mp 6091 8199 8212
mp 8172 1051 8213
intro 8214
* 2254 112
s 8216
* 8174 8217
= 8104 8218
imp 8219 89
all 8220
imp 8221 89
subst 1701 1 127 1051 1710
* 1494 690
s 8224
* 8225 1
= 8226 5
imp 8227 89
all 8228
imp 8229 89
* 8134 5758
= 1 8168
* 6061 1
* 1 6061
= 8233 8234
spec 66 5758 1051
spec 8235 8134 8236
refl 8135
law 8238
subst 8232 8135 8231 8237 8239
* 563 519
s 8241
* 8242 1
= 8243 8090
imp 8244 89
all 8245
imp 8246 89
= 8226 8217
imp 8248 89
all 8249
imp 8250 89
* 8217 5
= 8226 8252
imp 8253 89
all 8254
imp 8255 89
imp 8251 8256
* 2074 723
s 8258
* 8259 1
= 8260 17
imp 8261 89
all 8262
imp 8263 89
= 8260 69
imp 8265 89
all 8266
imp 8267 89
imp 8264 8268
all 8269
* 561 512
s 8271
spec 249 8272 1051
spec 8270 8134 8273
spec 8257 5758 8274
* 8272 17
= 8276 8134
spec 8245 17 1051
mp 8277 8278 1051
intro 8279
mp 8247 8275 8280
subst 8230 8231 8135 8240 8281
subst 8222 127 1 8223 8282
mp 8172 1051 8283
intro 8284
mp 8167 8215 8285
intro 8286
dne 8287
subst 8133 8135 8139 8165 8288
intro 8289
gen 8290
mp 8125 8128 8291
intro 8292
mp 8115 1051 8293
intro 8294
gen 8295
mp 8012 1051 8296
intro 8297
dne 8298
mp 8099 1051 8299
intro 8300
gen 8301
mp 8015 8084 8302
intro 8303
dne 8304
mp 8008 1051 8305
intro 8306
gen 8307
mp 7928 7993 8308
intro 8309
dne 8310
intro 8311
intro 8312
gen 8313
mp 7943 7989 8314
mp 7931 7935 8315
intro 8316
intro 8317
gen 8318
gen 8319
mp 443 7924 8320
intro 8321
s 148
* 17 8323
+ 8324 5
* 112 8325
s 8326
= 8327 1
* 17 17
* 5 8329
* 1 8330
+ 870 6997
+ 8331 8332
+ 51 8333
s 348
* 8335 8323
= 1 8336
= 8336 1
+ 51 6997
+ 51 870
* 8339 8340
+ 51 1220
+ 51 6974
* 8342 8343
= 8344 1
+ 8331 6997
+ 8340 8346
* 5 6978
+ 8348 1220
+ 8343 8349
= 8350 1
+ 870 8346
+ 51 8352
+ 6974 8349
+ 51 8354
= 8355 216
+ 8348 1
+ 6974 8357
+ 6974 1
+ 8348 8359
= 8358 8360
+ 6998 8
+ 6998 1
+ 5 8363
= 8362 8364
all 8365
spec 34 870 1051
spec 8366 8331 8367
spec 8361 6997 8368
refl 8353
law 8370
subst 8356 8352 8333 8369 8371
+ 8343 1
+ 51 8359
= 8373 8374
+ 6506 1
= 8376 7829
all 8377
spec 23 51 1051
spec 8378 870 8379
spec 8375 8346 8380
subst 8351 8353 8334 8372 8381
* 51 8340
* 6997 8340
+ 8383 8384
* 51 8343
* 1220 8343
+ 8386 8387
= 8388 1
+ 8340 8384
+ 8343 8387
= 8391 8373
= 8387 1
+ 6997 8331
+ 1220 1
+ 1 1220
= 8395 8396
spec 15 6997 1051
spec 8397 8331 8398
* 6997 870
+ 7294 8400
* 1220 51
* 1220 6974
+ 8402 8403
= 8404 1
+ 6997 8400
+ 1220 8403
= 8407 8395
= 8403 1
* 1 8329
* 5 8410
* 5 6977
* 17 8412
= 8413 1
* 64 8329
spec 7303 8329 7304
* 59 8329
* 69 6977
* 1 6977
= 8418 8419
= 70 870
spec 66 5 1051
spec 8421 1 8422
refl 8417
law 8424
subst 8420 59 64 8423 8425
= 1 8418
spec 3445 1 3446
spec 84 8329 8428
subst 8427 8417 8411 8429 8425
subst 8414 8417 8415 8426 8430
subst 8414 8415 8331 8416 8431
* 17 870
* 5 8433
* 112 6974
* 17 8435
= 8436 70
= 8435 1
* 870 17
* 6974 1
* 5 238
= 8440 8441
spec 85 17 6846
spec 8442 17 8443
* 70 17
* 148 112
= 8446 2145
= 238 2145
spec 66 17 1051
spec 8448 1 8449
refl 8445
law 8451
subst 8447 70 870 8450 8452
= 1 8446
spec 7233 1 7234
spec 3444 17 8455
subst 8454 8445 8433 8456 8452
subst 8438 8445 8439 8453 8457
subst 8438 8439 8410 8444 8458
refl 8434
law 8460
subst 8437 8433 8410 8459 8461
* 17 238
= 7321 8463
spec 3445 17 3446
spec 8464 870 8465
subst 8409 8434 8411 8462 8466
subst 8409 8411 8331 8432 8467
refl 8406
law 8469
subst 8408 8400 8331 8468 8470
+ 1 8403
= 8404 8472
spec 53 6997 1051
refl 8401
law 8475
subst 8473 7294 6997 8474 8476
subst 8405 8406 8394 8471 8477
* 1220 216
+ 8402 7321
= 8479 8480
* 7000 8
* 7000 5
+ 8483 7227
= 8482 8484
all 8485
spec 74 6997 1051
spec 8486 51 8487
spec 8481 870 8488
subst 8393 8401 8394 8478 8489
subst 8393 8394 8346 8399 8490
refl 8390
law 8492
subst 8392 8384 8346 8491 8493
+ 1 8387
= 8388 8495
= 8386 1
* 51 51
* 51 870
+ 8498 8499
* 51 6974
+ 8498 8501
= 8502 1
+ 51 8499
+ 51 8501
= 8505 216
spec 56 870 1051
refl 8504
law 8508
subst 8506 8499 870 8507 8509
+ 1 8501
= 8502 8511
spec 56 51 1051
refl 8500
law 8514
subst 8512 8498 51 8513 8515
subst 8503 8504 8340 8510 8516
* 51 216
+ 8498 55
= 8518 8519
spec 7798 51 7799
spec 8520 870 8521
subst 8497 8500 8340 8517 8522
refl 8385
law 8524
subst 8496 8383 8340 8523 8525
subst 8389 8390 8347 8494 8526
* 8342 1
+ 55 7321
= 8528 8529
spec 6510 6997 6511
spec 8530 8340 8531
subst 8345 8385 8347 8527 8532
subst 8345 8347 8334 8382 8533
* 8339 402
* 8342 8323
= 8536 8528
= 8323 1
+ 870 51
+ 1 6974
= 8359 8540
spec 15 870 1051
spec 8541 51 8542
s 870
+ 6974 51
= 1 8545
= 8545 1
+ 870 0
s 8548
+ 6974 0
s 8550
= 8551 193
add0 870
law 8553
refl 8549
law 8555
subst 8552 8548 870 8554 8556
addS 870 0
law 8558
subst 8547 8549 8544 8557 8559
refl 8539
law 8561
subst 8546 8539 8544 8560 8562
= 8323 193
refl 402
law 8565
subst 8564 70 870 8450 8566
subst 8538 8544 8539 8563 8567
subst 8538 8539 8340 8543 8568
refl 8535
law 8570
subst 8537 402 8340 8569 8571
* 1 8323
= 8336 8573
= 8335 1
+ 6997 51
spec 8397 51 8398
s 6997
+ 1220 51
= 1 8579
= 8579 1
+ 6997 0
s 8582
s 1229
= 8584 193
add0 6997
law 8586
refl 8583
law 8588
subst 8585 8582 6997 8587 8589
addS 6997 0
law 8591
subst 8581 8583 8578 8590 8592
refl 8576
law 8594
subst 8580 8576 8578 8593 8595
= 8335 193
spec 8448 5 8449
refl 407
law 8599
subst 8597 69 6997 8598 8600
subst 8575 8578 8576 8596 8601
subst 8575 8576 8339 8577 8602
refl 408
law 8604
subst 8574 407 8339 8603 8605
subst 8338 8535 8341 8572 8606
subst 8338 8341 8334 8534 8607
subst 8337 408 8334 8608 8605
+ 8333 51
+ 6974 1220
+ 8348 8611
+ 8612 51
= 8613 1
+ 51 8332
+ 8331 8615
+ 8348 216
+ 51 8357
= 8617 8618
* 17 7003
+ 8620 8
+ 8620 1
+ 5 8622
= 8621 8623
all 8624
spec 34 8331 1051
spec 8625 51 8626
spec 8619 8332 8627
+ 8332 51
+ 8331 8629
+ 8611 51
+ 8348 8631
= 8632 8357
= 8631 1
+ 870 8339
+ 6974 216
= 8636 8374
spec 8366 51 8367
spec 8637 6997 8638
+ 870 8576
+ 6974 8579
= 8641 8359
refl 8640
law 8643
subst 8642 8576 8339 8577 8644
+ 8611 1
+ 6974 8395
= 8646 8647
+ 6998 5
+ 8649 1
= 8650 8362
all 8651
spec 23 870 1051
spec 8652 6997 8653
spec 8648 51 8654
subst 8634 8640 8635 8645 8655
subst 8634 8635 8615 8639 8656
refl 8630
law 8658
subst 8633 8629 8615 8657 8659
+ 8612 1
+ 8348 8646
= 8661 8662
+ 8620 5
+ 8664 1
= 8665 8621
all 8666
spec 23 8331 1051
spec 8667 8332 8668
spec 8663 51 8669
subst 8614 8630 8616 8660 8670
subst 8614 8616 8334 8628 8671
s 8333
= 1 8613
+ 8333 0
s 8675
+ 8612 0
s 8677
= 8678 193
add0 8333
law 8680
refl 8676
law 8682
subst 8679 8675 8333 8681 8683
addS 8333 0
law 8685
subst 8614 8676 8673 8684 8686
refl 8610
law 8688
subst 8674 8610 8673 8687 8689
= 8327 193
= 8326 1
* 1 6997
+ 8693 5
+ 1 8694
* 17 8695
* 5 1220
+ 8697 17
+ 5 8698
* 112 8699
= 8700 1
* 17 8694
+ 70 8702
* 112 8698
+ 148 8704
= 8705 1
+ 870 8702
+ 6974 8704
= 8708 8359
= 8704 1
* 17 8693
+ 8711 69
* 112 8697
+ 8713 348
= 8714 1
+ 8331 69
+ 8348 348
= 8717 8357
refl 8716
law 8719
subst 8718 69 6997 8598 8720
+ 1 348
= 8714 8722
= 8713 1
* 17 6997
* 1 8725
* 5 7686
= 8727 59
= 7686 1
* 6997 17
spec 8464 17 8465
* 69 17
= 7692 2145
refl 8732
law 8734
subst 8733 69 6997 8598 8735
= 1 7692
* 348 1
* 112 70
= 8738 8739
spec 7233 5 7234
spec 8740 17 8741
subst 8737 8732 8725 8742 8735
subst 8729 8732 8730 8736 8743
subst 8729 8730 8330 8731 8744
refl 8726
law 8746
subst 8728 8725 8330 8745 8747
* 870 6997
spec 8442 6997 8443
* 70 6997
* 148 1220
= 8752 6976
refl 8751
law 8754
subst 8753 70 870 8450 8755
= 1 8752
spec 3444 6997 8455
subst 8757 8751 8711 8758 8755
subst 8724 8751 8749 8756 8759
subst 8724 8749 8726 8750 8760
subst 8724 8726 8331 8748 8761
refl 8712
law 8763
subst 8723 8711 8331 8762 8764
subst 8715 8716 8346 8721 8765
+ 8697 1
* 112 8767
+ 8713 238
= 8768 8769
spec 7200 8693 7201
spec 8770 5 8771
subst 8710 8712 8346 8766 8772
refl 8707
law 8774
subst 8709 8702 8346 8773 8775
+ 1 8704
= 8705 8777
refl 8703
law 8779
subst 8778 70 870 8450 8780
subst 8706 8707 8352 8776 8781
spec 7200 1 7201
spec 6357 8694 8783
subst 8701 8703 8352 8782 8784
subst 8701 8352 8333 8369 8785
= 8326 238
= 8325 1
+ 8694 1
+ 8698 5
= 8790 1
+ 8693 13
+ 8697 8
+ 5 8767
= 8793 8794
* 17 7000
+ 8796 8
+ 8796 1
+ 5 8798
= 8797 8799
all 8800
spec 34 8693 1051
spec 8801 1 8802
spec 8795 5 8803
+ 8693 8
+ 8697 18
= 8806 8767
refl 8805
law 8808
subst 8807 8 13 6555 8809
+ 8698 1
+ 8697 25
= 8811 8812
+ 8796 5
+ 8814 1
= 8815 8797
all 8816
spec 23 8693 1051
spec 8817 5 8818
spec 8813 1 8819
subst 8791 8805 8792 8810 8820
subst 8791 8792 8695 8804 8821
= 8325 13
= 8324 1
* 5 8340
* 17 8343
= 8826 1
+ 5 8693
spec 5673 8693 5674
* 5 870
+ 6341 8830
* 17 6974
+ 6344 8832
= 8833 1
+ 5 8830
+ 17 8832
= 8836 25
= 8832 1
* 64 17
spec 7303 17 7304
* 59 17
* 69 112
= 8842 2145
refl 8841
law 8844
subst 8843 59 64 8423 8845
= 1 8842
spec 84 17 8428
subst 8847 8841 8830 8848 8845
subst 8838 8841 8839 8846 8849
subst 8838 8839 8693 8840 8850
refl 8835
law 8852
subst 8837 8830 8693 8851 8853
+ 1 8832
= 8833 8855
refl 8831
law 8857
subst 8856 6341 5 6367 8858
subst 8834 8835 8828 8854 8859
spec 6374 870 6375
subst 8827 8831 8828 8860 8861
subst 8827 8828 8694 8829 8862
= 8324 70
refl 403
law 8865
subst 8864 402 8340 8569 8866
subst 8824 8825 8694 8863 8867
refl 404
law 8869
subst 8823 403 8694 8868 8870
subst 8788 8789 8695 8822 8871
refl 405
law 8873
subst 8787 404 8695 8872 8874
subst 8692 8696 8333 8786 8875
refl 406
law 8877
subst 8691 405 8333 8876 8878
subst 8328 8673 8610 8690 8879
subst 8328 8610 8334 8672 8880
subst 8328 8334 408 8609 8881
gen 8882
gen 8883
gen 8884
mp 412 8322 8885
intro 8886
* 4033 5
* 8272 1
s 8889
= 8888 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
= 58 364
imp 8898 89
all 8899
spec 4342 193 1051
spec 220 1 1051
mp 220 8901 8902
= 113 127
imp 8904 89
all 8905
imp 8906 89
imp 635 186
imp 1450 8908
spec 7975 17 7976
spec 8909 112 8910
+ 193 5
= 8912 17
spec 421 5 1051
+ 6 17
= 8915 1
+ 51 13
+ 168 5
= 1 8918
= 8918 1
+ 51 17
+ 8921 5
= 8922 1
+ 51 18
= 8924 216
refl 7829
law 8926
subst 8925 8 13 6555 8927
+ 8921 1
+ 51 25
= 8929 8930
spec 8378 5 8379
spec 8931 1 8932
subst 8923 7829 8917 8928 8933
= 8918 13
= 168 1
+ 5 51
spec 5673 51 5674
+ 17 51
= 1 8939
= 8939 1
+ 5 0
s 8942
+ 17 0
s 8944
= 8945 193
add0 5
law 8947
refl 8943
law 8949
subst 8946 8942 5 8948 8950
addS 5 0
law 8952
subst 8941 8943 6 8951 8953
refl 8937
law 8955
subst 8940 8937 6 8954 8956
subst 8936 8937 6506 8938 8957
refl 7
law 8959
subst 8935 6 6506 8958 8960
subst 8920 8376 8917 8934 8961
subst 8919 7 8917 8962 8960
+ 216 5
spec 8378 1 8379
spec 8377 5 8965
= 8915 42
= 6 1
+ 1 51
spec 15 1 1051
spec 14 51 8970
= 1 8937
= 8937 1
s 1232
= 8943 193
add0 1
law 8976
refl 8974
law 8978
subst 8975 1232 1 8977 8979
addS 1 0
law 8981
subst 8973 8974 193 8980 8982
refl 8969
law 8984
subst 8972 8969 193 8983 8985
subst 8968 8969 216 8971 8986
refl 8912
law 8988
subst 8967 193 216 8987 8989
subst 8916 8964 8917 8966 8990
subst 8916 8917 7 8963 8991
subst 8916 7 17 1051 8992
mp 8913 8914 8993
intro 8994
mp 423 8911 8995
mp 8907 8996 1051
mp 925 8903 8997
* 4501 5
s 8243
= 8999 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
* 4033 1
* 4032 4032
* 4032 9009
s 9010
= 9008 9011
imp 9012 89
all 9013
= 216 4032
imp 9015 89
all 9016
imp 9017 89
spec 346 380 1051
= 216 568
imp 9020 89
all 9021
imp 9022 89
imp 229 9023
imp 1923 9024
spec 236 168 1051
spec 9025 364 9026
mp 1919 9027 5888
mp 1117 9028 1051
mp 9018 9019 9029
* 751 5
s 8226
= 9031 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
* 561 17
* 561 4500
* 9040 9041
+ 9042 5
* 4501 9043
= 9044 9000
imp 9045 89
all 9046
imp 9047 89
* 283 4032
* 2014 9049
+ 9050 1
spec 9037 9051 1051
* 4033 9051
* 8272 9050
s 9054
= 9053 9055
spec 9046 9050 1051
= 9044 1
* 4033 9050
+ 9059 9008
* 4501 9042
+ 9061 8999
= 9062 1
+ 9059 9011
* 4500 4500
* 4500 9065
s 9066
+ 9061 9067
= 9068 1
* 513 9050
s 9070
+ 9059 9071
* 4390 9042
s 9073
+ 9061 9074
= 9075 1
+ 4033 513
* 9077 9050
s 9078
+ 4501 4390
* 9080 9042
s 9081
* 1 9042
s 9083
= 9082 9084
= 1 8242
= 8242 1
+ 283 168
* 9088 512
s 9089
+ 561 283
* 9091 519
s 9092
= 9093 1
+ 4032 513
s 9095
= 1 9080
+ 4501 1
+ 4500 1
s 9099
= 9098 9100
spec 11 4032 1051
spec 9101 513 9102
refl 9077
law 9104
subst 9097 9077 9096 9103 9105
= 9093 193
* 9091 1
+ 571 288
= 9108 9109
+ 563 5
* 9111 1
+ 5121 59
= 9112 9113
all 9114
spec 80 283 1051
spec 9115 168 9116
spec 9110 512 9117
refl 9090
law 9119
subst 9107 9089 9095 9118 9120
subst 9094 9096 9077 9106 9121
* 1 519
s 9123
= 8242 9124
+ 283 17
s 9126
= 1 9091
addS 283 17
law 9129
refl 9088
law 9131
subst 9128 9088 9127 9130 9132
= 563 193
+ 561 112
= 1 9135
refl 9126
law 9137
subst 9136 9126 127 1051 9138
refl 561
law 9140
subst 9134 127 9126 9139 9141
subst 6518 9127 9088 9133 9142
refl 8272
law 9144
subst 9125 561 9088 9143 9145
subst 9087 9090 9077 9122 9146
subst 9086 8272 9077 9147 9145
refl 9079
law 9149
subst 9085 9077 8272 9148 9150
+ 9059 9070
s 9152
+ 9061 9073
s 9154
= 9155 193
= 1 9081
* 9080 1
* 4501 1
* 4390 1
+ 9159 9160
= 9158 9161
+ 751 5
* 9163 1
* 751 1
+ 9165 59
= 9164 9166
all 9167
spec 80 4033 1051
spec 9168 513 9169
spec 9162 9050 9170
refl 9078
law 9172
subst 9157 9078 9152 9171 9173
refl 9153
law 9175
subst 9156 9152 9078 9174 9176
addS 9059 9070
law 9178
subst 9076 9153 9079 9177 9179
subst 9076 9079 9055 9151 9180
+ 9061 193
= 9068 9182
= 1 9073
= 9073 1
* 168 2014
* 512 9049
* 9186 9187
* 519 9041
* 1 9189
= 9190 9066
* 283 9040
= 1 9192
= 9192 1
* 283 2000
* 283 17
* 561 9196
= 9197 571
refl 9195
law 9199
subst 9198 2000 512 1051 9200
+ 8697 6974
+ 6997 9202
+ 5 9203
= 1 9197
= 9197 1
+ 5 6997
* 7142 9207
* 6489 6980
= 9209 1
+ 9207 9202
+ 6980 1
+ 17 8395
= 9212 9213
spec 6248 6997 6249
spec 9214 9202 9215
* 51 9207
* 112 9207
+ 9217 9218
* 51 6980
* 127 6980
+ 9220 9221
= 9222 1
+ 9207 9218
+ 6980 9221
= 9225 9212
= 9221 1
+ 6974 8697
+ 1 6998
= 8363 9229
spec 15 6974 1051
spec 9230 8697 9231
* 112 6997
+ 148 9233
* 127 1220
+ 146 9235
= 9236 1
+ 6974 9233
+ 6998 9235
= 9239 8363
= 9235 1
* 5 348
* 17 890
= 9243 70
refl 9242
law 9245
subst 9244 348 1220 1225 9246
* 6974 17
* 6998 1
* 17 1025
= 9249 9250
spec 3445 112 3446
spec 9251 17 9252
* 148 17
* 146 112
= 9255 2145
refl 9254
law 9257
subst 9256 148 6974 7727 9258
= 1 9255
* 146 1
* 127 70
= 9261 9262
spec 7702 5 7703
spec 9263 17 9264
subst 9260 9254 9233 9265 9258
subst 9241 9254 9248 9259 9266
subst 9241 9248 9242 9253 9267
subst 9241 9242 8697 9247 9268
refl 9238
law 9270
subst 9240 9233 8697 9269 9271
+ 1 9235
= 9236 9273
refl 9234
law 9275
subst 9274 148 6974 7727 9276
subst 9237 9238 9228 9272 9277
* 127 25
+ 146 1025
= 9279 9280
* 364 8
+ 1097 1260
= 9282 9283
all 9284
spec 74 112 1051
spec 9285 5 9286
spec 9281 6997 9287
subst 9227 9234 9228 9278 9288
subst 9227 9228 9202 9232 9289
refl 9224
law 9291
subst 9226 9218 9202 9290 9292
+ 1 9221
= 9222 9294
= 9220 1
* 51 6997
+ 6814 9297
+ 5867 7773
= 9299 1
+ 5 9297
+ 17 7773
= 9302 25
spec 56 6997 1051
refl 9301
law 9305
subst 9303 9297 6997 9304 9306
+ 1 7773
= 9299 9308
refl 9298
law 9310
subst 9309 6814 5 7787 9311
subst 9300 9301 9207 9307 9312
spec 7794 6997 7800
subst 9296 9298 9207 9313 9314
refl 9219
law 9316
subst 9295 9217 9207 9315 9317
subst 9223 9224 9211 9293 9318
spec 7895 9207 7896
subst 9210 9219 9211 9319 9320
subst 9210 9211 9204 9216 9321
* 7142 2000
* 6489 9196
= 9324 7893
= 9196 1
* 8921 5
* 7142 17
= 9328 1
+ 6814 69
+ 5867 348
= 9331 1
+ 5 69
+ 17 348
= 9334 25
refl 9333
law 9336
subst 9335 69 6997 8598 9337
= 9331 8722
refl 9330
law 9340
subst 9339 6814 5 7787 9341
subst 9332 9333 9207 9338 9342
= 7874 7877
spec 6510 17 6511
spec 9344 5 9345
subst 9329 9330 9207 9343 9346
= 9196 870
= 283 1
spec 3967 51 3968
= 1 7349
= 7349 1
= 7354 193
add0 17
law 9354
refl 8945
law 9356
subst 9353 8944 17 9355 9357
addS 17 0
law 9359
subst 9352 8945 168 9358 9360
refl 8939
law 9362
subst 9351 8939 168 9361 9363
subst 9349 8939 8921 9350 9364
refl 2000
law 9366
subst 9348 168 8921 9365 9367
subst 9326 9327 9207 9347 9368
refl 9323
law 9370
subst 9325 2000 9207 9369 9371
* 1 9196
= 9197 9373
subst 9374 283 7142 7367 9200
subst 9206 9323 9208 9372 9375
subst 9206 9208 9204 9322 9376
subst 9205 9195 9204 9377 9200
+ 5 6974
* 8921 9379
+ 17 6998
* 7142 9381
= 9382 1
+ 6997 8697
+ 9379 9384
+ 1220 8796
+ 9381 9386
= 9387 1
+ 6974 9384
+ 5 9389
+ 6998 9386
+ 17 9391
= 9392 25
= 9391 1
+ 6997 9228
+ 6998 8796
+ 1220 9396
= 9397 8395
refl 9395
law 9399
subst 9398 9228 9202 9232 9400
+ 6998 8395
+ 1220 8363
= 9402 9403
+ 7113 8
+ 7113 1
+ 5 9406
= 9405 9407
all 9408
spec 34 6974 1051
spec 9409 6997 9410
spec 9404 8697 9411
subst 9394 9395 9203 9401 9412
refl 9390
law 9414
subst 9393 9389 9203 9413 9415
+ 9381 1
+ 17 8363
= 9417 9418
spec 6248 6974 6249
spec 9419 9384 9420
subst 9388 9390 9204 9416 9421
* 51 9379
* 17 9379
+ 9423 9424
* 51 9381
* 112 9381
+ 9426 9427
= 9428 1
+ 9379 9424
+ 9381 9427
= 9431 9417
= 9427 1
+ 69 8832
* 112 6998
+ 348 9435
= 9436 1
+ 6997 8832
+ 1220 9435
= 9439 8395
= 9435 1
* 6997 112
spec 8464 112 8465
* 348 127
= 9444 1222
refl 8842
law 9446
subst 9445 69 6997 8598 9447
= 1 9444
spec 8740 112 8741
subst 9449 8842 8832 9450 9447
subst 9441 8842 9442 9448 9451
subst 9441 9442 8697 9443 9452
refl 9438
law 9454
subst 9440 8832 8697 9453 9455
+ 1 9435
= 9436 9457
refl 9434
law 9459
subst 9458 69 6997 8598 9460
subst 9437 9438 9384 9456 9461
* 112 25
+ 348 238
= 9463 9464
spec 7200 5 7201
spec 9465 6974 9466
subst 9433 9434 9384 9462 9467
refl 9430
law 9469
subst 9432 9424 9384 9468 9470
+ 1 9427
= 9428 9472
= 9426 1
+ 6814 8501
* 51 6998
+ 5867 9476
= 9477 1
+ 5 8501
+ 17 9476
= 9480 25
spec 56 6974 1051
refl 9479
law 9483
subst 9481 8501 6974 9482 9484
+ 1 9476
= 9477 9486
refl 9475
law 9488
subst 9487 6814 5 7787 9489
subst 9478 9479 9379 9485 9490
spec 7794 6974 7800
subst 9474 9475 9379 9491 9492
refl 9425
law 9494
subst 9473 9423 9379 9493 9495
subst 9429 9430 9385 9471 9496
spec 9344 9379 9345
subst 9383 9425 9385 9497 9498
subst 9383 9385 9204 9422 9499
* 8921 2014
* 7142 9040
= 9502 7874
= 9040 1
* 7142 5
* 6489 17
= 9506 1
+ 6814 148
+ 5867 146
= 9509 1
+ 5 148
+ 17 146
= 9512 25
refl 9511
law 9514
subst 9513 148 6974 7727 9515
+ 1 146
= 9509 9517
refl 9508
law 9519
subst 9518 6814 5 7787 9520
subst 9510 9511 9379 9516 9521
spec 7895 5 7896
subst 9507 9508 9379 9522 9523
= 9040 870
refl 2014
law 9526
subst 9525 283 7142 7367 9527
subst 9504 9505 9379 9524 9528
refl 9501
law 9530
subst 9503 2014 9379 9529 9531
* 1 9040
= 9192 9533
refl 9186
law 9535
subst 9534 168 8921 9365 9536
subst 9194 9501 9380 9532 9537
subst 9194 9380 9204 9500 9538
subst 9194 9204 9195 9378 9539
subst 9194 9195 4032 9201 9540
subst 9193 9186 4032 9541 9536
* 4500 1
= 9543 9066
= 1 9189
= 9189 1
* 512 283
* 9547 4032
* 519 561
* 9549 4500
* 1 4500
= 9550 9551
* 519 1
= 9553 9123
spec 66 512 1051
spec 9554 283 9555
refl 9548
law 9557
subst 9552 9547 4032 9556 9558
= 1 9550
* 9549 1
* 519 571
= 9561 9562
* 1553 1
* 690 59
= 9564 9565
all 9566
spec 86 512 1051
spec 9567 283 9568
spec 9563 4032 9569
subst 9560 9548 9187 9570 9558
subst 9546 9548 9009 9559 9571
refl 9187
law 9573
subst 9545 9187 9009 9572 9574
refl 9010
law 9576
subst 9544 9009 9187 9575 9577
subst 9191 4032 9186 9542 9578
* 9040 1
* 4390 9580
* 9192 9553
= 9581 9582
* 5970 59
* 690 1
* 568 9585
= 9584 9586
all 9587
* 5117 59
* 3611 70
= 9589 9590
all 9591
all 9592
spec 354 168 1051
spec 9593 512 9594
spec 9588 2014 9595
spec 9583 9049 9596
subst 9185 9188 9010 9579 9597
refl 9070
law 9599
subst 9184 9070 9010 9598 9600
refl 9064
law 9602
subst 9183 9010 9070 9601 9603
subst 9069 9072 9055 9181 9604
+ 9061 1
= 9062 9606
refl 9060
law 9608
subst 9607 9008 9011 1051 9609
subst 9063 9064 9055 9605 9610
+ 9042 1
* 4501 9612
+ 9061 9159
= 9613 9614
* 751 8
+ 9031 9165
= 9616 9617
all 9618
spec 74 4033 1051
spec 9619 9050 9620
spec 9615 1 9621
subst 9058 9060 9055 9611 9622
mp 9056 9057 9623
intro 9624
mp 9048 9052 9625
intro 9626
mp 9039 1051 9627
intro 9628
gen 9629
mp 9014 9030 9630
intro 9631
dne 9632
mp 9007 1051 9633
intro 9634
gen 9635
mp 8900 8998 9636
intro 9637
dne 9638
mp 8897 1051 9639
intro 9640
gen 9641
mp 378 1051 9642
intro 9643
dne 9644
intro 9645
intro 9646
intro 9647
intro 9648
gen 9649
gen 9650
gen 9651
gen 9652
mp 401 8887 9653
intro 9654
* 890 69
= 9656 1
* 112 83
* 112 69
* 127 9659
= 9660 1
* 112 7302
* 146 148
= 1 9663
spec 9263 70 9264
refl 350
law 9666
subst 9664 350 9662 9665 9667
= 9660 1025
= 9659 1
* 17 148
= 1 9671
= 9671 1
= 9671 70
refl 7302
law 9675
subst 9674 70 870 8450 9676
subst 9673 8830 8693 8851 9677
subst 9672 7302 8693 9678 9676
* 17 64
= 9233 1
* 1 69
= 9242 59
refl 9682
law 9684
subst 9683 69 6997 8598 9685
* 870 5
spec 8442 5 8443
* 70 5
= 9254 870
refl 9689
law 9691
subst 9690 70 870 8450 9692
= 1 9254
spec 3444 5 8455
subst 9694 9689 9680 9695 9692
subst 9681 9689 9687 9693 9696
subst 9681 9687 9682 9688 9697
subst 9681 9682 8693 9686 9698
= 9659 238
refl 83
law 9701
subst 9700 59 64 8423 9702
subst 9670 9680 8693 9699 9703
subst 9670 8693 7302 9679 9704
refl 9658
law 9706
subst 9669 83 7302 9705 9707
subst 9661 9662 350 9668 9708
spec 7701 59 7704
subst 9657 9658 350 9709 9710
gen 9711
gen 9712
gen 9713
gen 9714
mp 355 9655 9715
intro 9716
spec 337 1 1051
mp 229 9718 1051
* 17 8329
s 9720
= 2003 9721
imp 9722 89
all 9723
imp 9724 89
s 59
* 6 9726
= 9727 341
spec 9723 9726 1051
s 64
* 193 9730
* 1 1
* 1 9732
s 9733
= 9731 9734
subst 4680 5 193 1051 4682
s 6
* 6 5
s 9738
* 9737 9739
= 9740 1
+ 9732 9733
+ 9732 9742
+ 9732 9743
+ 1 9744
+ 1 9745
+ 1 9746
+ 51 9747
+ 51 9748
* 193 193
* 193 9750
s 9751
* 6 6
* 6 9753
s 9754
= 1 9755
= 9755 1
+ 9748 51
+ 339 340
+ 339 9759
+ 339 9760
+ 5 9761
+ 5 9762
+ 5 9763
+ 51 9764
+ 9765 51
= 9766 1
+ 9747 51
+ 51 9768
+ 9764 51
+ 51 9770
= 9771 216
= 9770 1
+ 51 9746
+ 1 9774
spec 7830 9746 7832
+ 9746 51
+ 1 9777
+ 9763 51
+ 5 9779
= 9780 8
= 9779 1
+ 51 9745
+ 1 9783
spec 7830 9745 7832
+ 9745 51
+ 1 9786
+ 9762 51
+ 5 9788
= 9789 8
= 9788 1
+ 51 9744
+ 1 9792
spec 7830 9744 7832
+ 9744 51
+ 1 9795
+ 9761 51
+ 5 9797
= 9798 8
= 9797 1
+ 51 9743
+ 9732 9801
+ 339 216
+ 339 1
+ 51 9804
= 9803 9805
+ 8329 8
+ 8329 1
+ 5 9808
= 9807 9809
all 9810
spec 34 9732 1051
spec 9811 51 9812
spec 9806 9743 9813
+ 9743 51
+ 9732 9815
+ 9760 51
+ 339 9817
= 9818 9804
= 9817 1
+ 51 9742
+ 9732 9821
spec 9806 9742 9813
+ 9742 51
+ 9732 9824
+ 9759 51
+ 339 9826
= 9827 9804
= 9826 1
+ 51 9733
+ 9732 9830
spec 9806 9733 9813
+ 9733 51
+ 9732 9833
+ 340 51
+ 339 9835
= 9836 9804
+ 340 1
+ 1 340
= 9838 9839
spec 15 9733 1051
spec 9840 51 9841
refl 9834
law 9843
subst 9837 9833 9830 9842 9844
+ 9759 1
+ 339 9838
= 9846 9847
+ 8329 5
+ 9849 1
= 9850 9807
all 9851
spec 23 9732 1051
spec 9852 9733 9853
spec 9848 51 9854
subst 9829 9834 9831 9845 9855
subst 9829 9831 9821 9832 9856
refl 9825
law 9858
subst 9828 9824 9821 9857 9859
+ 9760 1
+ 339 9846
= 9861 9862
spec 9852 9742 9853
spec 9863 51 9864
subst 9820 9825 9822 9860 9865
subst 9820 9822 9801 9823 9866
refl 9816
law 9868
subst 9819 9815 9801 9867 9869
+ 9761 1
+ 339 9861
= 9871 9872
spec 9852 9743 9853
spec 9873 51 9874
subst 9800 9816 9802 9870 9875
subst 9800 9802 9792 9814 9876
refl 9796
law 9878
subst 9799 9795 9792 9877 9879
+ 9762 1
+ 5 9871
= 9881 9882
spec 22 9744 6290
spec 9883 51 9884
subst 9791 9796 9793 9880 9885
subst 9791 9793 9783 9794 9886
refl 9787
law 9888
subst 9790 9786 9783 9887 9889
+ 9763 1
+ 5 9881
= 9891 9892
spec 22 9745 6290
spec 9893 51 9894
subst 9782 9787 9784 9890 9895
subst 9782 9784 9774 9785 9896
refl 9778
law 9898
subst 9781 9777 9774 9897 9899
+ 9764 1
+ 5 9891
= 9901 9902
spec 22 9746 6290
spec 9903 51 9904
subst 9773 9778 9775 9900 9905
subst 9773 9775 9748 9776 9906
refl 9769
law 9908
subst 9772 9768 9748 9907 9909
+ 9765 1
+ 51 9901
= 9911 9912
spec 8378 9747 8379
spec 9913 51 9914
subst 9767 9769 9749 9910 9915
s 9748
= 1 9766
+ 9748 0
s 9919
+ 9765 0
s 9921
= 9922 193
add0 9748
law 9924
refl 9920
law 9926
subst 9923 9919 9748 9925 9927
addS 9748 0
law 9929
subst 9767 9920 9917 9928 9930
refl 9758
law 9932
subst 9918 9758 9917 9931 9933
= 9755 193
= 9754 1
+ 1 9732
+ 1 9937
+ 51 9938
* 216 9939
+ 5 339
+ 5 9941
+ 51 9942
* 6506 9943
= 9944 1
+ 1 9743
+ 9939 9946
+ 5 9760
+ 9943 9948
= 9949 1
+ 9938 9946
+ 51 9951
+ 9942 9948
+ 51 9953
= 9954 216
= 9953 1
+ 9937 9946
+ 1 9957
+ 9941 9948
+ 5 9959
= 9960 8
= 9959 1
+ 9732 9946
+ 1 9963
+ 339 9948
+ 5 9965
= 9966 8
+ 339 8
+ 5 9804
= 9968 9969
spec 9811 1 9812
spec 9970 9743 9971
refl 9964
law 9973
subst 9967 9963 9745 9972 9974
+ 9941 1
= 9976 9969
spec 22 9732 6290
spec 9977 9946 9978
subst 9962 9964 9746 9975 9979
refl 9958
law 9981
subst 9961 9957 9746 9980 9982
+ 9942 1
+ 5 9976
= 9984 9985
spec 22 9937 6290
spec 9986 9946 9987
subst 9956 9958 9747 9983 9988
refl 9952
law 9990
subst 9955 9951 9747 9989 9991
+ 9943 1
+ 51 9984
= 9993 9994
spec 8378 9938 8379
spec 9995 9946 9996
subst 9950 9952 9748 9992 9997
* 51 9939
* 1 9939
+ 9999 10000
* 51 9943
* 5 9943
+ 10002 10003
= 10004 1
+ 9939 10000
+ 9943 10003
= 10007 9993
= 10003 1
* 1 9938
+ 52 10010
* 5 9942
+ 6341 10012
= 10013 1
+ 1 10010
+ 5 10012
= 10016 8
= 10012 1
* 1 9937
+ 9732 10019
* 5 9941
+ 339 10021
= 10022 9804
* 5 8
+ 339 59
= 10024 10025
spec 73 1 6395
spec 10026 9732 10027
refl 10020
law 10029
subst 10023 10019 9742 10028 10030
spec 10026 9937 10027
subst 10018 10020 9743 10031 10032
refl 10015
law 10034
subst 10017 10010 9743 10033 10035
+ 1 10012
= 10013 10037
refl 10011
law 10039
subst 10038 52 1 6403 10040
subst 10014 10015 9946 10036 10041
spec 6410 9938 6411
subst 10009 10011 9946 10042 10043
refl 10006
law 10045
subst 10008 10000 9946 10044 10046
+ 1 10003
= 10004 10048
= 10002 1
* 51 9938
+ 8498 10051
* 51 9942
+ 8498 10053
= 10054 1
+ 51 10051
+ 51 10053
= 10057 216
= 10053 1
* 51 9937
+ 55 10060
* 51 9941
+ 6814 10062
= 10063 1
+ 1 10060
+ 5 10062
= 10066 8
= 10062 1
* 51 9732
+ 55 10069
* 51 339
+ 6814 10071
= 10072 1
+ 1 10069
+ 5 10071
= 10075 8
spec 56 9732 1051
refl 10074
law 10078
subst 10076 10069 9732 10077 10079
+ 1 10071
= 10072 10081
refl 10070
law 10083
subst 10082 55 1 6906 10084
subst 10073 10074 9937 10080 10085
spec 7798 1 7799
spec 7797 9732 10087
subst 10068 10070 9937 10086 10088
refl 10065
law 10090
subst 10067 10060 9937 10089 10091
+ 1 10062
= 10063 10093
refl 10061
law 10095
subst 10094 55 1 6906 10096
subst 10064 10065 9938 10092 10097
spec 7797 9937 10087
subst 10059 10061 9938 10098 10099
refl 10056
law 10101
subst 10058 10051 9938 10100 10102
+ 1 10053
= 10054 10104
refl 10052
law 10106
subst 10105 8498 51 8513 10107
subst 10055 10056 9939 10103 10108
spec 8520 9938 8521
subst 10050 10052 9939 10109 10110
refl 10001
law 10112
subst 10049 9999 9939 10111 10113
subst 10005 10006 9947 10047 10114
spec 6510 1 6511
spec 6509 9939 10116
subst 9945 10001 9947 10115 10117
subst 9945 9947 9748 9998 10118
* 216 9750
* 6506 9753
= 10121 6507
= 9753 1
* 216 216
* 6506 6506
= 10125 1
+ 216 9937
spec 8377 9937 8965
* 1 216
+ 8518 10129
* 51 6506
* 5 6506
+ 10131 10132
= 10133 1
+ 216 10129
+ 6506 10132
= 10136 8376
= 10132 1
+ 52 9732
+ 6341 339
+ 1 339
= 10140 10141
refl 10139
law 10143
subst 10142 52 1 6403 10144
spec 6410 1 6411
subst 10138 10139 9937 10145 10146
refl 10135
law 10148
subst 10137 10129 9937 10147 10149
+ 1 10132
= 10133 10151
= 10131 1
+ 8498 6814
= 10154 1
+ 51 55
+ 51 6814
= 10157 216
refl 10156
law 10159
subst 10158 55 1 6906 10160
+ 1 6814
= 10154 10162
refl 8519
law 10164
subst 10163 8498 51 8513 10165
subst 10155 10156 216 10161 10166
spec 8520 1 8521
subst 10153 8519 216 10167 10168
refl 10130
law 10170
subst 10152 8518 216 10169 10171
subst 10134 10135 10127 10150 10172
spec 6509 216 10116
subst 10126 10130 10127 10173 10174
subst 10126 10127 9939 10128 10175
* 216 193
* 6506 6
= 10178 6507
refl 10177
law 10180
subst 10179 193 216 8987 10181
* 1 6
= 9753 10183
refl 9750
law 10185
subst 10184 193 216 8987 10186
subst 10123 10177 10124 10182 10187
subst 10123 10124 9939 10176 10188
refl 10120
law 10190
subst 10122 9750 9939 10189 10191
* 1 9753
= 9754 10193
refl 9751
law 10195
subst 10194 193 216 8987 10196
subst 9936 10120 9940 10192 10197
subst 9936 9940 9748 10119 10198
refl 9752
law 10200
subst 9935 9751 9748 10199 10201
subst 9757 9917 9758 9934 10202
subst 9757 9758 9749 9916 10203
subst 9756 9752 9749 10204 10201
+ 51 216
+ 51 9937
* 10206 10207
+ 51 6506
+ 51 9941
* 10209 10210
= 10211 1
+ 1 9946
+ 51 10213
+ 10207 10214
+ 5 9948
+ 51 10216
+ 10210 10217
= 10218 1
+ 9937 10214
+ 51 10220
+ 9941 10217
+ 51 10222
= 10223 216
= 10222 1
+ 9732 10214
+ 1 10226
+ 339 10217
+ 5 10228
= 10229 8
= 10228 1
+ 9732 10213
+ 51 10232
+ 339 10216
+ 51 10234
= 10235 216
= 10234 1
spec 9970 9946 9971
subst 10237 9964 9746 9975 10238
refl 10233
law 10240
subst 10236 10232 9746 10239 10241
spec 9806 10213 9813
subst 10231 10233 9774 10242 10243
refl 10227
law 10245
subst 10230 10226 9774 10244 10246
spec 9977 10214 9978
subst 10225 10227 9775 10247 10248
subst 10225 9775 9748 9776 10249
refl 10221
law 10251
subst 10224 10220 9748 10250 10252
+ 10210 1
+ 51 9976
= 10254 10255
spec 8378 9937 8379
spec 10256 10214 10257
subst 10219 10221 9749 10253 10258
* 51 10207
* 216 10207
+ 10260 10261
* 51 10210
* 6506 10210
+ 10263 10264
= 10265 1
+ 10207 10261
+ 10210 10264
= 10268 10254
= 10264 1
+ 1 9742
+ 10207 10271
+ 5 9759
+ 10210 10273
= 10274 1
+ 9937 10271
+ 51 10276
+ 9941 10273
+ 51 10278
= 10279 216
= 10278 1
+ 9732 10271
+ 1 10282
+ 339 10273
+ 5 10284
= 10285 8
spec 9970 9742 9971
refl 10283
law 10288
subst 10286 10282 9946 10287 10289
spec 9977 10271 9978
subst 10281 10283 10213 10290 10291
refl 10277
law 10293
subst 10280 10276 10213 10292 10294
spec 10256 10271 10257
subst 10275 10277 10214 10295 10296
* 1 10207
+ 10260 10298
* 5 10210
+ 10263 10300
= 10301 1
+ 10207 10298
+ 10210 10300
= 10304 10254
= 10300 1
+ 52 10019
+ 6341 10021
= 10308 1
+ 1 10019
+ 5 10021
= 10311 8
refl 10310
law 10313
subst 10312 10019 9742 10028 10314
+ 1 10021
= 10308 10316
refl 10307
law 10318
subst 10317 52 1 6403 10319
subst 10309 10310 10271 10315 10320
spec 6410 9937 6411
subst 10306 10307 10271 10321 10322
refl 10303
law 10324
subst 10305 10298 10271 10323 10325
+ 1 10300
= 10301 10327
= 10263 1
+ 8498 10060
+ 8498 10062
= 10331 1
+ 51 10060
+ 51 10062
= 10334 216
refl 10333
law 10336
subst 10335 10060 9937 10089 10337
= 10331 10093
refl 10330
law 10340
subst 10339 8498 51 8513 10341
subst 10332 10333 10207 10338 10342
spec 8520 9937 8521
subst 10329 10330 10207 10343 10344
refl 10299
law 10346
subst 10328 10260 10207 10345 10347
subst 10302 10303 10272 10326 10348
spec 6509 10207 10116
subst 10270 10299 10272 10349 10350
subst 10270 10272 10214 10297 10351
refl 10267
law 10353
subst 10269 10261 10214 10352 10354
+ 1 10264
= 10265 10356
refl 10262
law 10358
subst 10357 10260 10207 10345 10359
subst 10266 10267 10215 10355 10360
* 10209 1
+ 55 6507
= 10362 10363
spec 6510 216 6511
spec 10364 10207 10365
subst 10212 10262 10215 10361 10366
subst 10212 10215 9749 10259 10367
* 193 1
s 10369
* 10206 10370
* 10209 9739
= 10372 10362
= 9739 1
+ 9937 51
+ 9941 51
= 10376 1
+ 51 9732
+ 1 10378
spec 7830 9732 7832
+ 9732 51
+ 1 10381
+ 339 51
+ 5 10383
= 10384 8
= 9804 10141
spec 15 9732 1051
spec 10386 51 10387
refl 10382
law 10389
subst 10385 10381 10378 10388 10390
spec 9977 51 9978
subst 10377 10382 10379 10391 10392
subst 10377 10379 10207 10380 10393
s 9937
= 1 10376
+ 9937 0
s 10397
+ 9941 0
s 10399
= 10400 193
add0 9937
law 10402
refl 10398
law 10404
subst 10401 10397 9937 10403 10405
addS 9937 0
law 10407
subst 10377 10398 10395 10406 10408
refl 10375
law 10410
subst 10396 10375 10395 10409 10411
= 9739 193
= 9738 1
* 216 1
* 6506 5
= 10416 1
+ 55 9732
+ 6814 339
= 10419 10141
refl 10418
law 10421
subst 10420 55 1 6906 10422
spec 6509 1 10116
subst 10417 10418 9937 10423 10424
= 9738 64
refl 10369
law 10427
subst 10426 193 216 8987 10428
subst 10414 10415 9937 10425 10429
refl 10370
law 10431
subst 10413 10369 9937 10430 10432
subst 10374 10395 10375 10412 10433
subst 10374 10375 10207 10394 10434
refl 10371
law 10436
subst 10373 10370 10207 10435 10437
* 1 9739
= 9740 10439
s 193
= 9737 1
+ 216 51
+ 6506 51
= 10444 1
+ 51 8969
+ 51 8937
= 10447 216
refl 10446
law 10449
subst 10448 8969 216 8971 10450
spec 8377 51 8965
subst 10445 10446 10206 10451 10452
s 216
= 1 10444
+ 216 0
s 10456
+ 6506 0
s 10458
= 10459 193
add0 216
law 10461
refl 10457
law 10463
subst 10460 10456 216 10462 10464
addS 216 0
law 10466
subst 10445 10457 10454 10465 10467
refl 10443
law 10469
subst 10455 10443 10454 10468 10470
= 9737 193
refl 10441
law 10473
subst 10472 193 216 8987 10474
subst 10442 10454 10443 10471 10475
subst 10442 10443 10206 10453 10476
* 10441 10370
refl 10478
law 10479
subst 10440 10441 10206 10477 10480
subst 9741 10371 10208 10438 10481
subst 9741 10208 9749 10368 10482
subst 9741 9749 9752 10205 10483
subst 9735 193 5 9736 10484
mp 9728 9729 10485
intro 10486
mp 9725 1051 10487
intro 10488
gen 10489
mp 196 9719 10490
intro 10491
dne 10492
intro 10493
gen 10494
mp 347 9717 10495
intro 10496
spec 198 1 1051
spec 1381 1 1382
mp 229 10499 1051
subst 1701 1 0 1051 1710
mp 1379 10500 10501
intro 10502
mp 192 10498 10503
intro 10504
gen 10505
mp 338 10497 10506
intro 10507
imp 316 89
all 10509
= 4926 17
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 616 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
* 193 5
spec 300 10521 1051
spec 10520 17 10522
imp 624 89
all 10524
imp 10525 89
spec 10524 1 1051
imp 4933 624
* 381 1
+ 10529 5
= 10530 512
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
imp 3816 10535
imp 10536 89
imp 10537 4216
all 10538
= 309 519
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 307 10544
imp 10545 89
= 519 318
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 307 10551
imp 10552 89
imp 10546 10553
all 10554
all 10555
spec 329 112 1051
spec 10556 17 10557
spec 10539 5 10558
spec 10528 1 10559
mp 316 10560 1051
mp 325 10527 10561
intro 10562
mp 10526 1051 10563
intro 10564
gen 10565
mp 10510 10523 10566
intro 10567
dne 10568
gen 10569
gen 10570
gen 10571
mp 336 10508 10572
intro 10573
mp 315 1051 5068
intro 10575
dne 10576
mp 307 1051 10577
mp 313 1051 1051
intro 10579
intro 10580
mp 315 1051 10581
intro 10582
dne 10583
spec 464 1 1051
= 1 5081
subst 10586 309 127 1051 5089
subst 1510 309 318 5090 10587
mp 319 10585 10588
intro 10589
mp 466 1051 10590
intro 10591
gen 10592
mp 312 10584 10593
intro 10594
dne 10595
mp 322 10578 10596
intro 10597
intro 10598
gen 10599
gen 10600
gen 10601
gen 10602
mp 330 10574 10603
intro 10604
= 289 168
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 287 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 299 10615
all 10616
= 7 168
imp 10618 89
all 10619
imp 10620 89
+ 2003 5
= 10622 0
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10621 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
ind 299
+ 58 0
= 10634 0
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 220 10639
imp 10640 89
spec 10630 0 1051
mp 220 1051 8902
* 193 0
+ 10644 0
= 10645 0
spec 10636 0 1051
* 6 0
+ 10648 0
= 10649 1
mul0 193
law 10651
add0 10644
law 10653
subst 10650 10644 0 10652 10654
mp 10646 10647 10655
intro 10656
mp 10638 10643 10657
intro 10658
mp 10641 10642 10659
intro 10660
mp 10632 10633 10661
+ 571 5
= 10663 283
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 7997 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
mp 293 1051 1051
intro 10674
intro 10675
mp 295 1051 10676
intro 10677
dne 10678
+ 5121 5
= 10680 561
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 8088 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
= 6 283
imp 10691 89
s 168
+ 10693 1
= 10694 561
imp 10695 89
all 10696
imp 10697 89
+ 571 168
= 10699 283
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
imp 10698 10704
imp 10705 89
spec 10688 6 1051
imp 8936 89
+ 2284 1
= 10709 5
imp 10710 89
all 10711
imp 10712 89
imp 10708 10713
imp 2144 10714
spec 210 6 1051
spec 10715 283 10716
mp 4184 10717 1051
mp 10692 10718 1051
mp 10698 1051 10719
+ 288 6
= 10721 168
spec 10701 1 1051
+ 568 168
= 10724 1
s 289
s 5111
= 10727 193
refl 10726
law 10729
subst 10728 289 17 1051 10730
addS 288 5
law 10732
subst 10725 10726 168 10731 10733
mp 10722 10723 10734
intro 10735
mp 10703 10720 10736
intro 10737
mp 10706 10707 10738
intro 10739
mp 10690 1051 10740
intro 10741
+ 571 0
= 10743 283
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 1923 10748
imp 10749 89
spec 10688 0 1051
spec 220 112 1051
mp 1923 1051 10752
* 283 193
+ 10754 0
= 10755 168
spec 10745 193 1051
+ 5540 0
= 10758 1
+ 288 283
= 5384 1
+ 64 1
+ 64 168
= 10762 10763
= 1 561
= 1 168
refl 6
law 10767
subst 10766 6 283 1051 10768
refl 283
law 10770
subst 10765 283 6 10769 10771
+ 58 6
refl 10773
law 10774
subst 10764 6 283 10772 10775
subst 10761 10721 168 10734 10776
mulS 283 1
law 10778
add0 10754
law 10780
subst 10759 10754 10760 10779 10781
subst 10759 10760 168 10777 10782
mp 10756 10757 10783
intro 10784
mp 10747 10753 10785
intro 10786
mp 10750 10751 10787
intro 10788
mp 10690 1051 10789
intro 10790
mp 10692 10742 10791
intro 10792
dne 10793
mp 10690 1051 10794
intro 10795
gen 10796
mp 292 10679 10797
intro 10798
dne 10799
intro 10800
mp 295 1051 5273
intro 10802
dne 10803
mp 287 10801 10804
mp 10673 1051 10805
intro 10806
gen 10807
mp 298 1051 10808
intro 10809
dne 10810
intro 10811
gen 10812
mp 10617 10662 10813
gen 10814
mp 301 10605 10815
intro 10816
= 8 283
imp 10818 89
all 10819
imp 10820 89
imp 10821 268
imp 229 10822
all 10823
imp 10824 272
imp 10825 89
imp 10826 89
imp 229 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 280 10832
all 10833
= 8 0
imp 10835 89
all 10836
imp 10837 89
imp 10838 268
imp 229 10839
all 10840
imp 10841 200
imp 10842 89
imp 10843 89
imp 229 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
ind 280
= 59 168
imp 10851 89
all 10852
imp 10853 89
imp 10838 10854
imp 229 10855
all 10856
imp 102 89
imp 10857 10858
imp 10859 89
imp 10860 89
imp 220 10861
imp 10862 89
spec 10847 193 1051
= 216 0
imp 10865 89
all 10866
imp 10867 89
spec 181 0 1051
spec 1392 1 1393
spec 1391 0 10870
mp 229 10871 1051
mp 10838 10872 1051
mp 10868 10869 10873
intro 10874
dne 10875
intro 10876
intro 10877
gen 10878
mp 10857 1051 10879
mp 102 10880 4908
intro 10881
mp 10860 10643 10882
intro 10883
mp 10863 10864 10884
intro 10885
mp 10849 10850 10886
= 8 561
imp 10888 89
all 10889
imp 10890 89
imp 10891 268
imp 229 10892
all 10893
imp 635 89
imp 10894 10895
imp 10896 89
imp 10897 89
imp 229 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
* 5 168
= 216 10904
imp 10905 89
all 10906
imp 10907 89
* 17 283
= 59 10909
imp 10910 89
all 10911
imp 10912 89
imp 10821 10913
imp 229 10914
all 10915
= 113 10904
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 10916 10921
imp 10922 89
imp 10923 89
imp 10908 10924
imp 10925 89
spec 10901 10183 1051
spec 236 1 1051
spec 235 6 10928
mp 229 10929 1051
spec 220 5 1051
mp 1387 10930 10931
mp 10908 1051 10932
imp 10766 89
= 70 112
imp 10935 89
all 10936
imp 10937 89
= 70 148
imp 10939 89
all 10940
imp 10941 89
imp 10938 10942
spec 249 1 1051
spec 248 5 10944
spec 10943 168 10945
imp 363 416
imp 229 10947
spec 10948 1 1051
mp 229 10949 1051
spec 251 17 8207
spec 209 168 5647
mp 10821 10952 1051
mp 10934 10953 1051
mp 287 10951 10954
mp 264 10950 10955
mp 268 10946 10956
mp 10913 1051 10957
intro 10958
= 64 10904
spec 10911 5 1051
= 870 10909
subst 1701 1 168 1051 1710
* 1 283
= 288 10964
spec 66 168 1051
spec 10965 5 10966
subst 10962 168 1 10963 10967
mp 10960 10961 10968
intro 10969
mp 10913 1051 10970
intro 10971
mp 10934 10959 10972
intro 10973
dne 10974
intro 10975
intro 10976
gen 10977
mp 10916 1051 10978
= 8 10904
imp 10980 89
all 10981
imp 10982 89
spec 3959 1 3960
spec 5805 10183 10984
mp 121 10985 1051
spec 259 1 1051
spec 258 6 10987
mp 1387 10988 10931
mp 10983 10986 10989
mp 10920 10979 10990
intro 10991
mp 10923 10933 10992
intro 10993
mp 10926 10927 10994
intro 10995
intro 10996
mp 121 1051 1051
intro 10998
intro 10999
mp 273 1051 11000
intro 11001
dne 11002
mp 121 10997 11003
intro 11004
mp 271 1051 1051
intro 11006
intro 11007
mp 273 1051 11008
intro 11009
dne 11010
mp 271 11005 11011
intro 11012
mp 274 1051 1051
intro 11014
intro 11015
mp 276 1051 11016
intro 11017
dne 11018
mp 274 11013 11019
intro 11020
mp 276 1051 4145
intro 11022
dne 11023
mp 229 11021 11024
intro 11025
mp 277 11026 1051
mp 10903 1051 11027
intro 11028
gen 11029
mp 279 1051 11030
intro 11031
dne 11032
intro 11033
gen 11034
mp 10834 10887 11035
gen 11036
mp 282 10817 11037
intro 11038
+ 6344 1
= 11040 69
imp 11041 89
all 11042
imp 11043 89
= 25 6344
imp 11045 89
all 11046
imp 11047 89
= 113 7187
imp 11049 89
all 11050
imp 11051 89
+ 7187 1
= 11053 5
imp 11054 89
all 11055
imp 11056 89
imp 11057 121
imp 11052 11058
spec 5806 6341 5807
spec 11059 59 11060
= 5 6341
spec 5654 6341 5655
= 1 6344
refl 6341
law 11065
subst 11064 6341 5 6367 11066
mp 11062 11063 11067
mp 11048 11061 11068
= 11053 148
imp 11070 89
all 11071
imp 11072 89
imp 229 11073
imp 8019 11074
= 147 900
imp 11076 89
all 11077
imp 11078 89
imp 108 11079
imp 5856 11080
all 11081
+ 1478 1
= 11083 148
imp 11084 89
all 11085
imp 11086 89
imp 108 11087
imp 1970 11088
all 11089
all 11090
spec 157 5 1051
spec 11091 5 11092
spec 11082 51 11093
spec 11075 1 11094
mp 4176 11095 4178
mp 229 11096 1051
mp 11044 11069 11097
intro 11098
gen 11099
gen 11100
mp 260 11039 11101
intro 11102
+ 8939 1
= 11104 8937
imp 11105 89
all 11106
imp 11107 89
= 7065 18
imp 11109 89
all 11110
imp 11111 89
imp 11112 5803
all 11113
spec 166 5 1051
spec 11114 1 11115
spec 164 51 11116
= 169 8937
imp 11118 89
all 11119
imp 11120 89
= 11104 168
imp 11122 89
all 11123
imp 11124 89
+ 7349 1
= 11126 283
imp 11127 89
all 11128
imp 11129 89
= 11126 5
imp 11131 89
all 11132
imp 11133 89
imp 2144 11134
imp 11130 11135
+ 6519 1
= 11137 17
imp 11138 89
all 11139
imp 11140 89
= 11137 5
imp 11142 89
all 11143
imp 11144 89
imp 108 11145
imp 11141 11146
all 11147
spec 125 8937 1051
spec 11148 6 11149
spec 11136 8969 11150
= 8937 6
imp 8941 11134
spec 110 8937 1051
spec 11153 6 11154
subst 10766 6 6506 8958 10768
subst 8941 6506 6 11156 8938
mp 11152 11155 11157
mp 11125 11151 11158
= 7 8937
imp 11160 89
all 11161
imp 11162 89
imp 186 2144
imp 1987 11164
spec 4246 193 4247
spec 11165 8969 11166
mp 173 11167 1051
= 193 8969
imp 8968 186
spec 110 193 1051
spec 11170 8969 11171
subst 8972 8969 216 8971 8985
subst 8968 216 8969 11173 8987
mp 11169 11172 11174
mp 11163 11168 11175
mp 11121 11159 11176
mp 11108 11117 11177
intro 11178
gen 11179
gen 11180
mp 253 11103 11181
intro 11182
= 1025 348
imp 11184 89
all 11185
imp 11186 89
* 112 64
= 11188 69
spec 11185 64 1051
* 127 6997
= 11191 1
* 238 5
* 900 17
= 11194 870
refl 11193
law 11196
subst 11195 238 17 1051 11197
= 1 11194
spec 7702 1 7703
spec 7232 5 11200
subst 11199 11193 11188 11201 11197
subst 11192 11193 69 11198 11202
mp 11189 11190 11203
intro 11204
mp 11187 1051 11205
intro 11206
gen 11207
mp 241 1051 11208
intro 11209
dne 11210
intro 11211
gen 11212
gen 11213
gen 11214
mp 250 11183 11215
intro 11216
+ 8498 1
= 11218 69
imp 11219 89
all 11220
imp 11221 89
= 216 8498
imp 11223 89
all 11224
imp 11225 89
= 11218 5
imp 11227 89
all 11228
imp 11229 89
imp 11230 229
imp 11226 11231
spec 1392 8498 1393
spec 11232 59 11233
= 51 8498
imp 2399 229
spec 110 51 1051
spec 11236 8498 11237
= 1 8498
refl 8498
law 11240
subst 11239 8498 51 8513 11241
mp 11235 11238 11242
mp 11226 11234 11243
= 11218 148
imp 11245 89
all 11246
imp 11247 89
imp 229 11248
imp 493 11249
= 5868 900
imp 11251 89
all 11252
imp 11253 89
imp 108 11254
imp 359 11255
all 11256
spec 5883 5 5884
spec 11257 51 11258
spec 11250 1 11259
mp 225 11260 1051
mp 229 11261 1051
mp 11222 11244 11262
intro 11263
intro 11264
gen 11265
gen 11266
mp 237 11217 11267
intro 11268
gen 1400
mp 221 11269 11270
intro 11271
spec 4246 1 4247
spec 7974 5 11273
spec 4649 1 4650
mp 108 11275 1051
mp 187 11276 1051
mp 186 11274 11277
mp 204 11278 1051
mp 4232 4233 11279
intro 11280
dne 11281
intro 11282
intro 11283
gen 11284
gen 11285
mp 215 11272 11286
intro 11287
mp 192 10498 1051
= 562 112
imp 11290 89
all 11291
imp 11292 89
spec 11291 1 1051
+ 561 5
= 11295 1
= 1 133
refl 135
law 11298
subst 11297 135 17 1051 11299
subst 985 17 135 11300 1411
= 11295 128
+ 51 3966
+ 112 193
+ 127 6
= 1 11305
= 11305 1
+ 112 216
+ 127 6506
= 11309 1
+ 51 113
+ 51 3753
= 11312 216
spec 6744 1 6745
refl 11311
law 11315
subst 11313 113 3966 11314 11316
+ 127 216
+ 51 128
= 11318 11319
spec 6756 51 6757
spec 11320 1 11321
subst 11310 11311 11303 11317 11322
= 11305 128
refl 11304
law 11325
subst 11324 193 216 8987 11326
subst 11307 11308 11303 11323 11327
subst 11306 11304 11303 11328 11326
+ 7142 1
+ 6489 5
= 11331 1
+ 6489 1
= 11333 11319
spec 8378 112 8379
spec 11334 1 11335
subst 11332 11311 11303 11317 11336
= 11295 13
refl 665
law 11339
subst 11338 283 7142 7367 11340
subst 11296 11330 11303 11337 11341
subst 11296 11303 11304 11329 11342
subst 11302 193 5 9736 11343
subst 11296 135 17 11301 11344
mp 7969 11294 11345
intro 11346
mp 11293 1051 11347
intro 11348
gen 11349
mp 196 11289 11350
intro 11351
dne 11352
mp 7972 1051 11353
intro 11354
= 112 113
= 1 7353
refl 8944
law 11358
subst 11357 8944 17 9355 11359
subst 11356 0 1 10501 11360
subst 1805 25 5 1051 11361
mp 37 1051 11362
intro 11363
dne 11364
mp 7972 1051 11365
intro 11366
mp 192 11355 11367
intro 11368
dne 11369
mp 7972 1051 11370
intro 11371
gen 11372
mp 107 1051 11373
intro 11374
dne 11375
intro 11376
intro 11377
gen 11378
gen 11379
mp 211 11288 11380
intro 11381
imp 186 89
= 8 168
imp 11384 89
all 11385
imp 11386 89
imp 11383 11387
all 11388
imp 206 11389
all 11390
imp 97 89
imp 11392 10838
all 11393
ind 206
mp 97 1051 1399
intro 11396
dne 11397
intro 11398
gen 11399
mp 11394 11395 11400
= 25 283
imp 11402 89
all 11403
imp 11404 89
spec 175 1 1051
spec 174 17 11406
imp 10895 363
spec 11408 1 1051
imp 635 1949
spec 175 17 1051
spec 11410 1 11411
mp 121 11412 1051
subst 1927 193 5 9736 11413
mp 7972 1051 11414
intro 11415
mp 272 11409 11416
mp 264 11407 11417
subst 10891 193 5 9736 11418
mp 11405 1051 11419
intro 11420
gen 11421
mp 196 11289 11422
intro 11423
dne 11424
mp 11387 1051 11425
intro 11426
spec 97 6 1051
subst 10821 0 1 10501 11428
mp 11387 1051 11429
intro 11430
mp 192 11427 11431
intro 11432
dne 11433
intro 11434
gen 11435
intro 11436
gen 11437
mp 11391 11401 11438
mp 207 11382 11439
intro 11440
= 193 0
imp 11442 89
= 6 193
imp 11444 89
all 11445
imp 11446 89
imp 11443 11447
imp 198 11448
all 11449
= 0 0
imp 11451 89
= 0 193
imp 11453 89
all 11454
imp 11455 89
imp 11452 11456
ind 198
mp 11451 1051 1644
intro 11459
dne 11460
intro 11461
mp 11457 11458 11462
= 193 193
spec 11445 1 1051
refl 193
law 11466
mp 11464 11465 11467
intro 11468
intro 11469
intro 11470
gen 11471
mp 11450 11463 11472
mp 199 11441 11473
intro 11474
mp 186 11274 1051
spec 110 1 1051
spec 109 5 11477
subst 4680 5 1 1051 4682
mp 1701 11478 11479
mp 204 11476 11480
mp 4232 4233 11481
intro 11482
intro 11483
gen 11484
gen 11485
mp 190 11475 11486
intro 11487
nz 1
law 11489
+ 5 193
= 11491 8942
+ 1 6
= 11493 1232
= 6 0
imp 11494 11495
+ 1 168
= 11497 13
= 168 5
imp 11498 11499
all 11500
spec 46 193 1051
spec 11501 0 11502
spec 11496 5 11503
+ 17 6
= 11505 1
= 1 8944
refl 8942
law 11508
subst 11507 8942 5 8948 11509
subst 8920 5 8942 11510 1051
+ 17 6506
= 11512 1
+ 17 216
= 11514 8930
spec 6597 51 6598
spec 11515 1 11516
subst 11513 7829 8917 8928 11517
= 11505 25
refl 11491
law 11520
subst 11519 193 216 8987 11521
subst 11506 7828 8917 11518 11522
subst 11506 8917 7 8963 11523
subst 11506 7 8942 11511 11524
mp 11492 11504 11525
mp 11442 11490 11526
mp 89 1051 11527
intro 11528
gen 11529
mp 179 1051 11530
intro 11531
dne 11532
intro 11533
gen 11534
mp 182 11488 11535
intro 11536
spec 1985 1 1051
+ 283 5
= 11539 193
= 1 135
refl 25
law 11542
subst 11541 25 5 1051 11543
subst 4680 5 25 11544 4682
= 11539 1
+ 51 42
s 25
s 135
= 1 11549
= 11549 1
+ 42 51
+ 5 112
+ 11553 51
= 11554 1
+ 1 8921
spec 7830 17 7832
+ 1 8939
+ 5 7349
= 11559 8
refl 11558
law 11561
subst 11560 8939 8921 9350 11562
+ 11553 1
= 11564 6595
spec 22 17 6290
spec 11565 51 11566
subst 11555 11558 11556 11563 11567
subst 11555 11556 11547 11557 11568
s 42
= 1 11554
+ 42 0
s 11572
+ 11553 0
s 11574
= 11575 193
add0 42
law 11577
refl 11573
law 11579
subst 11576 11572 42 11578 11580
addS 42 0
law 11582
subst 11555 11573 11570 11581 11583
refl 11552
law 11585
subst 11571 11552 11570 11584 11586
= 11549 193
spec 3967 1 3968
refl 11548
law 11590
subst 11588 25 42 11589 11591
subst 11551 11570 11552 11587 11592
subst 11551 11552 11547 11569 11593
subst 11550 11548 11547 11594 11591
+ 7142 5
= 11596 1
+ 51 135
= 11598 216
refl 8930
law 11600
subst 11599 25 42 11589 11601
= 11330 11311
spec 8378 17 8379
spec 11603 1 11604
subst 11597 8930 11547 11602 11605
= 11539 13
refl 169
law 11608
subst 11607 168 8921 9365 11609
subst 11546 8929 11547 11606 11610
subst 11546 11547 11548 11595 11611
subst 11540 25 5 11545 11612
mp 170 11538 11613
intro 11614
mp 1987 1051 11615
intro 11616
gen 11617
mp 107 1051 11618
intro 11619
dne 11620
intro 11621
gen 11622
gen 11623
mp 176 11537 11624
intro 11625
spec 130 1 1051
+ 113 5
= 11628 18
= 7065 113
= 3753 112
imp 11630 11631
= 3581 8
= 3580 5
imp 11633 11634
all 11635
spec 40 113 1051
spec 11636 17 11637
spec 11632 5 11638
+ 3753 17
= 11640 1
+ 1 11553
+ 133 5
= 1 11643
= 11643 1
+ 17 127
+ 11646 5
= 11647 1
+ 5 3966
spec 32 112 6613
+ 17 3753
= 11651 25
refl 6595
law 11653
subst 11652 113 3966 11314 11654
+ 11646 1
+ 17 128
= 11656 11657
spec 6248 112 6249
spec 11658 1 11659
subst 11648 6595 11649 11655 11660
subst 11648 11649 11642 11650 11661
= 11643 13
spec 6744 5 6745
refl 159
law 11665
subst 11663 135 11553 11664 11666
subst 11645 11564 11642 11662 11667
subst 11644 159 11642 11668 11666
+ 3966 5
+ 5 127
+ 11671 17
= 11672 1
+ 1 135
+ 5 133
= 11675 8
refl 11674
law 11677
subst 11676 135 11553 11664 11678
+ 11671 1
= 11680 6765
spec 22 112 6290
spec 11681 5 11682
subst 11673 11674 11642 11679 11683
= 11640 42
refl 11628
law 11686
subst 11685 113 3966 11314 11687
subst 11641 11670 11642 11684 11688
subst 11641 11642 159 11669 11689
subst 11641 159 18 1051 11690
mp 11629 11639 11691
mp 114 11627 11692
intro 11693
mp 132 1051 11694
intro 11695
gen 11696
mp 162 1051 11697
intro 11698
dne 11699
intro 11700
gen 11701
gen 11702
gen 11703
mp 167 11626 11704
intro 11705
= 1083 146
imp 11707 89
all 11708
imp 11709 89
* 512 127
+ 11711 1
= 11712 1082
imp 11713 89
all 11714
imp 11715 89
+ 6974 1025
+ 1082 11717
= 11718 146
spec 11714 11717 1051
+ 6998 64
+ 11711 11721
= 11722 2145
= 1 6133
refl 475
law 11725
subst 11724 475 127 1051 11726
subst 2110 127 475 11727 2112
* 6133 5
+ 6998 11729
+ 11711 11730
* 6133 1
= 11731 11732
= 1 3753
refl 113
law 11735
subst 11734 113 17 1051 11736
subst 985 17 113 11737 1411
= 11731 1
+ 6974 7113
+ 2174 11740
+ 64 11741
* 475 113
* 6133 3753
= 1 11744
= 11744 1
+ 5 364
* 11747 3966
+ 17 512
* 11749 11671
= 11750 1
+ 64 6974
+ 2174 7113
+ 11752 11753
+ 6997 6998
* 127 512
+ 2653 11756
+ 11755 11757
= 11758 1
+ 6974 11753
+ 64 11760
+ 6998 11757
+ 6997 11762
= 11763 7016
+ 6998 6218
+ 2653 8363
= 11765 11766
spec 9409 2174 9410
spec 11767 7113 11768
refl 11761
law 11770
subst 11764 11760 11741 11769 11771
+ 11755 1
+ 6997 8363
= 11773 11774
spec 7133 6974 7134
spec 11775 11753 11776
subst 11759 11761 11742 11772 11777
* 5 3966
* 364 3966
+ 11779 11780
* 17 11671
* 512 11671
+ 11782 11783
= 11784 1
+ 11752 11780
+ 11755 11783
= 11787 11773
= 11783 1
+ 1260 1082
+ 1137 11711
= 11791 1
+ 2174 1082
+ 2653 11711
= 11794 6218
spec 6830 112 6831
refl 11793
law 11797
subst 11795 1082 7113 11796 11798
+ 1 11711
= 11791 11800
refl 11790
law 11802
subst 11801 1260 2174 6832 11803
subst 11792 11793 11753 11799 11804
* 512 8
+ 1137 1290
= 11806 11807
* 519 8
+ 1527 9553
= 11809 11810
all 11811
spec 74 364 1051
spec 11812 1 11813
spec 11808 112 11814
subst 11789 11790 11753 11805 11815
refl 11786
law 11817
subst 11788 11780 11753 11816 11818
+ 1 11783
= 11784 11820
= 11782 1
+ 59 6974
+ 69 6998
= 11824 9229
refl 11823
law 11826
subst 11825 59 64 8423 11827
spec 6358 1 6359
spec 72 112 11829
subst 11822 11823 11752 11828 11830
refl 11781
law 11832
subst 11821 11779 11752 11831 11833
subst 11785 11786 11754 11819 11834
* 11749 1
+ 70 1290
= 11836 11837
* 135 1
+ 238 59
= 11839 11840
all 11841
spec 80 5 1051
spec 11842 364 11843
spec 11838 3966 11844
subst 11751 11781 11754 11835 11845
subst 11751 11754 11742 11778 11846
* 11747 113
* 11749 3753
= 11849 11836
refl 11848
law 11851
subst 11850 113 3966 11314 11852
* 1 3753
= 11744 11854
spec 6451 5 6452
refl 11743
law 11857
subst 11855 475 11747 11856 11858
subst 11746 11848 11748 11853 11859
subst 11746 11748 11742 11847 11860
subst 11745 11743 11742 11861 11858
+ 2174 6974
+ 64 11863
+ 7113 11864
+ 2653 6998
+ 6997 11866
+ 11756 11867
= 11868 1
+ 7113 11863
+ 64 11870
+ 11756 11866
+ 6997 11872
= 11873 7016
= 11872 1
+ 7113 6974
+ 2174 11876
+ 11756 6998
+ 2653 11878
= 11879 6218
+ 11756 1
+ 1 11756
= 11881 11882
spec 15 7113 1051
spec 11883 6974 11884
refl 11877
law 11886
subst 11880 11876 11740 11885 11887
+ 11756 6218
+ 2653 11881
= 11889 11890
* 364 519
+ 11892 8
+ 11892 1
+ 5 11894
= 11893 11895
all 11896
spec 34 7113 1051
spec 11897 2174 11898
spec 11891 6974 11899
subst 11875 11877 11741 11888 11900
refl 11871
law 11902
subst 11874 11870 11741 11901 11903
+ 11756 7016
+ 6997 11881
= 11905 11906
spec 11897 64 11898
spec 11907 11863 11908
subst 11869 11871 11742 11904 11909
* 475 1
+ 6974 11911
+ 7113 11912
+ 11756 11730
= 11914 11881
= 11730 1
+ 64 2174
+ 6974 11917
+ 6997 2653
+ 6998 11919
= 11920 1
+ 6974 2174
+ 64 11922
+ 6998 2653
+ 6997 11924
= 11925 7016
spec 9230 2174 9231
refl 11923
law 11928
subst 11926 11922 11863 11927 11929
+ 6998 7016
= 11931 11774
spec 9409 64 9410
spec 11932 2174 11933
subst 11921 11923 11864 11930 11934
= 11730 8363
= 11729 1
* 11747 1
* 11749 5
= 11939 1
+ 59 1260
+ 69 1137
= 11942 1
+ 64 1260
+ 6997 1137
= 11945 7016
refl 11944
law 11947
subst 11946 1260 2174 6832 11948
= 11942 6836
refl 11941
law 11951
subst 11950 59 64 8423 11952
subst 11943 11944 11917 11949 11953
spec 11838 1 11844
subst 11940 11941 11917 11954 11955
= 11729 64
refl 11911
law 11958
subst 11957 475 11747 11856 11959
subst 11937 11938 11917 11956 11960
refl 11912
law 11962
subst 11936 11911 11917 11961 11963
subst 11916 11918 11864 11935 11964
refl 11913
law 11966
subst 11915 11912 11864 11965 11967
+ 1 11730
= 11731 11969
+ 1082 11912
refl 11971
law 11972
subst 11970 1082 7113 11796 11973
subst 11739 11913 11865 11968 11974
subst 11739 11865 11742 11910 11975
subst 11739 11742 11743 11862 11976
subst 11733 113 17 11738 11977
subst 11723 475 127 11728 11978
mp 11719 11720 11979
intro 11980
mp 11716 1051 11981
intro 11982
gen 11983
mp 116 1051 11984
intro 11985
dne 11986
mp 11710 1051 11987
intro 11988
gen 11989
mp 131 1051 11990
intro 11991
dne 11992
intro 11993
intro 11994
gen 11995
gen 11996
gen 11997
gen 11998
mp 158 11706 11999
intro 12000
+ 364 112
+ 12002 1
= 12003 133
imp 12004 89
all 12005
imp 12006 89
+ 512 127
+ 12008 1
= 12009 12002
imp 12010 89
all 12011
imp 12012 89
+ 12002 8
= 12014 133
spec 12011 8 1051
+ 12008 18
= 12017 3966
+ 6133 1
= 12017 12019
= 12017 1
+ 112 364
+ 5 12022
+ 1 12023
+ 475 113
+ 6133 3753
= 1 12026
= 12026 1
+ 11747 3966
+ 11749 11671
= 12030 1
+ 1 12022
+ 5 12032
spec 32 12022 6613
+ 364 3966
+ 5 12035
+ 512 11671
+ 17 12037
= 12038 25
= 12037 1
+ 1 12002
+ 5 12008
= 12042 8
spec 6451 112 6452
refl 12041
law 12045
subst 12043 12002 12022 12044 12046
+ 512 8
+ 5 1971
= 12048 12049
+ 519 8
+ 5 3369
= 12051 12052
all 12053
spec 34 364 1051
spec 12054 1 12055
spec 12050 112 12056
subst 12040 12041 12032 12047 12057
refl 12036
law 12059
subst 12039 12035 12032 12058 12060
+ 11749 1
+ 17 1971
= 12062 12063
spec 6248 364 6249
spec 12064 3966 12065
subst 12031 12036 12033 12061 12066
subst 12031 12033 12024 12034 12067
+ 11747 113
+ 11749 3753
= 12070 12062
refl 12069
law 12072
subst 12071 113 3966 11314 12073
+ 1 3753
= 12026 12075
refl 12025
law 12077
subst 12076 475 11747 11856 12078
subst 12028 12069 12029 12074 12079
subst 12028 12029 12024 12068 12080
subst 12027 12025 12024 12081 12078
+ 12022 13
+ 127 512
+ 12084 6299
= 12085 1
+ 1 11747
+ 112 12087
+ 5 11749
+ 127 12089
= 12090 1
+ 112 11747
+ 1 12092
+ 127 11749
+ 5 12094
= 12095 8
+ 127 25
= 12097 11657
spec 6756 5 6757
spec 12098 364 12099
refl 12093
law 12101
subst 12096 12092 12023 12100 12102
spec 6766 11747 6767
subst 12091 12093 12024 12103 12104
+ 364 13
+ 112 12106
+ 512 6299
+ 127 12108
= 12109 128
= 12108 1
+ 1 475
+ 5 6133
= 12113 8
refl 12112
law 12115
subst 12114 475 11747 11856 12116
spec 12050 5 12056
subst 12111 12112 12087 12117 12118
refl 12107
law 12120
subst 12110 12106 12087 12119 12121
+ 12084 1
+ 127 1971
= 12123 12124
+ 475 1
= 12126 6753
all 12127
spec 23 112 1051
spec 12128 364 12129
spec 12125 13 12130
subst 12086 12107 12088 12122 12131
subst 12086 12088 12024 12105 12132
+ 12022 8
+ 12084 18
= 12135 12123
refl 12134
law 12137
subst 12136 8 13 6555 12138
+ 1 18
= 12017 12140
refl 12014
law 12142
subst 12141 12002 12022 12044 12143
subst 12021 12134 12083 12139 12144
subst 12021 12083 12024 12133 12145
subst 12021 12024 12025 12082 12146
subst 12020 113 17 11738 12147
subst 12018 475 127 11728 12148
mp 12015 12016 12149
intro 12150
mp 12013 1051 12151
intro 12152
gen 12153
mp 116 1051 12154
intro 12155
dne 12156
mp 12007 1051 12157
intro 12158
gen 12159
mp 131 1051 12160
intro 12161
dne 12162
intro 12163
intro 12164
gen 12165
gen 12166
gen 12167
gen 12168
mp 145 12001 12169
intro 12170
= 6764 17
spec 1968 8 1051
+ 364 18
= 12174 1
= 12174 13
= 1 3580
subst 12177 3753 112 1051 3760
refl 112
law 12179
subst 8166 112 3753 12178 12180
+ 1 11671
+ 3580 5
= 1 12183
= 12183 1
+ 3963 5
= 12186 1
+ 5 2097
spec 32 127 6613
+ 17 475
= 12190 25
spec 6520 1 6521
refl 6765
law 12193
subst 12191 128 2097 12192 12194
+ 3963 1
+ 17 1966
= 12196 12197
spec 6248 127 6249
spec 12198 1 12199
subst 12187 6765 12188 12195 12200
subst 12187 12188 12182 12189 12201
= 12183 13
spec 6520 5 6521
refl 7065
law 12205
subst 12203 3753 11671 12204 12206
subst 12185 11680 12182 12202 12207
subst 12184 7065 12182 12208 12206
+ 127 13
+ 364 6299
= 12211 1
+ 5 3580
= 12213 8
refl 12075
law 12215
subst 12214 3753 11671 12204 12216
all 12050
spec 34 127 1051
spec 12218 1 12219
spec 6755 5 12220
subst 12212 12075 12182 12217 12221
= 12174 1966
refl 6764
law 12224
subst 12223 8 13 6555 12225
subst 12175 12210 12182 12222 12226
subst 12175 12182 7065 12209 12227
subst 12176 3753 112 12181 12228
subst 12175 113 17 11738 12229
mp 12172 12173 12230
intro 12231
mp 1970 1051 12232
intro 12233
gen 12234
mp 116 1051 12235
intro 12236
dne 12237
mp 5803 1051 12238
intro 12239
gen 12240
mp 116 1051 12241
intro 12242
dne 12243
intro 12244
intro 12245
gen 12246
gen 12247
gen 12248
mp 126 12171 12249
intro 12250
= 8942 1
spec 106 0 1051
= 8944 1
subst 12254 5 1 1051 8948
mp 12252 12253 12255
intro 12256
intro 12257
gen 12258
gen 12259
mp 111 12251 12260
intro 12261
= 8969 193
spec 100 51 1051
= 1 6
subst 12265 193 216 8987 11467
subst 8973 216 193 12266 8971
mp 12263 12264 12267
intro 12268
gen 12269
mp 103 12262 12270
intro 12271
spec 95 1 1051
spec 3 1 1051
mp 3 12273 12274
intro 12275
gen 12276
mp 98 12272 12277
intro 12278
= 1232 1
spec 90 0 1051
mp 12280 12281 8977
intro 12282
gen 12283
mp 93 12279 12284
intro 12285
* 69 193
* 5 193
* 17 12288
= 12287 12289
imp 84 12290
all 12291
* 59 0
* 1 0
* 5 12294
= 12293 12295
ind 84
* 69 0
= 12298 1
* 5 0
* 17 0
= 12301 70
= 1 12300
mul0 1
law 12304
refl 12294
law 12306
subst 12303 12294 0 12305 12307
refl 12300
law 12309
subst 12302 0 12294 12308 12310
= 1 12301
mul0 5
law 12313
subst 12312 12300 0 12314 12310
subst 1379 12300 12295 12311 12315
mul0 59
law 12317
subst 12299 0 12295 12316 12318
mp 12296 12297 12319
* 348 6
= 12321 1
+ 82 69
* 348 5
+ 12324 348
= 12325 1
+ 83 69
+ 9659 348
= 12328 1
+ 59 5
* 17 12330
+ 69 17
* 112 12332
= 12333 238
* 17 6
= 1 12335
mulS 5 1
law 12337
refl 12288
law 12339
subst 12336 12288 12330 12338 12340
refl 12331
law 12342
subst 12334 12330 12288 12341 12343
= 1 12333
* 112 957
+ 9659 238
= 12346 12347
spec 7200 59 7201
spec 12348 5 12349
subst 12345 12331 12327 12350 12343
subst 12329 12331 12289 12344 12351
= 12325 8722
refl 12323
law 12354
subst 12353 82 83 1051 12355
subst 12326 12327 12289 12352 12356
mulS 69 1
law 12358
subst 12322 12323 12289 12357 12359
intro 12360
gen 12361
mp 12292 12320 12362
gen 12363
gen 12364
mp 87 12286 12365
intro 12366
+ 112 17
* 12368 5
= 12369 1
* 1 18
* 5 12368
= 12372 1
+ 870 64
+ 6974 6997
= 12375 1
+ 70 64
+ 148 6997
= 12378 939
spec 66 1 1051
spec 65 5 12380
refl 12377
law 12382
subst 12379 64 59 12381 12383
+ 1 6997
= 12375 12385
spec 65 17 12380
refl 12374
law 12388
subst 12386 870 70 12387 12389
subst 12376 12377 77 12384 12390
* 5 113
+ 6974 59
= 12392 12393
spec 73 17 6395
spec 12394 5 12395
subst 12373 12374 77 12391 12396
* 12368 1
* 1 12368
= 12398 12399
spec 66 18 1051
spec 12400 1 12401
subst 12370 12371 77 12397 12402
gen 12403
gen 12404
gen 12405
mp 81 12367 12406
intro 12407
* 17 11491
* 17 193
+ 69 12410
= 12409 12411
imp 72 12412
all 12413
* 5 1232
+ 59 12300
= 12415 12416
ind 72
* 17 8942
= 12419 1
= 69 1
+ 59 0
+ 69 0
= 12423 957
refl 12422
law 12425
subst 12424 0 12300 12315 12426
= 1 12423
add0 59
law 12429
subst 12428 12422 59 12430 12426
subst 12421 12422 12416 12427 12431
= 12419 70
refl 12415
law 12434
subst 12433 1232 1 8977 12435
subst 12420 59 12416 12432 12436
mp 12417 12418 12437
* 112 11505
= 12439 1
* 17 9
s 18
* 112 12442
= 12443 1
+ 68 17
* 112 18
+ 12446 112
= 12447 1
+ 71 17
+ 348 148
+ 12450 112
= 12451 1
+ 70 17
+ 69 12453
+ 148 112
+ 348 12455
= 12456 926
* 112 6
= 1 12458
mulS 17 1
law 12460
refl 12410
law 12462
subst 12459 12410 12453 12461 12463
refl 12454
law 12465
subst 12457 12453 12410 12464 12466
+ 12450 1
+ 348 939
= 12468 12469
+ 1772 1
+ 890 8
= 12471 12472
all 12473
spec 23 69 1051
spec 12474 70 12475
spec 12470 17 12476
subst 12452 12454 12411 12467 12477
= 12447 3966
refl 12445
law 12480
subst 12479 68 71 1051 12481
subst 12448 12449 12411 12478 12482
mulS 17 8
law 12484
subst 12444 12445 12411 12483 12485
= 12439 238
addS 5 1
law 12488
refl 12409
law 12490
subst 12487 11491 9 12489 12491
subst 12440 12441 12411 12486 12492
intro 12493
gen 12494
mp 12414 12438 12495
gen 12496
gen 12497
mp 75 12408 12498
intro 12499
= 12288 10521
imp 65 12501
all 12502
= 12294 48
ind 65
= 12300 1
* 0 5
= 1 12507
spec 49 1 1051
refl 48
law 12510
subst 12508 48 0 12509 12511
subst 12506 0 48 12512 12305
mp 12504 12505 12513
= 12335 1
= 12332 1
+ 64 5
* 6 17
= 1 12518
spec 62 1 1051
spec 61 5 12520
refl 10521
law 12522
subst 12519 10521 12517 12521 12523
= 12332 42
refl 12330
law 12526
subst 12525 59 64 1051 12527
subst 12516 12517 10521 12524 12528
subst 12515 12330 10521 12529 12338
intro 12530
gen 12531
mp 12503 12514 12532
gen 12533
mp 67 12500 12534
intro 12535
* 6 193
+ 12288 193
= 12537 12538
imp 61 12539
all 12540
+ 12294 0
= 10644 12542
ind 61
= 10648 1
+ 12300 0
= 1 12546
add0 12294
law 12548
refl 12542
law 12550
subst 12547 12542 12294 12549 12551
subst 1379 12294 12542 12552 12308
subst 12545 0 12542 12553 10652
mp 12543 12544 12554
* 168 6
= 12556 1
+ 2000 168
= 12558 1
+ 60 6
+ 69 5
+ 12561 168
= 12562 1
+ 60 5
s 12564
+ 12561 17
s 12566
= 12567 1
+ 12330 1
s 12569
+ 12332 5
s 12571
= 12572 1
+ 12330 193
+ 12332 6
= 12575 11493
refl 12574
law 12577
subst 12576 12330 12288 12341 12578
= 1 12575
addS 12330 1
law 12581
subst 12580 12574 12570 12582 12578
subst 12573 12574 12538 12579 12583
= 12567 193
+ 12561 1
+ 957 5
= 12586 12587
+ 445 1
+ 926 5
= 12589 12590
all 12591
spec 29 59 1051
spec 12592 1 12593
spec 12588 5 12594
refl 12565
law 12596
subst 12585 12564 12569 12595 12597
subst 12568 12570 12538 12584 12598
addS 60 5
law 12600
subst 12563 12565 12538 12599 12601
= 12558 11497
subst 12603 58 60 1051 10775
subst 12559 12560 12538 12602 12604
mulS 6 1
law 12606
subst 12557 10773 12538 12605 12607
intro 12608
gen 12609
mp 12541 12555 12610
gen 12611
mp 63 12536 12612
intro 12613
* 51 193
= 12615 193
imp 56 12616
all 12617
* 51 0
= 12619 0
ind 56
mul0 51
law 12622
mp 12620 12621 12623
* 51 6
= 12625 1
+ 55 51
+ 6814 51
= 12628 1
+ 55 0
s 12630
+ 6814 0
s 12632
= 12633 1
s 55
s 6814
= 12636 193
refl 12635
law 12638
subst 12637 55 1 1051 12639
= 12633 193
add0 55
law 12642
refl 12631
law 12644
subst 12641 12630 55 12643 12645
subst 12634 12635 193 12640 12646
addS 55 0
law 12648
subst 12629 12631 193 12647 12649
mulS 51 1
law 12651
subst 12626 12627 193 12650 12652
intro 12653
gen 12654
mp 12618 12624 12655
mp 57 12614 12656
intro 12657
= 6341 1
+ 12294 1
+ 12300 5
= 12661 1
= 12661 13
refl 12660
law 12664
subst 12663 12294 0 12305 12665
subst 12662 2 1 12274 12666
mulS 1 0
law 12668
subst 12659 12660 1 12667 12669
gen 12670
mp 54 12658 12671
intro 12672
* 0 193
= 12674 0
imp 49 12675
all 12676
* 0 0
= 12678 0
ind 49
mul0 0
law 12681
mp 12679 12680 12682
* 0 6
= 12684 1
+ 48 0
+ 12507 0
= 12687 1
add0 48
law 12689
subst 12688 48 0 1051 12690
mulS 0 1
law 12692
subst 12685 12686 0 12691 12693
intro 12694
gen 12695
mp 12677 12683 12696
mp 50 12673 12697
intro 12698
= 113 25
imp 12700 1459
= 128 8
imp 12702 1533
all 12703
spec 40 17 1051
spec 12704 5 12705
spec 12701 1 12706
= 135 1
= 11553 1
spec 14 5 8970
subst 12709 13 8 12710 1051
subst 12708 42 8 12711 11589
mp 36 12707 12712
intro 12713
gen 12714
gen 12715
gen 12716
mp 47 12699 12717
intro 12718
+ 17 193
= 12720 11491
imp 12721 37
imp 38 12722
all 12723
= 8942 1232
imp 12725 104
ind 38
subst 12254 1232 1 8977 1051
subst 907 8942 1 12728 11510
intro 12729
mp 12726 12727 12730
= 11548 9
inj 25 8
law 12733
+ 112 6
= 12735 1
subst 12736 11491 9 12489 1051
= 1 12735
addS 17 1
law 12739
refl 12720
law 12741
subst 12738 12720 11548 12740 12742
subst 11551 12720 9 12737 12743
mp 12732 12734 12744
mp 36 1051 12745
intro 12746
intro 12747
gen 12748
mp 12724 12731 12749
gen 12750
gen 12751
mp 41 12719 12752
intro 12753
+ 112 18
= 12755 1
+ 12368 5
= 12757 1
+ 6299 1
+ 17 112
+ 12760 1
= 12761 7043
spec 6248 17 6249
spec 12762 1 12763
= 12757 13
spec 3967 5 3968
refl 19
law 12767
subst 12765 18 6299 12766 12768
subst 12758 12759 31 12764 12769
= 1 12757
+ 12368 1
= 12772 7042
spec 7067 5 7068
spec 12773 1 12774
subst 12771 19 20 12775 12768
subst 12756 19 31 12770 12776
gen 12777
gen 12778
gen 12779
mp 35 12754 12780
intro 12781
+ 17 13
+ 135 17
= 1 12784
spec 7067 1 7068
spec 6247 5 12786
refl 26
law 12788
subst 12785 26 12783 12787 12789
= 12755 113
refl 20
law 12792
subst 12791 8 13 6555 12793
subst 12756 12783 26 12790 12794
subst 12758 20 26 12795 12775
gen 12796
gen 12797
gen 12798
mp 30 12782 12799
intro 12800
+ 18 193
+ 17 11491
= 12802 12803
imp 21 12804
all 12805
+ 8 0
+ 5 1232
= 12807 12808
ind 21
+ 18 0
= 12811 1
= 18 25
= 1 8942
refl 1232
law 12815
subst 12814 1232 1 8977 12816
refl 8
law 12818
subst 12813 1 1232 12817 12819
add0 8
law 12821
subst 12812 8 12808 12820 12822
mp 12809 12810 12823
+ 12368 6
= 12825 1
s 19
s 12757
= 12828 1
s 20
s 12755
= 12831 1
+ 17 9
+ 112 12442
= 12834 113
= 1 11505
subst 12836 11491 9 12489 11521
refl 12833
law 12838
subst 12835 9 11491 12837 12839
= 1 12834
addS 17 8
law 12842
subst 12841 12833 12830 12843 12839
subst 12832 12833 12803 12840 12844
= 12828 193
refl 12827
law 12847
subst 12846 19 20 1051 12848
subst 12829 12830 12803 12845 12849
addS 18 1
law 12851
subst 12826 12827 12803 12850 12852
intro 12853
gen 12854
mp 12806 12824 12855
gen 12856
gen 12857
mp 24 12801 12858
intro 12859
= 11491 8912
imp 14 12861
all 12862
= 1232 2
ind 14
+ 0 5
= 1 12866
refl 2
law 12868
subst 12867 2 1 12274 12869
subst 12252 1 2 12870 8977
mp 12864 12865 12871
= 12442 1
s 13
= 1 8915
spec 11 1 1051
spec 10 5 12876
subst 12875 8912 12874 12877 8989
= 12442 193
refl 9
law 12880
subst 12879 8 13 1051 12881
subst 12873 12874 8912 12878 12882
subst 11506 9 8912 12883 12489
intro 12884
gen 12885
mp 12863 12872 12886
gen 12887
mp 16 12860 12888
intro 12889
+ 6 193
s 11491
= 12891 12892
imp 10 12893
all 12894
+ 193 0
= 12896 8974
ind 10
+ 6 0
= 12899 1
subst 11444 1 1232 12817 11467
add0 193
law 12902
subst 12900 193 8974 12901 12903
mp 12897 12898 12904
+ 168 6
= 12906 1
s 7
s 8918
= 12909 1
s 9
s 12442
= 12912 193
refl 12911
law 12914
subst 12913 9 11491 12837 12915
= 12909 193
refl 12908
law 12918
subst 12917 7 9 1051 12919
subst 12910 12911 12892 12916 12920
addS 6 1
law 12922
subst 12907 12908 12892 12921 12923
intro 12924
gen 12925
mp 12895 12905 12926
gen 12927
mp 12 12890 12928
intro 12929
+ 0 193
= 12931 193
imp 3 12932
all 12933
+ 0 0
= 12935 0
ind 3
add0 0
law 12938
mp 12936 12937 12939
+ 0 6
= 12941 1
s 2
s 12866
= 12944 193
refl 12943
law 12946
subst 12945 2 1 1051 12947
addS 0 1
law 12949
subst 12942 12943 193 12948 12950
intro 12951
gen 12952
mp 12934 12940 12953
mp 4 12930 12954"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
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
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ ((n5 * n10) + (n12 * n6))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + ((n5 * n10) + (n12 * n6)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ ((n11 * n5) + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + ((n11 * n5) + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n7 = (n8 * n6)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((n0 * n2) + n4) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (n0 * n1))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (((n2 = n1) → ((n3 = 0) → False)) → False)))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n6)))) → (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ ((n5 * n10) + (n12 * n6))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + ((n5 * n10) + (n12 * n6)))))) ∧ ((∃ n13 : Nat, (((Nat.succ ((n11 * n5) + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + ((n11 * n5) + n12))))))))))))) → (n7 = (n8 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (((n0 * n2) + n4) = (n0 * n1)))))) → ((((n0 = 0) → (n3 = (n0 * n1))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n0 * n1)))))) → ((n2 = n1) ∧ (n3 = 0))))))))))) :=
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
