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
+ 5 2
* 83 157
s 413
= 412 414
imp 415 10
all 416
imp 417 10
* 2 414
+ 419 4
= 232 420
imp 421 10
all 422
imp 423 10
imp 424 10
imp 418 425
imp 426 10
* 83 173
s 428
= 84 429
imp 430 10
all 431
imp 432 10
* 2 429
+ 434 82
= 150 435
imp 436 10
all 437
imp 438 10
imp 439 10
imp 433 440
imp 441 10
s 83
+ 443 2
= 444 86
imp 445 10
all 446
imp 447 10
+ 91 83
= 40 449
imp 450 10
all 451
imp 452 10
imp 453 10
imp 448 454
imp 455 10
s 26
* 457 157
s 458
= 3 459
imp 460 10
all 461
imp 462 10
* 2 459
+ 464 0
= 232 465
imp 466 10
all 467
imp 468 10
imp 469 10
imp 463 470
imp 471 10
* 457 173
s 473
= 25 474
imp 475 10
all 476
imp 477 10
* 2 474
+ 479 14
= 150 480
imp 481 10
all 482
imp 483 10
imp 484 10
imp 478 485
imp 486 10
* 457 33
s 488
= 32 489
imp 490 10
all 491
imp 492 10
* 2 489
+ 494 6
= 40 495
imp 496 10
all 497
imp 498 10
imp 499 10
imp 493 500
imp 501 10
= 412 150
imp 503 10
all 504
imp 505 10
v n15
* 5 507
s 508
= 3 509
imp 510 10
all 511
imp 512 10
v n16
* 2 509
+ 515 0
= 514 516
imp 517 10
all 518
imp 519 10
imp 520 10
imp 513 521
imp 522 10
* 5 239
s 524
= 25 525
imp 526 10
all 527
imp 528 10
v n14
* 2 525
+ 531 14
= 530 532
imp 533 10
all 534
imp 535 10
imp 536 10
imp 529 537
imp 538 10
* 5 157
s 540
= 32 541
imp 542 10
all 543
imp 544 10
* 2 541
+ 546 6
= 232 547
imp 548 10
all 549
imp 550 10
imp 551 10
imp 545 552
imp 553 10
* 150 4
+ 6 555
s 556
+ 557 2
* 231 514
s 559
= 558 560
imp 561 10
all 562
imp 563 10
v n17
* 2 560
+ 566 556
= 565 567
imp 568 10
all 569
imp 570 10
imp 571 10
imp 564 572
imp 573 10
* 150 0
+ 6 575
s 576
+ 577 2
* 231 530
s 579
= 578 580
imp 581 10
all 582
imp 583 10
* 2 580
+ 585 576
= 507 586
imp 587 10
all 588
imp 589 10
imp 590 10
imp 584 591
imp 592 10
* 14 150
s 594
+ 595 2
= 596 234
imp 597 10
all 598
imp 599 10
+ 240 594
= 239 601
imp 602 10
all 603
imp 604 10
imp 605 10
imp 600 606
imp 607 10
imp 608 10
imp 593 609
imp 610 10
imp 611 10
imp 574 612
imp 613 10
imp 614 10
all 615
imp 616 10
imp 554 617
imp 539 618
imp 523 619
imp 506 620
all 621
all 622
all 623
all 624
* 2 0
+ 6 626
= 14 627
imp 625 628
imp 502 629
imp 487 630
imp 472 631
imp 456 632
imp 442 633
imp 427 634
all 635
all 636
all 637
all 638
all 639
all 640
all 641
all 642
all 643
all 644
all 645
all 646
= 444 102
imp 648 10
all 649
imp 650 10
+ 107 83
= 26 652
imp 653 10
all 654
imp 655 10
imp 656 10
imp 651 657
imp 658 10
= 32 33
imp 660 10
all 661
imp 662 10
* 33 0
+ 6 664
s 665
+ 666 2
s 5
* 668 157
s 669
= 667 670
imp 671 10
all 672
imp 673 10
* 2 670
+ 675 665
= 232 676
imp 677 10
all 678
imp 679 10
imp 680 10
imp 674 681
imp 682 10
* 14 33
s 684
+ 685 2
* 668 173
s 687
= 686 688
imp 689 10
all 690
imp 691 10
* 2 688
+ 693 684
= 150 694
imp 695 10
all 696
imp 697 10
imp 698 10
imp 692 699
imp 700 10
imp 701 10
imp 683 702
imp 703 10
imp 704 10
imp 663 705
imp 706 10
imp 707 10
all 708
imp 709 10
imp 182 710
imp 166 711
imp 149 712
all 713
all 714
all 715
= 25 6
imp 717 10
all 718
imp 719 10
imp 716 720
imp 145 721
imp 130 722
imp 659 723
imp 99 724
all 725
all 726
all 727
all 728
all 729
all 730
all 731
all 732
= 84 100
imp 734 10
all 735
imp 736 10
+ 4 2
= 738 0
imp 739 10
all 740
imp 741 10
s 332
= 444 743
imp 744 10
all 745
imp 746 10
* 2 743
+ 748 83
= 14 749
imp 750 10
all 751
imp 752 10
imp 753 10
imp 747 754
imp 755 10
* 6 173
s 757
+ 758 2
* 336 0
s 760
= 759 761
imp 762 10
all 763
imp 764 10
* 2 761
+ 766 757
= 4 767
imp 768 10
all 769
imp 770 10
imp 771 10
imp 765 772
imp 773 10
imp 64 774
imp 212 775
all 776
all 777
* 457 6
s 779
= 412 780
imp 781 10
all 782
imp 783 10
* 2 780
+ 785 4
= 14 786
imp 787 10
all 788
imp 789 10
imp 790 10
imp 784 791
imp 792 10
imp 793 10
imp 778 794
imp 795 10
imp 796 10
imp 756 797
imp 798 10
imp 799 10
all 800
imp 801 10
imp 802 10
all 803
imp 804 10
= 25 33
imp 806 10
all 807
imp 808 10
imp 809 775
all 810
all 811
* 230 6
s 813
= 3 814
imp 815 10
all 816
imp 817 10
* 2 814
+ 819 0
= 14 820
imp 821 10
all 822
imp 823 10
imp 824 10
imp 818 825
imp 826 10
imp 827 10
imp 812 828
imp 829 10
imp 830 10
imp 756 831
imp 832 10
imp 833 10
all 834
imp 835 10
imp 836 10
all 837
imp 838 10
+ 14 2
= 840 6
imp 841 10
all 842
imp 843 10
imp 839 844
imp 805 845
imp 742 846
imp 737 847
all 848
all 849
all 850
all 851
all 852
+ 230 2
= 854 26
imp 855 10
all 856
imp 857 10
* 100 0
+ 4 859
= 860 14
= 6 82
imp 372 862
* 26 14
+ 864 2
= 865 0
imp 866 10
imp 663 867
imp 868 10
imp 869 10
all 870
imp 871 10
imp 377 872
imp 873 10
imp 863 874
imp 875 10
= 2 14
imp 372 877
= 32 26
imp 879 10
all 880
imp 881 10
+ 378 6
= 883 0
imp 884 10
all 885
imp 886 10
imp 887 10
imp 882 888
imp 889 10
imp 377 890
imp 891 10
imp 878 892
imp 893 10
= 6 0
= 2 4
imp 896 10
imp 895 897
imp 898 10
imp 894 899
imp 876 900
imp 861 901
imp 858 902
all 903
all 904
all 905
all 906
all 907
all 908
imp 909 10
imp 853 910
imp 911 10
imp 912 10
imp 733 913
imp 914 10
imp 915 10
imp 647 916
imp 917 10
imp 918 10
imp 411 919
imp 920 10
imp 921 10
imp 367 922
imp 923 10
imp 924 10
imp 363 925
imp 926 10
imp 927 10
imp 297 928
imp 929 10
imp 930 10
imp 81 931
imp 932 10"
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
* 51 872
s 1114
= 562 1115
imp 1116 89
all 1117
imp 1118 89
* 1 1115
+ 1120 127
= 944 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1119 1126
imp 1127 89
* 51 888
s 1129
= 216 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 0
= 865 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
s 51
+ 1144 1
= 1145 802
imp 1146 89
all 1147
imp 1148 89
+ 807 51
= 690 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1149 1155
imp 1156 89
s 512
* 1158 872
s 1159
= 665 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 112
= 944 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
* 1158 888
s 1174
= 169 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 17
= 865 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
* 1158 519
s 1189
= 7 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 5
= 690 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
= 562 865
imp 1204 89
all 1205
imp 1206 89
v n15
* 561 1208
s 1209
= 665 1210
imp 1211 89
all 1212
imp 1213 89
v n16
* 1 1210
+ 1216 112
= 1215 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1214 1222
imp 1223 89
* 561 951
s 1225
= 169 1226
imp 1227 89
all 1228
imp 1229 89
v n14
* 1 1226
+ 1232 17
= 1231 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1230 1238
imp 1239 89
* 561 872
s 1241
= 7 1242
imp 1243 89
all 1244
imp 1245 89
* 1 1242
+ 1247 5
= 944 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
imp 1246 1253
imp 1254 89
* 865 127
+ 5 1256
s 1257
+ 1258 1
* 943 1215
s 1260
= 1259 1261
imp 1262 89
all 1263
imp 1264 89
v n17
* 1 1261
+ 1267 1257
= 1266 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1265 1273
imp 1274 89
* 865 112
+ 5 1276
s 1277
+ 1278 1
* 943 1231
s 1280
= 1279 1281
imp 1282 89
all 1283
imp 1284 89
* 1 1281
+ 1286 1277
= 1208 1287
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1285 1292
imp 1293 89
* 17 865
s 1295
+ 1296 1
= 1297 946
imp 1298 89
all 1299
imp 1300 89
+ 952 1295
= 951 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1301 1307
imp 1308 89
imp 1309 89
imp 1294 1310
imp 1311 89
imp 1312 89
imp 1275 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1255 1318
imp 1240 1319
imp 1224 1320
imp 1207 1321
all 1322
all 1323
all 1324
all 1325
* 1 112
+ 5 1327
= 17 1328
imp 1326 1329
imp 1203 1330
imp 1188 1331
imp 1173 1332
imp 1157 1333
imp 1143 1334
imp 1128 1335
all 1336
all 1337
all 1338
all 1339
all 1340
all 1341
all 1342
all 1343
all 1344
all 1345
all 1346
all 1347
= 562 112
imp 1349 89
all 1350
imp 1351 89
s 133
+ 1353 1
= 1354 135
imp 1355 89
all 1356
imp 1357 89
imp 108 1358
imp 1352 1359
all 1360
all 1361
all 1362
all 1363
= 1145 817
imp 1365 89
all 1366
imp 1367 89
+ 822 51
= 512 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1368 1374
imp 1375 89
= 7 519
imp 1377 89
all 1378
imp 1379 89
* 519 112
+ 5 1381
s 1382
+ 1383 1
s 561
* 1385 872
s 1386
= 1384 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 1382
= 944 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
* 17 519
s 1401
+ 1402 1
* 1385 888
s 1404
= 1403 1405
imp 1406 89
all 1407
imp 1408 89
* 1 1405
+ 1410 1401
= 865 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1409 1416
imp 1417 89
imp 1418 89
imp 1400 1419
imp 1420 89
imp 1421 89
imp 1380 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 897 1427
imp 881 1428
imp 864 1429
all 1430
all 1431
all 1432
imp 1433 186
imp 860 1434
imp 845 1435
imp 1376 1436
imp 815 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
all 1445
= 70 5
imp 1447 89
all 1448
imp 1449 89
imp 192 108
imp 1450 1451
all 1452
all 1453
s 1042
= 1145 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 51
= 17 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
= 169 0
imp 1469 89
all 1470
imp 1471 89
* 5 364
s 1473
+ 1474 1
* 1046 112
s 1476
= 1475 1477
imp 1478 89
all 1479
imp 1480 89
* 1 1477
+ 1482 1473
= 127 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
imp 325 1490
imp 1472 1491
all 1492
all 1493
imp 1468 89
imp 1494 1495
imp 1496 89
imp 1497 89
imp 1468 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
all 1506
* 168 690
s 1508
= 7 1509
imp 1510 89
all 1511
imp 1512 89
* 1 1509
+ 1514 5
= 888 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1513 1520
imp 1521 89
imp 1522 528
imp 511 1523
all 1524
all 1525
= 169 112
imp 1527 89
all 1528
imp 1529 89
= 364 643
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 641 1535
imp 1536 89
imp 1537 528
imp 1530 1538
imp 1526 1539
all 1540
all 1541
all 1542
all 1543
all 1544
all 1545
all 1546
* 5 519
s 1548
+ 1549 1
= 1550 1477
imp 1551 89
all 1552
imp 1553 89
+ 1482 1548
= 127 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1554 1560
imp 1561 89
imp 325 1562
imp 683 1563
all 1564
all 1565
imp 679 89
imp 1566 1567
imp 1568 89
imp 1569 89
imp 1468 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 169 1158
imp 1579 89
all 1580
imp 1581 89
imp 1582 1563
all 1583
all 1584
* 112 364
s 1586
+ 1587 1
* 1385 5
s 1589
= 1588 1590
imp 1591 89
all 1592
imp 1593 89
* 1 1590
+ 1595 1586
= 17 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1594 1601
imp 1602 89
imp 1603 89
imp 1585 1604
imp 1605 89
imp 1606 89
imp 1468 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1578 1615
all 1616
all 1617
all 1618
imp 1578 89
all 1620
imp 1621 89
all 1622
all 1623
* 5 512
s 1625
+ 1626 1
= 1627 1477
imp 1628 89
all 1629
imp 1630 89
+ 1482 1625
= 127 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1631 1637
imp 1638 89
imp 325 1639
imp 1472 1640
all 1641
all 1642
= 665 1455
imp 1644 89
all 1645
imp 1646 89
+ 1460 112
= 17 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1654 89
imp 1655 89
imp 1643 1656
imp 1657 89
imp 1658 89
imp 1468 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
= 1 51
imp 1667 1668
all 1669
all 1670
= 665 1590
imp 1672 89
all 1673
imp 1674 89
+ 1595 112
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1675 1681
imp 1682 89
imp 1683 89
imp 1585 1684
imp 1685 89
imp 1686 89
imp 1468 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
= 169 519
imp 1696 89
all 1697
imp 1698 89
* 5 690
s 1700
+ 1701 1
= 1702 1477
imp 1703 89
all 1704
imp 1705 89
+ 1482 1700
= 127 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1706 1712
imp 1713 89
imp 325 1714
imp 1699 1715
all 1716
all 1717
* 563 5
s 1719
= 665 1720
imp 1721 89
all 1722
imp 1723 89
* 1 1720
+ 1725 112
= 17 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1724 1731
imp 1732 89
imp 1733 89
imp 1718 1734
imp 1735 89
imp 1736 89
imp 1468 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
= 5 1327
imp 1746 89
imp 1745 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1695 1752
all 1753
all 1754
all 1755
= 562 1720
imp 1757 89
all 1758
imp 1759 89
+ 1725 127
= 17 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1760 1766
imp 1767 89
imp 1768 89
imp 1718 1769
imp 1770 89
imp 1771 89
imp 1468 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1745 104
imp 1780 1781
all 1782
all 1783
all 1784
all 1785
* 5 888
s 1787
+ 1788 1
= 1789 1477
imp 1790 89
all 1791
imp 1792 89
+ 1482 1787
= 127 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1793 1799
imp 1800 89
imp 325 1801
imp 683 1802
all 1803
all 1804
imp 1805 1567
imp 1806 89
imp 1807 89
imp 1468 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
+ 690 512
= 169 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 1802
all 1822
all 1823
* 364 112
s 1825
+ 1826 1
+ 512 127
s 1828
* 1829 5
s 1830
= 1827 1831
imp 1832 89
all 1833
imp 1834 89
* 1 1831
+ 1836 1825
= 17 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1835 1842
imp 1843 89
imp 1844 89
imp 1824 1845
imp 1846 89
imp 1847 89
imp 1468 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1816 1856
all 1857
all 1858
imp 1578 1859
all 1860
all 1861
all 1862
imp 925 1802
all 1864
all 1865
* 1158 5
s 1867
= 562 1868
imp 1869 89
all 1870
imp 1871 89
* 1 1868
+ 1873 127
= 17 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1872 1879
imp 1880 89
imp 1881 89
imp 1866 1882
imp 1883 89
imp 1884 89
imp 1468 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1699 1802
all 1894
all 1895
imp 1896 1734
imp 1897 89
imp 1898 89
imp 1468 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 1450
imp 1893 1908
imp 132 1909
all 1910
all 1911
all 1912
all 1913
all 1914
imp 1578 229
all 1916
all 1917
imp 229 1918
all 1919
= 216 364
imp 1921 89
all 1922
imp 1923 89
imp 1907 108
imp 1893 1925
imp 132 1926
imp 1924 1927
all 1928
all 1929
all 1930
all 1931
all 1932
imp 750 191
+ 148 1
= 1935 127
imp 1936 89
imp 756 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 493 1942
imp 1943 89
imp 1934 1944
imp 1945 89
imp 1946 104
imp 768 1947
all 1948
all 1949
all 1950
all 1951
imp 787 768
all 1953
all 1954
all 1955
all 1956
= 5 112
imp 750 1958
+ 238 17
= 1960 127
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1530 1965
imp 1966 89
imp 493 1967
imp 1968 89
imp 1959 1969
imp 1970 89
imp 782 104
imp 1971 1972
all 1973
all 1974
all 1975
all 1976
imp 787 782
all 1978
all 1979
all 1980
all 1981
+ 563 1
= 1983 512
imp 1984 89
all 1985
imp 1986 89
+ 127 1825
= 1988 17
imp 1078 751
* 512 17
+ 1991 1
= 1992 112
imp 1993 89
imp 1380 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1083 1999
imp 2000 89
imp 1990 2001
imp 2002 89
= 1 17
imp 1078 2004
= 7 512
imp 2006 89
all 2007
imp 2008 89
+ 1084 5
= 2010 112
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2009 2015
imp 2016 89
imp 1083 2017
imp 2018 89
imp 2005 2019
imp 2020 89
= 1 127
imp 2022 89
imp 1958 2023
imp 2024 89
imp 2021 2025
imp 2003 2026
imp 1989 2027
imp 1987 2028
all 2029
all 2030
all 2031
all 2032
all 2033
all 2034
imp 2035 89
imp 1933 2036
imp 2037 89
imp 2038 89
imp 1446 2039
imp 2040 89
imp 2041 89
imp 1348 2042
imp 2043 89
imp 2044 89
imp 1113 2045
imp 2046 89
imp 2047 89
imp 1077 2048
imp 2049 89
imp 2050 89
imp 1073 2051
imp 2052 89
imp 2053 89
imp 1009 2054
imp 2055 89
hyp
mp 716 2057 2057
mp 1009 2057 2057
mp 1073 2057 2057
mp 1077 2057 2057
mp 1113 2057 2057
mp 1348 2057 2057
mp 1446 2057 2057
mp 1933 2057 2057
mp 2035 2065 2057
intro 2066
mp 2038 2064 2067
intro 2068
mp 2041 2063 2069
intro 2070
mp 2044 2062 2071
intro 2072
mp 2047 2061 2073
intro 2074
mp 2050 2060 2075
intro 2076
mp 2053 2059 2077
intro 2078
mp 2056 2058 2079
intro 2080
intro 2081
= 112 0
imp 1078 2083
* 512 127
+ 2085 1
= 2086 112
imp 2087 89
imp 1380 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 1083 2093
imp 2094 89
imp 2084 2095
imp 2096 89
= 512 0
imp 2098 750
= 216 519
imp 2100 89
all 2101
imp 2102 89
= 7 690
imp 2104 89
all 2105
imp 2106 89
+ 1381 1
= 2108 127
imp 2109 89
imp 2107 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2103 2115
imp 2116 89
imp 2099 2117
imp 2118 89
imp 2098 191
* 519 5
+ 2121 1
= 2122 127
imp 2123 89
imp 2107 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2103 2129
imp 2130 89
imp 2120 2131
imp 2132 89
imp 2133 738
imp 2119 2134
imp 898 751
* 690 17
+ 2137 1
= 2138 364
imp 2139 89
imp 907 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 903 2145
imp 2146 89
imp 2136 2147
imp 2148 89
imp 898 191
* 690 5
+ 2151 1
= 2152 364
imp 2153 89
imp 907 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 903 2159
imp 2160 89
imp 2150 2161
imp 2162 89
imp 2163 104
imp 2149 2164
all 2165
= 757 512
imp 2167 89
imp 756 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 493 2173
imp 2174 89
imp 752 2175
imp 2176 89
= 1935 512
imp 2178 89
imp 756 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 493 2184
imp 2185 89
imp 1934 2186
imp 2187 89
imp 2188 104
imp 2177 2189
all 2190
all 2191
spec 1951 17 2057
spec 2192 364 2193
spec 2166 5 2194
spec 2135 112 2195
mp 2003 2196 2057
+ 1825 127
= 2198 17
imp 2199 89
imp 1987 2200
imp 2201 89
= 127 0
imp 2098 2203
* 519 364
+ 2205 1
= 2206 127
imp 2207 89
imp 2107 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2103 2213
imp 2214 89
imp 2204 2215
imp 2216 89
imp 2090 2217
imp 2126 2149
all 2219
= 783 364
imp 2221 89
imp 423 2222
imp 2223 89
imp 2224 2177
all 2225
all 2226
spec 1956 17 2057
spec 2227 364 2228
spec 2220 112 2229
spec 2218 127 2230
mp 1987 2057 2057
+ 2085 364
= 2233 1
+ 1586 127
+ 364 2085
= 1 2236
= 2236 1
+ 127 1586
+ 364 1
+ 1 364
= 2240 2241
spec 15 127 2057
spec 2242 1586 2243
= 2236 2240
* 1 512
= 1084 2246
spec 66 364 2057
spec 2247 112 2248
refl 1988
law 2250
subst 2245 1825 1586 2249 2251
subst 2238 2239 2235 2244 2252
subst 2237 1988 2235 2253 2251
= 2233 2241
refl 2198
law 2256
subst 2255 1825 1586 2249 2257
subst 2234 2235 1988 2254 2258
subst 2234 1988 17 2057 2259
mp 2199 2232 2260
intro 2261
mp 2202 2231 2262
mp 2097 2197 2263
mp 1958 2057 2264
= 127 17
imp 1078 2266
+ 1084 364
= 2268 112
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 1987 2273
imp 2274 89
imp 1083 2275
imp 2276 89
imp 2267 2277
imp 2278 89
imp 2098 1958
* 519 1
+ 2281 17
= 2282 127
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 1699 2287
imp 2288 89
imp 2103 2289
imp 2290 89
imp 2280 2291
imp 2292 89
imp 2098 769
+ 2281 5
= 2295 127
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 1380 2300
imp 2301 89
imp 2103 2302
imp 2303 89
imp 2294 2304
imp 2305 89
imp 2306 104
imp 2293 2307
= 5 127
imp 898 2309
= 927 364
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 925 2315
imp 2316 89
imp 903 2317
imp 2318 89
imp 2310 2319
imp 2320 89
imp 898 2022
+ 926 5
= 2323 364
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2107 2328
imp 2329 89
imp 903 2330
imp 2331 89
imp 2322 2332
imp 2333 89
imp 2334 104
imp 2321 2335
all 2336
= 5 364
imp 750 2338
= 1960 512
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 1530 2344
imp 2345 89
imp 493 2346
imp 2347 89
imp 2339 2348
imp 2349 89
= 1 364
imp 750 2351
= 771 512
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 423 2357
imp 2358 89
imp 493 2359
imp 2360 89
imp 2352 2361
imp 2362 89
imp 2363 104
imp 2350 2364
all 2365
all 2366
spec 1976 17 2057
spec 2367 364 2368
spec 2337 1 2369
spec 2308 127 2370
mp 2021 2371 2057
imp 2090 2306
imp 2126 2334
all 2374
imp 2224 2363
all 2376
all 2377
spec 1981 17 2057
spec 2378 364 2379
spec 2375 112 2380
spec 2373 127 2381
mp 2202 2382 2262
mp 2279 2372 2383
mp 2022 2265 2384
intro 2385
intro 2386
intro 2387
intro 2388
intro 2389
gen 2390
gen 2391
gen 2392
gen 2393
gen 2394
gen 2395
mp 2035 2082 2396
intro 2397
= 0 17
= 0 1
imp 2400 89
imp 229 2401
spec 189 0 2057
spec 2402 17 2403
= 216 168
imp 2405 89
all 2406
imp 2407 89
imp 186 229
imp 2408 2409
imp 108 229
imp 225 2411
all 2412
spec 125 51 2057
spec 2413 193 2414
spec 2410 17 2415
imp 97 220
spec 175 0 2057
spec 2417 1 2418
spec 97 1 2057
mp 97 2419 2420
mp 220 2416 2421
mp 423 2057 2057
intro 2423
intro 2424
mp 786 2057 2425
intro 2426
dne 2427
mp 423 2422 2428
mp 493 2404 2429
refl 17
law 2431
subst 769 17 0 2057 2432
mp 2399 2430 2433
intro 2434
dne 2435
intro 2436
mp 770 2057 2437
mp 423 2057 2428
spec 773 5 2057
mp 784 2057 2057
intro 2441
intro 2442
mp 786 2057 2443
intro 2444
dne 2445
mp 784 2440 2446
intro 2447
mp 775 2439 2448
intro 2449
intro 2450
mp 779 2438 2451
intro 2452
intro 2453
gen 2454
gen 2455
gen 2456
gen 2457
mp 1982 2398 2458
intro 2459
imp 750 89
= 665 127
imp 2462 89
all 2463
imp 2464 89
imp 2465 1962
imp 2466 89
* 127 1
+ 2468 17
= 2469 364
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 1028 2474
imp 2475 89
= 112 17
imp 720 2471
imp 2478 89
imp 2477 89
imp 104 2480
= 562 364
imp 2482 89
all 2483
imp 2484 89
+ 731 112
= 2486 364
imp 2487 89
imp 2485 2488
imp 2489 89
* 364 17
+ 2491 127
= 2492 512
imp 2493 89
imp 1987 2494
imp 2495 89
* 364 5
+ 2497 1
= 2498 512
imp 2499 89
imp 2009 2500
imp 2501 89
= 127 1
imp 2503 89
imp 37 2504
imp 2505 89
imp 2502 2506
imp 2496 2507
+ 1158 1
= 2509 519
imp 2510 89
all 2511
imp 2512 89
* 512 112
+ 2514 364
= 2515 519
imp 2516 89
imp 2513 2517
imp 2518 89
* 512 5
+ 2520 1
= 2521 519
imp 2522 89
imp 1380 2523
imp 2524 89
= 364 1
imp 2526 89
imp 737 2527
imp 2528 89
imp 2525 2529
imp 2519 2530
all 2531
= 665 690
imp 2533 89
all 2534
imp 2535 89
* 519 127
+ 2537 17
= 2538 690
imp 2539 89
imp 2536 2540
imp 2541 89
= 2122 690
imp 2543 89
imp 2107 2544
imp 2545 89
= 127 5
imp 2547 739
imp 2548 89
imp 2546 2549
imp 2542 2550
all 2551
all 2552
= 665 888
imp 2554 89
all 2555
imp 2556 89
+ 908 17
= 2558 888
imp 2559 89
imp 2557 2560
imp 2561 89
= 2152 888
imp 2563 89
imp 907 2564
imp 2565 89
imp 2566 741
imp 2562 2567
all 2568
all 2569
all 2570
= 722 865
imp 2572 89
imp 720 2573
imp 2574 89
= 732 865
imp 2576 89
imp 730 2577
imp 2578 89
imp 2579 741
imp 2575 2580
all 2581
all 2582
all 2583
all 2584
spec 748 364 2057
spec 2585 127 2586
spec 2571 5 2587
spec 2553 112 2588
spec 2532 1 2589
spec 2508 17 2590
mp 2490 2591 2057
mp 2479 2592 2057
mp 2477 2057 2057
intro 2594
intro 2595
mp 2481 2593 2596
intro 2597
dne 2598
intro 2599
mp 720 2057 2057
mp 2470 2601 2057
intro 2602
mp 2479 2600 2603
mp 2477 2057 2604
intro 2605
gen 2606
mp 2472 2057 2607
intro 2608
dne 2609
intro 2610
mp 2473 2057 2057
intro 2612
intro 2613
mp 2475 2057 2614
intro 2615
dne 2616
mp 2473 2611 2617
intro 2618
mp 1028 2057 2057
intro 2620
intro 2621
mp 2475 2057 2622
intro 2623
dne 2624
mp 1028 2619 2625
intro 2626
imp 2083 2309
imp 359 2476
imp 2629 89
imp 2628 2630
mp 2629 2057 2057
intro 2632
intro 2633
mp 2631 2057 2634
intro 2635
dne 2636
= 0 112
imp 2638 89
= 2 127
imp 2640 89
all 2641
imp 2642 89
imp 2401 229
imp 97 2644
spec 210 0 2057
spec 2645 112 2646
spec 97 112 2057
mp 2643 2647 2648
refl 0
law 2650
subst 191 0 112 2057 2651
mp 2083 2057 2652
intro 2653
mp 2639 2649 2654
mp 359 2637 2655
mp 2476 2627 2656
intro 2657
mp 2465 2057 2057
mp 1961 2659 2057
intro 2660
mp 2467 2658 2661
mp 37 2057 2662
intro 2663
gen 2664
mp 1963 2057 2665
intro 2666
dne 2667
intro 2668
mp 1964 2057 2057
intro 2670
intro 2671
mp 1966 2057 2672
intro 2673
dne 2674
mp 1964 2669 2675
intro 2676
mp 1530 2057 2057
intro 2678
intro 2679
mp 1966 2057 2680
intro 2681
dne 2682
mp 1530 2677 2683
intro 2684
mp 1968 2057 2057
intro 2686
intro 2687
mp 1970 2057 2688
intro 2689
dne 2690
imp 2399 89
= 2 112
imp 2693 89
all 2694
imp 2695 89
spec 2645 17 2646
spec 97 17 2057
mp 2696 2697 2698
subst 191 0 17 2057 2651
mp 750 2057 2700
intro 2701
mp 2692 2699 2702
mp 493 2691 2703
mp 1967 2685 2704
mp 104 2057 2705
intro 2706
mp 770 2057 2057
intro 2708
intro 2709
mp 781 2057 2710
intro 2711
dne 2712
mp 750 2713 2057
refl 1
law 2715
subst 1066 1 112 2714 2716
mp 1959 2057 2057
intro 2718
intro 2719
mp 1970 2057 2720
intro 2721
dne 2722
mp 750 2723 2057
subst 738 112 1 2717 2724
mp 104 2057 2725
intro 2726
mp 2461 2707 2727
intro 2728
dne 2729
intro 2730
intro 2731
gen 2732
gen 2733
gen 2734
gen 2735
mp 1977 2460 2736
intro 2737
mp 752 2057 2437
spec 762 1 2057
mp 787 2740 2057
intro 2741
intro 2742
mp 765 2739 2743
intro 2744
intro 2745
gen 2746
gen 2747
gen 2748
gen 2749
mp 1957 2738 2750
intro 2751
mp 765 2057 2057
intro 2753
intro 2754
mp 767 2057 2755
intro 2756
dne 2757
mp 493 2758 2703
= 147 364
imp 2760 89
imp 730 2761
imp 2762 89
imp 2763 89
all 2764
imp 2083 751
imp 2765 89
imp 359 2767
imp 2768 89
imp 2766 2769
mp 2768 2057 2057
intro 2771
intro 2772
mp 2770 2057 2773
intro 2774
dne 2775
mp 359 2776 2655
imp 2477 187
+ 721 5
= 2779 364
imp 2780 89
imp 511 2781
imp 2782 89
= 665 512
imp 2784 89
all 2785
imp 2786 89
* 364 127
+ 2788 17
= 2789 512
imp 2790 89
imp 2787 2791
imp 2792 89
+ 1825 1
= 2794 512
imp 2795 89
imp 2009 2796
imp 2797 89
= 127 112
imp 2799 739
imp 2800 89
imp 2798 2801
imp 2793 2802
= 562 519
imp 2804 89
all 2805
imp 2806 89
* 512 364
+ 2808 112
= 2809 519
imp 2810 89
imp 2807 2811
imp 2812 89
= 364 5
= 112 1
imp 2815 89
imp 2814 2816
imp 2817 89
imp 2525 2818
imp 2813 2819
all 2820
* 519 512
+ 2822 17
= 2823 690
imp 2824 89
imp 2536 2825
imp 2826 89
= 512 5
imp 2828 739
imp 2829 89
imp 2546 2830
imp 2827 2831
all 2832
all 2833
spec 2571 112 2587
spec 2834 5 2835
spec 2821 17 2836
spec 2803 1 2837
mp 2783 2838 2057
mp 2763 2839 2057
mp 2778 2840 2596
intro 2841
dne 2842
intro 2843
mp 2760 2057 2057
intro 2845
intro 2846
mp 2762 2057 2847
intro 2848
dne 2849
mp 2760 2844 2850
intro 2851
mp 730 2057 2057
intro 2853
intro 2854
mp 2762 2057 2855
intro 2856
dne 2857
mp 730 2852 2858
intro 2859
mp 2763 2860 2057
mp 2477 2057 2861
intro 2862
gen 2863
mp 2765 2777 2864
intro 2865
dne 2866
intro 2867
mp 758 2057 2057
intro 2869
intro 2870
mp 760 2057 2871
intro 2872
dne 2873
mp 758 2868 2874
intro 2875
mp 756 2057 2057
intro 2877
intro 2878
mp 760 2057 2879
intro 2880
dne 2881
mp 756 2876 2882
intro 2883
mp 761 2884 2057
mp 37 2057 2885
intro 2886
gen 2887
mp 763 2759 2888
intro 2889
dne 2890
mp 104 2057 2891
intro 2892
mp 1934 2057 2057
intro 2894
intro 2895
mp 1945 2057 2896
intro 2897
dne 2898
mp 750 2899 2057
subst 1066 1 0 2900 2716
mp 752 2057 2057
intro 2902
intro 2903
mp 767 2057 2904
intro 2905
dne 2906
mp 750 2907 2057
subst 738 0 1 2901 2908
mp 104 2057 2909
intro 2910
mp 2461 2893 2911
intro 2912
dne 2913
intro 2914
intro 2915
gen 2916
gen 2917
gen 2918
gen 2919
mp 1952 2752 2920
intro 2921
= 238 5
imp 2923 89
all 2924
imp 2925 89
imp 192 121
imp 2926 2927
spec 1453 5 2057
spec 2928 1 2929
= 2240 127
imp 2931 89
all 2932
imp 2933 89
= 169 888
imp 2935 89
all 2936
imp 2937 89
* 5 865
s 2939
+ 2940 1
= 2941 1477
imp 2942 89
all 2943
imp 2944 89
+ 1482 2939
= 127 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2945 2951
imp 2952 89
imp 325 2953
imp 2938 2954
all 2955
all 2956
s 519
* 2958 5
s 2959
= 1983 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 364
= 17 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
imp 2973 89
imp 2957 2974
imp 2975 89
imp 2976 89
imp 1468 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 925 2954
all 2986
all 2987
= 665 1868
imp 2989 89
all 2990
imp 2991 89
+ 1873 112
= 17 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2992 2998
imp 2999 89
imp 3000 89
imp 2988 3001
imp 3002 89
imp 3003 89
imp 1468 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 2926
imp 2985 3013
imp 2934 3014
+ 512 1
= 3016 364
imp 3017 89
all 3018
imp 3019 89
= 169 865
imp 3021 89
all 3022
imp 3023 89
* 5 872
s 3025
+ 3026 1
= 3027 1477
imp 3028 89
all 3029
imp 3030 89
+ 1482 3025
= 127 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3031 3037
imp 3038 89
imp 325 3039
imp 3024 3040
all 3041
all 3042
s 690
* 3044 5
s 3045
= 562 3046
imp 3047 89
all 3048
imp 3049 89
* 1 3046
+ 3051 127
= 17 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3050 3057
imp 3058 89
imp 3059 89
imp 3043 3060
imp 3061 89
imp 3062 89
imp 1468 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 2938 3040
all 3072
all 3073
= 665 2960
imp 3075 89
all 3076
imp 3077 89
+ 2965 112
= 17 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3078 3084
imp 3085 89
imp 3086 89
imp 3074 3087
imp 3088 89
imp 3089 89
imp 1468 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 1450
imp 3071 3099
imp 3020 3100
all 3101
+ 519 1
= 3103 112
imp 3104 89
all 3105
imp 3106 89
= 169 872
imp 3108 89
all 3109
imp 3110 89
* 5 944
s 3112
+ 3113 1
= 3114 1477
imp 3115 89
all 3116
imp 3117 89
+ 1482 3112
= 127 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3118 3124
imp 3125 89
imp 325 3126
imp 3111 3127
all 3128
all 3129
s 888
* 3131 5
s 3132
= 562 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 127
= 17 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
imp 3146 89
imp 3130 3147
imp 3148 89
imp 3149 89
imp 1468 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 1699 3127
all 3159
all 3160
imp 3161 1734
imp 3162 89
imp 3163 89
imp 1468 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 1450
imp 3158 3173
imp 3107 3174
all 3175
all 3176
* 5 951
s 3178
+ 3179 1
= 3180 1477
imp 3181 89
all 3182
imp 3183 89
+ 1482 3178
= 127 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3184 3190
imp 3191 89
imp 325 3192
imp 925 3193
all 3194
all 3195
imp 3196 1882
imp 3197 89
imp 3198 89
imp 1468 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 1699 3193
all 3208
all 3209
imp 3210 1734
imp 3211 89
imp 3212 89
imp 1468 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 1450
imp 3207 3222
imp 132 3223
all 3224
all 3225
all 3226
spec 1914 127 2057
spec 3227 112 3228
spec 3177 17 3229
spec 3102 5 3230
spec 3015 1 3231
mp 132 3232 2057
mp 1893 3233 2057
mp 1907 3234 2057
mp 1450 2930 3235
spec 2402 1 2403
imp 3012 229
imp 683 3040
all 3239
all 3240
imp 3241 1567
imp 3242 89
imp 3243 89
imp 1468 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 229
all 3253
spec 1919 127 2057
mp 1924 3255 2057
spec 3254 17 3256
spec 3238 1 3257
mp 1907 3258 2057
mp 229 3237 3259
subst 1066 1 0 2057 2716
mp 2400 3260 3261
intro 3262
mp 192 3236 3263
intro 3264
intro 3265
intro 3266
intro 3267
gen 3268
gen 3269
gen 3270
gen 3271
gen 3272
mp 1933 2922 3273
intro 3274
imp 1695 229
all 3276
imp 1917 3277
all 3278
imp 1667 229
all 3280
ind 1917
imp 1472 1563
all 3283
all 3284
imp 3285 1656
imp 3286 89
imp 3287 89
imp 1468 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 1668
spec 1670 5 2057
spec 3297 1 3298
mp 1667 3299 2057
subst 1066 1 51 3300 2716
spec 92 51 2057
subst 229 51 1 3301 3302
intro 3303
gen 3304
mp 3281 3282 3305
= 169 2958
imp 3307 89
all 3308
imp 3309 89
imp 3310 1715
all 3311
all 3312
* 943 5
s 3314
= 665 3315
imp 3316 89
all 3317
imp 3318 89
* 1 3315
+ 3320 112
= 17 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3319 3326
imp 3327 89
imp 3328 89
imp 3313 3329
imp 3330 89
imp 3331 89
imp 1468 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 1866 3001
imp 3341 89
imp 3342 89
imp 1468 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
* 1 127
= 5 3352
imp 3353 89
imp 3351 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3340 3359
imp 1582 1802
all 3361
all 3362
imp 3363 1684
imp 3364 89
imp 3365 89
imp 1468 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 1699 2954
all 3375
all 3376
imp 3377 1734
imp 3378 89
imp 3379 89
imp 1468 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
* 1 364
= 5 3389
imp 3390 89
imp 3388 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3374 3396
all 3397
spec 1755 17 2057
spec 3398 5 3399
spec 3360 1 3400
mp 1695 3401 2057
mp 1746 2057 2057
intro 3403
intro 3404
mp 1748 2057 3405
intro 3406
dne 3407
refl 5
law 3409
subst 2004 5 1327 3408 3410
spec 236 1 2057
spec 235 112 3412
imp 3351 229
spec 3414 1 2057
mp 1745 2057 2057
intro 3416
intro 3417
mp 1748 2057 3418
intro 3419
dne 3420
mp 1745 3415 3421
mp 229 3413 3422
mp 359 3423 2057
subst 229 1327 5 3411 3424
mp 225 2057 3425
intro 3426
gen 3427
mp 1751 3402 3428
intro 3429
dne 3430
intro 3431
gen 3432
intro 3433
gen 3434
mp 3279 3306 3435
intro 3436
gen 3437
mp 1920 3275 3438
intro 3439
imp 3252 89
all 3441
imp 683 3127
all 3443
all 3444
imp 3445 1567
imp 3446 89
imp 3447 89
imp 1468 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
spec 1623 364 2057
spec 3459 1 3460
= 2468 112
imp 3462 89
all 3463
imp 3464 89
* 364 1
= 3466 5
imp 3467 89
all 3468
imp 3469 89
imp 3074 2974
imp 3471 89
imp 3472 89
imp 1468 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
s 2514
+ 3482 1
= 3483 2960
imp 3484 89
all 3485
imp 3486 89
+ 2965 2514
= 17 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3487 3493
imp 3494 89
imp 3495 89
imp 3074 3496
imp 3497 89
imp 3498 89
imp 1468 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3024 3127
all 3508
all 3509
s 2537
+ 3511 1
= 3512 3046
imp 3513 89
all 3514
imp 3515 89
+ 3051 2537
= 17 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3516 3522
imp 3523 89
imp 3524 89
imp 3510 3525
imp 3526 89
imp 3527 89
imp 1468 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
= 665 3046
imp 3537 89
all 3538
imp 3539 89
+ 3051 112
= 17 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3540 3546
imp 3547 89
imp 3548 89
imp 3510 3549
imp 3550 89
imp 3551 89
imp 1468 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
= 731 1
imp 3560 3561
imp 3536 3562
imp 3111 3193
all 3564
all 3565
imp 3566 3147
imp 3567 89
imp 3568 89
imp 1468 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
= 665 3133
imp 3578 89
all 3579
imp 3580 89
+ 3138 112
= 17 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3581 3587
imp 3588 89
imp 3589 89
imp 3566 3590
imp 3591 89
imp 3592 89
imp 1468 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 104
imp 3577 3602
all 3603
* 5 1231
s 3605
+ 3606 1
= 3607 1477
imp 3608 89
all 3609
imp 3610 89
+ 1482 3605
= 127 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3611 3617
imp 3618 89
imp 325 3619
imp 1699 3620
all 3621
all 3622
imp 3623 1769
imp 3624 89
imp 3625 89
imp 1468 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3623 1734
imp 3635 89
imp 3636 89
imp 1468 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 104
imp 3634 3646
all 3647
all 3648
spec 1785 512 2057
spec 3649 127 3650
spec 3604 238 3651
spec 3563 17 3652
imp 511 3127
all 3654
all 3655
* 283 5
s 3657
= 3512 3658
imp 3659 89
all 3660
imp 3661 89
* 1 3658
+ 3663 2537
= 17 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3662 3669
imp 3670 89
imp 3671 89
imp 3656 3672
imp 3673 89
imp 3674 89
imp 1468 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
+ 872 519
= 169 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 3127
all 3689
all 3690
s 1381
+ 3692 1
+ 888 364
s 3694
* 3695 5
s 3696
= 3693 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 1381
= 17 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
imp 3710 89
imp 3691 3711
imp 3712 89
imp 3713 89
imp 1468 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3172 3722
imp 683 3193
all 3724
all 3725
imp 3726 1567
imp 3727 89
imp 3728 89
imp 1468 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
+ 944 512
= 169 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 3193
all 3743
all 3744
s 908
+ 3746 1
+ 865 127
s 3748
* 3749 5
s 3750
= 3747 3751
imp 3752 89
all 3753
imp 3754 89
* 1 3751
+ 3756 908
= 17 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
imp 3764 89
imp 3745 3765
imp 3766 89
imp 3767 89
imp 1468 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3737 3776
all 3777
= 2509 3046
imp 3779 89
all 3780
imp 3781 89
+ 3051 512
= 17 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3782 3788
imp 3789 89
imp 3790 89
imp 3043 3791
imp 3792 89
imp 3793 89
imp 1468 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3130 3590
imp 3803 89
imp 3804 89
imp 1468 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 683 3620
all 3814
all 3815
imp 3816 1567
imp 3817 89
imp 3818 89
imp 1468 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
+ 951 512
= 169 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 3620
all 3833
all 3834
+ 872 127
s 3836
* 3837 5
s 3838
= 1827 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 1825
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
imp 3852 89
imp 3835 3853
imp 3854 89
imp 3855 89
imp 1468 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3827 3864
all 3865
all 3866
imp 3813 3867
* 5 1208
s 3869
+ 3870 1
= 3871 1477
imp 3872 89
all 3873
imp 3874 89
+ 1482 3869
= 127 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3875 3881
imp 3882 89
imp 325 3883
imp 683 3884
all 3885
all 3886
imp 3887 1567
imp 3888 89
imp 3889 89
imp 1468 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 1821 3884
all 3899
all 3900
imp 3901 1845
imp 3902 89
imp 3903 89
imp 1468 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3898 3912
all 3913
all 3914
imp 3737 3915
all 3916
spec 1862 512 2057
spec 3917 364 3918
spec 3868 112 3919
mp 3802 3920 2057
spec 3778 5 3921
spec 3723 1 3922
mp 3252 3923 2057
subst 3683 475 127 2057 3924
mp 3507 3653 3925
mp 3481 3926 2057
= 238 238
= 2468 731
imp 3929 89
spec 3930 1 2057
refl 238
law 3932
mp 3928 3931 3933
intro 3934
subst 3470 238 17 3927 3935
mp 3465 2057 3936
intro 3937
gen 3938
mp 3442 3461 3939
intro 3940
dne 3941
mp 242 2057 3942
intro 3943
gen 3944
mp 131 2057 3945
intro 3946
dne 3947
intro 3948
intro 3949
intro 3950
gen 3951
gen 3952
gen 3953
gen 3954
gen 3955
mp 1915 3440 3956
intro 3957
+ 690 1158
= 169 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 1802
all 3964
all 3965
+ 512 561
s 3967
* 3968 5
s 3969
= 1827 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 1825
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
imp 3983 89
imp 3966 3984
imp 3985 89
imp 3986 89
imp 1468 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3374 3995
all 3996
imp 1858 3997
all 3998
imp 1472 1715
all 4000
all 4001
imp 4002 1656
imp 4003 89
imp 4004 89
imp 1468 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
+ 519 0
= 169 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 1715
all 4019
all 4020
s 721
+ 4022 1
+ 364 0
s 4024
* 4025 5
s 4026
= 4023 4027
imp 4028 89
all 4029
imp 4030 89
* 1 4027
+ 4032 721
= 17 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4031 4038
imp 4039 89
imp 4040 89
imp 4021 4041
imp 4042 89
imp 4043 89
imp 1468 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4013 4052
all 4053
ind 1858
+ 690 0
= 169 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 1802
all 4061
all 4062
+ 512 0
s 4064
* 4065 5
s 4066
= 665 4067
imp 4068 89
all 4069
imp 4070 89
* 1 4067
+ 4072 112
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4071 4078
imp 4079 89
imp 4080 89
imp 4063 4081
imp 4082 89
imp 4083 89
imp 1468 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
= 1 69
= 70 17
imp 1472 1802
all 4095
all 4096
imp 4097 1656
imp 4098 89
imp 4099 89
imp 1468 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 1668
spec 1670 112 2057
spec 4109 1 4110
mp 4013 4111 2057
subst 1066 1 51 4112 2716
spec 53 5 2057
subst 4094 51 1 4113 4114
refl 59
law 4116
subst 4093 59 5 4115 4117
imp 511 1802
all 4119
all 4120
= 1983 3658
imp 4122 89
all 4123
imp 4124 89
+ 3663 364
= 17 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4125 4131
imp 4132 89
imp 4133 89
imp 4121 4134
imp 4135 89
imp 4136 89
imp 1468 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
+ 17 0
+ 112 0
= 1 4147
add0 17
law 4149
refl 4146
law 4151
subst 4148 4146 17 4150 4152
subst 4145 17 4146 4153 2057
subst 4092 5 59 4118 4154
intro 4155
gen 4156
mp 4054 4055 4157
imp 3310 2954
all 4159
all 4160
imp 4161 3329
imp 4162 89
imp 4163 89
imp 1468 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 925 3040
all 4173
all 4174
imp 4175 3001
imp 4176 89
imp 4177 89
imp 1468 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
= 5 2246
imp 4187 89
imp 4186 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4172 4193
imp 1582 3040
all 4195
all 4196
imp 4197 1684
imp 4198 89
imp 4199 89
imp 1468 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
* 1 519
= 5 4209
imp 4210 89
imp 3172 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4208 4216
all 4217
spec 1755 127 2057
spec 4218 5 4219
spec 4194 1 4220
mp 3374 4221 2057
+ 888 2958
= 169 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 2954
all 4228
all 4229
s 2085
+ 4231 1
+ 519 563
s 4233
* 4234 5
s 4235
= 4232 4236
imp 4237 89
all 4238
imp 4239 89
* 1 4236
+ 4241 2085
= 17 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 4240 4247
imp 4248 89
imp 4249 89
imp 4230 4250
imp 4251 89
imp 4252 89
imp 1468 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
+ 865 3044
= 169 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 3040
all 4267
all 4268
s 3959
* 4270 5
s 4271
= 665 4272
imp 4273 89
all 4274
imp 4275 89
* 1 4272
+ 4277 112
= 17 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4276 4283
imp 4284 89
imp 4285 89
imp 4269 4286
imp 4287 89
imp 4288 89
imp 1468 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
* 238 364
* 731 512
= 4299 1
* 112 3389
* 127 1625
= 4302 2468
subst 2004 5 3389 2057 3410
refl 4301
law 4305
subst 4303 3389 5 4304 4306
* 1 1586
= 1 4302
= 4302 1
* 1327 364
* 5 127
* 4312 1
* 5 2468
= 4313 4314
spec 86 1 2057
spec 85 112 4316
spec 4315 364 4317
= 4299 2246
= 2468 3352
spec 66 112 2057
spec 4320 1 4321
refl 4298
law 4323
subst 4319 238 1327 4322 4324
= 1 4299
* 731 1
* 127 59
= 4327 4328
* 2497 1
* 364 59
= 4330 4331
all 4332
spec 86 112 2057
spec 4333 1 4334
spec 4329 364 4335
subst 4326 4298 4301 4336 4324
subst 4310 4298 4311 4325 4337
subst 4310 4311 4308 4318 4338
subst 4309 4301 4308 4339 4306
subst 4300 4311 4308 4318 4325
subst 4300 4308 4301 4340 4341
subst 4300 4301 148 4307 4342
imp 511 3040
all 4344
all 4345
* 2537 888
s 4347
+ 4348 1
= 4349 3658
imp 4350 89
all 4351
imp 4352 89
+ 3663 4347
= 17 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4353 4359
imp 4360 89
imp 4361 89
imp 4346 4362
imp 4363 89
imp 4364 89
imp 1468 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
+ 127 168
+ 364 112
s 4375
= 4376 1
+ 17 127
+ 51 4378
+ 364 283
= 1 4380
= 4380 1
+ 51 17
+ 127 4383
+ 51 112
+ 364 4385
= 4386 1
+ 51 133
+ 51 4375
= 4389 216
spec 2242 17 2243
refl 4388
law 4392
subst 4390 133 4378 4391 4393
+ 364 216
+ 51 2240
= 4395 4396
+ 512 8
+ 5 3016
= 4398 4399
all 4400
spec 34 127 2057
spec 4401 51 4402
spec 4397 17 4403
subst 4387 4388 4379 4394 4404
= 4380 2240
= 283 1
+ 17 51
+ 1 112
= 113 4409
spec 15 17 2057
spec 4410 51 4411
+ 112 51
= 1 4413
= 4413 1
s 4146
s 4147
= 4417 193
refl 4416
law 4419
subst 4418 4146 17 4150 4420
addS 17 0
law 4422
subst 4415 4416 168 4421 4423
refl 4408
law 4425
subst 4414 4408 168 4424 4426
subst 4407 4408 4383 4412 4427
refl 4374
law 4429
subst 4406 168 4383 4428 4430
subst 4382 4384 4379 4405 4431
subst 4381 4374 4379 4432 4430
+ 4378 51
+ 112 364
+ 4435 51
= 4436 1
+ 51 127
+ 17 4438
+ 112 216
+ 51 113
= 4440 4441
+ 127 8
+ 5 128
= 4443 4444
all 4445
spec 34 17 2057
spec 4446 51 4447
spec 4442 127 4448
+ 127 51
+ 17 4450
+ 364 51
+ 112 4452
= 4453 113
spec 2242 51 2243
refl 4451
law 4456
subst 4454 4450 4438 4455 4457
+ 4435 1
+ 112 2240
= 4459 4460
+ 127 5
+ 4462 1
= 4463 4443
all 4464
spec 23 17 2057
spec 4465 127 4466
spec 4461 51 4467
subst 4437 4451 4439 4458 4468
subst 4437 4439 4379 4449 4469
s 4378
= 1 4436
+ 4378 0
s 4473
+ 4435 0
s 4475
= 4476 193
add0 4378
law 4478
refl 4474
law 4480
subst 4477 4473 4378 4479 4481
addS 4378 0
law 4483
subst 4437 4474 4471 4482 4484
refl 4434
law 4486
subst 4472 4434 4471 4485 4487
= 4376 193
refl 1353
law 4490
subst 4489 133 4378 4391 4491
subst 4377 4471 4434 4488 4492
subst 4377 4434 4379 4470 4493
subst 4377 4379 4374 4433 4494
+ 888 519
= 169 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 2954
all 4501
all 4502
+ 519 364
s 4504
* 4505 5
s 4506
= 3483 4507
imp 4508 89
all 4509
imp 4510 89
* 1 4507
+ 4512 2514
= 17 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4511 4518
imp 4519 89
imp 4520 89
imp 4503 4521
imp 4522 89
imp 4523 89
imp 1468 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
+ 865 690
= 169 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 3040
all 4538
all 4539
s 1817
* 4541 5
s 4542
= 665 4543
imp 4544 89
all 4545
imp 4546 89
* 1 4543
+ 4548 112
= 17 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4547 4554
imp 4555 89
imp 4556 89
imp 4540 4557
imp 4558 89
imp 4559 89
imp 1468 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
s 4533
= 169 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 3040
all 4574
all 4575
* 112 888
s 4577
+ 4578 1
s 4541
* 4580 5
s 4581
= 4579 4582
imp 4583 89
all 4584
imp 4585 89
* 1 4582
+ 4587 4577
= 17 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
imp 4595 89
imp 4576 4596
imp 4597 89
imp 4598 89
imp 1468 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4568 4607
imp 1582 3127
all 4609
all 4610
* 112 865
s 4612
+ 4613 1
= 4614 1590
imp 4615 89
all 4616
imp 4617 89
+ 1595 4612
= 17 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4618 4624
imp 4625 89
imp 4626 89
imp 4611 4627
imp 4628 89
imp 4629 89
imp 1468 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 3456 4638
all 4639
spec 1618 364 2057
spec 4640 133 4641
spec 4608 238 4642
= 3693 4543
imp 4644 89
all 4645
imp 4646 89
+ 4548 1381
= 17 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4647 4653
imp 4654 89
imp 4655 89
imp 4540 4656
imp 4657 89
imp 4658 89
imp 1468 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4186 4667
spec 4668 1 2057
mp 3388 4669 2057
mp 4532 4643 4670
subst 4373 1353 4374 4495 4671
subst 4297 4298 148 4343 4672
intro 4673
mp 3390 2057 2057
intro 4675
intro 4676
mp 3392 2057 4677
intro 4678
dne 4679
mp 3390 4674 4680
intro 4681
mp 3388 2057 2057
intro 4683
intro 4684
mp 3392 2057 4685
intro 4686
dne 4687
mp 3388 4682 4688
intro 4689
mp 3393 4690 2057
mp 4261 2057 4691
intro 4692
gen 4693
mp 3395 4222 4694
intro 4695
dne 4696
intro 4697
gen 4698
intro 4699
gen 4700
mp 3999 4158 4701
intro 4702
gen 4703
gen 4704
gen 4705
mp 1863 3958 4706
intro 4707
= 562 3315
imp 4709 89
all 4710
imp 4711 89
+ 3320 127
= 17 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 89
imp 3313 4721
imp 4722 89
imp 4723 89
imp 1468 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 3340 104
imp 4732 4733
all 4734
all 4735
imp 1784 4736
all 4737
= 562 1455
imp 4739 89
all 4740
imp 4741 89
+ 1460 127
= 17 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
imp 4750 89
imp 3285 4751
imp 4752 89
imp 4753 89
imp 1468 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 3296 104
imp 4762 4763
all 4764
all 4765
ind 1784
imp 4013 1668
spec 1670 17 2057
spec 4768 1 4769
mp 3296 4770 2057
subst 1066 1 51 4771 2716
spec 4768 5 4769
mp 4762 4773 2057
subst 738 51 1 4772 4774
intro 4775
intro 4776
gen 4777
gen 4778
mp 4766 4767 4779
= 17 3352
imp 4781 89
imp 3351 4782
imp 4783 89
imp 4784 89
all 4785
= 169 3044
imp 4787 89
all 4788
imp 4789 89
imp 4790 1802
all 4791
all 4792
s 1158
* 4794 5
s 4795
= 665 4796
imp 4797 89
all 4798
imp 4799 89
* 1 4796
+ 4801 112
= 17 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4800 4807
imp 4808 89
imp 4809 89
imp 4793 4810
imp 4811 89
imp 4812 89
imp 1468 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 2957 3087
imp 4822 89
imp 4823 89
imp 1468 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 3391
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4821 4837
imp 1582 2954
all 4839
all 4840
imp 4841 1684
imp 4842 89
imp 4843 89
imp 1468 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 1699 3040
all 4853
all 4854
imp 4855 1734
imp 4856 89
imp 4857 89
imp 1468 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 4188
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4852 4871
all 4872
spec 1755 112 2057
spec 4873 17 4874
spec 4838 5 4875
mp 4732 4876 2057
= 17 3389
imp 4878 89
imp 4832 4879
imp 4880 89
imp 4881 89
all 4882
= 562 4796
imp 4884 89
all 4885
imp 4886 89
+ 4801 127
= 17 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
imp 4895 89
imp 4793 4896
imp 4897 89
imp 4898 89
imp 1468 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
= 169 3131
imp 4908 89
all 4909
imp 4910 89
imp 4911 2954
all 4912
all 4913
s 2958
* 4915 5
s 4916
= 665 4917
imp 4918 89
all 4919
imp 4920 89
* 1 4917
+ 4922 112
= 17 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4921 4928
imp 4929 89
imp 4930 89
imp 4914 4931
imp 4932 89
imp 4933 89
imp 1468 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 3043 3549
imp 4943 89
imp 4944 89
imp 1468 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 4188
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4942 4958
spec 4218 112 4219
spec 4959 5 4960
mp 4907 4961 2057
* 17 512
= 4963 1
mp 4878 2057 2057
intro 4965
intro 4966
mp 4880 2057 4967
intro 4968
dne 4969
subst 769 17 3389 4970 2432
= 4963 2246
= 562 2960
imp 4973 89
all 4974
imp 4975 89
+ 2965 127
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
imp 4984 89
imp 2957 4985
imp 4986 89
imp 4987 89
imp 1468 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
= 1983 3046
imp 4997 89
all 4998
imp 4999 89
+ 3051 364
= 17 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 5000 5006
imp 5007 89
imp 5008 89
imp 3043 5009
imp 5010 89
imp 5011 89
imp 1468 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 4953 738
imp 5020 5021
imp 3813 104
imp 3158 5023
all 5024
spec 5025 5 2057
spec 5022 1 5026
= 112 1473
imp 5028 89
imp 4996 5029
mp 4996 2057 2057
intro 5031
intro 5032
mp 5030 2057 5033
intro 5034
dne 5035
mp 4996 5027 5036
mp 4832 2057 2057
intro 5038
intro 5039
mp 4880 2057 5040
intro 5041
dne 5042
mp 4832 5037 5043
refl 1473
law 5045
subst 4972 5 1 5044 5046
subst 4964 3389 17 4971 5047
mp 5028 2057 2057
intro 5049
intro 5050
mp 5030 2057 5051
intro 5052
dne 5053
subst 2503 1473 17 5048 5054
mp 2477 2057 5055
intro 5056
gen 5057
mp 4883 4962 5058
intro 5059
dne 5060
mp 37 2057 5061
intro 5062
gen 5063
mp 4786 4877 5064
intro 5065
dne 5066
intro 5067
intro 5068
gen 5069
gen 5070
intro 5071
gen 5072
mp 4738 4780 5073
gen 5074
mp 1786 4708 5075
intro 5076
imp 4786 89
= 112 3389
imp 5079 89
imp 4832 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
* 563 17
s 5086
= 7 5087
imp 5088 89
all 5089
imp 5090 89
* 1 5087
+ 5092 5
= 112 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5091 5098
imp 5099 89
imp 5100 89
all 5101
= 364 318
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 307 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
all 5112
spec 335 5 2057
spec 5113 1 5114
spec 333 112 5115
= 127 2246
imp 5117 89
imp 4953 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
spec 5121 1 2057
= 127 1461
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 1459 5129
imp 5130 89
= 512 318
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 307 5136
imp 5137 89
= 512 1794
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 1793 5143
imp 5144 89
imp 5138 5145
imp 925 5146
all 5147
all 5148
= 169 1868
imp 5150 89
all 5151
imp 5152 89
+ 1873 17
= 127 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5153 5159
imp 5160 89
imp 5161 89
imp 5149 5162
imp 5163 89
imp 5164 89
imp 5131 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
spec 4830 17 2057
* 51 17
s 5172
= 1145 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 51
= 112 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
* 1046 127
s 5187
= 1702 5188
imp 5189 89
all 5190
imp 5191 89
* 1 5188
+ 5193 1700
= 364 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5192 5199
imp 5200 89
imp 1537 5201
imp 1699 5202
all 5203
all 5204
imp 5205 5101
imp 5206 89
imp 5207 89
imp 5186 5208
imp 5209 89
spec 5168 5 2057
mp 5186 2057 2057
= 665 3044
imp 5213 89
all 5214
imp 5215 89
= 7 384
imp 5217 89
all 5218
imp 5219 89
* 1 384
+ 5221 5
= 512 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 5220 5227
imp 5228 89
s 283
* 5230 364
s 5231
= 1789 5232
imp 5233 89
all 5234
imp 5235 89
* 1 5232
+ 5237 1787
= 512 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5236 5243
imp 5244 89
imp 5229 5245
imp 5216 5246
* 1046 512
s 5248
= 2941 5249
imp 5250 89
all 5251
imp 5252 89
* 1 5249
+ 5254 2939
= 519 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5253 5260
imp 5261 89
imp 528 5262
imp 4911 5263
all 5264
spec 5265 5 2057
spec 5247 1 5266
= 3103 2958
imp 5268 89
all 5269
imp 5270 89
+ 690 1
= 5272 5
imp 5273 89
all 5274
imp 5275 89
= 665 5
imp 5277 89
all 5278
imp 5279 89
imp 5276 5280
imp 2536 5281
= 562 17
imp 5283 89
all 5284
imp 5285 89
= 562 5
imp 5287 89
all 5288
imp 5289 89
imp 108 5290
imp 5286 5291
all 5292
spec 125 6 2057
spec 5293 512 5294
spec 5282 1158 5295
mp 1699 5296 2057
spec 102 512 2057
mp 5271 5297 5298
mp 3310 5267 5299
mp 1537 5300 2057
intro 5301
intro 5302
gen 5303
gen 5304
mp 5205 2057 5305
mp 5100 5306 2057
intro 5307
mp 5207 5212 5308
intro 5309
mp 5210 5211 5310
intro 5311
mp 5170 5171 5312
intro 5313
mp 4832 2057 5314
* 943 17
s 5316
= 1627 5317
imp 5318 89
all 5319
imp 5320 89
* 1 5317
+ 5322 1625
= 112 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5321 5328
imp 5329 89
= 562 5317
imp 5331 89
all 5332
imp 5333 89
+ 5322 127
= 112 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5334 5340
imp 5341 89
* 4794 112
s 5343
= 1983 5344
imp 5345 89
all 5346
imp 5347 89
* 1 5344
+ 5349 364
= 127 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5348 5355
imp 5356 89
= 7 5344
imp 5358 89
all 5359
imp 5360 89
+ 5349 5
= 127 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5361 5367
imp 5368 89
imp 5369 2503
imp 5357 5370
* 4915 127
s 5372
= 169 5373
imp 5374 89
all 5375
imp 5376 89
* 1 5373
+ 5378 17
= 364 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5377 5384
imp 5385 89
= 7 5373
imp 5387 89
all 5388
imp 5389 89
+ 5378 5
= 364 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5390 5396
imp 5397 89
imp 5398 104
imp 5386 5399
all 5400
= 169 384
imp 5402 89
all 5403
imp 5404 89
+ 5221 17
= 512 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5405 5411
imp 5412 89
imp 5229 104
imp 5413 5414
all 5415
all 5416
= 519 462
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 460 5422
imp 5423 89
= 519 617
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 616 5429
imp 5430 89
imp 5431 104
imp 5424 5432
all 5433
all 5434
all 5435
spec 630 17 2057
spec 5436 5 5437
spec 5417 561 5438
spec 5401 112 5439
spec 5371 3389 5440
mp 5342 5441 2057
= 1983 563
imp 5443 89
all 5444
imp 5445 89
= 2509 1158
imp 5447 89
all 5448
imp 5449 89
* 1158 112
s 5451
= 7 5452
imp 5453 89
all 5454
imp 5455 89
* 1 5452
+ 5457 5
= 127 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 5456 5463
imp 5464 89
= 1550 5344
imp 5466 89
all 5467
imp 5468 89
+ 5349 1548
= 127 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5469 5475
imp 5476 89
imp 5465 5477
imp 5450 5478
imp 3310 5202
all 5480
spec 5481 127 2057
spec 5479 1 5482
spec 92 561 2057
mp 5446 5483 5484
mp 5100 5485 2057
mp 5330 5442 5486
mp 5079 5315 5487
intro 5488
mp 5082 5124 5489
intro 5490
mp 5123 2057 5491
intro 5492
gen 5493
mp 5102 5116 5494
intro 5495
dne 5496
intro 5497
mp 1683 2057 2057
intro 5499
intro 5500
mp 1685 2057 5501
intro 5502
dne 5503
mp 1683 5498 5504
intro 5505
mp 1585 2057 2057
intro 5507
intro 5508
mp 1685 2057 5509
intro 5510
dne 5511
mp 1585 5506 5512
intro 5513
mp 1686 2057 2057
intro 5515
intro 5516
mp 1688 2057 5517
intro 5518
dne 5519
mp 1686 5514 5520
intro 5521
mp 1468 2057 2057
intro 5523
intro 5524
mp 1688 2057 5525
intro 5526
dne 5527
mp 1468 5522 5528
intro 5529
mp 1689 5530 2057
mp 5085 2057 5531
intro 5532
gen 5533
mp 1691 2057 5534
intro 5535
dne 5536
mp 5078 2057 5537
intro 5538
gen 5539
mp 1694 2057 5540
intro 5541
dne 5542
intro 5543
gen 5544
gen 5545
gen 5546
mp 1756 5077 5547
intro 5548
= 5 51
= 17 51
= 562 5173
imp 5552 89
all 5553
imp 5554 89
+ 5178 127
= 112 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5555 5561
imp 5562 89
= 7 5173
imp 5564 89
all 5565
imp 5566 89
+ 5178 5
= 112 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5567 5573
imp 5574 89
imp 5575 2815
imp 5563 5576
= 169 1011
imp 5578 89
all 5579
imp 5580 89
+ 1016 17
= 127 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5581 5587
imp 5588 89
= 7 1011
imp 5590 89
all 5591
imp 5592 89
+ 1016 5
= 127 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5593 5599
imp 5600 89
imp 5601 104
imp 5589 5602
all 5603
= 512 462
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 460 5609
imp 5610 89
= 512 617
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 616 5616
imp 5617 89
imp 5618 104
imp 5611 5619
all 5620
all 5621
all 5622
spec 630 5 2057
spec 5623 1 5624
spec 628 0 5625
spec 5604 17 5626
spec 5577 51 5627
mp 1655 5628 2057
mp 1468 5629 2057
intro 5630
mp 1655 2057 2057
intro 5632
intro 5633
mp 1657 2057 5634
intro 5635
dne 5636
mp 1655 5631 5637
intro 5638
mp 1643 2057 2057
intro 5640
intro 5641
mp 1657 2057 5642
intro 5643
dne 5644
mp 1643 5639 5645
intro 5646
mp 1658 2057 2057
intro 5648
intro 5649
mp 1660 2057 5650
intro 5651
dne 5652
mp 1658 5647 5653
intro 5654
mp 1660 2057 5525
intro 5656
dne 5657
mp 1468 5655 5658
intro 5659
mp 1661 5660 2057
mp 5551 2057 5661
intro 5662
gen 5663
mp 1663 2057 5664
intro 5665
dne 5666
mp 5550 2057 5667
intro 5668
gen 5669
mp 1666 2057 5670
intro 5671
dne 5672
intro 5673
gen 5674
gen 5675
mp 1671 5549 5676
intro 5677
imp 1695 89
all 5679
imp 5680 89
imp 1622 5681
all 5682
imp 1667 89
all 5684
imp 5685 89
ind 1622
spec 5684 51 2057
spec 1506 1 2057
mp 1506 5688 5689
intro 5690
mp 5686 5687 5691
imp 3340 89
all 5693
imp 5694 89
* 1 17
spec 5693 5696 2057
* 112 512
s 5698
+ 5699 1
= 5700 3315
imp 5701 89
all 5702
imp 5703 89
+ 3320 5698
= 17 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5704 5710
imp 5711 89
imp 5712 89
imp 3313 5713
imp 5714 89
imp 5715 89
imp 1468 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 1745 5724
* 112 519
s 5726
+ 5727 1
= 5728 1590
imp 5729 89
all 5730
imp 5731 89
+ 1595 5726
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5732 5738
imp 5739 89
imp 5740 89
imp 3363 5741
imp 5742 89
imp 5743 89
imp 1468 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 1816 5752
all 5753
spec 1618 17 2057
spec 5754 5 5755
spec 5725 1 5756
mp 1578 5757 2057
mp 1615 5697 5758
intro 5759
mp 5695 2057 5760
intro 5761
gen 5762
mp 1621 2057 5763
intro 5764
dne 5765
intro 5766
gen 5767
mp 5683 5692 5768
gen 5769
mp 1624 5678 5770
intro 5771
* 127 512
s 5773
+ 5774 1
= 5775 3315
imp 5776 89
all 5777
imp 5778 89
+ 3320 5773
= 17 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5779 5785
imp 5786 89
imp 5787 89
imp 3313 5788
imp 5789 89
imp 5790 89
imp 1468 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
* 364 519
s 5800
+ 5801 1
= 5802 4796
imp 5803 89
all 5804
imp 5805 89
+ 4801 5800
= 17 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5806 5812
imp 5813 89
imp 5814 89
imp 4793 5815
imp 5816 89
imp 5817 89
imp 1468 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 1041 325
imp 4790 5827
all 5828
all 5829
imp 5830 89
imp 5814 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 528 325
imp 4911 5839
all 5840
all 5841
imp 5842 89
imp 4930 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
* 17 127
= 888 692
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 689 5857
imp 5858 89
imp 5859 325
imp 683 5860
all 5861
all 5862
imp 5863 89
imp 679 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
all 5872
all 5873
spec 715 5 2057
spec 5874 1 5875
spec 713 283 5876
spec 5851 5852 5877
* 512 690
s 5879
+ 5880 1
= 5881 4917
imp 5882 89
all 5883
imp 5884 89
+ 4922 5879
= 17 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5885 5891
imp 5892 89
imp 5893 89
imp 4914 5894
imp 5895 89
imp 5896 89
imp 1468 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
s 865
= 169 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 3040
all 5911
all 5912
* 519 888
s 5914
+ 5915 1
s 3044
* 5917 5
s 5918
= 5916 5919
imp 5920 89
all 5921
imp 5922 89
* 1 5919
+ 5924 5914
= 17 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5923 5930
imp 5931 89
imp 5932 89
imp 5913 5933
imp 5934 89
imp 5935 89
imp 1468 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
= 112 1461
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 1459 5949
imp 5950 89
= 364 2946
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 2945 5956
imp 5957 89
imp 5109 5958
imp 4911 5959
all 5960
all 5961
= 112 5886
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5885 5967
imp 5968 89
imp 5969 89
imp 5962 5970
imp 5971 89
imp 5972 89
imp 5951 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
spec 5942 5 2057
spec 5976 1 2057
= 1145 1011
imp 5981 89
all 5982
imp 5983 89
+ 1016 51
= 127 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5984 5990
imp 5991 89
= 216 1158
imp 5993 89
all 5994
imp 5995 89
= 216 2958
imp 5997 89
all 5998
imp 5999 89
* 51 127
s 6001
= 7 6002
imp 6003 89
all 6004
imp 6005 89
* 1 6002
+ 6007 5
= 364 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6006 6013
imp 6014 89
imp 6015 5575
imp 6000 6016
spec 5829 0 2057
spec 6017 51 6018
spec 220 364 2057
mp 5996 6019 6020
mp 5992 6021 2057
mp 1468 2057 6022
= 5 519
imp 6024 89
= 1789 1048
imp 6026 89
all 6027
imp 6028 89
+ 1053 1787
= 512 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 6029 6035
imp 6036 89
+ 1046 1
= 6038 3044
imp 6039 89
all 6040
imp 6041 89
+ 5230 1
= 6043 3131
imp 6044 89
all 6045
imp 6046 89
* 5230 512
s 6048
= 7 6049
imp 6050 89
all 6051
imp 6052 89
* 1 6049
+ 6054 5
= 519 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6053 6060
imp 6061 89
* 5230 127
s 6063
= 7 6064
imp 6065 89
all 6066
imp 6067 89
* 1 6064
+ 6069 5
= 364 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6068 6075
imp 6076 89
imp 6062 6077
imp 6047 6078
* 1 690
imp 699 1041
imp 5910 6081
all 6082
spec 6083 6 2057
spec 6079 6080 6084
= 6043 6
imp 6086 89
all 6087
imp 6088 89
imp 5280 6089
spec 175 6 2057
spec 6090 519 6091
mp 925 6092 2057
mp 6042 6085 6093
* 283 512
s 6095
= 7 6096
imp 6097 89
all 6098
imp 6099 89
* 1 6096
+ 6101 5
= 519 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 6100 6107
imp 6108 89
= 2941 6049
imp 6110 89
all 6111
imp 6112 89
+ 6054 2939
= 519 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6113 6119
imp 6120 89
imp 6109 6121
imp 2557 6122
* 1046 519
s 6124
= 3027 6125
imp 6126 89
all 6127
imp 6128 89
* 1 6125
+ 6130 3025
= 690 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6129 6136
imp 6137 89
imp 699 6138
imp 3024 6139
all 6140
spec 6141 5 2057
spec 6123 1 6142
mp 925 6143 2057
all 6083
s 872
= 169 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 1523
all 6151
all 6152
= 665 3131
imp 6154 89
all 6155
imp 6156 89
imp 624 6109
imp 6157 6158
imp 6153 6159
s 944
= 169 6161
imp 6162 89
all 6163
imp 6164 89
* 168 888
s 6166
= 7 6167
imp 6168 89
all 6169
imp 6170 89
* 1 6167
+ 6172 5
= 865 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6171 6178
imp 6179 89
imp 6180 699
imp 6165 6181
all 6182
all 6183
imp 1041 699
imp 5910 6185
imp 6184 6186
all 6187
* 168 865
s 6189
= 7 6190
imp 6191 89
all 6192
imp 6193 89
* 1 6190
+ 6195 5
= 872 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6194 6201
imp 6202 89
imp 6203 1522
imp 511 6204
all 6205
all 6206
imp 528 1522
imp 1530 6208
imp 6207 6209
all 6210
all 6211
* 168 872
s 6213
= 7 6214
imp 6215 89
all 6216
imp 6217 89
* 1 6214
+ 6219 5
= 944 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6218 6225
imp 6226 89
= 865 521
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 518 6232
imp 6233 89
imp 6227 6234
imp 511 6235
all 6236
all 6237
= 690 643
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 641 6243
imp 6244 89
imp 6245 6180
imp 1530 6246
imp 6238 6247
all 6248
all 6249
all 6250
* 168 944
s 6252
= 7 6253
imp 6254 89
all 6255
imp 6256 89
* 1 6253
+ 6258 5
= 951 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6257 6264
imp 6265 89
imp 6266 528
imp 511 6267
all 6268
all 6269
imp 1537 6203
imp 1530 6271
imp 6270 6272
all 6273
all 6274
all 6275
all 6276
= 1231 1515
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 1513 6282
imp 6283 89
imp 6284 528
imp 511 6285
all 6286
all 6287
= 944 521
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 518 6293
imp 6294 89
imp 1537 6295
imp 1530 6296
imp 6288 6297
all 6298
all 6299
all 6300
all 6301
all 6302
spec 1546 364 2057
spec 6303 127 6304
spec 6277 112 6305
spec 6251 17 6306
spec 6212 2958 6307
spec 6188 5 6308
spec 6160 1 6309
mp 6145 6310 2057
mp 4790 6311 2057
mp 325 6312 2057
mp 1041 6144 6313
mp 6037 6094 6314
intro 6315
= 25 690
imp 6317 89
all 6318
imp 6319 89
imp 739 5280
imp 121 6321
spec 210 5 2057
spec 6322 519 6323
= 665 6
imp 6325 89
all 6326
imp 6327 89
imp 6328 121
spec 252 5 2057
spec 6329 519 6330
mp 4790 6331 2057
mp 6320 6324 6332
mp 6025 6333 2057
mp 925 6316 6334
mp 1801 2057 6335
intro 6336
s 6
* 6338 127
s 6339
= 1297 6340
imp 6341 89
all 6342
imp 6343 89
* 1 6340
+ 6345 1295
= 364 6346
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
imp 6344 6351
imp 6352 89
subst 2004 5 519 2057 3410
s 3131
* 6355 127
s 6356
= 2941 6357
imp 6358 89
all 6359
imp 6360 89
* 1 6357
+ 6362 2939
= 364 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6361 6368
imp 6369 89
* 3044 112
s 6371
= 7 6372
imp 6373 89
all 6374
imp 6375 89
* 1 6372
+ 6377 5
= 127 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6376 6383
imp 6384 89
+ 2958 1
= 6386 6372
imp 6387 89
all 6388
imp 6389 89
+ 6377 519
= 127 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6390 6396
imp 6397 89
+ 3044 1
* 3131 127
s 6400
= 6399 6401
imp 6402 89
all 6403
imp 6404 89
* 1 6401
+ 6406 690
= 364 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6405 6412
imp 6413 89
= 7 6401
imp 6415 89
all 6416
imp 6417 89
+ 6406 5
= 364 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6418 6424
imp 6425 89
= 519 1
imp 6426 6427
imp 6414 6428
* 5906 364
s 6430
= 169 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 17
= 512 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
= 7 6431
imp 6445 89
all 6446
imp 6447 89
+ 6436 5
= 512 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 6448 6454
imp 6455 89
imp 6456 104
imp 6444 6457
all 6458
= 169 6096
imp 6460 89
all 6461
imp 6462 89
+ 6101 17
= 519 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6463 6469
imp 6470 89
imp 6109 104
imp 6471 6472
all 6473
all 6474
= 690 462
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 460 6480
imp 6481 89
= 690 617
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 616 6487
imp 6488 89
imp 6489 104
imp 6482 6490
all 6491
all 6492
all 6493
spec 630 112 2057
spec 6494 17 6495
spec 6475 519 6496
spec 6459 512 6497
spec 6429 1 6498
* 3044 364
s 6500
= 6386 6501
imp 6502 89
all 6503
imp 6504 89
* 1 6501
+ 6506 519
= 512 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6505 6512
imp 6513 89
= 6399 3044
imp 6515 89
all 6516
imp 6517 89
+ 3131 1
= 6519 3131
imp 6520 89
all 6521
imp 6522 89
* 3131 512
s 6524
= 7 6525
imp 6526 89
all 6527
imp 6528 89
* 1 6525
+ 6530 5
= 519 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6529 6536
imp 6537 89
imp 6538 6426
imp 6523 6539
spec 6083 519 2057
spec 6540 512 6541
spec 92 2958 2057
mp 6518 6542 6543
mp 6514 6544 2057
mp 6398 6499 6545
= 169 425
imp 6547 89
all 6548
imp 6549 89
* 1 425
+ 6551 17
= 364 6552
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6550 6557
imp 6558 89
subst 6559 5 519 2057 2057
mp 6385 6546 6560
subst 6370 512 1 6561 2057
subst 6353 519 5 6354 6562
mp 1801 2057 6563
intro 6564
mp 6025 6337 6565
intro 6566
dne 6567
intro 6568
intro 6569
gen 6570
gen 6571
mp 4793 2057 6572
mp 5814 6573 2057
intro 6574
mp 5817 6023 6575
intro 6576
mp 5820 5980 6577
intro 6578
mp 5978 5979 6579
intro 6580
intro 6581
mp 5830 2057 2057
intro 6583
intro 6584
mp 5832 2057 6585
intro 6586
dne 6587
mp 5830 6582 6588
intro 6589
mp 5814 2057 2057
intro 6591
intro 6592
mp 5832 2057 6593
intro 6594
dne 6595
mp 5814 6590 6596
intro 6597
mp 5833 6598 2057
mp 5944 2057 6599
intro 6600
gen 6601
mp 5835 2057 6602
intro 6603
dne 6604
mp 5905 2057 6605
intro 6606
gen 6607
mp 5838 5878 6608
intro 6609
dne 6610
intro 6611
mp 679 2057 2057
intro 6613
intro 6614
mp 1568 2057 6615
intro 6616
dne 6617
mp 679 6612 6618
intro 6619
mp 1566 2057 2057
intro 6621
intro 6622
mp 1568 2057 6623
intro 6624
dne 6625
mp 1566 6620 6626
intro 6627
mp 1569 2057 2057
intro 6629
intro 6630
mp 1571 2057 6631
intro 6632
dne 6633
mp 1569 6628 6634
intro 6635
mp 1571 2057 5525
intro 6637
dne 6638
mp 1468 6636 6639
intro 6640
mp 1572 6641 2057
mp 5826 2057 6642
intro 6643
gen 6644
mp 1574 2057 6645
intro 6646
dne 6647
mp 5799 2057 6648
intro 6649
gen 6650
mp 1577 2057 6651
intro 6652
dne 6653
intro 6654
gen 6655
gen 6656
gen 6657
mp 1619 5772 6658
intro 6659
* 283 519
s 6661
= 7 6662
imp 6663 89
all 6664
imp 6665 89
* 1 6662
+ 6667 5
= 690 6668
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 6666 6673
imp 6674 89
imp 6675 89
all 6676
imp 1522 89
all 6678
imp 6679 89
= 865 318
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 307 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
all 6690
spec 335 512 2057
spec 6691 364 6692
spec 6680 5 6693
= 169 6662
imp 6695 89
all 6696
imp 6697 89
+ 6667 17
= 690 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6698 6704
imp 6705 89
* 561 690
s 6707
= 7 6708
imp 6709 89
all 6710
imp 6711 89
* 1 6708
+ 6713 5
= 888 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6712 6719
imp 6720 89
* 561 512
s 6722
= 169 6723
imp 6724 89
all 6725
imp 6726 89
* 1 6723
+ 6728 17
= 519 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6727 6734
imp 6735 89
= 7 6723
imp 6737 89
all 6738
imp 6739 89
+ 6728 5
= 519 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 6740 6746
imp 6747 89
imp 6748 104
imp 6736 6749
* 563 519
s 6751
= 169 6752
imp 6753 89
all 6754
imp 6755 89
* 1 6752
+ 6757 17
= 690 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6756 6763
imp 6764 89
= 7 6752
imp 6766 89
all 6767
imp 6768 89
+ 6757 5
= 690 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 6769 6775
imp 6776 89
imp 6777 104
imp 6765 6778
all 6779
= 169 883
imp 6781 89
all 6782
imp 6783 89
+ 889 17
= 888 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6784 6790
imp 6791 89
imp 897 104
imp 6792 6793
all 6794
all 6795
= 865 462
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 460 6801
imp 6802 89
= 865 617
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 616 6808
imp 6809 89
imp 6810 104
imp 6803 6811
all 6812
all 6813
all 6814
spec 630 364 2057
spec 6815 127 6816
spec 6796 17 6817
spec 6780 1 6818
spec 6750 5 6819
imp 6721 6748
imp 2485 6821
imp 683 6181
all 6823
spec 6824 17 2057
spec 6822 1 6825
mp 2465 6826 2057
mp 6675 6827 2057
mp 5229 6820 6828
mp 5413 6829 2057
subst 6721 1 5 6830 2057
mp 6706 2057 6831
intro 6832
gen 6833
mp 6677 6694 6834
intro 6835
dne 6836
intro 6837
intro 6838
intro 6839
gen 6840
gen 6841
gen 6842
gen 6843
gen 6844
gen 6845
gen 6846
mp 1547 6660 6847
intro 6848
= 51 1461
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 1459 6854
imp 6855 89
= 51 318
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 307 6861
imp 6862 89
s 4312
+ 6864 1
= 6865 1477
imp 6866 89
all 6867
imp 6868 89
+ 1482 4312
= 51 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6869 6875
imp 6876 89
imp 6863 6877
imp 1472 6878
all 6879
all 6880
imp 6856 89
imp 6881 6882
imp 6883 89
imp 6884 89
imp 6856 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
spec 1504 51 2057
* 51 51
s 6892
= 1145 6893
imp 6894 89
all 6895
imp 6896 89
* 1 6893
+ 6898 51
= 51 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6897 6904
imp 6905 89
* 168 51
s 6907
= 7 6908
imp 6909 89
all 6910
imp 6911 89
* 1 6908
+ 6913 5
= 51 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6912 6919
imp 6920 89
* 5 112
s 6922
+ 6923 1
* 1046 51
s 6925
= 6924 6926
imp 6927 89
all 6928
imp 6929 89
* 1 6926
+ 6931 6922
= 51 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6930 6937
imp 6938 89
imp 6921 6939
imp 1472 6940
all 6941
all 6942
imp 6906 89
imp 6943 6944
imp 6945 89
imp 6946 89
imp 6906 6947
imp 6948 89
spec 6888 51 2057
+ 1144 0
= 6951 6893
spec 6895 0 2057
= 6951 1
+ 51 51
= 1 6893
= 6893 1
= 1 6955
= 6955 1
+ 51 0
s 6960
= 6961 193
add0 51
law 6963
refl 6961
law 6965
subst 6962 6960 51 6964 6966
addS 51 0
law 6968
subst 6959 6961 1144 6967 6969
refl 6955
law 6971
subst 6958 6955 1144 6970 6972
= 6893 193
spec 56 51 2057
refl 6893
law 6976
subst 6974 6892 51 6975 6977
subst 6957 1144 6955 6973 6978
subst 6956 6893 6955 6979 6977
+ 6955 0
add0 6955
law 6982
+ 1 0
= 6951 6984
refl 6951
law 6986
subst 6985 1144 6955 6973 6987
subst 6954 6981 6955 6983 6988
subst 6954 6955 6893 6980 6989
mp 6952 6953 6990
intro 6991
mp 6897 2057 6992
* 0 6893
+ 6994 51
= 51 6995
spec 6901 0 2057
= 1 6995
= 6995 1
+ 0 51
spec 3 51 2057
+ 1 51
= 6995 7002
= 6994 1
* 0 6955
spec 49 6955 2057
= 6994 48
refl 6994
law 7008
subst 7007 6893 6955 6979 7009
subst 7004 7005 0 7006 7010
refl 6995
law 7012
subst 7003 6994 0 7011 7013
subst 6999 7000 51 7001 7014
subst 6998 6995 51 7015 7013
mp 6996 6997 7016
intro 7017
mp 6903 6993 7018
intro 7019
mp 6906 2057 7020
= 169 17
imp 7022 89
all 7023
imp 7024 89
spec 181 5 2057
= 2 17
imp 7027 89
all 7028
imp 7029 89
= 665 0
imp 7031 89
all 7032
imp 7033 89
imp 97 5280
imp 7034 7035
spec 5293 0 5294
spec 7036 5 7037
mp 1472 7038 2057
spec 97 5 2057
mp 7030 7039 7040
mp 7025 7026 7041
intro 7042
dne 7043
intro 7044
intro 7045
gen 7046
gen 7047
mp 6943 2057 7048
mp 6906 7049 7020
intro 7050
mp 6946 7021 7051
intro 7052
mp 6949 6950 7053
intro 7054
mp 6890 6891 7055
intro 7056
gen 7057
mp 1507 6849 7058
intro 7059
= 1935 17
imp 7061 89
all 7062
imp 7063 89
= 113 148
imp 7065 89
all 7066
imp 7067 89
= 128 146
imp 7069 89
all 7070
imp 7071 89
= 147 5
imp 7073 89
all 7074
imp 7075 89
imp 7076 635
imp 7072 7077
= 2240 17
imp 7079 89
all 7080
imp 7081 89
= 2240 5
imp 7083 89
all 7084
imp 7085 89
imp 108 7086
imp 7082 7087
all 7088
spec 125 17 2057
spec 7089 70 7090
spec 7078 5 7091
= 128 731
imp 7093 89
all 7094
imp 7095 89
imp 229 7096
spec 259 17 2057
spec 7097 1 7098
spec 2645 1 2646
mp 97 7100 2420
subst 191 0 1 2057 2651
mp 191 2057 7102
intro 7103
mp 2401 7101 7104
mp 229 7099 7105
mp 7068 7092 7106
= 148 1
imp 7108 7076
spec 110 70 2057
spec 7109 5 7110
mp 1447 7111 2057
mp 7064 7107 7112
intro 7113
* 17 0
mul0 17
law 7116
= 148 238
refl 70
law 7119
subst 7118 1 0 2057 7120
subst 7108 7115 0 7117 7121
= 1 148
subst 7123 70 5 2057 7120
subst 738 70 0 7122 7124
mp 751 2057 7125
intro 7126
mp 192 7114 7127
mp 117 2057 7128
intro 7129
gen 7130
mp 1449 2057 7131
intro 7132
dne 7133
intro 7134
intro 7135
gen 7136
gen 7137
mp 1454 7060 7138
intro 7139
= 8 364
imp 7141 89
all 7142
imp 7143 89
imp 897 186
imp 881 7145
all 7146
all 7147
imp 7144 7148
all 7149
* 563 690
s 7151
= 665 7152
imp 7153 89
all 7154
imp 7155 89
* 1 7152
+ 7157 112
= 888 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7156 7163
imp 7164 89
* 563 512
s 7166
= 7 7167
imp 7168 89
all 7169
imp 7170 89
* 1 7167
+ 7172 5
= 519 7173
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 7171 7178
imp 7179 89
imp 7180 5280
imp 7165 7181
imp 1203 186
imp 1188 7183
all 7184
= 128 127
imp 7186 89
all 7187
imp 7188 89
spec 7149 112 2057
spec 92 112 2057
mp 7189 7190 7191
spec 7185 5 7192
spec 7182 1 7193
mp 845 7194 2057
mp 860 7195 2057
intro 7196
* 5230 865
s 7198
= 169 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 17
= 872 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
* 5230 690
s 7213
= 7 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 5
= 888 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
imp 7227 186
imp 7212 7228
all 7229
all 7230
imp 730 7231
imp 7149 7232
all 7233
= 169 1130
imp 7235 89
all 7236
imp 7237 89
+ 1135 17
= 865 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7238 7244
imp 7245 89
= 7 802
imp 7247 89
all 7248
imp 7249 89
+ 807 5
= 690 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7250 7256
imp 7257 89
imp 7258 186
imp 7246 7259
all 7260
all 7261
imp 2643 7262
ind 7149
* 51 690
s 7265
= 1145 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 51
= 888 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
= 7 7266
imp 7280 89
all 7281
imp 7282 89
+ 7271 5
= 888 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7283 7289
imp 7290 89
= 51 1
imp 7291 7292
imp 7279 7293
= 7 1130
imp 7295 89
all 7296
imp 7297 89
+ 1135 5
= 865 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7298 7304
imp 7305 89
imp 7306 104
imp 7246 7307
all 7308
= 7 867
imp 7310 89
all 7311
imp 7312 89
+ 873 5
= 872 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7313 7319
imp 7320 89
imp 7321 104
imp 881 7322
all 7323
all 7324
= 944 462
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 460 7330
imp 7331 89
= 944 617
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 616 7337
imp 7338 89
imp 7339 104
imp 7332 7340
all 7341
all 7342
all 7343
spec 630 519 2057
spec 7344 512 7345
spec 7325 0 7346
spec 7309 51 7347
spec 7294 1 7348
mp 1157 7349 2057
mp 7258 7350 2057
= 7 51
imp 7352 89
all 7353
imp 7354 89
* 51 865
s 7356
= 216 7357
imp 7358 89
all 7359
imp 7360 89
* 1 7357
+ 7362 0
= 872 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7361 7368
imp 7369 89
= 7 7357
imp 7371 89
all 7372
imp 7373 89
+ 7362 5
= 872 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7374 7380
imp 7381 89
imp 7382 2400
imp 7370 7383
= 169 1115
imp 7385 89
all 7386
imp 7387 89
+ 1120 17
= 944 7389
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 7388 7394
imp 7395 89
= 7 1115
imp 7397 89
all 7398
imp 7399 89
+ 1120 5
= 944 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7400 7406
imp 7407 89
imp 7408 104
imp 7396 7409
all 7410
* 283 944
s 7412
= 169 7413
imp 7414 89
all 7415
imp 7416 89
* 1 7413
+ 7418 17
= 951 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 7417 7424
imp 7425 89
= 7 7413
imp 7427 89
all 7428
imp 7429 89
+ 7418 5
= 951 7431
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
imp 7430 7436
imp 7437 89
imp 7438 104
imp 7426 7439
all 7440
all 7441
= 1231 462
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 460 7447
imp 7448 89
= 1231 617
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 616 7454
imp 7455 89
imp 7456 104
imp 7449 7457
all 7458
all 7459
all 7460
spec 630 888 2057
spec 7461 690 7462
spec 7442 0 7463
spec 7411 0 7464
spec 7384 5 7465
mp 1143 7466 2057
mp 7246 7467 2057
spec 220 0 2057
subst 7355 0 5 7468 7469
subst 5280 51 1 7351 7470
intro 7471
intro 7472
gen 7473
gen 7474
intro 7475
mp 7263 7264 7476
imp 1255 89
all 7478
imp 6266 89
all 7480
imp 7481 89
= 1231 318
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 307 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
all 7492
spec 335 865 2057
spec 7493 888 7494
spec 7482 17 7495
= 665 17
imp 7497 89
all 7498
imp 7499 89
* 563 865
s 7501
= 7 7502
imp 7503 89
all 7504
imp 7505 89
* 1 7502
+ 7507 5
= 872 7508
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 7506 7513
imp 7514 89
imp 7515 89
all 7516
imp 6227 89
all 7518
imp 7519 89
= 951 318
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 307 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
all 7530
spec 335 888 2057
spec 7531 690 7532
spec 7520 112 7533
* 888 112
+ 5 7535
s 7536
+ 7537 1
* 4794 951
s 7539
= 7538 7540
imp 7541 89
all 7542
imp 7543 89
* 1 7540
+ 7545 7536
= 1231 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7544 7551
imp 7552 89
* 17 888
s 7554
+ 7555 1
* 4794 872
s 7557
= 7556 7558
imp 7559 89
all 7560
imp 7561 89
* 1 7558
+ 7563 7554
= 944 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7562 7569
imp 7570 89
imp 7571 89
imp 7553 7572
imp 7573 89
imp 7574 89
imp 907 7575
imp 7576 89
imp 7577 89
all 7578
* 563 944
s 7580
= 169 7581
imp 7582 89
all 7583
imp 7584 89
* 1 7581
+ 7586 17
= 951 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7585 7592
imp 7593 89
= 1983 888
imp 7595 89
all 7596
imp 7597 89
= 2509 865
imp 7599 89
all 7600
imp 7601 89
* 1158 951
s 7603
= 665 7604
imp 7605 89
all 7606
imp 7607 89
* 1 7604
+ 7609 112
= 1231 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7608 7615
imp 7616 89
= 7 1160
imp 7618 89
all 7619
imp 7620 89
+ 1165 5
= 944 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7621 7627
imp 7628 89
= 7 865
imp 7630 89
all 7631
imp 7632 89
* 4915 1231
s 7634
= 1259 7635
imp 7636 89
all 7637
imp 7638 89
* 1 7635
+ 7640 1257
= 1208 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7639 7646
imp 7647 89
* 4915 944
s 7649
= 1297 7650
imp 7651 89
all 7652
imp 7653 89
* 1 7650
+ 7655 1295
= 951 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7654 7661
imp 7662 89
imp 7663 89
imp 7648 7664
imp 7665 89
imp 7666 89
imp 7633 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7629 7672
imp 7617 7673
imp 7602 7674
= 6386 872
imp 7676 89
all 7677
imp 7678 89
* 2958 1231
s 7680
= 169 7681
imp 7682 89
all 7683
imp 7684 89
* 1 7681
+ 7686 17
= 1208 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7685 7692
imp 7693 89
* 2958 944
s 7695
= 7 7696
imp 7697 89
all 7698
imp 7699 89
* 1 7696
+ 7701 5
= 951 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7700 7707
imp 7708 89
= 7 872
imp 7710 89
all 7711
imp 7712 89
* 872 112
+ 5 7714
s 7715
+ 7716 1
* 5917 1208
s 7718
= 7717 7719
imp 7720 89
all 7721
imp 7722 89
* 1 7719
+ 7724 7715
= 1215 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7723 7730
imp 7731 89
* 17 872
s 7733
+ 7734 1
* 5917 951
s 7736
= 7735 7737
imp 7738 89
all 7739
imp 7740 89
* 1 7737
+ 7742 7733
= 1231 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7741 7748
imp 7749 89
imp 7750 89
imp 7732 7751
imp 7752 89
imp 7753 89
imp 7713 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7709 7759
imp 7694 7760
imp 7679 7761
all 7762
= 665 944
imp 7764 89
all 7765
imp 7766 89
* 283 1208
s 7768
= 169 7769
imp 7770 89
all 7771
imp 7772 89
* 1 7769
+ 7774 17
= 1215 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7773 7780
imp 7781 89
* 283 951
s 7783
= 7 7784
imp 7785 89
all 7786
imp 7787 89
* 1 7784
+ 7789 5
= 1231 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7788 7795
imp 7796 89
= 7 944
imp 7798 89
all 7799
imp 7800 89
* 944 112
+ 5 7802
s 7803
+ 7804 1
* 1385 1215
s 7806
= 7805 7807
imp 7808 89
all 7809
imp 7810 89
* 1 7807
+ 7812 7803
= 1266 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7811 7818
imp 7819 89
* 17 944
s 7821
+ 7822 1
* 1385 1231
s 7824
= 7823 7825
imp 7826 89
all 7827
imp 7828 89
* 1 7825
+ 7830 7821
= 1208 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
imp 7838 89
imp 7820 7839
imp 7840 89
imp 7841 89
imp 7801 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7797 7847
imp 7782 7848
imp 7767 7849
all 7850
all 7851
spec 7852 127 2057
spec 7763 5 7853
spec 7675 1 7854
mp 7598 7855 2057
mp 7594 7856 2057
mp 7515 7857 2057
= 1983 127
imp 7859 89
all 7860
imp 7861 89
= 2509 5
imp 7863 89
all 7864
imp 7865 89
= 562 7558
imp 7867 89
all 7868
imp 7869 89
+ 7563 127
= 944 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7870 7876
imp 7877 89
= 4614 7650
imp 7879 89
all 7880
imp 7881 89
+ 7655 4612
= 951 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7882 7888
imp 7889 89
= 7 7650
imp 7891 89
all 7892
imp 7893 89
+ 7655 5
= 951 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
imp 7894 7900
imp 7901 89
= 7554 1
imp 7902 7903
imp 7890 7904
= 169 7737
imp 7906 89
all 7907
imp 7908 89
+ 7742 17
= 1231 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7909 7915
imp 7916 89
= 7 7737
imp 7918 89
all 7919
imp 7920 89
+ 7742 5
= 1231 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7921 7927
imp 7928 89
imp 7929 104
imp 7917 7930
all 7931
* 283 1231
s 7933
= 169 7934
imp 7935 89
all 7936
imp 7937 89
* 1 7934
+ 7939 17
= 1208 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 7938 7945
imp 7946 89
= 7 7934
imp 7948 89
all 7949
imp 7950 89
+ 7939 5
= 1208 7952
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7951 7957
imp 7958 89
imp 7959 104
imp 7947 7960
all 7961
all 7962
= 1215 462
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 460 7968
imp 7969 89
= 1215 617
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 616 7975
imp 7976 89
imp 7977 104
imp 7970 7978
all 7979
all 7980
all 7981
spec 630 872 2057
spec 7982 865 7983
spec 7963 563 7984
spec 7932 1700 7985
spec 7905 112 7986
mp 7571 7987 2057
mp 7878 7988 2057
= 7 4612
imp 7990 89
all 7991
imp 7992 89
+ 1 2137
= 1983 7540
imp 7995 89
all 7996
imp 7997 89
+ 7545 364
= 1231 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7998 8004
imp 8005 89
+ 17 1256
s 8007
+ 8008 1
= 8009 7635
imp 8010 89
all 8011
imp 8012 89
+ 7640 8007
= 1208 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8013 8019
imp 8020 89
= 7 7635
imp 8022 89
all 8023
imp 8024 89
+ 7640 5
= 1208 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8025 8031
imp 8032 89
= 7536 1
imp 8033 8034
imp 8021 8035
= 169 7719
imp 8037 89
all 8038
imp 8039 89
+ 7724 17
= 1215 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 8040 8046
imp 8047 89
= 7 7719
imp 8049 89
all 8050
imp 8051 89
+ 7724 5
= 1215 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8052 8058
imp 8059 89
imp 8060 104
imp 8048 8061
all 8062
* 283 1215
s 8064
= 169 8065
imp 8066 89
all 8067
imp 8068 89
* 1 8065
+ 8070 17
= 1266 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8069 8076
imp 8077 89
= 7 8065
imp 8079 89
all 8080
imp 8081 89
+ 8070 5
= 1266 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8082 8088
imp 8089 89
imp 8090 104
imp 8078 8091
all 8092
all 8093
v n18
= 8095 462
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 460 8100
imp 8101 89
= 8095 617
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 616 8107
imp 8108 89
imp 8109 104
imp 8102 8110
all 8111
all 8112
all 8113
spec 630 951 2057
spec 8114 944 8115
spec 8094 563 8116
spec 8063 7994 8117
spec 8036 127 8118
mp 7553 8119 2057
mp 8006 8120 2057
* 283 888
+ 8122 1
= 8123 7554
imp 8124 89
all 8125
imp 8126 89
= 7538 8122
imp 8128 89
all 8129
imp 8130 89
* 561 865
= 8009 8132
imp 8133 89
all 8134
imp 8135 89
+ 8132 1
= 8137 5
imp 8138 89
all 8139
imp 8140 89
= 8009 5
imp 8142 89
all 8143
imp 8144 89
imp 8141 8145
imp 8136 8146
* 872 364
+ 112 8148
s 8149
+ 8150 1
= 8151 17
imp 8152 89
all 8153
imp 8154 89
= 8151 5
imp 8156 89
all 8157
imp 8158 89
imp 108 8159
imp 8155 8160
all 8161
s 7994
spec 125 8163 2057
spec 8162 1508 8164
spec 8147 1700 8165
= 7538 7537
imp 8167 89
all 8168
imp 8169 89
= 8009 8008
imp 8171 89
all 8172
imp 8173 89
imp 8145 8145
imp 8174 8175
spec 8162 8163 8164
spec 8176 1508 8177
= 8163 8163
= 7537 1
imp 8180 8145
spec 110 8163 2057
spec 8181 8163 8182
refl 8163
law 8184
mp 8179 8183 8185
mp 8170 8178 8186
+ 888 7535
+ 8188 1
= 8189 8122
imp 8190 89
all 8191
imp 8192 89
= 7538 8188
imp 8194 89
all 8195
imp 8196 89
+ 865 1256
= 8009 8198
imp 8199 89
all 8200
imp 8201 89
+ 8198 1
= 8203 5
imp 8204 89
all 8205
imp 8206 89
imp 8207 8145
imp 8202 8208
+ 690 2137
spec 8162 8210 8164
spec 8209 1508 8211
+ 7535 1
= 8213 7535
imp 8214 89
all 8215
imp 8216 89
+ 1256 1
= 8218 5
imp 8219 89
all 8220
imp 8221 89
+ 865 5
= 8009 8223
imp 8224 89
all 8225
imp 8226 89
imp 8222 8227
imp 3024 8228
= 665 872
imp 8230 89
all 8231
imp 8232 89
+ 112 17
s 8234
+ 8235 1
+ 872 5
= 8236 8237
imp 8238 89
all 8239
imp 8240 89
imp 108 8241
imp 8233 8242
all 8243
spec 1363 1 2057
spec 1362 690 8245
spec 8244 2137 8246
spec 8229 2137 8247
mp 907 8248 2057
spec 92 2137 2057
mp 8217 8249 8250
mp 8197 8212 8251
= 8210 1508
= 8188 1
imp 8254 8207
spec 110 8210 2057
spec 8255 1508 8256
* 17 690
+ 8258 690
= 1 8122
= 8122 1
* 4383 690
* 4385 888
= 8263 1
+ 690 8258
+ 888 1
+ 1 888
= 8266 8267
spec 15 690 2057
spec 8268 8258 8269
+ 7265 8258
+ 1129 4577
+ 1 4577
= 8272 8273
spec 56 690 2057
refl 8271
law 8276
subst 8274 7265 690 8275 8277
* 4385 1
+ 55 238
= 8279 8280
+ 51 5
* 8282 1
+ 55 59
= 8283 8284
all 8285
spec 80 51 2057
spec 8286 17 8287
spec 8281 690 8288
subst 8264 8271 8265 8278 8289
subst 8264 8265 8259 8270 8290
* 1 888
= 8122 8292
refl 1508
law 8294
subst 8293 168 4383 4428 8295
subst 8261 8262 8259 8291 8296
subst 8260 1508 8259 8297 8295
= 8188 8266
* 888 1
= 8300 8292
spec 66 690 2057
spec 8301 17 8302
refl 8210
law 8304
subst 8299 2137 8258 8303 8305
subst 8254 8265 8259 8270 8306
subst 8254 8259 1508 8298 8307
mp 8253 8257 8308
mp 8193 8252 8309
mp 8131 8187 8310
mp 8131 8166 8311
= 8266 888
imp 8313 89
all 8314
imp 8315 89
+ 865 1
= 8317 5
imp 8318 89
all 8319
imp 8320 89
= 8137 148
imp 8322 89
all 8323
imp 8324 89
imp 8321 8325
imp 1352 8326
+ 5086 1
= 8328 731
imp 8329 89
all 8330
imp 8331 89
imp 108 8332
imp 7862 8333
all 8334
= 2509 112
imp 8336 89
all 8337
imp 8338 89
* 1158 17
+ 8340 1
= 8341 148
imp 8342 89
all 8343
imp 8344 89
imp 108 8345
imp 8339 8346
all 8347
all 8348
spec 157 168 2057
spec 8349 5 8350
spec 8335 690 8351
spec 8327 690 8352
= 169 1160
imp 8354 89
all 8355
imp 8356 89
+ 1165 17
= 944 8358
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
imp 8357 8363
imp 8364 89
= 562 7681
imp 8366 89
all 8367
imp 8368 89
+ 7686 127
= 1208 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8369 8375
imp 8376 89
imp 7709 5290
imp 8377 8378
* 3044 1208
s 8380
= 169 8381
imp 8382 89
all 8383
imp 8384 89
* 1 8381
+ 8386 17
= 1215 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8385 8392
imp 8393 89
* 3044 951
s 8395
= 7 8396
imp 8397 89
all 8398
imp 8399 89
* 1 8396
+ 8401 5
= 1231 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8400 8407
imp 8408 89
imp 8409 186
imp 8394 8410
all 8411
= 3016 865
imp 8413 89
all 8414
imp 8415 89
= 3016 1158
imp 8417 89
all 8418
imp 8419 89
= 6386 5
imp 8421 89
all 8422
imp 8423 89
= 3103 5
imp 8425 89
all 8426
imp 8427 89
imp 8424 8428
imp 5271 8429
= 5272 17
imp 8431 89
all 8432
imp 8433 89
imp 108 5276
imp 8434 8435
all 8436
spec 125 364 2057
spec 8437 563 8438
spec 8430 888 8439
spec 102 364 2057
mp 8420 8440 8441
mp 7602 8442 2057
mp 8416 2057 8443
spec 8412 17 8444
spec 8379 5 8445
mp 7617 8446 2057
mp 8365 8447 2057
mp 7500 8353 8448
spec 92 690 2057
mp 8316 8449 8450
mp 8127 8312 8451
subst 7993 7994 127 8121 8452
subst 7866 1700 112 7989 8453
intro 8454
mp 7571 2057 2057
intro 8456
intro 8457
mp 7573 2057 8458
intro 8459
dne 8460
mp 7571 8455 8461
intro 8462
mp 7553 2057 2057
intro 8464
intro 8465
mp 7573 2057 8466
intro 8467
dne 8468
mp 7553 8463 8469
intro 8470
mp 7574 2057 2057
intro 8472
intro 8473
mp 7576 2057 8474
intro 8475
dne 8476
mp 7574 8471 8477
intro 8478
mp 907 2057 2057
intro 8480
intro 8481
mp 7576 2057 8482
intro 8483
dne 8484
mp 907 8479 8485
intro 8486
mp 7577 8487 2057
mp 7862 2057 8488
intro 8489
gen 8490
mp 7579 7858 8491
intro 8492
dne 8493
mp 1352 2057 8494
intro 8495
gen 8496
mp 7517 7534 8497
intro 8498
dne 8499
mp 7500 2057 8500
intro 8501
gen 8502
mp 7479 7496 8503
intro 8504
dne 8505
intro 8506
intro 8507
gen 8508
gen 8509
intro 8510
intro 8511
gen 8512
mp 7234 7477 8513
mp 7150 7197 8514
intro 8515
intro 8516
intro 8517
intro 8518
intro 8519
gen 8520
gen 8521
gen 8522
gen 8523
gen 8524
gen 8525
gen 8526
gen 8527
mp 1446 7140 8528
intro 8529
+ 561 17
+ 8531 1
= 8532 135
imp 8533 89
all 8534
imp 8535 89
= 1354 8531
imp 8537 89
all 8538
imp 8539 89
+ 4376 1
+ 563 112
= 8541 8542
imp 8543 89
all 8544
imp 8545 89
+ 8542 1
= 8547 5
imp 8548 89
all 8549
imp 8550 89
= 8541 5
imp 8552 89
all 8553
imp 8554 89
imp 8551 8555
imp 8546 8556
+ 1829 1
= 8558 17
imp 8559 89
all 8560
imp 8561 89
= 8558 5
imp 8563 89
all 8564
imp 8565 89
imp 108 8566
imp 8562 8567
all 8568
+ 283 5
s 135
spec 125 8571 2057
spec 8569 8570 8572
spec 8557 25 8573
= 8571 8570
= 1353 1
imp 8576 8555
spec 110 8571 2057
spec 8577 8570 8578
= 1 8531
s 128
= 562 8581
spec 11 112 2057
spec 8582 5 8583
refl 8570
law 8585
subst 8580 8570 8571 8584 8586
mp 8575 8579 8587
mp 8540 8574 8588
= 8547 4462
imp 8590 89
all 8591
imp 8592 89
imp 121 8593
imp 7862 8594
= 2509 364
imp 8596 89
all 8597
imp 8598 89
+ 1158 17
+ 8600 1
= 8601 475
imp 8602 89
all 8603
imp 8604 89
imp 108 8605
imp 8599 8606
all 8607
= 6386 112
imp 8609 89
all 8610
imp 8611 89
+ 2958 17
+ 8613 1
= 8614 135
imp 8615 89
all 8616
imp 8617 89
imp 108 8618
imp 8612 8619
all 8620
all 8621
spec 144 283 2057
spec 8622 17 8623
spec 8608 5 8624
spec 8595 1 8625
mp 1352 8626 2057
mp 108 8627 2057
mp 8536 8589 8628
intro 8629
intro 8630
gen 8631
gen 8632
gen 8633
gen 8634
mp 1364 8530 8635
intro 8636
= 8 519
imp 8638 89
all 8639
imp 8640 89
+ 5 4209
= 17 8642
imp 1255 8643
imp 1240 8644
imp 1224 8645
all 8646
all 8647
all 8648
imp 8641 8649
all 8650
= 562 7696
imp 8652 89
all 8653
imp 8654 89
+ 7701 127
= 951 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 8655 8661
imp 8662 89
* 2958 865
s 8664
= 665 8665
imp 8666 89
all 8667
imp 8668 89
* 1 8665
+ 8670 112
= 872 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 8669 8676
imp 8677 89
* 2958 690
s 8679
= 7 8680
imp 8681 89
all 8682
imp 8683 89
* 1 8680
+ 8685 5
= 888 8686
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
imp 8684 8691
imp 8692 89
+ 17 3352
= 112 8694
imp 8693 8695
imp 8678 8696
imp 8663 8697
= 1983 8396
imp 8699 89
all 8700
imp 8701 89
+ 8401 364
= 1231 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8702 8708
imp 8709 89
* 3044 872
s 8711
= 169 8712
imp 8713 89
all 8714
imp 8715 89
* 1 8712
+ 8717 17
= 944 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8716 8723
imp 8724 89
* 3044 888
s 8726
= 7 8727
imp 8728 89
all 8729
imp 8730 89
* 1 8727
+ 8732 5
= 865 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 8731 8738
imp 8739 89
+ 5 3389
= 127 8741
imp 8740 8742
imp 8725 8743
imp 8710 8744
all 8745
* 3131 1231
s 8747
= 665 8748
imp 8749 89
all 8750
imp 8751 89
* 1 8748
+ 8753 112
= 1208 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 8752 8759
imp 8760 89
* 3131 944
s 8762
= 169 8763
imp 8764 89
all 8765
imp 8766 89
* 1 8763
+ 8768 17
= 951 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8767 8774
imp 8775 89
* 3131 865
s 8777
= 7 8778
imp 8779 89
all 8780
imp 8781 89
* 1 8778
+ 8783 5
= 872 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8782 8789
imp 8790 89
+ 5 2246
= 17 8792
imp 8791 8793
imp 8776 8794
imp 8761 8795
all 8796
all 8797
= 3016 512
imp 8799 89
all 8800
imp 8801 89
spec 8650 364 2057
spec 92 364 2057
mp 8802 8803 8804
spec 8798 17 8805
spec 8746 5 8806
spec 8698 1 8807
mp 1173 8808 2057
mp 1188 8809 2057
mp 1203 8810 2057
intro 8811
* 1385 1208
s 8813
= 665 8814
imp 8815 89
all 8816
imp 8817 89
* 1 8814
+ 8819 112
= 1215 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8818 8825
imp 8826 89
* 1385 951
s 8828
= 169 8829
imp 8830 89
all 8831
imp 8832 89
* 1 8829
+ 8834 17
= 1231 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8833 8840
imp 8841 89
= 7 1387
imp 8843 89
all 8844
imp 8845 89
+ 1392 5
= 944 8847
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 8846 8852
imp 8853 89
imp 8854 8643
imp 8842 8855
imp 8827 8856
all 8857
all 8858
all 8859
imp 1380 8860
imp 8650 8861
all 8862
= 2 512
imp 8864 89
all 8865
imp 8866 89
* 51 1231
s 8868
= 665 8869
imp 8870 89
all 8871
imp 8872 89
* 1 8869
+ 8874 112
= 1208 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8873 8880
imp 8881 89
* 51 944
s 8883
= 169 8884
imp 8885 89
all 8886
imp 8887 89
* 1 8884
+ 8889 17
= 951 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8888 8895
imp 8896 89
imp 7382 8793
imp 8897 8898
imp 8882 8899
all 8900
all 8901
all 8902
imp 8867 8903
ind 8650
+ 17 4209
= 112 8906
= 1145 7357
imp 8908 89
all 8909
imp 8910 89
+ 7362 51
= 872 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8911 8917
imp 8918 89
= 1145 1115
imp 8920 89
all 8921
imp 8922 89
+ 1120 51
= 944 8924
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
imp 8923 8929
imp 8930 89
imp 7408 7292
imp 8931 8932
= 7 8884
imp 8934 89
all 8935
imp 8936 89
+ 8889 5
= 951 8938
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
imp 8937 8943
imp 8944 89
imp 8945 104
imp 8897 8946
all 8947
= 169 7784
imp 8949 89
all 8950
imp 8951 89
+ 7789 17
= 1231 8953
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
imp 8952 8958
imp 8959 89
imp 7797 104
imp 8960 8961
all 8962
all 8963
= 1208 462
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 460 8969
imp 8970 89
= 1208 617
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 616 8976
imp 8977 89
imp 8978 104
imp 8971 8979
all 8980
all 8981
all 8982
spec 630 865 2057
spec 8983 888 8984
spec 8964 0 8985
spec 8948 51 8986
spec 8933 1 8987
mp 8919 8988 2057
mp 7382 8989 2057
+ 1 801
= 112 8991
= 216 8884
imp 8993 89
all 8994
imp 8995 89
+ 8889 0
= 951 8997
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 8996 9002
imp 9003 89
* 51 951
s 9005
= 216 9006
imp 9007 89
all 9008
imp 9009 89
* 1 9006
+ 9011 0
= 1231 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9010 9017
imp 9018 89
= 7 9006
imp 9020 89
all 9021
imp 9022 89
+ 9011 5
= 1231 9024
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 9023 9029
imp 9030 89
imp 9031 2400
imp 9019 9032
= 169 8869
imp 9034 89
all 9035
imp 9036 89
+ 8874 17
= 1208 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9037 9043
imp 9044 89
= 7 8869
imp 9046 89
all 9047
imp 9048 89
+ 8874 5
= 1208 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9049 9055
imp 9056 89
imp 9057 104
imp 9045 9058
all 9059
= 7 7769
imp 9061 89
all 9062
imp 9063 89
+ 7774 5
= 1215 9065
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 9064 9070
imp 9071 89
imp 9072 104
imp 7782 9073
all 9074
all 9075
= 1266 462
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 460 9081
imp 9082 89
= 1266 617
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 616 9088
imp 9089 89
imp 9090 104
imp 9083 9091
all 9092
all 9093
all 9094
spec 630 944 2057
spec 9095 872 9096
spec 9076 0 9097
spec 9060 0 9098
spec 9033 5 9099
mp 9004 9100 2057
mp 8897 9101 2057
+ 0 801
= 1 9103
= 6386 8869
imp 9105 89
all 9106
imp 9107 89
+ 8874 519
= 1208 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 9108 9114
imp 9115 89
* 51 1208
s 9117
= 6399 9118
imp 9119 89
all 9120
imp 9121 89
* 1 9118
+ 9123 690
= 1215 9124
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 9122 9129
imp 9130 89
= 7 9118
imp 9132 89
all 9133
imp 9134 89
+ 9123 5
= 1215 9136
imp 9137 89
all 9138
imp 9139 89
imp 9140 89
imp 9135 9141
imp 9142 89
imp 9143 6427
imp 9131 9144
* 51 1215
s 9146
= 169 9147
imp 9148 89
all 9149
imp 9150 89
* 1 9147
+ 9152 17
= 1266 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9151 9158
imp 9159 89
= 7 9147
imp 9161 89
all 9162
imp 9163 89
+ 9152 5
= 1266 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9164 9170
imp 9171 89
imp 9172 104
imp 9160 9173
all 9174
* 283 1266
s 9176
= 169 9177
imp 9178 89
all 9179
imp 9180 89
* 1 9177
+ 9182 17
= 8095 9183
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9181 9188
imp 9189 89
= 7 9177
imp 9191 89
all 9192
imp 9193 89
+ 9182 5
= 8095 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 9194 9200
imp 9201 89
imp 9202 104
imp 9190 9203
all 9204
all 9205
v n19
= 9207 462
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
imp 460 9212
imp 9213 89
= 9207 617
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 616 9219
imp 9220 89
imp 9221 104
imp 9214 9222
all 9223
all 9224
all 9225
spec 630 1231 2057
spec 9226 951 9227
spec 9206 0 9228
spec 9175 512 9229
spec 9145 17 9230
mp 9116 9231 2057
mp 8882 9232 2057
* 51 512
+ 0 9234
= 9103 1
+ 0 512
spec 3 512 2057
= 9103 2
spec 56 512 2057
refl 9235
law 9241
subst 9239 9234 512 9240 9242
subst 9236 9237 512 9238 9243
subst 9104 9235 512 9244 9242
subst 9104 512 17 9233 9245
subst 8992 0 5 9102 9246
subst 8907 51 1 8990 9247
intro 9248
intro 9249
intro 9250
gen 9251
gen 9252
gen 9253
intro 9254
mp 8904 8905 9255
* 563 1215
s 9257
= 7 9258
imp 9259 89
all 9260
imp 9261 89
* 1 9258
+ 9263 5
= 1266 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9262 9269
imp 9270 89
imp 9271 89
all 9272
* 168 1266
s 9274
= 7 9275
imp 9276 89
all 9277
imp 9278 89
* 1 9275
+ 9280 5
= 8095 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
imp 9279 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
= 9207 318
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 307 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
all 9301
spec 335 1208 2057
spec 9302 1231 9303
spec 9291 112 9304
+ 17 1700
= 112 9306
* 1158 1208
s 9308
= 7 9309
imp 9310 89
all 9311
imp 9312 89
* 1 9309
+ 9314 5
= 1215 9315
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 9313 9320
imp 9321 89
imp 9322 89
all 9323
* 168 1215
s 9325
= 7 9326
imp 9327 89
all 9328
imp 9329 89
* 1 9326
+ 9331 5
= 1266 9332
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 9330 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
= 8095 318
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 307 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
all 9352
spec 335 1231 2057
spec 9353 951 9354
spec 9342 127 9355
+ 112 7554
= 127 9357
= 7 7681
imp 9359 89
all 9360
imp 9361 89
+ 7686 5
= 1208 9363
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 9362 9368
imp 9369 89
imp 9370 89
all 9371
* 168 1208
s 9373
= 7 9374
imp 9375 89
all 9376
imp 9377 89
* 1 9374
+ 9379 5
= 1215 9380
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 9378 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
= 1266 318
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 307 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
all 9400
spec 335 951 2057
spec 9401 944 9402
spec 9390 364 9403
+ 127 4612
= 364 9405
* 951 127
+ 5 9407
s 9408
+ 9409 1
* 5917 9207
s 9411
= 9410 9412
imp 9413 89
all 9414
imp 9415 89
v n20
* 1 9412
+ 9418 9408
= 9417 9419
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 9416 9424
imp 9425 89
* 951 112
+ 5 9427
s 9428
+ 9429 1
* 5917 1266
s 9431
= 9430 9432
imp 9433 89
all 9434
imp 9435 89
* 1 9432
+ 9437 9428
= 8095 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 9436 9443
imp 9444 89
* 17 951
s 9446
+ 9447 1
= 9448 7719
imp 9449 89
all 9450
imp 9451 89
+ 7724 9446
= 1215 9453
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 9452 9458
imp 9459 89
imp 9460 89
imp 9445 9461
imp 9462 89
imp 9463 89
imp 9426 9464
imp 9465 89
imp 9466 89
all 9467
* 2958 1215
s 9469
= 169 9470
imp 9471 89
all 9472
imp 9473 89
* 1 9470
+ 9475 17
= 1266 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9474 9481
imp 9482 89
* 2958 8095
s 9484
= 665 9485
imp 9486 89
all 9487
imp 9488 89
* 1 9485
+ 9490 112
= 9207 9491
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 9489 9496
imp 9497 89
= 6386 951
imp 9499 89
all 9500
imp 9501 89
= 6399 1231
imp 9503 89
all 9504
imp 9505 89
* 3044 9207
s 9507
= 562 9508
imp 9509 89
all 9510
imp 9511 89
* 1 9508
+ 9513 127
= 9417 9514
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 9512 9519
imp 9520 89
* 3044 1266
s 9522
= 665 9523
imp 9524 89
all 9525
imp 9526 89
* 1 9523
+ 9528 112
= 8095 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9527 9534
imp 9535 89
= 7 8381
imp 9537 89
all 9538
imp 9539 89
+ 8386 5
= 1215 9541
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 9540 9546
imp 9547 89
* 1231 364
+ 5 9549
s 9550
+ 9551 1
* 6355 9417
s 9553
= 9552 9554
imp 9555 89
all 9556
imp 9557 89
v n21
* 1 9554
+ 9560 9550
= 9559 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9558 9566
imp 9567 89
* 1231 127
+ 5 9569
s 9570
+ 9571 1
* 6355 8095
s 9573
= 9572 9574
imp 9575 89
all 9576
imp 9577 89
* 1 9574
+ 9579 9570
= 9207 9580
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 9578 9585
imp 9586 89
* 17 1231
s 9588
+ 9589 1
* 6355 1215
s 9591
= 9590 9592
imp 9593 89
all 9594
imp 9595 89
* 1 9592
+ 9597 9588
= 1266 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9596 9603
imp 9604 89
imp 9605 89
imp 9587 9606
imp 9607 89
imp 9608 89
imp 9568 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9548 9614
imp 9536 9615
imp 9521 9616
imp 9506 9617
= 6519 1208
imp 9619 89
all 9620
imp 9621 89
* 3131 9417
s 9623
= 1983 9624
imp 9625 89
all 9626
imp 9627 89
* 1 9624
+ 9629 364
= 9559 9630
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 9628 9635
imp 9636 89
* 3131 8095
s 9638
= 169 9639
imp 9640 89
all 9641
imp 9642 89
* 1 9639
+ 9644 17
= 9207 9645
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 9643 9650
imp 9651 89
* 3131 1215
s 9653
= 7 9654
imp 9655 89
all 9656
imp 9657 89
* 1 9654
+ 9659 5
= 1266 9660
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
imp 9658 9665
imp 9666 89
* 1208 512
+ 5 9668
s 9669
+ 9670 1
s 5906
* 9672 9559
s 9673
= 9671 9674
imp 9675 89
all 9676
imp 9677 89
v n22
* 1 9674
+ 9680 9669
= 9679 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9678 9686
imp 9687 89
* 1208 112
+ 5 9689
s 9690
+ 9691 1
* 9672 9207
s 9693
= 9692 9694
imp 9695 89
all 9696
imp 9697 89
* 1 9694
+ 9699 9690
= 9417 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9698 9705
imp 9706 89
* 17 1208
s 9708
+ 9709 1
* 9672 1266
s 9711
= 9710 9712
imp 9713 89
all 9714
imp 9715 89
* 1 9712
+ 9717 9708
= 8095 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 9716 9723
imp 9724 89
imp 9725 89
imp 9707 9726
imp 9727 89
imp 9728 89
imp 9688 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9667 9734
imp 9652 9735
imp 9637 9736
imp 9622 9737
all 9738
+ 5906 1
= 9740 1215
imp 9741 89
all 9742
imp 9743 89
* 5906 9559
s 9745
= 665 9746
imp 9747 89
all 9748
imp 9749 89
* 1 9746
+ 9751 112
= 9679 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9750 9757
imp 9758 89
* 5906 9207
s 9760
= 169 9761
imp 9762 89
all 9763
imp 9764 89
* 1 9761
+ 9766 17
= 9417 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9765 9772
imp 9773 89
* 5906 1266
s 9775
= 7 9776
imp 9777 89
all 9778
imp 9779 89
* 1 9776
+ 9781 5
= 8095 9782
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 9780 9787
imp 9788 89
* 1215 127
+ 5 9790
s 9791
+ 9792 1
s 6146
* 9794 9679
s 9795
= 9793 9796
imp 9797 89
all 9798
imp 9799 89
v n23
* 1 9796
+ 9802 9791
= 9801 9803
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 9800 9808
imp 9809 89
* 1215 112
+ 5 9811
s 9812
+ 9813 1
* 9794 9417
s 9815
= 9814 9816
imp 9817 89
all 9818
imp 9819 89
* 1 9816
+ 9821 9812
= 9559 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9820 9827
imp 9828 89
* 17 1215
s 9830
+ 9831 1
* 9794 8095
s 9833
= 9832 9834
imp 9835 89
all 9836
imp 9837 89
* 1 9834
+ 9839 9830
= 9207 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
imp 9838 9845
imp 9846 89
imp 9847 89
imp 9829 9848
imp 9849 89
imp 9850 89
imp 9810 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9789 9856
imp 9774 9857
imp 9759 9858
imp 9744 9859
all 9860
all 9861
= 562 1266
imp 9863 89
all 9864
imp 9865 89
* 561 9679
s 9867
= 665 9868
imp 9869 89
all 9870
imp 9871 89
* 1 9868
+ 9873 112
= 9801 9874
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 9872 9879
imp 9880 89
* 561 9417
s 9882
= 169 9883
imp 9884 89
all 9885
imp 9886 89
* 1 9883
+ 9888 17
= 9559 9889
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 9887 9894
imp 9895 89
* 561 8095
s 9897
= 7 9898
imp 9899 89
all 9900
imp 9901 89
* 1 9898
+ 9903 5
= 9207 9904
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
imp 9902 9909
imp 9910 89
* 1266 127
+ 5 9912
s 9913
+ 9914 1
* 943 9801
s 9916
= 9915 9917
imp 9918 89
all 9919
imp 9920 89
v n24
* 1 9917
+ 9923 9913
= 9922 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
imp 9921 9929
imp 9930 89
* 1266 112
+ 5 9932
s 9933
+ 9934 1
* 943 9559
s 9936
= 9935 9937
imp 9938 89
all 9939
imp 9940 89
* 1 9937
+ 9942 9933
= 9679 9943
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 9941 9948
imp 9949 89
* 17 1266
s 9951
+ 9952 1
* 943 9207
s 9954
= 9953 9955
imp 9956 89
all 9957
imp 9958 89
* 1 9955
+ 9960 9951
= 9417 9961
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 9959 9966
imp 9967 89
imp 9968 89
imp 9950 9969
imp 9970 89
imp 9971 89
imp 9931 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9911 9977
imp 9896 9978
imp 9881 9979
imp 9866 9980
all 9981
all 9982
all 9983
spec 9984 512 2057
spec 9862 17 9985
spec 9739 5 9986
spec 9618 1 9987
mp 9502 9988 2057
mp 9498 9989 2057
mp 9483 9990 2057
mp 9370 9991 2057
* 127 872
+ 364 9993
= 512 9994
* 1 944
+ 512 9996
= 519 9997
= 1983 7719
imp 9999 89
all 10000
imp 10001 89
+ 7724 364
= 1215 10003
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
imp 10002 10008
imp 10009 89
* 112 1231
s 10011
+ 10012 1
= 10013 9592
imp 10014 89
all 10015
imp 10016 89
+ 9597 10011
= 1266 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10017 10023
imp 10024 89
= 7 9592
imp 10026 89
all 10027
imp 10028 89
+ 9597 5
= 1266 10030
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
imp 10029 10035
imp 10036 89
= 9446 1
imp 10037 10038
imp 10025 10039
= 169 9712
imp 10041 89
all 10042
imp 10043 89
+ 9717 17
= 8095 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 10044 10050
imp 10051 89
= 7 9712
imp 10053 89
all 10054
imp 10055 89
+ 9717 5
= 8095 10057
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 10056 10062
imp 10063 89
imp 10064 104
imp 10052 10065
all 10066
* 283 8095
s 10068
= 169 10069
imp 10070 89
all 10071
imp 10072 89
* 1 10069
+ 10074 17
= 9207 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 10073 10080
imp 10081 89
= 7 10069
imp 10083 89
all 10084
imp 10085 89
+ 10074 5
= 9207 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10086 10092
imp 10093 89
imp 10094 104
imp 10082 10095
all 10096
all 10097
= 9417 462
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 460 10103
imp 10104 89
= 9417 617
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 616 10110
imp 10111 89
imp 10112 104
imp 10105 10113
all 10114
all 10115
all 10116
spec 630 1208 2057
spec 10117 1231 10118
spec 10098 2958 10119
spec 10067 3112 10120
spec 10040 127 10121
mp 9460 10122 2057
mp 10010 10123 2057
* 9446 944
+ 1 10125
= 519 10126
* 944 17
+ 1 10128
= 2509 9432
imp 10130 89
all 10131
imp 10132 89
+ 9437 512
= 8095 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10133 10139
imp 10140 89
+ 17 9569
s 10142
+ 10143 1
= 10144 9574
imp 10145 89
all 10146
imp 10147 89
+ 9579 10142
= 9207 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 10148 10154
imp 10155 89
= 7 9574
imp 10157 89
all 10158
imp 10159 89
+ 9579 5
= 9207 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10160 10166
imp 10167 89
= 9428 1
imp 10168 10169
imp 10156 10170
= 169 9694
imp 10172 89
all 10173
imp 10174 89
+ 9699 17
= 9417 10176
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 10175 10181
imp 10182 89
= 7 9694
imp 10184 89
all 10185
imp 10186 89
+ 9699 5
= 9417 10188
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 10187 10193
imp 10194 89
imp 10195 104
imp 10183 10196
all 10197
* 283 9417
s 10199
= 169 10200
imp 10201 89
all 10202
imp 10203 89
* 1 10200
+ 10205 17
= 9559 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10204 10211
imp 10212 89
= 7 10200
imp 10214 89
all 10215
imp 10216 89
+ 10205 5
= 9559 10218
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
imp 10217 10223
imp 10224 89
imp 10225 104
imp 10213 10226
all 10227
all 10228
= 9679 462
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 460 10234
imp 10235 89
= 9679 617
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 616 10241
imp 10242 89
imp 10243 104
imp 10236 10244
all 10245
all 10246
all 10247
spec 630 1266 2057
spec 10248 1215 10249
spec 10229 2958 10250
spec 10198 10129 10251
spec 10171 364 10252
mp 9445 10253 2057
mp 10141 10254 2057
+ 9428 10125
= 1 10256
+ 1 7802
= 6386 9412
imp 10259 89
all 10260
imp 10261 89
+ 9418 519
= 9417 10263
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10262 10268
imp 10269 89
+ 17 9549
s 10271
+ 10272 1
= 10273 9554
imp 10274 89
all 10275
imp 10276 89
+ 9560 10271
= 9559 10278
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 10277 10283
imp 10284 89
= 7 9554
imp 10286 89
all 10287
imp 10288 89
+ 9560 5
= 9559 10290
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 10289 10295
imp 10296 89
= 9408 1
imp 10297 10298
imp 10285 10299
= 169 9674
imp 10301 89
all 10302
imp 10303 89
+ 9680 17
= 9679 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10304 10310
imp 10311 89
= 7 9674
imp 10313 89
all 10314
imp 10315 89
+ 9680 5
= 9679 10317
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
imp 10316 10322
imp 10323 89
imp 10324 104
imp 10312 10325
all 10326
* 283 9679
s 10328
= 169 10329
imp 10330 89
all 10331
imp 10332 89
* 1 10329
+ 10334 17
= 9801 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10333 10340
imp 10341 89
= 7 10329
imp 10343 89
all 10344
imp 10345 89
+ 10334 5
= 9801 10347
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 10346 10352
imp 10353 89
imp 10354 104
imp 10342 10355
all 10356
all 10357
= 9922 462
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 460 10363
imp 10364 89
= 9922 617
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
imp 616 10370
imp 10371 89
imp 10372 104
imp 10365 10373
all 10374
all 10375
all 10376
spec 630 9207 2057
spec 10377 8095 10378
spec 10358 2958 10379
spec 10327 10258 10380
spec 10300 512 10381
mp 9426 10382 2057
mp 10270 10383 2057
* 951 1
+ 5 10385
= 10386 10256
+ 17 3025
= 562 9639
imp 10389 89
all 10390
imp 10391 89
+ 9644 127
= 9207 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 10392 10398
imp 10399 89
+ 112 9996
= 127 10401
imp 9667 10402
imp 10400 10403
imp 9637 10404
= 2509 9746
imp 10406 89
all 10407
imp 10408 89
+ 9751 512
= 9679 10410
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10409 10415
imp 10416 89
* 1 951
+ 5 10418
= 364 10419
imp 9789 10420
imp 9774 10421
imp 10417 10422
all 10423
* 6146 9679
s 10425
= 665 10426
imp 10427 89
all 10428
imp 10429 89
* 1 10426
+ 10431 112
= 9801 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10430 10437
imp 10438 89
* 6146 9417
s 10440
= 169 10441
imp 10442 89
all 10443
imp 10444 89
* 1 10441
+ 10446 17
= 9559 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 10445 10452
imp 10453 89
* 6146 8095
s 10455
= 7 10456
imp 10457 89
all 10458
imp 10459 89
* 1 10456
+ 10461 5
= 9207 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 10460 10467
imp 10468 89
* 1 1231
+ 5 10470
= 17 10471
imp 10469 10472
imp 10454 10473
imp 10439 10474
all 10475
all 10476
= 5272 1231
imp 10478 89
all 10479
imp 10480 89
= 5272 3044
imp 10482 89
all 10483
imp 10484 89
= 8266 3131
imp 10486 89
all 10487
imp 10488 89
= 6519 5
imp 10490 89
all 10491
imp 10492 89
= 8266 5
imp 10494 89
all 10495
imp 10496 89
imp 10493 10497
imp 10489 10498
= 8317 17
imp 10500 89
all 10501
imp 10502 89
imp 108 8321
imp 10503 10504
all 10505
spec 125 519 2057
spec 10506 2958 10507
spec 10499 951 10508
spec 102 519 2057
mp 10485 10509 10510
mp 9506 10511 2057
mp 10481 2057 10512
spec 10477 112 10513
spec 10424 17 10514
spec 10405 5 10515
mp 9521 10516 2057
mp 9536 10517 2057
mp 8394 10518 2057
refl 112
law 10520
subst 2022 112 10388 10519 10521
+ 112 7821
* 951 10523
+ 5 10524
= 10525 1
* 872 944
* 5 10527
+ 10528 7821
+ 1 10529
* 3112 872
+ 10129 10531
= 10256 1
+ 1 7821
+ 10534 10528
* 112 951
+ 5 10536
* 944 951
* 17 10538
+ 10537 10539
= 10540 1
+ 7821 10528
+ 1 10542
+ 10536 10539
+ 5 10544
= 10545 8
+ 10536 1
+ 1 10536
= 10547 10548
spec 15 7821 2057
spec 10549 10528 10550
refl 10543
law 10552
subst 10546 10542 10529 10551 10553
+ 10537 1
+ 5 10547
= 10555 10556
spec 23 1 2057
spec 22 7821 10558
spec 10557 10528 10559
subst 10541 10543 10530 10554 10560
+ 10534 10531
+ 10537 10125
= 10563 10555
= 10125 1
* 944 872
* 5 10566
* 951 944
* 17 10568
= 10569 70
= 10385 10418
spec 66 944 2057
spec 10571 872 10572
refl 10567
law 10574
subst 10570 10566 10527 10573 10575
* 9446 1
* 17 10385
= 10577 10578
* 148 1
* 112 59
= 10580 10581
all 10582
spec 86 5 2057
spec 10583 944 10584
spec 10579 872 10585
subst 10565 10567 10528 10576 10586
refl 10562
law 10588
subst 10564 10531 10528 10587 10589
= 10256 10126
= 9428 8
spec 10571 17 10572
refl 10129
law 10594
subst 10592 10128 7821 10593 10595
refl 10532
law 10597
subst 10591 10129 10534 10596 10598
subst 10533 10562 10535 10590 10599
subst 10533 10535 10530 10561 10600
subst 10257 10532 10530 10601 10598
= 10525 8
* 944 10388
= 10524 1
+ 3025 17
* 944 10606
+ 7821 112
* 951 10608
= 10609 1
* 944 3025
+ 10611 10128
* 951 7821
+ 10613 9427
= 10614 1
+ 10528 10128
+ 10539 9427
+ 10539 1
= 10617 10618
refl 10616
law 10620
subst 10619 10128 7821 10593 10621
+ 1 9427
= 10614 10623
= 10613 1
* 944 5
* 10626 872
* 951 17
* 10628 944
= 10629 9996
spec 10571 5 10572
refl 10627
law 10632
subst 10630 10626 3112 10631 10633
= 1 10629
* 10628 1
* 951 70
= 10636 10637
* 1231 5
* 10639 1
* 1231 59
= 10640 10641
all 10642
spec 86 944 2057
spec 10643 5 10644
spec 10638 872 10645
subst 10635 10627 10611 10646 10633
subst 10625 10627 10531 10634 10647
subst 10625 10531 10567 10586 10648
subst 10625 10567 10528 10576 10649
refl 10612
law 10651
subst 10624 10611 10528 10650 10652
subst 10615 10616 10529 10622 10653
+ 7821 1
* 951 10655
+ 10613 10385
= 10656 10657
* 1231 8
* 1231 1
+ 10639 10660
= 10659 10661
all 10662
spec 74 944 2057
spec 10663 3025 10664
spec 10658 17 10665
subst 10610 10612 10529 10654 10666
= 10524 10385
spec 4410 3025 4411
refl 10604
law 10670
subst 10668 10388 10606 10669 10671
subst 10605 10607 10529 10667 10672
+ 1 10604
refl 10674
law 10675
subst 10603 10604 10529 10673 10676
subst 10526 10530 10532 10602 10677
subst 10387 10388 112 10522 10678
subst 10257 10258 512 10384 10679
subst 10127 10129 364 10255 10680
subst 9998 3112 127 10124 10681
intro 10682
mp 9460 2057 2057
intro 10684
intro 10685
mp 9462 2057 10686
intro 10687
dne 10688
mp 9460 10683 10689
intro 10690
mp 9445 2057 2057
intro 10692
intro 10693
mp 9462 2057 10694
intro 10695
dne 10696
mp 9445 10691 10697
intro 10698
mp 9463 2057 2057
intro 10700
intro 10701
mp 9465 2057 10702
intro 10703
dne 10704
mp 9463 10699 10705
intro 10706
mp 9426 2057 2057
intro 10708
intro 10709
mp 9465 2057 10710
intro 10711
dne 10712
mp 9426 10707 10713
intro 10714
mp 9466 10715 2057
mp 9995 2057 10716
intro 10717
gen 10718
mp 9468 9992 10719
intro 10720
dne 10721
mp 9406 2057 10722
intro 10723
gen 10724
mp 9372 9404 10725
intro 10726
dne 10727
mp 9358 2057 10728
intro 10729
gen 10730
mp 9324 9356 10731
intro 10732
dne 10733
mp 9307 2057 10734
intro 10735
gen 10736
mp 9273 9305 10737
intro 10738
dne 10739
intro 10740
intro 10741
intro 10742
gen 10743
gen 10744
gen 10745
intro 10746
intro 10747
gen 10748
mp 8863 9256 10749
mp 8651 8812 10750
intro 10751
intro 10752
intro 10753
intro 10754
intro 10755
intro 10756
intro 10757
gen 10758
gen 10759
gen 10760
gen 10761
gen 10762
gen 10763
gen 10764
gen 10765
gen 10766
gen 10767
gen 10768
gen 10769
mp 1348 8637 10770
intro 10771
imp 2083 104
= 2469 5
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
imp 1028 10778
imp 10779 89
imp 359 10780
imp 10781 89
imp 10773 10782
imp 10783 89
imp 10784 89
all 10785
imp 2203 104
+ 3466 17
= 10788 5
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 511 10793
imp 10794 89
imp 1924 10795
imp 10796 89
imp 10787 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 6109 10802
imp 720 10803
spec 1102 5 2057
spec 10804 1 10805
mp 1028 10806 2057
mp 1041 10807 2057
mp 10781 2057 2057
intro 10809
intro 10810
mp 10783 2057 10811
intro 10812
dne 10813
mp 359 10814 2057
mp 10779 10815 2622
intro 10816
dne 10817
mp 1028 2057 10818
intro 10819
gen 10820
mp 10786 10808 10821
intro 10822
dne 10823
intro 10824
intro 10825
intro 10826
intro 10827
gen 10828
gen 10829
gen 10830
gen 10831
gen 10832
gen 10833
mp 1113 10772 10834
intro 10835
+ 5 1074
= 10837 1
add0 1
law 10839
= 10837 8
mul0 0
law 10842
refl 1075
law 10844
subst 10841 1074 0 10843 10845
subst 10838 6984 1 10840 10846
gen 10847
mp 1077 10836 10848
intro 10849
= 7 425
imp 10851 89
all 10852
imp 10853 89
+ 6551 5
= 364 10855
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 10854 10860
imp 10861 89
imp 264 10862
all 10863
= 169 303
imp 10865 89
all 10866
imp 10867 89
+ 317 17
= 127 10869
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 10868 10874
imp 10875 89
= 169 847
imp 10877 89
all 10878
imp 10879 89
+ 852 17
= 512 10881
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 10880 10886
imp 10887 89
imp 860 104
imp 10888 10889
all 10890
spec 6475 5 6496
spec 10891 1 10892
spec 626 5 10893
mp 325 10894 2057
= 25 17
imp 10896 89
all 10897
imp 10898 89
spec 10863 5 2057
spec 92 5 2057
mp 10899 10900 10901
mp 10876 10895 10902
intro 10903
+ 6338 1
= 10905 6340
imp 10906 89
all 10907
imp 10908 89
+ 6345 6
= 364 10910
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
imp 10909 10915
imp 10916 89
imp 423 10917
imp 10863 10918
all 10919
imp 7030 1024
ind 10863
intro 2057
mp 10921 10922 10923
= 7 1048
imp 10925 89
all 10926
imp 10927 89
+ 1053 5
= 512 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10928 10934
imp 10935 89
+ 51 55
= 1043 1
= 1 6
= 6 1
spec 15 1 2057
spec 14 51 10941
+ 5 51
= 1 10943
= 10943 1
s 6984
+ 5 0
s 10947
= 10948 193
refl 10946
law 10950
subst 10949 6984 1 10840 10951
addS 1 0
law 10953
subst 10945 10946 193 10952 10954
refl 7002
law 10956
subst 10944 7002 193 10955 10957
subst 10940 7002 216 10942 10958
refl 193
law 10960
subst 10939 193 216 10959 10961
= 1043 216
spec 56 1 2057
refl 10937
law 10965
subst 10963 55 1 10964 10966
subst 10938 216 193 10962 10967
= 1045 5249
imp 10969 89
all 10970
imp 10971 89
+ 5254 1043
= 519 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10972 10978
imp 10979 89
imp 528 10980
imp 511 10981
all 10982
spec 10983 1 2057
spec 1063 1 10984
mp 423 10985 2057
= 25 168
imp 10987 89
all 10988
imp 10989 89
imp 186 108
imp 10990 10991
spec 125 1 2057
spec 124 193 10993
spec 10992 17 10994
spec 102 1 2057
mp 102 10995 10996
mp 423 10997 2057
mp 264 2057 10998
mp 10862 10986 10999
subst 10936 10937 193 10968 11000
intro 11001
intro 11002
gen 11003
mp 10920 10924 11004
mp 10864 10904 11005
intro 11006
intro 11007
intro 11008
gen 11009
gen 11010
gen 11011
gen 11012
mp 1073 10850 11013
intro 11014
imp 881 6793
all 11016
all 11017
imp 7144 11018
all 11019
imp 7180 738
imp 7165 11021
imp 1203 104
imp 1188 11023
all 11024
spec 11019 112 2057
mp 7189 11026 7191
spec 11025 5 11027
spec 11022 1 11028
mp 845 11029 2057
mp 860 11030 2057
intro 11031
imp 7227 104
imp 7212 11033
all 11034
all 11035
imp 730 11036
imp 11019 11037
all 11038
imp 7258 104
imp 7246 11040
all 11041
all 11042
imp 2643 11043
ind 11019
= 169 7266
imp 11046 89
all 11047
imp 11048 89
+ 7271 17
= 888 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11049 11055
imp 11056 89
imp 7291 104
imp 11057 11058
spec 7309 1 7347
spec 11059 0 11060
mp 7258 11061 2057
mp 815 11062 2057
subst 1066 1 0 11063 2716
= 665 7357
imp 11065 89
all 11066
imp 11067 89
+ 7362 112
= 872 11069
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11068 11074
imp 11075 89
imp 7382 738
imp 11076 11077
spec 7411 5 7464
spec 11078 0 11079
mp 7246 11080 2057
mp 1143 11081 2057
subst 738 0 1 11064 11082
intro 11083
intro 11084
gen 11085
gen 11086
intro 11087
mp 11044 11045 11088
= 888 0
imp 11090 750
= 216 865
imp 11092 89
all 11093
imp 11094 89
+ 1276 1
= 11096 5
imp 11097 89
imp 7713 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11095 11103
imp 11104 89
imp 11091 11105
imp 11106 89
imp 11090 104
* 865 1
+ 11109 17
= 11110 5
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 3024 11115
imp 11116 89
imp 11095 11117
imp 11118 89
imp 11108 11119
imp 11120 89
imp 7902 89
imp 8021 11122
imp 11123 89
imp 11124 89
imp 11121 11125
imp 11126 89
imp 11127 89
imp 11107 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
= 865 0
imp 11136 750
= 216 872
imp 11138 89
all 11139
imp 11140 89
+ 7714 1
= 11142 5
imp 11143 89
imp 7801 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11141 11149
imp 11150 89
imp 11137 11151
imp 11152 89
imp 11136 104
* 872 1
+ 11155 17
= 11156 5
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
imp 3111 11161
imp 11162 89
imp 11141 11163
imp 11164 89
imp 11154 11165
imp 11166 89
+ 17 8148
s 11168
+ 11169 1
= 11170 7719
imp 11171 89
all 11172
imp 11173 89
+ 7724 11168
= 1215 11175
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
imp 11174 11180
imp 11181 89
imp 7929 89
imp 11182 11183
imp 11184 89
imp 11185 89
imp 11167 11186
imp 11187 89
imp 11188 89
imp 11153 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 7629 11197
imp 7617 11198
imp 7602 11199
= 872 0
imp 11201 750
= 216 944
imp 11203 89
all 11204
imp 11205 89
= 7 951
imp 11207 89
all 11208
imp 11209 89
+ 7802 1
= 11211 5
imp 11212 89
imp 11210 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11206 11218
imp 11219 89
imp 11202 11220
imp 11221 89
imp 11201 104
= 169 944
imp 11224 89
all 11225
imp 11226 89
* 944 1
+ 11228 17
= 11229 5
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
imp 11206 11236
imp 11237 89
imp 11223 11238
imp 11239 89
* 944 127
+ 17 11241
s 11242
+ 11243 1
= 11244 9592
imp 11245 89
all 11246
imp 11247 89
+ 9597 11242
= 1266 11249
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 11248 11254
imp 11255 89
* 6355 1231
s 11257
= 7 11258
imp 11259 89
all 11260
imp 11261 89
* 1 11258
+ 11263 5
= 1208 11264
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 11262 11269
imp 11270 89
imp 11271 89
imp 11256 11272
imp 11273 89
imp 11274 89
imp 11240 11275
imp 11276 89
imp 11277 89
imp 11222 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 7709 11286
imp 7694 11287
imp 7679 11288
all 11289
= 944 0
imp 11291 750
= 216 951
imp 11293 89
all 11294
imp 11295 89
= 7 1231
imp 11297 89
all 11298
imp 11299 89
+ 9427 1
= 11301 5
imp 11302 89
imp 11300 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 11296 11308
imp 11309 89
imp 11292 11310
imp 11311 89
imp 11291 104
= 169 951
imp 11314 89
all 11315
imp 11316 89
+ 10385 17
= 11318 5
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11317 11323
imp 11324 89
imp 11296 11325
imp 11326 89
imp 11313 11327
imp 11328 89
+ 17 9407
s 11330
+ 11331 1
* 943 1266
s 11333
= 11332 11334
imp 11335 89
all 11336
imp 11337 89
* 1 11334
+ 11339 11330
= 8095 11340
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 11338 11345
imp 11346 89
* 943 1208
s 11348
= 7 11349
imp 11350 89
all 11351
imp 11352 89
* 1 11349
+ 11354 5
= 1215 11355
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
imp 11353 11360
imp 11361 89
imp 11362 89
imp 11347 11363
imp 11364 89
imp 11365 89
imp 11329 11366
imp 11367 89
imp 11368 89
imp 11312 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 7797 11377
imp 7782 11378
imp 7767 11379
all 11380
all 11381
spec 11382 127 2057
spec 11290 5 11383
spec 11200 1 11384
mp 7598 11385 2057
mp 7594 11386 2057
mp 7515 11387 2057
= 364 127
= 512 1
= 8007 1
* 888 17
+ 5 11392
+ 17 1276
= 11394 1
+ 11392 5
+ 1276 17
= 11397 1
= 1983 7650
imp 11399 89
all 11400
imp 11401 89
+ 7655 364
= 951 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11402 11408
imp 11409 89
= 169 11258
imp 11411 89
all 11412
imp 11413 89
+ 11263 17
= 1208 11415
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
imp 11414 11420
imp 11421 89
imp 11271 104
imp 11422 11423
all 11424
spec 9076 1158 9097
spec 11425 1 11426
spec 7931 127 11427
mp 7902 11428 2057
mp 11410 11429 2057
imp 11136 2083
* 872 127
+ 11432 1
= 11433 17
imp 11434 89
imp 7801 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11141 11440
imp 11441 89
imp 11431 11442
imp 11443 89
imp 11136 1066
+ 11155 5
= 11446 17
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
imp 7713 11451
imp 11452 89
imp 11141 11453
imp 11454 89
imp 11445 11455
imp 11456 89
imp 11457 11097
imp 11444 11458
imp 11201 751
+ 10128 1
= 11461 112
imp 11462 89
imp 11210 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11206 11468
imp 11469 89
imp 11460 11470
imp 11471 89
imp 11201 2004
+ 11228 5
= 11474 112
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 7801 11479
imp 11480 89
imp 11206 11481
imp 11482 89
imp 11473 11483
imp 11484 89
* 872 5
+ 11486 1
= 11487 17
imp 11485 11488
imp 11472 11489
all 11490
spec 799 1 2057
spec 798 888 11492
spec 11491 17 11493
spec 11459 5 11494
mp 11107 11495 2057
mp 11121 11496 2057
subst 11398 1 127 11430 11497
+ 5 7554
= 1 11397
+ 7554 5
+ 4612 1
+ 1 4612
= 11502 11503
spec 15 7554 2057
spec 11504 5 11505
= 11397 42
* 1 865
= 11109 11508
spec 66 888 2057
spec 11509 17 11510
refl 11396
law 11512
subst 11507 11392 7554 11511 11513
subst 11398 11501 11499 11506 11514
subst 11500 11396 11499 11515 11513
= 11394 25
refl 11393
law 11518
subst 11517 11392 7554 11511 11519
subst 11395 11499 11396 11516 11520
subst 11395 11396 127 11498 11521
+ 17 11109
= 11523 11394
= 665 7696
imp 11525 89
all 11526
imp 11527 89
+ 7701 112
= 951 11529
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
imp 11528 11534
imp 11535 89
= 1983 8381
imp 11537 89
all 11538
imp 11539 89
+ 8386 364
= 1215 11541
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 11540 11546
imp 11547 89
imp 8409 2503
imp 11548 11549
= 169 9654
imp 11551 89
all 11552
imp 11553 89
+ 9659 17
= 1266 11555
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
imp 11554 11560
imp 11561 89
= 7 8748
imp 11563 89
all 11564
imp 11565 89
+ 8753 5
= 1208 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11566 11572
imp 11573 89
imp 11574 104
imp 11562 11575
all 11576
= 3103 872
imp 11578 89
all 11579
imp 11580 89
= 6399 5
imp 11582 89
all 11583
imp 11584 89
imp 11585 5276
imp 10485 11586
= 8266 17
imp 11588 89
all 11589
imp 11590 89
imp 108 10497
imp 11591 11592
all 11593
spec 125 512 2057
spec 11594 1158 11595
spec 11587 865 11596
mp 5271 11597 5298
mp 7679 11598 2057
mp 11581 2057 11599
spec 11577 112 11600
spec 11550 17 11601
mp 8377 11602 2057
mp 11536 11603 2057
subst 2022 112 17 11604 10521
subst 11524 17 112 11605 11519
subst 11391 11393 127 11522 11606
= 2509 7635
imp 11608 89
all 11609
imp 11610 89
+ 7640 512
= 1208 11612
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 11611 11617
imp 11618 89
= 6386 7719
imp 11620 89
all 11621
imp 11622 89
+ 7724 519
= 1215 11624
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 11623 11629
imp 11630 89
imp 8060 11390
imp 11631 11632
= 169 9592
imp 11634 89
all 11635
imp 11636 89
+ 9597 17
= 1266 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 11637 11643
imp 11644 89
imp 10037 104
imp 11645 11646
all 11647
spec 9206 1158 9228
spec 11648 364 11649
spec 11633 7536 11650
mp 11619 11651 2057
mp 8021 11652 2057
subst 11390 7536 127 11607 11653
intro 11654
mp 7902 2057 2057
intro 11656
intro 11657
mp 11123 2057 11658
intro 11659
dne 11660
mp 7902 11655 11661
intro 11662
mp 8021 2057 2057
intro 11664
intro 11665
mp 11123 2057 11666
intro 11667
dne 11668
mp 8021 11663 11669
intro 11670
mp 11124 2057 2057
intro 11672
intro 11673
mp 11126 2057 11674
intro 11675
dne 11676
mp 11124 11671 11677
intro 11678
mp 11121 2057 2057
intro 11680
intro 11681
mp 11126 2057 11682
intro 11683
dne 11684
mp 11121 11679 11685
intro 11686
mp 11127 2057 2057
intro 11688
intro 11689
mp 11129 2057 11690
intro 11691
dne 11692
mp 11127 11687 11693
intro 11694
mp 11107 2057 2057
intro 11696
intro 11697
mp 11129 2057 11698
intro 11699
dne 11700
mp 11107 11695 11701
intro 11702
mp 11130 11703 2057
mp 11389 2057 11704
intro 11705
gen 11706
mp 11132 2057 11707
intro 11708
dne 11709
mp 2799 2057 11710
intro 11711
gen 11712
mp 11135 11388 11713
intro 11714
dne 11715
mp 2477 2057 11716
intro 11717
gen 11718
mp 7517 7534 11719
intro 11720
dne 11721
mp 37 2057 11722
intro 11723
gen 11724
mp 7479 7496 11725
intro 11726
dne 11727
intro 11728
intro 11729
gen 11730
gen 11731
intro 11732
intro 11733
gen 11734
mp 11039 11089 11735
mp 11020 11032 11736
intro 11737
intro 11738
intro 11739
intro 11740
intro 11741
gen 11742
gen 11743
gen 11744
gen 11745
gen 11746
gen 11747
gen 11748
gen 11749
mp 1009 11015 11750
intro 11751
imp 2083 750
+ 721 1
= 11754 364
imp 11755 89
imp 730 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 359 11761
imp 11762 89
imp 11753 11763
imp 11764 89
imp 2083 2022
+ 2468 5
= 11767 364
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 756 11772
imp 11773 89
imp 359 11774
imp 11775 89
imp 11766 11776
imp 11777 89
imp 11778 761
imp 11765 11779
imp 359 11780
imp 2203 751
+ 2491 1
= 11783 512
imp 11784 89
imp 2009 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 1924 11790
imp 11791 89
imp 11782 11792
imp 11793 89
imp 2203 2351
+ 3466 5
= 11796 512
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 730 11801
imp 11802 89
imp 1924 11803
imp 11804 89
imp 11795 11805
imp 11806 89
imp 11807 736
imp 11794 11808
imp 1924 11809
all 11810
= 757 519
imp 11812 89
imp 756 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 493 11818
imp 11819 89
imp 752 11820
imp 11821 89
= 1 512
imp 750 11823
= 771 519
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
imp 423 11829
imp 11830 89
imp 493 11831
imp 11832 89
imp 11824 11833
imp 11834 89
= 783 512
imp 11836 89
imp 423 11837
imp 11838 89
imp 11835 11839
imp 11822 11840
imp 493 11841
all 11842
all 11843
spec 793 112 2057
spec 11844 17 11845
spec 11811 5 11846
spec 11781 1 11847
mp 493 11848 2703
mp 768 11849 2057
mp 782 11850 2057
mp 786 11851 2443
intro 11852
dne 11853
mp 784 2057 11854
intro 11855
= 445 1
spec 3 1 2057
= 445 13
= 348 1
* 0 5
spec 49 5 2057
= 348 5696
refl 69
law 11864
subst 11863 17 0 2057 11865
subst 11860 11861 0 11862 11866
refl 783
law 11868
subst 11859 69 0 11867 11869
subst 11857 2 1 11858 11870
subst 11857 1 112 2714 11871
mp 784 2057 11872
intro 11873
mp 2461 11856 11874
intro 11875
dne 11876
intro 11877
intro 11878
gen 11879
gen 11880
gen 11881
gen 11882
mp 800 11752 11883
intro 11884
mp 493 2758 2057
= 445 127
imp 11887 89
imp 1028 11888
imp 11889 89
+ 2788 1
= 11891 512
imp 11892 89
imp 2009 11893
imp 11894 89
= 5 17
imp 11896 89
imp 2815 11897
imp 2502 2549
imp 2793 11899
spec 2821 1 2836
spec 11900 17 11901
mp 2783 11902 2057
mp 2479 11903 2057
mp 11896 2057 2057
intro 11905
intro 11906
mp 11898 11904 11907
intro 11908
dne 11909
subst 11895 5 17 11910 2057
intro 11911
mp 2479 11912 2603
mp 726 2057 11913
intro 11914
gen 11915
mp 2472 2057 11916
intro 11917
dne 11918
intro 11919
mp 2473 11920 2617
intro 11921
mp 1028 11922 2625
intro 11923
mp 359 2637 2057
mp 2476 11924 11925
intro 11926
mp 758 11927 2874
intro 11928
mp 756 11929 2882
intro 11930
mp 761 11931 2057
mp 11890 2057 11932
intro 11933
gen 11934
mp 763 11886 11935
intro 11936
dne 11937
intro 11938
intro 11939
intro 11940
gen 11941
gen 11942
gen 11943
gen 11944
mp 794 11885 11945
intro 11946
= 364 193
imp 11948 89
all 11949
spec 337 127 2057
= 216 283
imp 11952 89
all 11953
imp 11954 89
= 216 561
imp 11956 89
all 11957
imp 11958 89
imp 5290 229
imp 11959 11960
spec 2413 168 2414
spec 11961 127 11962
spec 2417 17 2418
mp 2696 11964 2698
mp 11955 11963 11965
intro 2601
intro 11967
mp 725 2057 11968
intro 11969
dne 11970
mp 720 11966 11971
mp 1924 11951 11972
imp 737 89
imp 2266 11974
imp 11975 89
= 562 6
imp 11977 89
all 11978
imp 11979 89
* 193 127
+ 11981 112
= 11982 512
imp 11983 89
imp 11980 11984
imp 11985 89
* 193 17
+ 11987 5
= 11988 512
imp 11989 89
imp 173 11990
imp 11991 89
= 113 364
imp 11993 89
all 11994
imp 11995 89
= 2240 112
imp 11997 89
all 11998
imp 11999 89
= 3016 5
imp 12001 89
all 12002
imp 12003 89
= 8 512
imp 12005 89
all 12006
imp 12007 89
imp 12008 2526
imp 12004 12009
spec 214 127 2057
spec 12010 17 12011
= 665 168
imp 12013 89
all 12014
imp 12015 89
* 6 112
+ 12017 17
= 12018 519
+ 58 127
= 12020 519
imp 12021 363
imp 12019 12022
imp 12016 12023
= 562 283
imp 12025 89
all 12026
imp 12027 89
* 168 5
+ 12029 112
= 12030 690
* 168 1
+ 12032 364
= 12033 690
imp 12034 204
imp 12031 12035
imp 12028 12036
all 12037
= 1983 561
imp 12039 89
all 12040
imp 12041 89
+ 3657 127
= 12043 888
= 587 888
imp 12045 204
imp 12044 12046
imp 12042 12047
all 12048
all 12049
= 569 865
= 572 865
imp 12052 204
imp 12051 12053
imp 567 12054
all 12055
all 12056
all 12057
= 569 872
= 572 872
imp 12060 204
imp 12059 12061
imp 567 12062
all 12063
all 12064
all 12065
all 12066
spec 581 512 2057
spec 12067 1 12068
spec 12058 5 12069
spec 12050 112 12070
spec 12038 17 12071
spec 12024 127 12072
mp 173 12073 2057
mp 11989 12074 2057
mp 11983 12075 2057
mp 12000 12012 12076
= 1983 168
imp 12078 89
all 12079
imp 12080 89
* 6 364
+ 12082 127
= 12083 519
+ 58 17
= 12085 519
imp 12086 12008
imp 12084 12087
imp 12081 12088
= 2509 283
imp 12090 89
all 12091
imp 12092 89
+ 12029 364
= 12094 690
+ 12032 112
= 12096 690
imp 12097 204
imp 12095 12098
imp 12093 12099
all 12100
= 6386 561
imp 12102 89
all 12103
imp 12104 89
+ 3657 512
= 12106 888
imp 12107 12046
imp 12105 12108
all 12109
all 12110
spec 12058 112 12069
spec 12111 5 12112
spec 12101 127 12113
spec 12089 17 12114
mp 11980 12115 2057
mp 11983 12116 2057
mp 11989 12117 2057
mp 11996 12077 12118
mp 2266 2057 12119
+ 11981 5
= 11982 12121
+ 1 127
= 12123 42
imp 12124 2266
= 2241 13
imp 12126 2814
all 12127
spec 46 112 2057
spec 12128 5 12129
spec 12125 11981 12130
= 12083 1
= 12018 12085
refl 127
law 12134
subst 2351 127 17 12119 12135
refl 11988
law 12137
subst 12133 17 127 12136 12138
= 1 12018
subst 12140 11988 512 2057 12138
subst 6427 11988 12121 12139 12141
subst 12132 512 12121 12142 2057
mp 12122 12131 12143
mp 737 12120 12144
intro 12145
intro 12146
mp 11989 2057 2057
intro 12148
intro 12149
mp 11991 2057 12150
intro 12151
dne 12152
mp 11989 12147 12153
intro 12154
mp 173 2057 2057
intro 12156
intro 12157
mp 11991 2057 12158
intro 12159
dne 12160
mp 173 12155 12161
intro 12162
+ 1327 17
= 12164 519
imp 12165 89
imp 5280 12166
imp 12167 89
subst 12168 364 193 2057 2057
mp 11992 12163 12169
intro 12170
mp 11983 2057 2057
intro 12172
intro 12173
mp 11985 2057 12174
intro 12175
dne 12176
mp 11983 12171 12177
intro 12178
mp 11980 2057 2057
intro 12180
intro 12181
mp 11985 2057 12182
intro 12183
dne 12184
mp 11980 12179 12185
intro 12186
= 1983 5
imp 12188 89
all 12189
imp 12190 89
+ 3389 127
= 12192 519
imp 12193 89
imp 12191 12194
imp 12195 89
subst 12196 364 193 2057 2057
mp 11986 12187 12197
mp 11976 2057 12198
intro 12199
gen 12200
mp 11950 11973 12201
intro 12202
dne 12203
intro 12204
intro 12205
gen 12206
gen 12207
gen 12208
gen 12209
gen 12210
gen 12211
mp 749 11947 12212
intro 12213
imp 363 268
imp 229 12215
all 12216
+ 364 17
+ 12218 1
= 12219 5
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12217 12224
imp 12225 89
imp 12226 89
imp 229 12227
imp 12228 89
imp 12229 89
all 12230
+ 512 112
+ 12232 1
= 12233 5
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
imp 271 12238
imp 12239 89
imp 12240 89
imp 229 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
spec 281 113 2057
spec 12246 5 12247
imp 1522 325
imp 1699 12249
all 12250
all 12251
imp 12252 89
imp 1768 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 699 650
imp 683 12262
all 12263
all 12264
imp 12265 89
all 12266
imp 7144 268
imp 229 12268
all 12269
imp 1522 650
imp 1699 12271
all 12272
all 12273
imp 12274 89
all 12275
imp 12276 89
imp 12004 12277
imp 12270 12278
imp 229 12279
imp 6180 650
imp 511 12281
all 12282
all 12283
imp 12284 89
all 12285
imp 12286 89
imp 8428 12287
imp 271 12288
imp 229 12289
all 12290
= 872 521
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
imp 518 12296
imp 12297 89
imp 12298 650
imp 511 12299
all 12300
all 12301
imp 12302 89
all 12303
imp 12304 89
imp 5276 12305
imp 271 12306
imp 229 12307
all 12308
all 12309
spec 663 127 2057
spec 12310 112 12311
spec 12291 17 12312
spec 12280 1 12313
mp 229 12314 2057
mp 12217 12315 2057
= 2240 12218
imp 12317 89
all 12318
imp 12319 89
= 3016 12232
imp 12321 89
all 12322
imp 12323 89
imp 12237 12004
imp 12324 12325
= 3103 17
imp 12327 89
all 12328
imp 12329 89
imp 108 8428
imp 12330 12331
all 12332
spec 125 127 2057
spec 12333 4462 12334
spec 12326 1 12335
= 4462 4462
spec 12318 5 2057
refl 4462
law 12339
mp 12337 12338 12340
intro 12341
mp 12320 12336 12342
mp 12223 12343 2057
mp 7086 12316 12344
= 1983 1868
imp 12346 89
all 12347
imp 12348 89
+ 1873 364
= 17 12350
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
imp 12349 12355
imp 12356 89
imp 6180 325
imp 925 12358
all 12359
all 12360
imp 12361 89
imp 12357 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
* 563 112
s 12371
= 562 12372
imp 12373 89
all 12374
imp 12375 89
* 1 12372
+ 12377 127
= 5 12378
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 12376 12383
imp 12384 89
= 127 1034
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
imp 1032 12390
imp 12391 89
= 112 1034
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
imp 1032 12397
imp 12398 89
imp 12392 12399
imp 1699 12400
all 12401
all 12402
imp 12403 89
imp 12385 12404
imp 12405 89
imp 12406 89
all 12407
imp 7144 416
imp 229 12409
all 12410
imp 12008 497
imp 229 12412
all 12413
* 1158 127
s 12415
= 169 12416
imp 12417 89
all 12418
imp 12419 89
* 1 12416
+ 12421 17
= 5 12422
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 12420 12427
imp 12428 89
= 364 521
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 518 12434
imp 12435 89
imp 12436 535
imp 925 12437
all 12438
all 12439
imp 12440 89
imp 12429 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
imp 264 12446
imp 12414 12447
imp 493 12448
imp 264 368
imp 229 12450
all 12451
= 5 5406
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 5405 12457
imp 12458 89
= 512 692
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 689 12464
imp 12465 89
= 112 692
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 689 12471
imp 12472 89
imp 12466 12473
imp 511 12474
all 12475
all 12476
imp 12477 89
imp 12459 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 363 12483
imp 12452 12484
imp 359 12485
all 12486
spec 551 1 2057
spec 550 5 12488
spec 12487 112 12489
spec 12449 17 12490
mp 225 12491 2057
mp 12411 12492 2057
= 12233 17
imp 12494 89
all 12495
imp 12496 89
= 113 12232
imp 12498 89
all 12499
imp 12500 89
+ 519 127
= 128 12502
imp 12503 89
all 12504
imp 12505 89
+ 12502 1
= 12507 5
imp 12508 89
all 12509
imp 12510 89
imp 12511 635
imp 12506 12512
spec 7089 12218 7090
spec 12513 5 12514
+ 17 364
= 12516 12218
spec 12499 364 2057
spec 4410 364 4411
mp 12517 12518 12519
intro 12520
mp 12501 12515 12521
mp 12497 12522 2057
mp 117 12493 12523
= 2509 2960
imp 12525 89
all 12526
imp 12527 89
+ 2965 512
= 17 12529
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
imp 12528 12534
imp 12535 89
imp 6203 325
imp 2938 12537
all 12538
all 12539
imp 12540 89
imp 12536 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
spec 12547 1 2057
imp 1522 12399
imp 1699 12551
all 12552
all 12553
imp 12554 89
imp 12385 12555
imp 12556 89
spec 12365 17 2057
mp 12385 2057 2057
= 364 6102
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 6100 12564
imp 12565 89
= 127 6102
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 6100 12571
imp 12572 89
imp 12566 12573
imp 2536 12574
= 364 692
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 689 12580
imp 12581 89
imp 12466 12582
imp 2938 12583
all 12584
spec 12585 5 2057
spec 12575 1 12586
mp 1699 12587 2057
s 8122
= 7 12589
imp 12590 89
all 12591
imp 12592 89
* 1 12589
+ 12594 5
= 865 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12593 12600
imp 12601 89
imp 12602 12566
imp 2536 12603
imp 6203 12466
imp 2938 12605
all 12606
spec 12607 5 2057
spec 12604 1 12608
mp 1699 12609 2057
mp 1522 12610 2057
mp 12392 12588 12611
intro 12612
intro 12613
gen 12614
gen 12615
mp 12554 12559 12616
intro 12617
mp 12557 12558 12618
intro 12619
mp 12367 12550 12620
intro 12621
intro 12622
mp 12403 2057 2057
intro 12624
intro 12625
mp 12405 2057 12626
intro 12627
dne 12628
mp 12403 12623 12629
intro 12630
intro 12559
intro 12632
mp 12405 2057 12633
intro 12634
dne 12635
mp 12385 12631 12636
intro 12637
mp 12406 12638 2057
mp 12549 2057 12639
intro 12640
gen 12641
mp 12408 12524 12642
intro 12643
dne 12644
mp 12370 2057 12645
intro 12646
gen 12647
mp 12267 12345 12648
intro 12649
dne 12650
intro 12651
mp 12223 2057 2057
intro 12653
intro 12654
mp 12225 2057 12655
intro 12656
dne 12657
mp 12223 12652 12658
intro 12659
mp 12217 2057 2057
intro 12661
intro 12662
mp 12225 2057 12663
intro 12664
dne 12665
mp 12217 12660 12666
intro 12667
mp 12226 2057 2057
intro 12669
intro 12670
mp 12228 2057 12671
intro 12672
dne 12673
mp 12226 12668 12674
intro 12675
mp 229 2057 2057
intro 12677
intro 12678
mp 12228 2057 12679
intro 12680
dne 12681
mp 229 12676 12682
intro 12683
mp 12229 12684 2057
mp 12261 2057 12685
intro 12686
gen 12687
mp 12231 12248 12688
intro 12689
dne 12690
gen 12691
gen 12692
gen 12693
gen 12694
mp 716 12214 12695
intro 12696
imp 699 12399
imp 1028 12698
all 12699
all 12700
imp 12701 89
all 12702
imp 12703 89
imp 264 12704
all 12705
spec 12705 5 2057
mp 10899 12707 10901
intro 12708
= 169 561
imp 12710 89
all 12711
imp 12712 89
imp 12713 12698
all 12714
all 12715
imp 12716 89
all 12717
imp 12718 89
imp 423 12719
imp 12705 12720
all 12721
imp 1472 651
all 12723
all 12724
imp 12725 89
all 12726
imp 12727 89
imp 7030 12728
ind 12705
= 0 318
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
imp 307 12735
imp 12736 89
imp 1041 12737
imp 1472 12738
all 12739
all 12740
spec 12726 0 2057
mp 12741 12742 7048
intro 12743
intro 12744
mp 12729 12730 12745
mp 264 2057 2057
= 169 563
imp 12748 89
all 12749
imp 12750 89
imp 1522 535
imp 12751 12752
all 12753
all 12754
imp 12755 89
all 12756
imp 12757 89
imp 6109 89
all 12759
imp 699 89
all 12761
imp 12762 89
= 888 318
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 307 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
all 12773
spec 335 364 2057
spec 12774 127 12775
spec 12763 5 12776
imp 6180 12473
imp 1582 12778
all 12779
all 12780
imp 12781 89
all 12782
imp 12783 89
= 5 10881
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 10880 12789
imp 12790 89
imp 12582 12473
imp 683 12792
all 12793
all 12794
imp 12795 89
imp 12791 12796
imp 12797 89
imp 12798 89
all 12799
= 59 512
imp 12801 89
all 12802
imp 12803 89
imp 7144 12804
imp 229 12805
all 12806
= 169 7167
imp 12808 89
all 12809
imp 12810 89
+ 7172 17
= 5 12812
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 12811 12817
imp 12818 89
= 512 1515
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 1513 12824
imp 12825 89
= 112 1515
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 1513 12831
imp 12832 89
imp 12826 12833
imp 1699 12834
all 12835
all 12836
imp 12837 89
imp 12819 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 7144 12843
imp 12807 12844
imp 1924 12845
= 59 519
imp 12847 89
all 12848
imp 12849 89
imp 264 12850
imp 229 12851
all 12852
= 5 6699
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 6698 12858
imp 12859 89
= 519 6173
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 6171 12865
imp 12866 89
= 112 6173
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
imp 6171 12872
imp 12873 89
imp 12867 12874
imp 511 12875
all 12876
all 12877
imp 12878 89
imp 12860 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12008 12884
imp 12853 12885
imp 1083 12886
all 12887
= 690 521
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 518 12893
imp 12894 89
imp 12895 535
imp 511 12896
all 12897
all 12898
imp 12899 89
imp 507 12900
imp 12901 89
imp 12902 89
all 12903
imp 12904 89
imp 264 12905
imp 500 12906
imp 493 12907
all 12908
all 12909
spec 551 5 2057
spec 12910 112 12911
spec 12888 17 12912
spec 12846 1 12913
mp 359 12914 2057
imp 8641 12804
imp 229 12916
spec 12917 1 2057
mp 229 12918 2057
= 128 512
imp 12920 89
all 12921
imp 12922 89
= 25 364
imp 12924 89
all 12925
imp 12926 89
imp 7086 108
imp 12927 12928
spec 124 112 10993
spec 12929 364 12930
mp 363 12931 2057
mp 12923 12932 2057
mp 12008 12919 12933
intro 12934
intro 12935
gen 12936
mp 371 12915 12937
= 3103 127
imp 12939 89
all 12940
imp 12941 89
imp 5276 108
imp 6320 12943
spec 124 512 10993
spec 12944 112 12945
= 7 832
imp 12947 89
all 12948
imp 12949 89
+ 837 5
= 690 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 12950 12956
imp 12957 89
= 8 690
imp 12959 89
all 12960
imp 12961 89
imp 12958 12962
= 8 888
imp 12964 89
all 12965
imp 12966 89
imp 1522 12967
all 12968
= 8 865
imp 12970 89
all 12971
imp 12972 89
imp 6687 12973
all 12974
all 12975
spec 556 512 2057
spec 12976 364 12977
spec 12969 17 12978
spec 12963 1 12979
mp 6109 12980 2057
mp 8641 12946 12981
mp 12942 12982 2057
mp 363 12938 12983
imp 6203 12833
imp 3310 12985
all 12986
all 12987
imp 12988 89
all 12989
imp 12990 89
spec 12989 1 2057
imp 2338 89
= 512 890
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 887 12998
imp 12999 89
= 127 890
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 887 13005
imp 13006 89
imp 13000 13007
imp 864 13008
= 364 6173
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 6171 13014
imp 13015 89
imp 12867 13016
imp 925 13017
all 13018
spec 13019 5 2057
spec 13009 1 13020
mp 683 13021 2057
imp 7321 13000
imp 864 13023
imp 6227 12867
imp 925 13025
all 13026
spec 13027 5 2057
spec 13024 1 13028
mp 683 13029 2057
mp 6180 13030 2057
mp 12582 13022 13031
intro 13032
= 25 512
imp 13034 89
all 13035
imp 13036 89
spec 6322 364 6323
spec 6329 364 6330
mp 1582 13039 2057
mp 13037 13038 13040
mp 12993 13041 2057
mp 683 13033 13042
mp 12473 2057 13043
intro 13044
* 6 690
s 13046
= 169 13047
imp 13048 89
all 13049
imp 13050 89
* 1 13047
+ 13052 17
= 127 13053
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
imp 13051 13058
imp 13059 89
subst 2004 5 364 2057 3410
= 7 1175
imp 13062 89
all 13063
imp 13064 89
+ 1180 5
= 865 13066
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13065 13071
imp 13072 89
= 127 8686
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 8684 13078
imp 13079 89
= 562 1175
imp 13081 89
all 13082
imp 13083 89
+ 1180 127
= 865 13085
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
imp 13084 13090
imp 13091 89
= 1983 8665
imp 13093 89
all 13094
imp 13095 89
+ 8670 364
= 872 13097
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 13096 13102
imp 13103 89
= 7 8665
imp 13105 89
all 13106
imp 13107 89
+ 8670 5
= 872 13109
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 13108 13114
imp 13115 89
imp 13116 2503
imp 13104 13117
= 7 8712
imp 13119 89
all 13120
imp 13121 89
+ 8717 5
= 944 13123
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 13122 13128
imp 13129 89
imp 13130 104
imp 8725 13131
all 13132
spec 7442 364 7463
spec 13133 112 13134
spec 13118 1 13135
mp 13092 13136 2057
mp 13073 13137 2057
subst 13080 112 1 13138 2057
intro 13139
* 6 865
s 13141
= 169 13142
imp 13143 89
all 13144
imp 13145 89
* 1 13142
+ 13147 17
= 872 13148
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
imp 13146 13153
imp 13154 89
refl 364
law 13156
subst 11823 364 5 13061 13157
subst 13155 5 364 13158 2057
mp 13073 13140 13159
subst 13060 364 5 13061 13160
mp 12473 2057 13161
intro 13162
mp 12993 13045 13163
intro 13164
dne 13165
intro 13166
intro 13167
gen 13168
gen 13169
mp 12781 12992 13170
intro 13171
intro 13172
mp 12795 2057 2057
intro 13174
intro 13175
mp 12797 2057 13176
intro 13177
dne 13178
mp 12795 13173 13179
intro 13180
mp 12791 2057 2057
intro 13182
intro 13183
mp 12797 2057 13184
intro 13185
dne 13186
mp 12791 13181 13187
intro 13188
mp 12798 13189 2057
mp 12991 2057 13190
intro 13191
gen 13192
mp 12800 12984 13193
intro 13194
dne 13195
mp 12784 2057 13196
intro 13197
gen 13198
mp 12760 12777 13199
intro 13200
dne 13201
mp 12758 2057 13202
intro 13203
gen 13204
mp 12703 12747 13205
intro 13206
dne 13207
intro 13208
mp 264 13209 10998
intro 13210
intro 13211
gen 13212
mp 12722 12746 13213
mp 12706 12709 13214
intro 13215
intro 13216
intro 13217
gen 13218
gen 13219
gen 13220
gen 13221
mp 664 12697 13222
intro 13223
+ 470 5
= 13225 364
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 616 13230
imp 13231 89
+ 470 17
= 13233 364
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 460 13238
imp 13239 89
= 665 847
imp 13241 89
all 13242
imp 13243 89
* 847 1
+ 13245 112
= 13246 512
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
imp 13244 13251
imp 13252 89
+ 13245 5
= 13254 512
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 851 13259
imp 13260 89
imp 13261 738
imp 13253 13262
* 7167 1
+ 13264 17
= 13265 519
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 12811 13270
imp 13271 89
+ 13264 5
= 13273 519
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 7171 13278
imp 13279 89
imp 13280 104
imp 13272 13281
all 13282
= 587 690
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
imp 586 13288
imp 13289 89
= 289 690
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 287 13295
imp 13296 89
imp 13297 104
imp 13290 13298
all 13299
all 13300
spec 606 127 2057
spec 13301 302 13302
spec 13283 5 13303
spec 13263 1 13304
imp 860 13261
* 514 1
+ 13307 5
= 13308 519
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 518 13313
imp 13314 89
imp 528 13315
all 13316
= 690 318
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 307 13322
imp 13323 89
= 309 690
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 307 13329
imp 13330 89
imp 13324 13331
all 13332
all 13333
spec 611 127 2057
spec 13334 112 13335
spec 13317 17 13336
spec 13306 5 13337
mp 469 13338 2057
mp 13240 13305 13339
spec 13306 1 13337
mp 624 13341 2057
mp 13232 13340 13342
intro 13343
intro 13344
gen 13345
gen 13346
gen 13347
gen 13348
gen 13349
mp 631 13224 13350
intro 13351
mp 307 2057 2057
intro 13353
intro 13354
mp 324 2057 13355
intro 13356
dne 13357
mp 307 2057 13358
mp 322 2057 2057
intro 13360
intro 13361
mp 324 2057 13362
intro 13363
dne 13364
spec 13235 1 2057
* 428 5
+ 13367 17
= 13368 1
subst 2351 127 318 2057 12135
= 13368 42
= 470 461
spec 66 303 2057
spec 13372 1 13373
refl 309
law 13375
subst 13371 308 317 13374 13376
subst 13369 318 127 13370 13377
mp 310 13366 13378
intro 13379
mp 13237 2057 13380
intro 13381
gen 13382
mp 321 13365 13383
intro 13384
dne 13385
mp 313 13359 13386
intro 13387
intro 13388
gen 13389
gen 13390
gen 13391
gen 13392
mp 612 13352 13393
intro 13394
imp 573 89
all 13396
+ 568 17
= 569 13398
= 12123 4409
imp 13400 2799
spec 12128 17 12129
spec 13401 568 13402
+ 5086 127
= 13404 1
* 563 1
+ 13406 112
+ 5086 112
= 13407 13408
imp 264 738
imp 121 13410
spec 214 5 2057
spec 13411 1 13412
= 665 563
imp 13414 89
all 13415
imp 13416 89
= 562 1158
imp 13418 89
all 13419
imp 13420 89
+ 1719 112
= 13422 512
+ 13406 127
= 13424 512
imp 13425 204
imp 13423 13426
imp 13421 13427
= 1983 2958
imp 13429 89
all 13430
imp 13431 89
+ 1867 127
= 13433 519
* 1158 1
+ 13435 364
= 13436 519
imp 13437 204
imp 13434 13438
imp 13432 13439
all 13440
= 2509 3044
imp 13442 89
all 13443
imp 13444 89
+ 2959 364
= 13446 690
* 2958 1
+ 13448 17
= 13449 690
imp 13450 204
imp 13447 13451
imp 13445 13452
all 13453
all 13454
= 562 3131
imp 13456 89
all 13457
imp 13458 89
+ 3045 112
= 13460 888
* 3044 1
+ 13462 17
= 13463 888
imp 13464 204
imp 13461 13465
imp 13459 13466
all 13467
all 13468
all 13469
all 12058
spec 581 364 2057
spec 13471 127 13472
spec 13470 17 13473
spec 13455 112 13474
spec 13441 1 13475
spec 13428 5 13476
mp 13417 13477 2057
mp 573 13478 2057
mp 570 13479 2057
mp 108 13413 13480
= 1983 1158
imp 13482 89
all 13483
imp 13484 89
= 13404 512
= 13407 512
imp 13487 264
imp 13486 13488
imp 13485 13489
= 2509 2958
imp 13491 89
all 13492
imp 13493 89
+ 1867 364
= 13495 519
+ 13435 127
= 13497 519
imp 13498 204
imp 13496 13499
imp 13494 13500
all 13501
= 6386 3044
imp 13503 89
all 13504
imp 13505 89
+ 2959 512
= 13507 690
imp 13508 13451
imp 13506 13509
all 13510
all 13511
spec 13470 112 13473
spec 13512 17 13513
spec 13502 5 13514
spec 13490 1 13515
mp 567 13516 2057
mp 570 13517 2057
mp 573 13518 2057
mp 204 13481 13519
subst 2004 5 1 13520 3410
subst 1066 1 5 13521 2716
refl 13398
law 13523
subst 13409 5 1 13522 13524
= 1 13422
refl 572
law 13527
subst 13526 572 364 2057 13528
subst 11390 572 13398 13525 13529
subst 13405 364 13398 13530 2057
mp 13399 13403 13531
mp 2477 2057 13532
intro 13533
gen 13534
mp 13397 2057 13535
intro 13536
dne 13537
mp 37 2057 13538
intro 13539
gen 13540
mp 590 2057 13541
intro 13542
dne 13543
intro 13544
mp 598 2057 2057
intro 13546
intro 13547
mp 600 2057 13548
intro 13549
dne 13550
mp 598 13545 13551
intro 13552
mp 287 2057 2057
intro 13554
intro 13555
mp 600 2057 13556
intro 13557
dne 13558
mp 287 13553 13559
intro 13560
mp 601 13561 2057
intro 13562
mp 591 2057 2057
intro 13564
intro 13565
mp 593 2057 13566
intro 13567
dne 13568
mp 591 13563 13569
intro 13570
mp 586 2057 2057
intro 13572
intro 13573
mp 593 2057 13574
intro 13575
dne 13576
mp 586 13571 13577
intro 13578
mp 594 13579 2057
intro 13580
intro 13581
gen 13582
gen 13583
gen 13584
gen 13585
mp 607 13395 13586
intro 13587
s 13404
+ 13589 1
= 13590 13404
imp 13591 89
all 13592
imp 13593 89
spec 181 569 2057
+ 13422 1
= 13596 13404
imp 13597 89
all 13598
imp 13599 89
= 13590 13422
imp 13601 89
all 13602
imp 13603 89
+ 5451 364
s 13605
+ 13606 1
+ 8340 127
= 13607 13608
imp 13609 89
all 13610
imp 13611 89
+ 13608 1
= 13613 5
imp 13614 89
all 13615
imp 13616 89
= 13607 5
imp 13618 89
all 13619
imp 13620 89
imp 13617 13621
imp 13612 13622
* 2958 127
+ 13624 512
s 13625
+ 13626 1
= 13627 17
imp 13628 89
all 13629
imp 13630 89
= 13627 5
imp 13632 89
all 13633
imp 13634 89
imp 108 13635
imp 13631 13636
all 13637
s 569
spec 125 13639 2057
spec 13638 572 13640
spec 13623 569 13641
+ 5086 563
+ 13643 1
= 13644 13422
imp 13645 89
all 13646
imp 13647 89
= 13590 13643
imp 13649 89
all 13650
imp 13651 89
+ 5451 1158
= 13607 13653
imp 13654 89
all 13655
imp 13656 89
+ 13653 1
= 13658 5
imp 13659 89
all 13660
imp 13661 89
imp 13662 13621
imp 13657 13663
+ 568 561
spec 13638 13665 13640
spec 13664 572 13666
+ 5086 561
+ 13668 1
= 13669 13643
imp 13670 89
all 13671
imp 13672 89
= 13590 13668
imp 13674 89
all 13675
imp 13676 89
+ 5451 563
= 13607 13678
imp 13679 89
all 13680
imp 13681 89
+ 13678 1
= 13683 5
imp 13684 89
all 13685
imp 13686 89
imp 13687 13621
imp 13682 13688
+ 568 283
spec 13638 13690 13640
spec 13689 13665 13691
= 13639 13690
= 13589 1
imp 13694 13621
spec 110 13639 2057
spec 13695 13690 13696
= 1 13668
addS 568 112
law 13699
refl 13690
law 13701
subst 13698 13690 13639 13700 13702
mp 13693 13697 13703
mp 13677 13692 13704
= 8328 5086
imp 13706 89
all 13707
imp 13708 89
+ 5451 1
= 13710 5451
imp 13711 89
all 13712
imp 13713 89
+ 5451 5
= 13683 13715
imp 13716 89
all 13717
imp 13718 89
imp 12191 13719
imp 13714 13720
+ 13624 1
= 13722 13624
imp 13723 89
all 13724
imp 13725 89
+ 13624 17
+ 13727 1
+ 13624 5
= 13728 13729
imp 13730 89
all 13731
imp 13732 89
imp 108 13733
imp 13726 13734
all 13735
+ 6500 1
= 13737 112
imp 13738 89
all 13739
imp 13740 89
+ 6500 17
+ 13742 1
= 13743 135
imp 13744 89
all 13745
imp 13746 89
imp 108 13747
imp 13741 13748
all 13749
all 13750
spec 144 568 2057
spec 13751 568 13752
spec 13736 283 13753
spec 13721 561 13754
spec 92 568 2057
mp 13709 13755 13756
mp 567 13757 2057
mp 13673 13705 13758
mp 13652 13667 13759
+ 1719 1
= 13761 13422
imp 13762 89
all 13763
imp 13764 89
= 13644 1719
imp 13766 89
all 13767
imp 13768 89
= 13658 8340
imp 13770 89
all 13771
imp 13772 89
= 8341 5
imp 13774 89
all 13775
imp 13776 89
imp 13777 13662
imp 13773 13778
+ 13624 2958
+ 13780 1
= 13781 17
imp 13782 89
all 13783
imp 13784 89
= 13781 5
imp 13786 89
all 13787
imp 13788 89
imp 108 13789
imp 13785 13790
all 13791
spec 125 13665 2057
spec 13792 571 13793
spec 13779 572 13794
* 563 168
+ 13796 1
= 13797 1719
imp 13798 89
all 13799
imp 13800 89
= 13644 13796
imp 13802 89
all 13803
imp 13804 89
* 1158 283
= 13658 13806
imp 13807 89
all 13808
imp 13809 89
+ 13806 1
= 13811 5
imp 13812 89
all 13813
imp 13814 89
imp 13815 13662
imp 13810 13816
* 561 6
spec 13792 13818 13793
spec 13817 571 13819
= 13665 13818
= 13643 1
imp 13822 13662
spec 110 13665 2057
spec 13823 13818 13824
= 1 13796
mulS 561 5
law 13827
refl 13818
law 13829
subst 13826 13818 13665 13828 13830
mp 13821 13825 13831
mp 13805 13820 13832
= 13811 1867
imp 13834 89
all 13835
imp 13836 89
imp 5280 13837
imp 5450 13838
= 6386 2958
imp 13840 89
all 13841
imp 13842 89
* 2958 17
+ 13844 1
= 13845 2959
imp 13846 89
all 13847
imp 13848 89
imp 108 13849
imp 13843 13850
all 13851
= 6399 112
imp 13853 89
all 13854
imp 13855 89
* 3044 17
+ 13857 1
= 13858 148
imp 13859 89
all 13860
imp 13861 89
imp 108 13862
imp 13856 13863
all 13864
all 13865
spec 157 561 2057
spec 13866 561 13867
spec 13852 6 13868
spec 13839 1 13869
mp 5446 13870 5484
mp 186 13871 2057
mp 13801 13833 13872
mp 13769 13795 13873
= 572 572
spec 13763 17 2057
mp 13875 13876 13528
intro 13877
mp 13765 13874 13878
mp 13648 13760 13879
mp 13604 13642 13880
= 572 569
= 13422 1
imp 13883 13617
spec 110 572 2057
spec 13884 569 13885
= 1 13404
refl 569
law 13888
subst 13887 569 364 2057 13889
subst 13883 364 569 13890 2057
mp 13882 13886 13891
mp 13600 13881 13892
mp 13594 13595 13893
intro 13894
imp 204 89
spec 559 1 2057
spec 558 5 13897
mp 13896 13898 2057
mp 186 13895 13899
intro 13900
dne 13901
intro 13902
intro 13903
intro 13904
gen 13905
gen 13906
gen 13907
gen 13908
gen 13909
gen 13910
mp 582 13588 13911
intro 13912
imp 1066 89
spec 210 1 2057
spec 209 5 13915
imp 272 264
spec 206 5 2057
spec 13917 1 13918
mp 200 13919 2057
mp 204 13916 13920
imp 738 121
spec 110 5 2057
spec 13922 1 13923
subst 1066 1 5 2057 2716
mp 104 13924 13925
mp 108 2057 13926
intro 13927
mp 13914 13921 13928
intro 13929
gen 13930
gen 13931
mp 560 13913 13932
intro 13933
+ 5 317
= 13935 127
spec 12925 317 2057
* 5 428
+ 17 13938
= 13939 1
= 25 42
spec 15 5 2057
spec 13941 317 13942
subst 13940 318 127 13370 13943
mp 13936 13937 13944
intro 13945
mp 12927 2057 13946
intro 13947
gen 13948
mp 321 13365 13949
intro 13950
dne 13951
intro 13952
gen 13953
gen 13954
gen 13955
gen 13956
mp 557 13934 13957
intro 13958
s 12082
* 13960 1
* 847 17
s 13962
= 13961 13963
imp 13964 89
all 13965
imp 13966 89
imp 756 13967
all 13968
imp 13969 89
all 13970
imp 204 368
imp 229 13972
all 13973
* 6 512
s 13975
* 13976 1
* 6096 17
s 13978
= 13977 13979
imp 13980 89
all 13981
imp 13982 89
imp 423 13983
all 13984
imp 13985 89
all 13986
imp 13987 89
imp 13974 13988
imp 359 13989
spec 442 17 2057
spec 13990 5 13991
mp 493 13992 2057
mp 500 13993 2057
+ 852 112
= 5 13995
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
imp 13244 14000
imp 14001 89
imp 699 12473
imp 683 14003
all 14004
all 14005
imp 14006 89
imp 14002 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
s 13367
* 427 364
+ 14014 17
* 14013 14015
+ 364 14016
= 14017 462
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 460 14022
imp 14023 89
* 7167 112
s 14025
* 7166 519
+ 14027 127
* 14026 14028
+ 519 14029
= 14030 521
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 518 14035
imp 14036 89
imp 528 14037
imp 511 14038
all 14039
all 14040
imp 14041 89
imp 14024 14042
imp 14043 89
s 308
* 302 127
+ 14046 5
* 14045 14047
+ 127 14048
spec 14010 14049 2057
= 25 427
imp 14051 89
all 14052
imp 14053 89
imp 121 6328
spec 175 5 2057
spec 14055 302 14056
= 128 427
imp 14058 89
all 14059
imp 14060 89
= 25 127
imp 14062 89
all 14063
imp 14064 89
imp 7086 121
imp 11996 14066
= 128 17
imp 14068 89
all 14069
imp 14070 89
imp 108 635
imp 14071 14072
all 14073
spec 125 5 2057
spec 14074 112 14075
spec 14067 302 14076
mp 14065 14077 2057
+ 6001 1
= 14079 427
imp 14080 89
all 14081
imp 14082 89
= 128 6001
imp 14084 89
all 14085
imp 14086 89
= 2240 816
imp 14088 89
all 14089
imp 14090 89
+ 816 1
= 14092 5
imp 14093 89
all 14094
imp 14095 89
imp 14096 7086
imp 14091 14097
= 3016 17
imp 14099 89
all 14100
imp 14101 89
imp 108 12004
imp 14102 14103
all 14104
spec 125 112 2057
spec 14105 1010 14106
spec 14098 302 14107
= 112 1010
imp 2503 7086
spec 110 112 2057
spec 14110 1010 14111
= 1 6001
spec 56 112 2057
refl 1010
law 14115
subst 14113 1010 112 14114 14116
mp 14109 14112 14117
mp 14087 14108 14118
= 14092 568
imp 14120 89
all 14121
imp 14122 89
imp 7086 14123
imp 11959 14124
= 216 563
imp 14126 89
all 14127
imp 14128 89
+ 5172 1
= 14130 1719
imp 14131 89
all 14132
imp 14133 89
imp 108 14134
imp 14129 14135
all 14136
= 14130 148
imp 14138 89
all 14139
imp 14140 89
imp 108 14141
imp 493 14142
all 14143
all 14144
spec 157 51 2057
spec 14145 168 14146
spec 14137 112 14147
spec 14125 112 14148
spec 220 17 2057
mp 11955 14149 14150
mp 7189 14151 7191
mp 14083 14119 14152
mp 14061 14078 14153
mp 14054 14057 14154
mp 460 2057 14155
* 1 14047
+ 14157 127
* 14158 303
+ 14159 5
= 14049 14160
spec 14019 14158 2057
s 470
* 14163 14015
+ 364 14164
* 1 14015
+ 14166 364
* 14167 428
+ 14168 17
= 14165 14169
s 13245
* 846 512
+ 14172 5
* 14171 14173
+ 512 14174
* 1 14173
+ 14176 512
* 14177 847
+ 14178 5
= 14175 14179
all 14180
s 13264
* 7166 17
+ 14183 5
* 14182 14184
+ 17 14185
* 1 14184
+ 14187 17
* 14188 7167
+ 14189 5
= 14186 14190
all 14191
all 14192
spec 455 302 2057
spec 14193 127 14194
spec 14181 5 14195
spec 14170 1 14196
mp 14161 14162 14197
intro 14198
mp 14021 14156 14199
intro 14200
mp 14024 2057 14201
= 13307 14029
imp 14203 89
all 14204
imp 14205 89
* 6662 1
= 14207 5
imp 14208 89
all 14209
imp 14210 89
+ 690 5
= 14212 6699
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 6698 14217
imp 14218 89
imp 14211 14219
imp 6706 14220
+ 14172 112
* 13963 14222
= 169 6708
imp 14224 89
all 14225
imp 14226 89
+ 6713 17
= 888 14228
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
imp 14227 14233
imp 14234 89
* 6708 1
= 14236 5
imp 14237 89
all 14238
imp 14239 89
+ 888 5
= 14241 14228
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 14227 14246
imp 14247 89
imp 14240 14248
imp 14235 14249
all 14250
= 169 12589
imp 14252 89
all 14253
imp 14254 89
+ 12594 17
= 865 14256
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
imp 14255 14261
imp 14262 89
* 12589 1
= 14264 5
imp 14265 89
all 14266
imp 14267 89
= 8223 14256
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 14255 14273
imp 14274 89
imp 14268 14275
imp 14263 14276
all 14277
all 14278
= 872 462
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 460 14284
imp 14285 89
= 8237 462
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
imp 460 14291
imp 14292 89
imp 474 14293
imp 14286 14294
all 14295
all 14296
all 14297
spec 488 512 2057
spec 14298 364 14299
spec 14279 5 14300
spec 14251 1 14301
spec 14221 14223 14302
mp 528 14303 2057
= 13307 14026
imp 14305 89
all 14306
imp 14307 89
* 1190 127
s 14309
= 14207 14310
imp 14311 89
all 14312
imp 14313 89
* 14310 5
= 14207 14315
imp 14316 89
all 14317
imp 14318 89
imp 14314 14319
= 14236 17
imp 14321 89
all 14322
imp 14323 89
= 14236 69
imp 14325 89
all 14326
imp 14327 89
imp 14324 14328
all 14329
spec 249 13960 2057
spec 14330 13963 14331
spec 14320 14222 14332
* 6 519
s 14334
* 14335 1
= 14336 14310
imp 14337 89
all 14338
imp 14339 89
imp 2009 14340
spec 14341 5 2057
mp 511 14342 2057
mp 14308 14333 14343
mp 14206 14304 14344
intro 14345
intro 14346
gen 14347
gen 14348
mp 14041 14202 14349
intro 14350
mp 14044 14050 14351
intro 14352
mp 14012 2057 14353
intro 14354
gen 14355
mp 13971 13994 14356
intro 14357
dne 14358
intro 14359
intro 14360
intro 14361
gen 14362
gen 14363
gen 14364
gen 14365
mp 552 13959 14366
intro 14367
mp 460 2057 2057
intro 14369
intro 14370
mp 468 2057 14371
intro 14372
dne 14373
mp 460 2057 14374
mp 466 2057 2057
intro 14376
intro 14377
mp 468 2057 14378
intro 14379
dne 14380
+ 512 17
= 14382 13995
imp 14383 89
all 14384
imp 14385 89
= 13245 17
imp 14387 89
all 14388
+ 519 112
+ 7172 127
= 14390 14391
imp 14392 89
all 14393
imp 14394 89
* 8 847
+ 14396 112
= 14382 14397
spec 14393 8 2057
* 18 7167
+ 14400 127
= 4409 14401
* 5 847
+ 14403 112
= 1 519
refl 512
law 14406
subst 14405 512 14404 2057 14407
* 17 7167
+ 14409 127
+ 14410 1
= 14411 14401
* 7167 5
= 1 14413
refl 13245
law 14415
subst 14414 13245 17 2057 14416
subst 769 17 13245 14417 2432
+ 14410 14413
= 14419 1
* 127 364
* 1 14421
* 5 14421
+ 1473 112
+ 14423 14424
+ 5 14425
+ 3389 14426
+ 14422 14427
+ 1 14428
= 1 14401
= 14401 1
+ 14423 1473
+ 5 14432
+ 3389 14433
+ 14422 14434
+ 1 14435
+ 14436 112
* 364 512
* 5 14438
* 17 14438
+ 14440 4963
+ 17 14441
+ 1625 14442
+ 14439 14443
+ 5 14444
+ 14445 127
= 14446 1
+ 14435 112
+ 1 14448
+ 14444 127
+ 5 14450
= 14451 8
= 14450 1
+ 14434 112
+ 14422 14454
+ 14443 127
+ 14439 14456
+ 14439 1
= 14457 14458
= 14456 1
+ 14433 112
+ 3389 14461
+ 14442 127
+ 1625 14463
+ 1625 1
= 14464 14465
= 14463 1
+ 14432 112
+ 5 14468
+ 14441 127
+ 17 14470
= 14471 25
+ 14441 1
+ 4963 1
+ 14440 14474
= 14473 14475
* 512 519
* 112 14477
+ 14478 5
+ 14479 1
+ 14478 8
= 14480 14481
all 14482
spec 23 14423 2057
spec 14483 1473 14484
spec 14476 112 14485
refl 14469
law 14487
subst 14472 14468 14425 14486 14488
+ 14442 1
+ 17 14473
= 14490 14491
+ 112 8
= 159 14493
all 14494
spec 23 5 2057
spec 14495 14432 14496
spec 14492 112 14497
subst 14467 14469 14426 14489 14498
refl 14462
law 14500
subst 14466 14461 14426 14499 14501
+ 14443 1
+ 1625 14490
= 14503 14504
+ 1401 5
+ 14506 1
+ 1401 8
= 14507 14508
all 14509
spec 23 3389 2057
spec 14510 14433 14511
spec 14505 112 14512
subst 14460 14462 14427 14502 14513
refl 14455
law 14515
subst 14459 14454 14427 14514 14516
+ 14444 1
+ 14439 14503
= 14518 14519
* 17 14477
+ 14521 5
+ 14522 1
+ 14521 8
= 14523 14524
all 14525
spec 23 14422 2057
spec 14526 14434 14527
spec 14520 112 14528
subst 14453 14455 14428 14517 14529
refl 14449
law 14531
subst 14452 14448 14428 14530 14532
+ 14445 1
+ 5 14518
= 14534 14535
spec 22 14435 10558
spec 14536 112 14537
subst 14447 14449 14429 14533 14538
= 14401 12123
= 14400 1
+ 14421 364
+ 51 14542
* 13 14543
+ 5 17
+ 14438 512
+ 51 14546
* 14545 14547
= 14548 1
+ 14422 3389
+ 1 14550
+ 14551 14433
+ 14439 1625
+ 5 14553
+ 14554 14442
= 14555 1
+ 14550 14433
+ 1 14557
+ 14553 14442
+ 5 14559
= 14560 8
+ 14553 1
+ 14439 14465
= 14562 14563
spec 14526 3389 14527
spec 14564 14433 14565
refl 14558
law 14567
subst 14561 14557 14435 14566 14568
+ 14554 1
+ 5 14562
= 14570 14571
spec 22 14550 10558
spec 14572 14433 14573
subst 14556 14558 14436 14569 14574
* 1 14543
* 5 14543
+ 14576 14577
* 5 14547
* 17 14547
+ 14579 14580
= 14581 1
+ 14551 14577
+ 14554 14580
= 14584 14570
= 14580 1
* 5 51
* 5 14542
+ 14587 14588
* 17 51
* 17 14546
+ 14590 14591
= 14592 1
+ 5 14588
+ 17 14591
= 14595 25
+ 14438 1
* 17 14597
+ 14440 70
= 14598 14599
* 112 8
+ 148 238
= 14601 14602
all 14603
spec 74 5 2057
spec 14604 14421 14605
spec 14600 364 14606
refl 14594
law 14608
subst 14596 14588 14432 14607 14609
+ 1 14591
= 14592 14611
refl 14589
law 14613
subst 14612 14587 5 4114 14614
subst 14593 14594 14433 14610 14615
* 17 216
+ 14590 70
= 14617 14618
spec 14604 51 14605
spec 14619 14542 14620
subst 14586 14589 14433 14616 14621
refl 14583
law 14623
subst 14585 14577 14433 14622 14624
+ 1 14580
= 14581 14626
= 14579 1
* 1 14542
+ 52 14629
* 5 14546
+ 14587 14631
= 14632 1
+ 1 14629
+ 5 14631
= 14635 8
* 5 14597
+ 14439 59
= 14637 14638
spec 74 1 2057
spec 73 14421 14640
spec 14639 364 14641
refl 14634
law 14643
subst 14636 14629 14550 14642 14644
+ 1 14631
= 14632 14646
spec 53 1 2057
refl 14630
law 14649
subst 14647 52 1 14648 14650
subst 14633 14634 14551 14645 14651
* 5 216
+ 14587 59
= 14653 14654
spec 73 51 14640
spec 14655 14542 14656
subst 14628 14630 14551 14652 14657
refl 14578
law 14659
subst 14627 14576 14551 14658 14660
subst 14582 14583 14552 14625 14661
* 14545 1
+ 59 70
= 14663 14664
spec 80 1 2057
spec 79 5 14666
spec 14665 14543 14667
subst 14549 14578 14552 14662 14668
subst 14549 14552 14436 14575 14669
* 13 847
* 14545 7167
= 14672 14663
= 7167 1
+ 14542 51
+ 14546 51
= 14676 1
+ 51 364
+ 14421 14678
+ 14438 216
+ 51 14597
= 14680 14681
+ 14477 8
+ 14477 1
+ 5 14684
= 14683 14685
all 14686
spec 34 14421 2057
spec 14687 51 14688
spec 14682 364 14689
+ 14421 4452
+ 512 51
+ 14438 14692
= 14693 14597
+ 1 512
= 3016 14695
spec 15 364 2057
spec 14696 51 14697
refl 14691
law 14699
subst 14694 4452 14678 14698 14700
+ 14546 1
+ 14438 3016
= 14702 14703
+ 14477 5
+ 14705 1
= 14706 14683
all 14707
spec 23 14421 2057
spec 14708 364 14709
spec 14704 51 14710
subst 14677 14691 14679 14701 14711
subst 14677 14679 14543 14690 14712
s 14542
= 1 14676
+ 14542 0
s 14716
+ 14546 0
s 14718
= 14719 193
add0 14542
law 14721
refl 14717
law 14723
subst 14720 14716 14542 14722 14724
addS 14542 0
law 14726
subst 14677 14717 14714 14725 14727
refl 14675
law 14729
subst 14715 14675 14714 14728 14730
= 7167 193
= 7166 1
* 4438 364
* 14678 512
= 14735 1
+ 364 14421
spec 14696 14421 14697
+ 816 14421
+ 9234 14438
+ 1 14438
= 14740 14741
spec 56 364 2057
refl 14739
law 14744
subst 14742 816 364 14743 14745
* 14678 1
+ 55 3466
= 14747 14748
spec 8286 127 8287
spec 14749 364 14750
subst 14736 14739 14737 14746 14751
subst 14736 14737 14542 14738 14752
= 7166 2246
= 563 1
= 1 4452
= 4452 1
+ 127 0
s 14758
= 4025 193
add0 127
law 14761
refl 14759
law 14763
subst 14760 14758 127 14762 14764
addS 127 0
law 14766
subst 14757 14759 561 14765 14767
refl 4450
law 14769
subst 14756 4450 561 14768 14770
subst 14755 4450 4438 4455 14771
refl 846
law 14773
subst 14754 561 4438 14772 14774
subst 14733 14734 14542 14753 14775
refl 847
law 14777
subst 14732 846 14542 14776 14778
subst 14674 14714 14675 14731 14779
subst 14674 14675 14543 14713 14780
refl 14671
law 14782
subst 14673 847 14543 14781 14783
= 14400 7172
spec 13941 1 13942
refl 14396
law 14787
subst 14785 8 13 14786 14788
subst 14541 14671 14544 14784 14789
subst 14541 14544 14436 14670 14790
refl 14397
law 14792
subst 14540 14396 14436 14791 14793
subst 14431 14437 14429 14539 14794
subst 14430 14397 14429 14795 14793
+ 14426 14551
+ 4963 127
+ 14440 14798
+ 17 14799
+ 14800 14554
= 14801 1
+ 3389 14425
+ 14422 14803
+ 1 14804
+ 5 14805
+ 1625 14799
+ 14439 14807
+ 5 14808
+ 17 14809
= 14810 1
+ 5 14804
+ 1 14812
+ 17 14808
+ 5 14814
= 14815 8
= 14814 1
+ 5 14803
+ 14422 14818
+ 17 14807
+ 14439 14820
= 14821 14458
+ 17 14465
+ 1625 25
= 14823 14824
+ 5 113
= 14493 14826
all 14827
spec 34 5 2057
spec 14828 3389 14829
spec 14825 14425 14830
refl 14819
law 14832
subst 14822 14818 14427 14831 14833
+ 17 14458
+ 14439 25
= 14835 14836
spec 14828 14422 14829
spec 14837 14803 14838
subst 14817 14819 14428 14834 14839
refl 14813
law 14841
subst 14816 14812 14428 14840 14842
spec 14828 1 14829
spec 32 14804 14844
subst 14811 14813 14429 14843 14845
+ 14425 14551
+ 5 14847
+ 14799 14554
+ 17 14849
= 14850 25
= 14849 1
+ 3389 14424
+ 14422 14853
+ 1 14854
+ 14423 14855
+ 1625 14798
+ 14439 14857
+ 5 14858
+ 14440 14859
= 14860 1
+ 14423 14854
+ 1 14862
+ 14440 14858
+ 5 14864
= 14865 8
= 14864 1
+ 14423 14853
+ 14422 14868
+ 14440 14857
+ 14439 14870
= 14871 14458
+ 14440 14465
+ 14440 1
+ 1625 14874
= 14873 14875
+ 14478 1
+ 5 14877
= 14481 14878
all 14879
spec 34 14423 2057
spec 14880 3389 14881
spec 14876 14424 14882
refl 14869
law 14884
subst 14872 14868 14803 14883 14885
+ 14440 14458
+ 14439 14874
= 14887 14888
spec 14880 14422 14881
spec 14889 14853 14890
subst 14867 14869 14804 14886 14891
refl 14863
law 14893
subst 14866 14862 14804 14892 14894
+ 14440 8
+ 5 14874
= 14896 14897
spec 14880 1 14881
spec 14898 14854 14899
subst 14861 14863 14805 14895 14900
+ 14424 14551
+ 14423 14902
+ 14798 14554
+ 14440 14904
= 14905 14874
= 14904 1
+ 3389 112
+ 14422 14908
+ 1 14909
+ 1473 14910
+ 1625 127
+ 14439 14912
+ 5 14913
+ 4963 14914
= 14915 1
+ 1473 14909
+ 1 14917
+ 4963 14913
+ 5 14919
= 14920 8
= 14919 1
+ 1473 14908
+ 14422 14923
+ 4963 14912
+ 14439 14925
= 14926 14458
+ 4963 14465
+ 1625 14474
= 14928 14929
+ 5726 8
+ 5726 1
+ 5 14932
= 14931 14933
all 14934
spec 34 1473 2057
spec 14935 3389 14936
spec 14930 112 14937
refl 14924
law 14939
subst 14927 14923 14853 14938 14940
+ 4963 14458
+ 14439 14474
= 14942 14943
spec 14935 14422 14936
spec 14944 14908 14945
subst 14922 14924 14854 14941 14946
refl 14918
law 14948
subst 14921 14917 14854 14947 14949
+ 4963 8
+ 5 14474
= 14951 14952
spec 14935 1 14936
spec 14953 14909 14954
subst 14916 14918 14855 14950 14955
+ 112 14551
+ 1473 14957
+ 127 14554
+ 4963 14959
= 14960 14474
= 14959 1
+ 112 14550
+ 1 14963
+ 127 14553
+ 5 14965
= 14966 8
= 14965 1
+ 112 3389
+ 14422 14969
+ 127 1625
+ 14439 14971
= 14972 14458
= 128 12123
spec 15 112 2057
spec 14974 3389 14975
refl 14970
law 14977
subst 14973 14969 14908 14976 14978
+ 127 14458
+ 14439 128
= 14980 14981
+ 364 8
+ 5 2240
= 14983 14984
all 14985
spec 34 112 2057
spec 14986 14422 14987
spec 14982 3389 14988
subst 14968 14970 14909 14979 14989
refl 14964
law 14991
subst 14967 14963 14909 14990 14992
spec 14986 1 14987
spec 4445 14550 14994
subst 14962 14964 14910 14993 14995
refl 14958
law 14997
subst 14961 14957 14910 14996 14998
+ 14798 1
+ 4963 128
= 15000 15001
+ 5726 5
+ 15003 1
= 15004 14931
all 15005
spec 23 1473 2057
spec 15006 112 15007
spec 15002 14551 15008
subst 14907 14958 14911 14999 15009
subst 14907 14911 14855 14956 15010
refl 14903
law 15012
subst 14906 14902 14855 15011 15013
+ 14799 1
+ 14440 15000
= 15015 15016
spec 14483 14424 14484
spec 15017 14551 15018
subst 14852 14903 14856 15014 15019
subst 14852 14856 14805 14901 15020
refl 14848
law 15022
subst 14851 14847 14805 15021 15023
+ 14800 1
+ 17 15015
= 15025 15026
spec 14495 14425 14496
spec 15027 14551 15028
subst 14802 14848 14806 15024 15029
subst 14802 14806 14429 14846 15030
+ 14426 13245
+ 14800 14413
= 15033 15025
= 14413 1
* 14543 1
* 14547 5
= 15037 1
* 14542 1
+ 55 15039
* 14546 5
+ 1042 15041
= 15042 1
+ 1 15039
+ 5 15041
= 15045 8
= 15041 1
* 14421 1
+ 15048 3466
* 14438 5
+ 15050 2520
= 15051 1
+ 14422 3466
+ 14439 2520
= 15054 14458
spec 2247 1 2248
refl 15053
law 15057
subst 15055 3466 3389 15056 15058
+ 1 2520
= 15051 15060
= 15050 1
* 127 3389
* 364 1625
= 15064 1
* 3352 364
* 1473 1
* 5 3466
= 15067 15068
spec 85 127 4316
spec 15069 364 15070
* 2468 364
* 2497 512
= 15073 2246
= 3466 3389
spec 66 127 2057
spec 15075 1 15076
refl 15072
law 15078
subst 15074 2468 3352 15077 15079
= 1 15073
* 2520 1
* 512 59
= 15082 15083
all 15084
spec 86 127 2057
spec 15085 1 15086
spec 4332 364 15087
subst 15081 15072 15063 15088 15079
subst 15065 15072 15066 15080 15089
subst 15065 15066 14422 15071 15090
* 127 3466
* 364 2520
= 15093 3466
refl 15092
law 15095
subst 15094 3466 3389 15056 15096
* 14438 1
* 364 1084
= 15098 15099
spec 15085 364 15086
spec 15100 1 15101
subst 15062 15092 15063 15097 15102
subst 15062 15063 14422 15091 15103
refl 15049
law 15105
subst 15061 15048 14422 15104 15106
subst 15052 15053 14550 15059 15107
* 14546 1
+ 15098 1084
= 15109 15110
* 14705 1
* 14477 1
+ 15113 59
= 15112 15114
all 15115
spec 80 14421 2057
spec 15116 364 15117
spec 15111 1 15118
subst 15047 15049 14550 15108 15119
refl 15044
law 15121
subst 15046 15039 14550 15120 15122
+ 1 15041
= 15042 15124
refl 15040
law 15126
subst 15125 55 1 10964 15127
subst 15043 15044 14551 15123 15128
* 14547 1
+ 55 15109
= 15130 15131
spec 8286 14542 8287
spec 15132 1 15133
subst 15038 15040 14551 15129 15134
= 14413 64
subst 15136 847 14543 14781 14416
subst 15035 15036 14551 15135 15137
refl 15032
law 15139
subst 15034 13245 14551 15138 15140
+ 1 14413
= 14419 15142
= 14410 1
= 14410 12123
= 14409 1
= 14409 70
refl 14403
law 15148
subst 15147 847 14543 14781 15149
subst 15146 14577 14433 14622 15150
refl 14404
law 15152
subst 15145 14403 14433 15151 15153
subst 15144 14461 14426 14499 15154
+ 14404 13245
refl 15156
law 15157
subst 15143 14404 14426 15155 15158
subst 14420 15032 14797 15141 15159
subst 14420 14797 14429 15031 15160
subst 14420 14429 14397 14796 15161
subst 14412 13245 17 14418 15162
subst 14402 14404 512 14408 15163
mp 14398 14399 15164
intro 15165
mp 14395 2057 15166
intro 15167
gen 15168
mp 14389 2057 15169
intro 15170
dne 15171
mp 14386 2057 15172
intro 15173
gen 15174
mp 465 14381 15175
intro 15176
dne 15177
mp 479 14375 15178
intro 15179
intro 15180
intro 15181
gen 15182
gen 15183
gen 15184
gen 15185
gen 15186
mp 489 14368 15187
intro 15188
* 666 722
+ 112 15190
= 15191 1
* 1 6922
* 17 112
* 1 15194
* 112 112
* 17 15196
* 1 15197
+ 17 15194
+ 5 15199
+ 15198 15200
+ 15195 15201
+ 15193 15202
+ 64 15203
* 5 722
+ 15205 112
* 15206 561
+ 15207 17
= 1 15208
= 15208 1
+ 15198 15199
+ 15195 15211
+ 15193 15212
+ 64 15213
+ 15214 5
* 5 17
* 5 5852
* 112 127
* 5 15218
* 127 127
* 112 15220
* 5 15221
+ 112 15218
+ 15222 15223
+ 15219 15224
+ 15217 15225
+ 15216 15226
+ 15227 17
= 15228 1
+ 15213 5
+ 64 15230
+ 15226 17
+ 15216 15232
+ 15216 1
= 15233 15234
= 15232 1
+ 15212 5
+ 15193 15237
+ 15225 17
+ 15217 15239
+ 15217 1
= 15240 15241
= 15239 1
+ 15211 5
+ 15195 15244
+ 15224 17
+ 15219 15246
+ 15219 1
= 15247 15248
= 15246 1
+ 15199 5
+ 15198 15251
+ 15223 17
+ 15222 15253
+ 15222 1
= 15254 15255
= 15253 1
+ 5 15194
+ 17 15258
+ 112 25
+ 17 113
= 15260 15261
spec 4446 5 4447
spec 15262 15194 15263
+ 15194 5
+ 17 15265
+ 15218 17
+ 112 15267
= 15268 113
+ 15218 1
+ 1 15218
= 15270 15271
spec 15 15194 2057
spec 15272 5 15273
refl 15266
law 15275
subst 15269 15265 15258 15274 15276
+ 15223 1
+ 112 15270
= 15278 15279
spec 4465 15194 4466
spec 15280 5 15281
subst 15257 15266 15259 15277 15282
subst 15257 15259 15200 15264 15283
refl 15252
law 15285
subst 15256 15251 15200 15284 15286
+ 15224 1
+ 15222 15278
= 15288 15289
* 364 364
* 127 15291
* 17 15292
+ 15293 5
+ 15294 1
+ 15293 8
= 15295 15296
all 15297
spec 23 15198 2057
spec 15298 15199 15299
spec 15290 5 15300
subst 15250 15252 15201 15287 15301
refl 15245
law 15303
subst 15249 15244 15201 15302 15304
+ 15225 1
+ 15219 15288
= 15306 15307
* 17 14421
+ 15309 5
+ 15310 1
+ 15309 8
= 15311 15312
all 15313
spec 23 15195 2057
spec 15314 15211 15315
spec 15308 5 15316
subst 15243 15245 15202 15305 15317
refl 15238
law 15319
subst 15242 15237 15202 15318 15320
+ 15226 1
+ 15217 15306
= 15322 15323
* 17 1586
+ 15325 5
+ 15326 1
+ 15325 8
= 15327 15328
all 15329
spec 23 15193 2057
spec 15330 15212 15331
spec 15324 5 15332
subst 15236 15238 15203 15321 15333
refl 15231
law 15335
subst 15235 15230 15203 15334 15336
+ 15227 1
+ 15216 15322
= 15338 15339
+ 15265 1
+ 15194 8
= 15341 15342
all 15343
spec 23 64 2057
spec 15344 15213 15345
spec 15340 5 15346
subst 15229 15231 15204 15337 15347
= 15208 42
= 15207 1
+ 15195 17
+ 64 15351
* 15352 4385
+ 15219 112
+ 15216 15354
* 15355 4438
= 15356 1
+ 64 15193
+ 15358 15212
+ 15216 15217
+ 15360 1
+ 15216 15241
= 15361 15362
spec 15344 15193 15345
spec 15363 15212 15364
* 64 4385
* 15351 4385
+ 15366 15367
* 15216 4438
* 15354 4438
+ 15369 15370
= 15371 1
+ 15358 15367
+ 15360 15370
= 15374 15361
= 15370 1
+ 15195 15198
+ 15377 15199
+ 15219 15222
+ 15379 1
+ 15219 15255
= 15380 15381
spec 15314 15198 15315
spec 15382 15199 15383
* 15195 4385
* 17 4385
+ 15385 15386
* 15219 4438
* 112 4438
+ 15388 15389
= 15390 1
+ 15377 15386
+ 15379 15389
= 15393 15380
= 15389 1
+ 14590 15194
* 112 51
+ 15397 15218
= 15398 15271
spec 53 17 2057
refl 15396
law 15401
subst 15399 14590 17 15400 15402
* 112 216
+ 15397 238
= 15404 15405
* 127 8
+ 731 2468
= 15407 15408
all 15409
spec 74 17 2057
spec 15410 51 15411
spec 15406 112 15412
subst 15395 15396 15199 15403 15413
refl 15392
law 15415
subst 15394 15386 15199 15414 15416
+ 1 15389
= 15390 15418
= 15388 1
* 15195 51
* 15195 112
+ 15421 15422
* 15219 51
* 15219 127
+ 15424 15425
= 15426 1
+ 15195 15422
+ 15219 15425
= 15429 15248
= 15425 1
* 15194 112
* 1 15432
* 15218 127
* 5 15434
= 15435 59
* 15218 1
* 112 2468
= 15437 15438
all 4329
spec 86 17 2057
spec 15440 112 15441
spec 15439 112 15442
refl 15433
law 15444
subst 15436 15432 15197 15443 15445
* 15219 1
* 5 15437
= 15447 15448
spec 85 15194 4316
spec 15449 112 15450
subst 15431 15433 15198 15446 15451
refl 15428
law 15453
subst 15430 15422 15198 15452 15454
+ 1 15425
= 15426 15456
spec 53 15195 2057
refl 15423
law 15459
subst 15457 15421 15195 15458 15460
subst 15427 15428 15377 15455 15461
* 15219 216
+ 15424 15447
= 15463 15464
* 15309 8
* 15309 5
* 15309 1
+ 15467 15468
= 15466 15469
all 15470
spec 74 15195 2057
spec 15471 51 15472
spec 15465 112 15473
subst 15420 15423 15377 15462 15474
refl 15387
law 15476
subst 15419 15385 15377 15475 15477
subst 15391 15392 15378 15417 15478
* 15354 1
+ 15447 238
= 15480 15481
* 15310 1
+ 15468 59
= 15483 15484
all 15485
spec 80 15195 2057
spec 15486 17 15487
spec 15482 4385 15488
subst 15376 15387 15378 15479 15489
subst 15376 15378 15212 15384 15490
refl 15373
law 15492
subst 15375 15367 15212 15491 15493
+ 1 15370
= 15371 15495
= 15369 1
* 64 51
* 64 112
+ 15498 15499
* 15216 51
* 15216 127
+ 15501 15502
= 15503 1
+ 64 15499
+ 15216 15502
= 15506 15234
* 15216 1
* 5 70
= 15508 15509
spec 85 5 4316
spec 15510 112 15511
refl 15505
law 15513
subst 15507 15499 15193 15512 15514
+ 1 15502
= 15503 15516
spec 53 64 2057
refl 15500
law 15519
subst 15517 15498 64 15518 15520
subst 15504 15505 15358 15515 15521
* 15216 216
+ 15501 15508
= 15523 15524
* 15194 8
* 15194 5
* 15194 1
+ 15527 15528
= 15526 15529
all 15530
spec 74 64 2057
spec 15531 51 15532
spec 15525 112 15533
subst 15497 15500 15358 15522 15534
refl 15368
law 15536
subst 15496 15366 15358 15535 15537
subst 15372 15373 15359 15494 15538
* 15355 1
+ 15508 15480
= 15540 15541
* 15265 1
+ 15528 59
= 15543 15544
all 15545
spec 80 64 2057
spec 15546 15351 15547
spec 15542 4385 15548
subst 15357 15368 15359 15539 15549
subst 15357 15359 15214 15365 15550
* 15352 283
* 15355 561
= 15553 15540
= 561 1
spec 14974 51 14975
= 1 4450
= 4450 1
= 14759 193
add0 112
law 15560
refl 4417
law 15562
subst 15559 4147 112 15561 15563
addS 112 0
law 15565
subst 15558 4417 283 15564 15566
refl 4413
law 15568
subst 15557 4413 283 15567 15569
subst 15555 4413 4385 15556 15570
refl 15552
law 15572
subst 15554 283 4385 15571 15573
* 1 561
= 15207 15575
= 15206 1
+ 64 15195
+ 15578 17
+ 15216 15219
+ 15580 1
+ 15216 15248
= 15581 15582
spec 15344 15195 15345
spec 15583 17 15584
= 15206 4409
= 15205 1
* 1 15258
* 5 25
+ 15216 59
= 15589 15590
spec 73 5 14640
spec 15591 15194 15592
= 15205 59
= 722 1
= 722 42
spec 4320 17 4321
refl 445
law 15598
subst 15596 348 15194 15597 15599
subst 15595 15265 15258 15274 15600
refl 448
law 15602
subst 15594 445 15258 15601 15603
subst 15587 15588 15578 15593 15604
refl 449
law 15606
subst 15586 448 15578 15605 15607
subst 15577 15579 15352 15585 15608
refl 450
law 15610
subst 15576 449 15352 15609 15611
subst 15350 15552 15353 15574 15612
subst 15350 15353 15214 15551 15613
refl 451
law 15615
subst 15349 450 15214 15614 15616
subst 15210 15215 15204 15348 15617
subst 15209 451 15204 15618 15616
+ 15198 15258
+ 15195 15620
+ 15193 15621
+ 64 15622
+ 17 15623
+ 17 15218
+ 15222 15625
+ 15219 15626
+ 15217 15627
+ 15216 15628
+ 112 15629
= 15630 1
+ 17 15622
+ 64 15632
+ 112 15628
+ 15216 15634
= 15635 15234
= 15634 1
+ 17 15621
+ 15193 15638
+ 112 15627
+ 15217 15640
= 15641 15241
= 15640 1
+ 17 15620
+ 15195 15644
+ 112 15626
+ 15219 15646
= 15647 15248
= 15646 1
+ 15198 15259
+ 112 15625
+ 15222 15651
= 15652 15255
refl 15650
law 15654
subst 15653 15259 15200 15264 15655
+ 112 15255
+ 15222 113
= 15657 15658
spec 4446 15198 4447
spec 15659 15258 15660
subst 15649 15650 15201 15656 15661
refl 15645
law 15663
subst 15648 15644 15201 15662 15664
+ 112 15248
+ 15219 113
= 15666 15667
spec 4446 15195 4447
spec 15668 15620 15669
subst 15643 15645 15202 15665 15670
refl 15639
law 15672
subst 15642 15638 15202 15671 15673
+ 112 15241
+ 15217 113
= 15675 15676
spec 4446 15193 4447
spec 15677 15621 15678
subst 15637 15639 15203 15674 15679
refl 15633
law 15681
subst 15636 15632 15203 15680 15682
+ 112 15234
+ 15216 113
= 15684 15685
spec 4446 64 4447
spec 15686 15622 15687
subst 15631 15633 15204 15683 15688
= 15191 113
= 15190 1
+ 1 1327
+ 51 15692
* 15693 15258
+ 5 4312
+ 51 15695
* 15696 15625
= 15697 1
+ 15193 15377
+ 64 15699
+ 15258 15700
+ 15217 15379
+ 15216 15702
+ 15625 15703
= 15704 1
+ 15198 15194
+ 15195 15706
+ 15193 15707
+ 64 15708
+ 5 15709
+ 15222 15218
+ 15219 15711
+ 15217 15712
+ 15216 15713
+ 17 15714
= 15715 1
+ 5 15708
+ 64 15717
+ 17 15713
+ 15216 15719
= 15720 15234
= 15719 1
+ 5 15707
+ 15193 15723
+ 17 15712
+ 15217 15725
= 15726 15241
= 15725 1
+ 5 15706
+ 15195 15729
+ 17 15711
+ 15219 15731
= 15732 15248
+ 17 15255
+ 15222 25
= 15734 15735
spec 14828 15198 14829
spec 15736 15194 15737
refl 15730
law 15739
subst 15733 15729 15620 15738 15740
+ 17 15248
+ 15219 25
= 15742 15743
spec 14828 15195 14829
spec 15744 15706 15745
subst 15728 15730 15621 15741 15746
refl 15724
law 15748
subst 15727 15723 15621 15747 15749
+ 17 15241
+ 15217 25
= 15751 15752
spec 14828 15193 14829
spec 15753 15707 15754
subst 15722 15724 15622 15750 15755
refl 15718
law 15757
subst 15721 15717 15622 15756 15758
+ 17 15234
+ 15216 25
= 15760 15761
spec 14828 64 14829
spec 15762 15708 15763
subst 15716 15718 15623 15759 15764
+ 15194 15700
+ 5 15766
+ 15218 15703
+ 17 15768
= 15769 25
= 15768 1
+ 15194 15699
+ 64 15772
+ 15218 15702
+ 15216 15774
= 15775 15234
= 15774 1
+ 15194 15377
+ 15193 15778
+ 15218 15379
+ 15217 15780
= 15781 15241
= 15780 1
+ 15194 15198
+ 15195 15784
+ 15218 15222
+ 15219 15786
= 15787 15248
spec 15272 15198 15273
refl 15785
law 15790
subst 15788 15784 15706 15789 15791
+ 15218 15248
+ 15219 15270
= 15793 15794
+ 14421 8
+ 14421 1
+ 5 15797
= 15796 15798
all 15799
spec 34 15194 2057
spec 15800 15195 15801
spec 15795 15198 15802
subst 15783 15785 15707 15792 15803
refl 15779
law 15805
subst 15782 15778 15707 15804 15806
+ 15218 15241
+ 15217 15270
= 15808 15809
spec 15800 15193 15801
spec 15810 15377 15811
subst 15777 15779 15708 15807 15812
refl 15773
law 15814
subst 15776 15772 15708 15813 15815
+ 15218 15234
+ 15216 15270
= 15817 15818
spec 15800 64 15801
spec 15819 15699 15820
subst 15771 15773 15709 15816 15821
refl 15767
law 15823
subst 15770 15766 15709 15822 15824
+ 15625 1
+ 17 15270
= 15826 15827
spec 14495 15194 14496
spec 15828 15700 15829
subst 15705 15767 15710 15825 15830
subst 15705 15710 15623 15765 15831
* 51 15258
* 15692 15258
+ 15833 15834
* 51 15625
* 15695 15625
+ 15836 15837
= 15838 1
+ 15258 15834
+ 15625 15837
= 15841 15826
= 15837 1
+ 15193 15198
+ 15578 15844
+ 15217 15222
+ 15580 15846
= 15847 1
+ 15195 15844
+ 64 15849
+ 15219 15846
+ 15216 15851
= 15852 15234
+ 15219 15241
+ 15217 15248
= 15854 15855
+ 15309 1
+ 5 15857
= 15312 15858
all 15859
spec 34 15195 2057
spec 15860 15193 15861
spec 15856 15198 15862
refl 15850
law 15864
subst 15853 15849 15699 15863 15865
spec 15583 15844 15584
subst 15848 15850 15700 15866 15867
* 1327 15258
+ 15588 15869
* 5 15625
* 4312 15625
+ 15871 15872
= 15873 1
+ 15578 15869
+ 15580 15872
= 15876 15581
= 15872 1
* 1327 5
* 1327 15194
+ 15879 15880
* 4312 17
* 4312 15218
+ 15882 15883
= 15884 1
+ 15193 15880
+ 15217 15883
= 15887 15241
= 15883 1
* 112 15194
* 1 15890
* 127 15218
* 5 15892
= 15893 59
= 15892 1
* 348 112
* 721 127
= 15897 3352
refl 15896
law 15899
subst 15898 348 15194 15597 15900
= 1 15897
* 721 1
* 127 238
= 15903 15904
spec 4333 17 4334
spec 15905 112 15906
subst 15902 15896 15890 15907 15900
subst 15895 15896 15432 15901 15908
subst 15895 15432 15197 15443 15909
refl 15891
law 15911
subst 15894 15890 15197 15910 15912
spec 4315 15194 4317
subst 15889 15891 15198 15913 15914
refl 15886
law 15916
subst 15888 15880 15198 15915 15917
+ 1 15883
= 15884 15919
= 15882 1
* 1 148
* 5 146
= 15923 59
spec 4320 5 4321
refl 15922
law 15926
subst 15924 148 6922 15925 15927
spec 4315 5 4317
subst 15921 15922 15193 15928 15929
refl 15881
law 15931
subst 15920 15879 15193 15930 15932
subst 15885 15886 15844 15918 15933
* 4312 25
+ 15882 4313
= 15935 15936
* 17 364
* 15938 8
* 15938 5
* 15938 1
+ 15940 15941
= 15939 15942
all 15943
spec 74 1327 2057
spec 15944 5 15945
spec 15937 15194 15946
subst 15878 15881 15844 15934 15947
refl 15875
law 15949
subst 15877 15869 15844 15948 15950
+ 1 15872
= 15873 15952
refl 15870
law 15954
subst 15953 15588 15578 15593 15955
subst 15874 15875 15845 15951 15956
* 15695 1
+ 59 4313
= 15958 15959
spec 79 1327 14666
spec 15960 15258 15961
subst 15843 15870 15845 15957 15962
subst 15843 15845 15700 15868 15963
refl 15840
law 15965
subst 15842 15834 15700 15964 15966
+ 1 15837
= 15838 15968
= 15836 1
* 51 15194
+ 1042 15971
* 51 15218
+ 5172 15973
= 15974 1
+ 5 15971
+ 17 15973
= 15977 25
spec 56 15194 2057
refl 15976
law 15980
subst 15978 15971 15194 15979 15981
+ 1 15973
= 15974 15983
spec 56 5 2057
refl 15972
law 15986
subst 15984 1042 5 15985 15987
subst 15975 15976 15258 15982 15988
* 51 25
+ 5172 55
= 15990 15991
* 51 8
+ 1042 55
= 15993 15994
all 15995
spec 74 51 2057
spec 15996 5 15997
spec 15992 15194 15998
subst 15970 15972 15258 15989 15999
refl 15835
law 16001
subst 15969 15833 15258 16000 16002
subst 15839 15840 15701 15967 16003
* 15696 1
+ 55 15958
= 16005 16006
spec 8286 15692 8287
spec 16007 15258 16008
subst 15698 15835 15701 16004 16009
subst 15698 15701 15623 15832 16010
* 15693 445
* 15696 722
= 16013 16005
refl 16012
law 16015
subst 16014 445 15258 15601 16016
* 1 722
= 15190 16018
= 666 1
+ 15692 51
+ 15695 51
= 16022 1
+ 51 1327
+ 1 16024
+ 5 216
+ 51 8
= 16026 16027
spec 34 1 2057
spec 33 51 16029
spec 16028 1327 16030
+ 1327 51
+ 1 16032
+ 4312 51
+ 5 16034
= 16035 8
+ 4312 1
+ 1 4312
= 16037 16038
spec 15 1327 2057
spec 16039 51 16040
refl 16033
law 16042
subst 16036 16032 16024 16041 16043
+ 15695 1
+ 5 16037
= 16045 16046
spec 22 1327 10558
spec 16047 51 16048
subst 16023 16033 16025 16044 16049
subst 16023 16025 15693 16031 16050
s 15692
= 1 16022
+ 15692 0
s 16054
+ 15695 0
s 16056
= 16057 193
add0 15692
law 16059
refl 16055
law 16061
subst 16058 16054 15692 16060 16062
addS 15692 0
law 16064
subst 16023 16055 16052 16063 16065
refl 16021
law 16067
subst 16053 16021 16052 16066 16068
= 666 193
= 568 1
* 4438 5
= 16072 1
+ 1042 731
= 16074 1
+ 1 238
+ 5 731
= 16077 8
refl 16076
law 16079
subst 16078 238 1327 4322 16080
+ 1 731
= 16074 16082
refl 8280
law 16084
subst 16083 55 1 10964 16085
subst 16075 16076 15692 16081 16086
* 4438 1
+ 55 2468
= 16088 16089
spec 8286 112 8287
spec 16090 1 16091
subst 16073 8280 15692 16087 16092
= 568 64
refl 288
law 16095
subst 16094 283 4385 15571 16096
subst 16071 8279 15692 16093 16097
refl 444
law 16099
subst 16070 288 15692 16098 16100
subst 16020 16052 16021 16069 16101
subst 16020 16021 15693 16051 16102
refl 446
law 16104
subst 16019 444 15693 16103 16105
subst 15691 16012 15694 16017 16106
subst 15691 15694 15623 16011 16107
refl 447
law 16109
subst 15690 446 15623 16108 16110
subst 15192 15624 15204 15689 16111
subst 15192 15204 451 15619 16112
gen 16113
gen 16114
gen 16115
gen 16116
mp 456 15189 16117
intro 16118
imp 423 13967
all 16120
imp 16121 89
all 16122
imp 16123 89
imp 204 16124
all 16125
spec 16125 1 2057
spec 92 1 2057
mp 92 16127 16128
intro 16129
imp 287 13967
all 16131
imp 16132 89
all 16133
imp 16134 89
imp 379 16135
imp 16125 16136
all 16137
= 7 0
imp 16139 89
all 16140
imp 16141 89
imp 16142 434
all 16143
imp 16144 89
all 16145
imp 16146 89
imp 97 16147
ind 16125
s 12017
* 16150 1
* 303 0
s 16152
= 16151 16153
imp 16154 89
all 16155
imp 16156 89
imp 16142 16157
all 16158
spec 16145 0 2057
spec 181 1 2057
imp 97 186
imp 1472 16162
imp 108 5280
imp 7500 16164
all 16165
spec 125 193 2057
spec 16166 0 16167
spec 16163 1 16168
mp 16142 16169 2057
mp 97 16170 2420
mp 180 16161 16171
intro 16172
dne 16173
intro 16174
gen 16175
mp 16159 16160 16176
intro 16177
intro 16178
mp 16148 16149 16179
spec 10992 5 10994
mp 102 16181 10996
mp 379 16182 2057
mp 204 2057 16183
= 7 561
imp 16185 89
all 16186
imp 16187 89
* 7167 17
s 16189
= 13977 16190
imp 16191 89
all 16192
imp 16193 89
imp 16188 16194
all 16195
imp 16196 89
all 16197
imp 16198 89
* 384 5
= 16200 14171
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
all 16205
= 113 112
imp 16207 89
all 16208
imp 16209 89
* 514 5
= 16211 14182
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 756 16218
imp 7189 16219
imp 12807 16220
imp 1924 16221
imp 12008 12850
imp 229 16223
all 16224
* 685 5
s 14207
= 16226 16227
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
imp 379 16234
imp 12927 16235
imp 16225 16236
imp 1083 16237
all 16238
= 59 690
imp 16240 89
all 16241
imp 16242 89
imp 363 16243
imp 229 16244
all 16245
* 1509 5
* 883 1
s 16248
= 16247 16249
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 379 16256
imp 375 16257
imp 16246 16258
imp 2103 16259
all 16260
all 16261
spec 400 112 2057
spec 16262 17 16263
spec 16239 17 16264
spec 16222 5 16265
mp 359 16266 2057
mp 371 16267 2057
spec 92 17 2057
mp 16210 16268 16269
mp 1530 16270 2057
= 7 563
imp 16272 89
all 16273
imp 16274 89
* 1190 17
s 16276
= 14336 16277
imp 16278 89
all 16279
imp 16280 89
imp 16275 16281
all 16282
imp 16283 89
all 16284
imp 16285 89
= 7 1158
imp 16287 89
all 16288
imp 16289 89
* 13047 1
* 8680 17
s 16292
= 16291 16293
imp 16294 89
all 16295
imp 16296 89
imp 16290 16297
all 16298
imp 16299 89
all 16300
imp 16301 89
* 127 16277
+ 16303 17
* 1190 16304
s 16305
= 14336 16306
imp 16307 89
all 16308
imp 16309 89
imp 16275 16310
all 16311
* 17 14171
+ 16313 1
spec 16300 16314 2057
* 1509 1
= 16316 5
imp 16317 89
all 16318
imp 16319 89
s 14413
* 14026 16321
* 112 16321
+ 16323 5
* 7167 16324
s 16325
= 1 16306
* 1190 1
s 16328
* 127 16329
+ 16330 1
* 1190 16331
s 16332
* 14310 16329
= 16333 16334
* 8680 1
s 16336
* 5 16337
+ 16338 1
* 8680 16339
s 16340
* 8680 5
s 16342
* 16343 16337
= 16341 16344
all 16345
spec 411 7167 2057
spec 16346 112 16347
spec 16335 5 16348
refl 16326
law 16350
subst 16327 16326 16322 16349 16351
* 14310 16277
= 14336 16353
imp 16354 89
all 16355
imp 16356 89
* 8680 364
s 16358
= 16316 16359
imp 16360 89
all 16361
imp 16362 89
* 16359 5
= 16316 16364
imp 16365 89
all 16366
imp 16367 89
imp 16363 16368
= 14264 17
imp 16370 89
all 16371
imp 16372 89
= 14264 69
imp 16374 89
all 16375
imp 16376 89
imp 16373 16377
all 16378
* 193 512
s 16380
spec 249 16381 2057
spec 16379 14026 16382
spec 16369 16321 16383
= 16291 16359
imp 16385 89
all 16386
imp 16387 89
imp 2009 16388
spec 16389 1 2057
spec 209 127 13915
spec 252 1 2057
spec 251 127 16392
mp 16275 16393 2057
mp 7144 16391 16394
mp 2023 16395 2057
mp 730 16390 16396
mp 14340 16384 16397
mp 16357 2057 16398
intro 16399
* 8680 112
s 16401
* 16359 16402
= 16291 16403
imp 16404 89
all 16405
imp 16406 89
subst 1066 1 127 2057 2716
* 1158 690
s 16409
* 16410 1
= 16411 5
imp 16412 89
all 16413
imp 16414 89
* 16321 14026
= 1 16353
* 14310 1
* 1 14310
= 16418 16419
spec 66 14026 2057
spec 16420 16321 16421
refl 16322
law 16423
subst 16417 16322 16416 16422 16424
* 6752 1
= 16426 16277
imp 16427 89
all 16428
imp 16429 89
= 16411 16402
imp 16431 89
all 16432
imp 16433 89
* 16402 5
= 16411 16435
imp 16436 89
all 16437
imp 16438 89
imp 16434 16439
* 2958 888
s 16441
* 16442 1
= 16443 17
imp 16444 89
all 16445
imp 16446 89
= 16443 69
imp 16448 89
all 16449
imp 16450 89
imp 16447 16451
all 16452
spec 249 6723 2057
spec 16453 16321 16454
spec 16440 14026 16455
* 6723 17
= 16457 16321
spec 16428 17 2057
mp 16458 16459 2057
intro 16460
mp 16430 16456 16461
subst 16415 16416 16322 16425 16462
subst 16407 127 1 16408 16463
mp 16357 2057 16464
intro 16465
mp 2023 16400 16466
intro 16467
dne 16468
subst 16320 16322 16326 16352 16469
intro 16470
gen 16471
mp 16312 16315 16472
intro 16473
mp 16302 2057 16474
intro 16475
gen 16476
mp 16203 2057 16477
intro 16478
dne 16479
mp 16286 2057 16480
intro 16481
gen 16482
mp 16206 16271 16483
intro 16484
dne 16485
mp 16199 2057 16486
intro 16487
gen 16488
mp 16123 16184 16489
intro 16490
dne 16491
intro 16492
intro 16493
gen 16494
mp 16138 16180 16495
mp 16126 16130 16496
intro 16497
intro 16498
gen 16499
gen 16500
mp 443 16119 16501
intro 16502
s 148
* 17 16504
+ 16505 5
* 112 16506
s 16507
= 16508 1
* 17 17
* 5 16510
* 1 16511
+ 5696 15216
+ 16512 16513
+ 51 16514
s 348
* 16516 16504
= 1 16517
= 16517 1
+ 51 15216
+ 51 5696
* 16520 16521
+ 51 15194
+ 51 6922
* 16523 16524
= 16525 1
+ 16512 15216
+ 16521 16527
* 5 15197
+ 16529 15194
+ 16524 16530
= 16531 1
+ 5696 16527
+ 51 16533
+ 6922 16530
+ 51 16535
= 16536 216
+ 16529 1
+ 6922 16538
+ 6922 1
+ 16529 16540
= 16539 16541
+ 5852 8
+ 5852 1
+ 5 16544
= 16543 16545
all 16546
spec 34 5696 2057
spec 16547 16512 16548
spec 16542 15216 16549
refl 16534
law 16551
subst 16537 16533 16514 16550 16552
+ 16524 1
+ 51 16540
= 16554 16555
+ 8282 1
= 16557 16027
all 16558
spec 23 51 2057
spec 16559 5696 16560
spec 16556 16527 16561
subst 16532 16534 16515 16553 16562
* 51 16521
* 15216 16521
+ 16564 16565
* 51 16524
* 15194 16524
+ 16567 16568
= 16569 1
+ 16521 16565
+ 16524 16568
= 16572 16554
= 16568 1
+ 15216 16512
+ 15194 1
+ 1 15194
= 16576 16577
spec 15 15216 2057
spec 16578 16512 16579
* 15216 5696
+ 15501 16581
* 15194 51
* 15194 6922
+ 16583 16584
= 16585 1
+ 15216 16581
+ 15194 16584
= 16588 16576
= 16584 1
* 1 16510
* 5 16591
* 5 15196
* 17 16593
= 16594 1
* 64 16510
spec 15510 16510 15511
* 59 16510
* 69 15196
* 1 15196
= 16599 16600
= 70 5696
spec 66 5 2057
spec 16602 1 16603
refl 16598
law 16605
subst 16601 59 64 16604 16606
= 1 16599
spec 10583 1 10584
spec 84 16510 16609
subst 16608 16598 16592 16610 16606
subst 16595 16598 16596 16607 16611
subst 16595 16596 16512 16597 16612
* 17 5696
* 5 16614
* 112 6922
* 17 16616
= 16617 70
= 16616 1
* 5696 17
* 6922 1
* 5 238
= 16621 16622
spec 85 17 4316
spec 16623 17 16624
* 70 17
* 148 112
= 16627 1327
= 238 1327
spec 66 17 2057
spec 16629 1 16630
refl 16626
law 16632
subst 16628 70 5696 16631 16633
= 1 16627
spec 15440 1 15441
spec 10582 17 16636
subst 16635 16626 16614 16637 16633
subst 16619 16626 16620 16634 16638
subst 16619 16620 16591 16625 16639
refl 16615
law 16641
subst 16618 16614 16591 16640 16642
* 17 238
= 15528 16644
spec 10583 17 10584
spec 16645 5696 16646
subst 16590 16615 16592 16643 16647
subst 16590 16592 16512 16613 16648
refl 16587
law 16650
subst 16589 16581 16512 16649 16651
+ 1 16584
= 16585 16653
spec 53 15216 2057
refl 16582
law 16656
subst 16654 15501 15216 16655 16657
subst 16586 16587 16575 16652 16658
* 15194 216
+ 16583 15528
= 16660 16661
* 15218 8
* 15218 5
+ 16664 15437
= 16663 16665
all 16666
spec 74 15216 2057
spec 16667 51 16668
spec 16662 5696 16669
subst 16574 16582 16575 16659 16670
subst 16574 16575 16527 16580 16671
refl 16571
law 16673
subst 16573 16565 16527 16672 16674
+ 1 16568
= 16569 16676
= 16567 1
* 51 5696
+ 6892 16679
* 51 6922
+ 6892 16681
= 16682 1
+ 51 16679
+ 51 16681
= 16685 216
spec 56 5696 2057
refl 16684
law 16688
subst 16686 16679 5696 16687 16689
+ 1 16681
= 16682 16691
refl 16680
law 16693
subst 16692 6892 51 6975 16694
subst 16683 16684 16521 16690 16695
* 51 216
+ 6892 55
= 16697 16698
spec 15996 51 15997
spec 16699 5696 16700
subst 16678 16680 16521 16696 16701
refl 16566
law 16703
subst 16677 16564 16521 16702 16704
subst 16570 16571 16528 16675 16705
* 16523 1
+ 55 15528
= 16707 16708
spec 8286 15216 8287
spec 16709 16521 16710
subst 16526 16566 16528 16706 16711
subst 16526 16528 16515 16563 16712
* 16520 402
* 16523 16504
= 16715 16707
= 16504 1
+ 5696 51
+ 1 6922
= 16540 16719
spec 15 5696 2057
spec 16720 51 16721
s 5696
+ 6922 51
= 1 16724
= 16724 1
+ 5696 0
s 16727
+ 6922 0
s 16729
= 16730 193
add0 5696
law 16732
refl 16728
law 16734
subst 16731 16727 5696 16733 16735
addS 5696 0
law 16737
subst 16726 16728 16723 16736 16738
refl 16718
law 16740
subst 16725 16718 16723 16739 16741
= 16504 193
refl 402
law 16744
subst 16743 70 5696 16631 16745
subst 16717 16723 16718 16742 16746
subst 16717 16718 16521 16722 16747
refl 16714
law 16749
subst 16716 402 16521 16748 16750
* 1 16504
= 16517 16752
= 16516 1
+ 15216 51
spec 16578 51 16579
s 15216
+ 15194 51
= 1 16758
= 16758 1
+ 15216 0
s 16761
+ 15194 0
s 16763
= 16764 193
add0 15216
law 16766
refl 16762
law 16768
subst 16765 16761 15216 16767 16769
addS 15216 0
law 16771
subst 16760 16762 16757 16770 16772
refl 16755
law 16774
subst 16759 16755 16757 16773 16775
= 16516 193
spec 16629 5 16630
refl 407
law 16779
subst 16777 69 15216 16778 16780
subst 16754 16757 16755 16776 16781
subst 16754 16755 16520 16756 16782
refl 408
law 16784
subst 16753 407 16520 16783 16785
subst 16519 16714 16522 16751 16786
subst 16519 16522 16515 16713 16787
subst 16518 408 16515 16788 16785
+ 16514 51
+ 6922 15194
+ 16529 16791
+ 16792 51
= 16793 1
+ 51 16513
+ 16512 16795
+ 16529 216
+ 51 16538
= 16797 16798
* 17 15221
+ 16800 8
+ 16800 1
+ 5 16802
= 16801 16803
all 16804
spec 34 16512 2057
spec 16805 51 16806
spec 16799 16513 16807
+ 16513 51
+ 16512 16809
+ 16791 51
+ 16529 16811
= 16812 16538
= 16811 1
+ 5696 16520
+ 6922 216
= 16816 16555
spec 16547 51 16548
spec 16817 15216 16818
+ 5696 16755
+ 6922 16758
= 16821 16540
refl 16820
law 16823
subst 16822 16755 16520 16756 16824
+ 16791 1
+ 6922 16576
= 16826 16827
+ 5852 5
+ 16829 1
= 16830 16543
all 16831
spec 23 5696 2057
spec 16832 15216 16833
spec 16828 51 16834
subst 16814 16820 16815 16825 16835
subst 16814 16815 16795 16819 16836
refl 16810
law 16838
subst 16813 16809 16795 16837 16839
+ 16792 1
+ 16529 16826
= 16841 16842
+ 16800 5
+ 16844 1
= 16845 16801
all 16846
spec 23 16512 2057
spec 16847 16513 16848
spec 16843 51 16849
subst 16794 16810 16796 16840 16850
subst 16794 16796 16515 16808 16851
s 16514
= 1 16793
+ 16514 0
s 16855
+ 16792 0
s 16857
= 16858 193
add0 16514
law 16860
refl 16856
law 16862
subst 16859 16855 16514 16861 16863
addS 16514 0
law 16865
subst 16794 16856 16853 16864 16866
refl 16790
law 16868
subst 16854 16790 16853 16867 16869
= 16508 193
= 16507 1
* 1 15216
+ 16873 5
+ 1 16874
* 17 16875
* 5 15194
+ 16877 17
+ 5 16878
* 112 16879
= 16880 1
* 17 16874
+ 70 16882
* 112 16878
+ 148 16884
= 16885 1
+ 5696 16882
+ 6922 16884
= 16888 16540
= 16884 1
* 17 16873
+ 16891 69
* 112 16877
+ 16893 348
= 16894 1
+ 16512 69
+ 16529 348
= 16897 16538
refl 16896
law 16899
subst 16898 69 15216 16778 16900
+ 1 348
= 16894 16902
= 16893 1
* 17 15216
* 1 16905
* 5 15890
= 16907 59
= 15890 1
* 15216 17
spec 16645 17 16646
* 69 17
= 15896 1327
refl 16912
law 16914
subst 16913 69 15216 16778 16915
= 1 15896
* 348 1
* 112 70
= 16918 16919
spec 15440 5 15441
spec 16920 17 16921
subst 16917 16912 16905 16922 16915
subst 16909 16912 16910 16916 16923
subst 16909 16910 16511 16911 16924
refl 16906
law 16926
subst 16908 16905 16511 16925 16927
* 5696 15216
spec 16623 15216 16624
* 70 15216
* 148 15194
= 16932 15195
refl 16931
law 16934
subst 16933 70 5696 16631 16935
= 1 16932
spec 10582 15216 16636
subst 16937 16931 16891 16938 16935
subst 16904 16931 16929 16936 16939
subst 16904 16929 16906 16930 16940
subst 16904 16906 16512 16928 16941
refl 16892
law 16943
subst 16903 16891 16512 16942 16944
subst 16895 16896 16527 16901 16945
+ 16877 1
* 112 16947
+ 16893 238
= 16948 16949
spec 15410 16873 15411
spec 16950 5 16951
subst 16890 16892 16527 16946 16952
refl 16887
law 16954
subst 16889 16882 16527 16953 16955
+ 1 16884
= 16885 16957
refl 16883
law 16959
subst 16958 70 5696 16631 16960
subst 16886 16887 16533 16956 16961
spec 15410 1 15411
spec 14603 16874 16963
subst 16881 16883 16533 16962 16964
subst 16881 16533 16514 16550 16965
= 16507 238
= 16506 1
+ 16874 1
+ 16878 5
= 16970 1
+ 16873 13
+ 16877 8
+ 5 16947
= 16973 16974
* 17 15218
+ 16976 8
+ 16976 1
+ 5 16978
= 16977 16979
all 16980
spec 34 16873 2057
spec 16981 1 16982
spec 16975 5 16983
+ 16873 8
+ 16877 18
= 16986 16947
refl 16985
law 16988
subst 16987 8 13 14786 16989
+ 16878 1
+ 16877 25
= 16991 16992
+ 16976 5
+ 16994 1
= 16995 16977
all 16996
spec 23 16873 2057
spec 16997 5 16998
spec 16993 1 16999
subst 16971 16985 16972 16990 17000
subst 16971 16972 16875 16984 17001
= 16506 13
= 16505 1
* 5 16521
* 17 16524
= 17006 1
+ 5 16873
spec 13941 16873 13942
* 5 5696
+ 14587 17010
* 17 6922
+ 14590 17012
= 17013 1
+ 5 17010
+ 17 17012
= 17016 25
= 17012 1
* 64 17
spec 15510 17 15511
* 59 17
* 69 112
= 17022 1327
refl 17021
law 17024
subst 17023 59 64 16604 17025
= 1 17022
spec 84 17 16609
subst 17027 17021 17010 17028 17025
subst 17018 17021 17019 17026 17029
subst 17018 17019 16873 17020 17030
refl 17015
law 17032
subst 17017 17010 16873 17031 17033
+ 1 17012
= 17013 17035
refl 17011
law 17037
subst 17036 14587 5 4114 17038
subst 17014 17015 17008 17034 17039
spec 14619 5696 14620
subst 17007 17011 17008 17040 17041
subst 17007 17008 16874 17009 17042
= 16505 70
refl 403
law 17045
subst 17044 402 16521 16748 17046
subst 17004 17005 16874 17043 17047
refl 404
law 17049
subst 17003 403 16874 17048 17050
subst 16968 16969 16875 17002 17051
refl 405
law 17053
subst 16967 404 16875 17052 17054
subst 16872 16876 16514 16966 17055
refl 406
law 17057
subst 16871 405 16514 17056 17058
subst 16509 16853 16790 16870 17059
subst 16509 16790 16515 16852 17060
subst 16509 16515 408 16789 17061
gen 17062
gen 17063
gen 17064
mp 412 16503 17065
intro 17066
* 6096 5
* 6723 1
s 17069
= 17068 17070
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
= 58 364
imp 17078 89
all 17079
spec 12806 193 2057
spec 220 1 2057
mp 220 17081 17082
= 113 127
imp 17084 89
all 17085
imp 17086 89
imp 635 186
imp 1028 17088
spec 16166 17 16167
spec 17089 112 17090
+ 193 5
= 17092 17
spec 421 5 2057
+ 6 17
= 17095 1
+ 51 13
+ 168 5
= 1 17098
= 17098 1
+ 4383 5
= 17101 1
+ 51 18
= 17103 216
refl 16027
law 17105
subst 17104 8 13 14786 17106
+ 4383 1
+ 51 25
= 17108 17109
spec 16559 5 16560
spec 17110 1 17111
subst 17102 16027 17097 17107 17112
= 17098 13
= 168 1
spec 13941 51 13942
= 1 4408
= 4408 1
= 4416 193
add0 5
law 17120
refl 10948
law 17122
subst 17119 10947 5 17121 17123
addS 5 0
law 17125
subst 17118 10948 6 17124 17126
refl 10943
law 17128
subst 17117 10943 6 17127 17129
subst 17115 10943 8282 17116 17130
refl 7
law 17132
subst 17114 6 8282 17131 17133
subst 17100 16557 17097 17113 17134
subst 17099 7 17097 17135 17133
+ 216 5
spec 16559 1 16560
spec 16558 5 17138
= 17095 42
refl 17092
law 17141
subst 17140 193 216 10959 17142
subst 17096 17137 17097 17139 17143
subst 17096 17097 7 17136 17144
subst 17096 7 17 2057 17145
mp 17093 17094 17146
intro 17147
mp 423 17091 17148
mp 17087 17149 2057
mp 756 17083 17150
* 832 5
s 16426
= 17152 17153
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
* 6096 1
* 6095 6095
* 6095 17162
s 17163
= 17161 17164
imp 17165 89
all 17166
= 216 6095
imp 17168 89
all 17169
imp 17170 89
spec 346 380 2057
= 216 568
imp 17173 89
all 17174
imp 17175 89
imp 229 17176
imp 11959 17177
spec 236 168 2057
spec 17178 364 17179
mp 11955 17180 14150
mp 1083 17181 2057
mp 17171 17172 17182
* 7152 5
s 16411
= 17184 17185
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
* 561 17
* 561 831
* 17193 17194
+ 17195 5
* 832 17196
= 17197 17153
imp 17198 89
all 17199
imp 17200 89
* 283 6095
* 3657 17202
+ 17203 1
spec 17190 17204 2057
* 6096 17204
* 6723 17203
s 17207
= 17206 17208
spec 17199 17203 2057
= 17197 1
* 6096 17203
+ 17212 17161
* 832 17195
+ 17214 17152
= 17215 1
+ 17212 17164
* 831 831
* 831 17218
s 17219
+ 17214 17220
= 17221 1
* 513 17203
s 17223
+ 17212 17224
* 6661 17195
s 17226
+ 17214 17227
= 17228 1
+ 6096 513
* 17230 17203
s 17231
+ 832 6661
* 17233 17195
s 17234
* 1 17195
s 17236
= 17235 17237
= 1 6752
= 6752 1
+ 283 168
* 17241 512
s 17242
+ 561 283
* 17244 519
s 17245
= 17246 1
+ 6095 513
s 17248
= 1 17233
+ 832 1
+ 831 1
s 17252
= 17251 17253
spec 11 6095 2057
spec 17254 513 17255
refl 17230
law 17257
subst 17250 17230 17249 17256 17258
= 17246 193
* 17244 1
+ 571 288
= 17261 17262
+ 563 5
* 17264 1
+ 13406 59
= 17265 17266
all 17267
spec 80 283 2057
spec 17268 168 17269
spec 17263 512 17270
refl 17243
law 17272
subst 17260 17242 17248 17271 17273
subst 17247 17249 17230 17259 17274
s 4209
= 6752 17276
+ 283 17
s 17278
= 1 17244
addS 283 17
law 17281
refl 17241
law 17283
subst 17280 17241 17279 17282 17284
= 563 193
+ 561 112
= 1 17287
refl 17278
law 17289
subst 17288 17278 127 2057 17290
refl 561
law 17292
subst 17286 127 17278 17291 17293
subst 14755 17279 17241 17285 17294
refl 6723
law 17296
subst 17277 561 17241 17295 17297
subst 17240 17243 17230 17275 17298
subst 17239 6723 17230 17299 17297
refl 17232
law 17301
subst 17238 17230 6723 17300 17302
+ 17212 17223
s 17304
+ 17214 17226
s 17306
= 17307 193
= 1 17234
* 17233 1
* 832 1
* 6661 1
+ 17311 17312
= 17310 17313
+ 7152 5
* 17315 1
* 7152 1
+ 17317 59
= 17316 17318
all 17319
spec 80 6096 2057
spec 17320 513 17321
spec 17314 17203 17322
refl 17231
law 17324
subst 17309 17231 17304 17323 17325
refl 17305
law 17327
subst 17308 17304 17231 17326 17328
addS 17212 17223
law 17330
subst 17229 17305 17232 17329 17331
subst 17229 17232 17208 17303 17332
+ 17214 193
= 17221 17334
= 1 17226
= 17226 1
* 168 3657
* 512 17202
* 17338 17339
* 519 17194
* 1 17341
= 17342 17219
* 283 17193
= 1 17344
= 17344 1
* 283 12029
* 283 17
* 561 17348
= 17349 571
refl 17347
law 17351
subst 17350 12029 512 2057 17352
+ 16877 6922
+ 15216 17354
+ 5 17355
= 1 17349
= 17349 1
+ 5 15216
* 4385 17359
* 4438 15199
= 17361 1
+ 17359 17354
+ 15199 1
+ 17 16576
= 17364 17365
spec 14495 15216 14496
spec 17366 17354 17367
* 51 17359
* 112 17359
+ 17369 17370
* 51 15199
* 127 15199
+ 17372 17373
= 17374 1
+ 17359 17370
+ 15199 17373
= 17377 17364
= 17373 1
+ 6922 16877
+ 1 5852
= 16544 17381
spec 15 6922 2057
spec 17382 16877 17383
* 112 15216
+ 148 17385
* 127 15194
+ 146 17387
= 17388 1
+ 6922 17385
+ 5852 17387
= 17391 16544
= 17387 1
* 5 348
* 17 721
= 17395 70
refl 17394
law 17397
subst 17396 348 15194 15597 17398
* 6922 17
* 5852 1
* 17 2468
= 17401 17402
spec 10583 112 10584
spec 17403 17 17404
* 148 17
* 146 112
= 17407 1327
refl 17406
law 17409
subst 17408 148 6922 15925 17410
= 1 17407
* 146 1
* 127 70
= 17413 17414
spec 4333 5 4334
spec 17415 17 17416
subst 17412 17406 17385 17417 17410
subst 17393 17406 17400 17411 17418
subst 17393 17400 17394 17405 17419
subst 17393 17394 16877 17399 17420
refl 17390
law 17422
subst 17392 17385 16877 17421 17423
+ 1 17387
= 17388 17425
refl 17386
law 17427
subst 17426 148 6922 15925 17428
subst 17389 17390 17380 17424 17429
* 127 25
+ 146 2468
= 17431 17432
* 364 8
+ 2497 3466
= 17434 17435
all 17436
spec 74 112 2057
spec 17437 5 17438
spec 17433 15216 17439
subst 17379 17386 17380 17430 17440
subst 17379 17380 17354 17384 17441
refl 17376
law 17443
subst 17378 17370 17354 17442 17444
+ 1 17373
= 17374 17446
= 17372 1
* 51 15216
+ 1042 17449
+ 5172 15971
= 17451 1
+ 5 17449
+ 17 15971
= 17454 25
spec 56 15216 2057
refl 17453
law 17457
subst 17455 17449 15216 17456 17458
+ 1 15971
= 17451 17460
refl 17450
law 17462
subst 17461 1042 5 15985 17463
subst 17452 17453 17359 17459 17464
spec 15992 15216 15998
subst 17448 17450 17359 17465 17466
refl 17371
law 17468
subst 17447 17369 17359 17467 17469
subst 17375 17376 17363 17445 17470
spec 16090 17359 16091
subst 17362 17371 17363 17471 17472
subst 17362 17363 17356 17368 17473
* 4385 12029
* 4438 17348
= 17476 16088
= 17348 1
* 4383 5
* 4385 17
= 17480 1
+ 1042 69
+ 5172 348
= 17483 1
+ 5 69
+ 17 348
= 17486 25
refl 17485
law 17488
subst 17487 69 15216 16778 17489
= 17483 16902
refl 17482
law 17492
subst 17491 1042 5 15985 17493
subst 17484 17485 17359 17490 17494
spec 8281 5 8288
subst 17481 17482 17359 17495 17496
= 17348 5696
refl 12029
law 17499
subst 17498 168 4383 4428 17500
subst 17478 17479 17359 17497 17501
refl 17475
law 17503
subst 17477 12029 17359 17502 17504
* 1 17348
= 17349 17506
subst 17507 283 4385 15571 17352
subst 17358 17475 17360 17505 17508
subst 17358 17360 17356 17474 17509
subst 17357 17347 17356 17510 17352
+ 5 6922
* 4383 17512
+ 17 5852
* 4385 17514
= 17515 1
+ 15216 16877
+ 17512 17517
+ 15194 16976
+ 17514 17519
= 17520 1
+ 6922 17517
+ 5 17522
+ 5852 17519
+ 17 17524
= 17525 25
= 17524 1
+ 15216 17380
+ 5852 16976
+ 15194 17529
= 17530 16576
refl 17528
law 17532
subst 17531 17380 17354 17384 17533
+ 5852 16576
+ 15194 16544
= 17535 17536
+ 1586 8
+ 1586 1
+ 5 17539
= 17538 17540
all 17541
spec 34 6922 2057
spec 17542 15216 17543
spec 17537 16877 17544
subst 17527 17528 17355 17534 17545
refl 17523
law 17547
subst 17526 17522 17355 17546 17548
+ 17514 1
+ 17 16544
= 17550 17551
spec 14495 6922 14496
spec 17552 17517 17553
subst 17521 17523 17356 17549 17554
* 51 17512
* 17 17512
+ 17556 17557
* 51 17514
* 112 17514
+ 17559 17560
= 17561 1
+ 17512 17557
+ 17514 17560
= 17564 17550
= 17560 1
+ 69 17012
* 112 5852
+ 348 17568
= 17569 1
+ 15216 17012
+ 15194 17568
= 17572 16576
= 17568 1
* 15216 112
spec 16645 112 16646
* 348 127
= 17577 3352
refl 17022
law 17579
subst 17578 69 15216 16778 17580
= 1 17577
spec 16920 112 16921
subst 17582 17022 17012 17583 17580
subst 17574 17022 17575 17581 17584
subst 17574 17575 16877 17576 17585
refl 17571
law 17587
subst 17573 17012 16877 17586 17588
+ 1 17568
= 17569 17590
refl 17567
law 17592
subst 17591 69 15216 16778 17593
subst 17570 17571 17517 17589 17594
* 112 25
+ 348 238
= 17596 17597
spec 15410 5 15411
spec 17598 6922 17599
subst 17566 17567 17517 17595 17600
refl 17563
law 17602
subst 17565 17557 17517 17601 17603
+ 1 17560
= 17561 17605
= 17559 1
+ 1042 16681
* 51 5852
+ 5172 17609
= 17610 1
+ 5 16681
+ 17 17609
= 17613 25
spec 56 6922 2057
refl 17612
law 17616
subst 17614 16681 6922 17615 17617
+ 1 17609
= 17610 17619
refl 17608
law 17621
subst 17620 1042 5 15985 17622
subst 17611 17612 17512 17618 17623
spec 15992 6922 15998
subst 17607 17608 17512 17624 17625
refl 17558
law 17627
subst 17606 17556 17512 17626 17628
subst 17562 17563 17518 17604 17629
spec 8281 17512 8288
subst 17516 17558 17518 17630 17631
subst 17516 17518 17356 17555 17632
* 4383 3657
* 4385 17193
= 17635 8279
= 17193 1
* 4385 5
* 4438 17
= 17639 1
+ 1042 148
+ 5172 146
= 17642 1
+ 5 148
+ 17 146
= 17645 25
refl 17644
law 17647
subst 17646 148 6922 15925 17648
+ 1 146
= 17642 17650
refl 17641
law 17652
subst 17651 1042 5 15985 17653
subst 17643 17644 17512 17649 17654
spec 16090 5 16091
subst 17640 17641 17512 17655 17656
= 17193 5696
refl 3657
law 17659
subst 17658 283 4385 15571 17660
subst 17637 17638 17512 17657 17661
refl 17634
law 17663
subst 17636 3657 17512 17662 17664
* 1 17193
= 17344 17666
refl 17338
law 17668
subst 17667 168 4383 4428 17669
subst 17346 17634 17513 17665 17670
subst 17346 17513 17356 17633 17671
subst 17346 17356 17347 17511 17672
subst 17346 17347 6095 17353 17673
subst 17345 17338 6095 17674 17669
* 831 1
= 17676 17219
= 1 17341
= 17341 1
* 512 283
* 17680 6095
* 519 561
* 17682 831
* 1 831
= 17683 17684
= 2281 4209
spec 66 512 2057
spec 17686 283 17687
refl 17681
law 17689
subst 17685 17680 6095 17688 17690
= 1 17683
* 17682 1
* 519 571
= 17693 17694
* 2151 1
* 690 59
= 17696 17697
all 17698
spec 86 512 2057
spec 17699 283 17700
spec 17695 6095 17701
subst 17692 17681 17339 17702 17690
subst 17679 17681 17162 17691 17703
refl 17339
law 17705
subst 17678 17339 17162 17704 17706
refl 17163
law 17708
subst 17677 17162 17339 17707 17709
subst 17343 6095 17338 17675 17710
* 17193 1
* 6661 17712
* 17344 2281
= 17713 17714
* 6707 59
* 568 926
= 17716 17717
all 17718
* 5086 59
* 1719 70
= 17720 17721
all 17722
all 17723
spec 354 168 2057
spec 17724 512 17725
spec 17719 3657 17726
spec 17715 17202 17727
subst 17337 17340 17163 17711 17728
refl 17223
law 17730
subst 17336 17223 17163 17729 17731
refl 17217
law 17733
subst 17335 17163 17223 17732 17734
subst 17222 17225 17208 17333 17735
+ 17214 1
= 17215 17737
refl 17213
law 17739
subst 17738 17161 17164 2057 17740
subst 17216 17217 17208 17736 17741
+ 17195 1
* 832 17743
+ 17214 17311
= 17744 17745
* 7152 8
+ 17184 17317
= 17747 17748
all 17749
spec 74 6096 2057
spec 17750 17203 17751
spec 17746 1 17752
subst 17211 17213 17208 17742 17753
mp 17209 17210 17754
intro 17755
mp 17201 17205 17756
intro 17757
mp 17192 2057 17758
intro 17759
gen 17760
mp 17167 17183 17761
intro 17762
dne 17763
mp 17160 2057 17764
intro 17765
gen 17766
mp 17080 17151 17767
intro 17768
dne 17769
mp 17077 2057 17770
intro 17771
gen 17772
mp 378 2057 17773
intro 17774
dne 17775
intro 17776
intro 17777
intro 17778
intro 17779
gen 17780
gen 17781
gen 17782
gen 17783
mp 401 17067 17784
intro 17785
* 721 69
= 17787 1
* 112 83
* 112 69
* 127 17790
= 17791 1
* 112 15509
* 146 148
= 1 17794
spec 17415 70 17416
refl 350
law 17797
subst 17795 350 17793 17796 17798
= 17791 2468
= 17790 1
* 17 148
= 1 17802
= 17802 1
= 17802 70
refl 15509
law 17806
subst 17805 70 5696 16631 17807
subst 17804 17010 16873 17031 17808
subst 17803 15509 16873 17809 17807
* 17 64
= 17385 1
* 1 69
= 17394 59
refl 17813
law 17815
subst 17814 69 15216 16778 17816
* 5696 5
spec 16623 5 16624
* 70 5
= 17406 5696
refl 17820
law 17822
subst 17821 70 5696 16631 17823
= 1 17406
spec 10582 5 16636
subst 17825 17820 17811 17826 17823
subst 17812 17820 17818 17824 17827
subst 17812 17818 17813 17819 17828
subst 17812 17813 16873 17817 17829
= 17790 238
refl 83
law 17832
subst 17831 59 64 16604 17833
subst 17801 17811 16873 17830 17834
subst 17801 16873 15509 17810 17835
refl 17789
law 17837
subst 17800 83 15509 17836 17838
subst 17792 17793 350 17799 17839
spec 15905 59 15906
subst 17788 17789 350 17840 17841
gen 17842
gen 17843
gen 17844
gen 17845
mp 355 17786 17846
intro 17847
spec 337 1 2057
mp 229 17849 2057
* 17 16510
s 17851
= 12032 17852
imp 17853 89
all 17854
imp 17855 89
s 59
* 6 17857
= 17858 341
spec 17854 17857 2057
s 64
* 193 17861
* 1 1
* 1 17863
s 17864
= 17862 17865
subst 2004 5 193 2057 3410
* 6 5
s 17868
* 6338 17869
= 17870 1
+ 17863 17864
+ 17863 17872
+ 17863 17873
+ 1 17874
+ 1 17875
+ 1 17876
+ 51 17877
+ 51 17878
* 193 193
* 193 17880
s 17881
* 6 6
* 6 17883
s 17884
= 1 17885
= 17885 1
+ 17878 51
+ 339 340
+ 339 17889
+ 339 17890
+ 5 17891
+ 5 17892
+ 5 17893
+ 51 17894
+ 17895 51
= 17896 1
+ 17877 51
+ 51 17898
+ 17894 51
+ 51 17900
= 17901 216
= 17900 1
+ 51 17876
+ 1 17904
spec 16028 17876 16030
+ 17876 51
+ 1 17907
+ 17893 51
+ 5 17909
= 17910 8
= 17909 1
+ 51 17875
+ 1 17913
spec 16028 17875 16030
+ 17875 51
+ 1 17916
+ 17892 51
+ 5 17918
= 17919 8
= 17918 1
+ 51 17874
+ 1 17922
spec 16028 17874 16030
+ 17874 51
+ 1 17925
+ 17891 51
+ 5 17927
= 17928 8
= 17927 1
+ 51 17873
+ 17863 17931
+ 339 216
+ 339 1
+ 51 17934
= 17933 17935
+ 16510 8
+ 16510 1
+ 5 17938
= 17937 17939
all 17940
spec 34 17863 2057
spec 17941 51 17942
spec 17936 17873 17943
+ 17873 51
+ 17863 17945
+ 17890 51
+ 339 17947
= 17948 17934
= 17947 1
+ 51 17872
+ 17863 17951
spec 17936 17872 17943
+ 17872 51
+ 17863 17954
+ 17889 51
+ 339 17956
= 17957 17934
= 17956 1
+ 51 17864
+ 17863 17960
spec 17936 17864 17943
+ 17864 51
+ 17863 17963
+ 340 51
+ 339 17965
= 17966 17934
+ 340 1
+ 1 340
= 17968 17969
spec 15 17864 2057
spec 17970 51 17971
refl 17964
law 17973
subst 17967 17963 17960 17972 17974
+ 17889 1
+ 339 17968
= 17976 17977
+ 16510 5
+ 17979 1
= 17980 17937
all 17981
spec 23 17863 2057
spec 17982 17864 17983
spec 17978 51 17984
subst 17959 17964 17961 17975 17985
subst 17959 17961 17951 17962 17986
refl 17955
law 17988
subst 17958 17954 17951 17987 17989
+ 17890 1
+ 339 17976
= 17991 17992
spec 17982 17872 17983
spec 17993 51 17994
subst 17950 17955 17952 17990 17995
subst 17950 17952 17931 17953 17996
refl 17946
law 17998
subst 17949 17945 17931 17997 17999
+ 17891 1
+ 339 17991
= 18001 18002
spec 17982 17873 17983
spec 18003 51 18004
subst 17930 17946 17932 18000 18005
subst 17930 17932 17922 17944 18006
refl 17926
law 18008
subst 17929 17925 17922 18007 18009
+ 17892 1
+ 5 18001
= 18011 18012
spec 22 17874 10558
spec 18013 51 18014
subst 17921 17926 17923 18010 18015
subst 17921 17923 17913 17924 18016
refl 17917
law 18018
subst 17920 17916 17913 18017 18019
+ 17893 1
+ 5 18011
= 18021 18022
spec 22 17875 10558
spec 18023 51 18024
subst 17912 17917 17914 18020 18025
subst 17912 17914 17904 17915 18026
refl 17908
law 18028
subst 17911 17907 17904 18027 18029
+ 17894 1
+ 5 18021
= 18031 18032
spec 22 17876 10558
spec 18033 51 18034
subst 17903 17908 17905 18030 18035
subst 17903 17905 17878 17906 18036
refl 17899
law 18038
subst 17902 17898 17878 18037 18039
+ 17895 1
+ 51 18031
= 18041 18042
spec 16559 17877 16560
spec 18043 51 18044
subst 17897 17899 17879 18040 18045
s 17878
= 1 17896
+ 17878 0
s 18049
+ 17895 0
s 18051
= 18052 193
add0 17878
law 18054
refl 18050
law 18056
subst 18053 18049 17878 18055 18057
addS 17878 0
law 18059
subst 17897 18050 18047 18058 18060
refl 17888
law 18062
subst 18048 17888 18047 18061 18063
= 17885 193
= 17884 1
+ 1 17863
+ 1 18067
+ 51 18068
* 216 18069
+ 5 339
+ 5 18071
+ 51 18072
* 8282 18073
= 18074 1
+ 1 17873
+ 18069 18076
+ 5 17890
+ 18073 18078
= 18079 1
+ 18068 18076
+ 51 18081
+ 18072 18078
+ 51 18083
= 18084 216
= 18083 1
+ 18067 18076
+ 1 18087
+ 18071 18078
+ 5 18089
= 18090 8
= 18089 1
+ 17863 18076
+ 1 18093
+ 339 18078
+ 5 18095
= 18096 8
+ 339 8
+ 5 17934
= 18098 18099
spec 17941 1 17942
spec 18100 17873 18101
refl 18094
law 18103
subst 18097 18093 17875 18102 18104
+ 18071 1
= 18106 18099
spec 22 17863 10558
spec 18107 18076 18108
subst 18092 18094 17876 18105 18109
refl 18088
law 18111
subst 18091 18087 17876 18110 18112
+ 18072 1
+ 5 18106
= 18114 18115
spec 22 18067 10558
spec 18116 18076 18117
subst 18086 18088 17877 18113 18118
refl 18082
law 18120
subst 18085 18081 17877 18119 18121
+ 18073 1
+ 51 18114
= 18123 18124
spec 16559 18068 16560
spec 18125 18076 18126
subst 18080 18082 17878 18122 18127
* 51 18069
* 1 18069
+ 18129 18130
* 51 18073
* 5 18073
+ 18132 18133
= 18134 1
+ 18069 18130
+ 18073 18133
= 18137 18123
= 18133 1
* 1 18068
+ 52 18140
* 5 18072
+ 14587 18142
= 18143 1
+ 1 18140
+ 5 18142
= 18146 8
= 18142 1
* 1 18067
+ 17863 18149
* 5 18071
+ 339 18151
= 18152 17934
* 5 8
+ 339 59
= 18154 18155
spec 73 1 14640
spec 18156 17863 18157
refl 18150
law 18159
subst 18153 18149 17872 18158 18160
spec 18156 18067 18157
subst 18148 18150 17873 18161 18162
refl 18145
law 18164
subst 18147 18140 17873 18163 18165
+ 1 18142
= 18143 18167
refl 18141
law 18169
subst 18168 52 1 14648 18170
subst 18144 18145 18076 18166 18171
spec 14655 18068 14656
subst 18139 18141 18076 18172 18173
refl 18136
law 18175
subst 18138 18130 18076 18174 18176
+ 1 18133
= 18134 18178
= 18132 1
* 51 18068
+ 6892 18181
* 51 18072
+ 6892 18183
= 18184 1
+ 51 18181
+ 51 18183
= 18187 216
= 18183 1
* 51 18067
+ 55 18190
* 51 18071
+ 1042 18192
= 18193 1
+ 1 18190
+ 5 18192
= 18196 8
= 18192 1
* 51 17863
+ 55 18199
* 51 339
+ 1042 18201
= 18202 1
+ 1 18199
+ 5 18201
= 18205 8
spec 56 17863 2057
refl 18204
law 18208
subst 18206 18199 17863 18207 18209
+ 1 18201
= 18202 18211
refl 18200
law 18213
subst 18212 55 1 10964 18214
subst 18203 18204 18067 18210 18215
spec 15996 1 15997
spec 15995 17863 18217
subst 18198 18200 18067 18216 18218
refl 18195
law 18220
subst 18197 18190 18067 18219 18221
+ 1 18192
= 18193 18223
refl 18191
law 18225
subst 18224 55 1 10964 18226
subst 18194 18195 18068 18222 18227
spec 15995 18067 18217
subst 18189 18191 18068 18228 18229
refl 18186
law 18231
subst 18188 18181 18068 18230 18232
+ 1 18183
= 18184 18234
refl 18182
law 18236
subst 18235 6892 51 6975 18237
subst 18185 18186 18069 18233 18238
spec 16699 18068 16700
subst 18180 18182 18069 18239 18240
refl 18131
law 18242
subst 18179 18129 18069 18241 18243
subst 18135 18136 18077 18177 18244
spec 8286 1 8287
spec 8285 18069 18246
subst 18075 18131 18077 18245 18247
subst 18075 18077 17878 18128 18248
* 216 17880
* 8282 17883
= 18251 8283
= 17883 1
* 216 216
* 8282 8282
= 18255 1
+ 216 18067
spec 16558 18067 17138
* 1 216
+ 16697 18259
* 51 8282
* 5 8282
+ 18261 18262
= 18263 1
+ 216 18259
+ 8282 18262
= 18266 16557
= 18262 1
+ 52 17863
+ 14587 339
+ 1 339
= 18270 18271
refl 18269
law 18273
subst 18272 52 1 14648 18274
spec 14655 1 14656
subst 18268 18269 18067 18275 18276
refl 18265
law 18278
subst 18267 18259 18067 18277 18279
+ 1 18262
= 18263 18281
= 18261 1
+ 6892 1042
= 18284 1
+ 1 1042
= 18284 18286
refl 16698
law 18288
subst 18287 6892 51 6975 18289
subst 18285 10937 216 10967 18290
spec 16699 1 16700
subst 18283 16698 216 18291 18292
refl 18260
law 18294
subst 18282 16697 216 18293 18295
subst 18264 18265 18257 18280 18296
spec 8285 216 18246
subst 18256 18260 18257 18297 18298
subst 18256 18257 18069 18258 18299
* 216 193
* 8282 6
= 18302 8283
refl 18301
law 18304
subst 18303 193 216 10959 18305
* 1 6
= 17883 18307
refl 17880
law 18309
subst 18308 193 216 10959 18310
subst 18253 18301 18254 18306 18311
subst 18253 18254 18069 18300 18312
refl 18250
law 18314
subst 18252 17880 18069 18313 18315
* 1 17883
= 17884 18317
refl 17881
law 18319
subst 18318 193 216 10959 18320
subst 18066 18250 18070 18316 18321
subst 18066 18070 17878 18249 18322
refl 17882
law 18324
subst 18065 17881 17878 18323 18325
subst 17887 18047 17888 18064 18326
subst 17887 17888 17879 18046 18327
subst 17886 17882 17879 18328 18325
+ 51 216
+ 51 18067
* 18330 18331
+ 51 8282
+ 51 18071
* 18333 18334
= 18335 1
+ 1 18076
+ 51 18337
+ 18331 18338
+ 5 18078
+ 51 18340
+ 18334 18341
= 18342 1
+ 18067 18338
+ 51 18344
+ 18071 18341
+ 51 18346
= 18347 216
= 18346 1
+ 17863 18338
+ 1 18350
+ 339 18341
+ 5 18352
= 18353 8
= 18352 1
+ 17863 18337
+ 51 18356
+ 339 18340
+ 51 18358
= 18359 216
= 18358 1
spec 18100 18076 18101
subst 18361 18094 17876 18105 18362
refl 18357
law 18364
subst 18360 18356 17876 18363 18365
spec 17936 18337 17943
subst 18355 18357 17904 18366 18367
refl 18351
law 18369
subst 18354 18350 17904 18368 18370
spec 18107 18338 18108
subst 18349 18351 17905 18371 18372
subst 18349 17905 17878 17906 18373
refl 18345
law 18375
subst 18348 18344 17878 18374 18376
+ 18334 1
+ 51 18106
= 18378 18379
spec 16559 18067 16560
spec 18380 18338 18381
subst 18343 18345 17879 18377 18382
* 51 18331
* 216 18331
+ 18384 18385
* 51 18334
* 8282 18334
+ 18387 18388
= 18389 1
+ 18331 18385
+ 18334 18388
= 18392 18378
= 18388 1
+ 1 17872
+ 18331 18395
+ 5 17889
+ 18334 18397
= 18398 1
+ 18067 18395
+ 51 18400
+ 18071 18397
+ 51 18402
= 18403 216
= 18402 1
+ 17863 18395
+ 1 18406
+ 339 18397
+ 5 18408
= 18409 8
spec 18100 17872 18101
refl 18407
law 18412
subst 18410 18406 18076 18411 18413
spec 18107 18395 18108
subst 18405 18407 18337 18414 18415
refl 18401
law 18417
subst 18404 18400 18337 18416 18418
spec 18380 18395 18381
subst 18399 18401 18338 18419 18420
* 1 18331
+ 18384 18422
* 5 18334
+ 18387 18424
= 18425 1
+ 18331 18422
+ 18334 18424
= 18428 18378
= 18424 1
+ 52 18149
+ 14587 18151
= 18432 1
+ 1 18149
+ 5 18151
= 18435 8
refl 18434
law 18437
subst 18436 18149 17872 18158 18438
+ 1 18151
= 18432 18440
refl 18431
law 18442
subst 18441 52 1 14648 18443
subst 18433 18434 18395 18439 18444
spec 14655 18067 14656
subst 18430 18431 18395 18445 18446
refl 18427
law 18448
subst 18429 18422 18395 18447 18449
+ 1 18424
= 18425 18451
= 18387 1
+ 6892 18190
+ 6892 18192
= 18455 1
+ 51 18190
+ 51 18192
= 18458 216
refl 18457
law 18460
subst 18459 18190 18067 18219 18461
= 18455 18223
refl 18454
law 18464
subst 18463 6892 51 6975 18465
subst 18456 18457 18331 18462 18466
spec 16699 18067 16700
subst 18453 18454 18331 18467 18468
refl 18423
law 18470
subst 18452 18384 18331 18469 18471
subst 18426 18427 18396 18450 18472
spec 8285 18331 18246
subst 18394 18423 18396 18473 18474
subst 18394 18396 18338 18421 18475
refl 18391
law 18477
subst 18393 18385 18338 18476 18478
+ 1 18388
= 18389 18480
refl 18386
law 18482
subst 18481 18384 18331 18469 18483
subst 18390 18391 18339 18479 18484
* 18333 1
+ 55 8283
= 18486 18487
spec 8286 216 8287
spec 18488 18331 18489
subst 18336 18386 18339 18485 18490
subst 18336 18339 17879 18383 18491
* 193 1
s 18493
* 18330 18494
* 18333 17869
= 18496 18486
= 17869 1
+ 18067 51
+ 18071 51
= 18500 1
+ 51 17863
+ 1 18502
spec 16028 17863 16030
+ 17863 51
+ 1 18505
+ 339 51
+ 5 18507
= 18508 8
= 17934 18271
spec 15 17863 2057
spec 18510 51 18511
refl 18506
law 18513
subst 18509 18505 18502 18512 18514
spec 18107 51 18108
subst 18501 18506 18503 18515 18516
subst 18501 18503 18331 18504 18517
s 18067
= 1 18500
+ 18067 0
s 18521
+ 18071 0
s 18523
= 18524 193
add0 18067
law 18526
refl 18522
law 18528
subst 18525 18521 18067 18527 18529
addS 18067 0
law 18531
subst 18501 18522 18519 18530 18532
refl 18499
law 18534
subst 18520 18499 18519 18533 18535
= 17869 193
= 17868 1
* 216 1
* 8282 5
= 18540 1
+ 55 17863
+ 1042 339
= 18543 18271
refl 18542
law 18545
subst 18544 55 1 10964 18546
spec 8285 1 18246
subst 18541 18542 18067 18547 18548
= 17868 64
refl 18493
law 18551
subst 18550 193 216 10959 18552
subst 18538 18539 18067 18549 18553
refl 18494
law 18555
subst 18537 18493 18067 18554 18556
subst 18498 18519 18499 18536 18557
subst 18498 18499 18331 18518 18558
refl 18495
law 18560
subst 18497 18494 18331 18559 18561
* 1 17869
= 17870 18563
s 193
= 6338 1
+ 216 51
+ 8282 51
= 18568 1
+ 51 7002
+ 51 10943
= 18571 216
refl 18570
law 18573
subst 18572 7002 216 10942 18574
spec 16558 51 17138
subst 18569 18570 18330 18575 18576
s 216
= 1 18568
+ 216 0
s 18580
+ 8282 0
s 18582
= 18583 193
add0 216
law 18585
refl 18581
law 18587
subst 18584 18580 216 18586 18588
addS 216 0
law 18590
subst 18569 18581 18578 18589 18591
refl 18567
law 18593
subst 18579 18567 18578 18592 18594
= 6338 193
refl 18565
law 18597
subst 18596 193 216 10959 18598
subst 18566 18578 18567 18595 18599
subst 18566 18567 18330 18577 18600
* 18565 18494
refl 18602
law 18603
subst 18564 18565 18330 18601 18604
subst 17871 18495 18332 18562 18605
subst 17871 18332 17879 18492 18606
subst 17871 17879 17882 18329 18607
subst 17866 193 5 17867 18608
mp 17859 17860 18609
intro 18610
mp 17856 2057 18611
intro 18612
gen 18613
mp 196 17850 18614
intro 18615
dne 18616
intro 18617
gen 18618
mp 347 17848 18619
intro 18620
spec 198 1 2057
mp 229 3237 2057
mp 2400 18623 3261
intro 18624
mp 192 18622 18625
intro 18626
gen 18627
mp 338 18621 18628
intro 18629
imp 316 89
all 18631
= 13225 17
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
imp 616 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
* 193 5
spec 300 18643 2057
spec 18642 17 18644
imp 624 89
all 18646
imp 18647 89
spec 18646 1 2057
imp 13232 624
* 381 1
+ 18651 5
= 18652 512
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
imp 1032 18657
imp 18658 89
imp 18659 1041
all 18660
= 309 519
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
imp 307 18666
imp 18667 89
= 519 318
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
imp 307 18673
imp 18674 89
imp 18668 18675
all 18676
all 18677
spec 329 112 2057
spec 18678 17 18679
spec 18661 5 18680
spec 18650 1 18681
mp 316 18682 2057
mp 325 18649 18683
intro 18684
mp 18648 2057 18685
intro 18686
gen 18687
mp 18632 18645 18688
intro 18689
dne 18690
gen 18691
gen 18692
gen 18693
mp 336 18630 18694
intro 18695
mp 315 2057 13355
intro 18697
dne 18698
mp 307 2057 18699
mp 313 2057 2057
intro 18701
intro 18702
mp 315 2057 18703
intro 18704
dne 18705
spec 464 1 2057
= 1 13368
subst 18708 309 127 2057 13376
subst 2526 309 318 13377 18709
mp 319 18707 18710
intro 18711
mp 466 2057 18712
intro 18713
gen 18714
mp 312 18706 18715
intro 18716
dne 18717
mp 322 18700 18718
intro 18719
intro 18720
gen 18721
gen 18722
gen 18723
gen 18724
mp 330 18696 18725
intro 18726
= 289 168
imp 18728 89
all 18729
imp 18730 89
imp 18731 89
imp 287 18732
imp 18733 89
imp 18734 89
all 18735
imp 18736 89
imp 299 18737
all 18738
= 7 168
imp 18740 89
all 18741
imp 18742 89
+ 12032 5
= 18744 0
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
imp 18743 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
ind 299
+ 58 0
= 18756 0
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
imp 220 18761
imp 18762 89
spec 18752 0 2057
mp 220 2057 17082
* 193 0
+ 18766 0
= 18767 0
spec 18758 0 2057
* 6 0
+ 18770 0
= 18771 1
mul0 193
law 18773
add0 18766
law 18775
subst 18772 18766 0 18774 18776
mp 18768 18769 18777
intro 18778
mp 18760 18765 18779
intro 18780
mp 18763 18764 18781
intro 18782
mp 18754 18755 18783
+ 571 5
= 18785 283
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
imp 16188 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
mp 293 2057 2057
intro 18796
intro 18797
mp 295 2057 18798
intro 18799
dne 18800
+ 13406 5
= 18802 561
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
imp 16275 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
= 6 283
imp 18813 89
= 6038 561
imp 18815 89
all 18816
imp 18817 89
+ 571 168
= 18819 283
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 18818 18824
imp 18825 89
spec 18810 6 2057
imp 17115 89
= 6043 5
imp 18829 89
all 18830
imp 18831 89
imp 18828 18832
imp 5280 18833
spec 210 6 2057
spec 18834 283 18835
mp 12713 18836 2057
mp 18814 18837 2057
mp 18818 2057 18838
+ 288 6
= 18840 168
spec 18821 1 2057
+ 568 168
= 18843 1
s 289
s 13398
= 18846 193
refl 18845
law 18848
subst 18847 289 17 2057 18849
addS 288 5
law 18851
subst 18844 18845 168 18850 18852
mp 18841 18842 18853
intro 18854
mp 18823 18839 18855
intro 18856
mp 18826 18827 18857
intro 18858
mp 18812 2057 18859
intro 18860
+ 571 0
= 18862 283
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
imp 11959 18867
imp 18868 89
spec 18810 0 2057
spec 220 112 2057
mp 11959 2057 18871
* 283 193
+ 18873 0
= 18874 168
spec 18864 193 2057
+ 13818 0
= 18877 1
+ 288 283
= 13665 1
+ 64 1
+ 64 168
= 18881 18882
= 1 561
= 1 168
refl 6
law 18886
subst 18885 6 283 2057 18887
refl 283
law 18889
subst 18884 283 6 18888 18890
+ 58 6
refl 18892
law 18893
subst 18883 6 283 18891 18894
subst 18880 18840 168 18853 18895
mulS 283 1
law 18897
add0 18873
law 18899
subst 18878 18873 18879 18898 18900
subst 18878 18879 168 18896 18901
mp 18875 18876 18902
intro 18903
mp 18866 18872 18904
intro 18905
mp 18869 18870 18906
intro 18907
mp 18812 2057 18908
intro 18909
mp 18814 18861 18910
intro 18911
dne 18912
mp 18812 2057 18913
intro 18914
gen 18915
mp 292 18801 18916
intro 18917
dne 18918
intro 18919
mp 295 2057 13556
intro 18921
dne 18922
mp 287 18920 18923
mp 18795 2057 18924
intro 18925
gen 18926
mp 298 2057 18927
intro 18928
dne 18929
intro 18930
gen 18931
mp 18739 18784 18932
gen 18933
mp 301 18727 18934
intro 18935
= 8 283
imp 18937 89
all 18938
imp 18939 89
imp 18940 268
imp 229 18941
all 18942
imp 18943 272
imp 18944 89
imp 18945 89
imp 229 18946
imp 18947 89
imp 18948 89
all 18949
imp 18950 89
imp 280 18951
all 18952
= 8 0
imp 18954 89
all 18955
imp 18956 89
imp 18957 268
imp 229 18958
all 18959
imp 18960 200
imp 18961 89
imp 18962 89
imp 229 18963
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
ind 280
= 59 168
imp 18970 89
all 18971
imp 18972 89
imp 18957 18973
imp 229 18974
all 18975
imp 102 89
imp 18976 18977
imp 18978 89
imp 18979 89
imp 220 18980
imp 18981 89
spec 18966 193 2057
= 216 0
imp 18984 89
all 18985
imp 18986 89
spec 181 0 2057
spec 2413 1 2414
spec 2412 0 18989
mp 229 18990 2057
mp 18957 18991 2057
mp 18987 18988 18992
intro 18993
dne 18994
intro 18995
intro 18996
gen 18997
mp 18976 2057 18998
mp 102 18999 10996
intro 19000
mp 18979 18765 19001
intro 19002
mp 18982 18983 19003
intro 19004
mp 18968 18969 19005
= 8 561
imp 19007 89
all 19008
imp 19009 89
imp 19010 268
imp 229 19011
all 19012
imp 635 89
imp 19013 19014
imp 19015 89
imp 19016 89
imp 229 19017
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
* 5 168
= 216 19023
imp 19024 89
all 19025
imp 19026 89
* 17 283
= 59 19028
imp 19029 89
all 19030
imp 19031 89
imp 18940 19032
imp 229 19033
all 19034
= 113 19023
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
imp 19035 19040
imp 19041 89
imp 19042 89
imp 19027 19043
imp 19044 89
spec 19020 18307 2057
spec 235 6 3412
mp 229 19047 2057
spec 220 5 2057
mp 2408 19048 19049
mp 19027 2057 19050
imp 18885 89
= 70 112
imp 19053 89
all 19054
imp 19055 89
= 70 148
imp 19057 89
all 19058
imp 19059 89
imp 19056 19060
spec 249 1 2057
spec 248 5 19062
spec 19061 168 19063
imp 363 416
imp 229 19065
spec 19066 1 2057
mp 229 19067 2057
spec 251 17 16392
spec 209 168 13915
mp 18940 19070 2057
mp 19052 19071 2057
mp 287 19069 19072
mp 264 19068 19073
mp 268 19064 19074
mp 19032 2057 19075
intro 19076
= 64 19023
spec 19030 5 2057
= 5696 19028
subst 1066 1 168 2057 2716
* 1 283
= 288 19082
spec 66 168 2057
spec 19083 5 19084
subst 19080 168 1 19081 19085
mp 19078 19079 19086
intro 19087
mp 19032 2057 19088
intro 19089
mp 19052 19077 19090
intro 19091
dne 19092
intro 19093
intro 19094
gen 19095
mp 19035 2057 19096
= 8 19023
imp 19098 89
all 19099
imp 19100 89
spec 7089 1 7090
spec 14073 18307 19102
mp 121 19103 2057
spec 259 1 2057
spec 258 6 19105
mp 2408 19106 19049
mp 19101 19104 19107
mp 19039 19097 19108
intro 19109
mp 19042 19051 19110
intro 19111
mp 19045 19046 19112
intro 19113
intro 19114
mp 121 2057 2057
intro 19116
intro 19117
mp 273 2057 19118
intro 19119
dne 19120
mp 121 19115 19121
intro 19122
mp 271 2057 2057
intro 19124
intro 19125
mp 273 2057 19126
intro 19127
dne 19128
mp 271 19123 19129
intro 19130
mp 274 2057 2057
intro 19132
intro 19133
mp 276 2057 19134
intro 19135
dne 19136
mp 274 19131 19137
intro 19138
mp 276 2057 12679
intro 19140
dne 19141
mp 229 19139 19142
intro 19143
mp 277 19144 2057
mp 19022 2057 19145
intro 19146
gen 19147
mp 279 2057 19148
intro 19149
dne 19150
intro 19151
gen 19152
mp 18953 19006 19153
gen 19154
mp 282 18936 19155
intro 19156
+ 14590 1
= 19158 69
imp 19159 89
all 19160
imp 19161 89
= 25 14590
imp 19163 89
all 19164
imp 19165 89
= 113 15397
imp 19167 89
all 19168
imp 19169 89
+ 15397 1
= 19171 5
imp 19172 89
all 19173
imp 19174 89
imp 19175 121
imp 19170 19176
spec 14074 14587 14075
spec 19177 59 19178
= 5 14587
spec 13922 14587 13923
= 1 14590
refl 14587
law 19183
subst 19182 14587 5 4114 19184
mp 19180 19181 19185
mp 19166 19179 19186
= 19171 148
imp 19188 89
all 19189
imp 19190 89
imp 229 19191
imp 16210 19192
= 147 731
imp 19194 89
all 19195
imp 19196 89
imp 108 19197
imp 7189 19198
all 19199
= 11783 148
imp 19201 89
all 19202
imp 19203 89
imp 108 19204
imp 12000 19205
all 19206
all 19207
spec 157 5 2057
spec 19208 5 19209
spec 19200 51 19210
spec 19193 1 19211
mp 10899 19212 10901
mp 229 19213 2057
mp 19162 19187 19214
intro 19215
gen 19216
gen 19217
mp 260 19157 19218
intro 19219
+ 4408 1
= 19221 10943
imp 19222 89
all 19223
imp 19224 89
= 4463 18
imp 19226 89
all 19227
imp 19228 89
imp 19229 14071
all 19230
spec 166 5 2057
spec 19231 1 19232
spec 164 51 19233
= 169 10943
imp 19235 89
all 19236
imp 19237 89
= 19221 168
imp 19239 89
all 19240
imp 19241 89
+ 4413 1
= 19243 283
imp 19244 89
all 19245
imp 19246 89
= 19243 5
imp 19248 89
all 19249
imp 19250 89
imp 5280 19251
imp 19247 19252
+ 4450 1
= 19254 17
imp 19255 89
all 19256
imp 19257 89
= 19254 5
imp 19259 89
all 19260
imp 19261 89
imp 108 19262
imp 19258 19263
all 19264
spec 125 10943 2057
spec 19265 6 19266
spec 19253 7002 19267
= 10943 6
imp 17118 19251
spec 110 10943 2057
spec 19270 6 19271
subst 18885 6 8282 17131 18887
subst 17118 8282 6 19273 17116
mp 19269 19272 19274
mp 19242 19268 19275
= 7 10943
imp 19277 89
all 19278
imp 19279 89
imp 186 5280
imp 12016 19281
spec 5293 193 5294
spec 19282 7002 19283
mp 173 19284 2057
= 193 7002
imp 10940 186
spec 110 193 2057
spec 19287 7002 19288
subst 10944 7002 216 10942 10957
subst 10940 216 7002 19290 10959
mp 19286 19289 19291
mp 19280 19285 19292
mp 19238 19276 19293
mp 19225 19234 19294
intro 19295
gen 19296
gen 19297
mp 253 19220 19298
intro 19299
= 2468 348
imp 19301 89
all 19302
imp 19303 89
* 112 64
= 19305 69
spec 19302 64 2057
* 127 15216
= 19308 1
* 238 5
* 731 17
= 19311 5696
refl 19310
law 19313
subst 19312 238 17 2057 19314
= 1 19311
spec 4329 5 4335
subst 19316 19310 19305 19317 19314
subst 19309 19310 69 19315 19318
mp 19306 19307 19319
intro 19320
mp 19304 2057 19321
intro 19322
gen 19323
mp 241 2057 19324
intro 19325
dne 19326
intro 19327
gen 19328
gen 19329
gen 19330
mp 250 19300 19331
intro 19332
+ 6892 1
= 19334 69
imp 19335 89
all 19336
imp 19337 89
= 216 6892
imp 19339 89
all 19340
imp 19341 89
= 19334 5
imp 19343 89
all 19344
imp 19345 89
imp 19346 229
imp 19342 19347
spec 2413 6892 2414
spec 19348 59 19349
= 51 6892
imp 7292 229
spec 110 51 2057
spec 19352 6892 19353
= 1 6892
refl 6892
law 19356
subst 19355 6892 51 6975 19357
mp 19351 19354 19358
mp 19342 19350 19359
= 19334 148
imp 19361 89
all 19362
imp 19363 89
imp 229 19364
imp 493 19365
= 14130 731
imp 19367 89
all 19368
imp 19369 89
imp 108 19370
imp 359 19371
all 19372
spec 14145 5 14146
spec 19373 51 19374
spec 19366 1 19375
mp 225 19376 2057
mp 229 19377 2057
mp 19338 19360 19378
intro 19379
intro 19380
gen 19381
gen 19382
mp 237 19333 19383
intro 19384
gen 2421
mp 221 19385 19386
intro 19387
spec 5293 1 5294
spec 16165 5 19389
spec 6322 1 6323
mp 108 19391 2057
mp 187 19392 2057
mp 186 19390 19393
mp 204 19394 2057
mp 7025 7026 19395
intro 19396
dne 19397
intro 19398
intro 19399
gen 19400
gen 19401
mp 215 19388 19402
intro 19403
mp 192 18622 2057
spec 1350 1 2057
+ 561 5
= 19407 1
= 1 133
refl 135
law 19410
subst 19409 135 17 2057 19411
subst 769 17 135 19412 2432
= 19407 128
+ 51 4409
+ 112 193
+ 127 6
= 1 19417
= 19417 1
+ 127 8282
= 19420 1
+ 51 4462
= 19422 216
spec 14974 1 14975
refl 4441
law 19425
subst 19423 113 4409 19424 19426
+ 127 216
+ 51 128
= 19428 19429
spec 14986 51 14987
spec 19430 1 19431
subst 19421 4441 19415 19427 19432
= 19417 128
refl 19416
law 19435
subst 19434 193 216 10959 19436
subst 19419 4440 19415 19433 19437
subst 19418 19416 19415 19438 19436
+ 4385 1
+ 4438 5
= 19441 1
+ 4438 1
= 19443 19429
spec 16559 112 16560
spec 19444 1 19445
subst 19442 4441 19415 19427 19446
= 19407 13
refl 665
law 19449
subst 19448 283 4385 15571 19450
subst 19408 19440 19415 19447 19451
subst 19408 19415 19416 19439 19452
subst 19414 193 5 17867 19453
subst 19408 135 17 19413 19454
mp 7497 19406 19455
intro 19456
mp 1352 2057 19457
intro 19458
gen 19459
mp 196 19405 19460
intro 19461
dne 19462
mp 7500 2057 19463
intro 19464
= 112 113
subst 19466 0 1 3261 4153
subst 2815 25 5 2057 19467
mp 37 2057 19468
intro 19469
dne 19470
mp 7500 2057 19471
intro 19472
mp 192 19465 19473
intro 19474
dne 19475
mp 7500 2057 19476
intro 19477
gen 19478
mp 107 2057 19479
intro 19480
dne 19481
intro 19482
intro 19483
gen 19484
gen 19485
mp 211 19404 19486
intro 19487
imp 186 89
= 8 168
imp 19490 89
all 19491
imp 19492 89
imp 19489 19493
all 19494
imp 206 19495
all 19496
imp 97 89
imp 19498 18957
all 19499
ind 206
mp 97 2057 2420
intro 19502
dne 19503
intro 19504
gen 19505
mp 19500 19501 19506
= 25 283
imp 19508 89
all 19509
imp 19510 89
spec 175 1 2057
spec 174 17 19512
imp 19014 363
spec 19514 1 2057
imp 635 11980
spec 175 17 2057
spec 19516 1 19517
mp 121 19518 2057
subst 5290 193 5 17867 19519
mp 7500 2057 19520
intro 19521
mp 272 19515 19522
mp 264 19513 19523
subst 19010 193 5 17867 19524
mp 19511 2057 19525
intro 19526
gen 19527
mp 196 19405 19528
intro 19529
dne 19530
mp 19493 2057 19531
intro 19532
spec 97 6 2057
subst 18940 0 1 3261 19534
mp 19493 2057 19535
intro 19536
mp 192 19533 19537
intro 19538
dne 19539
intro 19540
gen 19541
intro 19542
gen 19543
mp 19497 19507 19544
mp 207 19488 19545
intro 19546
= 193 0
imp 19548 89
= 6 193
imp 19550 89
all 19551
imp 19552 89
imp 19549 19553
imp 198 19554
all 19555
= 0 0
imp 19557 89
= 0 193
imp 19559 89
all 19560
imp 19561 89
imp 19558 19562
ind 198
mp 19557 2057 2651
intro 19565
dne 19566
intro 19567
mp 19563 19564 19568
= 193 193
spec 19551 1 2057
mp 19570 19571 10961
intro 19572
intro 19573
intro 19574
gen 19575
mp 19556 19569 19576
mp 199 19547 19577
intro 19578
mp 186 19390 2057
spec 110 1 2057
spec 109 5 19581
subst 2004 5 1 2057 3410
mp 1066 19582 19583
mp 204 19580 19584
mp 7025 7026 19585
intro 19586
intro 19587
gen 19588
gen 19589
mp 190 19579 19590
intro 19591
nz 1
law 19593
+ 5 193
= 19595 10947
+ 1 6
= 19597 6984
= 6 0
imp 19598 19599
+ 1 168
= 19601 13
= 168 5
imp 19602 19603
all 19604
spec 46 193 2057
spec 19605 0 19606
spec 19600 5 19607
+ 17 6
= 19609 1
= 1 4146
refl 10947
law 19612
subst 19611 10947 5 17121 19613
subst 17100 5 10947 19614 2057
+ 17 8282
= 19616 1
+ 17 216
= 19618 17109
spec 14828 51 14829
spec 19619 1 19620
subst 19617 16027 17097 17107 19621
= 19609 25
refl 19595
law 19624
subst 19623 193 216 10959 19625
subst 19610 16026 17097 19622 19626
subst 19610 17097 7 17136 19627
subst 19610 7 10947 19615 19628
mp 19596 19608 19629
mp 19548 19594 19630
mp 89 2057 19631
intro 19632
gen 19633
mp 179 2057 19634
intro 19635
dne 19636
intro 19637
gen 19638
mp 182 19592 19639
intro 19640
spec 12014 1 2057
= 8570 193
= 1 135
refl 25
law 19645
subst 19644 25 5 2057 19646
subst 2004 5 25 19647 3410
= 8570 1
+ 51 42
s 25
= 1 8571
= 8571 1
+ 42 51
+ 5 112
+ 19655 51
= 19656 1
+ 1 4383
spec 16028 17 16030
+ 1 4408
+ 5 4413
= 19661 8
refl 19660
law 19663
subst 19662 4408 4383 4412 19664
+ 19655 1
= 19666 14826
spec 22 17 10558
spec 19667 51 19668
subst 19657 19660 19658 19665 19669
subst 19657 19658 19650 19659 19670
s 42
= 1 19656
+ 42 0
s 19674
+ 19655 0
s 19676
= 19677 193
add0 42
law 19679
refl 19675
law 19681
subst 19678 19674 42 19680 19682
addS 42 0
law 19684
subst 19657 19675 19672 19683 19685
refl 19654
law 19687
subst 19673 19654 19672 19686 19688
= 8571 193
spec 4410 1 4411
refl 19651
law 19692
subst 19690 25 42 19691 19693
subst 19653 19672 19654 19689 19694
subst 19653 19654 19650 19671 19695
subst 19652 19651 19650 19696 19693
+ 4385 5
= 19698 1
+ 51 135
= 19700 216
refl 17109
law 19702
subst 19701 25 42 19691 19703
= 19440 4441
spec 16559 17 16560
spec 19705 1 19706
subst 19699 17109 19650 19704 19707
= 8570 13
refl 169
law 19710
subst 19709 168 4383 4428 19711
subst 19649 17108 19650 19708 19712
subst 19649 19650 19651 19697 19713
subst 19643 25 5 19648 19714
mp 170 19642 19715
intro 19716
mp 12016 2057 19717
intro 19718
gen 19719
mp 107 2057 19720
intro 19721
dne 19722
intro 19723
gen 19724
gen 19725
mp 176 19641 19726
intro 19727
spec 130 1 2057
+ 113 5
= 19730 18
= 4463 113
= 4462 112
imp 19732 19733
= 12219 8
= 12218 5
imp 19735 19736
all 19737
spec 40 113 2057
spec 19738 17 19739
spec 19734 5 19740
+ 4462 17
= 19742 1
+ 1 19655
+ 133 5
= 1 19745
= 19745 1
+ 4378 5
= 19748 1
+ 5 4409
spec 32 112 14844
+ 17 4462
= 19752 25
refl 14826
law 19754
subst 19753 113 4409 19424 19755
+ 4378 1
+ 17 128
= 19757 19758
spec 14495 112 14496
spec 19759 1 19760
subst 19749 14826 19750 19756 19761
subst 19749 19750 19744 19751 19762
= 19745 13
spec 14974 5 14975
refl 159
law 19766
subst 19764 135 19655 19765 19767
subst 19747 19666 19744 19763 19768
subst 19746 159 19744 19769 19767
+ 4409 5
+ 5 127
+ 19772 17
= 19773 1
+ 1 135
+ 5 133
= 19776 8
refl 19775
law 19778
subst 19777 135 19655 19765 19779
+ 19772 1
= 19781 4444
spec 22 112 10558
spec 19782 5 19783
subst 19774 19775 19744 19780 19784
= 19742 42
refl 19730
law 19787
subst 19786 113 4409 19424 19788
subst 19743 19771 19744 19785 19789
subst 19743 19744 159 19770 19790
subst 19743 159 18 2057 19791
mp 19731 19741 19792
mp 114 19729 19793
intro 19794
mp 132 2057 19795
intro 19796
gen 19797
mp 162 2057 19798
intro 19799
dne 19800
intro 19801
gen 19802
gen 19803
gen 19804
mp 167 19728 19805
intro 19806
= 2794 146
imp 19808 89
all 19809
imp 19810 89
= 2086 1825
imp 19812 89
all 19813
imp 19814 89
+ 6922 2468
+ 1825 19816
= 19817 146
spec 19813 19816 2057
+ 5852 64
+ 2085 19820
= 19821 1327
= 1 14382
refl 475
law 19824
subst 19823 475 127 2057 19825
subst 2351 127 475 19826 12135
* 14382 5
+ 5852 19828
+ 2085 19829
* 14382 1
= 19830 19831
= 1 4462
refl 113
law 19834
subst 19833 113 17 2057 19835
subst 769 17 113 19836 2432
= 19830 1
+ 6922 1586
+ 3389 19839
+ 64 19840
* 475 113
* 14382 4462
= 1 19843
= 19843 1
+ 5 364
* 19846 4409
+ 17 512
* 19848 19772
= 19849 1
+ 64 6922
+ 3389 1586
+ 19851 19852
+ 15216 5852
+ 1625 5773
+ 19854 19855
= 19856 1
+ 6922 19852
+ 64 19858
+ 5852 19855
+ 15216 19860
= 19861 15234
+ 5852 14465
+ 1625 16544
= 19863 19864
spec 17542 3389 17543
spec 19865 1586 19866
refl 19859
law 19868
subst 19862 19858 19840 19867 19869
+ 19854 1
+ 15216 16544
= 19871 19872
spec 15344 6922 15345
spec 19873 19852 19874
subst 19857 19859 19841 19870 19875
* 5 4409
* 364 4409
+ 19877 19878
* 17 19772
* 512 19772
+ 19880 19881
= 19882 1
+ 19851 19878
+ 19854 19881
= 19885 19871
= 19881 1
+ 3466 1825
+ 2520 2085
= 19889 1
+ 3389 1825
+ 1625 2085
= 19892 14465
refl 19891
law 19894
subst 19893 1825 1586 2249 19895
+ 1 2085
= 19889 19897
refl 19888
law 19899
subst 19898 3466 3389 15056 19900
subst 19890 19891 19852 19896 19901
* 512 8
+ 2520 1084
= 19903 19904
* 519 8
+ 2121 2281
= 19906 19907
all 19908
spec 74 364 2057
spec 19909 1 19910
spec 19905 112 19911
subst 19887 19888 19852 19902 19912
refl 19884
law 19914
subst 19886 19878 19852 19913 19915
+ 1 19881
= 19882 19917
= 19880 1
+ 59 6922
+ 69 5852
= 19921 17381
refl 19920
law 19923
subst 19922 59 64 16604 19924
spec 14604 1 14605
spec 72 112 19926
subst 19919 19920 19851 19925 19927
refl 19879
law 19929
subst 19918 19877 19851 19928 19930
subst 19883 19884 19853 19916 19931
* 19848 1
+ 70 1084
= 19933 19934
* 135 1
+ 238 59
= 19936 19937
all 19938
spec 80 5 2057
spec 19939 364 19940
spec 19935 4409 19941
subst 19850 19879 19853 19932 19942
subst 19850 19853 19841 19876 19943
* 19846 113
* 19848 4462
= 19946 19933
refl 19945
law 19948
subst 19947 113 4409 19424 19949
* 1 4462
= 19843 19951
spec 14696 5 14697
refl 19842
law 19954
subst 19952 475 19846 19953 19955
subst 19845 19945 19847 19950 19956
subst 19845 19847 19841 19944 19957
subst 19844 19842 19841 19958 19955
+ 3389 6922
+ 64 19960
+ 1586 19961
+ 1625 5852
+ 15216 19963
+ 5773 19964
= 19965 1
+ 1586 19960
+ 64 19967
+ 5773 19963
+ 15216 19969
= 19970 15234
= 19969 1
+ 1586 6922
+ 3389 19973
+ 5773 5852
+ 1625 19975
= 19976 14465
+ 5773 1
+ 1 5773
= 19978 19979
spec 15 1586 2057
spec 19980 6922 19981
refl 19974
law 19983
subst 19977 19973 19839 19982 19984
+ 5773 14465
+ 1625 19978
= 19986 19987
+ 5800 8
+ 5800 1
+ 5 19990
= 19989 19991
all 19992
spec 34 1586 2057
spec 19993 3389 19994
spec 19988 6922 19995
subst 19972 19974 19840 19985 19996
refl 19968
law 19998
subst 19971 19967 19840 19997 19999
+ 5773 15234
+ 15216 19978
= 20001 20002
spec 19993 64 19994
spec 20003 19960 20004
subst 19966 19968 19841 20000 20005
* 475 1
+ 6922 20007
+ 1586 20008
+ 5773 19829
= 20010 19978
= 19829 1
+ 64 3389
+ 6922 20013
+ 15216 1625
+ 5852 20015
= 20016 1
+ 6922 3389
+ 64 20018
+ 5852 1625
+ 15216 20020
= 20021 15234
spec 17382 3389 17383
refl 20019
law 20024
subst 20022 20018 19960 20023 20025
+ 5852 15234
= 20027 19872
spec 17542 64 17543
spec 20028 3389 20029
subst 20017 20019 19961 20026 20030
= 19829 16544
= 19828 1
* 19846 1
* 19848 5
= 20035 1
+ 59 3466
+ 69 2520
= 20038 1
+ 64 3466
+ 15216 2520
= 20041 15234
refl 20040
law 20043
subst 20042 3466 3389 15056 20044
= 20038 15060
refl 20037
law 20047
subst 20046 59 64 16604 20048
subst 20039 20040 20013 20045 20049
spec 19935 1 19941
subst 20036 20037 20013 20050 20051
= 19828 64
refl 20007
law 20054
subst 20053 475 19846 19953 20055
subst 20033 20034 20013 20052 20056
refl 20008
law 20058
subst 20032 20007 20013 20057 20059
subst 20012 20014 19961 20031 20060
refl 20009
law 20062
subst 20011 20008 19961 20061 20063
+ 1 19829
= 19830 20065
+ 1825 20008
refl 20067
law 20068
subst 20066 1825 1586 2249 20069
subst 19838 20009 19962 20064 20070
subst 19838 19962 19841 20006 20071
subst 19838 19841 19842 19959 20072
subst 19832 113 17 19837 20073
subst 19822 475 127 19827 20074
mp 19818 19819 20075
intro 20076
mp 19815 2057 20077
intro 20078
gen 20079
mp 116 2057 20080
intro 20081
dne 20082
mp 19811 2057 20083
intro 20084
gen 20085
mp 131 2057 20086
intro 20087
dne 20088
intro 20089
intro 20090
gen 20091
gen 20092
gen 20093
gen 20094
mp 158 19807 20095
intro 20096
+ 4375 1
= 20098 133
imp 20099 89
all 20100
imp 20101 89
+ 1828 1
= 20103 4375
imp 20104 89
all 20105
imp 20106 89
+ 4375 8
= 20108 133
spec 20105 8 2057
+ 1828 18
= 20111 4409
+ 14382 1
= 20111 20113
= 20111 1
+ 5 4435
+ 1 20116
+ 475 113
+ 14382 4462
= 1 20119
= 20119 1
+ 19846 4409
+ 19848 19772
= 20123 1
+ 1 4435
+ 5 20125
spec 32 4435 14844
+ 364 4409
+ 5 20128
+ 512 19772
+ 17 20130
= 20131 25
= 20130 1
+ 1 4375
+ 5 1828
= 20135 8
spec 14696 112 14697
refl 20134
law 20138
subst 20136 4375 4435 20137 20139
+ 519 8
+ 5 3103
= 20141 20142
all 20143
spec 34 364 2057
spec 20144 1 20145
spec 4400 112 20146
subst 20133 20134 20125 20140 20147
refl 20129
law 20149
subst 20132 20128 20125 20148 20150
+ 19848 1
+ 17 3016
= 20152 20153
spec 14495 364 14496
spec 20154 4409 20155
subst 20124 20129 20126 20151 20156
subst 20124 20126 20117 20127 20157
+ 19846 113
+ 19848 4462
= 20160 20152
refl 20159
law 20162
subst 20161 113 4409 19424 20163
+ 1 4462
= 20119 20165
refl 20118
law 20167
subst 20166 475 19846 19953 20168
subst 20121 20159 20122 20164 20169
subst 20121 20122 20117 20158 20170
subst 20120 20118 20117 20171 20168
+ 4435 13
+ 127 512
+ 20174 14545
= 20175 1
+ 1 19846
+ 112 20177
+ 5 19848
+ 127 20179
= 20180 1
+ 112 19846
+ 1 20182
+ 127 19848
+ 5 20184
= 20185 8
+ 127 25
= 20187 19758
spec 14986 5 14987
spec 20188 364 20189
refl 20183
law 20191
subst 20186 20182 20116 20190 20192
spec 4445 19846 14994
subst 20181 20183 20117 20193 20194
+ 364 13
+ 112 20196
+ 512 14545
+ 127 20198
= 20199 128
= 20198 1
+ 1 475
+ 5 14382
= 20203 8
refl 20202
law 20205
subst 20204 475 19846 19953 20206
spec 4400 5 20146
subst 20201 20202 20177 20207 20208
refl 20197
law 20210
subst 20200 20196 20177 20209 20211
+ 20174 1
+ 127 3016
= 20213 20214
+ 475 1
= 20216 14983
all 20217
spec 23 112 2057
spec 20218 364 20219
spec 20215 13 20220
subst 20176 20197 20178 20212 20221
subst 20176 20178 20117 20195 20222
+ 4435 8
+ 20174 18
= 20225 20213
refl 20224
law 20227
subst 20226 8 13 14786 20228
+ 1 18
= 20111 20230
refl 20108
law 20232
subst 20231 4375 4435 20137 20233
subst 20115 20224 20173 20229 20234
subst 20115 20173 20117 20223 20235
subst 20115 20117 20118 20172 20236
subst 20114 113 17 19837 20237
subst 20112 475 127 19827 20238
mp 20109 20110 20239
intro 20240
mp 20107 2057 20241
intro 20242
gen 20243
mp 116 2057 20244
intro 20245
dne 20246
mp 20102 2057 20247
intro 20248
gen 20249
mp 131 2057 20250
intro 20251
dne 20252
intro 20253
intro 20254
gen 20255
gen 20256
gen 20257
gen 20258
mp 145 20097 20259
intro 20260
= 4443 17
spec 11998 8 2057
+ 364 18
= 20264 1
= 20264 13
= 1 12218
subst 20267 4462 112 2057 12340
subst 2022 112 4462 20268 10521
+ 1 19772
+ 12218 5
= 1 20271
= 20271 1
+ 12516 5
= 20274 1
+ 5 12123
spec 32 127 14844
+ 17 475
= 20278 25
spec 2242 1 2243
refl 4444
law 20281
subst 20279 128 12123 20280 20282
+ 12516 1
+ 17 2240
= 20284 20285
spec 14495 127 14496
spec 20286 1 20287
subst 20275 4444 20276 20283 20288
subst 20275 20276 20270 20277 20289
= 20271 13
spec 2242 5 2243
refl 4463
law 20293
subst 20291 4462 19772 20292 20294
subst 20273 19781 20270 20290 20295
subst 20272 4463 20270 20296 20294
+ 127 13
+ 364 14545
= 20299 1
+ 5 12218
= 20301 8
refl 20165
law 20303
subst 20302 4462 19772 20292 20304
spec 4401 1 4402
spec 14985 5 20306
subst 20300 20165 20270 20305 20307
= 20264 2240
refl 4443
law 20310
subst 20309 8 13 14786 20311
subst 20265 20298 20270 20308 20312
subst 20265 20270 4463 20297 20313
subst 20266 4462 112 20269 20314
subst 20265 113 17 19837 20315
mp 20262 20263 20316
intro 20317
mp 12000 2057 20318
intro 20319
gen 20320
mp 116 2057 20321
intro 20322
dne 20323
mp 14071 2057 20324
intro 20325
gen 20326
mp 116 2057 20327
intro 20328
dne 20329
intro 20330
intro 20331
gen 20332
gen 20333
gen 20334
mp 126 20261 20335
intro 20336
= 10947 1
spec 106 0 2057
= 4146 1
subst 20340 5 1 2057 17121
mp 20338 20339 20341
intro 20342
intro 20343
gen 20344
gen 20345
mp 111 20337 20346
intro 20347
= 7002 193
spec 100 51 2057
subst 10945 216 193 10962 10942
mp 20349 20350 20351
intro 20352
gen 20353
mp 103 20348 20354
intro 20355
spec 95 1 2057
mp 3 20357 11858
intro 20358
gen 20359
mp 98 20356 20360
intro 20361
= 6984 1
spec 90 0 2057
mp 20363 20364 10840
intro 20365
gen 20366
mp 93 20362 20367
intro 20368
* 69 193
* 5 193
* 17 20371
= 20370 20372
imp 84 20373
all 20374
* 59 0
* 1 0
* 5 20377
= 20376 20378
ind 84
* 69 0
= 20381 1
* 5 0
= 7115 70
= 1 20383
mul0 1
law 20386
refl 20377
law 20388
subst 20385 20377 0 20387 20389
refl 20383
law 20391
subst 20384 0 20377 20390 20392
= 1 7115
mul0 5
law 20395
subst 20394 20383 0 20396 20392
subst 2400 20383 20378 20393 20397
mul0 59
law 20399
subst 20382 0 20378 20398 20400
mp 20379 20380 20401
* 348 6
= 20403 1
+ 82 69
* 348 5
+ 20406 348
= 20407 1
+ 83 69
+ 17790 348
= 20410 1
+ 59 5
* 17 20412
+ 69 17
* 112 20414
= 20415 238
* 17 6
= 1 20417
mulS 5 1
law 20419
refl 20371
law 20421
subst 20418 20371 20412 20420 20422
refl 20413
law 20424
subst 20416 20412 20371 20423 20425
= 1 20415
* 112 783
+ 17790 238
= 20428 20429
spec 15410 59 15411
spec 20430 5 20431
subst 20427 20413 20409 20432 20425
subst 20411 20413 20372 20426 20433
= 20407 16902
refl 20405
law 20436
subst 20435 82 83 2057 20437
subst 20408 20409 20372 20434 20438
mulS 69 1
law 20440
subst 20404 20405 20372 20439 20441
intro 20442
gen 20443
mp 20375 20402 20444
gen 20445
gen 20446
mp 87 20369 20447
intro 20448
* 8234 5
= 20450 1
* 1 18
* 5 8234
= 20453 1
+ 5696 64
+ 6922 15216
= 20456 1
+ 70 64
+ 148 15216
= 20459 1935
spec 66 1 2057
spec 65 5 20461
refl 20458
law 20463
subst 20460 64 59 20462 20464
+ 1 15216
= 20456 20466
spec 65 17 20461
refl 20455
law 20469
subst 20467 5696 70 20468 20470
subst 20457 20458 77 20465 20471
* 5 113
+ 6922 59
= 20473 20474
spec 73 17 14640
spec 20475 5 20476
subst 20454 20455 77 20472 20477
* 8234 1
* 1 8234
= 20479 20480
spec 66 18 2057
spec 20481 1 20482
subst 20451 20452 77 20478 20483
gen 20484
gen 20485
gen 20486
mp 81 20449 20487
intro 20488
* 17 19595
* 17 193
+ 69 20491
= 20490 20492
imp 72 20493
all 20494
* 5 6984
+ 59 20383
= 20496 20497
ind 72
* 17 10947
= 20500 1
= 69 1
+ 59 0
+ 69 0
= 20504 783
refl 20503
law 20506
subst 20505 0 20383 20397 20507
= 1 20504
add0 59
law 20510
subst 20509 20503 59 20511 20507
subst 20502 20503 20497 20508 20512
= 20500 70
refl 20496
law 20515
subst 20514 6984 1 10840 20516
subst 20501 59 20497 20513 20517
mp 20498 20499 20518
* 112 19609
= 20520 1
* 17 9
s 18
* 112 20523
= 20524 1
+ 68 17
* 112 18
+ 20527 112
= 20528 1
+ 71 17
+ 348 148
+ 20531 112
= 20532 1
+ 70 17
+ 69 20534
+ 148 112
+ 348 20536
= 20537 757
* 112 6
= 1 20539
mulS 17 1
law 20541
refl 20491
law 20543
subst 20540 20491 20534 20542 20544
refl 20535
law 20546
subst 20538 20534 20491 20545 20547
+ 20531 1
+ 348 1935
= 20549 20550
+ 2779 1
+ 721 8
= 20552 20553
all 20554
spec 23 69 2057
spec 20555 70 20556
spec 20551 17 20557
subst 20533 20535 20492 20548 20558
= 20528 4409
refl 20526
law 20561
subst 20560 68 71 2057 20562
subst 20529 20530 20492 20559 20563
mulS 17 8
law 20565
subst 20525 20526 20492 20564 20566
= 20520 238
addS 5 1
law 20569
refl 20490
law 20571
subst 20568 19595 9 20570 20572
subst 20521 20522 20492 20567 20573
intro 20574
gen 20575
mp 20495 20519 20576
gen 20577
gen 20578
mp 75 20489 20579
intro 20580
= 20371 18643
imp 65 20582
all 20583
= 20377 48
ind 65
= 20383 1
= 1 11861
spec 49 1 2057
refl 48
law 20590
subst 20588 48 0 20589 20591
subst 20587 0 48 20592 20387
mp 20585 20586 20593
= 20417 1
= 20414 1
+ 64 5
* 6 17
= 1 20598
spec 62 1 2057
spec 61 5 20600
refl 18643
law 20602
subst 20599 18643 20597 20601 20603
= 20414 42
refl 20412
law 20606
subst 20605 59 64 2057 20607
subst 20596 20597 18643 20604 20608
subst 20595 20412 18643 20609 20420
intro 20610
gen 20611
mp 20584 20594 20612
gen 20613
mp 67 20581 20614
intro 20615
* 6 193
+ 20371 193
= 20617 20618
imp 61 20619
all 20620
+ 20377 0
= 18766 20622
ind 61
= 18770 1
+ 20383 0
= 1 20626
add0 20377
law 20628
refl 20622
law 20630
subst 20627 20622 20377 20629 20631
subst 2400 20377 20622 20632 20390
subst 20625 0 20622 20633 18774
mp 20623 20624 20634
* 168 6
= 20636 1
+ 12029 168
= 20638 1
+ 60 6
+ 69 5
+ 20641 168
= 20642 1
+ 60 5
s 20644
+ 20641 17
s 20646
= 20647 1
+ 20412 1
s 20649
+ 20414 5
s 20651
= 20652 1
+ 20412 193
+ 20414 6
= 20655 19597
refl 20654
law 20657
subst 20656 20412 20371 20423 20658
= 1 20655
addS 20412 1
law 20661
subst 20660 20654 20650 20662 20658
subst 20653 20654 20618 20659 20663
= 20647 193
+ 20641 1
+ 783 5
= 20666 20667
+ 445 1
+ 757 5
= 20669 20670
all 20671
spec 29 59 2057
spec 20672 1 20673
spec 20668 5 20674
refl 20645
law 20676
subst 20665 20644 20649 20675 20677
subst 20648 20650 20618 20664 20678
addS 60 5
law 20680
subst 20643 20645 20618 20679 20681
= 20638 19601
subst 20683 58 60 2057 18894
subst 20639 20640 20618 20682 20684
mulS 6 1
law 20686
subst 20637 18892 20618 20685 20687
intro 20688
gen 20689
mp 20621 20635 20690
gen 20691
mp 63 20616 20692
intro 20693
* 51 193
= 20695 193
imp 56 20696
all 20697
* 51 0
= 20699 0
ind 56
mul0 51
law 20702
mp 20700 20701 20703
* 51 6
= 20705 1
+ 55 51
+ 1042 51
= 20708 1
+ 55 0
s 20710
+ 1042 0
s 20712
= 20713 1
s 55
= 1455 193
refl 20715
law 20717
subst 20716 55 1 2057 20718
= 20713 193
add0 55
law 20721
refl 20711
law 20723
subst 20720 20710 55 20722 20724
subst 20714 20715 193 20719 20725
addS 55 0
law 20727
subst 20709 20711 193 20726 20728
mulS 51 1
law 20730
subst 20706 20707 193 20729 20731
intro 20732
gen 20733
mp 20698 20704 20734
mp 57 20694 20735
intro 20736
= 14587 1
+ 20377 1
+ 20383 5
= 20740 1
= 20740 13
refl 20739
law 20743
subst 20742 20377 0 20387 20744
subst 20741 2 1 11858 20745
mulS 1 0
law 20747
subst 20738 20739 1 20746 20748
gen 20749
mp 54 20737 20750
intro 20751
* 0 193
= 20753 0
imp 49 20754
all 20755
= 1074 0
ind 49
mp 20757 20758 10843
* 0 6
= 20760 1
+ 48 0
+ 11861 0
= 20763 1
add0 48
law 20765
subst 20764 48 0 2057 20766
mulS 0 1
law 20768
subst 20761 20762 0 20767 20769
intro 20770
gen 20771
mp 20756 20759 20772
mp 50 20752 20773
intro 20774
= 113 25
imp 20776 2477
= 128 8
imp 20778 2547
all 20779
spec 40 17 2057
spec 20780 5 20781
spec 20777 1 20782
= 135 1
= 19655 1
spec 14 5 10941
subst 20785 13 8 20786 2057
subst 20784 42 8 20787 19691
mp 36 20783 20788
intro 20789
gen 20790
gen 20791
gen 20792
mp 47 20775 20793
intro 20794
+ 17 193
= 20796 19595
imp 20797 37
imp 38 20798
all 20799
= 10947 6984
imp 20801 104
ind 38
subst 20340 6984 1 10840 2057
subst 738 10947 1 20804 19614
intro 20805
mp 20802 20803 20806
= 19651 9
inj 25 8
law 20809
+ 112 6
= 20811 1
subst 20812 19595 9 20570 2057
= 1 20811
addS 17 1
law 20815
refl 20796
law 20817
subst 20814 20796 19651 20816 20818
subst 19653 20796 9 20813 20819
mp 20808 20810 20820
mp 36 2057 20821
intro 20822
intro 20823
gen 20824
mp 20800 20807 20825
gen 20826
gen 20827
mp 41 20795 20828
intro 20829
+ 112 18
= 20831 1
+ 8234 5
= 20833 1
+ 14545 1
+ 17 112
+ 20836 1
= 20837 15261
spec 14495 17 14496
spec 20838 1 20839
= 20833 13
spec 4410 5 4411
refl 19
law 20843
subst 20841 18 14545 20842 20844
subst 20834 20835 31 20840 20845
= 1 20833
+ 8234 1
= 20848 15260
spec 4465 5 4466
spec 20849 1 20850
subst 20847 19 20 20851 20844
subst 20832 19 31 20846 20852
gen 20853
gen 20854
gen 20855
mp 35 20830 20856
intro 20857
+ 17 13
+ 135 17
= 1 20860
spec 4465 1 4466
spec 14494 5 20862
refl 26
law 20864
subst 20861 26 20859 20863 20865
= 20831 113
refl 20
law 20868
subst 20867 8 13 14786 20869
subst 20832 20859 26 20866 20870
subst 20834 20 26 20871 20851
gen 20872
gen 20873
gen 20874
mp 30 20858 20875
intro 20876
+ 18 193
+ 17 19595
= 20878 20879
imp 21 20880
all 20881
+ 8 0
+ 5 6984
= 20883 20884
ind 21
+ 18 0
= 20887 1
= 18 25
= 1 10947
refl 6984
law 20891
subst 20890 6984 1 10840 20892
refl 8
law 20894
subst 20889 1 6984 20893 20895
add0 8
law 20897
subst 20888 8 20884 20896 20898
mp 20885 20886 20899
+ 8234 6
= 20901 1
s 19
s 20833
= 20904 1
s 20
s 20831
= 20907 1
+ 17 9
+ 112 20523
= 20910 113
= 1 19609
subst 20912 19595 9 20570 19625
refl 20909
law 20914
subst 20911 9 19595 20913 20915
= 1 20910
addS 17 8
law 20918
subst 20917 20909 20906 20919 20915
subst 20908 20909 20879 20916 20920
= 20904 193
refl 20903
law 20923
subst 20922 19 20 2057 20924
subst 20905 20906 20879 20921 20925
addS 18 1
law 20927
subst 20902 20903 20879 20926 20928
intro 20929
gen 20930
mp 20882 20900 20931
gen 20932
gen 20933
mp 24 20877 20934
intro 20935
= 19595 17092
imp 14 20937
all 20938
= 6984 2
ind 14
+ 0 5
= 1 20942
refl 2
law 20944
subst 20943 2 1 11858 20945
subst 20338 1 2 20946 10840
mp 20940 20941 20947
= 20523 1
s 13
= 1 17095
spec 11 1 2057
spec 10 5 20952
subst 20951 17092 20950 20953 17142
= 20523 193
refl 9
law 20956
subst 20955 8 13 2057 20957
subst 20949 20950 17092 20954 20958
subst 19610 9 17092 20959 20570
intro 20960
gen 20961
mp 20939 20948 20962
gen 20963
mp 16 20936 20964
intro 20965
+ 6 193
s 19595
= 20967 20968
imp 10 20969
all 20970
+ 193 0
= 20972 10946
ind 10
+ 6 0
= 20975 1
subst 19550 1 6984 20893 10961
add0 193
law 20978
subst 20976 193 10946 20977 20979
mp 20973 20974 20980
+ 168 6
= 20982 1
s 7
s 17098
= 20985 1
s 9
s 20523
= 20988 193
refl 20987
law 20990
subst 20989 9 19595 20913 20991
= 20985 193
refl 20984
law 20994
subst 20993 7 9 2057 20995
subst 20986 20987 20968 20992 20996
addS 6 1
law 20998
subst 20983 20984 20968 20997 20999
intro 21000
gen 21001
mp 20971 20981 21002
gen 21003
mp 12 20966 21004
intro 21005
+ 0 193
= 21007 193
imp 3 21008
all 21009
+ 0 0
= 21011 0
ind 3
add0 0
law 21014
mp 21012 21013 21015
+ 0 6
= 21017 1
s 2
s 20942
= 21020 193
refl 21019
law 21022
subst 21021 2 1 2057 21023
addS 0 1
law 21025
subst 21018 21019 193 21024 21026
intro 21027
gen 21028
mp 21010 21016 21029
mp 4 21006 21030"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((n5 = 0) → (n10 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((((n5 * n10) + n13) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((n5 = 0) → (n11 = n12)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n11) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = n7)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))) → False)) → False) → False)) → False))))) → (n3 = n2)))))))) → ((((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((((n3 = 0) → (n7 = n8)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n3) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((∀ n9 : Nat, ((((n3 * n9) + n7) = n8) → False)) → False) → False)) → False)) → False)) → False) → False)) → False))))) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n6) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n6) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + (n7 * n13)))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n16 + (n7 * n14)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 * n7)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n15 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → (n9 = (n10 + (n11 * n8)))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n5) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n7) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((n1 + (n0 * n2)) = n3) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((((n0 * n4) + n6) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((n4 = n2) → ((n5 = n1) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (∃ n12 : Nat, ((((n5 = 0) → (n10 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) ∧ (((n5 * n10) + n13) = n12))))) ∧ ((((n5 = 0) → (n11 = n12)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n11) = n12))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12))))))))))))))) → (n6 = n7)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))))))))) → (n3 = n2)))))))) ∧ ((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (∃ n8 : Nat, (((n3 = 0) → (n7 = n8)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n3)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) ∧ (∃ n9 : Nat, (((n3 * n9) + n7) = n8)))))))))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n6) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n6) * n5))) + n11)))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)))) → (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + (n7 * n13)))))) ∧ (((∃ n17 : Nat, (((Nat.succ (n16 + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n16 + (n7 * n14)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 * n7)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n15 * n7)))))))))))))))) → (n9 = (n10 + (n11 * n8)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n5)) ∧ (((∃ n12 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5)))))))))))))) → (∃ n8 : Nat, (((Nat.succ n6) + n8) = n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (((n1 + (n0 * n2)) = n3) → ((((n0 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (((n0 * n4) + n6) = n3))))) → ((((n0 = 0) → (n5 = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = n3))))) → ((n4 = n2) ∧ (n5 = n1)))))))))))))))))))) :=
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
