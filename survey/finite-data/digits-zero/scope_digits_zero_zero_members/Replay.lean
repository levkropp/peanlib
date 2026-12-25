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
= 84 14
imp 85 10
all 86
imp 87 10
* 83 26
s 89
= 84 90
imp 91 10
all 92
imp 93 10
* 2 90
+ 95 82
= 33 96
imp 97 10
all 98
imp 99 10
imp 100 10
imp 94 101
imp 102 10
* 1 26
s 104
= 32 105
imp 106 10
all 107
imp 108 10
* 2 105
+ 110 6
= 33 111
imp 112 10
all 113
imp 114 10
imp 115 10
imp 109 116
imp 117 10
= 3 26
imp 119 10
all 120
imp 121 10
v n9
* 1 123
s 124
= 25 125
imp 126 10
all 127
imp 128 10
v n10
* 2 125
+ 131 14
= 130 132
imp 133 10
all 134
imp 135 10
imp 136 10
imp 129 137
imp 138 10
* 1 33
s 140
= 32 141
imp 142 10
all 143
imp 144 10
* 2 141
+ 146 6
= 40 147
imp 148 10
all 149
imp 150 10
imp 151 10
imp 145 152
imp 153 10
v n5
* 155 14
+ 6 156
s 157
+ 158 2
s 1
* 160 123
s 161
= 159 162
imp 163 10
all 164
imp 165 10
* 2 162
+ 167 157
= 130 168
imp 169 10
all 170
imp 171 10
imp 172 10
imp 166 173
imp 174 10
imp 154 175
imp 139 176
imp 122 177
all 178
all 179
all 180
= 25 155
imp 182 10
all 183
imp 184 10
* 24 26
s 186
= 32 187
imp 188 10
all 189
imp 190 10
* 2 187
+ 192 6
= 33 193
imp 194 10
all 195
imp 196 10
imp 197 10
imp 191 198
imp 199 10
+ 6 2
= 201 0
imp 202 10
all 203
imp 204 10
imp 200 205
imp 185 206
all 207
all 208
imp 181 209
imp 118 210
imp 103 211
imp 88 212
all 213
all 214
all 215
all 216
all 217
all 218
all 219
imp 220 10
imp 81 221
imp 222 10"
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
* 51 512
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 519 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 283 512
s 732
= 7 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 5
= 519 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
= 665 512
imp 747 89
all 748
imp 749 89
v n9
* 283 751
s 752
= 169 753
imp 754 89
all 755
imp 756 89
v n10
* 1 753
+ 759 17
= 758 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 757 765
imp 766 89
* 283 519
s 768
= 7 769
imp 770 89
all 771
imp 772 89
* 1 769
+ 774 5
= 690 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 773 780
imp 781 89
* 364 17
+ 5 783
s 784
+ 785 1
s 283
* 787 751
s 788
= 786 789
imp 790 89
all 791
imp 792 89
* 1 789
+ 794 784
= 758 795
imp 796 89
all 797
imp 798 89
imp 799 89
imp 793 800
imp 801 89
imp 782 802
imp 767 803
imp 750 804
all 805
all 806
all 807
imp 528 264
imp 511 809
all 810
all 811
imp 808 812
imp 746 813
imp 731 814
imp 225 815
all 816
all 817
all 818
all 819
all 820
all 821
all 822
hyp
mp 716 824 824
mp 823 825 824
intro 826
intro 827
* 168 690
s 829
= 7 830
imp 831 89
all 832
imp 833 89
* 1 830
+ 835 5
= 751 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 834 841
imp 842 89
= 169 127
imp 844 89
all 845
imp 846 89
imp 843 264
imp 847 848
all 849
all 850
imp 843 851
all 852
imp 363 853
all 854
* 561 519
s 856
= 7 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 5
= 690 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 699 264
imp 683 871
all 872
all 873
imp 870 874
= 113 112
imp 876 89
all 877
imp 878 89
spec 854 17 824
spec 92 17 824
mp 879 880 881
spec 875 1 882
mp 746 883 824
intro 884
= 7 127
imp 886 89
all 887
imp 888 89
s 168
* 890 690
s 891
= 7 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 5
= 751 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
= 169 561
imp 906 89
all 907
imp 908 89
imp 909 848
all 910
all 911
imp 905 912
all 913
imp 889 914
imp 854 915
all 916
= 2 112
imp 918 89
all 919
imp 920 89
* 51 519
s 922
= 7 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 5
= 690 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
= 169 0
imp 937 89
all 938
imp 939 89
imp 940 871
all 941
all 942
imp 936 943
all 944
imp 921 945
ind 854
= 169 17
imp 948 89
all 949
imp 950 89
spec 181 5 824
= 2 17
imp 953 89
all 954
imp 955 89
= 665 0
imp 957 89
all 958
imp 959 89
= 665 5
imp 961 89
all 962
imp 963 89
imp 97 964
imp 960 965
= 562 17
imp 967 89
all 968
imp 969 89
= 562 5
imp 971 89
all 972
imp 973 89
imp 108 974
imp 970 975
all 976
spec 125 6 824
spec 977 0 978
spec 966 5 979
mp 940 980 824
spec 97 5 824
mp 956 981 982
mp 951 952 983
intro 984
dne 985
intro 986
intro 987
gen 988
gen 989
intro 990
gen 991
intro 992
mp 946 947 993
v n11
* 563 995
s 996
= 7 997
imp 998 89
all 999
imp 1000 89
v n12
* 1 997
+ 1003 5
= 1002 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1001 1009
imp 1010 89
imp 1011 89
all 1012
* 168 1002
s 1014
= 7 1015
imp 1016 89
all 1017
imp 1018 89
v n13
* 1 1015
+ 1021 5
= 1020 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1019 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
v n14
= 1033 318
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 307 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
all 1043
spec 335 758 824
spec 1044 751 1045
spec 1032 112 1046
= 25 127
imp 1048 89
all 1049
imp 1050 89
s 512
* 1052 758
s 1053
= 7 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 5
= 995 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
imp 1067 89
all 1068
* 168 995
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 1002 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
= 1020 318
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 307 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
all 1097
spec 335 751 824
spec 1098 690 1099
spec 1087 127 1100
= 113 364
imp 1102 89
all 1103
imp 1104 89
= 112 364
imp 1106 89
* 519 5
+ 1 1108
+ 563 1
s 1052
* 1111 1002
s 1112
= 1110 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 364
= 1020 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
* 690 17
+ 5 1127
s 1128
+ 1129 1
= 1130 1113
imp 1131 89
all 1132
imp 1133 89
+ 1118 1128
= 1020 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1134 1140
imp 1141 89
* 751 112
+ 17 1143
s 1144
+ 1145 1
s 519
s 1147
* 1148 1020
s 1149
= 1146 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 1144
= 1033 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
= 7 1150
imp 1164 89
all 1165
imp 1166 89
+ 1155 5
= 1033 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1167 1173
imp 1174 89
= 1128 1
imp 1175 1176
imp 1163 1177
s 690
s 1179
* 1180 1033
s 1181
= 169 1182
imp 1183 89
all 1184
imp 1185 89
v n15
* 1 1182
+ 1188 17
= 1187 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1186 1194
imp 1195 89
= 7 1182
imp 1197 89
all 1198
imp 1199 89
+ 1188 5
= 1187 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1200 1206
imp 1207 89
imp 1208 104
imp 1196 1209
all 1210
* 283 1187
s 1212
= 169 1213
imp 1214 89
all 1215
imp 1216 89
v n16
* 1 1213
+ 1219 17
= 1218 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1217 1225
imp 1226 89
= 7 1213
imp 1228 89
all 1229
imp 1230 89
+ 1219 5
= 1218 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1231 1237
imp 1238 89
imp 1239 104
imp 1227 1240
all 1241
all 1242
v n17
= 1244 462
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 460 1249
imp 1250 89
= 1244 617
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 616 1256
imp 1257 89
imp 1258 104
imp 1251 1259
all 1260
all 1261
all 1262
spec 630 1002 824
spec 1263 995 1264
spec 1243 563 1265
spec 1211 1109 1266
spec 1178 127 1267
* 1052 1002
s 1269
= 169 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 17
= 1020 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
+ 1052 1
= 1284 751
imp 1285 89
all 1286
imp 1287 89
+ 1147 1
= 1289 758
imp 1290 89
all 1291
imp 1292 89
* 1147 1020
s 1294
= 665 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 112
= 1033 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
* 1147 995
s 1309
= 7 1310
imp 1311 89
all 1312
imp 1313 89
* 1 1310
+ 1315 5
= 1002 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1314 1321
imp 1322 89
+ 5 1143
s 1324
+ 1325 1
= 1326 1150
imp 1327 89
all 1328
imp 1329 89
+ 1155 1324
= 1033 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
imp 1330 1336
imp 1337 89
imp 1323 1338
imp 1308 1339
imp 1293 1340
+ 1179 1
= 1342 995
imp 1343 89
all 1344
imp 1345 89
* 1179 1033
s 1347
= 169 1348
imp 1349 89
all 1350
imp 1351 89
* 1 1348
+ 1353 17
= 1187 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1352 1359
imp 1360 89
* 1179 1002
s 1362
= 7 1363
imp 1364 89
all 1365
imp 1366 89
* 1 1363
+ 1368 5
= 1020 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
* 758 17
+ 5 1377
s 1378
+ 1379 1
= 1380 1182
imp 1381 89
all 1382
imp 1383 89
+ 1188 1378
= 1187 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1384 1390
imp 1391 89
imp 1376 1392
imp 1361 1393
imp 1346 1394
all 1395
= 665 1002
imp 1397 89
all 1398
imp 1399 89
* 283 1020
s 1401
= 7 1402
imp 1403 89
all 1404
imp 1405 89
* 1 1402
+ 1407 5
= 1033 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1406 1413
imp 1414 89
* 995 17
+ 5 1416
s 1417
+ 1418 1
* 787 1187
s 1420
= 1419 1421
imp 1422 89
all 1423
imp 1424 89
* 1 1421
+ 1426 1417
= 1218 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1425 1432
imp 1433 89
imp 1415 1434
imp 1227 1435
imp 1400 1436
all 1437
all 1438
spec 1439 364 824
spec 1396 5 1440
spec 1341 1 1441
mp 1288 1442 824
mp 1283 1443 824
mp 1067 1444 824
mp 1142 1268 1445
mp 1126 1446 824
= 25 1128
imp 1448 89
all 1449
imp 1450 89
imp 121 635
imp 132 1452
+ 364 1
= 1454 17
imp 1455 89
all 1456
imp 1457 89
= 1454 5
imp 1459 89
all 1460
imp 1461 89
imp 108 1462
imp 1458 1463
all 1464
spec 125 17 824
spec 1465 5 1466
spec 1453 1109 1467
* 561 758
s 1469
= 665 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 112
= 995 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
= 562 512
imp 1484 89
all 1485
imp 1486 89
= 1110 519
imp 1488 89
all 1489
imp 1490 89
imp 1011 264
imp 1491 1492
= 169 690
imp 1494 89
all 1495
imp 1496 89
imp 1029 363
imp 1497 1498
all 1499
= 7 1295
imp 1501 89
all 1502
imp 1503 89
+ 1300 5
= 1033 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1504 1510
imp 1511 89
= 169 751
imp 1513 89
all 1514
imp 1515 89
* 168 1020
s 1517
= 7 1518
imp 1519 89
all 1520
imp 1521 89
* 1 1518
+ 1523 5
= 1033 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1522 1529
imp 1530 89
imp 1531 264
imp 1516 1532
all 1533
all 1534
imp 1512 1535
+ 512 1
= 1537 751
imp 1538 89
all 1539
imp 1540 89
= 1537 1052
imp 1542 89
all 1543
imp 1544 89
+ 519 1
= 1546 1147
imp 1547 89
all 1548
imp 1549 89
= 1289 5
imp 1551 89
all 1552
imp 1553 89
= 1546 5
imp 1555 89
all 1556
imp 1557 89
imp 1554 1558
imp 1550 1559
+ 690 1
= 1561 17
imp 1562 89
all 1563
imp 1564 89
= 1561 5
imp 1566 89
all 1567
imp 1568 89
imp 108 1569
imp 1565 1570
all 1571
spec 125 364 824
spec 1572 563 1573
spec 1560 690 1574
spec 102 364 824
mp 1545 1575 1576
mp 1288 1577 824
mp 1541 824 1578
spec 1536 5 1579
mp 1283 1580 824
spec 1500 112 1581
spec 1493 17 1582
= 128 512
imp 1584 89
all 1585
imp 1586 89
= 127 1
imp 1588 89
= 1110 5
imp 1590 89
all 1591
imp 1592 89
imp 1589 1593
imp 1462 1594
spec 210 112 824
spec 1595 364 1596
= 562 1052
imp 1598 89
all 1599
imp 1600 89
= 1110 6
imp 1602 89
all 1603
imp 1604 89
imp 1605 1462
spec 252 112 824
spec 1606 364 1607
mp 1601 1608 824
mp 1587 1597 1609
mp 1107 1610 824
mp 1487 1583 1611
mp 1483 1612 824
mp 117 1468 1613
* 51 17
+ 1615 1
= 1616 1128
imp 1617 89
all 1618
imp 1619 89
= 25 1615
imp 1621 89
all 1622
imp 1623 89
* 51 112
= 113 1625
imp 1626 89
all 1627
imp 1628 89
+ 1625 1
= 1630 5
imp 1631 89
all 1632
imp 1633 89
imp 1634 121
imp 1629 1635
= 128 17
imp 1637 89
all 1638
imp 1639 89
imp 108 635
imp 1640 1641
all 1642
* 51 5
spec 125 5 824
spec 1643 1644 1645
spec 1636 1109 1646
= 5 1644
= 17 1
imp 1649 121
spec 110 5 824
spec 1650 1644 1651
= 1 1615
spec 56 5 824
refl 1644
law 1655
subst 1653 1644 5 1654 1656
mp 1648 1652 1657
mp 1624 1647 1658
+ 1128 1
= 1660 1128
imp 1661 89
all 1662
imp 1663 89
= 1630 1144
imp 1665 89
all 1666
imp 1667 89
+ 1144 1
= 1669 5
imp 1670 89
all 1671
imp 1672 89
imp 1673 1634
imp 1668 1674
* 51 127
+ 1676 1
= 1677 17
imp 1678 89
all 1679
imp 1680 89
= 1677 5
imp 1682 89
all 1683
imp 1684 89
imp 108 1685
imp 1681 1686
all 1687
spec 125 1644 824
spec 1688 1109 1689
spec 1675 1109 1690
+ 1127 1
= 1692 1128
imp 1693 89
all 1694
imp 1695 89
= 1616 1127
imp 1697 89
all 1698
imp 1699 89
= 1630 1143
imp 1701 89
all 1702
imp 1703 89
+ 1143 1
= 1705 5
imp 1706 89
all 1707
imp 1708 89
imp 1709 1634
imp 1704 1710
spec 1688 1108 1689
spec 1711 1109 1712
= 25 17
imp 1714 89
all 1715
imp 1716 89
= 216 690
imp 1718 89
all 1719
imp 1720 89
= 216 751
imp 1722 89
all 1723
imp 1724 89
* 751 5
= 1630 1726
imp 1727 89
all 1728
imp 1729 89
imp 121 1730
imp 1725 1731
= 216 758
imp 1733 89
all 1734
imp 1735 89
* 758 5
= 1616 1737
imp 1738 89
all 1739
imp 1740 89
imp 108 1741
imp 1736 1742
all 1743
= 1616 148
imp 1745 89
all 1746
imp 1747 89
imp 108 1748
imp 493 1749
all 1750
all 1751
spec 157 51 824
spec 1752 519 1753
spec 1744 5 1754
spec 1732 5 1755
mp 1721 1756 824
spec 92 5 824
mp 1717 1757 1758
mp 1700 1713 1759
+ 1108 1
= 1761 1109
spec 1694 1 824
+ 1127 5
= 1764 1
* 5 519
+ 1 1766
= 1 1128
= 1128 8
* 690 1
* 1 690
= 1770 1771
spec 66 519 824
spec 1772 5 1773
refl 1109
law 1775
subst 1769 1108 1766 1774 1776
subst 1768 1109 1767 1777 1776
+ 1766 1
* 17 690
+ 1780 1
+ 1 1780
= 1781 1782
spec 15 1766 824
spec 1783 1 1784
= 1764 13
refl 1761
law 1787
subst 1786 1108 1766 1774 1788
subst 1765 1779 1767 1785 1789
subst 1765 1767 1109 1778 1790
mp 1762 1763 1791
intro 1792
mp 1696 1760 1793
mp 1620 1691 1794
= 1109 1109
imp 1176 1673
spec 110 1109 824
spec 1797 1109 1798
mp 1796 1799 1776
mp 1664 1795 1800
mp 1620 1659 1801
mp 1451 1614 1802
subst 635 1109 127 1447 1803
mp 1105 824 1804
intro 1805
= 8 512
imp 1807 89
all 1808
imp 1809 89
= 1 112
= 665 1054
imp 1812 89
all 1813
imp 1814 89
+ 1059 112
= 995 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1815 1821
imp 1822 89
= 562 1310
imp 1824 89
all 1825
imp 1826 89
+ 1315 127
= 1002 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1827 1833
imp 1834 89
= 112 1
imp 1323 1836
imp 1835 1837
= 169 1363
imp 1839 89
all 1840
imp 1841 89
+ 1368 17
= 1020 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1842 1848
imp 1849 89
imp 1376 104
imp 1850 1851
all 1852
= 169 1402
imp 1854 89
all 1855
imp 1856 89
+ 1407 17
= 1033 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1857 1863
imp 1864 89
imp 1415 104
imp 1865 1866
all 1867
all 1868
= 1187 462
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 460 1874
imp 1875 89
= 1187 617
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 616 1881
imp 1882 89
imp 1883 104
imp 1876 1884
all 1885
all 1886
all 1887
spec 630 758 824
spec 1888 751 1889
spec 1869 364 1890
spec 1853 17 1891
spec 1838 1 1892
* 6 995
s 1894
= 562 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 127
= 1002 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
subst 1908 112 364 824 824
mp 1823 1893 1909
mp 1067 1910 824
refl 17
law 1912
subst 1811 17 1 1911 1913
= 8 1128
imp 1915 89
spec 1916 1108 824
mp 1796 1917 1776
intro 1918
subst 108 1109 127 1447 1919
subst 1810 1 17 1914 1920
mp 1105 824 1921
intro 1922
mp 1107 1806 1923
intro 1924
dne 1925
mp 1105 824 1926
intro 1927
gen 1928
mp 1069 1101 1929
intro 1930
dne 1931
mp 1051 824 1932
intro 1933
gen 1934
mp 1013 1047 1935
intro 1936
dne 1937
intro 1938
intro 1939
gen 1940
gen 1941
intro 1942
gen 1943
intro 1944
intro 1945
gen 1946
mp 917 994 1947
mp 855 885 1948
intro 1949
intro 1950
intro 1951
intro 1952
gen 1953
gen 1954
gen 1955
gen 1956
gen 1957
gen 1958
gen 1959
mp 823 828 1960
intro 1961
imp 363 268
imp 229 1963
all 1964
+ 364 17
+ 1966 1
= 1967 5
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1965 1972
imp 1973 89
imp 1974 89
imp 229 1975
imp 1976 89
imp 1977 89
all 1978
+ 512 112
+ 1980 1
= 1981 5
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 271 1986
imp 1987 89
imp 1988 89
imp 229 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
spec 281 113 824
spec 1994 5 1995
* 563 5
s 1997
= 562 1998
imp 1999 89
all 2000
imp 2001 89
* 1 1998
+ 2003 127
= 17 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2002 2009
imp 2010 89
= 169 519
imp 2012 89
all 2013
imp 2014 89
imp 843 325
imp 2015 2016
all 2017
all 2018
imp 2019 89
imp 2011 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 699 650
imp 683 2029
all 2030
all 2031
imp 2032 89
all 2033
= 8 364
imp 2035 89
all 2036
imp 2037 89
imp 2038 268
imp 229 2039
all 2040
= 1537 5
imp 2042 89
all 2043
imp 2044 89
imp 843 650
imp 2015 2046
all 2047
all 2048
imp 2049 89
all 2050
imp 2051 89
imp 2045 2052
imp 2041 2053
imp 229 2054
* 168 751
s 2056
= 7 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 5
= 758 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
imp 2070 650
imp 511 2071
all 2072
all 2073
imp 2074 89
all 2075
imp 2076 89
imp 1558 2077
imp 271 2078
imp 229 2079
all 2080
= 995 521
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 518 2086
imp 2087 89
imp 2088 650
imp 511 2089
all 2090
all 2091
imp 2092 89
all 2093
imp 2094 89
imp 1569 2095
imp 271 2096
imp 229 2097
all 2098
all 2099
spec 663 127 824
spec 2100 112 2101
spec 2081 17 2102
spec 2055 1 2103
mp 229 2104 824
mp 1965 2105 824
= 1454 1966
imp 2107 89
all 2108
imp 2109 89
= 1537 1980
imp 2111 89
all 2112
imp 2113 89
imp 1985 2045
imp 2114 2115
= 1546 17
imp 2117 89
all 2118
imp 2119 89
imp 108 1558
imp 2120 2121
all 2122
+ 127 5
spec 125 127 824
spec 2123 2124 2125
spec 2116 1 2126
= 2124 2124
spec 2108 5 824
refl 2124
law 2130
mp 2128 2129 2131
intro 2132
mp 2110 2127 2133
mp 1971 2134 824
mp 1462 2106 2135
* 1052 5
s 2137
= 1110 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 364
= 17 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
imp 2070 325
imp 1497 2152
all 2153
all 2154
imp 2155 89
imp 2151 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
* 563 112
s 2165
= 562 2166
imp 2167 89
all 2168
imp 2169 89
* 1 2166
+ 2171 127
= 5 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
= 7 381
imp 2180 89
all 2181
imp 2182 89
* 1 381
+ 2184 5
= 127 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
= 112 2185
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2183 2197
imp 2198 89
imp 2192 2199
imp 2015 2200
all 2201
all 2202
imp 2203 89
imp 2179 2204
imp 2205 89
imp 2206 89
all 2207
imp 2038 416
imp 229 2209
all 2210
imp 1810 497
imp 229 2212
all 2213
* 1052 127
s 2215
= 169 2216
imp 2217 89
all 2218
imp 2219 89
* 1 2216
+ 2221 17
= 5 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2220 2227
imp 2228 89
= 364 521
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 518 2234
imp 2235 89
imp 2236 535
imp 1497 2237
all 2238
all 2239
imp 2240 89
imp 2229 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 264 2246
imp 2214 2247
imp 493 2248
imp 264 368
imp 229 2250
all 2251
= 169 384
imp 2253 89
all 2254
imp 2255 89
* 1 384
+ 2257 17
= 5 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
= 512 692
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 689 2270
imp 2271 89
= 112 692
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 689 2277
imp 2278 89
imp 2272 2279
imp 511 2280
all 2281
all 2282
imp 2283 89
imp 2265 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 363 2289
imp 2252 2290
imp 359 2291
all 2292
spec 551 1 824
spec 550 5 2294
spec 2293 112 2295
spec 2249 17 2296
mp 225 2297 824
mp 2211 2298 824
= 1981 17
imp 2300 89
all 2301
imp 2302 89
= 113 1980
imp 2304 89
all 2305
imp 2306 89
+ 519 127
= 128 2308
imp 2309 89
all 2310
imp 2311 89
+ 2308 1
= 2313 5
imp 2314 89
all 2315
imp 2316 89
imp 2317 635
imp 2312 2318
spec 1465 1966 1466
spec 2319 5 2320
+ 17 364
= 2322 1966
spec 2305 364 824
+ 1 112
= 113 2325
spec 15 17 824
spec 2326 364 2327
mp 2323 2324 2328
intro 2329
mp 2307 2321 2330
mp 2303 2331 824
mp 117 2299 2332
* 1147 5
s 2334
= 1284 2335
imp 2336 89
all 2337
imp 2338 89
* 1 2335
+ 2340 512
= 17 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2339 2346
imp 2347 89
* 168 758
s 2349
= 7 2350
imp 2351 89
all 2352
imp 2353 89
* 1 2350
+ 2355 5
= 995 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 2354 2361
imp 2362 89
imp 2363 325
imp 1516 2364
all 2365
all 2366
imp 2367 89
imp 2348 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
spec 2374 1 824
imp 843 2199
imp 2015 2378
all 2379
all 2380
imp 2381 89
imp 2179 2382
imp 2383 89
spec 2159 17 824
mp 2179 824 824
= 665 690
imp 2387 89
all 2388
imp 2389 89
= 364 739
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 737 2395
imp 2396 89
= 127 739
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 737 2402
imp 2403 89
imp 2397 2404
imp 2390 2405
= 364 692
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 689 2411
imp 2412 89
imp 2272 2413
imp 1516 2414
all 2415
spec 2416 5 824
spec 2406 1 2417
mp 2015 2418 824
= 7 753
imp 2420 89
all 2421
imp 2422 89
+ 759 5
= 758 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 2431 2397
imp 2390 2432
imp 2363 2272
imp 1516 2434
all 2435
spec 2436 5 824
spec 2433 1 2437
mp 2015 2438 824
mp 843 2439 824
mp 2192 2419 2440
intro 2441
intro 2442
gen 2443
gen 2444
mp 2381 2386 2445
intro 2446
mp 2384 2385 2447
intro 2448
mp 2161 2377 2449
intro 2450
intro 2451
mp 2203 824 824
intro 2453
intro 2454
mp 2205 824 2455
intro 2456
dne 2457
mp 2203 2452 2458
intro 2459
intro 2386
intro 2461
mp 2205 824 2462
intro 2463
dne 2464
mp 2179 2460 2465
intro 2466
mp 2206 2467 824
mp 2376 824 2468
intro 2469
gen 2470
mp 2208 2333 2471
intro 2472
dne 2473
mp 2164 824 2474
intro 2475
gen 2476
mp 2034 2136 2477
intro 2478
dne 2479
intro 2480
mp 1971 824 824
intro 2482
intro 2483
mp 1973 824 2484
intro 2485
dne 2486
mp 1971 2481 2487
intro 2488
mp 1965 824 824
intro 2490
intro 2491
mp 1973 824 2492
intro 2493
dne 2494
mp 1965 2489 2495
intro 2496
mp 1974 824 824
intro 2498
intro 2499
mp 1976 824 2500
intro 2501
dne 2502
mp 1974 2497 2503
intro 2504
mp 229 824 824
intro 2506
intro 2507
mp 1976 824 2508
intro 2509
dne 2510
mp 229 2505 2511
intro 2512
mp 1977 2513 824
mp 2028 824 2514
intro 2515
gen 2516
mp 1979 1996 2517
intro 2518
dne 2519
gen 2520
gen 2521
gen 2522
gen 2523
mp 716 1962 2524
intro 2525
imp 699 2199
imp 847 2527
all 2528
all 2529
imp 2530 89
all 2531
imp 2532 89
imp 264 2533
all 2534
spec 2534 5 824
mp 1717 2536 1758
intro 2537
imp 909 2527
all 2539
all 2540
imp 2541 89
all 2542
imp 2543 89
imp 423 2544
imp 2534 2545
all 2546
imp 940 651
all 2548
all 2549
imp 2550 89
all 2551
imp 2552 89
imp 956 2553
ind 2534
= 512 2185
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2183 2560
imp 2561 89
= 0 318
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 307 2567
imp 2568 89
imp 2562 2569
imp 940 2570
all 2571
all 2572
spec 2551 0 824
mp 2573 2574 990
intro 2575
intro 2576
mp 2554 2555 2577
mp 264 824 824
= 169 563
imp 2580 89
all 2581
imp 2582 89
imp 843 535
imp 2583 2584
all 2585
all 2586
imp 2587 89
all 2588
imp 2589 89
imp 746 89
all 2591
imp 699 89
all 2593
imp 2594 89
= 751 318
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 307 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
all 2605
spec 335 364 824
spec 2606 127 2607
spec 2595 5 2608
= 169 1052
imp 2610 89
all 2611
imp 2612 89
imp 2070 2279
imp 2613 2614
all 2615
all 2616
imp 2617 89
all 2618
imp 2619 89
* 561 364
s 2621
= 169 2622
imp 2623 89
all 2624
imp 2625 89
* 1 2622
+ 2627 17
= 5 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
imp 2413 2279
imp 683 2636
all 2637
all 2638
imp 2639 89
imp 2635 2640
imp 2641 89
imp 2642 89
all 2643
= 216 364
imp 2645 89
all 2646
imp 2647 89
= 59 512
imp 2649 89
all 2650
imp 2651 89
imp 2038 2652
imp 229 2653
all 2654
* 563 512
s 2656
= 169 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 17
= 5 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
= 512 836
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 834 2675
imp 2676 89
= 112 836
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 834 2682
imp 2683 89
imp 2677 2684
imp 2015 2685
all 2686
all 2687
imp 2688 89
imp 2670 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2038 2694
imp 2655 2695
imp 2648 2696
= 216 512
imp 2698 89
all 2699
imp 2700 89
= 59 519
imp 2702 89
all 2703
imp 2704 89
imp 264 2705
imp 229 2706
all 2707
= 169 769
imp 2709 89
all 2710
imp 2711 89
+ 774 17
= 5 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
= 519 2063
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2061 2725
imp 2726 89
= 112 2063
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2061 2732
imp 2733 89
imp 2727 2734
imp 511 2735
all 2736
all 2737
imp 2738 89
imp 2720 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 1810 2744
imp 2708 2745
imp 2701 2746
all 2747
= 690 521
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 518 2753
imp 2754 89
imp 2755 535
imp 511 2756
all 2757
all 2758
imp 2759 89
imp 507 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 264 2765
imp 500 2766
imp 493 2767
all 2768
all 2769
spec 551 5 824
spec 2770 112 2771
spec 2748 17 2772
spec 2697 1 2773
mp 359 2774 824
= 8 519
imp 2776 89
all 2777
imp 2778 89
imp 2779 2652
imp 229 2780
spec 2781 1 824
mp 229 2782 824
= 25 364
imp 2784 89
all 2785
imp 2786 89
imp 1462 108
imp 2787 2788
spec 125 1 824
spec 124 112 2790
spec 2789 364 2791
mp 363 2792 824
mp 1587 2793 824
mp 1810 2783 2794
intro 2795
intro 2796
gen 2797
mp 371 2775 2798
= 1546 127
imp 2800 89
all 2801
imp 2802 89
= 25 690
imp 2804 89
all 2805
imp 2806 89
imp 1569 108
imp 2807 2808
spec 124 512 2790
spec 2809 112 2810
= 8 690
imp 2812 89
all 2813
imp 2814 89
imp 870 2815
= 8 751
imp 2817 89
all 2818
imp 2819 89
imp 843 2820
all 2821
= 758 318
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 307 2827
imp 2828 89
= 8 758
imp 2830 89
all 2831
imp 2832 89
imp 2829 2833
all 2834
all 2835
spec 556 512 824
spec 2836 364 2837
spec 2822 17 2838
spec 2816 1 2839
mp 746 2840 824
mp 2779 2811 2841
mp 2803 2842 824
mp 363 2799 2843
= 169 1147
imp 2845 89
all 2846
imp 2847 89
imp 2363 2684
imp 2848 2849
all 2850
all 2851
imp 2852 89
all 2853
imp 2854 89
spec 2853 1 824
= 5 364
imp 2857 89
= 665 519
imp 2859 89
all 2860
imp 2861 89
* 283 690
s 2863
= 7 2864
imp 2865 89
all 2866
imp 2867 89
* 1 2864
+ 2869 5
= 512 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
= 127 2870
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2868 2882
imp 2883 89
imp 2877 2884
imp 2862 2885
= 364 2063
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2061 2891
imp 2892 89
imp 2727 2893
imp 1497 2894
all 2895
spec 2896 5 824
spec 2886 1 2897
mp 683 2898 824
* 283 758
s 2900
= 7 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 5
= 995 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
imp 2914 2877
imp 2862 2915
imp 1084 2727
imp 1497 2917
all 2918
spec 2919 5 824
spec 2916 1 2920
mp 683 2921 824
mp 2070 2922 824
mp 2413 2899 2923
intro 2924
= 25 512
imp 2926 89
all 2927
imp 2928 89
imp 1649 89
imp 2930 964
imp 121 2931
spec 210 5 824
spec 2932 364 2933
= 665 6
imp 2935 89
all 2936
imp 2937 89
imp 2938 121
spec 252 5 824
spec 2939 364 2940
mp 2613 2941 824
mp 2929 2934 2942
mp 2858 2943 824
mp 683 2925 2944
mp 2279 824 2945
intro 2946
* 6 690
s 2948
= 169 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 17
= 127 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
= 1 17
refl 5
law 2964
subst 2963 5 364 824 2965
* 1052 751
s 2967
= 7 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 5
= 758 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
* 1147 690
s 2982
= 7 2983
imp 2984 89
all 2985
imp 2986 89
* 1 2983
+ 2988 5
= 127 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
imp 2987 2994
imp 2995 89
= 562 2968
imp 2997 89
all 2998
imp 2999 89
+ 2973 127
= 758 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 3000 3006
imp 3007 89
* 1147 758
s 3009
= 1110 3010
imp 3011 89
all 3012
imp 3013 89
* 1 3010
+ 3015 364
= 995 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3014 3021
imp 3022 89
= 7 3010
imp 3024 89
all 3025
imp 3026 89
+ 3015 5
= 995 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3027 3033
imp 3034 89
imp 3035 1588
imp 3023 3036
* 1179 995
s 3038
= 169 3039
imp 3040 89
all 3041
imp 3042 89
* 1 3039
+ 3044 17
= 1002 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3043 3050
imp 3051 89
= 7 3039
imp 3053 89
all 3054
imp 3055 89
+ 3044 5
= 1002 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3056 3062
imp 3063 89
imp 3064 104
imp 3052 3065
all 3066
* 283 1002
s 3068
= 169 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 17
= 1020 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
= 7 3069
imp 3083 89
all 3084
imp 3085 89
+ 3074 5
= 1020 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 104
imp 3082 3095
all 3096
all 3097
= 1033 462
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 460 3103
imp 3104 89
= 1033 617
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 616 3110
imp 3111 89
imp 3112 104
imp 3105 3113
all 3114
all 3115
all 3116
spec 630 751 824
spec 3117 690 3118
spec 3098 364 3119
spec 3067 112 3120
spec 3037 1 3121
mp 3008 3122 824
mp 2981 3123 824
subst 2996 112 1 3124 824
intro 3125
* 6 758
s 3127
= 169 3128
imp 3129 89
all 3130
imp 3131 89
* 1 3128
+ 3133 17
= 995 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3132 3139
imp 3140 89
= 1 512
refl 364
law 3143
subst 3142 364 5 2966 3144
subst 3141 5 364 3145 824
mp 2981 3126 3146
subst 2962 364 5 2966 3147
mp 2279 824 3148
intro 3149
mp 2858 2947 3150
intro 3151
dne 3152
intro 3153
intro 3154
gen 3155
gen 3156
mp 2617 2856 3157
intro 3158
intro 3159
mp 2639 824 824
intro 3161
intro 3162
mp 2641 824 3163
intro 3164
dne 3165
mp 2639 3160 3166
intro 3167
mp 2635 824 824
intro 3169
intro 3170
mp 2641 824 3171
intro 3172
dne 3173
mp 2635 3168 3174
intro 3175
mp 2642 3176 824
mp 2855 824 3177
intro 3178
gen 3179
mp 2644 2844 3180
intro 3181
dne 3182
mp 2620 824 3183
intro 3184
gen 3185
mp 2592 2609 3186
intro 3187
dne 3188
mp 2590 824 3189
intro 3190
gen 3191
mp 2532 2579 3192
intro 3193
dne 3194
intro 3195
= 25 168
imp 3197 89
all 3198
imp 3199 89
imp 186 108
imp 3200 3201
spec 124 193 2790
spec 3202 17 3203
spec 102 1 824
mp 102 3204 3205
mp 423 3206 824
mp 264 3196 3207
intro 3208
intro 3209
gen 3210
mp 2547 2578 3211
mp 2535 2538 3212
intro 3213
intro 3214
intro 3215
gen 3216
gen 3217
gen 3218
gen 3219
mp 664 2526 3220
intro 3221
+ 470 5
= 3223 364
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 616 3228
imp 3229 89
+ 470 17
= 3231 364
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 460 3236
imp 3237 89
= 665 2622
imp 3239 89
all 3240
imp 3241 89
* 2622 1
+ 3243 112
= 3244 512
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
= 7 2622
imp 3252 89
all 3253
imp 3254 89
+ 3243 5
= 3256 512
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3255 3261
imp 3262 89
imp 3263 1649
imp 3251 3264
* 2657 1
+ 3266 17
= 3267 519
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 2661 3272
imp 3273 89
= 7 2657
imp 3275 89
all 3276
imp 3277 89
+ 3266 5
= 3279 519
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3278 3284
imp 3285 89
imp 3286 104
imp 3274 3287
all 3288
= 587 690
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 586 3294
imp 3295 89
= 289 690
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 287 3301
imp 3302 89
imp 3303 104
imp 3296 3304
all 3305
all 3306
spec 606 127 824
spec 3307 302 3308
spec 3289 5 3309
spec 3265 1 3310
+ 2627 5
= 512 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3255 3317
imp 3318 89
imp 3319 3263
* 514 1
+ 3321 5
= 3322 519
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 518 3327
imp 3328 89
imp 528 3329
all 3330
= 690 318
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 307 3336
imp 3337 89
= 309 690
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 307 3343
imp 3344 89
imp 3338 3345
all 3346
all 3347
spec 611 127 824
spec 3348 112 3349
spec 3331 17 3350
spec 3320 5 3351
mp 469 3352 824
mp 3238 3311 3353
spec 3320 1 3351
mp 624 3355 824
mp 3230 3354 3356
intro 3357
intro 3358
gen 3359
gen 3360
gen 3361
gen 3362
gen 3363
mp 631 3222 3364
intro 3365
mp 307 824 824
intro 3367
intro 3368
mp 324 824 3369
intro 3370
dne 3371
mp 307 824 3372
mp 322 824 824
intro 3374
intro 3375
mp 324 824 3376
intro 3377
dne 3378
spec 3233 1 824
* 428 5
+ 3381 17
= 3382 1
= 1 364
refl 127
law 3385
subst 3384 127 318 824 3386
= 3382 42
= 470 461
spec 66 303 824
spec 3389 1 3390
refl 309
law 3392
subst 3388 308 317 3391 3393
subst 3383 318 127 3387 3394
mp 310 3380 3395
intro 3396
mp 3235 824 3397
intro 3398
gen 3399
mp 321 3379 3400
intro 3401
dne 3402
mp 313 3373 3403
intro 3404
intro 3405
gen 3406
gen 3407
gen 3408
gen 3409
mp 612 3366 3410
intro 3411
imp 573 89
all 3413
= 112 17
+ 568 17
= 569 3416
+ 1 127
= 3418 2325
= 127 112
imp 3419 3420
+ 1 364
= 3422 13
= 364 5
imp 3423 3424
all 3425
spec 46 112 824
spec 3426 17 3427
spec 3421 568 3428
* 563 17
+ 3430 127
= 3431 1
= 512 1
* 563 1
+ 3434 112
+ 3430 112
= 3435 3436
= 1 5
imp 264 1649
imp 121 3439
spec 214 5 824
spec 3440 1 3441
= 665 563
imp 3443 89
all 3444
imp 3445 89
+ 1997 112
= 3447 512
+ 3434 127
= 3449 512
imp 3450 204
imp 3448 3451
imp 1601 3452
= 1110 1147
imp 3454 89
all 3455
imp 3456 89
+ 2137 127
= 3458 519
* 1052 1
+ 3460 364
= 3461 519
imp 3462 204
imp 3459 3463
imp 3457 3464
all 3465
= 1284 1179
imp 3467 89
all 3468
imp 3469 89
+ 2334 364
= 3471 690
* 1147 1
+ 3473 17
= 3474 690
imp 3475 204
imp 3472 3476
imp 3470 3477
all 3478
all 3479
s 751
= 562 3481
imp 3482 89
all 3483
imp 3484 89
* 1179 5
+ 3486 112
= 3487 751
* 1179 1
+ 3489 17
= 3490 751
imp 3491 204
imp 3488 3492
imp 3485 3493
all 3494
all 3495
all 3496
= 569 758
= 572 758
imp 3499 204
imp 3498 3500
imp 567 3501
all 3502
all 3503
all 3504
all 3505
spec 581 364 824
spec 3506 127 3507
spec 3497 17 3508
spec 3480 112 3509
spec 3466 1 3510
spec 3453 5 3511
mp 3446 3512 824
mp 573 3513 824
mp 570 3514 824
mp 108 3442 3515
= 1110 1052
imp 3517 89
all 3518
imp 3519 89
= 3431 512
= 3435 512
imp 3522 264
imp 3521 3523
imp 3520 3524
= 1284 1147
imp 3526 89
all 3527
imp 3528 89
+ 2137 364
= 3530 519
+ 3460 127
= 3532 519
imp 3533 204
imp 3531 3534
imp 3529 3535
all 3536
= 1289 1179
imp 3538 89
all 3539
imp 3540 89
+ 2334 512
= 3542 690
imp 3543 3476
imp 3541 3544
all 3545
all 3546
spec 3497 112 3508
spec 3547 17 3548
spec 3537 5 3549
spec 3525 1 3550
mp 567 3551 824
mp 570 3552 824
mp 573 3553 824
mp 204 3516 3554
subst 2963 5 1 3555 2965
refl 1
law 3557
subst 3438 1 5 3556 3558
refl 3416
law 3560
subst 3437 5 1 3559 3561
= 1 3447
refl 572
law 3564
subst 3563 572 364 824 3565
subst 3433 572 3416 3562 3566
subst 3432 364 3416 3567 824
mp 3417 3429 3568
mp 3415 824 3569
intro 3570
gen 3571
mp 3414 824 3572
intro 3573
dne 3574
mp 37 824 3575
intro 3576
gen 3577
mp 590 824 3578
intro 3579
dne 3580
intro 3581
mp 598 824 824
intro 3583
intro 3584
mp 600 824 3585
intro 3586
dne 3587
mp 598 3582 3588
intro 3589
mp 287 824 824
intro 3591
intro 3592
mp 600 824 3593
intro 3594
dne 3595
mp 287 3590 3596
intro 3597
mp 601 3598 824
intro 3599
mp 591 824 824
intro 3601
intro 3602
mp 593 824 3603
intro 3604
dne 3605
mp 591 3600 3606
intro 3607
mp 586 824 824
intro 3609
intro 3610
mp 593 824 3611
intro 3612
dne 3613
mp 586 3608 3614
intro 3615
mp 594 3616 824
intro 3617
intro 3618
gen 3619
gen 3620
gen 3621
gen 3622
mp 607 3412 3623
intro 3624
s 3431
+ 3626 1
= 3627 3431
imp 3628 89
all 3629
imp 3630 89
spec 181 569 824
+ 3447 1
= 3633 3431
imp 3634 89
all 3635
imp 3636 89
= 3627 3447
imp 3638 89
all 3639
imp 3640 89
* 1052 112
+ 3642 364
s 3643
+ 3644 1
* 1052 17
+ 3646 127
= 3645 3647
imp 3648 89
all 3649
imp 3650 89
+ 3647 1
= 3652 5
imp 3653 89
all 3654
imp 3655 89
= 3645 5
imp 3657 89
all 3658
imp 3659 89
imp 3656 3660
imp 3651 3661
* 1147 127
+ 3663 512
s 3664
+ 3665 1
= 3666 17
imp 3667 89
all 3668
imp 3669 89
= 3666 5
imp 3671 89
all 3672
imp 3673 89
imp 108 3674
imp 3670 3675
all 3676
s 569
spec 125 3678 824
spec 3677 572 3679
spec 3662 569 3680
+ 3430 563
+ 3682 1
= 3683 3447
imp 3684 89
all 3685
imp 3686 89
= 3627 3682
imp 3688 89
all 3689
imp 3690 89
+ 3642 1052
= 3645 3692
imp 3693 89
all 3694
imp 3695 89
+ 3692 1
= 3697 5
imp 3698 89
all 3699
imp 3700 89
imp 3701 3660
imp 3696 3702
+ 568 561
spec 3677 3704 3679
spec 3703 572 3705
+ 3430 561
+ 3707 1
= 3708 3682
imp 3709 89
all 3710
imp 3711 89
= 3627 3707
imp 3713 89
all 3714
imp 3715 89
+ 3642 563
= 3645 3717
imp 3718 89
all 3719
imp 3720 89
+ 3717 1
= 3722 5
imp 3723 89
all 3724
imp 3725 89
imp 3726 3660
imp 3721 3727
+ 568 283
spec 3677 3729 3679
spec 3728 3704 3730
= 3678 3729
= 3626 1
imp 3733 3660
spec 110 3678 824
spec 3734 3729 3735
= 1 3707
addS 568 112
law 3738
refl 3729
law 3740
subst 3737 3729 3678 3739 3741
mp 3732 3736 3742
mp 3716 3731 3743
+ 3430 1
= 3745 3430
imp 3746 89
all 3747
imp 3748 89
+ 3642 1
= 3750 3642
imp 3751 89
all 3752
imp 3753 89
+ 3642 5
= 3722 3755
imp 3756 89
all 3757
imp 3758 89
imp 1593 3759
imp 3754 3760
+ 3663 1
= 3762 3663
imp 3763 89
all 3764
imp 3765 89
+ 3663 17
+ 3767 1
+ 3663 5
= 3768 3769
imp 3770 89
all 3771
imp 3772 89
imp 108 3773
imp 3766 3774
all 3775
* 1179 364
+ 3777 1
= 3778 112
imp 3779 89
all 3780
imp 3781 89
+ 3777 17
+ 3783 1
= 3784 135
imp 3785 89
all 3786
imp 3787 89
imp 108 3788
imp 3782 3789
all 3790
all 3791
spec 144 568 824
spec 3792 568 3793
spec 3776 283 3794
spec 3761 561 3795
spec 92 568 824
mp 3749 3796 3797
mp 567 3798 824
mp 3712 3744 3799
mp 3691 3706 3800
+ 1997 1
= 3802 3447
imp 3803 89
all 3804
imp 3805 89
= 3683 1997
imp 3807 89
all 3808
imp 3809 89
= 3697 3646
imp 3811 89
all 3812
imp 3813 89
+ 3646 1
= 3815 5
imp 3816 89
all 3817
imp 3818 89
imp 3819 3701
imp 3814 3820
+ 3663 1147
+ 3822 1
= 3823 17
imp 3824 89
all 3825
imp 3826 89
= 3823 5
imp 3828 89
all 3829
imp 3830 89
imp 108 3831
imp 3827 3832
all 3833
spec 125 3704 824
spec 3834 571 3835
spec 3821 572 3836
* 563 168
+ 3838 1
= 3839 1997
imp 3840 89
all 3841
imp 3842 89
= 3683 3838
imp 3844 89
all 3845
imp 3846 89
* 1052 283
= 3697 3848
imp 3849 89
all 3850
imp 3851 89
+ 3848 1
= 3853 5
imp 3854 89
all 3855
imp 3856 89
imp 3857 3701
imp 3852 3858
* 561 6
spec 3834 3860 3835
spec 3859 571 3861
= 3704 3860
= 3682 1
imp 3864 3701
spec 110 3704 824
spec 3865 3860 3866
= 1 3838
mulS 561 5
law 3869
refl 3860
law 3871
subst 3868 3860 3704 3870 3872
mp 3863 3867 3873
mp 3847 3862 3874
= 1110 563
imp 3876 89
all 3877
imp 3878 89
= 1284 1052
imp 3880 89
all 3881
imp 3882 89
= 3853 2137
imp 3884 89
all 3885
imp 3886 89
imp 964 3887
imp 3883 3888
= 1289 1147
imp 3890 89
all 3891
imp 3892 89
* 1147 17
+ 3894 1
= 3895 2334
imp 3896 89
all 3897
imp 3898 89
imp 108 3899
imp 3893 3900
all 3901
= 1342 112
imp 3903 89
all 3904
imp 3905 89
* 1179 17
+ 3907 1
= 3908 148
imp 3909 89
all 3910
imp 3911 89
imp 108 3912
imp 3906 3913
all 3914
all 3915
spec 157 561 824
spec 3916 561 3917
spec 3902 6 3918
spec 3889 1 3919
spec 92 561 824
mp 3879 3920 3921
mp 186 3922 824
mp 3843 3875 3923
mp 3810 3837 3924
= 572 572
spec 3804 17 824
mp 3926 3927 3565
intro 3928
mp 3806 3925 3929
mp 3687 3801 3930
mp 3641 3681 3931
= 572 569
= 3447 1
imp 3934 3656
spec 110 572 824
spec 3935 569 3936
= 1 3431
refl 569
law 3939
subst 3938 569 364 824 3940
subst 3934 364 569 3941 824
mp 3933 3937 3942
mp 3637 3932 3943
mp 3631 3632 3944
intro 3945
imp 204 89
spec 559 1 824
spec 558 5 3948
mp 3947 3949 824
mp 186 3946 3950
intro 3951
dne 3952
intro 3953
intro 3954
intro 3955
gen 3956
gen 3957
gen 3958
gen 3959
gen 3960
gen 3961
mp 582 3625 3962
intro 3963
imp 3438 89
spec 210 1 824
spec 209 5 3966
imp 272 264
spec 206 5 824
spec 3968 1 3969
mp 200 3970 824
mp 204 3967 3971
spec 1650 1 1651
subst 3438 1 5 824 3558
mp 104 3973 3974
mp 108 824 3975
intro 3976
mp 3965 3972 3977
intro 3978
gen 3979
gen 3980
mp 560 3964 3981
intro 3982
+ 5 317
= 3984 127
spec 2785 317 824
* 5 428
+ 17 3987
= 3988 1
= 25 42
spec 15 5 824
spec 3990 317 3991
subst 3989 318 127 3387 3992
mp 3985 3986 3993
intro 3994
mp 2787 824 3995
intro 3996
gen 3997
mp 321 3379 3998
intro 3999
dne 4000
intro 4001
gen 4002
gen 4003
gen 4004
gen 4005
mp 557 3983 4006
intro 4007
* 6 364
s 4009
* 4010 1
* 2622 17
s 4012
= 4011 4013
imp 4014 89
all 4015
imp 4016 89
imp 889 4017
all 4018
imp 4019 89
all 4020
imp 204 368
imp 229 4022
all 4023
* 6 512
s 4025
* 4026 1
* 733 17
s 4028
= 4027 4029
imp 4030 89
all 4031
imp 4032 89
imp 423 4033
all 4034
imp 4035 89
all 4036
imp 4037 89
imp 4024 4038
imp 359 4039
spec 442 17 824
spec 4040 5 4041
mp 493 4042 824
mp 500 4043 824
+ 2627 112
= 5 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 3242 4050
imp 4051 89
imp 699 2279
imp 683 4053
all 4054
all 4055
imp 4056 89
imp 4052 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
s 3381
* 427 364
+ 4064 17
* 4063 4065
+ 364 4066
= 4067 462
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 460 4072
imp 4073 89
* 2657 112
s 4075
* 2656 519
+ 4077 127
* 4076 4078
+ 519 4079
= 4080 521
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 518 4085
imp 4086 89
imp 528 4087
imp 511 4088
all 4089
all 4090
imp 4091 89
imp 4074 4092
imp 4093 89
s 308
* 302 127
+ 4096 5
* 4095 4097
+ 127 4098
spec 4060 4099 824
= 25 427
imp 4101 89
all 4102
imp 4103 89
imp 121 2938
spec 175 5 824
spec 4105 302 4106
= 128 427
imp 4108 89
all 4109
imp 4110 89
imp 1462 121
imp 1105 4112
spec 1643 112 1645
spec 4113 302 4114
mp 1051 4115 824
= 1677 427
imp 4117 89
all 4118
imp 4119 89
= 128 1676
imp 4121 89
all 4122
imp 4123 89
* 51 364
= 1454 4125
imp 4126 89
all 4127
imp 4128 89
+ 4125 1
= 4130 5
imp 4131 89
all 4132
imp 4133 89
imp 4134 1462
imp 4129 4135
= 1537 17
imp 4137 89
all 4138
imp 4139 89
imp 108 2045
imp 4140 4141
all 4142
spec 125 112 824
spec 4143 1625 4144
spec 4136 302 4145
= 112 1625
imp 1588 1462
spec 110 112 824
spec 4148 1625 4149
= 1 1676
spec 56 112 824
refl 1625
law 4153
subst 4151 1625 112 4152 4154
mp 4147 4150 4155
mp 4124 4146 4156
= 128 127
imp 4158 89
all 4159
imp 4160 89
= 216 283
imp 4162 89
all 4163
imp 4164 89
= 216 561
imp 4166 89
all 4167
imp 4168 89
= 4130 568
imp 4170 89
all 4171
imp 4172 89
imp 1462 4173
imp 4169 4174
= 216 563
imp 4176 89
all 4177
imp 4178 89
= 1616 1997
imp 4180 89
all 4181
imp 4182 89
imp 108 4183
imp 4179 4184
all 4185
spec 1752 168 1753
spec 4186 112 4187
spec 4175 112 4188
spec 220 17 824
mp 4165 4189 4190
spec 92 112 824
mp 4161 4191 4192
mp 4120 4157 4193
mp 4111 4116 4194
mp 4104 4107 4195
mp 460 824 4196
* 1 4097
+ 4198 127
* 4199 303
+ 4200 5
= 4099 4201
spec 4069 4199 824
s 470
* 4204 4065
+ 364 4205
* 1 4065
+ 4207 364
* 4208 428
+ 4209 17
= 4206 4210
s 3243
* 2621 512
+ 4213 5
* 4212 4214
+ 512 4215
* 1 4214
+ 4217 512
* 4218 2622
+ 4219 5
= 4216 4220
all 4221
s 3266
* 2656 17
+ 4224 5
* 4223 4225
+ 17 4226
* 1 4225
+ 4228 17
* 4229 2657
+ 4230 5
= 4227 4231
all 4232
all 4233
spec 455 302 824
spec 4234 127 4235
spec 4222 5 4236
spec 4211 1 4237
mp 4202 4203 4238
intro 4239
mp 4071 4197 4240
intro 4241
mp 4074 824 4242
= 3321 4079
imp 4244 89
all 4245
imp 4246 89
= 690 2713
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 2712 4252
imp 4253 89
* 769 1
= 4255 5
imp 4256 89
all 4257
imp 4258 89
+ 690 5
= 4260 2713
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 2712 4265
imp 4266 89
imp 4259 4267
imp 4254 4268
+ 4213 112
* 4013 4270
* 561 690
s 4272
= 169 4273
imp 4274 89
all 4275
imp 4276 89
* 1 4273
+ 4278 17
= 751 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4277 4284
imp 4285 89
* 4273 1
= 4287 5
imp 4288 89
all 4289
imp 4290 89
+ 751 5
= 4292 4279
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4277 4297
imp 4298 89
imp 4291 4299
imp 4286 4300
all 4301
* 753 1
= 4303 5
imp 4304 89
all 4305
imp 4306 89
+ 758 5
= 4308 760
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 757 4313
imp 4314 89
imp 4307 4315
imp 767 4316
all 4317
all 4318
= 995 462
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 460 4324
imp 4325 89
+ 995 5
= 4327 462
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 460 4332
imp 4333 89
imp 474 4334
imp 4326 4335
all 4336
all 4337
all 4338
spec 488 512 824
spec 4339 364 4340
spec 4319 5 4341
spec 4302 1 4342
spec 4269 4271 4343
mp 528 4344 824
= 3321 4076
imp 4346 89
all 4347
imp 4348 89
* 1052 519
s 4350
* 4351 127
s 4352
= 4255 4353
imp 4354 89
all 4355
imp 4356 89
* 4353 5
= 4255 4358
imp 4359 89
all 4360
imp 4361 89
imp 4357 4362
= 4287 17
imp 4364 89
all 4365
imp 4366 89
= 4287 69
imp 4368 89
all 4369
imp 4370 89
imp 4367 4371
all 4372
spec 249 4010 824
spec 4373 4013 4374
spec 4363 4270 4375
= 7 512
imp 4377 89
all 4378
imp 4379 89
* 6 519
s 4381
* 4382 1
= 4383 4353
imp 4384 89
all 4385
imp 4386 89
imp 4380 4387
spec 4388 5 824
mp 511 4389 824
mp 4349 4376 4390
mp 4247 4345 4391
intro 4392
intro 4393
gen 4394
gen 4395
mp 4091 4243 4396
intro 4397
mp 4094 4100 4398
intro 4399
mp 4062 824 4400
intro 4401
gen 4402
mp 4021 4044 4403
intro 4404
dne 4405
intro 4406
intro 4407
intro 4408
gen 4409
gen 4410
gen 4411
gen 4412
mp 552 4008 4413
intro 4414
mp 460 824 824
intro 4416
intro 4417
mp 468 824 4418
intro 4419
dne 4420
mp 460 824 4421
mp 466 824 824
intro 4423
intro 4424
mp 468 824 4425
intro 4426
dne 4427
+ 512 17
= 4429 4045
imp 4430 89
all 4431
imp 4432 89
= 3243 17
imp 4434 89
all 4435
+ 519 112
+ 2662 127
= 4437 4438
imp 4439 89
all 4440
imp 4441 89
* 8 2622
+ 4443 112
= 4429 4444
spec 4440 8 824
* 18 2657
+ 4447 127
= 2325 4448
* 5 2622
+ 4450 112
= 1 519
refl 512
law 4453
subst 4452 512 4451 824 4454
* 17 2657
+ 4456 127
+ 4457 1
= 4458 4448
* 2657 5
= 1 4460
refl 3243
law 4462
subst 4461 3243 17 824 4463
subst 1811 17 3243 4464 1913
+ 4457 4460
= 4466 1
* 127 364
* 1 4468
* 1 364
* 5 4468
* 5 364
+ 4472 112
+ 4471 4473
+ 5 4474
+ 4470 4475
+ 4469 4476
+ 1 4477
= 1 4448
= 4448 1
+ 4471 4472
+ 5 4481
+ 4470 4482
+ 4469 4483
+ 1 4484
+ 4485 112
* 364 512
* 5 4487
* 5 512
* 17 4487
* 17 512
+ 4490 4491
+ 17 4492
+ 4489 4493
+ 4488 4494
+ 5 4495
+ 4496 127
= 4497 1
+ 4484 112
+ 1 4499
+ 4495 127
+ 5 4501
= 4502 8
= 4501 1
+ 4483 112
+ 4469 4505
+ 4494 127
+ 4488 4507
+ 4488 1
= 4508 4509
= 4507 1
+ 4482 112
+ 4470 4512
+ 4493 127
+ 4489 4514
+ 4489 1
= 4515 4516
= 4514 1
+ 4481 112
+ 5 4519
+ 4492 127
+ 17 4521
= 4522 25
+ 4492 1
+ 4491 1
+ 4490 4525
= 4524 4526
* 512 519
* 112 4528
+ 4529 5
+ 4530 1
+ 4529 8
= 4531 4532
all 4533
spec 23 4471 824
spec 4534 4472 4535
spec 4527 112 4536
refl 4520
law 4538
subst 4523 4519 4474 4537 4539
+ 4493 1
+ 17 4524
= 4541 4542
+ 112 8
= 159 4544
all 4545
spec 23 5 824
spec 4546 4481 4547
spec 4543 112 4548
subst 4518 4520 4475 4540 4549
refl 4513
law 4551
subst 4517 4512 4475 4550 4552
+ 4494 1
+ 4489 4541
= 4554 4555
* 17 519
+ 4557 5
+ 4558 1
+ 4557 8
= 4559 4560
all 4561
spec 23 4470 824
spec 4562 4482 4563
spec 4556 112 4564
subst 4511 4513 4476 4553 4565
refl 4506
law 4567
subst 4510 4505 4476 4566 4568
+ 4495 1
+ 4488 4554
= 4570 4571
* 17 4528
+ 4573 5
+ 4574 1
+ 4573 8
= 4575 4576
all 4577
spec 23 4469 824
spec 4578 4483 4579
spec 4572 112 4580
subst 4504 4506 4477 4569 4581
refl 4500
law 4583
subst 4503 4499 4477 4582 4584
+ 4496 1
+ 5 4570
= 4586 4587
spec 23 1 824
spec 22 4484 4589
spec 4588 112 4590
subst 4498 4500 4478 4585 4591
= 4448 3418
= 4447 1
+ 4468 364
+ 51 4595
* 13 4596
+ 5 17
+ 4487 512
+ 51 4599
* 4598 4600
= 4601 1
+ 4469 4470
+ 1 4603
+ 4604 4482
+ 4488 4489
+ 5 4606
+ 4607 4493
= 4608 1
+ 4603 4482
+ 1 4610
+ 4606 4493
+ 5 4612
= 4613 8
+ 4606 1
+ 4488 4516
= 4615 4616
spec 4578 4470 4579
spec 4617 4482 4618
refl 4611
law 4620
subst 4614 4610 4484 4619 4621
+ 4607 1
+ 5 4615
= 4623 4624
spec 22 4603 4589
spec 4625 4482 4626
subst 4609 4611 4485 4622 4627
* 1 4596
* 5 4596
+ 4629 4630
* 5 4600
* 17 4600
+ 4632 4633
= 4634 1
+ 4604 4630
+ 4607 4633
= 4637 4623
= 4633 1
* 5 51
* 5 4595
+ 4640 4641
* 17 51
* 17 4599
+ 4643 4644
= 4645 1
+ 5 4641
+ 17 4644
= 4648 25
+ 4487 1
* 17 4650
+ 4490 70
= 4651 4652
* 112 8
+ 148 238
= 4654 4655
all 4656
spec 74 5 824
spec 4657 4468 4658
spec 4653 364 4659
refl 4647
law 4661
subst 4649 4641 4481 4660 4662
+ 1 4644
= 4645 4664
spec 53 5 824
refl 4642
law 4667
subst 4665 4640 5 4666 4668
subst 4646 4647 4482 4663 4669
* 17 216
+ 4643 70
= 4671 4672
spec 4657 51 4658
spec 4673 4595 4674
subst 4639 4642 4482 4670 4675
refl 4636
law 4677
subst 4638 4630 4482 4676 4678
+ 1 4633
= 4634 4680
= 4632 1
* 1 4595
+ 52 4683
* 5 4599
+ 4640 4685
= 4686 1
+ 1 4683
+ 5 4685
= 4689 8
* 5 4650
+ 4488 59
= 4691 4692
spec 74 1 824
spec 73 4468 4694
spec 4693 364 4695
refl 4688
law 4697
subst 4690 4683 4603 4696 4698
+ 1 4685
= 4686 4700
spec 53 1 824
refl 4684
law 4703
subst 4701 52 1 4702 4704
subst 4687 4688 4604 4699 4705
* 5 216
+ 4640 59
= 4707 4708
spec 73 51 4694
spec 4709 4595 4710
subst 4682 4684 4604 4706 4711
refl 4631
law 4713
subst 4681 4629 4604 4712 4714
subst 4635 4636 4605 4679 4715
* 4598 1
+ 59 70
= 4717 4718
spec 80 1 824
spec 79 5 4720
spec 4719 4596 4721
subst 4602 4631 4605 4716 4722
subst 4602 4605 4485 4628 4723
* 13 2622
* 4598 2657
= 4726 4717
= 2657 1
+ 4595 51
+ 4599 51
= 4730 1
+ 51 364
+ 4468 4732
+ 4487 216
+ 51 4650
= 4734 4735
+ 4528 8
+ 4528 1
+ 5 4738
= 4737 4739
all 4740
spec 34 4468 824
spec 4741 51 4742
spec 4736 364 4743
+ 364 51
+ 4468 4745
+ 512 51
+ 4487 4747
= 4748 4650
+ 1 512
= 1537 4750
spec 15 364 824
spec 4751 51 4752
refl 4746
law 4754
subst 4749 4745 4732 4753 4755
+ 4599 1
+ 4487 1537
= 4757 4758
+ 4528 5
+ 4760 1
= 4761 4737
all 4762
spec 23 4468 824
spec 4763 364 4764
spec 4759 51 4765
subst 4731 4746 4733 4756 4766
subst 4731 4733 4596 4744 4767
s 4595
= 1 4730
+ 4595 0
s 4771
+ 4599 0
s 4773
= 4774 193
add0 4595
law 4776
refl 4772
law 4778
subst 4775 4771 4595 4777 4779
addS 4595 0
law 4781
subst 4731 4772 4769 4780 4782
refl 4729
law 4784
subst 4770 4729 4769 4783 4785
= 2657 193
= 2656 1
+ 51 127
* 4789 364
* 4732 512
= 4791 1
+ 364 4468
spec 4751 4468 4752
+ 4125 4468
+ 717 4487
+ 1 4487
= 4796 4797
spec 56 364 824
refl 4795
law 4800
subst 4798 4125 364 4799 4801
* 4732 1
* 364 1
+ 55 4804
= 4803 4805
+ 51 5
* 4807 1
+ 55 59
= 4808 4809
all 4810
spec 80 51 824
spec 4811 127 4812
spec 4806 364 4813
subst 4792 4795 4793 4802 4814
subst 4792 4793 4595 4794 4815
* 1 512
= 2656 4817
= 563 1
+ 127 51
= 1454 3422
spec 15 127 824
spec 4821 51 4822
= 1 4745
= 4745 1
+ 127 0
s 4826
+ 364 0
s 4828
= 4829 193
add0 127
law 4831
refl 4827
law 4833
subst 4830 4826 127 4832 4834
addS 127 0
law 4836
subst 4825 4827 561 4835 4837
refl 4820
law 4839
subst 4824 4820 561 4838 4840
subst 4819 4820 4789 4823 4841
refl 2621
law 4843
subst 4818 561 4789 4842 4844
subst 4788 4790 4595 4816 4845
refl 2622
law 4847
subst 4787 2621 4595 4846 4848
subst 4728 4769 4729 4786 4849
subst 4728 4729 4596 4768 4850
refl 4725
law 4852
subst 4727 2622 4596 4851 4853
= 4447 2662
spec 3990 1 3991
refl 4443
law 4857
subst 4855 8 13 4856 4858
subst 4594 4725 4597 4854 4859
subst 4594 4597 4485 4724 4860
refl 4444
law 4862
subst 4593 4443 4485 4861 4863
subst 4480 4486 4478 4592 4864
subst 4479 4444 4478 4865 4863
+ 4475 4604
+ 4491 127
+ 4490 4868
+ 17 4869
+ 4870 4607
= 4871 1
+ 4470 4474
+ 4469 4873
+ 1 4874
+ 5 4875
+ 4489 4869
+ 4488 4877
+ 5 4878
+ 17 4879
= 4880 1
+ 5 4874
+ 1 4882
+ 17 4878
+ 5 4884
= 4885 8
= 4884 1
+ 5 4873
+ 4469 4888
+ 17 4877
+ 4488 4890
= 4891 4509
+ 17 4516
+ 4489 25
= 4893 4894
+ 5 113
= 4544 4896
all 4897
spec 34 5 824
spec 4898 4470 4899
spec 4895 4474 4900
refl 4889
law 4902
subst 4892 4888 4476 4901 4903
+ 17 4509
+ 4488 25
= 4905 4906
spec 4898 4469 4899
spec 4907 4873 4908
subst 4887 4889 4477 4904 4909
refl 4883
law 4911
subst 4886 4882 4477 4910 4912
spec 4898 1 4899
spec 32 4874 4914
subst 4881 4883 4478 4913 4915
+ 4474 4604
+ 5 4917
+ 4869 4607
+ 17 4919
= 4920 25
= 4919 1
+ 4470 4473
+ 4469 4923
+ 1 4924
+ 4471 4925
+ 4489 4868
+ 4488 4927
+ 5 4928
+ 4490 4929
= 4930 1
+ 4471 4924
+ 1 4932
+ 4490 4928
+ 5 4934
= 4935 8
= 4934 1
+ 4471 4923
+ 4469 4938
+ 4490 4927
+ 4488 4940
= 4941 4509
+ 4490 4516
+ 4490 1
+ 4489 4944
= 4943 4945
+ 4529 1
+ 5 4947
= 4532 4948
all 4949
spec 34 4471 824
spec 4950 4470 4951
spec 4946 4473 4952
refl 4939
law 4954
subst 4942 4938 4873 4953 4955
+ 4490 4509
+ 4488 4944
= 4957 4958
spec 4950 4469 4951
spec 4959 4923 4960
subst 4937 4939 4874 4956 4961
refl 4933
law 4963
subst 4936 4932 4874 4962 4964
+ 4490 8
+ 5 4944
= 4966 4967
spec 4950 1 4951
spec 4968 4924 4969
subst 4931 4933 4875 4965 4970
+ 4473 4604
+ 4471 4972
+ 4868 4607
+ 4490 4974
= 4975 4944
= 4974 1
+ 4470 112
+ 4469 4978
+ 1 4979
+ 4472 4980
+ 4489 127
+ 4488 4982
+ 5 4983
+ 4491 4984
= 4985 1
+ 4472 4979
+ 1 4987
+ 4491 4983
+ 5 4989
= 4990 8
= 4989 1
+ 4472 4978
+ 4469 4993
+ 4491 4982
+ 4488 4995
= 4996 4509
+ 4491 4516
+ 4489 4525
= 4998 4999
* 112 519
+ 5001 8
+ 5001 1
+ 5 5003
= 5002 5004
all 5005
spec 34 4472 824
spec 5006 4470 5007
spec 5000 112 5008
refl 4994
law 5010
subst 4997 4993 4923 5009 5011
+ 4491 4509
+ 4488 4525
= 5013 5014
spec 5006 4469 5007
spec 5015 4978 5016
subst 4992 4994 4924 5012 5017
refl 4988
law 5019
subst 4991 4987 4924 5018 5020
+ 4491 8
+ 5 4525
= 5022 5023
spec 5006 1 5007
spec 5024 4979 5025
subst 4986 4988 4925 5021 5026
+ 112 4604
+ 4472 5028
+ 127 4607
+ 4491 5030
= 5031 4525
= 5030 1
+ 112 4603
+ 1 5034
+ 127 4606
+ 5 5036
= 5037 8
= 5036 1
+ 112 4470
+ 4469 5040
+ 127 4489
+ 4488 5042
= 5043 4509
= 128 3418
spec 15 112 824
spec 5045 4470 5046
refl 5041
law 5048
subst 5044 5040 4978 5047 5049
+ 127 4509
+ 4488 128
= 5051 5052
+ 364 8
+ 5 1454
= 5054 5055
all 5056
spec 34 112 824
spec 5057 4469 5058
spec 5053 4470 5059
subst 5039 5041 4979 5050 5060
refl 5035
law 5062
subst 5038 5034 4979 5061 5063
+ 127 8
+ 5 128
= 5065 5066
spec 5057 1 5058
spec 5067 4603 5068
subst 5033 5035 4980 5064 5069
refl 5029
law 5071
subst 5032 5028 4980 5070 5072
+ 4868 1
+ 4491 128
= 5074 5075
+ 5001 5
+ 5077 1
= 5078 5002
all 5079
spec 23 4472 824
spec 5080 112 5081
spec 5076 4604 5082
subst 4977 5029 4981 5073 5083
subst 4977 4981 4925 5027 5084
refl 4973
law 5086
subst 4976 4972 4925 5085 5087
+ 4869 1
+ 4490 5074
= 5089 5090
spec 4534 4473 4535
spec 5091 4604 5092
subst 4922 4973 4926 5088 5093
subst 4922 4926 4875 4971 5094
refl 4918
law 5096
subst 4921 4917 4875 5095 5097
+ 4870 1
+ 17 5089
= 5099 5100
spec 4546 4474 4547
spec 5101 4604 5102
subst 4872 4918 4876 5098 5103
subst 4872 4876 4478 4916 5104
+ 4475 3243
+ 4870 4460
= 5107 5099
= 4460 1
* 4596 1
* 4600 5
= 5111 1
* 4595 1
+ 55 5113
* 4599 5
+ 1644 5115
= 5116 1
+ 1 5113
+ 5 5115
= 5119 8
= 5115 1
* 4468 1
+ 5122 4804
* 4487 5
* 512 5
+ 5124 5125
= 5126 1
+ 4469 4804
+ 4488 5125
= 5129 4509
* 512 1
= 5131 4817
spec 66 364 824
spec 5132 1 5133
refl 5128
law 5135
subst 5130 4804 4470 5134 5136
+ 1 5125
= 5126 5138
= 5124 1
* 127 4470
* 364 4489
= 5142 1
* 1 127
* 5144 364
* 4472 1
* 5 4804
= 5146 5147
spec 86 1 824
spec 85 127 5149
spec 5148 364 5150
* 127 1
* 5152 364
* 364 5
* 5154 512
= 5155 4817
= 4804 4470
spec 66 127 824
spec 5157 1 5158
refl 5153
law 5160
subst 5156 5152 5144 5159 5161
= 1 5155
* 5154 1
* 364 59
= 5164 5165
* 5125 1
* 512 59
= 5167 5168
all 5169
spec 86 127 824
spec 5170 1 5171
spec 5166 364 5172
subst 5163 5153 5141 5173 5161
subst 5143 5153 5145 5162 5174
subst 5143 5145 4469 5151 5175
* 127 4804
* 364 5125
= 5178 4804
refl 5177
law 5180
subst 5179 4804 4470 5134 5181
* 4487 1
* 364 5131
= 5183 5184
spec 5170 364 5171
spec 5185 1 5186
subst 5140 5177 5141 5182 5187
subst 5140 5141 4469 5176 5188
refl 5123
law 5190
subst 5139 5122 4469 5189 5191
subst 5127 5128 4603 5137 5192
* 4599 1
+ 5183 5131
= 5194 5195
* 4760 1
* 4528 1
+ 5198 59
= 5197 5199
all 5200
spec 80 4468 824
spec 5201 364 5202
spec 5196 1 5203
subst 5121 5123 4603 5193 5204
refl 5118
law 5206
subst 5120 5113 4603 5205 5207
+ 1 5115
= 5116 5209
spec 56 1 824
refl 5114
law 5212
subst 5210 55 1 5211 5213
subst 5117 5118 4604 5208 5214
* 4600 1
+ 55 5194
= 5216 5217
spec 4811 4595 4812
spec 5218 1 5219
subst 5112 5114 4604 5215 5220
= 4460 64
subst 5222 2622 4596 4851 4463
subst 5109 5110 4604 5221 5223
refl 5106
law 5225
subst 5108 3243 4604 5224 5226
+ 1 4460
= 4466 5228
= 4457 1
= 4457 3418
= 4456 1
= 4456 70
refl 4450
law 5234
subst 5233 2622 4596 4851 5235
subst 5232 4630 4482 4676 5236
refl 4451
law 5238
subst 5231 4450 4482 5237 5239
subst 5230 4512 4475 4550 5240
+ 4451 3243
refl 5242
law 5243
subst 5229 4451 4475 5241 5244
subst 4467 5106 4867 5227 5245
subst 4467 4867 4478 5105 5246
subst 4467 4478 4444 4866 5247
subst 4459 3243 17 4465 5248
subst 4449 4451 512 4455 5249
mp 4445 4446 5250
intro 5251
mp 4442 824 5252
intro 5253
gen 5254
mp 4436 824 5255
intro 5256
dne 5257
mp 4433 824 5258
intro 5259
gen 5260
mp 465 4428 5261
intro 5262
dne 5263
mp 479 4422 5264
intro 5265
intro 5266
intro 5267
gen 5268
gen 5269
gen 5270
gen 5271
gen 5272
mp 489 4415 5273
intro 5274
* 127 112
+ 5276 17
* 666 5277
+ 112 5278
= 5279 1
* 5 112
* 1 5281
* 17 112
* 1 5283
* 112 112
* 17 5285
* 1 5286
+ 17 5283
+ 5 5288
+ 5287 5289
+ 5284 5290
+ 5282 5291
+ 64 5292
* 5 5277
+ 5294 112
* 5295 561
+ 5296 17
= 1 5297
= 5297 1
+ 5287 5288
+ 5284 5300
+ 5282 5301
+ 64 5302
+ 5303 5
* 5 17
* 17 127
* 5 5306
* 112 127
* 5 5308
* 127 127
* 112 5310
* 5 5311
+ 112 5308
+ 5312 5313
+ 5309 5314
+ 5307 5315
+ 5305 5316
+ 5317 17
= 5318 1
+ 5302 5
+ 64 5320
+ 5316 17
+ 5305 5322
+ 5305 1
= 5323 5324
= 5322 1
+ 5301 5
+ 5282 5327
+ 5315 17
+ 5307 5329
+ 5307 1
= 5330 5331
= 5329 1
+ 5300 5
+ 5284 5334
+ 5314 17
+ 5309 5336
+ 5309 1
= 5337 5338
= 5336 1
+ 5288 5
+ 5287 5341
+ 5313 17
+ 5312 5343
+ 5312 1
= 5344 5345
= 5343 1
+ 5 5283
+ 17 5348
+ 112 25
+ 17 113
= 5350 5351
all 5067
spec 34 17 824
spec 5353 5 5354
spec 5352 5283 5355
+ 5283 5
+ 17 5357
+ 5308 17
+ 112 5359
= 5360 113
+ 5308 1
+ 1 5308
= 5362 5363
spec 15 5283 824
spec 5364 5 5365
refl 5358
law 5367
subst 5361 5357 5348 5366 5368
+ 5313 1
+ 112 5362
= 5370 5371
+ 2124 1
= 5373 5065
all 5374
spec 23 17 824
spec 5375 5283 5376
spec 5372 5 5377
subst 5347 5358 5349 5369 5378
subst 5347 5349 5289 5356 5379
refl 5342
law 5381
subst 5346 5341 5289 5380 5382
+ 5314 1
+ 5312 5370
= 5384 5385
* 364 364
* 127 5387
* 17 5388
+ 5389 5
+ 5390 1
+ 5389 8
= 5391 5392
all 5393
spec 23 5287 824
spec 5394 5288 5395
spec 5386 5 5396
subst 5340 5342 5290 5383 5397
refl 5335
law 5399
subst 5339 5334 5290 5398 5400
+ 5315 1
+ 5309 5384
= 5402 5403
* 17 4468
+ 5405 5
+ 5406 1
+ 5405 8
= 5407 5408
all 5409
spec 23 5284 824
spec 5410 5300 5411
spec 5404 5 5412
subst 5333 5335 5291 5401 5413
refl 5328
law 5415
subst 5332 5327 5291 5414 5416
+ 5316 1
+ 5307 5402
= 5418 5419
* 112 364
* 17 5421
+ 5422 5
+ 5423 1
+ 5422 8
= 5424 5425
all 5426
spec 23 5282 824
spec 5427 5301 5428
spec 5420 5 5429
subst 5326 5328 5292 5417 5430
refl 5321
law 5432
subst 5325 5320 5292 5431 5433
+ 5317 1
+ 5305 5418
= 5435 5436
+ 5357 1
+ 5283 8
= 5438 5439
all 5440
spec 23 64 824
spec 5441 5302 5442
spec 5437 5 5443
subst 5319 5321 5293 5434 5444
= 5297 42
= 5296 1
+ 5284 17
+ 64 5448
+ 51 112
* 5449 5450
+ 5309 112
+ 5305 5452
* 5453 4789
= 5454 1
+ 64 5282
+ 5456 5301
+ 5305 5307
+ 5458 1
+ 5305 5331
= 5459 5460
spec 5441 5282 5442
spec 5461 5301 5462
* 64 5450
* 5448 5450
+ 5464 5465
* 5305 4789
* 5452 4789
+ 5467 5468
= 5469 1
+ 5456 5465
+ 5458 5468
= 5472 5459
= 5468 1
+ 5284 5287
+ 5475 5288
+ 5309 5312
+ 5477 1
+ 5309 5345
= 5478 5479
spec 5410 5287 5411
spec 5480 5288 5481
* 5284 5450
* 17 5450
+ 5483 5484
* 5309 4789
* 112 4789
+ 5486 5487
= 5488 1
+ 5475 5484
+ 5477 5487
= 5491 5478
= 5487 1
+ 4643 5283
* 112 51
+ 5495 5308
= 5496 5363
spec 53 17 824
refl 5494
law 5499
subst 5497 4643 17 5498 5500
* 112 216
+ 5495 238
= 5502 5503
* 127 8
* 127 5
+ 5506 5152
= 5505 5507
all 5508
spec 74 17 824
spec 5509 51 5510
spec 5504 112 5511
subst 5493 5494 5288 5501 5512
refl 5490
law 5514
subst 5492 5484 5288 5513 5515
+ 1 5487
= 5488 5517
= 5486 1
* 5284 51
* 5284 112
+ 5520 5521
* 5309 51
* 5309 127
+ 5523 5524
= 5525 1
+ 5284 5521
+ 5309 5524
= 5528 5338
= 5524 1
* 5283 112
* 1 5531
* 5308 127
* 5 5533
= 5534 59
* 5308 1
* 112 5152
= 5536 5537
* 5506 1
* 127 59
= 5539 5540
all 5541
spec 86 17 824
spec 5542 112 5543
spec 5538 112 5544
refl 5532
law 5546
subst 5535 5531 5286 5545 5547
* 5309 1
* 5 5536
= 5549 5550
spec 85 5283 5149
spec 5551 112 5552
subst 5530 5532 5287 5548 5553
refl 5527
law 5555
subst 5529 5521 5287 5554 5556
+ 1 5524
= 5525 5558
spec 53 5284 824
refl 5522
law 5561
subst 5559 5520 5284 5560 5562
subst 5526 5527 5475 5557 5563
* 5309 216
+ 5523 5549
= 5565 5566
* 5405 8
* 5405 5
* 5405 1
+ 5569 5570
= 5568 5571
all 5572
spec 74 5284 824
spec 5573 51 5574
spec 5567 112 5575
subst 5519 5522 5475 5564 5576
refl 5485
law 5578
subst 5518 5483 5475 5577 5579
subst 5489 5490 5476 5516 5580
* 5452 1
+ 5549 238
= 5582 5583
* 5406 1
+ 5570 59
= 5585 5586
all 5587
spec 80 5284 824
spec 5588 17 5589
spec 5584 5450 5590
subst 5474 5485 5476 5581 5591
subst 5474 5476 5301 5482 5592
refl 5471
law 5594
subst 5473 5465 5301 5593 5595
+ 1 5468
= 5469 5597
= 5467 1
* 64 51
* 64 112
+ 5600 5601
* 5305 51
* 5305 127
+ 5603 5604
= 5605 1
+ 64 5601
+ 5305 5604
= 5608 5324
* 5305 1
* 5 70
= 5610 5611
spec 85 5 5149
spec 5612 112 5613
refl 5607
law 5615
subst 5609 5601 5282 5614 5616
+ 1 5604
= 5605 5618
spec 53 64 824
refl 5602
law 5621
subst 5619 5600 64 5620 5622
subst 5606 5607 5456 5617 5623
* 5305 216
+ 5603 5610
= 5625 5626
* 5283 8
* 5283 5
* 5283 1
+ 5629 5630
= 5628 5631
all 5632
spec 74 64 824
spec 5633 51 5634
spec 5627 112 5635
subst 5599 5602 5456 5624 5636
refl 5466
law 5638
subst 5598 5464 5456 5637 5639
subst 5470 5471 5457 5596 5640
* 5453 1
+ 5610 5582
= 5642 5643
* 5357 1
+ 5630 59
= 5645 5646
all 5647
spec 80 64 824
spec 5648 5448 5649
spec 5644 5450 5650
subst 5455 5466 5457 5641 5651
subst 5455 5457 5303 5463 5652
* 5449 283
* 5453 561
= 5655 5642
= 561 1
+ 112 51
spec 5045 51 5046
= 1 4820
= 4820 1
+ 112 0
s 5662
= 4827 193
add0 112
law 5665
refl 5663
law 5667
subst 5664 5662 112 5666 5668
addS 112 0
law 5670
subst 5661 5663 283 5669 5671
refl 5658
law 5673
subst 5660 5658 283 5672 5674
subst 5657 5658 5450 5659 5675
refl 5654
law 5677
subst 5656 283 5450 5676 5678
* 1 561
= 5296 5680
= 5295 1
+ 64 5284
+ 5683 17
+ 5305 5309
+ 5685 1
+ 5305 5338
= 5686 5687
spec 5441 5284 5442
spec 5688 17 5689
= 5295 2325
= 5294 1
* 1 5348
* 5 25
+ 5305 59
= 5694 5695
spec 73 5 4694
spec 5696 5283 5697
= 5294 59
= 5277 1
= 5277 42
= 5152 5144
spec 66 112 824
spec 5702 17 5703
refl 445
law 5705
subst 5701 348 5283 5704 5706
subst 5700 5357 5348 5366 5707
refl 448
law 5709
subst 5699 445 5348 5708 5710
subst 5692 5693 5683 5698 5711
refl 449
law 5713
subst 5691 448 5683 5712 5714
subst 5682 5684 5449 5690 5715
refl 450
law 5717
subst 5681 449 5449 5716 5718
subst 5447 5654 5451 5679 5719
subst 5447 5451 5303 5653 5720
refl 451
law 5722
subst 5446 450 5303 5721 5723
subst 5299 5304 5293 5445 5724
subst 5298 451 5293 5725 5723
+ 5287 5348
+ 5284 5727
+ 5282 5728
+ 64 5729
+ 17 5730
+ 17 5308
+ 5312 5732
+ 5309 5733
+ 5307 5734
+ 5305 5735
+ 112 5736
= 5737 1
+ 17 5729
+ 64 5739
+ 112 5735
+ 5305 5741
= 5742 5324
= 5741 1
+ 17 5728
+ 5282 5745
+ 112 5734
+ 5307 5747
= 5748 5331
= 5747 1
+ 17 5727
+ 5284 5751
+ 112 5733
+ 5309 5753
= 5754 5338
= 5753 1
+ 5287 5349
+ 112 5732
+ 5312 5758
= 5759 5345
refl 5757
law 5761
subst 5760 5349 5289 5356 5762
+ 112 5345
+ 5312 113
= 5764 5765
spec 5353 5287 5354
spec 5766 5348 5767
subst 5756 5757 5290 5763 5768
refl 5752
law 5770
subst 5755 5751 5290 5769 5771
+ 112 5338
+ 5309 113
= 5773 5774
spec 5353 5284 5354
spec 5775 5727 5776
subst 5750 5752 5291 5772 5777
refl 5746
law 5779
subst 5749 5745 5291 5778 5780
+ 112 5331
+ 5307 113
= 5782 5783
spec 5353 5282 5354
spec 5784 5728 5785
subst 5744 5746 5292 5781 5786
refl 5740
law 5788
subst 5743 5739 5292 5787 5789
+ 112 5324
+ 5305 113
= 5791 5792
spec 5353 64 5354
spec 5793 5729 5794
subst 5738 5740 5293 5790 5795
= 5279 113
= 5278 1
* 1 112
+ 1 5799
+ 51 5800
* 5801 5348
* 5 127
+ 5 5803
+ 51 5804
* 5805 5732
= 5806 1
+ 5282 5475
+ 64 5808
+ 5348 5809
+ 5307 5477
+ 5305 5811
+ 5732 5812
= 5813 1
+ 5287 5283
+ 5284 5815
+ 5282 5816
+ 64 5817
+ 5 5818
+ 5312 5308
+ 5309 5820
+ 5307 5821
+ 5305 5822
+ 17 5823
= 5824 1
+ 5 5817
+ 64 5826
+ 17 5822
+ 5305 5828
= 5829 5324
= 5828 1
+ 5 5816
+ 5282 5832
+ 17 5821
+ 5307 5834
= 5835 5331
= 5834 1
+ 5 5815
+ 5284 5838
+ 17 5820
+ 5309 5840
= 5841 5338
+ 17 5345
+ 5312 25
= 5843 5844
spec 4898 5287 4899
spec 5845 5283 5846
refl 5839
law 5848
subst 5842 5838 5727 5847 5849
+ 17 5338
+ 5309 25
= 5851 5852
spec 4898 5284 4899
spec 5853 5815 5854
subst 5837 5839 5728 5850 5855
refl 5833
law 5857
subst 5836 5832 5728 5856 5858
+ 17 5331
+ 5307 25
= 5860 5861
spec 4898 5282 4899
spec 5862 5816 5863
subst 5831 5833 5729 5859 5864
refl 5827
law 5866
subst 5830 5826 5729 5865 5867
+ 17 5324
+ 5305 25
= 5869 5870
spec 4898 64 4899
spec 5871 5817 5872
subst 5825 5827 5730 5868 5873
+ 5283 5809
+ 5 5875
+ 5308 5812
+ 17 5877
= 5878 25
= 5877 1
+ 5283 5808
+ 64 5881
+ 5308 5811
+ 5305 5883
= 5884 5324
= 5883 1
+ 5283 5475
+ 5282 5887
+ 5308 5477
+ 5307 5889
= 5890 5331
= 5889 1
+ 5283 5287
+ 5284 5893
+ 5308 5312
+ 5309 5895
= 5896 5338
spec 5364 5287 5365
refl 5894
law 5899
subst 5897 5893 5815 5898 5900
+ 5308 5338
+ 5309 5362
= 5902 5903
+ 4468 8
+ 4468 1
+ 5 5906
= 5905 5907
all 5908
spec 34 5283 824
spec 5909 5284 5910
spec 5904 5287 5911
subst 5892 5894 5816 5901 5912
refl 5888
law 5914
subst 5891 5887 5816 5913 5915
+ 5308 5331
+ 5307 5362
= 5917 5918
spec 5909 5282 5910
spec 5919 5475 5920
subst 5886 5888 5817 5916 5921
refl 5882
law 5923
subst 5885 5881 5817 5922 5924
+ 5308 5324
+ 5305 5362
= 5926 5927
spec 5909 64 5910
spec 5928 5808 5929
subst 5880 5882 5818 5925 5930
refl 5876
law 5932
subst 5879 5875 5818 5931 5933
+ 5732 1
+ 17 5362
= 5935 5936
spec 4546 5283 4547
spec 5937 5809 5938
subst 5814 5876 5819 5934 5939
subst 5814 5819 5730 5874 5940
* 51 5348
* 5800 5348
+ 5942 5943
* 51 5732
* 5804 5732
+ 5945 5946
= 5947 1
+ 5348 5943
+ 5732 5946
= 5950 5935
= 5946 1
+ 5282 5287
+ 5683 5953
+ 5307 5312
+ 5685 5955
= 5956 1
+ 5284 5953
+ 64 5958
+ 5309 5955
+ 5305 5960
= 5961 5324
+ 5309 5331
+ 5307 5338
= 5963 5964
+ 5405 1
+ 5 5966
= 5408 5967
all 5968
spec 34 5284 824
spec 5969 5282 5970
spec 5965 5287 5971
refl 5959
law 5973
subst 5962 5958 5808 5972 5974
spec 5688 5953 5689
subst 5957 5959 5809 5975 5976
* 5799 5348
+ 5693 5978
* 5 5732
* 5803 5732
+ 5980 5981
= 5982 1
+ 5683 5978
+ 5685 5981
= 5985 5686
= 5981 1
* 5799 5
* 5799 5283
+ 5988 5989
* 5803 17
* 5803 5308
+ 5991 5992
= 5993 1
+ 5282 5989
+ 5307 5992
= 5996 5331
= 5992 1
* 112 5283
* 1 5999
* 127 5308
* 5 6001
= 6002 59
= 6001 1
* 348 112
* 5276 127
= 6006 5144
refl 6005
law 6008
subst 6007 348 5283 5704 6009
= 1 6006
* 5276 1
* 127 238
= 6012 6013
all 5166
spec 86 112 824
spec 6015 17 6016
spec 6014 112 6017
subst 6011 6005 5999 6018 6009
subst 6004 6005 5531 6010 6019
subst 6004 5531 5286 5545 6020
refl 6000
law 6022
subst 6003 5999 5286 6021 6023
* 5803 1
* 5 5152
= 6025 6026
spec 85 112 5149
spec 6027 5283 6028
subst 5998 6000 5287 6024 6029
refl 5995
law 6031
subst 5997 5989 5287 6030 6032
+ 1 5992
= 5993 6034
= 5991 1
* 1 148
* 5 146
= 6038 59
spec 5702 5 5703
refl 6037
law 6041
subst 6039 148 5281 6040 6042
spec 6027 5 6028
subst 6036 6037 5282 6043 6044
refl 5990
law 6046
subst 6035 5988 5282 6045 6047
subst 5994 5995 5953 6033 6048
* 5803 25
+ 5991 6025
= 6050 6051
* 17 364
* 6053 8
* 6053 5
* 6053 1
+ 6055 6056
= 6054 6057
all 6058
spec 74 5799 824
spec 6059 5 6060
spec 6052 5283 6061
subst 5987 5990 5953 6049 6062
refl 5984
law 6064
subst 5986 5978 5953 6063 6065
+ 1 5981
= 5982 6067
refl 5979
law 6069
subst 6068 5693 5683 5698 6070
subst 5983 5984 5954 6066 6071
* 5804 1
+ 59 6025
= 6073 6074
spec 79 5799 4720
spec 6075 5348 6076
subst 5952 5979 5954 6072 6077
subst 5952 5954 5809 5977 6078
refl 5949
law 6080
subst 5951 5943 5809 6079 6081
+ 1 5946
= 5947 6083
= 5945 1
* 51 5283
+ 1644 6086
* 51 5308
+ 1615 6088
= 6089 1
+ 5 6086
+ 17 6088
= 6092 25
spec 56 5283 824
refl 6091
law 6095
subst 6093 6086 5283 6094 6096
+ 1 6088
= 6089 6098
refl 6087
law 6100
subst 6099 1644 5 1654 6101
subst 6090 6091 5348 6097 6102
* 51 25
+ 1615 55
= 6104 6105
* 51 8
+ 1644 55
= 6107 6108
all 6109
spec 74 51 824
spec 6110 5 6111
spec 6106 5283 6112
subst 6085 6087 5348 6103 6113
refl 5944
law 6115
subst 6084 5942 5348 6114 6116
subst 5948 5949 5810 6082 6117
* 5805 1
+ 55 6073
= 6119 6120
spec 4811 5800 4812
spec 6121 5348 6122
subst 5807 5944 5810 6118 6123
subst 5807 5810 5730 5941 6124
* 5801 445
* 5805 5277
= 6127 6119
refl 6126
law 6129
subst 6128 445 5348 5708 6130
* 1 5277
= 5278 6132
= 666 1
+ 5800 51
+ 5804 51
= 6136 1
+ 51 5799
+ 1 6138
+ 5 216
+ 51 8
= 6140 6141
spec 34 1 824
spec 33 51 6143
spec 6142 5799 6144
+ 5799 51
+ 1 6146
+ 5803 51
+ 5 6148
= 6149 8
+ 5803 1
+ 1 5803
= 6151 6152
spec 15 5799 824
spec 6153 51 6154
refl 6147
law 6156
subst 6150 6146 6138 6155 6157
+ 5804 1
+ 5 6151
= 6159 6160
spec 22 5799 4589
spec 6161 51 6162
subst 6137 6147 6139 6158 6163
subst 6137 6139 5801 6145 6164
s 5800
= 1 6136
+ 5800 0
s 6168
+ 5804 0
s 6170
= 6171 193
add0 5800
law 6173
refl 6169
law 6175
subst 6172 6168 5800 6174 6176
addS 5800 0
law 6178
subst 6137 6169 6166 6177 6179
refl 6135
law 6181
subst 6167 6135 6166 6180 6182
= 666 193
= 568 1
* 5450 1
* 4789 5
= 6187 1
+ 55 238
+ 1644 5506
= 6190 1
+ 1 238
+ 5 5506
= 6193 8
spec 5702 1 5703
refl 6192
law 6196
subst 6194 238 5799 6195 6197
+ 1 5506
= 6190 6199
refl 6189
law 6201
subst 6200 55 1 5211 6202
subst 6191 6192 5800 6198 6203
* 4789 1
+ 55 5152
= 6205 6206
spec 4811 112 4812
spec 6207 1 6208
subst 6188 6189 5800 6204 6209
= 568 64
refl 288
law 6212
subst 6211 283 5450 5676 6213
subst 6185 6186 5800 6210 6214
refl 444
law 6216
subst 6184 288 5800 6215 6217
subst 6134 6166 6135 6183 6218
subst 6134 6135 5801 6165 6219
refl 446
law 6221
subst 6133 444 5801 6220 6222
subst 5798 6126 5802 6131 6223
subst 5798 5802 5730 6125 6224
refl 447
law 6226
subst 5797 446 5730 6225 6227
subst 5280 5731 5293 5796 6228
subst 5280 5293 451 5726 6229
gen 6230
gen 6231
gen 6232
gen 6233
mp 456 5275 6234
intro 6235
imp 423 4017
all 6237
imp 6238 89
all 6239
imp 6240 89
imp 204 6241
all 6242
spec 6242 1 824
spec 92 1 824
mp 92 6244 6245
intro 6246
imp 287 4017
all 6248
imp 6249 89
all 6250
imp 6251 89
imp 379 6252
imp 6242 6253
all 6254
= 7 0
imp 6256 89
all 6257
imp 6258 89
imp 6259 434
all 6260
imp 6261 89
all 6262
imp 6263 89
imp 97 6264
ind 6242
* 6 112
s 6267
* 6268 1
* 303 0
s 6270
= 6269 6271
imp 6272 89
all 6273
imp 6274 89
imp 6259 6275
all 6276
spec 6262 0 824
spec 181 1 824
imp 97 186
imp 940 6280
= 665 17
imp 6282 89
all 6283
imp 6284 89
imp 108 964
imp 6285 6286
all 6287
spec 125 193 824
spec 6288 0 6289
spec 6281 1 6290
mp 6259 6291 824
spec 97 1 824
mp 97 6292 6293
mp 180 6279 6294
intro 6295
dne 6296
intro 6297
gen 6298
mp 6277 6278 6299
intro 6300
intro 6301
mp 6265 6266 6302
spec 3202 5 3203
mp 102 6304 3205
mp 379 6305 824
mp 204 824 6306
= 7 561
imp 6308 89
all 6309
imp 6310 89
* 2657 17
s 6312
= 4027 6313
imp 6314 89
all 6315
imp 6316 89
imp 6311 6317
all 6318
imp 6319 89
all 6320
imp 6321 89
* 384 5
= 6323 4212
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
= 169 112
imp 6330 89
all 6331
imp 6332 89
* 514 5
= 6334 4223
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 889 6341
imp 4161 6342
imp 2655 6343
imp 2648 6344
imp 1810 2705
imp 229 6346
all 6347
* 685 5
s 4255
= 6349 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 379 6357
imp 2787 6358
imp 6348 6359
imp 2701 6360
all 6361
= 216 519
imp 6363 89
all 6364
imp 6365 89
= 59 690
imp 6367 89
all 6368
imp 6369 89
imp 363 6370
imp 229 6371
all 6372
* 830 5
* 2864 1
s 6375
= 6374 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 379 6383
imp 375 6384
imp 6373 6385
imp 6366 6386
all 6387
all 6388
spec 400 112 824
spec 6389 17 6390
spec 6362 17 6391
spec 6345 5 6392
mp 359 6393 824
mp 371 6394 824
mp 879 6395 881
mp 6333 6396 824
= 7 563
imp 6398 89
all 6399
imp 6400 89
* 4351 17
s 6402
= 4383 6403
imp 6404 89
all 6405
imp 6406 89
imp 6401 6407
all 6408
imp 6409 89
all 6410
imp 6411 89
= 7 1052
imp 6413 89
all 6414
imp 6415 89
* 2949 1
* 2983 17
s 6418
= 6417 6419
imp 6420 89
all 6421
imp 6422 89
imp 6416 6423
all 6424
imp 6425 89
all 6426
imp 6427 89
* 127 6403
+ 6429 17
* 4351 6430
s 6431
= 4383 6432
imp 6433 89
all 6434
imp 6435 89
imp 6401 6436
all 6437
* 17 4212
+ 6439 1
spec 6426 6440 824
* 830 1
= 6442 5
imp 6443 89
all 6444
imp 6445 89
s 4460
* 4076 6447
* 112 6447
+ 6449 5
* 2657 6450
s 6451
= 1 6432
* 4351 1
s 6454
* 127 6455
+ 6456 1
* 4351 6457
s 6458
* 4353 6455
= 6459 6460
* 2983 1
s 6462
* 5 6463
+ 6464 1
* 2983 6465
s 6466
* 2983 5
s 6468
* 6469 6463
= 6467 6470
all 6471
spec 411 2657 824
spec 6472 112 6473
spec 6461 5 6474
refl 6452
law 6476
subst 6453 6452 6448 6475 6477
= 1 127
imp 6479 89
* 4353 6403
= 4383 6481
imp 6482 89
all 6483
imp 6484 89
* 2983 364
s 6486
= 6442 6487
imp 6488 89
all 6489
imp 6490 89
* 6487 5
= 6442 6492
imp 6493 89
all 6494
imp 6495 89
imp 6491 6496
= 4303 17
imp 6498 89
all 6499
imp 6500 89
= 4303 69
imp 6502 89
all 6503
imp 6504 89
imp 6501 6505
all 6506
* 193 512
s 6508
spec 249 6509 824
spec 6507 4076 6510
spec 6497 6447 6511
= 7 364
imp 6513 89
all 6514
imp 6515 89
= 6417 6487
imp 6517 89
all 6518
imp 6519 89
imp 4380 6520
spec 6521 1 824
spec 209 127 3966
spec 252 1 824
spec 251 127 6524
mp 6401 6525 824
mp 2038 6523 6526
mp 6480 6527 824
mp 6516 6522 6528
mp 4387 6512 6529
mp 6485 824 6530
intro 6531
* 2983 112
s 6533
* 6487 6534
= 6417 6535
imp 6536 89
all 6537
imp 6538 89
subst 3438 1 127 824 3558
* 1052 690
s 6541
* 6542 1
= 6543 5
imp 6544 89
all 6545
imp 6546 89
* 6447 4076
= 1 6481
* 4353 1
* 1 4353
= 6550 6551
spec 66 4076 824
spec 6552 6447 6553
refl 6448
law 6555
subst 6549 6448 6548 6554 6556
* 563 519
s 6558
* 6559 1
= 6560 6403
imp 6561 89
all 6562
imp 6563 89
= 6543 6534
imp 6565 89
all 6566
imp 6567 89
* 6534 5
= 6543 6569
imp 6570 89
all 6571
imp 6572 89
imp 6568 6573
* 1147 751
s 6575
* 6576 1
= 6577 17
imp 6578 89
all 6579
imp 6580 89
= 6577 69
imp 6582 89
all 6583
imp 6584 89
imp 6581 6585
all 6586
* 561 512
s 6588
spec 249 6589 824
spec 6587 6447 6590
spec 6574 4076 6591
* 6589 17
= 6593 6447
spec 6562 17 824
mp 6594 6595 824
intro 6596
mp 6564 6592 6597
subst 6547 6548 6448 6557 6598
subst 6539 127 1 6540 6599
mp 6485 824 6600
intro 6601
mp 6480 6532 6602
intro 6603
dne 6604
subst 6446 6448 6452 6478 6605
intro 6606
gen 6607
mp 6438 6441 6608
intro 6609
mp 6428 824 6610
intro 6611
gen 6612
mp 6326 824 6613
intro 6614
dne 6615
mp 6412 824 6616
intro 6617
gen 6618
mp 6329 6397 6619
intro 6620
dne 6621
mp 6322 824 6622
intro 6623
gen 6624
mp 6240 6307 6625
intro 6626
dne 6627
intro 6628
intro 6629
gen 6630
mp 6255 6303 6631
mp 6243 6247 6632
intro 6633
intro 6634
gen 6635
gen 6636
mp 443 6236 6637
intro 6638
s 148
* 17 6640
+ 6641 5
* 112 6642
s 6643
= 6644 1
* 17 17
* 5 6646
* 1 6647
* 1 17
+ 6649 5305
+ 6648 6650
+ 51 6651
s 348
* 6653 6640
= 1 6654
= 6654 1
+ 51 5305
+ 51 6649
* 6657 6658
+ 51 5283
+ 51 5281
* 6660 6661
= 6662 1
+ 6648 5305
+ 6658 6664
* 5 5286
+ 6666 5283
+ 6661 6667
= 6668 1
+ 6649 6664
+ 51 6670
+ 5281 6667
+ 51 6672
= 6673 216
+ 6666 1
+ 5281 6675
+ 5281 1
+ 6666 6677
= 6676 6678
+ 5306 8
+ 5306 1
+ 5 6681
= 6680 6682
all 6683
spec 34 6649 824
spec 6684 6648 6685
spec 6679 5305 6686
refl 6671
law 6688
subst 6674 6670 6651 6687 6689
+ 6661 1
+ 51 6677
= 6691 6692
+ 4807 1
= 6694 6141
all 6695
spec 23 51 824
spec 6696 6649 6697
spec 6693 6664 6698
subst 6669 6671 6652 6690 6699
* 51 6658
* 5305 6658
+ 6701 6702
* 51 6661
* 5283 6661
+ 6704 6705
= 6706 1
+ 6658 6702
+ 6661 6705
= 6709 6691
= 6705 1
+ 5305 6648
+ 5283 1
+ 1 5283
= 6713 6714
spec 15 5305 824
spec 6715 6648 6716
* 5305 6649
+ 5603 6718
* 5283 51
* 5283 5281
+ 6720 6721
= 6722 1
+ 5305 6718
+ 5283 6721
= 6725 6713
= 6721 1
* 1 6646
* 5 6728
* 5 5285
* 17 6730
= 6731 1
* 64 6646
spec 5612 6646 5613
* 59 6646
* 69 5285
* 1 5285
= 6736 6737
= 70 6649
spec 66 5 824
spec 6739 1 6740
refl 6735
law 6742
subst 6738 59 64 6741 6743
= 1 6736
* 148 1
* 112 59
= 6746 6747
all 6748
spec 86 5 824
spec 6749 1 6750
spec 84 6646 6751
subst 6745 6735 6729 6752 6743
subst 6732 6735 6733 6744 6753
subst 6732 6733 6648 6734 6754
* 17 6649
* 5 6756
* 112 5281
* 17 6758
= 6759 70
= 6758 1
* 6649 17
* 5281 1
* 5 238
= 6763 6764
spec 85 17 5149
spec 6765 17 6766
* 70 17
* 148 112
= 6769 5799
= 238 5799
spec 66 17 824
spec 6771 1 6772
refl 6768
law 6774
subst 6770 70 6649 6773 6775
= 1 6769
spec 5542 1 5543
spec 6748 17 6778
subst 6777 6768 6756 6779 6775
subst 6761 6768 6762 6776 6780
subst 6761 6762 6728 6767 6781
refl 6757
law 6783
subst 6760 6756 6728 6782 6784
* 17 238
= 5630 6786
spec 6749 17 6750
spec 6787 6649 6788
subst 6727 6757 6729 6785 6789
subst 6727 6729 6648 6755 6790
refl 6724
law 6792
subst 6726 6718 6648 6791 6793
+ 1 6721
= 6722 6795
spec 53 5305 824
refl 6719
law 6798
subst 6796 5603 5305 6797 6799
subst 6723 6724 6712 6794 6800
* 5283 216
+ 6720 5630
= 6802 6803
* 5308 8
* 5308 5
+ 6806 5536
= 6805 6807
all 6808
spec 74 5305 824
spec 6809 51 6810
spec 6804 6649 6811
subst 6711 6719 6712 6801 6812
subst 6711 6712 6664 6717 6813
refl 6708
law 6815
subst 6710 6702 6664 6814 6816
+ 1 6705
= 6706 6818
= 6704 1
* 51 51
* 51 6649
+ 6821 6822
* 51 5281
+ 6821 6824
= 6825 1
+ 51 6822
+ 51 6824
= 6828 216
spec 56 6649 824
refl 6827
law 6831
subst 6829 6822 6649 6830 6832
+ 1 6824
= 6825 6834
spec 56 51 824
refl 6823
law 6837
subst 6835 6821 51 6836 6838
subst 6826 6827 6658 6833 6839
* 51 216
+ 6821 55
= 6841 6842
spec 6110 51 6111
spec 6843 6649 6844
subst 6820 6823 6658 6840 6845
refl 6703
law 6847
subst 6819 6701 6658 6846 6848
subst 6707 6708 6665 6817 6849
* 6660 1
+ 55 5630
= 6851 6852
spec 4811 5305 4812
spec 6853 6658 6854
subst 6663 6703 6665 6850 6855
subst 6663 6665 6652 6700 6856
* 6657 402
* 6660 6640
= 6859 6851
= 6640 1
+ 6649 51
+ 1 5281
= 6677 6863
spec 15 6649 824
spec 6864 51 6865
s 6649
+ 5281 51
= 1 6868
= 6868 1
+ 6649 0
s 6871
+ 5281 0
s 6873
= 6874 193
add0 6649
law 6876
refl 6872
law 6878
subst 6875 6871 6649 6877 6879
addS 6649 0
law 6881
subst 6870 6872 6867 6880 6882
refl 6862
law 6884
subst 6869 6862 6867 6883 6885
= 6640 193
refl 402
law 6888
subst 6887 70 6649 6773 6889
subst 6861 6867 6862 6886 6890
subst 6861 6862 6658 6866 6891
refl 6858
law 6893
subst 6860 402 6658 6892 6894
* 1 6640
= 6654 6896
= 6653 1
+ 5305 51
spec 6715 51 6716
s 5305
+ 5283 51
= 1 6902
= 6902 1
+ 5305 0
s 6905
+ 5283 0
s 6907
= 6908 193
add0 5305
law 6910
refl 6906
law 6912
subst 6909 6905 5305 6911 6913
addS 5305 0
law 6915
subst 6904 6906 6901 6914 6916
refl 6899
law 6918
subst 6903 6899 6901 6917 6919
= 6653 193
spec 6771 5 6772
refl 407
law 6923
subst 6921 69 5305 6922 6924
subst 6898 6901 6899 6920 6925
subst 6898 6899 6657 6900 6926
refl 408
law 6928
subst 6897 407 6657 6927 6929
subst 6656 6858 6659 6895 6930
subst 6656 6659 6652 6857 6931
subst 6655 408 6652 6932 6929
+ 6651 51
+ 5281 5283
+ 6666 6935
+ 6936 51
= 6937 1
+ 51 6650
+ 6648 6939
+ 6666 216
+ 51 6675
= 6941 6942
* 17 5311
+ 6944 8
+ 6944 1
+ 5 6946
= 6945 6947
all 6948
spec 34 6648 824
spec 6949 51 6950
spec 6943 6650 6951
+ 6650 51
+ 6648 6953
+ 6935 51
+ 6666 6955
= 6956 6675
= 6955 1
+ 6649 6657
+ 5281 216
= 6960 6692
spec 6684 51 6685
spec 6961 5305 6962
+ 6649 6899
+ 5281 6902
= 6965 6677
refl 6964
law 6967
subst 6966 6899 6657 6900 6968
+ 6935 1
+ 5281 6713
= 6970 6971
+ 5306 5
+ 6973 1
= 6974 6680
all 6975
spec 23 6649 824
spec 6976 5305 6977
spec 6972 51 6978
subst 6958 6964 6959 6969 6979
subst 6958 6959 6939 6963 6980
refl 6954
law 6982
subst 6957 6953 6939 6981 6983
+ 6936 1
+ 6666 6970
= 6985 6986
+ 6944 5
+ 6988 1
= 6989 6945
all 6990
spec 23 6648 824
spec 6991 6650 6992
spec 6987 51 6993
subst 6938 6954 6940 6984 6994
subst 6938 6940 6652 6952 6995
s 6651
= 1 6937
+ 6651 0
s 6999
+ 6936 0
s 7001
= 7002 193
add0 6651
law 7004
refl 7000
law 7006
subst 7003 6999 6651 7005 7007
addS 6651 0
law 7009
subst 6938 7000 6997 7008 7010
refl 6934
law 7012
subst 6998 6934 6997 7011 7013
= 6644 193
= 6643 1
* 1 5305
+ 7017 5
+ 1 7018
* 17 7019
* 5 5283
+ 7021 17
+ 5 7022
* 112 7023
= 7024 1
* 17 7018
+ 70 7026
* 112 7022
+ 148 7028
= 7029 1
+ 6649 7026
+ 5281 7028
= 7032 6677
= 7028 1
* 17 7017
+ 7035 69
* 112 7021
+ 7037 348
= 7038 1
+ 6648 69
+ 6666 348
= 7041 6675
refl 7040
law 7043
subst 7042 69 5305 6922 7044
+ 1 348
= 7038 7046
= 7037 1
* 17 5305
* 1 7049
* 5 5999
= 7051 59
= 5999 1
* 5305 17
spec 6787 17 6788
* 69 17
= 6005 5799
refl 7056
law 7058
subst 7057 69 5305 6922 7059
= 1 6005
* 348 1
* 112 70
= 7062 7063
spec 5542 5 5543
spec 7064 17 7065
subst 7061 7056 7049 7066 7059
subst 7053 7056 7054 7060 7067
subst 7053 7054 6647 7055 7068
refl 7050
law 7070
subst 7052 7049 6647 7069 7071
* 6649 5305
spec 6765 5305 6766
* 70 5305
* 148 5283
= 7076 5284
refl 7075
law 7078
subst 7077 70 6649 6773 7079
= 1 7076
spec 6748 5305 6778
subst 7081 7075 7035 7082 7079
subst 7048 7075 7073 7080 7083
subst 7048 7073 7050 7074 7084
subst 7048 7050 6648 7072 7085
refl 7036
law 7087
subst 7047 7035 6648 7086 7088
subst 7039 7040 6664 7045 7089
+ 7021 1
* 112 7091
+ 7037 238
= 7092 7093
spec 5509 7017 5510
spec 7094 5 7095
subst 7034 7036 6664 7090 7096
refl 7031
law 7098
subst 7033 7026 6664 7097 7099
+ 1 7028
= 7029 7101
refl 7027
law 7103
subst 7102 70 6649 6773 7104
subst 7030 7031 6670 7100 7105
spec 5509 1 5510
spec 4656 7018 7107
subst 7025 7027 6670 7106 7108
subst 7025 6670 6651 6687 7109
= 6643 238
= 6642 1
+ 7018 1
+ 7022 5
= 7114 1
+ 7017 13
+ 7021 8
+ 5 7091
= 7117 7118
* 17 5308
+ 7120 8
+ 7120 1
+ 5 7122
= 7121 7123
all 7124
spec 34 7017 824
spec 7125 1 7126
spec 7119 5 7127
+ 7017 8
+ 7021 18
= 7130 7091
refl 7129
law 7132
subst 7131 8 13 4856 7133
+ 7022 1
+ 7021 25
= 7135 7136
+ 7120 5
+ 7138 1
= 7139 7121
all 7140
spec 23 7017 824
spec 7141 5 7142
spec 7137 1 7143
subst 7115 7129 7116 7134 7144
subst 7115 7116 7019 7128 7145
= 6642 13
= 6641 1
* 5 6658
* 17 6661
= 7150 1
+ 5 7017
spec 3990 7017 3991
* 5 6649
+ 4640 7154
* 17 5281
+ 4643 7156
= 7157 1
+ 5 7154
+ 17 7156
= 7160 25
= 7156 1
* 64 17
spec 5612 17 5613
* 59 17
* 69 112
= 7166 5799
refl 7165
law 7168
subst 7167 59 64 6741 7169
= 1 7166
spec 84 17 6751
subst 7171 7165 7154 7172 7169
subst 7162 7165 7163 7170 7173
subst 7162 7163 7017 7164 7174
refl 7159
law 7176
subst 7161 7154 7017 7175 7177
+ 1 7156
= 7157 7179
refl 7155
law 7181
subst 7180 4640 5 4666 7182
subst 7158 7159 7152 7178 7183
spec 4673 6649 4674
subst 7151 7155 7152 7184 7185
subst 7151 7152 7018 7153 7186
= 6641 70
refl 403
law 7189
subst 7188 402 6658 6892 7190
subst 7148 7149 7018 7187 7191
refl 404
law 7193
subst 7147 403 7018 7192 7194
subst 7112 7113 7019 7146 7195
refl 405
law 7197
subst 7111 404 7019 7196 7198
subst 7016 7020 6651 7110 7199
refl 406
law 7201
subst 7015 405 6651 7200 7202
subst 6645 6997 6934 7014 7203
subst 6645 6934 6652 6996 7204
subst 6645 6652 408 6933 7205
gen 7206
gen 7207
gen 7208
mp 412 6639 7209
intro 7210
* 733 5
* 6589 1
s 7213
= 7212 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
= 58 364
imp 7222 89
all 7223
spec 2654 193 824
spec 220 1 824
mp 220 7225 7226
= 113 127
imp 7228 89
all 7229
imp 7230 89
imp 635 186
imp 847 7232
spec 6288 17 6289
spec 7233 112 7234
+ 193 5
= 7236 17
spec 421 5 824
+ 6 17
= 7239 1
+ 51 13
+ 168 5
= 1 7242
= 7242 1
+ 51 17
+ 7245 5
= 7246 1
+ 51 18
= 7248 216
refl 6141
law 7250
subst 7249 8 13 4856 7251
+ 7245 1
+ 51 25
= 7253 7254
spec 6696 5 6697
spec 7255 1 7256
subst 7247 6141 7241 7252 7257
= 7242 13
= 168 1
+ 5 51
spec 3990 51 3991
+ 17 51
= 1 7263
= 7263 1
+ 5 0
s 7266
+ 17 0
s 7268
= 7269 193
add0 5
law 7271
refl 7267
law 7273
subst 7270 7266 5 7272 7274
addS 5 0
law 7276
subst 7265 7267 6 7275 7277
refl 7261
law 7279
subst 7264 7261 6 7278 7280
subst 7260 7261 4807 7262 7281
refl 7
law 7283
subst 7259 6 4807 7282 7284
subst 7244 6694 7241 7258 7285
subst 7243 7 7241 7286 7284
+ 216 5
spec 6696 1 6697
spec 6695 5 7289
= 7239 42
= 6 1
+ 1 51
spec 15 1 824
spec 14 51 7294
= 1 7261
= 7261 1
+ 1 0
s 7298
= 7267 193
add0 1
law 7301
refl 7299
law 7303
subst 7300 7298 1 7302 7304
addS 1 0
law 7306
subst 7297 7299 193 7305 7307
refl 7293
law 7309
subst 7296 7293 193 7308 7310
subst 7292 7293 216 7295 7311
refl 7236
law 7313
subst 7291 193 216 7312 7314
subst 7240 7288 7241 7290 7315
subst 7240 7241 7 7287 7316
subst 7240 7 17 824 7317
mp 7237 7238 7318
intro 7319
mp 423 7235 7320
mp 7231 7321 824
mp 889 7227 7322
* 857 5
s 6560
= 7324 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
* 733 1
* 732 732
* 732 7334
s 7335
= 7333 7336
imp 7337 89
all 7338
= 216 732
imp 7340 89
all 7341
imp 7342 89
spec 346 380 824
= 216 568
imp 7345 89
all 7346
imp 7347 89
imp 229 7348
imp 4169 7349
spec 236 168 824
spec 7350 364 7351
mp 4165 7352 4190
mp 2701 7353 824
mp 7343 7344 7354
* 563 690
s 7356
* 7357 5
s 6543
= 7358 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
* 561 17
* 561 856
* 7367 7368
+ 7369 5
* 857 7370
= 7371 7325
imp 7372 89
all 7373
imp 7374 89
* 283 5
* 283 732
* 7376 7377
+ 7378 1
spec 7364 7379 824
* 733 7379
* 6589 7378
s 7382
= 7381 7383
spec 7373 7378 824
= 7371 1
* 733 7378
+ 7387 7333
* 857 7369
+ 7389 7324
= 7390 1
+ 7387 7336
* 856 856
* 856 7393
s 7394
+ 7389 7395
= 7396 1
* 513 7378
s 7398
+ 7387 7399
* 768 7369
s 7401
+ 7389 7402
= 7403 1
+ 733 513
* 7405 7378
s 7406
+ 857 768
* 7408 7369
s 7409
* 1 7369
s 7411
= 7410 7412
= 1 6559
= 6559 1
+ 283 168
* 7416 512
s 7417
+ 561 283
* 7419 519
s 7420
= 7421 1
+ 732 513
s 7423
= 1 7408
+ 857 1
+ 856 1
s 7427
= 7426 7428
spec 11 732 824
spec 7429 513 7430
refl 7405
law 7432
subst 7425 7405 7424 7431 7433
= 7421 193
* 7419 1
+ 571 288
= 7436 7437
+ 563 5
* 7439 1
+ 3434 59
= 7440 7441
all 7442
spec 80 283 824
spec 7443 168 7444
spec 7438 512 7445
refl 7418
law 7447
subst 7435 7417 7423 7446 7448
subst 7422 7424 7405 7434 7449
* 1 519
s 7451
= 6559 7452
+ 283 17
s 7454
= 1 7419
addS 283 17
law 7457
refl 7416
law 7459
subst 7456 7416 7455 7458 7460
= 563 193
+ 561 112
= 1 7463
refl 7454
law 7465
subst 7464 7454 127 824 7466
refl 561
law 7468
subst 7462 127 7454 7467 7469
subst 4819 7455 7416 7461 7470
refl 6589
law 7472
subst 7453 561 7416 7471 7473
subst 7415 7418 7405 7450 7474
subst 7414 6589 7405 7475 7473
refl 7407
law 7477
subst 7413 7405 6589 7476 7478
+ 7387 7398
s 7480
+ 7389 7401
s 7482
= 7483 193
= 1 7409
* 7408 1
* 857 1
* 768 1
+ 7487 7488
= 7486 7489
+ 7357 5
* 7491 1
* 7357 1
+ 7493 59
= 7492 7494
all 7495
spec 80 733 824
spec 7496 513 7497
spec 7490 7378 7498
refl 7406
law 7500
subst 7485 7406 7480 7499 7501
refl 7481
law 7503
subst 7484 7480 7406 7502 7504
addS 7387 7398
law 7506
subst 7404 7481 7407 7505 7507
subst 7404 7407 7383 7479 7508
+ 7389 193
= 7396 7510
= 1 7401
= 7401 1
* 168 7376
* 512 7377
* 7514 7515
* 519 7368
* 1 7517
= 7518 7394
* 283 7367
= 1 7520
= 7520 1
* 168 5
* 283 7523
* 283 17
* 561 7525
= 7526 571
refl 7524
law 7528
subst 7527 7523 512 824 7529
+ 7021 5281
+ 5305 7531
+ 5 7532
= 1 7526
= 7526 1
+ 5 5305
* 5450 7536
* 4789 5288
= 7538 1
+ 7536 7531
+ 5288 1
+ 17 6713
= 7541 7542
spec 4546 5305 4547
spec 7543 7531 7544
* 51 7536
* 112 7536
+ 7546 7547
* 51 5288
* 127 5288
+ 7549 7550
= 7551 1
+ 7536 7547
+ 5288 7550
= 7554 7541
= 7550 1
+ 5281 7021
+ 1 5306
= 6681 7558
spec 15 5281 824
spec 7559 7021 7560
* 112 5305
+ 148 7562
* 127 5283
+ 146 7564
= 7565 1
+ 5281 7562
+ 5306 7564
= 7568 6681
= 7564 1
* 5 348
* 17 5276
= 7572 70
refl 7571
law 7574
subst 7573 348 5283 5704 7575
* 5281 17
* 5306 1
* 17 5152
= 7578 7579
spec 6749 112 6750
spec 7580 17 7581
* 148 17
* 146 112
= 7584 5799
refl 7583
law 7586
subst 7585 148 5281 6040 7587
= 1 7584
* 146 1
* 127 70
= 7590 7591
spec 6015 5 6016
spec 7592 17 7593
subst 7589 7583 7562 7594 7587
subst 7570 7583 7577 7588 7595
subst 7570 7577 7571 7582 7596
subst 7570 7571 7021 7576 7597
refl 7567
law 7599
subst 7569 7562 7021 7598 7600
+ 1 7564
= 7565 7602
refl 7563
law 7604
subst 7603 148 5281 6040 7605
subst 7566 7567 7557 7601 7606
* 127 25
+ 146 5152
= 7608 7609
* 364 8
+ 5154 4804
= 7611 7612
all 7613
spec 74 112 824
spec 7614 5 7615
spec 7610 5305 7616
subst 7556 7563 7557 7607 7617
subst 7556 7557 7531 7561 7618
refl 7553
law 7620
subst 7555 7547 7531 7619 7621
+ 1 7550
= 7551 7623
= 7549 1
* 51 5305
+ 1644 7626
+ 1615 6086
= 7628 1
+ 5 7626
+ 17 6086
= 7631 25
spec 56 5305 824
refl 7630
law 7634
subst 7632 7626 5305 7633 7635
+ 1 6086
= 7628 7637
refl 7627
law 7639
subst 7638 1644 5 1654 7640
subst 7629 7630 7536 7636 7641
spec 6106 5305 6112
subst 7625 7627 7536 7642 7643
refl 7548
law 7645
subst 7624 7546 7536 7644 7646
subst 7552 7553 7540 7622 7647
spec 6207 7536 6208
subst 7539 7548 7540 7648 7649
subst 7539 7540 7533 7545 7650
* 5450 7523
* 4789 7525
= 7653 6205
= 7525 1
* 7245 5
* 5450 17
= 7657 1
+ 1644 69
+ 1615 348
= 7660 1
+ 5 69
+ 17 348
= 7663 25
refl 7662
law 7665
subst 7664 69 5305 6922 7666
= 7660 7046
refl 7659
law 7669
subst 7668 1644 5 1654 7670
subst 7661 7662 7536 7667 7671
= 6186 6189
spec 4811 17 4812
spec 7673 5 7674
subst 7658 7659 7536 7672 7675
= 7525 6649
= 283 1
spec 2326 51 2327
= 1 5658
= 5658 1
= 5663 193
add0 17
law 7683
refl 7269
law 7685
subst 7682 7268 17 7684 7686
addS 17 0
law 7688
subst 7681 7269 168 7687 7689
refl 7263
law 7691
subst 7680 7263 168 7690 7692
subst 7678 7263 7245 7679 7693
refl 7523
law 7695
subst 7677 168 7245 7694 7696
subst 7655 7656 7536 7676 7697
refl 7652
law 7699
subst 7654 7523 7536 7698 7700
* 1 7525
= 7526 7702
subst 7703 283 5450 5676 7529
subst 7535 7652 7537 7701 7704
subst 7535 7537 7533 7651 7705
subst 7534 7524 7533 7706 7529
+ 5 5281
* 7245 7708
+ 17 5306
* 5450 7710
= 7711 1
+ 5305 7021
+ 7708 7713
+ 5283 7120
+ 7710 7715
= 7716 1
+ 5281 7713
+ 5 7718
+ 5306 7715
+ 17 7720
= 7721 25
= 7720 1
+ 5305 7557
+ 5306 7120
+ 5283 7725
= 7726 6713
refl 7724
law 7728
subst 7727 7557 7531 7561 7729
+ 5306 6713
+ 5283 6681
= 7731 7732
+ 5421 8
+ 5421 1
+ 5 7735
= 7734 7736
all 7737
spec 34 5281 824
spec 7738 5305 7739
spec 7733 7021 7740
subst 7723 7724 7532 7730 7741
refl 7719
law 7743
subst 7722 7718 7532 7742 7744
+ 7710 1
+ 17 6681
= 7746 7747
spec 4546 5281 4547
spec 7748 7713 7749
subst 7717 7719 7533 7745 7750
* 51 7708
* 17 7708
+ 7752 7753
* 51 7710
* 112 7710
+ 7755 7756
= 7757 1
+ 7708 7753
+ 7710 7756
= 7760 7746
= 7756 1
+ 69 7156
* 112 5306
+ 348 7764
= 7765 1
+ 5305 7156
+ 5283 7764
= 7768 6713
= 7764 1
* 5305 112
spec 6787 112 6788
* 348 127
= 7773 5144
refl 7166
law 7775
subst 7774 69 5305 6922 7776
= 1 7773
spec 7064 112 7065
subst 7778 7166 7156 7779 7776
subst 7770 7166 7771 7777 7780
subst 7770 7771 7021 7772 7781
refl 7767
law 7783
subst 7769 7156 7021 7782 7784
+ 1 7764
= 7765 7786
refl 7763
law 7788
subst 7787 69 5305 6922 7789
subst 7766 7767 7713 7785 7790
* 112 25
+ 348 238
= 7792 7793
spec 5509 5 5510
spec 7794 5281 7795
subst 7762 7763 7713 7791 7796
refl 7759
law 7798
subst 7761 7753 7713 7797 7799
+ 1 7756
= 7757 7801
= 7755 1
+ 1644 6824
* 51 5306
+ 1615 7805
= 7806 1
+ 5 6824
+ 17 7805
= 7809 25
spec 56 5281 824
refl 7808
law 7812
subst 7810 6824 5281 7811 7813
+ 1 7805
= 7806 7815
refl 7804
law 7817
subst 7816 1644 5 1654 7818
subst 7807 7808 7708 7814 7819
spec 6106 5281 6112
subst 7803 7804 7708 7820 7821
refl 7754
law 7823
subst 7802 7752 7708 7822 7824
subst 7758 7759 7714 7800 7825
spec 7673 7708 7674
subst 7712 7754 7714 7826 7827
subst 7712 7714 7533 7751 7828
* 7245 7376
* 5450 7367
= 7831 6186
= 7367 1
* 5450 5
* 4789 17
= 7835 1
+ 1644 148
+ 1615 146
= 7838 1
+ 5 148
+ 17 146
= 7841 25
refl 7840
law 7843
subst 7842 148 5281 6040 7844
+ 1 146
= 7838 7846
refl 7837
law 7848
subst 7847 1644 5 1654 7849
subst 7839 7840 7708 7845 7850
spec 6207 5 6208
subst 7836 7837 7708 7851 7852
= 7367 6649
refl 7376
law 7855
subst 7854 283 5450 5676 7856
subst 7833 7834 7708 7853 7857
refl 7830
law 7859
subst 7832 7376 7708 7858 7860
* 1 7367
= 7520 7862
refl 7514
law 7864
subst 7863 168 7245 7694 7865
subst 7522 7830 7709 7861 7866
subst 7522 7709 7533 7829 7867
subst 7522 7533 7524 7707 7868
subst 7522 7524 732 7530 7869
subst 7521 7514 732 7870 7865
* 856 1
= 7872 7394
= 1 7517
= 7517 1
* 512 283
* 7876 732
* 519 561
* 7878 856
* 1 856
= 7879 7880
* 519 1
= 7882 7451
spec 66 512 824
spec 7883 283 7884
refl 7877
law 7886
subst 7881 7876 732 7885 7887
= 1 7879
* 7878 1
* 519 571
= 7890 7891
* 690 5
* 7893 1
* 690 59
= 7894 7895
all 7896
spec 86 512 824
spec 7897 283 7898
spec 7892 732 7899
subst 7889 7877 7515 7900 7887
subst 7875 7877 7334 7888 7901
refl 7515
law 7903
subst 7874 7515 7334 7902 7904
refl 7335
law 7906
subst 7873 7334 7515 7905 7907
subst 7519 732 7514 7871 7908
* 7367 1
* 768 7910
* 7520 7882
= 7911 7912
* 4272 59
* 568 1770
= 7914 7915
all 7916
* 3430 59
* 1997 70
= 7918 7919
all 7920
all 7921
spec 354 168 824
spec 7922 512 7923
spec 7917 7376 7924
spec 7913 7377 7925
subst 7513 7516 7335 7909 7926
refl 7398
law 7928
subst 7512 7398 7335 7927 7929
refl 7392
law 7931
subst 7511 7335 7398 7930 7932
subst 7397 7400 7383 7509 7933
+ 7389 1
= 7390 7935
refl 7388
law 7937
subst 7936 7333 7336 824 7938
subst 7391 7392 7383 7934 7939
+ 7369 1
* 857 7941
+ 7389 7487
= 7942 7943
* 7357 8
+ 7358 7493
= 7945 7946
all 7947
spec 74 733 824
spec 7948 7378 7949
spec 7944 1 7950
subst 7386 7388 7383 7940 7951
mp 7384 7385 7952
intro 7953
mp 7375 7380 7954
intro 7955
mp 7366 824 7956
intro 7957
gen 7958
mp 7339 7355 7959
intro 7960
dne 7961
mp 7332 824 7962
intro 7963
gen 7964
mp 7224 7323 7965
intro 7966
dne 7967
mp 7221 824 7968
intro 7969
gen 7970
mp 378 824 7971
intro 7972
dne 7973
intro 7974
intro 7975
intro 7976
intro 7977
gen 7978
gen 7979
gen 7980
gen 7981
mp 401 7211 7982
intro 7983
* 5276 69
= 7985 1
* 112 83
* 112 69
* 127 7988
= 7989 1
* 112 5611
* 146 148
= 1 7992
spec 7592 70 7593
refl 350
law 7995
subst 7993 350 7991 7994 7996
= 7989 5152
= 7988 1
* 17 148
= 1 8000
= 8000 1
= 8000 70
refl 5611
law 8004
subst 8003 70 6649 6773 8005
subst 8002 7154 7017 7175 8006
subst 8001 5611 7017 8007 8005
* 17 64
= 7562 1
* 1 69
= 7571 59
refl 8011
law 8013
subst 8012 69 5305 6922 8014
* 6649 5
spec 6765 5 6766
* 70 5
= 7583 6649
refl 8018
law 8020
subst 8019 70 6649 6773 8021
= 1 7583
spec 6748 5 6778
subst 8023 8018 8009 8024 8021
subst 8010 8018 8016 8022 8025
subst 8010 8016 8011 8017 8026
subst 8010 8011 7017 8015 8027
= 7988 238
refl 83
law 8030
subst 8029 59 64 6741 8031
subst 7999 8009 7017 8028 8032
subst 7999 7017 5611 8008 8033
refl 7987
law 8035
subst 7998 83 5611 8034 8036
subst 7990 7991 350 7997 8037
spec 6014 59 6017
subst 7986 7987 350 8038 8039
gen 8040
gen 8041
gen 8042
gen 8043
mp 355 7984 8044
intro 8045
spec 337 1 824
mp 229 8047 824
* 168 1
* 17 6646
s 8050
= 8049 8051
imp 8052 89
all 8053
imp 8054 89
s 59
* 6 8056
= 8057 341
spec 8053 8056 824
s 64
* 193 8060
* 1 1
* 1 8062
s 8063
= 8061 8064
subst 2963 5 193 824 2965
s 6
* 6 5
s 8068
* 8067 8069
= 8070 1
+ 8062 8063
+ 8062 8072
+ 8062 8073
+ 1 8074
+ 1 8075
+ 1 8076
+ 51 8077
+ 51 8078
* 193 193
* 193 8080
s 8081
* 6 6
* 6 8083
s 8084
= 1 8085
= 8085 1
+ 8078 51
+ 339 340
+ 339 8089
+ 339 8090
+ 5 8091
+ 5 8092
+ 5 8093
+ 51 8094
+ 8095 51
= 8096 1
+ 8077 51
+ 51 8098
+ 8094 51
+ 51 8100
= 8101 216
= 8100 1
+ 51 8076
+ 1 8104
spec 6142 8076 6144
+ 8076 51
+ 1 8107
+ 8093 51
+ 5 8109
= 8110 8
= 8109 1
+ 51 8075
+ 1 8113
spec 6142 8075 6144
+ 8075 51
+ 1 8116
+ 8092 51
+ 5 8118
= 8119 8
= 8118 1
+ 51 8074
+ 1 8122
spec 6142 8074 6144
+ 8074 51
+ 1 8125
+ 8091 51
+ 5 8127
= 8128 8
= 8127 1
+ 51 8073
+ 8062 8131
+ 339 216
+ 339 1
+ 51 8134
= 8133 8135
+ 6646 8
+ 6646 1
+ 5 8138
= 8137 8139
all 8140
spec 34 8062 824
spec 8141 51 8142
spec 8136 8073 8143
+ 8073 51
+ 8062 8145
+ 8090 51
+ 339 8147
= 8148 8134
= 8147 1
+ 51 8072
+ 8062 8151
spec 8136 8072 8143
+ 8072 51
+ 8062 8154
+ 8089 51
+ 339 8156
= 8157 8134
= 8156 1
+ 51 8063
+ 8062 8160
spec 8136 8063 8143
+ 8063 51
+ 8062 8163
+ 340 51
+ 339 8165
= 8166 8134
+ 340 1
+ 1 340
= 8168 8169
spec 15 8063 824
spec 8170 51 8171
refl 8164
law 8173
subst 8167 8163 8160 8172 8174
+ 8089 1
+ 339 8168
= 8176 8177
+ 6646 5
+ 8179 1
= 8180 8137
all 8181
spec 23 8062 824
spec 8182 8063 8183
spec 8178 51 8184
subst 8159 8164 8161 8175 8185
subst 8159 8161 8151 8162 8186
refl 8155
law 8188
subst 8158 8154 8151 8187 8189
+ 8090 1
+ 339 8176
= 8191 8192
spec 8182 8072 8183
spec 8193 51 8194
subst 8150 8155 8152 8190 8195
subst 8150 8152 8131 8153 8196
refl 8146
law 8198
subst 8149 8145 8131 8197 8199
+ 8091 1
+ 339 8191
= 8201 8202
spec 8182 8073 8183
spec 8203 51 8204
subst 8130 8146 8132 8200 8205
subst 8130 8132 8122 8144 8206
refl 8126
law 8208
subst 8129 8125 8122 8207 8209
+ 8092 1
+ 5 8201
= 8211 8212
spec 22 8074 4589
spec 8213 51 8214
subst 8121 8126 8123 8210 8215
subst 8121 8123 8113 8124 8216
refl 8117
law 8218
subst 8120 8116 8113 8217 8219
+ 8093 1
+ 5 8211
= 8221 8222
spec 22 8075 4589
spec 8223 51 8224
subst 8112 8117 8114 8220 8225
subst 8112 8114 8104 8115 8226
refl 8108
law 8228
subst 8111 8107 8104 8227 8229
+ 8094 1
+ 5 8221
= 8231 8232
spec 22 8076 4589
spec 8233 51 8234
subst 8103 8108 8105 8230 8235
subst 8103 8105 8078 8106 8236
refl 8099
law 8238
subst 8102 8098 8078 8237 8239
+ 8095 1
+ 51 8231
= 8241 8242
spec 6696 8077 6697
spec 8243 51 8244
subst 8097 8099 8079 8240 8245
s 8078
= 1 8096
+ 8078 0
s 8249
+ 8095 0
s 8251
= 8252 193
add0 8078
law 8254
refl 8250
law 8256
subst 8253 8249 8078 8255 8257
addS 8078 0
law 8259
subst 8097 8250 8247 8258 8260
refl 8088
law 8262
subst 8248 8088 8247 8261 8263
= 8085 193
= 8084 1
+ 1 8062
+ 1 8267
+ 51 8268
* 216 8269
+ 5 339
+ 5 8271
+ 51 8272
* 4807 8273
= 8274 1
+ 1 8073
+ 8269 8276
+ 5 8090
+ 8273 8278
= 8279 1
+ 8268 8276
+ 51 8281
+ 8272 8278
+ 51 8283
= 8284 216
= 8283 1
+ 8267 8276
+ 1 8287
+ 8271 8278
+ 5 8289
= 8290 8
= 8289 1
+ 8062 8276
+ 1 8293
+ 339 8278
+ 5 8295
= 8296 8
+ 339 8
+ 5 8134
= 8298 8299
spec 8141 1 8142
spec 8300 8073 8301
refl 8294
law 8303
subst 8297 8293 8075 8302 8304
+ 8271 1
= 8306 8299
spec 22 8062 4589
spec 8307 8276 8308
subst 8292 8294 8076 8305 8309
refl 8288
law 8311
subst 8291 8287 8076 8310 8312
+ 8272 1
+ 5 8306
= 8314 8315
spec 22 8267 4589
spec 8316 8276 8317
subst 8286 8288 8077 8313 8318
refl 8282
law 8320
subst 8285 8281 8077 8319 8321
+ 8273 1
+ 51 8314
= 8323 8324
spec 6696 8268 6697
spec 8325 8276 8326
subst 8280 8282 8078 8322 8327
* 51 8269
* 1 8269
+ 8329 8330
* 51 8273
* 5 8273
+ 8332 8333
= 8334 1
+ 8269 8330
+ 8273 8333
= 8337 8323
= 8333 1
* 1 8268
+ 52 8340
* 5 8272
+ 4640 8342
= 8343 1
+ 1 8340
+ 5 8342
= 8346 8
= 8342 1
* 1 8267
+ 8062 8349
* 5 8271
+ 339 8351
= 8352 8134
* 5 8
+ 339 59
= 8354 8355
spec 73 1 4694
spec 8356 8062 8357
refl 8350
law 8359
subst 8353 8349 8072 8358 8360
spec 8356 8267 8357
subst 8348 8350 8073 8361 8362
refl 8345
law 8364
subst 8347 8340 8073 8363 8365
+ 1 8342
= 8343 8367
refl 8341
law 8369
subst 8368 52 1 4702 8370
subst 8344 8345 8276 8366 8371
spec 4709 8268 4710
subst 8339 8341 8276 8372 8373
refl 8336
law 8375
subst 8338 8330 8276 8374 8376
+ 1 8333
= 8334 8378
= 8332 1
* 51 8268
+ 6821 8381
* 51 8272
+ 6821 8383
= 8384 1
+ 51 8381
+ 51 8383
= 8387 216
= 8383 1
* 51 8267
+ 55 8390
* 51 8271
+ 1644 8392
= 8393 1
+ 1 8390
+ 5 8392
= 8396 8
= 8392 1
* 51 8062
+ 55 8399
* 51 339
+ 1644 8401
= 8402 1
+ 1 8399
+ 5 8401
= 8405 8
spec 56 8062 824
refl 8404
law 8408
subst 8406 8399 8062 8407 8409
+ 1 8401
= 8402 8411
refl 8400
law 8413
subst 8412 55 1 5211 8414
subst 8403 8404 8267 8410 8415
spec 6110 1 6111
spec 6109 8062 8417
subst 8398 8400 8267 8416 8418
refl 8395
law 8420
subst 8397 8390 8267 8419 8421
+ 1 8392
= 8393 8423
refl 8391
law 8425
subst 8424 55 1 5211 8426
subst 8394 8395 8268 8422 8427
spec 6109 8267 8417
subst 8389 8391 8268 8428 8429
refl 8386
law 8431
subst 8388 8381 8268 8430 8432
+ 1 8383
= 8384 8434
refl 8382
law 8436
subst 8435 6821 51 6836 8437
subst 8385 8386 8269 8433 8438
spec 6843 8268 6844
subst 8380 8382 8269 8439 8440
refl 8331
law 8442
subst 8379 8329 8269 8441 8443
subst 8335 8336 8277 8377 8444
spec 4811 1 4812
spec 4810 8269 8446
subst 8275 8331 8277 8445 8447
subst 8275 8277 8078 8328 8448
* 216 8080
* 4807 8083
= 8451 4808
= 8083 1
* 216 216
* 4807 4807
= 8455 1
+ 216 8267
spec 6695 8267 7289
* 1 216
+ 6841 8459
* 51 4807
* 5 4807
+ 8461 8462
= 8463 1
+ 216 8459
+ 4807 8462
= 8466 6694
= 8462 1
+ 52 8062
+ 4640 339
+ 1 339
= 8470 8471
refl 8469
law 8473
subst 8472 52 1 4702 8474
spec 4709 1 4710
subst 8468 8469 8267 8475 8476
refl 8465
law 8478
subst 8467 8459 8267 8477 8479
+ 1 8462
= 8463 8481
= 8461 1
+ 6821 1644
= 8484 1
+ 51 55
+ 51 1644
= 8487 216
refl 8486
law 8489
subst 8488 55 1 5211 8490
+ 1 1644
= 8484 8492
refl 6842
law 8494
subst 8493 6821 51 6836 8495
subst 8485 8486 216 8491 8496
spec 6843 1 6844
subst 8483 6842 216 8497 8498
refl 8460
law 8500
subst 8482 6841 216 8499 8501
subst 8464 8465 8457 8480 8502
spec 4810 216 8446
subst 8456 8460 8457 8503 8504
subst 8456 8457 8269 8458 8505
* 216 193
* 4807 6
= 8508 4808
refl 8507
law 8510
subst 8509 193 216 7312 8511
* 1 6
= 8083 8513
refl 8080
law 8515
subst 8514 193 216 7312 8516
subst 8453 8507 8454 8512 8517
subst 8453 8454 8269 8506 8518
refl 8450
law 8520
subst 8452 8080 8269 8519 8521
* 1 8083
= 8084 8523
refl 8081
law 8525
subst 8524 193 216 7312 8526
subst 8266 8450 8270 8522 8527
subst 8266 8270 8078 8449 8528
refl 8082
law 8530
subst 8265 8081 8078 8529 8531
subst 8087 8247 8088 8264 8532
subst 8087 8088 8079 8246 8533
subst 8086 8082 8079 8534 8531
+ 51 216
+ 51 8267
* 8536 8537
+ 51 4807
+ 51 8271
* 8539 8540
= 8541 1
+ 1 8276
+ 51 8543
+ 8537 8544
+ 5 8278
+ 51 8546
+ 8540 8547
= 8548 1
+ 8267 8544
+ 51 8550
+ 8271 8547
+ 51 8552
= 8553 216
= 8552 1
+ 8062 8544
+ 1 8556
+ 339 8547
+ 5 8558
= 8559 8
= 8558 1
+ 8062 8543
+ 51 8562
+ 339 8546
+ 51 8564
= 8565 216
= 8564 1
spec 8300 8276 8301
subst 8567 8294 8076 8305 8568
refl 8563
law 8570
subst 8566 8562 8076 8569 8571
spec 8136 8543 8143
subst 8561 8563 8104 8572 8573
refl 8557
law 8575
subst 8560 8556 8104 8574 8576
spec 8307 8544 8308
subst 8555 8557 8105 8577 8578
subst 8555 8105 8078 8106 8579
refl 8551
law 8581
subst 8554 8550 8078 8580 8582
+ 8540 1
+ 51 8306
= 8584 8585
spec 6696 8267 6697
spec 8586 8544 8587
subst 8549 8551 8079 8583 8588
* 51 8537
* 216 8537
+ 8590 8591
* 51 8540
* 4807 8540
+ 8593 8594
= 8595 1
+ 8537 8591
+ 8540 8594
= 8598 8584
= 8594 1
+ 1 8072
+ 8537 8601
+ 5 8089
+ 8540 8603
= 8604 1
+ 8267 8601
+ 51 8606
+ 8271 8603
+ 51 8608
= 8609 216
= 8608 1
+ 8062 8601
+ 1 8612
+ 339 8603
+ 5 8614
= 8615 8
spec 8300 8072 8301
refl 8613
law 8618
subst 8616 8612 8276 8617 8619
spec 8307 8601 8308
subst 8611 8613 8543 8620 8621
refl 8607
law 8623
subst 8610 8606 8543 8622 8624
spec 8586 8601 8587
subst 8605 8607 8544 8625 8626
* 1 8537
+ 8590 8628
* 5 8540
+ 8593 8630
= 8631 1
+ 8537 8628
+ 8540 8630
= 8634 8584
= 8630 1
+ 52 8349
+ 4640 8351
= 8638 1
+ 1 8349
+ 5 8351
= 8641 8
refl 8640
law 8643
subst 8642 8349 8072 8358 8644
+ 1 8351
= 8638 8646
refl 8637
law 8648
subst 8647 52 1 4702 8649
subst 8639 8640 8601 8645 8650
spec 4709 8267 4710
subst 8636 8637 8601 8651 8652
refl 8633
law 8654
subst 8635 8628 8601 8653 8655
+ 1 8630
= 8631 8657
= 8593 1
+ 6821 8390
+ 6821 8392
= 8661 1
+ 51 8390
+ 51 8392
= 8664 216
refl 8663
law 8666
subst 8665 8390 8267 8419 8667
= 8661 8423
refl 8660
law 8670
subst 8669 6821 51 6836 8671
subst 8662 8663 8537 8668 8672
spec 6843 8267 6844
subst 8659 8660 8537 8673 8674
refl 8629
law 8676
subst 8658 8590 8537 8675 8677
subst 8632 8633 8602 8656 8678
spec 4810 8537 8446
subst 8600 8629 8602 8679 8680
subst 8600 8602 8544 8627 8681
refl 8597
law 8683
subst 8599 8591 8544 8682 8684
+ 1 8594
= 8595 8686
refl 8592
law 8688
subst 8687 8590 8537 8675 8689
subst 8596 8597 8545 8685 8690
* 8539 1
+ 55 4808
= 8692 8693
spec 4811 216 4812
spec 8694 8537 8695
subst 8542 8592 8545 8691 8696
subst 8542 8545 8079 8589 8697
* 193 1
s 8699
* 8536 8700
* 8539 8069
= 8702 8692
= 8069 1
+ 8267 51
+ 8271 51
= 8706 1
+ 51 8062
+ 1 8708
spec 6142 8062 6144
+ 8062 51
+ 1 8711
+ 339 51
+ 5 8713
= 8714 8
= 8134 8471
spec 15 8062 824
spec 8716 51 8717
refl 8712
law 8719
subst 8715 8711 8708 8718 8720
spec 8307 51 8308
subst 8707 8712 8709 8721 8722
subst 8707 8709 8537 8710 8723
s 8267
= 1 8706
+ 8267 0
s 8727
+ 8271 0
s 8729
= 8730 193
add0 8267
law 8732
refl 8728
law 8734
subst 8731 8727 8267 8733 8735
addS 8267 0
law 8737
subst 8707 8728 8725 8736 8738
refl 8705
law 8740
subst 8726 8705 8725 8739 8741
= 8069 193
= 8068 1
* 216 1
* 4807 5
= 8746 1
+ 55 8062
+ 1644 339
= 8749 8471
refl 8748
law 8751
subst 8750 55 1 5211 8752
spec 4810 1 8446
subst 8747 8748 8267 8753 8754
= 8068 64
refl 8699
law 8757
subst 8756 193 216 7312 8758
subst 8744 8745 8267 8755 8759
refl 8700
law 8761
subst 8743 8699 8267 8760 8762
subst 8704 8725 8705 8742 8763
subst 8704 8705 8537 8724 8764
refl 8701
law 8766
subst 8703 8700 8537 8765 8767
* 1 8069
= 8070 8769
s 193
= 8067 1
+ 216 51
+ 4807 51
= 8774 1
+ 51 7293
+ 51 7261
= 8777 216
refl 8776
law 8779
subst 8778 7293 216 7295 8780
spec 6695 51 7289
subst 8775 8776 8536 8781 8782
s 216
= 1 8774
+ 216 0
s 8786
+ 4807 0
s 8788
= 8789 193
add0 216
law 8791
refl 8787
law 8793
subst 8790 8786 216 8792 8794
addS 216 0
law 8796
subst 8775 8787 8784 8795 8797
refl 8773
law 8799
subst 8785 8773 8784 8798 8800
= 8067 193
refl 8771
law 8803
subst 8802 193 216 7312 8804
subst 8772 8784 8773 8801 8805
subst 8772 8773 8536 8783 8806
* 8771 8700
refl 8808
law 8809
subst 8770 8771 8536 8807 8810
subst 8071 8701 8538 8768 8811
subst 8071 8538 8079 8698 8812
subst 8071 8079 8082 8535 8813
subst 8065 193 5 8066 8814
mp 8058 8059 8815
intro 8816
mp 8055 824 8817
intro 8818
gen 8819
mp 196 8048 8820
intro 8821
dne 8822
intro 8823
gen 8824
mp 347 8046 8825
intro 8826
spec 198 1 824
= 0 1
imp 8829 89
imp 229 8830
spec 189 0 824
spec 8831 1 8832
mp 229 8833 824
subst 3438 1 0 824 3558
mp 8829 8834 8835
intro 8836
mp 192 8828 8837
intro 8838
gen 8839
mp 338 8827 8840
intro 8841
imp 316 89
all 8843
= 3223 17
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 616 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
* 193 5
spec 300 8855 824
spec 8854 17 8856
imp 624 89
all 8858
imp 8859 89
spec 8858 1 824
imp 3230 624
* 381 1
+ 8863 5
= 8864 512
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 2183 8869
imp 8870 89
imp 8871 2562
all 8872
= 309 519
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 307 8878
imp 8879 89
= 519 318
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
imp 307 8885
imp 8886 89
imp 8880 8887
all 8888
all 8889
spec 329 112 824
spec 8890 17 8891
spec 8873 5 8892
spec 8862 1 8893
mp 316 8894 824
mp 325 8861 8895
intro 8896
mp 8860 824 8897
intro 8898
gen 8899
mp 8844 8857 8900
intro 8901
dne 8902
gen 8903
gen 8904
gen 8905
mp 336 8842 8906
intro 8907
mp 315 824 3369
intro 8909
dne 8910
mp 307 824 8911
mp 313 824 824
intro 8913
intro 8914
mp 315 824 8915
intro 8916
dne 8917
spec 464 1 824
= 364 1
= 1 3382
subst 8921 309 127 824 3393
subst 8920 309 318 3394 8922
mp 319 8919 8923
intro 8924
mp 466 824 8925
intro 8926
gen 8927
mp 312 8918 8928
intro 8929
dne 8930
mp 322 8912 8931
intro 8932
intro 8933
gen 8934
gen 8935
gen 8936
gen 8937
mp 330 8908 8938
intro 8939
= 289 168
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 287 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 299 8950
all 8951
= 7 168
imp 8953 89
all 8954
imp 8955 89
+ 8049 5
= 8957 0
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 8956 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
ind 299
+ 58 0
= 8969 0
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 220 8974
imp 8975 89
spec 8965 0 824
mp 220 824 7226
* 193 0
+ 8979 0
= 8980 0
spec 8971 0 824
* 6 0
+ 8983 0
= 8984 1
mul0 193
law 8986
add0 8979
law 8988
subst 8985 8979 0 8987 8989
mp 8981 8982 8990
intro 8991
mp 8973 8978 8992
intro 8993
mp 8976 8977 8994
intro 8995
mp 8967 8968 8996
+ 571 5
= 8998 283
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 6311 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
mp 293 824 824
intro 9009
intro 9010
mp 295 824 9011
intro 9012
dne 9013
+ 3434 5
= 9015 561
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 6401 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
= 6 283
imp 9026 89
+ 890 1
= 9028 561
imp 9029 89
all 9030
imp 9031 89
+ 571 168
= 9033 283
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
imp 9032 9038
imp 9039 89
spec 9023 6 824
imp 7260 89
+ 787 1
= 9043 5
imp 9044 89
all 9045
imp 9046 89
imp 9042 9047
imp 964 9048
spec 210 6 824
spec 9049 283 9050
mp 909 9051 824
mp 9027 9052 824
mp 9032 824 9053
+ 288 6
= 9055 168
spec 9035 1 824
+ 568 168
= 9058 1
s 289
s 3416
= 9061 193
refl 9060
law 9063
subst 9062 289 17 824 9064
addS 288 5
law 9066
subst 9059 9060 168 9065 9067
mp 9056 9057 9068
intro 9069
mp 9037 9054 9070
intro 9071
mp 9040 9041 9072
intro 9073
mp 9025 824 9074
intro 9075
+ 571 0
= 9077 283
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 4169 9082
imp 9083 89
spec 9023 0 824
spec 220 112 824
mp 4169 824 9086
* 283 193
+ 9088 0
= 9089 168
spec 9079 193 824
+ 3860 0
= 9092 1
+ 288 283
= 3704 1
+ 64 1
+ 64 168
= 9096 9097
= 1 561
= 1 168
refl 6
law 9101
subst 9100 6 283 824 9102
refl 283
law 9104
subst 9099 283 6 9103 9105
+ 58 6
refl 9107
law 9108
subst 9098 6 283 9106 9109
subst 9095 9055 168 9068 9110
mulS 283 1
law 9112
add0 9088
law 9114
subst 9093 9088 9094 9113 9115
subst 9093 9094 168 9111 9116
mp 9090 9091 9117
intro 9118
mp 9081 9087 9119
intro 9120
mp 9084 9085 9121
intro 9122
mp 9025 824 9123
intro 9124
mp 9027 9076 9125
intro 9126
dne 9127
mp 9025 824 9128
intro 9129
gen 9130
mp 292 9014 9131
intro 9132
dne 9133
intro 9134
mp 295 824 3593
intro 9136
dne 9137
mp 287 9135 9138
mp 9008 824 9139
intro 9140
gen 9141
mp 298 824 9142
intro 9143
dne 9144
intro 9145
gen 9146
mp 8952 8997 9147
gen 9148
mp 301 8940 9149
intro 9150
= 8 283
imp 9152 89
all 9153
imp 9154 89
imp 9155 268
imp 229 9156
all 9157
imp 9158 272
imp 9159 89
imp 9160 89
imp 229 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 280 9166
all 9167
= 8 0
imp 9169 89
all 9170
imp 9171 89
imp 9172 268
imp 229 9173
all 9174
imp 9175 200
imp 9176 89
imp 9177 89
imp 229 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
ind 280
= 59 168
imp 9185 89
all 9186
imp 9187 89
imp 9172 9188
imp 229 9189
all 9190
imp 102 89
imp 9191 9192
imp 9193 89
imp 9194 89
imp 220 9195
imp 9196 89
spec 9181 193 824
= 216 0
imp 9199 89
all 9200
imp 9201 89
spec 181 0 824
imp 108 229
imp 225 9204
all 9205
spec 125 51 824
spec 9206 1 9207
spec 9205 0 9208
mp 229 9209 824
mp 9172 9210 824
mp 9202 9203 9211
intro 9212
dne 9213
intro 9214
intro 9215
gen 9216
mp 9191 824 9217
mp 102 9218 3205
intro 9219
mp 9194 8978 9220
intro 9221
mp 9197 9198 9222
intro 9223
mp 9183 9184 9224
= 8 561
imp 9226 89
all 9227
imp 9228 89
imp 9229 268
imp 229 9230
all 9231
imp 635 89
imp 9232 9233
imp 9234 89
imp 9235 89
imp 229 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
* 5 168
= 216 9242
imp 9243 89
all 9244
imp 9245 89
* 17 283
= 59 9247
imp 9248 89
all 9249
imp 9250 89
imp 9155 9251
imp 229 9252
all 9253
= 113 9242
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9254 9259
imp 9260 89
imp 9261 89
imp 9246 9262
imp 9263 89
spec 9239 8513 824
= 216 168
imp 9266 89
all 9267
imp 9268 89
spec 236 1 824
spec 235 6 9270
mp 229 9271 824
spec 220 5 824
mp 9269 9272 9273
mp 9246 824 9274
imp 9100 89
= 70 112
imp 9277 89
all 9278
imp 9279 89
= 70 148
imp 9281 89
all 9282
imp 9283 89
imp 9280 9284
spec 249 1 824
spec 248 5 9286
spec 9285 168 9287
imp 363 416
imp 229 9289
spec 9290 1 824
mp 229 9291 824
spec 251 17 6524
spec 209 168 3966
mp 9155 9294 824
mp 9276 9295 824
mp 287 9293 9296
mp 264 9292 9297
mp 268 9288 9298
mp 9251 824 9299
intro 9300
= 64 9242
spec 9249 5 824
= 6649 9247
subst 3438 1 168 824 3558
* 1 283
= 288 9306
spec 66 168 824
spec 9307 5 9308
subst 9304 168 1 9305 9309
mp 9302 9303 9310
intro 9311
mp 9251 824 9312
intro 9313
mp 9276 9301 9314
intro 9315
dne 9316
intro 9317
intro 9318
gen 9319
mp 9254 824 9320
= 8 9242
imp 9322 89
all 9323
imp 9324 89
spec 1465 1 1466
spec 1642 8513 9326
mp 121 9327 824
spec 259 1 824
spec 258 6 9329
mp 9269 9330 9273
mp 9325 9328 9331
mp 9258 9321 9332
intro 9333
mp 9261 9275 9334
intro 9335
mp 9264 9265 9336
intro 9337
intro 9338
mp 121 824 824
intro 9340
intro 9341
mp 273 824 9342
intro 9343
dne 9344
mp 121 9339 9345
intro 9346
mp 271 824 824
intro 9348
intro 9349
mp 273 824 9350
intro 9351
dne 9352
mp 271 9347 9353
intro 9354
mp 274 824 824
intro 9356
intro 9357
mp 276 824 9358
intro 9359
dne 9360
mp 274 9355 9361
intro 9362
mp 276 824 2508
intro 9364
dne 9365
mp 229 9363 9366
intro 9367
mp 277 9368 824
mp 9241 824 9369
intro 9370
gen 9371
mp 279 824 9372
intro 9373
dne 9374
intro 9375
gen 9376
mp 9168 9225 9377
gen 9378
mp 282 9151 9379
intro 9380
+ 4643 1
= 9382 69
imp 9383 89
all 9384
imp 9385 89
= 25 4643
imp 9387 89
all 9388
imp 9389 89
= 113 5495
imp 9391 89
all 9392
imp 9393 89
+ 5495 1
= 9395 5
imp 9396 89
all 9397
imp 9398 89
imp 9399 121
imp 9394 9400
spec 1643 4640 1645
spec 9401 59 9402
= 5 4640
spec 1650 4640 1651
= 1 4643
refl 4640
law 9407
subst 9406 4640 5 4666 9408
mp 9404 9405 9409
mp 9390 9403 9410
= 9395 148
imp 9412 89
all 9413
imp 9414 89
imp 229 9415
imp 879 9416
= 147 5506
imp 9418 89
all 9419
imp 9420 89
imp 108 9421
imp 4161 9422
all 9423
= 1454 112
imp 9425 89
all 9426
imp 9427 89
+ 783 1
= 9429 148
imp 9430 89
all 9431
imp 9432 89
imp 108 9433
imp 9428 9434
all 9435
all 9436
spec 157 5 824
spec 9437 5 9438
spec 9424 51 9439
spec 9417 1 9440
mp 1717 9441 1758
mp 229 9442 824
mp 9386 9411 9443
intro 9444
gen 9445
gen 9446
mp 260 9381 9447
intro 9448
+ 7263 1
= 9450 7261
imp 9451 89
all 9452
imp 9453 89
= 5373 18
imp 9455 89
all 9456
imp 9457 89
imp 9458 1640
all 9459
spec 166 5 824
spec 9460 1 9461
spec 164 51 9462
= 169 7261
imp 9464 89
all 9465
imp 9466 89
= 9450 168
imp 9468 89
all 9469
imp 9470 89
+ 5658 1
= 9472 283
imp 9473 89
all 9474
imp 9475 89
= 9472 5
imp 9477 89
all 9478
imp 9479 89
imp 964 9480
imp 9476 9481
+ 4820 1
= 9483 17
imp 9484 89
all 9485
imp 9486 89
= 9483 5
imp 9488 89
all 9489
imp 9490 89
imp 108 9491
imp 9487 9492
all 9493
spec 125 7261 824
spec 9494 6 9495
spec 9482 7293 9496
= 7261 6
imp 7265 9480
spec 110 7261 824
spec 9499 6 9500
subst 9100 6 4807 7282 9102
subst 7265 4807 6 9502 7262
mp 9498 9501 9503
mp 9471 9497 9504
= 7 7261
imp 9506 89
all 9507
imp 9508 89
= 665 168
imp 9510 89
all 9511
imp 9512 89
imp 186 964
imp 9513 9514
spec 977 193 978
spec 9515 7293 9516
mp 173 9517 824
= 193 7293
imp 7292 186
spec 110 193 824
spec 9520 7293 9521
subst 7296 7293 216 7295 7310
subst 7292 216 7293 9523 7312
mp 9519 9522 9524
mp 9509 9518 9525
mp 9467 9505 9526
mp 9454 9463 9527
intro 9528
gen 9529
gen 9530
mp 253 9449 9531
intro 9532
= 5152 348
imp 9534 89
all 9535
imp 9536 89
* 112 64
= 9538 69
spec 9535 64 824
* 127 5305
= 9541 1
* 238 5
* 5506 17
= 9544 6649
refl 9543
law 9546
subst 9545 238 17 824 9547
= 1 9544
spec 6015 1 6016
spec 5541 5 9550
subst 9549 9543 9538 9551 9547
subst 9542 9543 69 9548 9552
mp 9539 9540 9553
intro 9554
mp 9537 824 9555
intro 9556
gen 9557
mp 241 824 9558
intro 9559
dne 9560
intro 9561
gen 9562
gen 9563
gen 9564
mp 250 9533 9565
intro 9566
+ 6821 1
= 9568 69
imp 9569 89
all 9570
imp 9571 89
= 216 6821
imp 9573 89
all 9574
imp 9575 89
= 9568 5
imp 9577 89
all 9578
imp 9579 89
imp 9580 229
imp 9576 9581
spec 9206 6821 9207
spec 9582 59 9583
= 51 6821
= 51 1
imp 9586 229
spec 110 51 824
spec 9587 6821 9588
= 1 6821
refl 6821
law 9591
subst 9590 6821 51 6836 9592
mp 9585 9589 9593
mp 9576 9584 9594
= 9568 148
imp 9596 89
all 9597
imp 9598 89
imp 229 9599
imp 493 9600
= 1616 5506
imp 9602 89
all 9603
imp 9604 89
imp 108 9605
imp 359 9606
all 9607
spec 1752 5 1753
spec 9608 51 9609
spec 9601 1 9610
mp 225 9611 824
mp 229 9612 824
mp 9572 9595 9613
intro 9614
intro 9615
gen 9616
gen 9617
mp 237 9567 9618
intro 9619
imp 97 220
spec 175 0 824
spec 9621 1 9622
mp 97 9623 6293
gen 9624
mp 221 9620 9625
intro 9626
spec 977 1 978
spec 6287 5 9628
spec 2932 1 2933
mp 108 9630 824
mp 187 9631 824
mp 186 9629 9632
mp 204 9633 824
mp 951 952 9634
intro 9635
dne 9636
intro 9637
intro 9638
gen 9639
gen 9640
mp 215 9627 9641
intro 9642
mp 192 8828 824
= 562 112
imp 9645 89
all 9646
imp 9647 89
spec 9646 1 824
+ 561 5
= 9650 1
= 1 133
refl 135
law 9653
subst 9652 135 17 824 9654
subst 1811 17 135 9655 1913
= 9650 128
+ 51 2325
+ 112 193
+ 127 6
= 1 9660
= 9660 1
+ 112 216
+ 127 4807
= 9664 1
+ 51 113
+ 51 2124
= 9667 216
spec 5045 1 5046
refl 9666
law 9670
subst 9668 113 2325 9669 9671
+ 127 216
+ 51 128
= 9673 9674
spec 5057 51 5058
spec 9675 1 9676
subst 9665 9666 9658 9672 9677
= 9660 128
refl 9659
law 9680
subst 9679 193 216 7312 9681
subst 9662 9663 9658 9678 9682
subst 9661 9659 9658 9683 9681
+ 5450 1
+ 4789 5
= 9686 1
+ 4789 1
= 9688 9674
spec 6696 112 6697
spec 9689 1 9690
subst 9687 9666 9658 9672 9691
= 9650 13
refl 665
law 9694
subst 9693 283 5450 5676 9695
subst 9651 9685 9658 9692 9696
subst 9651 9658 9659 9684 9697
subst 9657 193 5 8066 9698
subst 9651 135 17 9656 9699
mp 6282 9649 9700
intro 9701
mp 9648 824 9702
intro 9703
gen 9704
mp 196 9644 9705
intro 9706
dne 9707
mp 6285 824 9708
intro 9709
= 112 113
= 1 5662
refl 7268
law 9713
subst 9712 7268 17 7684 9714
subst 9711 0 1 8835 9715
subst 1836 25 5 824 9716
mp 37 824 9717
intro 9718
dne 9719
mp 6285 824 9720
intro 9721
mp 192 9710 9722
intro 9723
dne 9724
mp 6285 824 9725
intro 9726
gen 9727
mp 107 824 9728
intro 9729
dne 9730
intro 9731
intro 9732
gen 9733
gen 9734
mp 211 9643 9735
intro 9736
imp 186 89
= 8 168
imp 9739 89
all 9740
imp 9741 89
imp 9738 9742
all 9743
imp 206 9744
all 9745
imp 97 89
imp 9747 9172
all 9748
ind 206
mp 97 824 6293
intro 9751
dne 9752
intro 9753
gen 9754
mp 9749 9750 9755
= 25 283
imp 9757 89
all 9758
imp 9759 89
spec 175 1 824
spec 174 17 9761
imp 9233 363
spec 9763 1 824
= 562 6
imp 9765 89
all 9766
imp 9767 89
imp 635 9768
spec 175 17 824
spec 9769 1 9770
mp 121 9771 824
subst 974 193 5 8066 9772
mp 6285 824 9773
intro 9774
mp 272 9764 9775
mp 264 9762 9776
subst 9229 193 5 8066 9777
mp 9760 824 9778
intro 9779
gen 9780
mp 196 9644 9781
intro 9782
dne 9783
mp 9742 824 9784
intro 9785
spec 97 6 824
subst 9155 0 1 8835 9787
mp 9742 824 9788
intro 9789
mp 192 9786 9790
intro 9791
dne 9792
intro 9793
gen 9794
intro 9795
gen 9796
mp 9746 9756 9797
mp 207 9737 9798
intro 9799
= 193 0
imp 9801 89
= 6 193
imp 9803 89
all 9804
imp 9805 89
imp 9802 9806
imp 198 9807
all 9808
= 0 0
imp 9810 89
= 0 193
imp 9812 89
all 9813
imp 9814 89
imp 9811 9815
ind 198
refl 0
law 9818
mp 9810 824 9819
intro 9820
dne 9821
intro 9822
mp 9816 9817 9823
= 193 193
spec 9804 1 824
refl 193
law 9827
mp 9825 9826 9828
intro 9829
intro 9830
intro 9831
gen 9832
mp 9809 9824 9833
mp 199 9800 9834
intro 9835
mp 186 9629 824
spec 110 1 824
spec 109 5 9838
subst 2963 5 1 824 2965
mp 3438 9839 9840
mp 204 9837 9841
mp 951 952 9842
intro 9843
intro 9844
gen 9845
gen 9846
mp 190 9836 9847
intro 9848
nz 1
law 9850
+ 5 193
= 9852 7266
+ 1 6
= 9854 7298
= 6 0
imp 9855 9856
+ 1 168
= 9858 13
= 168 5
imp 9859 9860
all 9861
spec 46 193 824
spec 9862 0 9863
spec 9857 5 9864
+ 17 6
= 9866 1
= 1 7268
refl 7266
law 9869
subst 9868 7266 5 7272 9870
subst 7244 5 7266 9871 824
+ 17 4807
= 9873 1
+ 17 216
= 9875 7254
spec 4898 51 4899
spec 9876 1 9877
subst 9874 6141 7241 7252 9878
= 9866 25
refl 9852
law 9881
subst 9880 193 216 7312 9882
subst 9867 6140 7241 9879 9883
subst 9867 7241 7 7287 9884
subst 9867 7 7266 9872 9885
mp 9853 9865 9886
mp 9801 9851 9887
mp 89 824 9888
intro 9889
gen 9890
mp 179 824 9891
intro 9892
dne 9893
intro 9894
gen 9895
mp 182 9849 9896
intro 9897
spec 9511 1 824
+ 283 5
= 9900 193
= 1 135
refl 25
law 9903
subst 9902 25 5 824 9904
subst 2963 5 25 9905 2965
= 9900 1
+ 51 42
s 25
s 135
= 1 9910
= 9910 1
+ 42 51
+ 5 112
+ 9914 51
= 9915 1
+ 1 7245
spec 6142 17 6144
+ 1 7263
+ 5 5658
= 9920 8
refl 9919
law 9922
subst 9921 7263 7245 7679 9923
+ 9914 1
= 9925 4896
spec 22 17 4589
spec 9926 51 9927
subst 9916 9919 9917 9924 9928
subst 9916 9917 9908 9918 9929
s 42
= 1 9915
+ 42 0
s 9933
+ 9914 0
s 9935
= 9936 193
add0 42
law 9938
refl 9934
law 9940
subst 9937 9933 42 9939 9941
addS 42 0
law 9943
subst 9916 9934 9931 9942 9944
refl 9913
law 9946
subst 9932 9913 9931 9945 9947
= 9910 193
spec 2326 1 2327
refl 9909
law 9951
subst 9949 25 42 9950 9952
subst 9912 9931 9913 9948 9953
subst 9912 9913 9908 9930 9954
subst 9911 9909 9908 9955 9952
+ 5450 5
= 9957 1
+ 51 135
= 9959 216
refl 7254
law 9961
subst 9960 25 42 9950 9962
= 9685 9666
spec 6696 17 6697
spec 9964 1 9965
subst 9958 7254 9908 9963 9966
= 9900 13
refl 169
law 9969
subst 9968 168 7245 7694 9970
subst 9907 7253 9908 9967 9971
subst 9907 9908 9909 9956 9972
subst 9901 25 5 9906 9973
mp 170 9899 9974
intro 9975
mp 9513 824 9976
intro 9977
gen 9978
mp 107 824 9979
intro 9980
dne 9981
intro 9982
gen 9983
gen 9984
mp 176 9898 9985
intro 9986
spec 130 1 824
+ 113 5
= 9989 18
= 5373 113
= 2124 112
imp 9991 9992
= 1967 8
= 1966 5
imp 9994 9995
all 9996
spec 40 113 824
spec 9997 17 9998
spec 9993 5 9999
+ 2124 17
= 10001 1
+ 1 9914
+ 133 5
= 1 10004
= 10004 1
+ 17 127
+ 10007 5
= 10008 1
+ 5 2325
spec 32 112 4914
+ 17 2124
= 10012 25
refl 4896
law 10014
subst 10013 113 2325 9669 10015
+ 10007 1
+ 17 128
= 10017 10018
spec 4546 112 4547
spec 10019 1 10020
subst 10009 4896 10010 10016 10021
subst 10009 10010 10003 10011 10022
= 10004 13
spec 5045 5 5046
refl 159
law 10026
subst 10024 135 9914 10025 10027
subst 10006 9925 10003 10023 10028
subst 10005 159 10003 10029 10027
+ 2325 5
+ 5 127
+ 10032 17
= 10033 1
+ 1 135
+ 5 133
= 10036 8
refl 10035
law 10038
subst 10037 135 9914 10025 10039
+ 10032 1
= 10041 5066
spec 22 112 4589
spec 10042 5 10043
subst 10034 10035 10003 10040 10044
= 10001 42
refl 9989
law 10047
subst 10046 113 2325 9669 10048
subst 10002 10031 10003 10045 10049
subst 10002 10003 159 10030 10050
subst 10002 159 18 824 10051
mp 9990 10000 10052
mp 114 9988 10053
intro 10054
mp 132 824 10055
intro 10056
gen 10057
mp 162 824 10058
intro 10059
dne 10060
intro 10061
gen 10062
gen 10063
gen 10064
mp 167 9987 10065
intro 10066
* 364 112
+ 10068 1
= 10069 146
imp 10070 89
all 10071
imp 10072 89
* 512 127
+ 10074 1
= 10075 10068
imp 10076 89
all 10077
imp 10078 89
+ 5281 5152
+ 10068 10080
= 10081 146
spec 10077 10080 824
+ 5306 64
+ 10074 10084
= 10085 5799
= 1 4429
refl 475
law 10088
subst 10087 475 127 824 10089
subst 3384 127 475 10090 3386
* 4429 5
+ 5306 10092
+ 10074 10093
* 4429 1
= 10094 10095
= 1 2124
refl 113
law 10098
subst 10097 113 17 824 10099
subst 1811 17 113 10100 1913
= 10094 1
+ 5281 5421
+ 4470 10103
+ 64 10104
* 475 113
* 4429 2124
= 1 10107
= 10107 1
+ 5 364
* 10110 2325
+ 17 512
* 10112 10032
= 10113 1
+ 64 5281
+ 4470 5421
+ 10115 10116
+ 5305 5306
* 127 512
+ 4489 10119
+ 10118 10120
= 10121 1
+ 5281 10116
+ 64 10123
+ 5306 10120
+ 5305 10125
= 10126 5324
+ 5306 4516
+ 4489 6681
= 10128 10129
spec 7738 4470 7739
spec 10130 5421 10131
refl 10124
law 10133
subst 10127 10123 10104 10132 10134
+ 10118 1
+ 5305 6681
= 10136 10137
spec 5441 5281 5442
spec 10138 10116 10139
subst 10122 10124 10105 10135 10140
* 5 2325
* 364 2325
+ 10142 10143
* 17 10032
* 512 10032
+ 10145 10146
= 10147 1
+ 10115 10143
+ 10118 10146
= 10150 10136
= 10146 1
+ 4804 10068
+ 5125 10074
= 10154 1
+ 4470 10068
+ 4489 10074
= 10157 4516
spec 5132 112 5133
refl 10156
law 10160
subst 10158 10068 5421 10159 10161
+ 1 10074
= 10154 10163
refl 10153
law 10165
subst 10164 4804 4470 5134 10166
subst 10155 10156 10116 10162 10167
* 512 8
+ 5125 5131
= 10169 10170
* 519 8
+ 1108 7882
= 10172 10173
all 10174
spec 74 364 824
spec 10175 1 10176
spec 10171 112 10177
subst 10152 10153 10116 10168 10178
refl 10149
law 10180
subst 10151 10143 10116 10179 10181
+ 1 10146
= 10147 10183
= 10145 1
+ 59 5281
+ 69 5306
= 10187 7558
refl 10186
law 10189
subst 10188 59 64 6741 10190
spec 4657 1 4658
spec 72 112 10192
subst 10185 10186 10115 10191 10193
refl 10144
law 10195
subst 10184 10142 10115 10194 10196
subst 10148 10149 10117 10182 10197
* 10112 1
+ 70 5131
= 10199 10200
* 135 1
+ 238 59
= 10202 10203
all 10204
spec 80 5 824
spec 10205 364 10206
spec 10201 2325 10207
subst 10114 10144 10117 10198 10208
subst 10114 10117 10105 10141 10209
* 10110 113
* 10112 2124
= 10212 10199
refl 10211
law 10214
subst 10213 113 2325 9669 10215
* 1 2124
= 10107 10217
spec 4751 5 4752
refl 10106
law 10220
subst 10218 475 10110 10219 10221
subst 10109 10211 10111 10216 10222
subst 10109 10111 10105 10210 10223
subst 10108 10106 10105 10224 10221
+ 4470 5281
+ 64 10226
+ 5421 10227
+ 4489 5306
+ 5305 10229
+ 10119 10230
= 10231 1
+ 5421 10226
+ 64 10233
+ 10119 10229
+ 5305 10235
= 10236 5324
= 10235 1
+ 5421 5281
+ 4470 10239
+ 10119 5306
+ 4489 10241
= 10242 4516
+ 10119 1
+ 1 10119
= 10244 10245
spec 15 5421 824
spec 10246 5281 10247
refl 10240
law 10249
subst 10243 10239 10103 10248 10250
+ 10119 4516
+ 4489 10244
= 10252 10253
* 364 519
+ 10255 8
+ 10255 1
+ 5 10257
= 10256 10258
all 10259
spec 34 5421 824
spec 10260 4470 10261
spec 10254 5281 10262
subst 10238 10240 10104 10251 10263
refl 10234
law 10265
subst 10237 10233 10104 10264 10266
+ 10119 5324
+ 5305 10244
= 10268 10269
spec 10260 64 10261
spec 10270 10226 10271
subst 10232 10234 10105 10267 10272
* 475 1
+ 5281 10274
+ 5421 10275
+ 10119 10093
= 10277 10244
= 10093 1
+ 64 4470
+ 5281 10280
+ 5305 4489
+ 5306 10282
= 10283 1
+ 5281 4470
+ 64 10285
+ 5306 4489
+ 5305 10287
= 10288 5324
spec 7559 4470 7560
refl 10286
law 10291
subst 10289 10285 10226 10290 10292
+ 5306 5324
= 10294 10137
spec 7738 64 7739
spec 10295 4470 10296
subst 10284 10286 10227 10293 10297
= 10093 6681
= 10092 1
* 10110 1
* 10112 5
= 10302 1
+ 59 4804
+ 69 5125
= 10305 1
+ 64 4804
+ 5305 5125
= 10308 5324
refl 10307
law 10310
subst 10309 4804 4470 5134 10311
= 10305 5138
refl 10304
law 10314
subst 10313 59 64 6741 10315
subst 10306 10307 10280 10312 10316
spec 10201 1 10207
subst 10303 10304 10280 10317 10318
= 10092 64
refl 10274
law 10321
subst 10320 475 10110 10219 10322
subst 10300 10301 10280 10319 10323
refl 10275
law 10325
subst 10299 10274 10280 10324 10326
subst 10279 10281 10227 10298 10327
refl 10276
law 10329
subst 10278 10275 10227 10328 10330
+ 1 10093
= 10094 10332
+ 10068 10275
refl 10334
law 10335
subst 10333 10068 5421 10159 10336
subst 10102 10276 10228 10331 10337
subst 10102 10228 10105 10273 10338
subst 10102 10105 10106 10225 10339
subst 10096 113 17 10101 10340
subst 10086 475 127 10091 10341
mp 10082 10083 10342
intro 10343
mp 10079 824 10344
intro 10345
gen 10346
mp 116 824 10347
intro 10348
dne 10349
mp 10073 824 10350
intro 10351
gen 10352
mp 131 824 10353
intro 10354
dne 10355
intro 10356
intro 10357
gen 10358
gen 10359
gen 10360
gen 10361
mp 158 10067 10362
intro 10363
+ 364 112
+ 10365 1
= 10366 133
imp 10367 89
all 10368
imp 10369 89
+ 512 127
+ 10371 1
= 10372 10365
imp 10373 89
all 10374
imp 10375 89
+ 10365 8
= 10377 133
spec 10374 8 824
+ 10371 18
= 10380 2325
+ 4429 1
= 10380 10382
= 10380 1
+ 112 364
+ 5 10385
+ 1 10386
+ 475 113
+ 4429 2124
= 1 10389
= 10389 1
+ 10110 2325
+ 10112 10032
= 10393 1
+ 1 10385
+ 5 10395
spec 32 10385 4914
+ 364 2325
+ 5 10398
+ 512 10032
+ 17 10400
= 10401 25
= 10400 1
+ 1 10365
+ 5 10371
= 10405 8
spec 4751 112 4752
refl 10404
law 10408
subst 10406 10365 10385 10407 10409
+ 512 8
+ 5 1537
= 10411 10412
+ 519 8
+ 5 1546
= 10414 10415
all 10416
spec 34 364 824
spec 10417 1 10418
spec 10413 112 10419
subst 10403 10404 10395 10410 10420
refl 10399
law 10422
subst 10402 10398 10395 10421 10423
+ 10112 1
+ 17 1537
= 10425 10426
spec 4546 364 4547
spec 10427 2325 10428
subst 10394 10399 10396 10424 10429
subst 10394 10396 10387 10397 10430
+ 10110 113
+ 10112 2124
= 10433 10425
refl 10432
law 10435
subst 10434 113 2325 9669 10436
+ 1 2124
= 10389 10438
refl 10388
law 10440
subst 10439 475 10110 10219 10441
subst 10391 10432 10392 10437 10442
subst 10391 10392 10387 10431 10443
subst 10390 10388 10387 10444 10441
+ 10385 13
+ 127 512
+ 10447 4598
= 10448 1
+ 1 10110
+ 112 10450
+ 5 10112
+ 127 10452
= 10453 1
+ 112 10110
+ 1 10455
+ 127 10112
+ 5 10457
= 10458 8
+ 127 25
= 10460 10018
spec 5057 5 5058
spec 10461 364 10462
refl 10456
law 10464
subst 10459 10455 10386 10463 10465
spec 5067 10110 5068
subst 10454 10456 10387 10466 10467
+ 364 13
+ 112 10469
+ 512 4598
+ 127 10471
= 10472 128
= 10471 1
+ 1 475
+ 5 4429
= 10476 8
refl 10475
law 10478
subst 10477 475 10110 10219 10479
spec 10413 5 10419
subst 10474 10475 10450 10480 10481
refl 10470
law 10483
subst 10473 10469 10450 10482 10484
+ 10447 1
+ 127 1537
= 10486 10487
+ 475 1
= 10489 5054
all 10490
spec 23 112 824
spec 10491 364 10492
spec 10488 13 10493
subst 10449 10470 10451 10485 10494
subst 10449 10451 10387 10468 10495
+ 10385 8
+ 10447 18
= 10498 10486
refl 10497
law 10500
subst 10499 8 13 4856 10501
+ 1 18
= 10380 10503
refl 10377
law 10505
subst 10504 10365 10385 10407 10506
subst 10384 10497 10446 10502 10507
subst 10384 10446 10387 10496 10508
subst 10384 10387 10388 10445 10509
subst 10383 113 17 10101 10510
subst 10381 475 127 10091 10511
mp 10378 10379 10512
intro 10513
mp 10376 824 10514
intro 10515
gen 10516
mp 116 824 10517
intro 10518
dne 10519
mp 10370 824 10520
intro 10521
gen 10522
mp 131 824 10523
intro 10524
dne 10525
intro 10526
intro 10527
gen 10528
gen 10529
gen 10530
gen 10531
mp 145 10364 10532
intro 10533
= 5065 17
spec 9426 8 824
+ 364 18
= 10537 1
= 10537 13
= 1 1966
subst 10540 2124 112 824 2131
refl 112
law 10542
subst 6479 112 2124 10541 10543
+ 1 10032
+ 1966 5
= 1 10546
= 10546 1
+ 2322 5
= 10549 1
+ 5 3418
spec 32 127 4914
+ 17 475
= 10553 25
spec 4821 1 4822
refl 5066
law 10556
subst 10554 128 3418 10555 10557
+ 2322 1
+ 17 1454
= 10559 10560
spec 4546 127 4547
spec 10561 1 10562
subst 10550 5066 10551 10558 10563
subst 10550 10551 10545 10552 10564
= 10546 13
spec 4821 5 4822
refl 5373
law 10568
subst 10566 2124 10032 10567 10569
subst 10548 10041 10545 10565 10570
subst 10547 5373 10545 10571 10569
+ 127 13
+ 364 4598
= 10574 1
+ 5 1966
= 10576 8
refl 10438
law 10578
subst 10577 2124 10032 10567 10579
all 10413
spec 34 127 824
spec 10581 1 10582
spec 5056 5 10583
subst 10575 10438 10545 10580 10584
= 10537 1454
refl 5065
law 10587
subst 10586 8 13 4856 10588
subst 10538 10573 10545 10585 10589
subst 10538 10545 5373 10572 10590
subst 10539 2124 112 10544 10591
subst 10538 113 17 10101 10592
mp 10535 10536 10593
intro 10594
mp 9428 824 10595
intro 10596
gen 10597
mp 116 824 10598
intro 10599
dne 10600
mp 1640 824 10601
intro 10602
gen 10603
mp 116 824 10604
intro 10605
dne 10606
intro 10607
intro 10608
gen 10609
gen 10610
gen 10611
mp 126 10534 10612
intro 10613
= 7266 1
spec 106 0 824
= 7268 1
subst 10617 5 1 824 7272
mp 10615 10616 10618
intro 10619
intro 10620
gen 10621
gen 10622
mp 111 10614 10623
intro 10624
= 7293 193
spec 100 51 824
= 1 6
subst 10628 193 216 7312 9828
subst 7297 216 193 10629 7295
mp 10626 10627 10630
intro 10631
gen 10632
mp 103 10625 10633
intro 10634
spec 95 1 824
spec 3 1 824
mp 3 10636 10637
intro 10638
gen 10639
mp 98 10635 10640
intro 10641
= 7298 1
spec 90 0 824
mp 10643 10644 7302
intro 10645
gen 10646
mp 93 10642 10647
intro 10648
* 69 193
* 5 193
* 17 10651
= 10650 10652
imp 84 10653
all 10654
* 59 0
* 1 0
* 5 10657
= 10656 10658
ind 84
* 69 0
= 10661 1
* 5 0
* 17 0
= 10664 70
= 1 10663
mul0 1
law 10667
refl 10657
law 10669
subst 10666 10657 0 10668 10670
refl 10663
law 10672
subst 10665 0 10657 10671 10673
= 1 10664
mul0 5
law 10676
subst 10675 10663 0 10677 10673
subst 8829 10663 10658 10674 10678
mul0 59
law 10680
subst 10662 0 10658 10679 10681
mp 10659 10660 10682
* 348 6
= 10684 1
+ 82 69
* 348 5
+ 10687 348
= 10688 1
+ 83 69
+ 7988 348
= 10691 1
+ 59 5
* 17 10693
+ 69 17
* 112 10695
= 10696 238
* 17 6
= 1 10698
mulS 5 1
law 10700
refl 10651
law 10702
subst 10699 10651 10693 10701 10703
refl 10694
law 10705
subst 10697 10693 10651 10704 10706
= 1 10696
+ 69 1
* 112 10709
+ 7988 238
= 10710 10711
spec 5509 59 5510
spec 10712 5 10713
subst 10708 10694 10690 10714 10706
subst 10692 10694 10652 10707 10715
= 10688 7046
refl 10686
law 10718
subst 10717 82 83 824 10719
subst 10689 10690 10652 10716 10720
mulS 69 1
law 10722
subst 10685 10686 10652 10721 10723
intro 10724
gen 10725
mp 10655 10683 10726
gen 10727
gen 10728
mp 87 10649 10729
intro 10730
+ 112 17
* 10732 5
= 10733 1
* 1 18
* 5 10732
= 10736 1
+ 6649 64
+ 5281 5305
= 10739 1
+ 70 64
+ 148 5305
+ 148 1
= 10742 10743
spec 66 1 824
spec 65 5 10745
refl 10741
law 10747
subst 10744 64 59 10746 10748
+ 1 5305
= 10739 10750
spec 65 17 10745
refl 10738
law 10753
subst 10751 6649 70 10752 10754
subst 10740 10741 77 10749 10755
* 5 113
+ 5281 59
= 10757 10758
spec 73 17 4694
spec 10759 5 10760
subst 10737 10738 77 10756 10761
* 10732 1
* 1 10732
= 10763 10764
spec 66 18 824
spec 10765 1 10766
subst 10734 10735 77 10762 10767
gen 10768
gen 10769
gen 10770
mp 81 10731 10771
intro 10772
* 17 9852
* 17 193
+ 69 10775
= 10774 10776
imp 72 10777
all 10778
* 5 7298
+ 59 10663
= 10780 10781
ind 72
* 17 7266
= 10784 1
= 69 1
+ 59 0
+ 69 0
= 10788 10709
refl 10787
law 10790
subst 10789 0 10663 10678 10791
= 1 10788
add0 59
law 10794
subst 10793 10787 59 10795 10791
subst 10786 10787 10781 10792 10796
= 10784 70
refl 10780
law 10799
subst 10798 7298 1 7302 10800
subst 10785 59 10781 10797 10801
mp 10782 10783 10802
* 112 9866
= 10804 1
* 17 9
s 18
* 112 10807
= 10808 1
+ 68 17
* 112 18
+ 10811 112
= 10812 1
+ 71 17
+ 348 148
+ 10815 112
= 10816 1
+ 70 17
+ 69 10818
+ 148 112
+ 348 10820
+ 348 1
= 10821 10822
* 112 6
= 1 10824
mulS 17 1
law 10826
refl 10775
law 10828
subst 10825 10775 10818 10827 10829
refl 10819
law 10831
subst 10823 10818 10775 10830 10832
+ 10815 1
+ 348 10743
= 10834 10835
+ 5276 5
+ 10837 1
+ 5276 8
= 10838 10839
all 10840
spec 23 69 824
spec 10841 70 10842
spec 10836 17 10843
subst 10817 10819 10776 10833 10844
= 10812 2325
refl 10810
law 10847
subst 10846 68 71 824 10848
subst 10813 10814 10776 10845 10849
mulS 17 8
law 10851
subst 10809 10810 10776 10850 10852
= 10804 238
addS 5 1
law 10855
refl 10774
law 10857
subst 10854 9852 9 10856 10858
subst 10805 10806 10776 10853 10859
intro 10860
gen 10861
mp 10779 10803 10862
gen 10863
gen 10864
mp 75 10773 10865
intro 10866
= 10651 8855
imp 65 10868
all 10869
= 10657 48
ind 65
= 10663 1
* 0 5
= 1 10874
spec 49 1 824
refl 48
law 10877
subst 10875 48 0 10876 10878
subst 10873 0 48 10879 10668
mp 10871 10872 10880
= 10698 1
= 10695 1
+ 64 5
* 6 17
= 1 10885
spec 62 1 824
spec 61 5 10887
refl 8855
law 10889
subst 10886 8855 10884 10888 10890
= 10695 42
refl 10693
law 10893
subst 10892 59 64 824 10894
subst 10883 10884 8855 10891 10895
subst 10882 10693 8855 10896 10701
intro 10897
gen 10898
mp 10870 10881 10899
gen 10900
mp 67 10867 10901
intro 10902
* 6 193
+ 10651 193
= 10904 10905
imp 61 10906
all 10907
+ 10657 0
= 8979 10909
ind 61
= 8983 1
+ 10663 0
= 1 10913
add0 10657
law 10915
refl 10909
law 10917
subst 10914 10909 10657 10916 10918
subst 8829 10657 10909 10919 10671
subst 10912 0 10909 10920 8987
mp 10910 10911 10921
* 168 6
= 10923 1
+ 7523 168
= 10925 1
+ 60 6
+ 69 5
+ 10928 168
= 10929 1
+ 60 5
s 10931
+ 10928 17
s 10933
= 10934 1
+ 10693 1
s 10936
+ 10695 5
s 10938
= 10939 1
+ 10693 193
+ 10695 6
= 10942 9854
refl 10941
law 10944
subst 10943 10693 10651 10704 10945
= 1 10942
addS 10693 1
law 10948
subst 10947 10941 10937 10949 10945
subst 10940 10941 10905 10946 10950
= 10934 193
+ 10928 1
+ 10709 5
= 10953 10954
+ 445 1
+ 10822 5
= 10956 10957
all 10958
spec 29 59 824
spec 10959 1 10960
spec 10955 5 10961
refl 10932
law 10963
subst 10952 10931 10936 10962 10964
subst 10935 10937 10905 10951 10965
addS 60 5
law 10967
subst 10930 10932 10905 10966 10968
= 10925 9858
subst 10970 58 60 824 9109
subst 10926 10927 10905 10969 10971
mulS 6 1
law 10973
subst 10924 9107 10905 10972 10974
intro 10975
gen 10976
mp 10908 10922 10977
gen 10978
mp 63 10903 10979
intro 10980
* 51 193
= 10982 193
imp 56 10983
all 10984
* 51 0
= 10986 0
ind 56
mul0 51
law 10989
mp 10987 10988 10990
* 51 6
= 10992 1
+ 55 51
+ 1644 51
= 10995 1
+ 55 0
s 10997
+ 1644 0
s 10999
= 11000 1
s 55
s 1644
= 11003 193
refl 11002
law 11005
subst 11004 55 1 824 11006
= 11000 193
add0 55
law 11009
refl 10998
law 11011
subst 11008 10997 55 11010 11012
subst 11001 11002 193 11007 11013
addS 55 0
law 11015
subst 10996 10998 193 11014 11016
mulS 51 1
law 11018
subst 10993 10994 193 11017 11019
intro 11020
gen 11021
mp 10985 10991 11022
mp 57 10981 11023
intro 11024
= 4640 1
+ 10657 1
+ 10663 5
= 11028 1
= 11028 13
refl 11027
law 11031
subst 11030 10657 0 10668 11032
subst 11029 2 1 10637 11033
mulS 1 0
law 11035
subst 11026 11027 1 11034 11036
gen 11037
mp 54 11025 11038
intro 11039
* 0 193
= 11041 0
imp 49 11042
all 11043
* 0 0
= 11045 0
ind 49
mul0 0
law 11048
mp 11046 11047 11049
* 0 6
= 11051 1
+ 48 0
+ 10874 0
= 11054 1
add0 48
law 11056
subst 11055 48 0 824 11057
mulS 0 1
law 11059
subst 11052 11053 0 11058 11060
intro 11061
gen 11062
mp 11044 11050 11063
mp 50 11040 11064
intro 11065
= 113 25
imp 11067 3415
= 128 8
= 127 5
imp 11069 11070
all 11071
spec 40 17 824
spec 11072 5 11073
spec 11068 1 11074
= 135 1
= 9914 1
spec 14 5 7294
subst 11077 13 8 11078 824
subst 11076 42 8 11079 9950
mp 36 11075 11080
intro 11081
gen 11082
gen 11083
gen 11084
mp 47 11066 11085
intro 11086
+ 17 193
= 11088 9852
imp 11089 37
imp 38 11090
all 11091
= 7266 7298
imp 11093 104
ind 38
subst 10617 7298 1 7302 824
subst 1649 7266 1 11096 9871
intro 11097
mp 11094 11095 11098
= 9909 9
inj 25 8
law 11101
+ 112 6
= 11103 1
subst 11104 9852 9 10856 824
= 1 11103
addS 17 1
law 11107
refl 11088
law 11109
subst 11106 11088 9909 11108 11110
subst 9912 11088 9 11105 11111
mp 11100 11102 11112
mp 36 824 11113
intro 11114
intro 11115
gen 11116
mp 11092 11099 11117
gen 11118
gen 11119
mp 41 11087 11120
intro 11121
+ 112 18
= 11123 1
+ 10732 5
= 11125 1
+ 4598 1
+ 17 112
+ 11128 1
= 11129 5351
spec 4546 17 4547
spec 11130 1 11131
= 11125 13
spec 2326 5 2327
refl 19
law 11135
subst 11133 18 4598 11134 11136
subst 11126 11127 31 11132 11137
= 1 11125
+ 10732 1
= 11140 5350
spec 5375 5 5376
spec 11141 1 11142
subst 11139 19 20 11143 11136
subst 11124 19 31 11138 11144
gen 11145
gen 11146
gen 11147
mp 35 11122 11148
intro 11149
+ 17 13
+ 135 17
= 1 11152
spec 5375 1 5376
spec 4545 5 11154
refl 26
law 11156
subst 11153 26 11151 11155 11157
= 11123 113
refl 20
law 11160
subst 11159 8 13 4856 11161
subst 11124 11151 26 11158 11162
subst 11126 20 26 11163 11143
gen 11164
gen 11165
gen 11166
mp 30 11150 11167
intro 11168
+ 18 193
+ 17 9852
= 11170 11171
imp 21 11172
all 11173
+ 8 0
+ 5 7298
= 11175 11176
ind 21
+ 18 0
= 11179 1
= 18 25
= 1 7266
refl 7298
law 11183
subst 11182 7298 1 7302 11184
refl 8
law 11186
subst 11181 1 7298 11185 11187
add0 8
law 11189
subst 11180 8 11176 11188 11190
mp 11177 11178 11191
+ 10732 6
= 11193 1
s 19
s 11125
= 11196 1
s 20
s 11123
= 11199 1
+ 17 9
+ 112 10807
= 11202 113
= 1 9866
subst 11204 9852 9 10856 9882
refl 11201
law 11206
subst 11203 9 9852 11205 11207
= 1 11202
addS 17 8
law 11210
subst 11209 11201 11198 11211 11207
subst 11200 11201 11171 11208 11212
= 11196 193
refl 11195
law 11215
subst 11214 19 20 824 11216
subst 11197 11198 11171 11213 11217
addS 18 1
law 11219
subst 11194 11195 11171 11218 11220
intro 11221
gen 11222
mp 11174 11192 11223
gen 11224
gen 11225
mp 24 11169 11226
intro 11227
= 9852 7236
imp 14 11229
all 11230
= 7298 2
ind 14
+ 0 5
= 1 11234
refl 2
law 11236
subst 11235 2 1 10637 11237
subst 10615 1 2 11238 7302
mp 11232 11233 11239
= 10807 1
s 13
= 1 7239
spec 11 1 824
spec 10 5 11244
subst 11243 7236 11242 11245 7314
= 10807 193
refl 9
law 11248
subst 11247 8 13 824 11249
subst 11241 11242 7236 11246 11250
subst 9867 9 7236 11251 10856
intro 11252
gen 11253
mp 11231 11240 11254
gen 11255
mp 16 11228 11256
intro 11257
+ 6 193
s 9852
= 11259 11260
imp 10 11261
all 11262
+ 193 0
= 11264 7299
ind 10
+ 6 0
= 11267 1
subst 9803 1 7298 11185 9828
add0 193
law 11270
subst 11268 193 7299 11269 11271
mp 11265 11266 11272
+ 168 6
= 11274 1
s 7
s 7242
= 11277 1
s 9
s 10807
= 11280 193
refl 11279
law 11282
subst 11281 9 9852 11205 11283
= 11277 193
refl 11276
law 11286
subst 11285 7 9 824 11287
subst 11278 11279 11260 11284 11288
addS 6 1
law 11290
subst 11275 11276 11260 11289 11291
intro 11292
gen 11293
mp 11263 11273 11294
gen 11295
mp 12 11258 11296
intro 11297
+ 0 193
= 11299 193
imp 3 11300
all 11301
+ 0 0
= 11303 0
ind 3
add0 0
law 11306
mp 11304 11305 11307
+ 0 6
= 11309 1
s 2
s 11234
= 11312 193
refl 11311
law 11314
subst 11313 2 1 824 11315
addS 0 1
law 11317
subst 11310 11311 193 11316 11318
intro 11319
gen 11320
mp 11302 11308 11321
mp 4 11298 11322"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 + (n5 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 + (n5 * n8)))) → False)) → False) → False)) → False))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((n8 + n9) = n6) → False)) → False)))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 + (n5 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 + (n5 * n8)))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, ((n8 + n9) = n6)))))))))))))))))) :=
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
