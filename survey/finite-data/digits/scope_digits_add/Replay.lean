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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
= 0 10
v n1
= 12 10
imp 11 13
s 10
+ 15 2
= 16 4
imp 17 6
all 18
imp 19 6
s 12
+ 21 2
v n6
= 22 23
imp 24 6
all 25
imp 26 6
v n2
* 4 28
+ 29 2
v n3
* 4 31
+ 0 32
= 30 33
imp 34 6
imp 27 35
imp 36 6
imp 37 6
all 38
imp 39 6
imp 20 40
imp 41 6
imp 14 42
imp 43 6
* 0 28
+ 31 45
= 2 46
imp 11 47
= 22 4
imp 49 6
all 50
imp 51 6
* 4 2
+ 53 12
= 54 33
imp 55 6
all 56
imp 57 6
imp 58 6
imp 52 59
imp 60 6
imp 20 61
imp 62 6
imp 48 63
imp 64 6
= 12 28
= 2 31
imp 67 6
imp 66 68
imp 69 6
imp 65 70
imp 44 71
imp 9 72
all 73
all 74
all 75
all 76
all 77"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 0
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 7 109
imp 269 76
all 270
imp 271 76
* 94 17
+ 273 1
= 274 109
imp 275 76
imp 272 276
imp 277 76
imp 278 76
all 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
imp 262 164
+ 130 1
= 287 109
imp 288 76
imp 272 289
imp 290 76
imp 291 76
all 292
imp 293 76
imp 268 294
imp 295 76
imp 286 296
imp 297 76
imp 298 86
imp 285 299
all 300
all 301
all 302
all 303
= 7 94
imp 305 76
all 306
imp 307 76
+ 62 1
= 309 94
imp 310 76
imp 308 311
imp 312 76
imp 313 285
all 314
all 315
all 316
all 317
= 5 94
imp 262 319
= 142 94
imp 321 76
all 322
imp 323 76
* 94 1
+ 325 17
= 326 109
imp 327 76
all 328
imp 329 76
imp 330 76
imp 324 331
imp 332 76
imp 268 333
imp 334 76
imp 320 335
imp 336 76
= 1 94
imp 262 338
+ 325 5
= 340 109
imp 341 76
all 342
imp 343 76
imp 344 76
imp 308 345
imp 346 76
imp 268 347
imp 348 76
imp 339 349
imp 350 76
imp 351 86
imp 337 352
all 353
all 354
all 355
all 356
imp 313 351
all 358
all 359
all 360
all 361
= 5 17
hyp
= 109 0
imp 365 262
= 190 206
imp 367 76
all 368
imp 369 76
v n6
= 7 371
imp 372 76
all 373
imp 374 76
* 206 94
+ 376 1
+ 109 376
= 377 378
imp 379 76
imp 375 380
imp 381 76
imp 382 76
all 383
imp 384 76
imp 370 385
imp 386 76
imp 366 387
imp 388 76
imp 365 263
* 206 17
+ 391 1
= 392 378
imp 393 76
imp 375 394
imp 395 76
imp 396 76
all 397
imp 398 76
imp 370 399
imp 400 76
imp 390 401
imp 402 76
= 206 0
imp 404 262
= 190 371
imp 406 76
all 407
imp 408 76
v n7
= 7 410
imp 411 76
all 412
imp 413 76
* 371 94
+ 415 1
* 371 109
+ 206 417
= 416 418
imp 419 76
imp 414 420
imp 421 76
imp 422 76
all 423
imp 424 76
imp 409 425
imp 426 76
imp 405 427
imp 428 76
imp 404 164
* 371 5
+ 431 1
= 432 418
imp 433 76
imp 414 434
imp 435 76
imp 436 76
all 437
imp 438 76
imp 409 439
imp 440 76
imp 430 441
imp 442 76
imp 443 250
imp 429 444
= 371 0
imp 446 263
= 190 410
imp 448 76
all 449
imp 450 76
v n8
= 7 452
imp 453 76
all 454
imp 455 76
* 410 17
+ 457 1
* 410 206
+ 371 459
= 458 460
imp 461 76
imp 456 462
imp 463 76
imp 464 76
all 465
imp 466 76
imp 451 467
imp 468 76
imp 447 469
imp 470 76
imp 446 164
* 410 5
+ 473 1
= 474 460
imp 475 76
imp 456 476
imp 477 76
imp 478 76
all 479
imp 480 76
imp 451 481
imp 482 76
imp 472 483
imp 484 76
imp 485 86
imp 471 486
all 487
* 452 371
+ 410 489
= 274 490
imp 491 76
imp 272 492
imp 493 76
imp 494 76
all 495
imp 496 76
imp 268 497
imp 498 76
imp 264 499
imp 500 76
= 287 490
imp 502 76
imp 272 503
imp 504 76
imp 505 76
all 506
imp 507 76
imp 268 508
imp 509 76
imp 286 510
imp 511 76
imp 512 86
imp 501 513
all 514
all 515
+ 94 128
spec 303 517 364
spec 516 109 518
spec 488 5 519
spec 445 17 520
mp 403 521 364
= 205 206
imp 523 76
all 524
imp 525 76
+ 128 94
= 527 517
imp 528 76
imp 526 529
imp 530 76
= 94 0
imp 404 532
+ 417 1
= 534 418
imp 535 76
imp 414 536
imp 537 76
imp 538 76
all 539
imp 540 76
imp 409 541
imp 542 76
imp 533 543
imp 544 76
imp 382 545
imp 436 471
all 547
= 309 460
imp 549 76
imp 308 550
imp 551 76
imp 552 501
all 553
all 554
spec 317 517 364
spec 555 109 556
spec 548 17 557
spec 546 94 558
mp 526 364 364
+ 376 109
= 561 1
* 17 109
+ 563 94
= 1 378
= 378 1
+ 94 563
+ 1 109
= 110 568
spec 15 94 364
spec 569 563 570
= 378 110
* 206 1
* 1 206
= 573 574
spec 59 109 364
spec 575 17 576
refl 517
law 578
subst 572 128 563 577 579
subst 566 567 564 571 580
subst 565 517 564 581 579
= 561 568
refl 527
law 584
subst 583 128 563 577 585
subst 562 564 517 582 586
mp 528 560 587
intro 588
mp 531 559 589
mp 389 522 590
mp 363 364 591
= 94 517
imp 365 593
+ 573 109
= 595 378
imp 596 76
all 597
imp 598 76
imp 599 76
imp 526 600
imp 601 76
imp 370 602
imp 603 76
imp 594 604
imp 605 76
= 1 517
imp 365 607
+ 573 5
= 609 378
imp 610 76
all 611
imp 612 76
imp 613 76
imp 242 614
imp 615 76
imp 370 616
imp 617 76
imp 608 618
imp 619 76
= 5 378
imp 404 621
= 142 371
imp 623 76
all 624
imp 625 76
* 371 1
+ 627 17
= 628 418
imp 629 76
all 630
imp 631 76
imp 632 76
imp 626 633
imp 634 76
imp 409 635
imp 636 76
imp 622 637
imp 638 76
imp 404 565
+ 627 5
= 641 418
imp 642 76
all 643
imp 644 76
imp 645 76
imp 375 646
imp 647 76
imp 409 648
imp 649 76
imp 640 650
imp 651 76
imp 652 86
imp 639 653
= 5 418
imp 446 655
= 142 410
imp 657 76
all 658
imp 659 76
* 410 1
+ 661 17
= 662 460
imp 663 76
all 664
imp 665 76
imp 666 76
imp 660 667
imp 668 76
imp 451 669
imp 670 76
imp 656 671
imp 672 76
= 1 418
imp 446 674
+ 661 5
= 676 460
imp 677 76
all 678
imp 679 76
imp 680 76
imp 414 681
imp 682 76
imp 451 683
imp 684 76
imp 675 685
imp 686 76
imp 687 86
imp 673 688
all 689
= 5 460
imp 262 691
= 326 490
imp 693 76
all 694
imp 695 76
imp 696 76
imp 324 697
imp 698 76
imp 268 699
imp 700 76
imp 692 701
imp 702 76
= 1 460
imp 262 704
= 340 490
imp 706 76
all 707
imp 708 76
imp 709 76
imp 308 710
imp 711 76
imp 268 712
imp 713 76
imp 705 714
imp 715 76
imp 716 86
imp 703 717
all 718
all 719
spec 356 517 364
spec 720 109 721
spec 690 1 722
spec 654 94 723
mp 620 724 364
imp 382 652
imp 436 687
all 727
imp 552 716
all 729
all 730
spec 361 517 364
spec 731 109 732
spec 728 17 733
spec 726 94 734
mp 531 735 589
mp 606 725 736
mp 338 592 737
intro 738
intro 739
intro 740
intro 741
gen 742
gen 743
gen 744
gen 745
gen 746
intro 747
= 0 17
= 0 1
imp 750 76
imp 194 751
spec 162 0 364
spec 752 17 753
= 190 6
imp 755 76
all 756
imp 757 76
= 190 141
imp 759 76
all 760
imp 761 76
imp 159 194
imp 762 763
= 190 17
imp 765 76
all 766
imp 767 76
imp 90 194
imp 768 769
all 770
spec 107 189 364
spec 771 166 772
spec 764 17 773
imp 84 758
spec 148 0 364
spec 775 1 776
spec 84 1 364
mp 84 777 778
mp 758 774 779
mp 308 364 364
intro 781
intro 782
mp 312 364 783
intro 784
dne 785
mp 308 780 786
mp 268 754 787
refl 17
law 789
subst 338 17 0 364 790
mp 749 788 791
intro 792
dne 793
intro 794
mp 339 364 795
mp 308 364 786
spec 342 5 364
mp 310 364 364
intro 799
intro 800
mp 312 364 801
intro 802
dne 803
mp 310 798 804
intro 805
mp 344 797 806
intro 807
intro 808
mp 348 796 809
intro 810
intro 811
gen 812
gen 813
gen 814
gen 815
mp 362 748 816
intro 817
imp 262 76
= 228 109
imp 820 76
all 821
imp 822 76
imp 823 328
imp 824 76
= 142 109
imp 826 76
all 827
imp 828 76
* 109 1
+ 830 17
= 831 206
imp 832 76
all 833
imp 834 76
imp 835 76
imp 829 836
imp 837 76
= 94 17
imp 232 833
imp 840 76
imp 839 76
imp 86 842
+ 243 94
= 844 206
imp 845 76
imp 526 846
imp 847 76
+ 207 1
= 849 371
imp 850 76
all 851
imp 852 76
+ 391 109
= 854 371
imp 855 76
imp 853 856
imp 857 76
* 206 5
+ 859 1
= 860 371
imp 861 76
imp 375 862
imp 863 76
= 109 1
imp 865 76
imp 37 866
imp 867 76
imp 864 868
imp 858 869
s 371
+ 871 1
= 872 410
imp 873 76
all 874
imp 875 76
+ 415 206
= 877 410
imp 878 76
imp 876 879
imp 880 76
= 432 410
imp 882 76
imp 414 883
imp 884 76
= 206 1
imp 886 76
imp 249 887
imp 888 76
imp 885 889
imp 881 890
all 891
= 228 452
imp 893 76
all 894
imp 895 76
* 410 109
+ 897 17
= 898 452
imp 899 76
imp 896 900
imp 901 76
= 474 452
imp 903 76
imp 456 904
imp 905 76
= 109 5
imp 907 251
imp 908 76
imp 906 909
imp 902 910
all 911
all 912
v n9
= 228 914
imp 915 76
all 916
imp 917 76
* 452 94
+ 919 17
= 920 914
imp 921 76
imp 918 922
imp 923 76
= 7 914
imp 925 76
all 926
imp 927 76
* 452 5
+ 929 1
= 930 914
imp 931 76
imp 928 932
imp 933 76
imp 934 253
imp 924 935
all 936
all 937
all 938
v n10
= 234 940
imp 941 76
imp 232 942
imp 943 76
= 244 940
imp 945 76
imp 242 946
imp 947 76
imp 948 253
imp 944 949
all 950
all 951
all 952
all 953
spec 260 206 364
spec 954 109 955
spec 939 5 956
spec 913 94 957
spec 892 1 958
spec 870 17 959
mp 848 960 364
mp 841 961 364
mp 839 364 364
intro 963
intro 964
mp 843 962 965
intro 966
dne 967
intro 968
mp 232 364 364
mp 832 970 364
intro 971
mp 841 969 972
mp 839 364 973
intro 974
gen 975
mp 834 364 976
intro 977
dne 978
intro 979
mp 835 364 364
intro 981
intro 982
mp 837 364 983
intro 984
dne 985
mp 835 980 986
intro 987
mp 829 364 364
intro 989
intro 990
mp 837 364 991
intro 992
dne 993
mp 829 988 994
intro 995
= 190 109
imp 997 76
all 998
imp 999 76
= 5 109
imp 532 1001
imp 1000 838
imp 1003 76
imp 1002 1004
mp 1003 364 364
intro 1006
intro 1007
mp 1005 364 1008
intro 1009
dne 1010
= 0 94
imp 1012 76
= 2 109
imp 1014 76
all 1015
imp 1016 76
imp 751 194
imp 84 1018
spec 183 0 364
spec 1019 94 1020
spec 84 94 364
mp 1017 1021 1022
refl 0
law 1024
subst 164 0 94 364 1025
mp 532 364 1026
intro 1027
mp 1013 1023 1028
mp 1000 1011 1029
mp 838 996 1030
intro 1031
mp 823 364 364
mp 327 1033 364
intro 1034
mp 825 1032 1035
mp 37 364 1036
intro 1037
gen 1038
mp 329 364 1039
intro 1040
dne 1041
intro 1042
mp 330 364 364
intro 1044
intro 1045
mp 332 364 1046
intro 1047
dne 1048
mp 330 1043 1049
intro 1050
mp 324 364 364
intro 1052
intro 1053
mp 332 364 1054
intro 1055
dne 1056
mp 324 1051 1057
intro 1058
mp 334 364 364
intro 1060
intro 1061
mp 336 364 1062
intro 1063
dne 1064
imp 749 76
= 2 94
imp 1067 76
all 1068
imp 1069 76
spec 1019 17 1020
spec 84 17 364
mp 1070 1071 1072
subst 164 0 17 364 1025
mp 262 364 1074
intro 1075
mp 1066 1073 1076
mp 268 1065 1077
mp 333 1059 1078
mp 86 364 1079
intro 1080
= 1 5
mp 339 364 364
intro 1083
intro 1084
mp 350 364 1085
intro 1086
dne 1087
mp 262 1088 364
refl 1
law 1090
subst 1082 1 94 1089 1091
mp 320 364 364
intro 1093
intro 1094
mp 336 364 1095
intro 1096
dne 1097
mp 262 1098 364
subst 250 94 1 1092 1099
mp 86 364 1100
intro 1101
mp 819 1081 1102
intro 1103
dne 1104
intro 1105
intro 1106
gen 1107
gen 1108
gen 1109
gen 1110
mp 357 818 1111
intro 1112
mp 264 364 795
spec 279 1 364
mp 313 1115 364
intro 1116
intro 1117
mp 282 1114 1118
intro 1119
intro 1120
gen 1121
gen 1122
gen 1123
gen 1124
mp 318 1113 1125
intro 1126
mp 282 364 364
intro 1128
intro 1129
mp 284 364 1130
intro 1131
dne 1132
mp 268 1133 1077
= 129 206
imp 1135 76
imp 242 1136
imp 1137 76
imp 1138 76
all 1139
imp 532 263
imp 1140 76
imp 1000 1142
imp 1143 76
imp 1141 1144
mp 1143 364 364
intro 1146
intro 1147
mp 1145 364 1148
intro 1149
dne 1150
mp 1000 1151 1029
imp 839 160
= 142 206
imp 1154 76
all 1155
imp 1156 76
+ 233 5
= 1158 206
imp 1159 76
imp 1157 1160
imp 1161 76
= 228 371
imp 1163 76
all 1164
imp 1165 76
* 206 109
+ 1167 17
= 1168 371
imp 1169 76
imp 1166 1170
imp 1171 76
= 377 371
imp 1173 76
imp 375 1174
imp 1175 76
= 109 94
imp 1177 251
imp 1178 76
imp 1176 1179
imp 1172 1180
= 205 410
imp 1182 76
all 1183
imp 1184 76
* 371 206
+ 1186 94
= 1187 410
imp 1188 76
imp 1185 1189
imp 1190 76
= 206 5
= 94 1
imp 1193 76
imp 1192 1194
imp 1195 76
imp 885 1196
imp 1191 1197
all 1198
* 410 371
+ 1200 17
= 1201 452
imp 1202 76
imp 896 1203
imp 1204 76
= 371 5
imp 1206 251
imp 1207 76
imp 906 1208
imp 1205 1209
all 1210
all 1211
spec 939 94 956
spec 1212 5 1213
spec 1199 17 1214
spec 1181 1 1215
mp 1162 1216 364
mp 1138 1217 364
mp 1153 1218 965
intro 1219
dne 1220
intro 1221
mp 1135 364 364
intro 1223
intro 1224
mp 1137 364 1225
intro 1226
dne 1227
mp 1135 1222 1228
intro 1229
mp 242 364 364
intro 1231
intro 1232
mp 1137 364 1233
intro 1234
dne 1235
mp 242 1230 1236
intro 1237
mp 1138 1238 364
mp 839 364 1239
intro 1240
gen 1241
mp 1140 1152 1242
intro 1243
dne 1244
intro 1245
mp 275 364 364
intro 1247
intro 1248
mp 277 364 1249
intro 1250
dne 1251
mp 275 1246 1252
intro 1253
mp 272 364 364
intro 1255
intro 1256
mp 277 364 1257
intro 1258
dne 1259
mp 272 1254 1260
intro 1261
mp 278 1262 364
mp 37 364 1263
intro 1264
gen 1265
mp 280 1134 1266
intro 1267
dne 1268
mp 86 364 1269
intro 1270
mp 286 364 364
intro 1272
intro 1273
mp 297 364 1274
intro 1275
dne 1276
mp 262 1277 364
subst 1082 1 0 1278 1091
mp 264 364 364
intro 1280
intro 1281
mp 284 364 1282
intro 1283
dne 1284
mp 262 1285 364
subst 250 0 1 1279 1286
mp 86 364 1287
intro 1288
mp 819 1271 1289
intro 1290
dne 1291
intro 1292
intro 1293
gen 1294
gen 1295
gen 1296
gen 1297
mp 304 1127 1298
intro 1299
= 206 166
imp 1301 76
all 1302
spec 195 109 364
= 190 227
imp 1305 76
all 1306
imp 1307 76
= 190 204
imp 1309 76
all 1310
imp 1311 76
= 205 5
imp 1313 76
all 1314
imp 1315 76
imp 1316 194
imp 1312 1317
spec 771 141 772
spec 1318 109 1319
spec 775 17 776
mp 1070 1321 1072
mp 1308 1320 1322
intro 970
intro 1324
mp 237 364 1325
intro 1326
dne 1327
mp 232 1323 1328
mp 370 1304 1329
= 109 17
imp 249 76
imp 1331 1332
imp 1333 76
= 205 6
imp 1335 76
all 1336
imp 1337 76
* 166 109
+ 1339 94
= 1340 371
imp 1341 76
imp 1338 1342
imp 1343 76
* 166 17
+ 1345 5
= 1346 371
imp 1347 76
imp 146 1348
imp 1349 76
= 95 206
imp 1351 76
all 1352
imp 1353 76
+ 206 1
= 1355 94
imp 1356 76
all 1357
imp 1358 76
+ 371 1
= 1360 5
imp 1361 76
all 1362
imp 1363 76
= 8 371
imp 1365 76
all 1366
imp 1367 76
imp 1368 886
imp 1364 1369
spec 187 109 364
spec 1370 17 1371
= 228 141
imp 1373 76
all 1374
imp 1375 76
* 6 94
+ 1377 17
= 1378 410
+ 51 109
= 1380 410
= 8 109
imp 1382 76
all 1383
imp 1384 76
imp 1381 1385
imp 1379 1386
imp 1376 1387
= 205 227
imp 1389 76
all 1390
imp 1391 76
* 141 5
+ 1393 94
= 1394 452
* 141 1
+ 1396 206
= 1397 452
imp 1398 177
imp 1395 1399
imp 1392 1400
all 1401
= 849 204
imp 1403 76
all 1404
imp 1405 76
* 227 5
+ 1407 109
= 1408 914
* 227 1
+ 1410 17
= 1411 914
imp 1412 177
imp 1409 1413
imp 1406 1414
all 1415
all 1416
= 213 940
= 216 940
imp 1419 177
imp 1418 1420
imp 211 1421
all 1422
all 1423
all 1424
v n11
= 213 1426
= 216 1426
imp 1428 177
imp 1427 1429
imp 211 1430
all 1431
all 1432
all 1433
all 1434
spec 225 371 364
spec 1435 1 1436
spec 1425 5 1437
spec 1417 94 1438
spec 1402 17 1439
spec 1388 109 1440
mp 146 1441 364
mp 1347 1442 364
mp 1341 1443 364
mp 1359 1372 1444
= 849 141
imp 1446 76
all 1447
imp 1448 76
* 6 206
+ 1450 109
= 1451 410
+ 51 17
= 1453 410
imp 1454 1368
imp 1452 1455
imp 1449 1456
= 872 227
imp 1458 76
all 1459
imp 1460 76
+ 1393 206
= 1462 452
+ 1396 94
= 1464 452
imp 1465 177
imp 1463 1466
imp 1461 1467
all 1468
s 410
+ 1470 1
= 1471 204
imp 1472 76
all 1473
imp 1474 76
+ 1407 371
= 1476 914
imp 1477 1413
imp 1475 1478
all 1479
all 1480
spec 1425 94 1437
spec 1481 5 1482
spec 1469 109 1483
spec 1457 17 1484
mp 1338 1485 364
mp 1341 1486 364
mp 1347 1487 364
mp 1354 1445 1488
mp 1331 364 1489
+ 1339 5
= 1340 1491
= 568 42
imp 1493 1331
+ 1 206
= 1495 13
imp 1496 1192
all 1497
spec 46 94 364
spec 1498 5 1499
spec 1494 1339 1500
= 1451 1
= 410 1
= 1378 1453
= 1 206
refl 109
law 1506
subst 1505 109 17 1489 1507
refl 1346
law 1509
subst 1504 17 109 1508 1510
= 1 1378
subst 1512 1346 371 364 1510
subst 1503 1346 1491 1511 1513
subst 1502 371 1491 1514 364
mp 1492 1501 1515
mp 249 1490 1516
intro 1517
intro 1518
mp 1347 364 364
intro 1520
intro 1521
mp 1349 364 1522
intro 1523
dne 1524
mp 1347 1519 1525
intro 1526
mp 146 364 364
intro 1528
intro 1529
mp 1349 364 1530
intro 1531
dne 1532
mp 146 1527 1533
intro 1534
= 228 5
imp 1536 76
all 1537
imp 1538 76
* 1 94
+ 1540 17
= 1541 410
imp 1542 76
imp 1539 1543
imp 1544 76
subst 1545 206 166 364 364
mp 1350 1535 1546
intro 1547
mp 1341 364 364
intro 1549
intro 1550
mp 1343 364 1551
intro 1552
dne 1553
mp 1341 1548 1554
intro 1555
mp 1338 364 364
intro 1557
intro 1558
mp 1343 364 1559
intro 1560
dne 1561
mp 1338 1556 1562
intro 1563
= 849 5
imp 1565 76
all 1566
imp 1567 76
+ 574 109
= 1569 410
imp 1570 76
imp 1568 1571
imp 1572 76
subst 1573 206 166 364 364
mp 1344 1564 1574
mp 1334 364 1575
intro 1576
gen 1577
mp 1303 1330 1578
intro 1579
dne 1580
intro 1581
intro 1582
gen 1583
gen 1584
gen 1585
gen 1586
gen 1587
gen 1588
mp 261 1300 1589
intro 1590
* 207 17
+ 1592 109
s 1593
+ 1594 1
= 1595 1593
imp 1596 76
all 1597
imp 1598 76
spec 154 213 364
* 207 5
+ 1601 94
+ 1602 1
= 1603 1593
imp 1604 76
all 1605
imp 1606 76
= 1595 1602
imp 1608 76
all 1609
imp 1610 76
* 871 94
+ 1612 206
s 1613
+ 1614 1
* 871 17
+ 1616 109
= 1615 1617
imp 1618 76
all 1619
imp 1620 76
+ 1617 1
= 1622 5
imp 1623 76
all 1624
imp 1625 76
= 1615 5
imp 1627 76
all 1628
imp 1629 76
imp 1626 1630
imp 1621 1631
* 1470 109
+ 1633 371
s 1634
+ 1635 1
= 1636 17
imp 1637 76
all 1638
imp 1639 76
= 1636 5
imp 1641 76
all 1642
imp 1643 76
imp 90 1644
imp 1640 1645
all 1646
s 213
spec 107 1648 364
spec 1647 216 1649
spec 1632 213 1650
+ 1592 207
+ 1652 1
= 1653 1602
imp 1654 76
all 1655
imp 1656 76
= 1595 1652
imp 1658 76
all 1659
imp 1660 76
+ 1612 871
= 1615 1662
imp 1663 76
all 1664
imp 1665 76
+ 1662 1
= 1667 5
imp 1668 76
all 1669
imp 1670 76
imp 1671 1630
imp 1666 1672
+ 212 204
spec 1647 1674 1649
spec 1673 216 1675
+ 1592 204
+ 1677 1
= 1678 1652
imp 1679 76
all 1680
imp 1681 76
= 1595 1677
imp 1683 76
all 1684
imp 1685 76
+ 1612 207
= 1615 1687
imp 1688 76
all 1689
imp 1690 76
+ 1687 1
= 1692 5
imp 1693 76
all 1694
imp 1695 76
imp 1696 1630
imp 1691 1697
+ 212 227
spec 1647 1699 1649
spec 1698 1674 1700
= 1648 1699
= 1594 1
imp 1703 1630
spec 92 1648 364
spec 1704 1699 1705
= 1 1677
addS 212 94
law 1708
refl 1699
law 1710
subst 1707 1699 1648 1709 1711
mp 1702 1706 1712
mp 1686 1701 1713
+ 1592 1
= 1715 1592
imp 1716 76
all 1717
imp 1718 76
+ 1612 1
= 1720 1612
imp 1721 76
all 1722
imp 1723 76
+ 1612 5
= 1692 1725
imp 1726 76
all 1727
imp 1728 76
imp 1568 1729
imp 1724 1730
+ 1633 1
= 1732 1633
imp 1733 76
all 1734
imp 1735 76
+ 1633 17
+ 1737 1
+ 1633 5
= 1738 1739
imp 1740 76
all 1741
imp 1742 76
imp 90 1743
imp 1736 1744
all 1745
s 452
* 1747 206
+ 1748 1
= 1749 94
imp 1750 76
all 1751
imp 1752 76
+ 1748 17
+ 1754 1
= 1755 117
imp 1756 76
all 1757
imp 1758 76
imp 90 1759
imp 1753 1760
all 1761
all 1762
spec 126 212 364
spec 1763 212 1764
spec 1746 227 1765
spec 1731 204 1766
spec 79 212 364
mp 1719 1767 1768
mp 211 1769 364
mp 1682 1714 1770
mp 1661 1676 1771
+ 1601 1
= 1773 1602
imp 1774 76
all 1775
imp 1776 76
= 1653 1601
imp 1778 76
all 1779
imp 1780 76
= 1667 1616
imp 1782 76
all 1783
imp 1784 76
+ 1616 1
= 1786 5
imp 1787 76
all 1788
imp 1789 76
imp 1790 1671
imp 1785 1791
+ 1633 1470
+ 1793 1
= 1794 17
imp 1795 76
all 1796
imp 1797 76
= 1794 5
imp 1799 76
all 1800
imp 1801 76
imp 90 1802
imp 1798 1803
all 1804
spec 107 1674 364
spec 1805 215 1806
spec 1792 216 1807
* 207 141
+ 1809 1
= 1810 1601
imp 1811 76
all 1812
imp 1813 76
= 1653 1809
imp 1815 76
all 1816
imp 1817 76
* 871 227
= 1667 1819
imp 1820 76
all 1821
imp 1822 76
+ 1819 1
= 1824 5
imp 1825 76
all 1826
imp 1827 76
imp 1828 1671
imp 1823 1829
* 204 6
spec 1805 1831 1806
spec 1830 215 1832
= 1674 1831
= 1652 1
imp 1835 1671
spec 92 1674 364
spec 1836 1831 1837
= 1 1809
mulS 204 5
law 1840
refl 1831
law 1842
subst 1839 1831 1674 1841 1843
mp 1834 1838 1844
mp 1818 1833 1845
= 849 207
imp 1847 76
all 1848
imp 1849 76
= 872 871
imp 1851 76
all 1852
imp 1853 76
* 871 5
= 1824 1855
imp 1856 76
all 1857
imp 1858 76
imp 1539 1859
imp 1854 1860
= 1471 1470
imp 1862 76
all 1863
imp 1864 76
* 1470 17
+ 1866 1
* 1470 5
= 1867 1868
imp 1869 76
all 1870
imp 1871 76
imp 90 1872
imp 1865 1873
all 1874
+ 1747 1
= 1876 94
imp 1877 76
all 1878
imp 1879 76
* 1747 17
+ 1881 1
= 1882 130
imp 1883 76
all 1884
imp 1885 76
imp 90 1886
imp 1880 1887
all 1888
all 1889
spec 139 204 364
spec 1890 204 1891
spec 1875 6 1892
spec 1861 1 1893
spec 79 204 364
mp 1850 1894 1895
mp 159 1896 364
mp 1814 1846 1897
mp 1781 1808 1898
= 216 216
spec 1775 17 364
refl 216
law 1902
mp 1900 1901 1903
intro 1904
mp 1777 1899 1905
mp 1657 1772 1906
mp 1611 1651 1907
= 216 213
= 1602 1
imp 1910 1626
spec 92 216 364
spec 1911 213 1912
= 1 1593
refl 213
law 1915
subst 1914 213 206 364 1916
subst 1910 206 213 1917 364
mp 1909 1913 1918
mp 1607 1908 1919
mp 1599 1600 1920
intro 1921
imp 177 76
spec 202 1 364
spec 201 5 1924
mp 1923 1925 364
mp 159 1922 1926
intro 1927
dne 1928
intro 1929
intro 1930
intro 1931
gen 1932
gen 1933
gen 1934
gen 1935
gen 1936
gen 1937
mp 226 1591 1938
intro 1939
imp 1082 76
spec 183 1 364
spec 182 5 1942
imp 103 76
= 8 94
imp 1945 76
all 1946
imp 1947 76
imp 1944 1948
spec 179 5 364
spec 1949 1 1950
mp 173 1951 364
mp 177 1943 1952
imp 250 103
spec 92 5 364
spec 1954 1 1955
subst 1082 1 5 364 1091
mp 86 1956 1957
mp 90 364 1958
intro 1959
mp 1941 1953 1960
intro 1961
gen 1962
gen 1963
mp 203 1940 1964
intro 1965
spec 171 1 364
spec 752 1 753
mp 194 1968 364
subst 1082 1 0 364 1091
mp 750 1969 1970
intro 1971
mp 165 1967 1972
intro 1973
gen 1974
mp 196 1966 1975
intro 1976
= 142 17
imp 1978 76
all 1979
imp 1980 76
spec 154 5 364
= 228 17
imp 1983 76
all 1984
imp 1985 76
imp 90 1539
imp 1986 1987
= 205 17
imp 1989 76
all 1990
imp 1991 76
imp 90 1316
imp 1992 1993
all 1994
spec 107 6 364
spec 1995 1 1996
spec 1988 5 1997
imp 251 1539
imp 103 1999
spec 183 5 364
spec 2000 1 2001
mp 90 2002 364
mp 160 2003 364
mp 159 1998 2004
mp 177 2005 364
mp 1981 1982 2006
intro 2007
dne 2008
intro 2009
intro 2010
gen 2011
gen 2012
mp 188 1977 2013
intro 2014
mp 165 1967 364
= 205 94
imp 2017 76
all 2018
imp 2019 76
spec 2018 1 364
+ 204 5
= 2022 1
= 1 115
refl 117
law 2025
subst 2024 117 17 364 2026
subst 338 17 117 2027 790
= 2022 110
= 1 17
refl 5
law 2031
subst 2030 5 166 364 2032
+ 1 94
+ 189 2034
+ 94 166
+ 109 6
= 1 2037
= 2037 1
+ 94 190
+ 189 5
+ 109 2041
= 2042 1
+ 189 95
+ 109 5
+ 189 2045
= 2046 190
spec 569 1 570
refl 2044
law 2049
subst 2047 95 2034 2048 2050
+ 109 190
+ 189 110
= 2052 2053
+ 206 8
+ 5 1355
= 2055 2056
all 2057
spec 34 94 364
spec 2058 189 2059
spec 2054 1 2060
subst 2043 2044 2035 2051 2061
= 2037 110
= 6 1
+ 1 189
spec 15 1 364
spec 14 189 2066
+ 5 189
= 1 2068
= 2068 1
+ 1 0
s 2071
+ 5 0
s 2073
= 2074 166
add0 1
law 2076
refl 2072
law 2078
subst 2075 2071 1 2077 2079
addS 1 0
law 2081
subst 2070 2072 166 2080 2082
refl 2065
law 2084
subst 2069 2065 166 2083 2085
subst 2064 2065 190 2067 2086
refl 2036
law 2088
subst 2063 166 190 2087 2089
subst 2039 2040 2035 2062 2090
subst 2038 2036 2035 2091 2089
+ 189 94
+ 2093 1
+ 189 109
+ 2095 5
= 2096 1
+ 2095 1
= 2098 2053
+ 2041 1
+ 189 8
= 2100 2101
all 2102
spec 23 189 364
spec 2103 94 2104
spec 2099 1 2105
subst 2097 2044 2035 2051 2106
= 2022 13
= 204 1
+ 94 189
spec 569 189 570
+ 109 189
= 1 2112
= 2112 1
+ 94 0
s 2115
+ 109 0
s 2117
= 2118 166
add0 94
law 2120
refl 2116
law 2122
subst 2119 2115 94 2121 2123
addS 94 0
law 2125
subst 2114 2116 227 2124 2126
refl 2110
law 2128
subst 2113 2110 227 2127 2129
subst 2109 2110 2093 2111 2130
refl 228
law 2132
subst 2108 227 2093 2131 2133
subst 2023 2094 2035 2107 2134
subst 2023 2035 2036 2092 2135
subst 2029 166 5 2033 2136
subst 2023 117 17 2028 2137
mp 1983 2021 2138
intro 2139
mp 2020 364 2140
intro 2141
gen 2142
mp 169 2016 2143
intro 2144
dne 2145
mp 1986 364 2146
intro 2147
= 94 95
= 1 2115
+ 17 0
add0 17
law 2152
refl 2151
law 2154
subst 2150 2151 17 2153 2155
subst 2149 0 1 1970 2156
subst 1193 25 5 364 2157
mp 37 364 2158
intro 2159
dne 2160
mp 1986 364 2161
intro 2162
mp 165 2148 2163
intro 2164
dne 2165
mp 1986 364 2166
intro 2167
gen 2168
mp 89 364 2169
intro 2170
dne 2171
intro 2172
intro 2173
gen 2174
gen 2175
mp 184 2015 2176
intro 2177
imp 159 76
= 8 141
imp 2180 76
all 2181
imp 2182 76
imp 2179 2183
all 2184
imp 179 2185
all 2186
imp 84 76
= 8 0
imp 2189 76
all 2190
imp 2191 76
imp 2188 2192
all 2193
ind 179
mp 84 364 778
intro 2196
dne 2197
intro 2198
gen 2199
mp 2194 2195 2200
= 25 227
imp 2202 76
all 2203
imp 2204 76
= 8 204
imp 2206 76
all 2207
imp 2208 76
spec 148 1 364
spec 147 17 2210
= 110 5
imp 2212 76
all 2213
imp 2214 76
imp 2215 76
imp 2216 1385
spec 2217 1 364
imp 2215 1338
spec 148 17 364
spec 2219 1 2220
mp 103 2221 364
subst 1316 166 5 2033 2222
mp 1986 364 2223
intro 2224
mp 1944 2218 2225
mp 1948 2211 2226
subst 2209 166 5 2033 2227
mp 2205 364 2228
intro 2229
gen 2230
mp 169 2016 2231
intro 2232
dne 2233
mp 2183 364 2234
intro 2235
= 8 227
imp 2237 76
all 2238
imp 2239 76
spec 84 6 364
subst 2240 0 1 1970 2241
mp 2183 364 2242
intro 2243
mp 165 2236 2244
intro 2245
dne 2246
intro 2247
gen 2248
intro 2249
gen 2250
mp 2187 2201 2251
mp 180 2178 2252
intro 2253
= 166 0
imp 2255 76
= 6 166
imp 2257 76
all 2258
imp 2259 76
imp 2256 2260
imp 171 2261
all 2262
= 0 0
imp 2264 76
= 0 166
imp 2266 76
all 2267
imp 2268 76
imp 2265 2269
ind 171
mp 2264 364 1025
intro 2272
dne 2273
intro 2274
mp 2270 2271 2275
= 166 166
spec 2258 1 364
refl 166
law 2279
mp 2277 2278 2280
intro 2281
intro 2282
intro 2283
gen 2284
mp 2263 2276 2285
mp 172 2254 2286
intro 2287
mp 159 1998 364
spec 92 1 364
spec 91 5 2290
subst 2030 5 1 364 2032
mp 1082 2291 2292
mp 177 2289 2293
mp 1981 1982 2294
intro 2295
intro 2296
gen 2297
gen 2298
mp 163 2288 2299
intro 2300
nz 1
law 2302
+ 5 166
= 2304 2073
+ 1 6
= 2306 2071
= 6 0
imp 2307 2308
+ 1 141
= 2310 13
= 141 5
imp 2311 2312
all 2313
spec 46 166 364
spec 2314 0 2315
spec 2309 5 2316
+ 17 6
= 2318 1
+ 141 5
= 2320 1
= 1 2151
add0 5
law 2323
refl 2073
law 2325
subst 2322 2073 5 2324 2326
subst 2321 5 2073 2327 364
+ 189 13
= 1 2320
+ 189 17
+ 2331 5
= 2332 1
+ 189 18
= 2334 190
= 25 42
spec 15 5 364
spec 2336 1 2337
refl 2101
law 2339
subst 2335 8 13 2338 2340
+ 2331 1
+ 189 25
= 2342 2343
spec 2103 5 2104
spec 2344 1 2345
subst 2333 2101 2329 2341 2346
= 2320 13
= 141 1
spec 2336 189 2337
+ 17 189
= 1 2351
= 2351 1
s 2151
= 2354 166
refl 2074
law 2356
subst 2355 2073 5 2324 2357
addS 5 0
law 2359
subst 2353 2074 6 2358 2360
refl 2068
law 2362
subst 2352 2068 6 2361 2363
subst 2349 2068 2041 2350 2364
refl 7
law 2366
subst 2348 6 2041 2365 2367
subst 2321 2100 2329 2347 2368
subst 2330 7 2329 2369 2367
+ 5 190
+ 17 2041
= 2372 1
+ 17 190
= 2374 2343
+ 94 8
+ 5 95
= 2376 2377
all 2378
spec 34 5 364
spec 2379 189 2380
spec 2375 1 2381
subst 2373 2101 2329 2341 2382
= 2318 25
refl 2304
law 2385
subst 2384 166 190 2087 2386
subst 2319 2371 2329 2383 2387
subst 2319 2329 7 2370 2388
subst 2319 7 2073 2328 2389
mp 2305 2317 2390
mp 2255 2303 2391
mp 76 364 2392
intro 2393
gen 2394
mp 152 364 2395
intro 2396
dne 2397
intro 2398
gen 2399
mp 155 2301 2400
intro 2401
spec 1374 1 364
+ 227 5
= 2404 166
= 1 117
refl 25
law 2407
subst 2406 25 5 364 2408
subst 2030 5 25 2409 2032
= 2404 1
+ 189 42
s 25
s 117
= 1 2414
= 2414 1
+ 42 189
+ 5 94
+ 2418 189
= 2419 1
+ 1 2331
= 2371 2101
spec 34 1 364
spec 33 189 2423
spec 2422 17 2424
+ 1 2351
+ 5 2110
= 2427 8
= 95 2034
spec 15 17 364
spec 2429 189 2430
refl 2426
law 2432
subst 2428 2351 2331 2431 2433
+ 2418 1
= 2435 2377
spec 23 1 364
spec 22 17 2437
spec 2436 189 2438
subst 2420 2426 2421 2434 2439
subst 2420 2421 2412 2425 2440
s 42
= 1 2419
+ 42 0
s 2444
+ 2418 0
s 2446
= 2447 166
add0 42
law 2449
refl 2445
law 2451
subst 2448 2444 42 2450 2452
addS 42 0
law 2454
subst 2420 2445 2442 2453 2455
refl 2417
law 2457
subst 2443 2417 2442 2456 2458
= 2414 166
spec 2429 1 2430
refl 2413
law 2462
subst 2460 25 42 2461 2463
subst 2416 2442 2417 2459 2464
subst 2416 2417 2412 2441 2465
subst 2415 2413 2412 2466 2463
+ 2093 5
= 2468 1
+ 189 117
= 2470 190
refl 2343
law 2472
subst 2471 25 42 2461 2473
= 2094 2044
spec 2103 17 2104
spec 2475 1 2476
subst 2469 2343 2412 2474 2477
= 2404 13
= 227 1
= 1 2110
= 2110 1
= 2116 166
refl 2354
law 2484
subst 2483 2151 17 2153 2485
addS 17 0
law 2487
subst 2482 2354 141 2486 2488
refl 2351
law 2490
subst 2481 2351 141 2489 2491
subst 2480 2351 2331 2431 2492
refl 142
law 2494
subst 2479 141 2331 2493 2495
subst 2411 2342 2412 2478 2496
subst 2411 2412 2413 2467 2497
subst 2405 25 5 2410 2498
mp 143 2403 2499
intro 2500
mp 1376 364 2501
intro 2502
gen 2503
mp 89 364 2504
intro 2505
dne 2506
intro 2507
gen 2508
gen 2509
mp 149 2402 2510
intro 2511
= 377 128
imp 2513 76
all 2514
imp 2515 76
= 534 376
imp 2517 76
all 2518
imp 2519 76
* 5 94
+ 2521 830
+ 376 2522
= 2523 128
spec 2518 2522 364
+ 563 57
+ 417 2526
= 2527 1540
+ 206 5
+ 371 17
= 1 2530
refl 2529
law 2532
subst 2531 2529 109 364 2533
subst 1505 109 2529 2534 1507
* 2530 5
+ 563 2536
+ 417 2537
* 2530 1
= 2538 2539
= 1 2045
refl 95
law 2542
subst 2541 95 17 364 2543
subst 338 17 95 2544 790
= 2538 1
* 94 206
+ 2521 2547
+ 574 2548
+ 57 2549
* 2529 95
* 2530 2045
= 1 2552
= 2552 1
+ 5 206
* 2555 2034
+ 17 371
+ 5 109
* 2557 2558
= 2559 1
+ 57 2521
+ 574 2547
+ 2561 2562
* 5 17
+ 2564 563
* 5 371
* 109 371
+ 2566 2567
+ 2565 2568
= 2569 1
+ 2521 2562
+ 57 2571
+ 563 2568
+ 2564 2573
+ 2564 1
= 2574 2575
+ 2566 1
+ 563 2577
+ 563 1
+ 2566 2579
= 2578 2580
+ 2547 8
+ 2547 1
+ 5 2583
= 2582 2584
all 2585
spec 34 2521 364
spec 2586 574 2587
spec 2581 2547 2588
refl 2572
law 2590
subst 2576 2571 2549 2589 2591
+ 2565 1
+ 2564 2579
= 2593 2594
* 17 94
+ 2596 5
+ 2597 1
+ 2596 8
= 2598 2599
all 2600
spec 23 57 364
spec 2601 2521 2602
spec 2595 2562 2603
subst 2570 2572 2550 2592 2604
* 5 2034
* 206 2034
+ 2606 2607
* 17 2558
* 371 2558
+ 2609 2610
= 2611 1
+ 2561 2607
+ 2565 2610
= 2614 2593
= 2610 1
+ 573 376
+ 431 417
= 2618 1
+ 574 376
+ 2566 417
= 2621 2577
* 1 371
= 627 2623
spec 59 206 364
spec 2624 94 2625
refl 2620
law 2627
subst 2622 376 2547 2626 2628
+ 1 417
= 2618 2630
spec 2624 1 2625
refl 2617
law 2633
subst 2631 573 574 2632 2634
subst 2619 2620 2562 2629 2635
* 371 8
+ 431 627
= 2637 2638
* 410 8
+ 473 661
= 2640 2641
all 2642
spec 67 206 364
spec 2643 1 2644
spec 2639 94 2645
subst 2616 2617 2562 2636 2646
refl 2613
law 2648
subst 2615 2607 2562 2647 2649
+ 1 2610
= 2611 2651
= 2609 1
+ 52 2521
+ 62 563
+ 1 563
= 2655 2656
* 1 17
= 63 2658
spec 59 5 364
spec 2659 1 2660
refl 2654
law 2662
subst 2657 52 57 2661 2663
* 94 8
+ 130 325
= 2665 2666
all 2667
spec 67 5 364
spec 2668 1 2669
spec 65 94 2670
subst 2653 2654 2561 2664 2671
refl 2608
law 2673
subst 2652 2606 2561 2672 2674
subst 2612 2613 2563 2650 2675
* 2557 1
+ 63 627
= 2677 2678
* 117 1
+ 325 52
= 2680 2681
all 2682
spec 73 5 364
spec 2683 206 2684
spec 2679 2034 2685
subst 2560 2608 2563 2676 2686
subst 2560 2563 2550 2605 2687
* 2555 95
* 2557 2045
= 2690 2677
refl 2689
law 2692
subst 2691 95 2034 2048 2693
* 1 2045
= 2552 2695
+ 1 371
= 1360 2697
spec 15 206 364
spec 2698 5 2699
refl 2551
law 2701
subst 2696 2529 2555 2700 2702
subst 2554 2689 2556 2694 2703
subst 2554 2556 2550 2688 2704
subst 2553 2551 2550 2705 2702
+ 574 2521
+ 57 2707
+ 2547 2708
+ 2566 563
+ 2564 2710
+ 2567 2711
= 2712 1
+ 2547 2707
+ 57 2714
+ 2567 2710
+ 2564 2716
= 2717 2575
= 2716 1
+ 2547 2521
+ 574 2720
+ 2567 563
+ 2566 2722
= 2723 2577
+ 2567 1
+ 1 2567
= 2725 2726
spec 15 2547 364
spec 2727 2521 2728
refl 2721
law 2730
subst 2724 2720 2548 2729 2731
+ 2567 2577
+ 2566 2725
= 2733 2734
* 206 410
+ 2736 8
+ 2736 1
+ 5 2738
= 2737 2739
all 2740
spec 34 2547 364
spec 2741 574 2742
spec 2735 2521 2743
subst 2719 2721 2549 2732 2744
refl 2715
law 2746
subst 2718 2714 2549 2745 2747
+ 2567 2575
+ 2564 2725
= 2749 2750
spec 2741 57 2742
spec 2751 2707 2752
subst 2713 2715 2550 2748 2753
* 2529 1
+ 2521 2755
+ 2547 2756
+ 2567 2537
= 2758 2725
= 2537 1
+ 57 574
+ 2521 2761
+ 2564 2566
+ 563 2763
= 2764 1
+ 2521 574
+ 57 2766
+ 563 2566
+ 2564 2768
= 2769 2575
= 2579 2656
spec 15 2521 364
spec 2771 574 2772
refl 2767
law 2774
subst 2770 2766 2707 2773 2775
+ 563 2575
= 2777 2594
spec 2586 57 2587
spec 2778 574 2779
subst 2765 2767 2708 2776 2780
= 2537 2579
= 2536 1
* 2555 1
* 2557 5
= 2785 1
+ 52 573
+ 62 431
= 2788 1
+ 57 573
+ 2564 431
= 2791 2575
refl 2790
law 2793
subst 2792 573 574 2632 2794
+ 1 431
= 2788 2796
refl 2787
law 2798
subst 2797 52 57 2661 2799
subst 2789 2790 2761 2795 2800
spec 2679 1 2685
subst 2786 2787 2761 2801 2802
= 2536 57
refl 2755
law 2805
subst 2804 2529 2555 2700 2806
subst 2783 2784 2761 2803 2807
refl 2756
law 2809
subst 2782 2755 2761 2808 2810
subst 2760 2762 2708 2781 2811
refl 2757
law 2813
subst 2759 2756 2708 2812 2814
+ 1 2537
= 2538 2816
+ 376 2756
refl 2818
law 2819
subst 2817 376 2547 2626 2820
subst 2546 2757 2709 2815 2821
subst 2546 2709 2550 2754 2822
subst 2546 2550 2551 2706 2823
subst 2540 95 17 2545 2824
subst 2528 2529 109 2535 2825
mp 2524 2525 2826
intro 2827
mp 2520 364 2828
intro 2829
gen 2830
mp 98 364 2831
intro 2832
dne 2833
mp 2516 364 2834
intro 2835
gen 2836
mp 113 364 2837
intro 2838
dne 2839
intro 2840
intro 2841
gen 2842
gen 2843
gen 2844
gen 2845
mp 140 2512 2846
intro 2847
+ 206 94
+ 2849 1
= 2850 115
imp 2851 76
all 2852
imp 2853 76
+ 371 109
+ 2855 1
= 2856 2849
imp 2857 76
all 2858
imp 2859 76
+ 2849 8
= 2861 115
spec 2858 8 364
+ 2855 18
= 2864 2034
+ 2530 1
= 2864 2866
= 2864 1
+ 94 206
+ 5 2869
+ 1 2870
+ 2529 95
+ 2530 2045
= 1 2873
= 2873 1
+ 2555 2034
+ 2557 2558
= 2877 1
+ 1 2869
+ 5 2879
spec 2379 1 2380
spec 32 2869 2881
+ 206 2034
+ 5 2883
+ 371 2558
+ 17 2885
= 2886 25
= 2885 1
+ 1 2849
+ 5 2855
= 2890 8
spec 2698 94 2699
refl 2889
law 2893
subst 2891 2849 2869 2892 2894
+ 371 8
+ 5 1360
= 2896 2897
+ 410 8
+ 410 1
+ 5 2900
= 2899 2901
all 2902
spec 34 206 364
spec 2903 1 2904
spec 2898 94 2905
subst 2888 2889 2879 2895 2906
refl 2884
law 2908
subst 2887 2883 2879 2907 2909
+ 2557 1
+ 17 1360
= 2911 2912
+ 117 1
= 2914 2376
all 2915
spec 23 5 364
spec 2916 206 2917
spec 2913 2034 2918
subst 2878 2884 2880 2910 2919
subst 2878 2880 2871 2882 2920
+ 2555 95
+ 2557 2045
= 2923 2911
refl 2922
law 2925
subst 2924 95 2034 2048 2926
+ 1 2045
= 2873 2928
refl 2872
law 2930
subst 2929 2529 2555 2700 2931
subst 2875 2922 2876 2927 2932
subst 2875 2876 2871 2921 2933
subst 2874 2872 2871 2934 2931
+ 2869 13
+ 109 371
+ 5 17
+ 2937 2938
= 2939 1
+ 1 2555
+ 94 2941
+ 5 2557
+ 109 2943
= 2944 1
+ 94 2555
+ 1 2946
+ 109 2557
+ 5 2948
= 2949 8
+ 109 25
+ 17 110
= 2951 2952
spec 2058 5 2059
spec 2953 206 2954
refl 2947
law 2956
subst 2950 2946 2870 2955 2957
+ 109 8
+ 5 110
= 2959 2960
spec 2058 1 2059
spec 2961 2555 2962
subst 2945 2947 2871 2958 2963
+ 206 13
+ 94 2965
+ 371 2938
+ 109 2967
= 2968 110
= 2967 1
+ 1 2529
+ 5 2530
= 2972 8
refl 2971
law 2974
subst 2973 2529 2555 2700 2975
spec 2898 5 2905
subst 2970 2971 2941 2976 2977
refl 2966
law 2979
subst 2969 2965 2941 2978 2980
+ 2937 1
+ 109 1360
= 2982 2983
+ 2529 1
= 2985 2055
all 2986
spec 23 94 364
spec 2987 206 2988
spec 2984 13 2989
subst 2940 2966 2942 2981 2990
subst 2940 2942 2871 2964 2991
+ 2869 8
+ 2937 18
= 2994 2982
refl 2993
law 2996
subst 2995 8 13 2338 2997
+ 1 18
= 2864 2999
refl 2861
law 3001
subst 3000 2849 2869 2892 3002
subst 2868 2993 2936 2998 3003
subst 2868 2936 2871 2992 3004
subst 2868 2871 2872 2935 3005
subst 2867 95 17 2545 3006
subst 2865 2529 109 2535 3007
mp 2862 2863 3008
intro 3009
mp 2860 364 3010
intro 3011
gen 3012
mp 98 364 3013
intro 3014
dne 3015
mp 2854 364 3016
intro 3017
gen 3018
mp 113 364 3019
intro 3020
dne 3021
intro 3022
intro 3023
gen 3024
gen 3025
gen 3026
gen 3027
mp 127 2848 3028
intro 3029
= 110 17
imp 3031 76
all 3032
imp 3033 76
= 2959 17
spec 1357 8 364
+ 206 18
= 3037 1
= 3037 13
= 1 109
+ 206 17
= 1 3041
refl 2045
law 3043
subst 3042 2045 94 364 3044
refl 94
law 3046
subst 3040 94 2045 3045 3047
+ 1 2558
+ 2045 1
+ 3041 5
= 1 3051
= 3051 1
+ 2558 1
+ 17 206
+ 3055 5
= 3056 1
+ 5 568
spec 32 109 2881
+ 17 2529
= 3060 25
= 1355 1495
spec 15 109 364
spec 3062 1 3063
refl 2960
law 3065
subst 3061 110 568 3064 3066
+ 3055 1
+ 17 1355
= 3068 3069
spec 2916 109 2917
spec 3070 1 3071
subst 3057 2960 3058 3067 3072
subst 3057 3058 3049 3059 3073
= 3051 13
spec 3062 5 3063
refl 3050
law 3077
subst 3075 2045 2558 3076 3078
subst 3053 3054 3049 3074 3079
subst 3052 3050 3049 3080 3078
+ 109 13
+ 206 2938
= 3083 1
+ 5 3041
= 3085 8
refl 2928
law 3087
subst 3086 2045 2558 3076 3088
all 2898
spec 34 109 364
spec 3090 1 3091
spec 2057 5 3092
subst 3084 2928 3049 3089 3093
= 3037 1355
refl 2959
law 3096
subst 3095 8 13 2338 3097
subst 3038 3082 3049 3094 3098
subst 3038 3049 3050 3081 3099
subst 3039 2045 94 3048 3100
subst 3038 95 17 2545 3101
mp 3035 3036 3102
intro 3103
mp 1359 364 3104
intro 3105
gen 3106
mp 98 364 3107
intro 3108
dne 3109
mp 3034 364 3110
intro 3111
gen 3112
mp 98 364 3113
intro 3114
dne 3115
intro 3116
intro 3117
gen 3118
gen 3119
gen 3120
mp 108 3030 3121
intro 3122
= 2073 1
spec 88 0 364
= 2151 1
subst 3126 5 1 364 2324
mp 3124 3125 3127
intro 3128
intro 3129
gen 3130
gen 3131
mp 93 3123 3132
intro 3133
spec 82 1 364
spec 3 1 364
mp 3 3135 3136
intro 3137
gen 3138
mp 85 3134 3139
intro 3140
= 2071 1
spec 77 0 364
mp 3142 3143 2077
intro 3144
gen 3145
mp 80 3141 3146
intro 3147
+ 94 17
* 3149 5
= 3150 1
* 1 18
* 5 3149
= 3153 1
+ 2658 57
+ 2521 2564
= 3156 1
+ 63 57
+ 130 2564
= 3159 287
spec 59 1 364
spec 58 5 3161
refl 3158
law 3163
subst 3160 57 52 3162 3164
+ 1 2564
= 3156 3166
spec 58 17 3161
refl 3155
law 3169
subst 3167 2658 63 3168 3170
subst 3157 3158 70 3165 3171
* 5 95
+ 2521 52
= 3173 3174
spec 67 1 364
spec 66 17 3176
spec 3175 5 3177
subst 3154 3155 70 3172 3178
* 3149 1
* 1 3149
= 3180 3181
spec 59 18 364
spec 3182 1 3183
subst 3151 3152 70 3179 3184
gen 3185
gen 3186
gen 3187
mp 74 3148 3188
intro 3189
* 17 2304
* 17 166
+ 62 3192
= 3191 3193
imp 65 3194
all 3195
* 5 2071
* 5 0
+ 52 3198
= 3197 3199
ind 65
* 17 2073
= 3202 1
= 62 1
+ 52 0
+ 62 0
= 3206 309
* 17 0
= 1 3208
mul0 5
law 3210
refl 3198
law 3212
subst 3209 3198 0 3211 3213
refl 3205
law 3215
subst 3207 0 3198 3214 3216
= 1 3206
add0 52
law 3219
subst 3218 3205 52 3220 3216
subst 3204 3205 3199 3217 3221
= 3202 63
refl 3197
law 3224
subst 3223 2071 1 2077 3225
subst 3203 52 3199 3222 3226
mp 3200 3201 3227
* 94 2318
= 3229 1
* 17 9
s 18
* 94 3232
= 3233 1
+ 61 17
* 94 18
+ 3236 94
= 3237 1
+ 64 17
+ 273 130
+ 3240 94
= 3241 1
+ 63 17
+ 62 3243
+ 130 94
+ 273 3245
= 3246 274
* 94 6
= 1 3248
mulS 17 1
law 3250
refl 3192
law 3252
subst 3249 3192 3243 3251 3253
refl 3244
law 3255
subst 3247 3243 3192 3254 3256
+ 3240 1
+ 273 287
= 3258 3259
+ 1158 1
+ 233 8
= 3261 3262
all 3263
spec 23 62 364
spec 3264 63 3265
spec 3260 17 3266
subst 3242 3244 3193 3257 3267
= 3237 2034
refl 3235
law 3270
subst 3269 61 64 364 3271
subst 3238 3239 3193 3268 3272
mulS 17 8
law 3274
subst 3234 3235 3193 3273 3275
= 3229 325
addS 5 1
law 3278
refl 3191
law 3280
subst 3277 2304 9 3279 3281
subst 3230 3231 3193 3276 3282
intro 3283
gen 3284
mp 3196 3228 3285
gen 3286
gen 3287
mp 68 3190 3288
intro 3289
* 5 166
* 166 5
= 3291 3292
imp 58 3293
all 3294
* 1 0
= 3296 48
ind 58
= 3198 1
* 0 5
= 1 3300
spec 49 1 364
refl 48
law 3303
subst 3301 48 0 3302 3304
mul0 1
law 3306
subst 3299 0 48 3305 3307
mp 3297 3298 3308
* 17 6
= 3310 1
+ 52 5
+ 62 17
= 3313 1
+ 57 5
* 6 17
= 1 3316
spec 55 1 364
spec 54 5 3318
refl 3292
law 3320
subst 3317 3292 3315 3319 3321
= 3313 42
refl 3312
law 3324
subst 3323 52 57 364 3325
subst 3314 3315 3292 3322 3326
mulS 5 1
law 3328
subst 3311 3312 3292 3327 3329
intro 3330
gen 3331
mp 3295 3309 3332
gen 3333
mp 60 3290 3334
intro 3335
* 6 166
+ 3291 166
= 3337 3338
imp 54 3339
all 3340
* 166 0
+ 3296 0
= 3342 3343
ind 54
* 6 0
= 3346 1
+ 3198 0
= 1 3348
add0 3296
law 3350
refl 3343
law 3352
subst 3349 3343 3296 3351 3353
= 1 3198
refl 3296
law 3356
subst 3355 3296 0 3307 3357
subst 750 3296 3343 3354 3358
mul0 166
law 3360
subst 3347 0 3343 3359 3361
mp 3344 3345 3362
* 141 6
= 3364 1
+ 51 6
+ 1393 141
= 3367 1
+ 53 6
+ 62 5
+ 3370 141
= 3371 1
+ 53 5
s 3373
+ 3370 17
s 3375
= 3376 1
+ 3312 1
s 3378
+ 3313 5
s 3380
= 3381 1
+ 3312 166
+ 3313 6
= 3384 2306
= 1 3310
refl 3291
law 3387
subst 3386 3291 3312 3329 3388
refl 3383
law 3390
subst 3385 3312 3291 3389 3391
= 1 3384
addS 3312 1
law 3394
subst 3393 3383 3379 3395 3391
subst 3382 3383 3338 3392 3396
= 3376 166
+ 3370 1
+ 309 5
= 3399 3400
+ 273 5
+ 3402 1
+ 274 5
= 3403 3404
all 3405
spec 29 52 364
spec 3406 1 3407
spec 3401 5 3408
refl 3374
law 3410
subst 3398 3373 3378 3409 3411
subst 3377 3379 3338 3397 3412
addS 53 5
law 3414
subst 3372 3374 3338 3413 3415
= 3367 2310
refl 3366
law 3418
subst 3417 51 53 364 3419
subst 3368 3369 3338 3416 3420
mulS 6 1
law 3422
subst 3365 3366 3338 3421 3423
intro 3424
gen 3425
mp 3341 3363 3426
gen 3427
mp 56 3336 3428
intro 3429
* 0 166
= 3431 0
imp 49 3432
all 3433
* 0 0
= 3435 0
ind 49
mul0 0
law 3438
mp 3436 3437 3439
* 0 6
= 3441 1
+ 48 0
+ 3300 0
= 3444 1
add0 48
law 3446
subst 3445 48 0 364 3447
mulS 0 1
law 3449
subst 3442 3443 0 3448 3450
intro 3451
gen 3452
mp 3434 3440 3453
mp 50 3430 3454
intro 3455
= 95 25
imp 3457 839
= 110 8
imp 3459 907
all 3460
spec 40 17 364
spec 3461 5 3462
spec 3458 1 3463
= 117 1
= 2418 1
spec 14 5 2066
subst 3466 13 8 3467 364
subst 3465 42 8 3468 2461
mp 36 3464 3469
intro 3470
gen 3471
gen 3472
gen 3473
mp 47 3456 3474
intro 3475
+ 17 166
= 3477 2304
imp 3478 37
imp 38 3479
all 3480
= 2073 2071
imp 3482 86
ind 38
subst 3126 2071 1 2077 364
subst 250 2073 1 3485 2327
intro 3486
mp 3483 3484 3487
= 2413 9
inj 25 8
law 3490
+ 94 6
= 3492 1
subst 3493 2304 9 3279 364
= 1 3492
addS 17 1
law 3496
refl 3477
law 3498
subst 3495 3477 2413 3497 3499
subst 2416 3477 9 3494 3500
mp 3489 3491 3501
mp 36 364 3502
intro 3503
intro 3504
gen 3505
mp 3481 3488 3506
gen 3507
gen 3508
mp 41 3476 3509
intro 3510
+ 94 18
= 3512 1
+ 3149 5
= 3514 1
+ 2938 1
+ 17 94
+ 3517 1
+ 17 95
= 3518 3519
spec 2916 17 2917
spec 3520 1 3521
= 3514 13
spec 2429 5 2430
refl 19
law 3525
subst 3523 18 2938 3524 3526
subst 3515 3516 31 3522 3527
= 1 3514
+ 3149 1
+ 94 25
= 3530 3531
= 3050 2959
all 3533
spec 23 17 364
spec 3534 5 3535
spec 3532 1 3536
subst 3529 19 20 3537 3526
subst 3513 19 31 3528 3538
gen 3539
gen 3540
gen 3541
mp 35 3511 3542
intro 3543
+ 17 13
+ 117 17
= 1 3546
spec 3534 1 3535
spec 2915 5 3548
refl 26
law 3550
subst 3547 26 3545 3549 3551
= 3512 95
refl 20
law 3554
subst 3553 8 13 2338 3555
subst 3513 3545 26 3552 3556
subst 3515 20 26 3557 3537
gen 3558
gen 3559
gen 3560
mp 30 3544 3561
intro 3562
+ 18 166
+ 17 2304
= 3564 3565
imp 21 3566
all 3567
+ 8 0
+ 5 2071
= 3569 3570
ind 21
+ 18 0
= 3573 1
= 18 25
= 1 2073
refl 2071
law 3577
subst 3576 2071 1 2077 3578
refl 8
law 3580
subst 3575 1 2071 3579 3581
add0 8
law 3583
subst 3574 8 3570 3582 3584
mp 3571 3572 3585
+ 3149 6
= 3587 1
s 19
s 3514
= 3590 1
s 20
s 3512
= 3593 1
+ 17 9
+ 94 3232
= 3596 95
= 1 2318
subst 3598 2304 9 3279 2386
refl 3595
law 3600
subst 3597 9 2304 3599 3601
= 1 3596
addS 17 8
law 3604
subst 3603 3595 3592 3605 3601
subst 3594 3595 3565 3602 3606
= 3590 166
refl 3589
law 3609
subst 3608 19 20 364 3610
subst 3591 3592 3565 3607 3611
addS 18 1
law 3613
subst 3588 3589 3565 3612 3614
intro 3615
gen 3616
mp 3568 3586 3617
gen 3618
gen 3619
mp 24 3563 3620
intro 3621
+ 166 5
= 2304 3623
imp 14 3624
all 3625
= 2071 2
ind 14
+ 0 5
= 1 3629
refl 2
law 3631
subst 3630 2 1 3136 3632
subst 3124 1 2 3633 2077
mp 3627 3628 3634
= 3232 1
s 13
+ 6 17
= 1 3638
spec 11 1 364
spec 10 5 3640
refl 3623
law 3642
subst 3639 3623 3637 3641 3643
= 3232 166
refl 9
law 3646
subst 3645 8 13 364 3647
subst 3636 3637 3623 3644 3648
subst 2319 9 3623 3649 3279
intro 3650
gen 3651
mp 3626 3635 3652
gen 3653
mp 16 3622 3654
intro 3655
+ 6 166
s 2304
= 3657 3658
imp 10 3659
all 3660
+ 166 0
= 3662 2072
ind 10
+ 6 0
= 3665 1
subst 2257 1 2071 3579 2280
add0 166
law 3668
subst 3666 166 2072 3667 3669
mp 3663 3664 3670
+ 141 6
= 3672 1
s 7
s 2320
= 3675 1
s 9
s 3232
= 3678 166
refl 3677
law 3680
subst 3679 9 2304 3599 3681
= 3675 166
refl 3674
law 3684
subst 3683 7 9 364 3685
subst 3676 3677 3658 3682 3686
addS 6 1
law 3688
subst 3673 3674 3658 3687 3689
intro 3690
gen 3691
mp 3661 3671 3692
gen 3693
mp 12 3656 3694
intro 3695
+ 0 166
= 3697 166
imp 3 3698
all 3699
+ 0 0
= 3701 0
ind 3
add0 0
law 3704
mp 3702 3703 3705
+ 0 6
= 3707 1
s 2
s 3629
= 3710 166
refl 3709
law 3712
subst 3711 2 1 364 3713
addS 0 1
law 3715
subst 3708 3709 166 3714 3716
intro 3717
gen 3718
mp 3700 3706 3719
mp 4 3696 3720"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((((n0 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n3) + n5) = (n1 + (n0 * n2))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = (n1 + (n0 * n2)))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n4) = (n1 + (n0 * n2))) → False)) → False) → False)) → False)) → False)) → False) → (((n3 = n2) → ((n4 = n1) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((((n0 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n3) + n5) = (n1 + (n0 * n2))))))) → ((((n0 = 0) → (n4 = (n1 + (n0 * n2)))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n4) = (n1 + (n0 * n2))))))) → ((n3 = n2) ∧ (n4 = n1)))))))))) :=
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
