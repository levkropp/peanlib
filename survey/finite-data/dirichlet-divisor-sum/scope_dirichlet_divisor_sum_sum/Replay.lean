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
= 6 82
imp 83 10
* 6 2
= 85 14
imp 86 10
all 87
imp 88 10
s 82
+ 90 2
= 91 6
imp 92 10
all 93
imp 94 10
+ 6 2
= 96 14
imp 97 10
all 98
imp 99 10
imp 100 10
imp 95 101
imp 102 10
imp 89 103
imp 84 104
all 105
all 106
s 90
+ 108 2
* 90 6
s 110
= 109 111
imp 112 10
all 113
imp 114 10
* 2 111
+ 116 90
= 14 117
imp 118 10
all 119
imp 120 10
imp 121 10
imp 115 122
imp 123 10
= 25 82
imp 125 10
all 126
imp 127 10
* 6 26
s 129
+ 130 2
s 24
* 132 0
s 133
= 131 134
imp 135 10
all 136
imp 137 10
* 2 134
+ 139 129
= 4 140
imp 141 10
all 142
imp 143 10
imp 144 10
imp 138 145
imp 146 10
imp 64 147
imp 128 148
all 149
all 150
= 3 111
imp 152 10
all 153
imp 154 10
+ 116 0
= 14 156
imp 157 10
all 158
imp 159 10
imp 160 10
imp 155 161
imp 162 10
imp 163 10
imp 151 164
imp 165 10
imp 166 10
imp 124 167
imp 168 10
imp 169 10
all 170
imp 171 10
imp 172 10
all 173
imp 174 10
= 2 90
imp 175 176
all 177
all 178
= 91 0
imp 180 10
all 181
imp 182 10
= 14 82
imp 184 83
= 32 4
imp 186 10
all 187
imp 188 10
* 0 14
+ 190 2
= 191 4
imp 192 10
imp 189 193
imp 194 10
imp 195 10
all 196
imp 197 10
imp 183 198
imp 199 10
imp 185 200
imp 201 10
* 0 6
+ 203 2
= 204 4
imp 205 10
all 206
imp 207 10
imp 100 208
imp 208 100
imp 210 10
imp 209 211
imp 212 10
imp 202 213
imp 183 214
all 215
all 216
all 217
all 218
* 0 2
= 220 14
imp 221 10
all 222
imp 223 10
= 2 82
imp 184 225
= 204 14
imp 227 10
imp 189 228
imp 229 10
imp 230 10
all 231
imp 232 10
imp 183 233
imp 234 10
imp 226 235
imp 236 10
* 14 2
= 238 6
imp 237 239
imp 224 240
all 241
all 242
all 243
imp 244 10
imp 219 245
imp 246 10
imp 247 10
imp 179 248
imp 249 10
imp 250 10
imp 107 251
imp 252 10
imp 253 10
imp 81 254
imp 255 10"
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
= 48 5
imp 717 89
all 718
imp 719 89
imp 720 191
all 721
= 70 5
imp 723 89
all 724
imp 725 89
imp 192 108
imp 726 727
all 728
all 729
= 5 0
imp 731 89
imp 204 89
imp 229 733
imp 734 89
imp 268 735
imp 732 736
all 737
all 738
s 51
+ 740 1
* 51 5
s 742
= 741 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 51
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 169 0
imp 757 89
all 758
imp 759 89
* 5 512
s 761
+ 762 1
s 168
* 764 112
s 765
= 763 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 761
= 127 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
imp 325 779
imp 760 780
all 781
all 782
= 665 743
imp 784 89
all 785
imp 786 89
+ 748 112
= 17 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 787 793
imp 794 89
imp 795 89
imp 783 796
imp 797 89
imp 798 89
imp 756 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
= 1 51
imp 807 808
all 809
all 810
+ 69 1
= 812 112
imp 813 89
imp 423 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 229 822
all 823
all 824
= 17 0
= 1 112
imp 826 827
+ 238 5
= 829 127
imp 830 89
all 831
imp 832 89
imp 833 89
imp 423 834
imp 835 89
imp 493 836
imp 837 89
imp 828 838
imp 839 89
imp 816 840
all 841
all 842
all 843
all 844
= 1 17
imp 731 846
+ 70 5
= 848 112
imp 849 89
all 850
imp 851 89
imp 852 89
imp 379 853
imp 854 89
imp 225 855
imp 856 89
imp 847 857
imp 858 89
imp 859 89
all 860
imp 861 89
all 862
all 863
= 665 364
imp 865 89
all 866
imp 867 89
* 127 112
+ 869 17
= 870 364
imp 871 89
imp 868 872
imp 873 89
= 7 364
imp 875 89
all 876
imp 877 89
* 127 5
+ 879 1
= 880 364
imp 881 89
imp 878 882
imp 883 89
= 112 5
= 17 1
imp 886 89
imp 885 887
imp 888 89
imp 884 889
imp 874 890
all 891
all 892
all 893
all 894
all 895
all 896
imp 826 731
= 7 127
imp 899 89
all 900
imp 901 89
+ 348 1
= 903 127
imp 904 89
imp 902 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 493 910
imp 911 89
imp 898 912
imp 913 89
imp 840 816
imp 914 915
imp 493 916
all 917
all 918
all 919
all 920
imp 840 813
imp 914 922
all 923
all 924
all 925
all 926
imp 731 191
imp 225 819
imp 929 89
imp 928 930
imp 931 89
all 814
imp 933 89
imp 932 934
all 935
all 936
all 937
= 562 112
imp 939 89
all 940
imp 941 89
s 133
+ 943 1
= 944 135
imp 945 89
all 946
imp 947 89
imp 108 948
imp 942 949
all 950
all 951
all 952
all 953
* 17 6
= 665 955
imp 956 89
all 957
imp 958 89
imp 932 959
imp 225 960
all 961
all 962
all 963
+ 148 1
= 965 127
imp 966 89
all 967
imp 968 89
imp 204 969
imp 969 204
imp 971 89
imp 970 972
imp 973 89
imp 914 974
imp 493 975
all 976
all 977
all 978
all 979
imp 826 191
imp 902 967
imp 982 89
imp 983 89
all 984
imp 985 89
imp 493 986
imp 987 89
imp 981 988
imp 989 89
imp 990 104
imp 914 991
all 992
all 993
all 994
all 995
imp 816 914
all 997
all 998
all 999
all 1000
= 965 17
imp 1002 89
imp 902 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 493 1008
imp 1009 89
imp 981 1010
imp 1011 89
imp 1012 723
imp 242 1013
all 1014
all 1015
all 1016
imp 1017 89
imp 980 1018
imp 1019 89
imp 1020 89
imp 811 1021
imp 1022 89
imp 1023 89
imp 739 1024
imp 1025 89
hyp
mp 716 1027 1027
mp 739 1027 1027
mp 811 1027 1027
mp 980 1027 1027
mp 1017 1031 1027
intro 1032
mp 1020 1030 1033
intro 1034
mp 1023 1029 1035
intro 1036
mp 1026 1028 1037
intro 1038
intro 1039
= 148 17
= 112 0
imp 1042 89
= 146 1
* 127 1
= 146 1045
imp 1042 191
= 880 112
imp 1048 89
imp 878 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 359 1054
imp 1055 89
imp 1047 1056
imp 1057 89
imp 1042 731
= 147 112
imp 1060 89
imp 878 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 359 1066
imp 1067 89
imp 1059 1068
imp 1069 89
= 127 0
imp 1071 826
= 216 364
imp 1073 89
all 1074
imp 1075 89
= 7 512
imp 1077 89
all 1078
imp 1079 89
* 364 112
+ 1081 1
= 1082 127
imp 1083 89
imp 1080 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1076 1089
imp 1090 89
imp 1072 1091
imp 1092 89
imp 1071 191
* 364 5
+ 1095 1
= 1096 127
imp 1097 89
imp 1080 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1076 1103
imp 1104 89
imp 1094 1105
imp 1106 89
imp 1107 886
imp 1093 1108
= 364 0
imp 1110 731
= 216 512
imp 1112 89
all 1113
imp 1114 89
= 7 519
imp 1116 89
all 1117
imp 1118 89
* 512 17
+ 1120 1
= 1121 364
imp 1122 89
imp 1119 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1115 1128
imp 1129 89
imp 1111 1130
imp 1131 89
imp 1110 191
* 512 5
+ 1134 1
= 1135 364
imp 1136 89
imp 1119 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1115 1142
imp 1143 89
imp 1133 1144
imp 1145 89
imp 1146 104
imp 1132 1147
all 1148
= 903 512
imp 1150 89
imp 902 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 493 1156
imp 1157 89
imp 898 1158
imp 1159 89
= 965 512
imp 1161 89
imp 902 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 493 1167
imp 1168 89
imp 981 1169
imp 1170 89
imp 1171 104
imp 1160 1172
all 1173
all 1174
spec 995 17 1027
spec 1175 112 1176
spec 1149 5 1177
spec 1109 1 1178
mp 1070 1179 1027
+ 238 0
= 1181 17
imp 1182 89
imp 359 1183
imp 1184 89
imp 1071 731
* 364 17
+ 1187 1
= 1188 127
imp 1189 89
imp 1080 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1076 1195
imp 1196 89
imp 1186 1197
imp 1198 89
imp 1051 1199
imp 1100 1132
all 1201
= 812 364
imp 1203 89
imp 423 1204
imp 1205 89
imp 1206 1160
all 1207
all 1208
spec 1000 17 1027
spec 1209 112 1210
spec 1202 1 1211
spec 1200 0 1212
= 0 112
imp 1214 89
= 2 127
imp 1216 89
all 1217
imp 1218 89
= 0 1
imp 1220 89
imp 1221 229
imp 97 1222
spec 210 0 1027
spec 1223 112 1224
spec 97 112 1027
mp 1219 1225 1226
refl 0
law 1228
subst 191 0 112 1027 1229
mp 1042 1027 1230
intro 1231
mp 1215 1227 1232
mp 359 1027 1233
+ 879 0
= 1235 1
* 1 112
= 1 879
* 1 127
= 1045 1239
spec 66 112 1027
spec 1240 1 1241
refl 238
law 1243
subst 1238 238 1237 1242 1244
+ 1237 0
add0 1237
law 1247
+ 1 0
= 1235 1249
refl 1181
law 1251
subst 1250 238 1237 1242 1252
subst 1236 1246 1237 1248 1253
subst 1236 1237 238 1245 1254
subst 1236 238 17 1027 1255
mp 1182 1234 1256
intro 1257
mp 1185 1213 1258
mp 1058 1180 1259
refl 148
law 1261
subst 1046 5 1 1260 1262
subst 1044 238 17 1027 1263
mp 1041 1027 1264
intro 1265
* 0 5
* 0 17
= 1268 1
= 1267 1
= 1267 64
= 1 127
refl 112
law 1273
subst 1272 112 0 1027 1274
refl 48
law 1276
subst 1271 0 112 1275 1277
subst 1270 238 17 1027 1278
= 1 1267
spec 49 1 1027
subst 1280 48 0 1281 1277
spec 49 5 1027
subst 1269 0 48 1282 1283
subst 1269 48 17 1279 1284
* 1 17
= 146 1286
subst 1287 112 0 1027 1262
subst 1044 1267 17 1285 1288
mp 1041 1027 1289
intro 1290
mp 1043 1266 1291
intro 1292
dne 1293
mp 1041 1027 1294
intro 1295
gen 1296
mp 241 1027 1297
intro 1298
dne 1299
intro 1300
intro 1301
gen 1302
gen 1303
gen 1304
mp 1017 1040 1305
intro 1306
= 0 17
imp 229 1221
spec 189 0 1027
spec 1309 17 1310
= 216 168
imp 1312 89
all 1313
imp 1314 89
imp 186 229
imp 1315 1316
imp 108 229
imp 225 1318
all 1319
spec 125 51 1027
spec 1320 193 1321
spec 1317 17 1322
imp 97 220
spec 175 0 1027
spec 1324 1 1325
spec 97 1 1027
mp 97 1326 1327
mp 220 1323 1328
mp 423 1027 1027
intro 1330
intro 1331
mp 815 1027 1332
intro 1333
dne 1334
mp 423 1329 1335
mp 493 1311 1336
refl 17
law 1338
subst 827 17 0 1027 1339
mp 1308 1337 1340
intro 1341
dne 1342
intro 1343
mp 898 1027 1344
spec 908 1 1027
mp 816 1346 1027
intro 1347
intro 1348
mp 911 1345 1349
intro 1350
intro 1351
gen 1352
gen 1353
gen 1354
gen 1355
mp 1001 1307 1356
intro 1357
imp 826 89
mp 911 1027 1027
intro 1360
intro 1361
mp 913 1027 1362
intro 1363
dne 1364
imp 1308 89
= 2 112
imp 1367 89
all 1368
imp 1369 89
spec 1223 17 1224
spec 97 17 1027
mp 1370 1371 1372
subst 191 0 17 1027 1229
mp 826 1027 1374
intro 1375
mp 1366 1373 1376
mp 493 1365 1377
= 147 364
imp 1379 89
imp 878 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 359 1385
imp 1386 89
imp 1059 1387
mp 1386 1027 1027
intro 1389
intro 1390
mp 1388 1027 1391
intro 1392
dne 1393
mp 359 1394 1233
= 112 17
imp 1396 187
+ 869 5
= 1398 364
imp 1399 89
imp 511 1400
imp 1401 89
= 665 512
imp 1403 89
all 1404
imp 1405 89
* 364 127
+ 1407 17
= 1408 512
imp 1409 89
imp 1406 1410
imp 1411 89
= 1082 512
imp 1413 89
imp 1080 1414
imp 1415 89
= 127 112
imp 1417 887
imp 1418 89
imp 1416 1419
imp 1412 1420
= 562 519
imp 1422 89
all 1423
imp 1424 89
* 512 364
+ 1426 112
= 1427 519
imp 1428 89
imp 1425 1429
imp 1430 89
= 1135 519
imp 1432 89
imp 1119 1433
imp 1434 89
= 364 5
= 112 1
imp 1437 89
imp 1436 1438
imp 1439 89
imp 1435 1440
imp 1431 1441
all 1442
= 665 690
imp 1444 89
all 1445
imp 1446 89
* 519 512
+ 1448 17
= 1449 690
imp 1450 89
imp 1447 1451
imp 1452 89
= 7 690
imp 1454 89
all 1455
imp 1456 89
* 519 5
+ 1458 1
= 1459 690
imp 1460 89
imp 1457 1461
imp 1462 89
= 512 5
imp 1464 887
imp 1465 89
imp 1463 1466
imp 1453 1467
all 1468
all 1469
v n9
= 665 1471
imp 1472 89
all 1473
imp 1474 89
* 690 112
+ 1476 17
= 1477 1471
imp 1478 89
imp 1475 1479
imp 1480 89
= 7 1471
imp 1482 89
all 1483
imp 1484 89
* 690 5
+ 1486 1
= 1487 1471
imp 1488 89
imp 1485 1489
imp 1490 89
imp 1491 889
imp 1481 1492
all 1493
all 1494
all 1495
v n10
= 870 1497
imp 1498 89
imp 868 1499
imp 1500 89
= 880 1497
imp 1502 89
imp 878 1503
imp 1504 89
imp 1505 889
imp 1501 1506
all 1507
all 1508
all 1509
all 1510
spec 896 364 1027
spec 1511 127 1512
spec 1496 112 1513
spec 1470 5 1514
spec 1443 17 1515
spec 1421 1 1516
mp 1402 1517 1027
mp 1382 1518 1027
mp 1396 1027 1027
intro 1520
intro 1521
mp 1397 1519 1522
intro 1523
dne 1524
intro 1525
mp 1379 1027 1027
intro 1527
intro 1528
mp 1381 1027 1529
intro 1530
dne 1531
mp 1379 1526 1532
intro 1533
mp 878 1027 1027
intro 1535
intro 1536
mp 1381 1027 1537
intro 1538
dne 1539
mp 878 1534 1540
intro 1541
mp 1382 1542 1027
mp 1396 1027 1543
intro 1544
gen 1545
mp 1384 1395 1546
intro 1547
dne 1548
intro 1549
mp 904 1027 1027
intro 1551
intro 1552
mp 906 1027 1553
intro 1554
dne 1555
mp 904 1550 1556
intro 1557
mp 902 1027 1027
intro 1559
intro 1560
mp 906 1027 1561
intro 1562
dne 1563
mp 902 1558 1564
intro 1565
mp 907 1566 1027
mp 37 1027 1567
intro 1568
gen 1569
mp 909 1378 1570
intro 1571
dne 1572
mp 104 1027 1573
intro 1574
= 1 5
mp 981 1027 1027
intro 1577
intro 1578
mp 989 1027 1579
intro 1580
dne 1581
mp 826 1582 1027
refl 1
law 1584
subst 1576 1 0 1583 1585
mp 898 1027 1027
intro 1587
intro 1588
mp 913 1027 1589
intro 1590
dne 1591
mp 826 1592 1027
subst 886 0 1 1586 1593
mp 104 1027 1594
intro 1595
mp 1359 1575 1596
intro 1597
dne 1598
intro 1599
intro 1600
gen 1601
gen 1602
gen 1603
gen 1604
mp 996 1358 1605
intro 1606
all 905
imp 1608 89
= 965 348
imp 1610 89
all 1611
imp 1612 89
= 147 869
imp 1614 89
all 1615
imp 1616 89
+ 869 1
= 1618 5
imp 1619 89
all 1620
imp 1621 89
= 147 5
imp 1623 89
all 1624
imp 1625 89
imp 1622 1626
imp 1617 1627
= 1082 17
imp 1629 89
all 1630
imp 1631 89
= 1082 5
imp 1633 89
all 1634
imp 1635 89
imp 108 1636
imp 1632 1637
all 1638
spec 125 70 1027
spec 1639 69 1640
spec 1628 112 1641
= 113 112
imp 1643 89
all 1644
imp 1645 89
= 128 127
imp 1647 89
all 1648
imp 1649 89
= 147 879
imp 1651 89
all 1652
imp 1653 89
imp 108 1654
imp 1650 1655
+ 364 1
= 1657 364
imp 1658 89
all 1659
imp 1660 89
= 1188 1095
imp 1662 89
all 1663
imp 1664 89
imp 108 1665
imp 1661 1666
all 1667
+ 512 1
= 1669 112
imp 1670 89
all 1671
imp 1672 89
= 1121 148
imp 1674 89
all 1675
imp 1676 89
imp 108 1677
imp 1673 1678
all 1679
all 1680
spec 157 17 1027
spec 1681 17 1682
spec 1668 1 1683
spec 1656 5 1684
spec 92 17 1027
mp 1646 1685 1686
mp 204 1687 1027
mp 1613 1642 1688
imp 884 89
all 1690
imp 1691 89
imp 359 1692
imp 1693 89
imp 1047 1694
imp 1695 89
all 882
imp 1697 89
imp 1696 1698
= 812 512
imp 1700 89
imp 423 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 225 1706
imp 1707 89
imp 928 1708
imp 1709 89
all 1701
imp 1711 89
imp 1710 1712
all 1713
spec 937 112 1027
spec 1714 17 1715
spec 1699 5 1716
mp 914 1717 1027
mp 1609 1689 1718
intro 1719
mp 970 1027 1720
= 562 127
imp 1722 89
all 1723
imp 1724 89
spec 181 112 1027
= 562 148
imp 1727 89
all 1728
imp 1729 89
+ 563 1
= 1731 146
imp 1732 89
all 1733
imp 1734 89
= 1731 5
imp 1736 89
all 1737
imp 1738 89
imp 1626 1739
imp 1735 1740
s 512
+ 1742 1
= 1743 17
imp 1744 89
all 1745
imp 1746 89
= 1743 5
imp 1748 89
all 1749
imp 1750 89
imp 108 1751
imp 1747 1752
all 1753
spec 125 283 1027
spec 1754 70 1755
spec 1741 112 1756
* 112 168
+ 1758 1
= 1759 148
imp 1760 89
all 1761
imp 1762 89
= 562 1758
imp 1764 89
all 1765
imp 1766 89
* 127 283
= 1731 1768
imp 1769 89
all 1770
imp 1771 89
+ 1768 1
= 1773 5
imp 1774 89
all 1775
imp 1776 89
imp 1777 1739
imp 1772 1778
spec 1754 955 1755
spec 1779 70 1780
* 127 6
= 1731 1782
imp 1783 89
all 1784
imp 1785 89
imp 1696 1786
imp 359 1787
= 1743 955
imp 1789 89
all 1790
imp 1791 89
imp 1710 1792
imp 225 1793
all 1794
spec 963 112 1027
spec 1795 17 1796
spec 1788 5 1797
mp 493 1798 1027
mp 914 1799 1027
mp 1767 1781 1800
= 665 5
imp 1802 89
all 1803
imp 1804 89
= 1773 879
imp 1806 89
all 1807
imp 1808 89
imp 1805 1809
imp 1650 1810
spec 1668 6 1683
spec 1811 1 1812
mp 1646 1813 1686
spec 559 1 1027
spec 558 5 1815
mp 733 1816 1027
mp 186 1814 1817
mp 1763 1801 1818
mp 1730 1757 1819
mp 969 1820 1027
mp 1725 1726 1821
intro 1822
dne 1823
intro 1824
mp 971 1721 1825
intro 1826
intro 1827
intro 1828
gen 1829
gen 1830
gen 1831
gen 1832
mp 980 1607 1833
intro 1834
mp 929 1027 1027
intro 1836
intro 1837
mp 931 1027 1838
intro 1839
dne 1840
mp 225 1841 1027
+ 5 348
s 1843
+ 1844 1
= 1845 1758
imp 1846 89
all 1847
imp 1848 89
= 562 1844
imp 1850 89
all 1851
imp 1852 89
+ 17 869
s 1854
= 1731 1855
imp 1856 89
all 1857
imp 1858 89
+ 1855 1
= 1860 5
imp 1861 89
all 1862
imp 1863 89
imp 1864 1739
imp 1859 1865
+ 1 69
s 1867
spec 1754 1868 1755
spec 1866 955 1869
= 283 1868
= 561 1
imp 1872 1739
spec 110 283 1027
spec 1873 1868 1874
= 561 193
= 127 1
= 445 1
* 5 17
+ 1 1879
= 1 1843
= 1843 8
= 238 1237
spec 66 17 1027
spec 1883 5 1884
refl 1867
law 1886
subst 1882 69 1879 1885 1887
subst 1881 1867 1880 1888 1887
+ 1879 1
* 17 112
+ 1891 1
+ 1 1891
= 1892 1893
spec 15 1879 1027
spec 1894 1 1895
= 445 13
refl 812
law 1898
subst 1897 69 1879 1885 1899
subst 1878 1890 1880 1896 1900
subst 1878 1880 1867 1889 1901
= 1 445
subst 1903 812 112 1027 1899
subst 1877 812 1867 1902 1904
refl 283
law 1906
subst 1876 112 1867 1905 1907
mp 1871 1875 1908
mp 1853 1870 1909
+ 112 348
+ 1911 1
= 1912 1758
imp 1913 89
all 1914
imp 1915 89
= 1845 1911
imp 1917 89
all 1918
imp 1919 89
+ 127 869
= 1860 1921
imp 1922 89
all 1923
imp 1924 89
+ 1921 1
= 1926 5
imp 1927 89
all 1928
imp 1929 89
imp 1930 1864
imp 1925 1931
+ 112 1407
s 1933
+ 1934 1
= 1935 17
imp 1936 89
all 1937
imp 1938 89
= 1935 5
imp 1940 89
all 1941
imp 1942 89
imp 108 1943
imp 1939 1944
all 1945
+ 17 69
spec 125 1868 1027
spec 1946 1947 1948
spec 1932 955 1949
= 903 348
imp 1951 89
all 1952
imp 1953 89
= 169 127
imp 1955 89
all 1956
imp 1957 89
+ 127 5
= 1860 1959
imp 1960 89
all 1961
imp 1962 89
imp 1622 1963
imp 1958 1964
+ 112 17
s 1966
+ 1967 1
= 1968 475
imp 1969 89
all 1970
imp 1971 89
imp 108 1972
imp 868 1973
all 1974
spec 953 1 1027
spec 952 17 1976
spec 1975 69 1977
spec 1965 69 1978
mp 423 1979 1027
spec 92 69 1027
mp 1954 1980 1981
mp 1920 1950 1982
= 1947 955
= 1911 1
imp 1985 1930
spec 110 1947 1027
spec 1986 955 1987
+ 1879 17
= 1 1758
= 1758 1
+ 51 5
* 17 1992
+ 51 17
* 112 1994
= 1995 1
+ 17 1879
+ 1 112
= 113 1998
spec 15 17 1027
spec 1999 1879 2000
* 17 51
+ 2002 69
* 112 51
+ 2004 348
= 2005 1
= 1911 113
refl 1947
law 2008
subst 2007 69 1879 1885 2009
+ 1 348
= 2005 2011
spec 53 17 1027
refl 2003
law 2014
subst 2012 2002 17 2013 2015
subst 2006 1947 1997 2010 2016
* 112 216
+ 2004 238
= 2018 2019
* 127 8
+ 879 1045
= 2021 2022
all 2023
spec 74 17 1027
spec 2024 51 2025
spec 2020 5 2026
subst 1996 2003 1997 2017 2027
subst 1996 1997 1989 2001 2028
= 1758 238
= 168 1
+ 5 51
= 25 42
spec 15 5 1027
spec 2033 51 2034
+ 17 51
= 1 2036
= 2036 1
+ 5 0
s 2039
+ 17 0
s 2041
= 2042 193
add0 5
law 2044
refl 2040
law 2046
subst 2043 2039 5 2045 2047
addS 5 0
law 2049
subst 2038 2040 6 2048 2050
refl 2032
law 2052
subst 2037 2032 6 2051 2053
subst 2031 2032 1992 2035 2054
refl 955
law 2056
subst 2030 6 1992 2055 2057
subst 1991 1993 1989 2029 2058
subst 1990 955 1989 2059 2057
subst 1985 1997 1989 2001 2010
subst 1985 1989 955 2060 2061
mp 1984 1988 2062
mp 1916 1983 2063
mp 1849 1910 2064
intro 2065
mp 813 1027 1027
intro 2067
intro 2068
mp 815 1027 2069
intro 2070
dne 2071
mp 813 2066 2072
intro 2073
mp 423 2074 1335
intro 2075
mp 816 2076 1027
mp 1767 1027 2077
intro 2078
gen 2079
mp 818 1842 2080
intro 2081
dne 2082
intro 2083
intro 2084
gen 2085
gen 2086
gen 2087
mp 964 1835 2088
intro 2089
+ 561 17
+ 2091 1
= 2092 135
imp 2093 89
all 2094
imp 2095 89
= 944 2091
imp 2097 89
all 2098
imp 2099 89
+ 364 112
s 2101
+ 2102 1
+ 563 112
= 2103 2104
imp 2105 89
all 2106
imp 2107 89
+ 2104 1
= 2109 5
imp 2110 89
all 2111
imp 2112 89
= 2103 5
imp 2114 89
all 2115
imp 2116 89
imp 2113 2117
imp 2108 2118
+ 512 127
s 2120
+ 2121 1
= 2122 17
imp 2123 89
all 2124
imp 2125 89
= 2122 5
imp 2127 89
all 2128
imp 2129 89
imp 108 2130
imp 2126 2131
all 2132
+ 283 5
s 135
spec 125 2135 1027
spec 2133 2134 2136
spec 2119 25 2137
= 2135 2134
= 943 1
imp 2140 2117
spec 110 2135 1027
spec 2141 2134 2142
= 1 2091
s 128
= 562 2145
spec 11 112 1027
spec 2146 5 2147
refl 2134
law 2149
subst 2144 2134 2135 2148 2150
mp 2139 2143 2151
mp 2100 2138 2152
= 1731 127
imp 2154 89
all 2155
imp 2156 89
= 2109 1959
imp 2158 89
all 2159
imp 2160 89
imp 121 2161
imp 2157 2162
= 1743 364
imp 2164 89
all 2165
imp 2166 89
+ 1742 17
+ 2168 1
= 2169 475
imp 2170 89
all 2171
imp 2172 89
imp 108 2173
imp 2167 2174
all 2175
s 519
+ 2177 1
= 2178 112
imp 2179 89
all 2180
imp 2181 89
+ 2177 17
+ 2183 1
= 2184 135
imp 2185 89
all 2186
imp 2187 89
imp 108 2188
imp 2182 2189
all 2190
all 2191
spec 144 283 1027
spec 2192 17 2193
spec 2176 5 2194
spec 2163 1 2195
mp 942 2196 1027
mp 108 2197 1027
mp 2096 2153 2198
intro 2199
intro 2200
gen 2201
gen 2202
gen 2203
gen 2204
mp 954 2090 2205
intro 2206
imp 840 89
all 2208
imp 731 1272
= 848 364
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 379 2215
imp 2216 89
imp 225 2217
imp 2218 89
imp 2210 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
spec 863 17 1027
spec 2224 5 2225
spec 905 1 1027
imp 1042 826
= 1618 364
imp 2229 89
imp 878 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 359 2235
imp 2236 89
imp 2228 2237
imp 2238 89
imp 1042 1272
+ 1045 5
= 2241 364
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 902 2246
imp 2247 89
imp 359 2248
imp 2249 89
imp 2240 2250
imp 2251 89
imp 2252 904
imp 2239 2253
= 1188 512
imp 2255 89
imp 1080 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 1076 2261
imp 2262 89
imp 1186 2263
imp 2264 89
= 1 364
imp 1071 2266
* 364 1
+ 2268 5
= 2269 512
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 878 2274
imp 2275 89
imp 1076 2276
imp 2277 89
imp 2267 2278
imp 2279 89
imp 2280 881
imp 2265 2281
all 2282
= 903 519
imp 2284 89
imp 902 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 493 2290
imp 2291 89
imp 898 2292
imp 2293 89
= 1 512
imp 826 2295
= 829 519
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 423 2301
imp 2302 89
imp 493 2303
imp 2304 89
imp 2296 2305
imp 2306 89
imp 2307 1700
imp 2294 2308
all 2309
all 2310
spec 926 112 1027
spec 2311 17 2312
spec 2283 5 2313
spec 2254 1 2314
mp 914 2315 1027
mp 840 2316 1027
mp 813 2227 2317
intro 2318
mp 1609 1027 2319
intro 2320
gen 2321
mp 2209 2226 2322
intro 2323
dne 2324
intro 2325
gen 2326
gen 2327
gen 2328
mp 938 2207 2329
intro 2330
imp 2252 907
imp 2239 2332
imp 359 2333
imp 2280 884
imp 2265 2335
imp 1076 2336
all 2337
imp 2307 1703
imp 2294 2339
imp 493 2340
all 2341
all 2342
spec 920 112 1027
spec 2343 17 2344
spec 2338 5 2345
spec 2334 1 2346
mp 493 2347 1377
mp 914 2348 1027
mp 840 2349 1027
mp 815 2350 2069
intro 2351
dne 2352
mp 813 1027 2353
intro 2354
mp 828 1027 1027
intro 2356
intro 2357
mp 839 1027 2358
intro 2359
dne 2360
mp 826 2361 1027
spec 3 1 1027
= 348 1
= 348 1286
refl 69
law 2366
subst 2365 17 0 1027 2367
subst 2364 1267 0 1283 2368
subst 1897 69 0 2369 1899
subst 1878 2 1 2363 2370
subst 1878 1 112 2362 2371
mp 813 1027 2372
intro 2373
mp 1359 2355 2374
intro 2375
dne 2376
intro 2377
intro 2378
gen 2379
gen 2380
gen 2381
gen 2382
mp 927 2331 2383
intro 2384
mp 493 1365 1027
= 445 127
imp 2387 89
imp 1958 2388
imp 2389 89
+ 1045 17
= 2391 364
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 1958 2396
imp 2397 89
imp 868 2393
imp 2399 89
+ 1407 1
= 2401 512
imp 2402 89
imp 1080 2403
imp 2404 89
= 5 17
imp 2406 89
imp 1437 2407
= 1096 512
imp 2409 89
imp 1080 2410
imp 2411 89
= 127 5
imp 2413 887
imp 2414 89
imp 2412 2415
imp 1412 2416
spec 1443 1 1515
spec 2417 17 2418
mp 1402 2419 1027
mp 2400 2420 1027
mp 2406 1027 1027
intro 2422
intro 2423
mp 2408 2421 2424
intro 2425
dne 2426
subst 2405 5 17 2427 1027
intro 2428
mp 868 1027 1027
mp 2392 2430 1027
intro 2431
mp 2400 2429 2432
mp 874 1027 2433
intro 2434
gen 2435
mp 2394 1027 2436
intro 2437
dne 2438
intro 2439
mp 2395 1027 1027
intro 2441
intro 2442
mp 2397 1027 2443
intro 2444
dne 2445
mp 2395 2440 2446
intro 2447
mp 1958 1027 1027
intro 2449
intro 2450
mp 2397 1027 2451
intro 2452
dne 2453
mp 1958 2448 2454
intro 2455
= 5 127
imp 1042 2457
imp 359 2398
imp 2459 89
imp 2458 2460
mp 2459 1027 1027
intro 2462
intro 2463
mp 2461 1027 2464
intro 2465
dne 2466
mp 359 2467 1027
mp 2398 2456 2468
intro 2469
mp 904 2470 1556
intro 2471
mp 902 2472 1564
intro 2473
mp 907 2474 1027
mp 2390 1027 2475
intro 2476
gen 2477
mp 909 2386 2478
intro 2479
dne 2480
intro 2481
intro 2482
intro 2483
gen 2484
gen 2485
gen 2486
gen 2487
mp 921 2385 2488
intro 2489
= 364 193
imp 2491 89
all 2492
spec 337 127 1027
= 216 283
imp 2495 89
all 2496
imp 2497 89
= 216 561
imp 2499 89
all 2500
imp 2501 89
= 562 5
imp 2503 89
all 2504
imp 2505 89
imp 2506 229
imp 2502 2507
spec 1320 168 1321
spec 2508 127 2509
spec 1324 17 1325
mp 1370 2511 1372
mp 2498 2510 2512
intro 2430
intro 2514
mp 873 1027 2515
intro 2516
dne 2517
mp 868 2513 2518
mp 1076 2494 2519
= 127 17
imp 885 89
imp 2521 2522
imp 2523 89
= 562 6
imp 2525 89
all 2526
imp 2527 89
* 193 127
+ 2529 112
= 2530 512
imp 2531 89
imp 2528 2532
imp 2533 89
* 193 17
+ 2535 5
= 2536 512
imp 2537 89
imp 173 2538
imp 2539 89
= 113 364
imp 2541 89
all 2542
imp 2543 89
= 1657 112
imp 2545 89
all 2546
imp 2547 89
= 1669 5
imp 2549 89
all 2550
imp 2551 89
= 8 512
imp 2553 89
all 2554
imp 2555 89
= 364 1
imp 2556 2557
imp 2552 2558
spec 214 127 1027
spec 2559 17 2560
= 665 168
imp 2562 89
all 2563
imp 2564 89
* 6 112
+ 2566 17
= 2567 519
+ 58 127
= 2569 519
imp 2570 363
imp 2568 2571
imp 2565 2572
= 562 283
imp 2574 89
all 2575
imp 2576 89
* 168 5
+ 2578 112
= 2579 690
* 168 1
+ 2581 364
= 2582 690
imp 2583 204
imp 2580 2584
imp 2577 2585
all 2586
= 1731 561
imp 2588 89
all 2589
imp 2590 89
* 283 5
+ 2592 127
= 2593 1471
= 587 1471
imp 2595 204
imp 2594 2596
imp 2591 2597
all 2598
all 2599
= 569 1497
= 572 1497
imp 2602 204
imp 2601 2603
imp 567 2604
all 2605
all 2606
all 2607
v n11
= 569 2609
= 572 2609
imp 2611 204
imp 2610 2612
imp 567 2613
all 2614
all 2615
all 2616
all 2617
spec 581 512 1027
spec 2618 1 2619
spec 2608 5 2620
spec 2600 112 2621
spec 2587 17 2622
spec 2573 127 2623
mp 173 2624 1027
mp 2537 2625 1027
mp 2531 2626 1027
mp 2548 2561 2627
= 1731 168
imp 2629 89
all 2630
imp 2631 89
* 6 364
+ 2633 127
= 2634 519
+ 58 17
= 2636 519
imp 2637 2556
imp 2635 2638
imp 2632 2639
= 1743 283
imp 2641 89
all 2642
imp 2643 89
+ 2578 364
= 2645 690
+ 2581 112
= 2647 690
imp 2648 204
imp 2646 2649
imp 2644 2650
all 2651
= 2178 561
imp 2653 89
all 2654
imp 2655 89
+ 2592 512
= 2657 1471
imp 2658 2596
imp 2656 2659
all 2660
all 2661
spec 2608 112 2620
spec 2662 5 2663
spec 2652 127 2664
spec 2640 17 2665
mp 2528 2666 1027
mp 2531 2667 1027
mp 2537 2668 1027
mp 2544 2628 2669
mp 2521 1027 2670
+ 2529 5
= 2530 2672
+ 1 127
= 2674 42
imp 2675 2521
+ 1 364
= 2677 13
imp 2678 1436
all 2679
spec 46 112 1027
spec 2680 5 2681
spec 2676 2529 2682
= 2634 1
= 519 1
= 2567 2636
refl 127
law 2687
subst 2266 127 17 2670 2688
refl 2536
law 2690
subst 2686 17 127 2689 2691
= 1 2567
subst 2693 2536 512 1027 2691
subst 2685 2536 2672 2692 2694
subst 2684 512 2672 2695 1027
mp 2673 2683 2696
mp 885 2671 2697
intro 2698
intro 2699
mp 2537 1027 1027
intro 2701
intro 2702
mp 2539 1027 2703
intro 2704
dne 2705
mp 2537 2700 2706
intro 2707
mp 173 1027 1027
intro 2709
intro 2710
mp 2539 1027 2711
intro 2712
dne 2713
mp 173 2708 2714
intro 2715
+ 1237 17
= 2717 519
imp 2718 89
imp 1805 2719
imp 2720 89
subst 2721 364 193 1027 1027
mp 2540 2716 2722
intro 2723
mp 2531 1027 1027
intro 2725
intro 2726
mp 2533 1027 2727
intro 2728
dne 2729
mp 2531 2724 2730
intro 2731
mp 2528 1027 1027
intro 2733
intro 2734
mp 2533 1027 2735
intro 2736
dne 2737
mp 2528 2732 2738
intro 2739
* 1 364
+ 2741 127
= 2742 519
imp 2743 89
imp 1739 2744
imp 2745 89
subst 2746 364 193 1027 1027
mp 2534 2740 2747
mp 2524 1027 2748
intro 2749
gen 2750
mp 2493 2520 2751
intro 2752
dne 2753
intro 2754
intro 2755
gen 2756
gen 2757
gen 2758
gen 2759
gen 2760
gen 2761
mp 897 2490 2762
intro 2763
= 812 127
imp 2765 89
imp 423 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 229 2774
spec 824 5 1027
spec 2775 1 2776
spec 1223 1 1224
mp 97 2778 1327
subst 191 0 1 1027 1229
mp 191 1027 2780
intro 2781
mp 1221 2779 2782
mp 229 2777 2783
imp 2209 89
imp 2252 89
all 2786
imp 2787 89
spec 2786 1 1027
imp 907 2252
imp 884 2280
all 2791
imp 1703 2307
all 2793
all 2794
spec 844 112 1027
spec 2795 17 2796
spec 2792 5 2797
spec 2790 1 2798
mp 816 2799 1027
mp 840 2789 2800
intro 2801
mp 2788 1027 2802
intro 2803
gen 2804
mp 818 1027 2805
intro 2806
dne 2807
mp 2785 1027 2808
intro 2809
gen 2810
mp 821 2784 2811
intro 2812
dne 2813
mp 862 1027 2814
intro 2815
= 5 5
imp 191 2817
+ 59 17
= 2819 17
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 186 2824
imp 2825 89
imp 229 2826
imp 2827 89
imp 2818 2828
imp 2829 89
spec 860 5 1027
refl 5
law 2832
intro 2833
mp 2818 1027 2834
spec 1309 1 1310
mp 229 2836 1027
subst 1576 1 0 1027 1585
mp 1220 2837 2838
intro 2839
dne 2840
intro 2841
mp 2827 2835 2842
intro 2843
mp 2830 2831 2844
intro 2845
mp 862 1027 2846
intro 2847
mp 192 2816 2848
intro 2849
dne 2850
gen 2851
gen 2852
mp 864 2764 2853
intro 2854
mp 828 1027 1344
mp 423 1027 1335
spec 831 5 1027
mp 813 2858 2072
intro 2859
mp 833 2857 2860
intro 2861
intro 2862
mp 837 2856 2863
intro 2864
intro 2865
gen 2866
gen 2867
gen 2868
gen 2869
mp 845 2855 2870
intro 2871
spec 337 1 1027
mp 229 2873 1027
imp 986 89
all 2875
imp 2876 89
imp 1206 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
subst 846 5 193 1027 2833
= 7 168
imp 2885 89
all 2886
imp 2887 89
+ 2581 5
= 2889 127
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2888 2894
imp 2895 89
imp 2896 89
all 2897
spec 300 1 1027
spec 299 17 2899
= 7 561
imp 2901 89
all 2902
imp 2903 89
+ 2592 1
= 2905 364
imp 2906 89
imp 2904 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
= 7 563
imp 2916 89
all 2917
imp 2918 89
+ 568 1
= 2920 512
imp 2921 89
imp 2919 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
spec 2928 1 1027
imp 586 2891
imp 2932 89
spec 2910 5 1027
mp 586 1027 1027
mp 2890 2935 1027
intro 2936
mp 2933 2934 2937
intro 2938
mp 2912 2931 2939
intro 2940
mp 2930 1027 2941
intro 2942
gen 2943
mp 2892 1027 2944
intro 2945
dne 2946
intro 2947
mp 2893 1027 1027
intro 2949
intro 2950
mp 2895 1027 2951
intro 2952
dne 2953
mp 2893 2948 2954
intro 2955
mp 2888 1027 1027
intro 2957
intro 2958
mp 2895 1027 2959
intro 2960
dne 2961
mp 2888 2956 2962
intro 2963
mp 2896 2964 1027
mp 2915 1027 2965
intro 2966
gen 2967
mp 2898 2900 2968
intro 2969
dne 2970
subst 2883 193 5 2884 2971
mp 2877 1027 2972
intro 2973
gen 2974
mp 196 2874 2975
intro 2976
dne 2977
intro 2978
gen 2979
gen 2980
mp 825 2872 2981
intro 2982
= 5 51
= 17 51
* 51 17
s 2986
= 562 2987
imp 2988 89
all 2989
imp 2990 89
* 1 2987
+ 2992 127
= 112 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2991 2998
imp 2999 89
= 7 2987
imp 3001 89
all 3002
imp 3003 89
+ 2992 5
= 112 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3012 1437
imp 3000 3013
* 51 112
s 3015
= 169 3016
imp 3017 89
all 3018
imp 3019 89
* 1 3016
+ 3021 17
= 127 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3020 3027
imp 3028 89
= 7 3016
imp 3030 89
all 3031
imp 3032 89
+ 3021 5
= 127 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3033 3039
imp 3040 89
imp 3041 104
imp 3029 3042
all 3043
= 512 462
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 460 3049
imp 3050 89
= 512 617
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 616 3056
imp 3057 89
imp 3058 104
imp 3051 3059
all 3060
all 3061
all 3062
spec 630 5 1027
spec 3063 1 3064
spec 628 0 3065
spec 3044 17 3066
spec 3014 51 3067
mp 795 3068 1027
mp 756 3069 1027
intro 3070
mp 795 1027 1027
intro 3072
intro 3073
mp 797 1027 3074
intro 3075
dne 3076
mp 795 3071 3077
intro 3078
mp 783 1027 1027
intro 3080
intro 3081
mp 797 1027 3082
intro 3083
dne 3084
mp 783 3079 3085
intro 3086
mp 798 1027 1027
intro 3088
intro 3089
mp 800 1027 3090
intro 3091
dne 3092
mp 798 3087 3093
intro 3094
mp 756 1027 1027
intro 3096
intro 3097
mp 800 1027 3098
intro 3099
dne 3100
mp 756 3095 3101
intro 3102
mp 801 3103 1027
mp 2985 1027 3104
intro 3105
gen 3106
mp 803 1027 3107
intro 3108
dne 3109
mp 2984 1027 3110
intro 3111
gen 3112
mp 806 1027 3113
intro 3114
dne 3115
intro 3116
gen 3117
gen 3118
mp 811 2983 3119
intro 3120
= 48 17
imp 3122 89
all 3123
imp 3124 89
spec 721 5 1027
subst 416 1 0 1027 1027
mp 3125 3126 3127
mp 731 1027 3128
intro 3129
mp 191 3130 2780
intro 3131
mp 1221 2779 3132
mp 229 1027 3133
spec 729 1 1027
spec 728 5 3135
mp 268 3136 1027
mp 732 3137 1027
mp 204 3134 3138
intro 3139
intro 3140
intro 3141
gen 3142
gen 3143
mp 739 3121 3144
intro 3145
all 1003
imp 3147 89
= 113 148
imp 3149 89
all 3150
imp 3151 89
= 128 146
imp 3153 89
all 3154
imp 3155 89
imp 1626 635
imp 3156 3157
= 1657 17
imp 3159 89
all 3160
imp 3161 89
= 1657 5
imp 3163 89
all 3164
imp 3165 89
imp 108 3166
imp 3162 3167
all 3168
spec 125 17 1027
spec 3169 70 3170
spec 3158 5 3171
= 128 879
imp 3173 89
all 3174
imp 3175 89
imp 229 3176
spec 259 17 1027
spec 3177 1 3178
mp 229 3179 2783
mp 3152 3172 3180
= 148 1
imp 3182 1626
spec 110 70 1027
spec 3183 5 3184
mp 723 3185 1027
mp 3148 3181 3186
intro 3187
* 17 0
mul0 17
law 3190
= 148 238
refl 70
law 3193
subst 3192 1 0 1027 3194
subst 3182 3189 0 3191 3195
= 1 148
subst 3197 70 5 1027 3194
subst 886 70 0 3196 3198
mp 731 1027 3199
intro 3200
mp 192 3188 3201
mp 117 1027 3202
intro 3203
gen 3204
mp 725 1027 3205
intro 3206
dne 3207
intro 3208
intro 3209
gen 3210
gen 3211
mp 730 3146 3212
intro 3213
subst 1280 48 5 1027 1277
subst 886 48 0 1281 3215
mp 731 1027 3216
intro 3217
gen 3218
mp 719 1027 3219
intro 3220
dne 3221
intro 3222
gen 3223
mp 722 3214 3224
intro 3225
imp 363 268
imp 229 3227
all 3228
+ 364 17
+ 3230 1
= 3231 5
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
imp 3238 89
imp 229 3239
imp 3240 89
imp 3241 89
all 3242
+ 512 112
+ 3244 1
= 3245 5
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 271 3250
imp 3251 89
imp 3252 89
imp 229 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
spec 281 113 1027
spec 3258 5 3259
* 563 5
s 3261
= 562 3262
imp 3263 89
all 3264
imp 3265 89
* 1 3262
+ 3267 127
= 17 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3266 3273
imp 3274 89
= 169 519
imp 3276 89
all 3277
imp 3278 89
* 168 690
s 3280
= 7 3281
imp 3282 89
all 3283
imp 3284 89
* 1 3281
+ 3286 5
= 1471 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3285 3292
imp 3293 89
imp 3294 325
imp 3279 3295
all 3296
all 3297
imp 3298 89
imp 3275 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 699 650
imp 683 3308
all 3309
all 3310
imp 3311 89
all 3312
= 8 364
imp 3314 89
all 3315
imp 3316 89
imp 3317 268
imp 229 3318
all 3319
imp 3294 650
imp 3279 3321
all 3322
all 3323
imp 3324 89
all 3325
imp 3326 89
imp 2552 3327
imp 3320 3328
imp 229 3329
+ 519 1
= 3331 5
imp 3332 89
all 3333
imp 3334 89
* 168 1471
s 3336
= 7 3337
imp 3338 89
all 3339
imp 3340 89
* 1 3337
+ 3342 5
= 1497 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
imp 3350 650
imp 511 3351
all 3352
all 3353
imp 3354 89
all 3355
imp 3356 89
imp 3335 3357
imp 271 3358
imp 229 3359
all 3360
+ 690 1
= 3362 5
imp 3363 89
all 3364
imp 3365 89
= 2609 521
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 518 3371
imp 3372 89
imp 3373 650
imp 511 3374
all 3375
all 3376
imp 3377 89
all 3378
imp 3379 89
imp 3366 3380
imp 271 3381
imp 229 3382
all 3383
all 3384
spec 663 127 1027
spec 3385 112 3386
spec 3361 17 3387
spec 3330 1 3388
mp 229 3389 1027
mp 3229 3390 1027
= 1657 3230
imp 3392 89
all 3393
imp 3394 89
= 1669 3244
imp 3396 89
all 3397
imp 3398 89
imp 3249 2552
imp 3399 3400
= 3331 17
imp 3402 89
all 3403
imp 3404 89
imp 108 3335
imp 3405 3406
all 3407
spec 125 127 1027
spec 3408 1959 3409
spec 3401 1 3410
= 1959 1959
spec 3393 5 1027
refl 1959
law 3414
mp 3412 3413 3415
intro 3416
mp 3395 3411 3417
mp 3235 3418 1027
mp 3166 3391 3419
* 1742 5
s 3421
= 1731 3422
imp 3423 89
all 3424
imp 3425 89
* 1 3422
+ 3427 364
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3426 3433
imp 3434 89
= 169 690
imp 3436 89
all 3437
imp 3438 89
imp 3350 325
imp 3439 3440
all 3441
all 3442
imp 3443 89
imp 3435 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
* 563 112
s 3453
= 562 3454
imp 3455 89
all 3456
imp 3457 89
* 1 3454
+ 3459 127
= 5 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3458 3465
imp 3466 89
= 7 381
imp 3468 89
all 3469
imp 3470 89
* 1 381
+ 3472 5
= 127 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3471 3478
imp 3479 89
= 112 3473
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3471 3485
imp 3486 89
imp 3480 3487
imp 3279 3488
all 3489
all 3490
imp 3491 89
imp 3467 3492
imp 3493 89
imp 3494 89
all 3495
imp 3317 416
imp 229 3497
all 3498
imp 2556 497
imp 229 3500
all 3501
* 1742 127
s 3503
= 169 3504
imp 3505 89
all 3506
imp 3507 89
* 1 3504
+ 3509 17
= 5 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3508 3515
imp 3516 89
= 364 521
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 518 3522
imp 3523 89
imp 3524 535
imp 3439 3525
all 3526
all 3527
imp 3528 89
imp 3517 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 264 3534
imp 3502 3535
imp 493 3536
imp 264 368
imp 229 3538
all 3539
= 169 384
imp 3541 89
all 3542
imp 3543 89
* 1 384
+ 3545 17
= 5 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3544 3551
imp 3552 89
= 512 692
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 689 3558
imp 3559 89
= 112 692
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 689 3565
imp 3566 89
imp 3560 3567
imp 511 3568
all 3569
all 3570
imp 3571 89
imp 3553 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 363 3577
imp 3540 3578
imp 359 3579
all 3580
spec 551 1 1027
spec 550 5 3582
spec 3581 112 3583
spec 3537 17 3584
mp 225 3585 1027
mp 3499 3586 1027
= 3245 17
imp 3588 89
all 3589
imp 3590 89
= 113 3244
imp 3592 89
all 3593
imp 3594 89
+ 519 127
= 128 3596
imp 3597 89
all 3598
imp 3599 89
+ 3596 1
= 3601 5
imp 3602 89
all 3603
imp 3604 89
imp 3605 635
imp 3600 3606
spec 3169 3230 3170
spec 3607 5 3608
+ 17 364
= 3610 3230
spec 3593 364 1027
spec 1999 364 2000
mp 3611 3612 3613
intro 3614
mp 3595 3609 3615
mp 3591 3616 1027
mp 117 3587 3617
* 2177 5
s 3619
= 1743 3620
imp 3621 89
all 3622
imp 3623 89
* 1 3620
+ 3625 512
= 17 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
= 169 1471
imp 3634 89
all 3635
imp 3636 89
* 168 1497
s 3638
= 7 3639
imp 3640 89
all 3641
imp 3642 89
* 1 3639
+ 3644 5
= 2609 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3652 325
imp 3637 3653
all 3654
all 3655
imp 3656 89
imp 3633 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
spec 3663 1 1027
imp 3294 3487
imp 3279 3667
all 3668
all 3669
imp 3670 89
imp 3467 3671
imp 3672 89
spec 3447 17 1027
mp 3467 1027 1027
* 283 512
s 3676
= 7 3677
imp 3678 89
all 3679
imp 3680 89
* 1 3677
+ 3682 5
= 364 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3681 3688
imp 3689 89
= 127 3683
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3681 3695
imp 3696 89
imp 3690 3697
imp 1447 3698
= 364 692
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 689 3704
imp 3705 89
imp 3560 3706
imp 3637 3707
all 3708
spec 3709 5 1027
spec 3699 1 3710
mp 3279 3711 1027
* 283 1471
s 3713
= 7 3714
imp 3715 89
all 3716
imp 3717 89
* 1 3714
+ 3719 5
= 1497 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3718 3725
imp 3726 89
imp 3727 3690
imp 1447 3728
imp 3652 3560
imp 3637 3730
all 3731
spec 3732 5 1027
spec 3729 1 3733
mp 3279 3734 1027
mp 3294 3735 1027
mp 3480 3712 3736
intro 3737
intro 3738
gen 3739
gen 3740
mp 3670 3675 3741
intro 3742
mp 3673 3674 3743
intro 3744
mp 3449 3666 3745
intro 3746
intro 3747
mp 3491 1027 1027
intro 3749
intro 3750
mp 3493 1027 3751
intro 3752
dne 3753
mp 3491 3748 3754
intro 3755
intro 3675
intro 3757
mp 3493 1027 3758
intro 3759
dne 3760
mp 3467 3756 3761
intro 3762
mp 3494 3763 1027
mp 3665 1027 3764
intro 3765
gen 3766
mp 3496 3618 3767
intro 3768
dne 3769
mp 3452 1027 3770
intro 3771
gen 3772
mp 3313 3420 3773
intro 3774
dne 3775
intro 3776
mp 3235 1027 1027
intro 3778
intro 3779
mp 3237 1027 3780
intro 3781
dne 3782
mp 3235 3777 3783
intro 3784
mp 3229 1027 1027
intro 3786
intro 3787
mp 3237 1027 3788
intro 3789
dne 3790
mp 3229 3785 3791
intro 3792
mp 3238 1027 1027
intro 3794
intro 3795
mp 3240 1027 3796
intro 3797
dne 3798
mp 3238 3793 3799
intro 3800
mp 229 1027 1027
intro 3802
intro 3803
mp 3240 1027 3804
intro 3805
dne 3806
mp 229 3801 3807
intro 3808
mp 3241 3809 1027
mp 3307 1027 3810
intro 3811
gen 3812
mp 3243 3260 3813
intro 3814
dne 3815
gen 3816
gen 3817
gen 3818
gen 3819
mp 716 3226 3820
intro 3821
imp 699 3487
imp 1958 3823
all 3824
all 3825
imp 3826 89
all 3827
imp 3828 89
imp 264 3829
all 3830
= 25 17
imp 3832 89
all 3833
imp 3834 89
spec 3830 5 1027
spec 92 5 1027
mp 3835 3836 3837
intro 3838
= 169 561
imp 3840 89
all 3841
imp 3842 89
imp 3843 3823
all 3844
all 3845
imp 3846 89
all 3847
imp 3848 89
imp 423 3849
imp 3830 3850
all 3851
= 2 17
imp 3853 89
all 3854
imp 3855 89
imp 760 651
all 3857
all 3858
imp 3859 89
all 3860
imp 3861 89
imp 3856 3862
ind 3830
= 512 3473
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3471 3869
imp 3870 89
= 0 318
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 307 3876
imp 3877 89
imp 3871 3878
imp 760 3879
all 3880
all 3881
spec 3860 0 1027
= 169 17
imp 3884 89
all 3885
imp 3886 89
spec 181 5 1027
= 665 0
imp 3889 89
all 3890
imp 3891 89
imp 97 1805
imp 3892 3893
= 562 17
imp 3895 89
all 3896
imp 3897 89
imp 108 2506
imp 3898 3899
all 3900
spec 125 6 1027
spec 3901 0 3902
spec 3894 5 3903
mp 760 3904 1027
spec 97 5 1027
mp 3856 3905 3906
mp 3887 3888 3907
intro 3908
dne 3909
intro 3910
intro 3911
gen 3912
gen 3913
mp 3882 3883 3914
intro 3915
intro 3916
mp 3863 3864 3917
mp 264 1027 1027
= 169 563
imp 3920 89
all 3921
imp 3922 89
imp 3294 535
imp 3923 3924
all 3925
all 3926
imp 3927 89
all 3928
imp 3929 89
= 519 3683
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3681 3935
imp 3936 89
imp 3937 89
all 3938
imp 699 89
all 3940
imp 3941 89
= 1471 318
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 307 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
all 3952
spec 335 364 1027
spec 3953 127 3954
spec 3942 5 3955
= 169 1742
imp 3957 89
all 3958
imp 3959 89
imp 3350 3567
imp 3960 3961
all 3962
all 3963
imp 3964 89
all 3965
imp 3966 89
* 561 364
s 3968
= 169 3969
imp 3970 89
all 3971
imp 3972 89
* 1 3969
+ 3974 17
= 5 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3973 3980
imp 3981 89
imp 3706 3567
imp 683 3983
all 3984
all 3985
imp 3986 89
imp 3982 3987
imp 3988 89
imp 3989 89
all 3990
= 59 512
imp 3992 89
all 3993
imp 3994 89
imp 3317 3995
imp 229 3996
all 3997
* 563 512
s 3999
= 169 4000
imp 4001 89
all 4002
imp 4003 89
* 1 4000
+ 4005 17
= 5 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4004 4011
imp 4012 89
= 512 3287
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 3285 4018
imp 4019 89
= 112 3287
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 3285 4025
imp 4026 89
imp 4020 4027
imp 3279 4028
all 4029
all 4030
imp 4031 89
imp 4013 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 3317 4037
imp 3998 4038
imp 1076 4039
= 59 519
imp 4041 89
all 4042
imp 4043 89
imp 264 4044
imp 229 4045
all 4046
* 283 519
s 4048
= 169 4049
imp 4050 89
all 4051
imp 4052 89
* 1 4049
+ 4054 17
= 5 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
= 519 3343
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 3341 4067
imp 4068 89
= 112 3343
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 3341 4074
imp 4075 89
imp 4069 4076
imp 511 4077
all 4078
all 4079
imp 4080 89
imp 4062 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 2556 4086
imp 4047 4087
imp 1115 4088
all 4089
= 690 521
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 518 4095
imp 4096 89
imp 4097 535
imp 511 4098
all 4099
all 4100
imp 4101 89
imp 507 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 264 4107
imp 500 4108
imp 493 4109
all 4110
all 4111
spec 551 5 1027
spec 4112 112 4113
spec 4090 17 4114
spec 4040 1 4115
mp 359 4116 1027
= 8 519
imp 4118 89
all 4119
imp 4120 89
imp 4121 3995
imp 229 4122
spec 4123 1 1027
mp 229 4124 1027
= 128 512
imp 4126 89
all 4127
imp 4128 89
= 25 364
imp 4130 89
all 4131
imp 4132 89
imp 3166 108
imp 4133 4134
spec 125 1 1027
spec 124 112 4136
spec 4135 364 4137
mp 363 4138 1027
mp 4129 4139 1027
mp 2556 4125 4140
intro 4141
intro 4142
gen 4143
mp 371 4117 4144
= 3331 127
imp 4146 89
all 4147
imp 4148 89
= 25 690
imp 4150 89
all 4151
imp 4152 89
imp 3366 108
imp 4153 4154
spec 124 512 4136
spec 4155 112 4156
* 561 519
s 4158
= 7 4159
imp 4160 89
all 4161
imp 4162 89
* 1 4159
+ 4164 5
= 690 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 4163 4170
imp 4171 89
= 8 690
imp 4173 89
all 4174
imp 4175 89
imp 4172 4176
= 8 1471
imp 4178 89
all 4179
imp 4180 89
imp 3294 4181
all 4182
= 1497 318
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 307 4188
imp 4189 89
= 8 1497
imp 4191 89
all 4192
imp 4193 89
imp 4190 4194
all 4195
all 4196
spec 556 512 1027
spec 4197 364 4198
spec 4183 17 4199
spec 4177 1 4200
mp 3937 4201 1027
mp 4121 4157 4202
mp 4149 4203 1027
mp 363 4145 4204
= 169 2177
imp 4206 89
all 4207
imp 4208 89
imp 3652 4027
imp 4209 4210
all 4211
all 4212
imp 4213 89
all 4214
imp 4215 89
spec 4214 1 1027
= 5 364
imp 4218 89
= 665 519
imp 4220 89
all 4221
imp 4222 89
* 283 690
s 4224
= 7 4225
imp 4226 89
all 4227
imp 4228 89
* 1 4225
+ 4230 5
= 512 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4229 4236
imp 4237 89
= 127 4231
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4229 4243
imp 4244 89
imp 4238 4245
imp 4223 4246
= 364 3343
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 3341 4252
imp 4253 89
imp 4069 4254
imp 3439 4255
all 4256
spec 4257 5 1027
spec 4247 1 4258
mp 683 4259 1027
* 283 1497
s 4261
= 7 4262
imp 4263 89
all 4264
imp 4265 89
* 1 4262
+ 4267 5
= 2609 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4266 4273
imp 4274 89
imp 4275 4238
imp 4223 4276
* 168 2609
s 4278
= 7 4279
imp 4280 89
all 4281
imp 4282 89
v n12
* 1 4279
+ 4285 5
= 4284 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4283 4291
imp 4292 89
imp 4293 4069
imp 3439 4294
all 4295
spec 4296 5 1027
spec 4277 1 4297
mp 683 4298 1027
mp 3350 4299 1027
mp 3706 4260 4300
intro 4301
= 25 512
imp 4303 89
all 4304
imp 4305 89
imp 887 1805
imp 121 4307
spec 210 5 1027
spec 4308 364 4309
= 665 6
imp 4311 89
all 4312
imp 4313 89
imp 4314 121
spec 252 5 1027
spec 4315 364 4316
mp 3960 4317 1027
mp 4306 4310 4318
mp 4219 4319 1027
mp 683 4302 4320
mp 3567 1027 4321
intro 4322
* 6 690
s 4324
= 169 4325
imp 4326 89
all 4327
imp 4328 89
* 1 4325
+ 4330 17
= 127 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4329 4336
imp 4337 89
subst 846 5 364 1027 2833
* 1742 1471
s 4340
= 7 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 5
= 1497 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
* 2177 690
s 4355
= 7 4356
imp 4357 89
all 4358
imp 4359 89
* 1 4356
+ 4361 5
= 127 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4360 4367
imp 4368 89
= 562 4341
imp 4370 89
all 4371
imp 4372 89
+ 4346 127
= 1497 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4373 4379
imp 4380 89
* 2177 1497
s 4382
= 1731 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 364
= 2609 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
= 7 4383
imp 4397 89
all 4398
imp 4399 89
+ 4388 5
= 2609 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4400 4406
imp 4407 89
imp 4408 1877
imp 4396 4409
s 690
* 4411 2609
s 4412
= 169 4413
imp 4414 89
all 4415
imp 4416 89
* 1 4413
+ 4418 17
= 4284 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4417 4424
imp 4425 89
= 7 4413
imp 4427 89
all 4428
imp 4429 89
+ 4418 5
= 4284 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4430 4436
imp 4437 89
imp 4438 104
imp 4426 4439
all 4440
* 283 4284
s 4442
= 169 4443
imp 4444 89
all 4445
imp 4446 89
v n13
* 1 4443
+ 4449 17
= 4448 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4447 4455
imp 4456 89
= 7 4443
imp 4458 89
all 4459
imp 4460 89
+ 4449 5
= 4448 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4461 4467
imp 4468 89
imp 4469 104
imp 4457 4470
all 4471
all 4472
v n14
= 4474 462
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 460 4479
imp 4480 89
= 4474 617
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 616 4486
imp 4487 89
imp 4488 104
imp 4481 4489
all 4490
all 4491
all 4492
spec 630 1471 1027
spec 4493 690 4494
spec 4473 364 4495
spec 4441 112 4496
spec 4410 1 4497
mp 4381 4498 1027
mp 4354 4499 1027
subst 4369 112 1 4500 1027
intro 4501
* 6 1497
s 4503
= 169 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 17
= 2609 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
refl 364
law 4518
subst 2295 364 5 4339 4519
subst 4517 5 364 4520 1027
mp 4354 4502 4521
subst 4338 364 5 4339 4522
mp 3567 1027 4523
intro 4524
mp 4219 4323 4525
intro 4526
dne 4527
intro 4528
intro 4529
gen 4530
gen 4531
mp 3964 4217 4532
intro 4533
intro 4534
mp 3986 1027 1027
intro 4536
intro 4537
mp 3988 1027 4538
intro 4539
dne 4540
mp 3986 4535 4541
intro 4542
mp 3982 1027 1027
intro 4544
intro 4545
mp 3988 1027 4546
intro 4547
dne 4548
mp 3982 4543 4549
intro 4550
mp 3989 4551 1027
mp 4216 1027 4552
intro 4553
gen 4554
mp 3991 4205 4555
intro 4556
dne 4557
mp 3967 1027 4558
intro 4559
gen 4560
mp 3939 3956 4561
intro 4562
dne 4563
mp 3930 1027 4564
intro 4565
gen 4566
mp 3828 3919 4567
intro 4568
dne 4569
intro 4570
= 25 168
imp 4572 89
all 4573
imp 4574 89
imp 186 108
imp 4575 4576
spec 124 193 4136
spec 4577 17 4578
spec 102 1 1027
mp 102 4579 4580
mp 423 4581 1027
mp 264 4571 4582
intro 4583
intro 4584
gen 4585
mp 3852 3918 4586
mp 3831 3839 4587
intro 4588
intro 4589
intro 4590
gen 4591
gen 4592
gen 4593
gen 4594
mp 664 3822 4595
intro 4596
+ 470 5
= 4598 364
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 616 4603
imp 4604 89
+ 470 17
= 4606 364
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 460 4611
imp 4612 89
= 665 3969
imp 4614 89
all 4615
imp 4616 89
* 3969 1
+ 4618 112
= 4619 512
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4617 4624
imp 4625 89
= 7 3969
imp 4627 89
all 4628
imp 4629 89
+ 4618 5
= 4631 512
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4630 4636
imp 4637 89
imp 4638 886
imp 4626 4639
* 4000 1
+ 4641 17
= 4642 519
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4004 4647
imp 4648 89
= 7 4000
imp 4650 89
all 4651
imp 4652 89
+ 4641 5
= 4654 519
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4653 4659
imp 4660 89
imp 4661 104
imp 4649 4662
all 4663
= 587 690
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 586 4669
imp 4670 89
= 289 690
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 287 4676
imp 4677 89
imp 4678 104
imp 4671 4679
all 4680
all 4681
spec 606 127 1027
spec 4682 302 4683
spec 4664 5 4684
spec 4640 1 4685
+ 3974 5
= 512 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4630 4692
imp 4693 89
imp 4694 4638
* 514 1
+ 4696 5
= 4697 519
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 518 4702
imp 4703 89
imp 528 4704
all 4705
= 690 318
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 307 4711
imp 4712 89
= 309 690
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 307 4718
imp 4719 89
imp 4713 4720
all 4721
all 4722
spec 611 127 1027
spec 4723 112 4724
spec 4706 17 4725
spec 4695 5 4726
mp 469 4727 1027
mp 4613 4686 4728
spec 4695 1 4726
mp 624 4730 1027
mp 4605 4729 4731
intro 4732
intro 4733
gen 4734
gen 4735
gen 4736
gen 4737
gen 4738
mp 631 4597 4739
intro 4740
mp 307 1027 1027
intro 4742
intro 4743
mp 324 1027 4744
intro 4745
dne 4746
mp 307 1027 4747
mp 322 1027 1027
intro 4749
intro 4750
mp 324 1027 4751
intro 4752
dne 4753
spec 4608 1 1027
* 428 5
+ 4756 17
= 4757 1
subst 2266 127 318 1027 2688
= 4757 42
= 470 461
spec 66 303 1027
spec 4761 1 4762
refl 309
law 4764
subst 4760 308 317 4763 4765
subst 4758 318 127 4759 4766
mp 310 4755 4767
intro 4768
mp 4610 1027 4769
intro 4770
gen 4771
mp 321 4754 4772
intro 4773
dne 4774
mp 313 4748 4775
intro 4776
intro 4777
gen 4778
gen 4779
gen 4780
gen 4781
mp 612 4741 4782
intro 4783
imp 573 89
all 4785
+ 568 17
= 569 4787
= 2674 1998
imp 4789 1417
spec 2680 17 2681
spec 4790 568 4791
* 563 17
+ 4793 127
= 4794 1
= 512 1
* 563 1
+ 4797 112
+ 4793 112
= 4798 4799
imp 264 886
imp 121 4801
spec 214 5 1027
spec 4802 1 4803
= 665 563
imp 4805 89
all 4806
imp 4807 89
= 562 1742
imp 4809 89
all 4810
imp 4811 89
+ 3261 112
= 4813 512
+ 4797 127
= 4815 512
imp 4816 204
imp 4814 4817
imp 4812 4818
= 1731 2177
imp 4820 89
all 4821
imp 4822 89
+ 3421 127
= 4824 519
* 1742 1
+ 4826 364
= 4827 519
imp 4828 204
imp 4825 4829
imp 4823 4830
all 4831
= 1743 4411
imp 4833 89
all 4834
imp 4835 89
+ 3619 364
= 4837 690
* 2177 1
+ 4839 17
= 4840 690
imp 4841 204
imp 4838 4842
imp 4836 4843
all 4844
all 4845
s 1471
= 562 4847
imp 4848 89
all 4849
imp 4850 89
* 4411 5
+ 4852 112
= 4853 1471
* 4411 1
+ 4855 17
= 4856 1471
imp 4857 204
imp 4854 4858
imp 4851 4859
all 4860
all 4861
all 4862
all 2608
spec 581 364 1027
spec 4864 127 4865
spec 4863 17 4866
spec 4846 112 4867
spec 4832 1 4868
spec 4819 5 4869
mp 4808 4870 1027
mp 573 4871 1027
mp 570 4872 1027
mp 108 4804 4873
= 1731 1742
imp 4875 89
all 4876
imp 4877 89
= 4794 512
= 4798 512
imp 4880 264
imp 4879 4881
imp 4878 4882
= 1743 2177
imp 4884 89
all 4885
imp 4886 89
+ 3421 364
= 4888 519
+ 4826 127
= 4890 519
imp 4891 204
imp 4889 4892
imp 4887 4893
all 4894
= 2178 4411
imp 4896 89
all 4897
imp 4898 89
+ 3619 512
= 4900 690
imp 4901 4842
imp 4899 4902
all 4903
all 4904
spec 4863 112 4866
spec 4905 17 4906
spec 4895 5 4907
spec 4883 1 4908
mp 567 4909 1027
mp 570 4910 1027
mp 573 4911 1027
mp 204 4874 4912
subst 846 5 1 4913 2833
subst 1576 1 5 4914 1585
refl 4787
law 4916
subst 4800 5 1 4915 4917
= 1 4813
refl 572
law 4920
subst 4919 572 364 1027 4921
subst 4796 572 4787 4918 4922
subst 4795 364 4787 4923 1027
mp 4788 4792 4924
mp 1396 1027 4925
intro 4926
gen 4927
mp 4786 1027 4928
intro 4929
dne 4930
mp 37 1027 4931
intro 4932
gen 4933
mp 590 1027 4934
intro 4935
dne 4936
intro 4937
mp 598 1027 1027
intro 4939
intro 4940
mp 600 1027 4941
intro 4942
dne 4943
mp 598 4938 4944
intro 4945
mp 287 1027 1027
intro 4947
intro 4948
mp 600 1027 4949
intro 4950
dne 4951
mp 287 4946 4952
intro 4953
mp 601 4954 1027
intro 4955
mp 591 1027 1027
intro 4957
intro 4958
mp 593 1027 4959
intro 4960
dne 4961
mp 591 4956 4962
intro 4963
intro 2935
intro 4965
mp 593 1027 4966
intro 4967
dne 4968
mp 586 4964 4969
intro 4970
mp 594 4971 1027
intro 4972
intro 4973
gen 4974
gen 4975
gen 4976
gen 4977
mp 607 4784 4978
intro 4979
s 4794
+ 4981 1
= 4982 4794
imp 4983 89
all 4984
imp 4985 89
spec 181 569 1027
+ 4813 1
= 4988 4794
imp 4989 89
all 4990
imp 4991 89
= 4982 4813
imp 4993 89
all 4994
imp 4995 89
* 1742 112
+ 4997 364
s 4998
+ 4999 1
* 1742 17
+ 5001 127
= 5000 5002
imp 5003 89
all 5004
imp 5005 89
+ 5002 1
= 5007 5
imp 5008 89
all 5009
imp 5010 89
= 5000 5
imp 5012 89
all 5013
imp 5014 89
imp 5011 5015
imp 5006 5016
* 2177 127
+ 5018 512
s 5019
+ 5020 1
= 5021 17
imp 5022 89
all 5023
imp 5024 89
= 5021 5
imp 5026 89
all 5027
imp 5028 89
imp 108 5029
imp 5025 5030
all 5031
s 569
spec 125 5033 1027
spec 5032 572 5034
spec 5017 569 5035
+ 4793 563
+ 5037 1
= 5038 4813
imp 5039 89
all 5040
imp 5041 89
= 4982 5037
imp 5043 89
all 5044
imp 5045 89
+ 4997 1742
= 5000 5047
imp 5048 89
all 5049
imp 5050 89
+ 5047 1
= 5052 5
imp 5053 89
all 5054
imp 5055 89
imp 5056 5015
imp 5051 5057
+ 568 561
spec 5032 5059 5034
spec 5058 572 5060
+ 4793 561
+ 5062 1
= 5063 5037
imp 5064 89
all 5065
imp 5066 89
= 4982 5062
imp 5068 89
all 5069
imp 5070 89
+ 4997 563
= 5000 5072
imp 5073 89
all 5074
imp 5075 89
+ 5072 1
= 5077 5
imp 5078 89
all 5079
imp 5080 89
imp 5081 5015
imp 5076 5082
+ 568 283
spec 5032 5084 5034
spec 5083 5059 5085
= 5033 5084
= 4981 1
imp 5088 5015
spec 110 5033 1027
spec 5089 5084 5090
= 1 5062
addS 568 112
law 5093
refl 5084
law 5095
subst 5092 5084 5033 5094 5096
mp 5087 5091 5097
mp 5071 5086 5098
+ 4793 1
= 5100 4793
imp 5101 89
all 5102
imp 5103 89
+ 4997 1
= 5105 4997
imp 5106 89
all 5107
imp 5108 89
+ 4997 5
= 5077 5110
imp 5111 89
all 5112
imp 5113 89
imp 1739 5114
imp 5109 5115
+ 5018 1
= 5117 5018
imp 5118 89
all 5119
imp 5120 89
+ 5018 17
+ 5122 1
+ 5018 5
= 5123 5124
imp 5125 89
all 5126
imp 5127 89
imp 108 5128
imp 5121 5129
all 5130
* 4411 364
+ 5132 1
= 5133 112
imp 5134 89
all 5135
imp 5136 89
+ 5132 17
+ 5138 1
= 5139 135
imp 5140 89
all 5141
imp 5142 89
imp 108 5143
imp 5137 5144
all 5145
all 5146
spec 144 568 1027
spec 5147 568 5148
spec 5131 283 5149
spec 5116 561 5150
spec 92 568 1027
mp 5104 5151 5152
mp 567 5153 1027
mp 5067 5099 5154
mp 5046 5061 5155
+ 3261 1
= 5157 4813
imp 5158 89
all 5159
imp 5160 89
= 5038 3261
imp 5162 89
all 5163
imp 5164 89
= 5052 5001
imp 5166 89
all 5167
imp 5168 89
+ 5001 1
= 5170 5
imp 5171 89
all 5172
imp 5173 89
imp 5174 5056
imp 5169 5175
+ 5018 2177
+ 5177 1
= 5178 17
imp 5179 89
all 5180
imp 5181 89
= 5178 5
imp 5183 89
all 5184
imp 5185 89
imp 108 5186
imp 5182 5187
all 5188
spec 125 5059 1027
spec 5189 571 5190
spec 5176 572 5191
* 563 168
+ 5193 1
= 5194 3261
imp 5195 89
all 5196
imp 5197 89
= 5038 5193
imp 5199 89
all 5200
imp 5201 89
* 1742 283
= 5052 5203
imp 5204 89
all 5205
imp 5206 89
+ 5203 1
= 5208 5
imp 5209 89
all 5210
imp 5211 89
imp 5212 5056
imp 5207 5213
* 561 6
spec 5189 5215 5190
spec 5214 571 5216
= 5059 5215
= 5037 1
imp 5219 5056
spec 110 5059 1027
spec 5220 5215 5221
= 1 5193
mulS 561 5
law 5224
refl 5215
law 5226
subst 5223 5215 5059 5225 5227
mp 5218 5222 5228
mp 5202 5217 5229
= 1731 563
imp 5231 89
all 5232
imp 5233 89
= 1743 1742
imp 5235 89
all 5236
imp 5237 89
= 5208 3421
imp 5239 89
all 5240
imp 5241 89
imp 1805 5242
imp 5238 5243
= 2178 2177
imp 5245 89
all 5246
imp 5247 89
* 2177 17
+ 5249 1
= 5250 3619
imp 5251 89
all 5252
imp 5253 89
imp 108 5254
imp 5248 5255
all 5256
+ 4411 1
= 5258 112
imp 5259 89
all 5260
imp 5261 89
* 4411 17
+ 5263 1
= 5264 148
imp 5265 89
all 5266
imp 5267 89
imp 108 5268
imp 5262 5269
all 5270
all 5271
spec 157 561 1027
spec 5272 561 5273
spec 5257 6 5274
spec 5244 1 5275
spec 92 561 1027
mp 5234 5276 5277
mp 186 5278 1027
mp 5198 5230 5279
mp 5165 5192 5280
= 572 572
spec 5159 17 1027
mp 5282 5283 4921
intro 5284
mp 5161 5281 5285
mp 5042 5156 5286
mp 4996 5036 5287
= 572 569
= 4813 1
imp 5290 5011
spec 110 572 1027
spec 5291 569 5292
= 1 4794
refl 569
law 5295
subst 5294 569 364 1027 5296
subst 5290 364 569 5297 1027
mp 5289 5293 5298
mp 4992 5288 5299
mp 4986 4987 5300
intro 5301
mp 186 5302 1817
intro 5303
dne 5304
intro 5305
intro 5306
intro 5307
gen 5308
gen 5309
gen 5310
gen 5311
gen 5312
gen 5313
mp 582 4980 5314
intro 5315
imp 1576 89
spec 210 1 1027
spec 209 5 5318
imp 272 264
spec 206 5 1027
spec 5320 1 5321
mp 200 5322 1027
mp 204 5319 5323
imp 886 121
spec 110 5 1027
spec 5325 1 5326
subst 1576 1 5 1027 1585
mp 104 5327 5328
mp 108 1027 5329
intro 5330
mp 5317 5324 5331
intro 5332
gen 5333
gen 5334
mp 560 5316 5335
intro 5336
+ 5 317
= 5338 127
spec 4131 317 1027
* 5 428
+ 17 5341
= 5342 1
spec 2033 317 2034
subst 5343 318 127 4759 5344
mp 5339 5340 5345
intro 5346
mp 4133 1027 5347
intro 5348
gen 5349
mp 321 4754 5350
intro 5351
dne 5352
intro 5353
gen 5354
gen 5355
gen 5356
gen 5357
mp 557 5337 5358
intro 5359
s 2633
* 5361 1
* 3969 17
s 5363
= 5362 5364
imp 5365 89
all 5366
imp 5367 89
imp 902 5368
all 5369
imp 5370 89
all 5371
imp 204 368
imp 229 5373
all 5374
* 6 512
s 5376
* 5377 1
* 3677 17
s 5379
= 5378 5380
imp 5381 89
all 5382
imp 5383 89
imp 423 5384
all 5385
imp 5386 89
all 5387
imp 5388 89
imp 5375 5389
imp 359 5390
spec 442 17 1027
spec 5391 5 5392
mp 493 5393 1027
mp 500 5394 1027
+ 3974 112
= 5 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 4617 5401
imp 5402 89
imp 699 3567
imp 683 5404
all 5405
all 5406
imp 5407 89
imp 5403 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
s 4756
* 427 364
+ 5415 17
* 5414 5416
+ 364 5417
= 5418 462
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 460 5423
imp 5424 89
* 4000 112
s 5426
* 3999 519
+ 5428 127
* 5427 5429
+ 519 5430
= 5431 521
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 518 5436
imp 5437 89
imp 528 5438
imp 511 5439
all 5440
all 5441
imp 5442 89
imp 5425 5443
imp 5444 89
s 308
* 302 127
+ 5447 5
* 5446 5448
+ 127 5449
spec 5411 5450 1027
= 25 427
imp 5452 89
all 5453
imp 5454 89
imp 121 4314
spec 175 5 1027
spec 5456 302 5457
= 128 427
imp 5459 89
all 5460
imp 5461 89
= 25 127
imp 5463 89
all 5464
imp 5465 89
imp 3166 121
imp 2544 5467
= 128 17
imp 5469 89
all 5470
imp 5471 89
imp 108 635
imp 5472 5473
all 5474
spec 125 5 1027
spec 5475 112 5476
spec 5468 302 5477
mp 5466 5478 1027
* 51 127
+ 5480 1
= 5481 427
imp 5482 89
all 5483
imp 5484 89
= 128 5480
imp 5486 89
all 5487
imp 5488 89
* 51 364
= 1657 5490
imp 5491 89
all 5492
imp 5493 89
+ 5490 1
= 5495 5
imp 5496 89
all 5497
imp 5498 89
imp 5499 3166
imp 5494 5500
= 1669 17
imp 5502 89
all 5503
imp 5504 89
imp 108 2552
imp 5505 5506
all 5507
spec 125 112 1027
spec 5508 3015 5509
spec 5501 302 5510
= 112 3015
imp 1877 3166
spec 110 112 1027
spec 5513 3015 5514
= 1 5480
spec 56 112 1027
refl 3015
law 5518
subst 5516 3015 112 5517 5519
mp 5512 5515 5520
mp 5489 5511 5521
= 5495 568
imp 5523 89
all 5524
imp 5525 89
imp 3166 5526
imp 2502 5527
= 216 563
imp 5529 89
all 5530
imp 5531 89
+ 2986 1
= 5533 3261
imp 5534 89
all 5535
imp 5536 89
imp 108 5537
imp 5532 5538
all 5539
= 5533 148
imp 5541 89
all 5542
imp 5543 89
imp 108 5544
imp 493 5545
all 5546
all 5547
spec 157 51 1027
spec 5548 168 5549
spec 5540 112 5550
spec 5528 112 5551
spec 220 17 1027
mp 2498 5552 5553
spec 92 112 1027
mp 1650 5554 5555
mp 5485 5522 5556
mp 5462 5479 5557
mp 5455 5458 5558
mp 460 1027 5559
* 1 5448
+ 5561 127
* 5562 303
+ 5563 5
= 5450 5564
spec 5420 5562 1027
s 470
* 5567 5416
+ 364 5568
* 1 5416
+ 5570 364
* 5571 428
+ 5572 17
= 5569 5573
s 4618
* 3968 512
+ 5576 5
* 5575 5577
+ 512 5578
* 1 5577
+ 5580 512
* 5581 3969
+ 5582 5
= 5579 5583
all 5584
s 4641
* 3999 17
+ 5587 5
* 5586 5588
+ 17 5589
* 1 5588
+ 5591 17
* 5592 4000
+ 5593 5
= 5590 5594
all 5595
all 5596
spec 455 302 1027
spec 5597 127 5598
spec 5585 5 5599
spec 5574 1 5600
mp 5565 5566 5601
intro 5602
mp 5422 5560 5603
intro 5604
mp 5425 1027 5605
= 4696 5430
imp 5607 89
all 5608
imp 5609 89
= 690 4055
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 4053 5615
imp 5616 89
* 4049 1
= 5618 5
imp 5619 89
all 5620
imp 5621 89
+ 690 5
= 5623 4055
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 4053 5628
imp 5629 89
imp 5622 5630
imp 5617 5631
+ 5576 112
* 5364 5633
* 561 690
s 5635
= 169 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 17
= 1471 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
* 5636 1
= 5650 5
imp 5651 89
all 5652
imp 5653 89
+ 1471 5
= 5655 5642
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5640 5660
imp 5661 89
imp 5654 5662
imp 5649 5663
all 5664
= 169 3714
imp 5666 89
all 5667
imp 5668 89
+ 3719 17
= 1497 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5669 5675
imp 5676 89
* 3714 1
= 5678 5
imp 5679 89
all 5680
imp 5681 89
+ 1497 5
= 5683 5670
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5669 5688
imp 5689 89
imp 5682 5690
imp 5677 5691
all 5692
all 5693
= 2609 462
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 460 5699
imp 5700 89
+ 2609 5
= 5702 462
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 460 5707
imp 5708 89
imp 474 5709
imp 5701 5710
all 5711
all 5712
all 5713
spec 488 512 1027
spec 5714 364 5715
spec 5694 5 5716
spec 5665 1 5717
spec 5632 5634 5718
mp 528 5719 1027
= 4696 5427
imp 5721 89
all 5722
imp 5723 89
* 1742 519
s 5725
* 5726 127
s 5727
= 5618 5728
imp 5729 89
all 5730
imp 5731 89
* 5728 5
= 5618 5733
imp 5734 89
all 5735
imp 5736 89
imp 5732 5737
= 5650 17
imp 5739 89
all 5740
imp 5741 89
= 5650 69
imp 5743 89
all 5744
imp 5745 89
imp 5742 5746
all 5747
spec 249 5361 1027
spec 5748 5364 5749
spec 5738 5633 5750
* 6 519
s 5752
* 5753 1
= 5754 5728
imp 5755 89
all 5756
imp 5757 89
imp 1080 5758
spec 5759 5 1027
mp 511 5760 1027
mp 5724 5751 5761
mp 5610 5720 5762
intro 5763
intro 5764
gen 5765
gen 5766
mp 5442 5606 5767
intro 5768
mp 5445 5451 5769
intro 5770
mp 5413 1027 5771
intro 5772
gen 5773
mp 5372 5395 5774
intro 5775
dne 5776
intro 5777
intro 5778
intro 5779
gen 5780
gen 5781
gen 5782
gen 5783
mp 552 5360 5784
intro 5785
mp 460 1027 1027
intro 5787
intro 5788
mp 468 1027 5789
intro 5790
dne 5791
mp 460 1027 5792
mp 466 1027 1027
intro 5794
intro 5795
mp 468 1027 5796
intro 5797
dne 5798
+ 512 17
= 5800 5396
imp 5801 89
all 5802
imp 5803 89
= 4618 17
imp 5805 89
all 5806
+ 519 112
+ 4005 127
= 5808 5809
imp 5810 89
all 5811
imp 5812 89
* 8 3969
+ 5814 112
= 5800 5815
spec 5811 8 1027
* 18 4000
+ 5818 127
= 1998 5819
* 5 3969
+ 5821 112
= 1 519
refl 512
law 5824
subst 5823 512 5822 1027 5825
* 17 4000
+ 5827 127
+ 5828 1
= 5829 5819
* 4000 5
= 1 5831
refl 4618
law 5833
subst 5832 4618 17 1027 5834
subst 827 17 4618 5835 1339
+ 5828 5831
= 5837 1
* 127 364
* 1 5839
* 5 5839
* 5 364
+ 5842 112
+ 5841 5843
+ 5 5844
+ 2741 5845
+ 5840 5846
+ 1 5847
= 1 5819
= 5819 1
+ 5841 5842
+ 5 5851
+ 2741 5852
+ 5840 5853
+ 1 5854
+ 5855 112
* 364 512
* 5 5857
* 17 5857
* 17 512
+ 5859 5860
+ 17 5861
+ 761 5862
+ 5858 5863
+ 5 5864
+ 5865 127
= 5866 1
+ 5854 112
+ 1 5868
+ 5864 127
+ 5 5870
= 5871 8
= 5870 1
+ 5853 112
+ 5840 5874
+ 5863 127
+ 5858 5876
+ 5858 1
= 5877 5878
= 5876 1
+ 5852 112
+ 2741 5881
+ 5862 127
+ 761 5883
+ 761 1
= 5884 5885
= 5883 1
+ 5851 112
+ 5 5888
+ 5861 127
+ 17 5890
= 5891 25
+ 5861 1
+ 5860 1
+ 5859 5894
= 5893 5895
* 512 519
* 112 5897
+ 5898 5
+ 5899 1
+ 5898 8
= 5900 5901
all 5902
spec 23 5841 1027
spec 5903 5842 5904
spec 5896 112 5905
refl 5889
law 5907
subst 5892 5888 5844 5906 5908
+ 5862 1
+ 17 5893
= 5910 5911
+ 112 8
= 159 5913
all 5914
spec 23 5 1027
spec 5915 5851 5916
spec 5912 112 5917
subst 5887 5889 5845 5909 5918
refl 5882
law 5920
subst 5886 5881 5845 5919 5921
+ 5863 1
+ 761 5910
= 5923 5924
* 17 519
+ 5926 5
+ 5927 1
+ 5926 8
= 5928 5929
all 5930
spec 23 2741 1027
spec 5931 5852 5932
spec 5925 112 5933
subst 5880 5882 5846 5922 5934
refl 5875
law 5936
subst 5879 5874 5846 5935 5937
+ 5864 1
+ 5858 5923
= 5939 5940
* 17 5897
+ 5942 5
+ 5943 1
+ 5942 8
= 5944 5945
all 5946
spec 23 5840 1027
spec 5947 5853 5948
spec 5941 112 5949
subst 5873 5875 5847 5938 5950
refl 5869
law 5952
subst 5872 5868 5847 5951 5953
+ 5865 1
+ 5 5939
= 5955 5956
spec 23 1 1027
spec 22 5854 5958
spec 5957 112 5959
subst 5867 5869 5848 5954 5960
= 5819 2674
= 5818 1
+ 5839 364
+ 51 5964
* 13 5965
+ 5 17
+ 5857 512
+ 51 5968
* 5967 5969
= 5970 1
+ 5840 2741
+ 1 5972
+ 5973 5852
+ 5858 761
+ 5 5975
+ 5976 5862
= 5977 1
+ 5972 5852
+ 1 5979
+ 5975 5862
+ 5 5981
= 5982 8
+ 5975 1
+ 5858 5885
= 5984 5985
spec 5947 2741 5948
spec 5986 5852 5987
refl 5980
law 5989
subst 5983 5979 5854 5988 5990
+ 5976 1
+ 5 5984
= 5992 5993
spec 22 5972 5958
spec 5994 5852 5995
subst 5978 5980 5855 5991 5996
* 1 5965
* 5 5965
+ 5998 5999
* 5 5969
* 17 5969
+ 6001 6002
= 6003 1
+ 5973 5999
+ 5976 6002
= 6006 5992
= 6002 1
* 5 51
* 5 5964
+ 6009 6010
* 17 5968
+ 2002 6012
= 6013 1
+ 5 6010
+ 17 6012
= 6016 25
+ 5857 1
* 17 6018
+ 5859 70
= 6019 6020
* 112 8
+ 148 238
= 6022 6023
all 6024
spec 74 5 1027
spec 6025 5839 6026
spec 6021 364 6027
refl 6015
law 6029
subst 6017 6010 5851 6028 6030
+ 1 6012
= 6013 6032
spec 53 5 1027
refl 6011
law 6035
subst 6033 6009 5 6034 6036
subst 6014 6015 5852 6031 6037
* 17 216
+ 2002 70
= 6039 6040
spec 6025 51 6026
spec 6041 5964 6042
subst 6008 6011 5852 6038 6043
refl 6005
law 6045
subst 6007 5999 5852 6044 6046
+ 1 6002
= 6003 6048
= 6001 1
* 1 5964
+ 52 6051
* 5 5968
+ 6009 6053
= 6054 1
+ 1 6051
+ 5 6053
= 6057 8
* 5 6018
+ 5858 59
= 6059 6060
spec 74 1 1027
spec 73 5839 6062
spec 6061 364 6063
refl 6056
law 6065
subst 6058 6051 5972 6064 6066
+ 1 6053
= 6054 6068
spec 53 1 1027
refl 6052
law 6071
subst 6069 52 1 6070 6072
subst 6055 6056 5973 6067 6073
* 5 216
+ 6009 59
= 6075 6076
spec 73 51 6062
spec 6077 5964 6078
subst 6050 6052 5973 6074 6079
refl 6000
law 6081
subst 6049 5998 5973 6080 6082
subst 6004 6005 5974 6047 6083
* 5967 1
+ 59 70
= 6085 6086
spec 80 1 1027
spec 79 5 6088
spec 6087 5965 6089
subst 5971 6000 5974 6084 6090
subst 5971 5974 5855 5997 6091
* 13 3969
* 5967 4000
= 6094 6085
= 4000 1
+ 5964 51
+ 5968 51
= 6098 1
+ 51 364
+ 5839 6100
+ 5857 216
+ 51 6018
= 6102 6103
+ 5897 8
+ 5897 1
+ 5 6106
= 6105 6107
all 6108
spec 34 5839 1027
spec 6109 51 6110
spec 6104 364 6111
+ 364 51
+ 5839 6113
+ 512 51
+ 5857 6115
= 6116 6018
+ 1 512
= 1669 6118
spec 15 364 1027
spec 6119 51 6120
refl 6114
law 6122
subst 6117 6113 6100 6121 6123
+ 5968 1
+ 5857 1669
= 6125 6126
+ 5897 5
+ 6128 1
= 6129 6105
all 6130
spec 23 5839 1027
spec 6131 364 6132
spec 6127 51 6133
subst 6099 6114 6101 6124 6134
subst 6099 6101 5965 6112 6135
s 5964
= 1 6098
+ 5964 0
s 6139
+ 5968 0
s 6141
= 6142 193
add0 5964
law 6144
refl 6140
law 6146
subst 6143 6139 5964 6145 6147
addS 5964 0
law 6149
subst 6099 6140 6137 6148 6150
refl 6097
law 6152
subst 6138 6097 6137 6151 6153
= 4000 193
= 3999 1
+ 51 127
* 6157 364
* 6100 512
= 6159 1
+ 364 5839
spec 6119 5839 6120
+ 5490 5839
* 51 512
+ 6164 5857
+ 1 5857
= 6165 6166
spec 56 364 1027
refl 6163
law 6169
subst 6167 5490 364 6168 6170
* 6100 1
+ 55 2268
= 6172 6173
* 1992 1
+ 55 59
= 6175 6176
all 6177
spec 80 51 1027
spec 6178 127 6179
spec 6174 364 6180
subst 6160 6163 6161 6171 6181
subst 6160 6161 5964 6162 6182
* 1 512
= 3999 6184
= 563 1
+ 127 51
= 1657 2677
spec 15 127 1027
spec 6188 51 6189
= 1 6113
= 6113 1
+ 127 0
s 6193
+ 364 0
s 6195
= 6196 193
add0 127
law 6198
refl 6194
law 6200
subst 6197 6193 127 6199 6201
addS 127 0
law 6203
subst 6192 6194 561 6202 6204
refl 6187
law 6206
subst 6191 6187 561 6205 6207
subst 6186 6187 6157 6190 6208
refl 3968
law 6210
subst 6185 561 6157 6209 6211
subst 6156 6158 5964 6183 6212
refl 3969
law 6214
subst 6155 3968 5964 6213 6215
subst 6096 6137 6097 6154 6216
subst 6096 6097 5965 6136 6217
refl 6093
law 6219
subst 6095 3969 5965 6218 6220
= 5818 4005
spec 2033 1 2034
refl 5814
law 6224
subst 6222 8 13 6223 6225
subst 5963 6093 5966 6221 6226
subst 5963 5966 5855 6092 6227
refl 5815
law 6229
subst 5962 5814 5855 6228 6230
subst 5850 5856 5848 5961 6231
subst 5849 5815 5848 6232 6230
+ 5845 5973
+ 5860 127
+ 5859 6235
+ 17 6236
+ 6237 5976
= 6238 1
+ 2741 5844
+ 5840 6240
+ 1 6241
+ 5 6242
+ 761 6236
+ 5858 6244
+ 5 6245
+ 17 6246
= 6247 1
+ 5 6241
+ 1 6249
+ 17 6245
+ 5 6251
= 6252 8
= 6251 1
+ 5 6240
+ 5840 6255
+ 17 6244
+ 5858 6257
= 6258 5878
+ 17 5885
+ 761 25
= 6260 6261
+ 5 113
= 5913 6263
all 6264
spec 34 5 1027
spec 6265 2741 6266
spec 6262 5844 6267
refl 6256
law 6269
subst 6259 6255 5846 6268 6270
+ 17 5878
+ 5858 25
= 6272 6273
spec 6265 5840 6266
spec 6274 6240 6275
subst 6254 6256 5847 6271 6276
refl 6250
law 6278
subst 6253 6249 5847 6277 6279
spec 6265 1 6266
spec 32 6241 6281
subst 6248 6250 5848 6280 6282
+ 5844 5973
+ 5 6284
+ 6236 5976
+ 17 6286
= 6287 25
= 6286 1
+ 2741 5843
+ 5840 6290
+ 1 6291
+ 5841 6292
+ 761 6235
+ 5858 6294
+ 5 6295
+ 5859 6296
= 6297 1
+ 5841 6291
+ 1 6299
+ 5859 6295
+ 5 6301
= 6302 8
= 6301 1
+ 5841 6290
+ 5840 6305
+ 5859 6294
+ 5858 6307
= 6308 5878
+ 5859 5885
+ 5859 1
+ 761 6311
= 6310 6312
+ 5898 1
+ 5 6314
= 5901 6315
all 6316
spec 34 5841 1027
spec 6317 2741 6318
spec 6313 5843 6319
refl 6306
law 6321
subst 6309 6305 6240 6320 6322
+ 5859 5878
+ 5858 6311
= 6324 6325
spec 6317 5840 6318
spec 6326 6290 6327
subst 6304 6306 6241 6323 6328
refl 6300
law 6330
subst 6303 6299 6241 6329 6331
+ 5859 8
+ 5 6311
= 6333 6334
spec 6317 1 6318
spec 6335 6291 6336
subst 6298 6300 6242 6332 6337
+ 5843 5973
+ 5841 6339
+ 6235 5976
+ 5859 6341
= 6342 6311
= 6341 1
+ 2741 112
+ 5840 6345
+ 1 6346
+ 5842 6347
+ 761 127
+ 5858 6349
+ 5 6350
+ 5860 6351
= 6352 1
+ 5842 6346
+ 1 6354
+ 5860 6350
+ 5 6356
= 6357 8
= 6356 1
+ 5842 6345
+ 5840 6360
+ 5860 6349
+ 5858 6362
= 6363 5878
+ 5860 5885
+ 761 5894
= 6365 6366
* 112 519
+ 6368 8
+ 6368 1
+ 5 6370
= 6369 6371
all 6372
spec 34 5842 1027
spec 6373 2741 6374
spec 6367 112 6375
refl 6361
law 6377
subst 6364 6360 6290 6376 6378
+ 5860 5878
+ 5858 5894
= 6380 6381
spec 6373 5840 6374
spec 6382 6345 6383
subst 6359 6361 6291 6379 6384
refl 6355
law 6386
subst 6358 6354 6291 6385 6387
+ 5860 8
+ 5 5894
= 6389 6390
spec 6373 1 6374
spec 6391 6346 6392
subst 6353 6355 6292 6388 6393
+ 112 5973
+ 5842 6395
+ 127 5976
+ 5860 6397
= 6398 5894
= 6397 1
+ 112 5972
+ 1 6401
+ 127 5975
+ 5 6403
= 6404 8
= 6403 1
+ 112 2741
+ 5840 6407
+ 127 761
+ 5858 6409
= 6410 5878
= 128 2674
spec 15 112 1027
spec 6412 2741 6413
refl 6408
law 6415
subst 6411 6407 6345 6414 6416
+ 127 5878
+ 5858 128
= 6418 6419
+ 364 8
+ 5 1657
= 6421 6422
all 6423
spec 34 112 1027
spec 6424 5840 6425
spec 6420 2741 6426
subst 6406 6408 6346 6417 6427
refl 6402
law 6429
subst 6405 6401 6346 6428 6430
+ 127 8
+ 5 128
= 6432 6433
spec 6424 1 6425
spec 6434 5972 6435
subst 6400 6402 6347 6431 6436
refl 6396
law 6438
subst 6399 6395 6347 6437 6439
+ 6235 1
+ 5860 128
= 6441 6442
+ 6368 5
+ 6444 1
= 6445 6369
all 6446
spec 23 5842 1027
spec 6447 112 6448
spec 6443 5973 6449
subst 6344 6396 6348 6440 6450
subst 6344 6348 6292 6394 6451
refl 6340
law 6453
subst 6343 6339 6292 6452 6454
+ 6236 1
+ 5859 6441
= 6456 6457
spec 5903 5843 5904
spec 6458 5973 6459
subst 6289 6340 6293 6455 6460
subst 6289 6293 6242 6338 6461
refl 6285
law 6463
subst 6288 6284 6242 6462 6464
+ 6237 1
+ 17 6456
= 6466 6467
spec 5915 5844 5916
spec 6468 5973 6469
subst 6239 6285 6243 6465 6470
subst 6239 6243 5848 6283 6471
+ 5845 4618
+ 6237 5831
= 6474 6466
= 5831 1
* 5965 1
* 5969 5
= 6478 1
* 5964 1
+ 55 6480
* 5968 5
+ 742 6482
= 6483 1
+ 1 6480
+ 5 6482
= 6486 8
= 6482 1
* 5839 1
+ 6489 2268
* 5857 5
+ 6491 1134
= 6492 1
+ 5840 2268
+ 5858 1134
= 6495 5878
* 512 1
= 6497 6184
spec 66 364 1027
spec 6498 1 6499
refl 6494
law 6501
subst 6496 2268 2741 6500 6502
+ 1 1134
= 6492 6504
= 6491 1
* 127 2741
* 364 761
= 6508 1
* 1239 364
* 5842 1
* 5 2268
= 6511 6512
spec 86 1 1027
spec 85 127 6514
spec 6513 364 6515
* 1045 364
* 1095 512
= 6518 6184
= 2268 2741
spec 66 127 1027
spec 6520 1 6521
refl 6517
law 6523
subst 6519 1045 1239 6522 6524
= 1 6518
* 1095 1
* 364 59
= 6527 6528
* 1134 1
* 512 59
= 6530 6531
all 6532
spec 86 127 1027
spec 6533 1 6534
spec 6529 364 6535
subst 6526 6517 6507 6536 6524
subst 6509 6517 6510 6525 6537
subst 6509 6510 5840 6516 6538
* 127 2268
* 364 1134
= 6541 2268
refl 6540
law 6543
subst 6542 2268 2741 6500 6544
* 5857 1
* 364 6497
= 6546 6547
spec 6533 364 6534
spec 6548 1 6549
subst 6506 6540 6507 6545 6550
subst 6506 6507 5840 6539 6551
refl 6490
law 6553
subst 6505 6489 5840 6552 6554
subst 6493 6494 5972 6503 6555
* 5968 1
+ 6546 6497
= 6557 6558
* 6128 1
* 5897 1
+ 6561 59
= 6560 6562
all 6563
spec 80 5839 1027
spec 6564 364 6565
spec 6559 1 6566
subst 6488 6490 5972 6556 6567
refl 6485
law 6569
subst 6487 6480 5972 6568 6570
+ 1 6482
= 6483 6572
spec 56 1 1027
refl 6481
law 6575
subst 6573 55 1 6574 6576
subst 6484 6485 5973 6571 6577
* 5969 1
+ 55 6557
= 6579 6580
spec 6178 5964 6179
spec 6581 1 6582
subst 6479 6481 5973 6578 6583
= 5831 64
subst 6585 3969 5965 6218 5834
subst 6476 6477 5973 6584 6586
refl 6473
law 6588
subst 6475 4618 5973 6587 6589
+ 1 5831
= 5837 6591
= 5828 1
= 5828 2674
= 5827 1
= 5827 70
refl 5821
law 6597
subst 6596 3969 5965 6218 6598
subst 6595 5999 5852 6044 6599
refl 5822
law 6601
subst 6594 5821 5852 6600 6602
subst 6593 5881 5845 5919 6603
+ 5822 4618
refl 6605
law 6606
subst 6592 5822 5845 6604 6607
subst 5838 6473 6234 6590 6608
subst 5838 6234 5848 6472 6609
subst 5838 5848 5815 6233 6610
subst 5830 4618 17 5836 6611
subst 5820 5822 512 5826 6612
mp 5816 5817 6613
intro 6614
mp 5813 1027 6615
intro 6616
gen 6617
mp 5807 1027 6618
intro 6619
dne 6620
mp 5804 1027 6621
intro 6622
gen 6623
mp 465 5799 6624
intro 6625
dne 6626
mp 479 5793 6627
intro 6628
intro 6629
intro 6630
gen 6631
gen 6632
gen 6633
gen 6634
gen 6635
mp 489 5786 6636
intro 6637
* 666 870
+ 112 6639
= 6640 1
* 5 112
* 1 6642
* 1 1891
* 112 112
* 17 6645
* 1 6646
+ 17 1891
+ 5 6648
+ 6647 6649
+ 6644 6650
+ 6643 6651
+ 64 6652
* 5 870
+ 6654 112
* 6655 561
+ 6656 17
= 1 6657
= 6657 1
+ 6647 6648
+ 6644 6660
+ 6643 6661
+ 64 6662
+ 6663 5
* 17 127
* 5 6665
* 112 127
* 5 6667
* 127 127
* 112 6669
* 5 6670
+ 112 6667
+ 6671 6672
+ 6668 6673
+ 6666 6674
+ 1879 6675
+ 6676 17
= 6677 1
+ 6662 5
+ 64 6679
+ 6675 17
+ 1879 6681
= 6682 1890
= 6681 1
+ 6661 5
+ 6643 6685
+ 6674 17
+ 6666 6687
+ 6666 1
= 6688 6689
= 6687 1
+ 6660 5
+ 6644 6692
+ 6673 17
+ 6668 6694
+ 6668 1
= 6695 6696
= 6694 1
+ 6648 5
+ 6647 6699
+ 6672 17
+ 6671 6701
+ 6671 1
= 6702 6703
= 6701 1
+ 5 1891
+ 17 6706
+ 112 25
+ 17 113
= 6708 6709
all 6434
spec 34 17 1027
spec 6711 5 6712
spec 6710 1891 6713
+ 1891 5
+ 17 6715
+ 6667 17
+ 112 6717
= 6718 113
+ 6667 1
+ 1 6667
= 6720 6721
spec 15 1891 1027
spec 6722 5 6723
refl 6716
law 6725
subst 6719 6715 6706 6724 6726
+ 6672 1
+ 112 6720
= 6728 6729
+ 1959 1
= 6731 6432
all 6732
spec 23 17 1027
spec 6733 1891 6734
spec 6730 5 6735
subst 6705 6716 6707 6727 6736
subst 6705 6707 6649 6714 6737
refl 6700
law 6739
subst 6704 6699 6649 6738 6740
+ 6673 1
+ 6671 6728
= 6742 6743
* 364 364
* 127 6745
* 17 6746
+ 6747 5
+ 6748 1
+ 6747 8
= 6749 6750
all 6751
spec 23 6647 1027
spec 6752 6648 6753
spec 6744 5 6754
subst 6698 6700 6650 6741 6755
refl 6693
law 6757
subst 6697 6692 6650 6756 6758
+ 6674 1
+ 6668 6742
= 6760 6761
* 17 5839
+ 6763 5
+ 6764 1
+ 6763 8
= 6765 6766
all 6767
spec 23 6644 1027
spec 6768 6660 6769
spec 6762 5 6770
subst 6691 6693 6651 6759 6771
refl 6686
law 6773
subst 6690 6685 6651 6772 6774
+ 6675 1
+ 6666 6760
= 6776 6777
* 112 364
* 17 6779
+ 6780 5
+ 6781 1
+ 6780 8
= 6782 6783
all 6784
spec 23 6643 1027
spec 6785 6661 6786
spec 6778 5 6787
subst 6684 6686 6652 6775 6788
refl 6680
law 6790
subst 6683 6679 6652 6789 6791
+ 6676 1
+ 1879 6776
= 6793 6794
+ 6715 1
+ 1891 8
= 6796 6797
all 6798
spec 23 64 1027
spec 6799 6662 6800
spec 6795 5 6801
subst 6678 6680 6653 6792 6802
= 6657 42
= 6656 1
+ 6644 17
+ 64 6806
+ 51 112
* 6807 6808
+ 6668 112
+ 1879 6810
* 6811 6157
= 6812 1
+ 64 6643
+ 6814 6661
+ 1879 6666
+ 6816 1
+ 1879 6689
= 6817 6818
spec 6799 6643 6800
spec 6819 6661 6820
* 64 6808
* 6806 6808
+ 6822 6823
* 1879 6157
* 6810 6157
+ 6825 6826
= 6827 1
+ 6814 6823
+ 6816 6826
= 6830 6817
= 6826 1
+ 6644 6647
+ 6833 6648
+ 6668 6671
+ 6835 1
+ 6668 6703
= 6836 6837
spec 6768 6647 6769
spec 6838 6648 6839
* 6644 6808
* 17 6808
+ 6841 6842
* 6668 6157
* 112 6157
+ 6844 6845
= 6846 1
+ 6833 6842
+ 6835 6845
= 6849 6836
= 6845 1
+ 2002 1891
+ 2004 6667
= 6853 6721
refl 6852
law 6855
subst 6854 2002 17 2013 6856
spec 2020 112 2026
subst 6851 6852 6648 6857 6858
refl 6848
law 6860
subst 6850 6842 6648 6859 6861
+ 1 6845
= 6846 6863
= 6844 1
* 6644 51
* 6644 112
+ 6866 6867
* 6668 51
* 6668 127
+ 6869 6870
= 6871 1
+ 6644 6867
+ 6668 6870
= 6874 6696
= 6870 1
* 1891 112
* 1 6877
* 6667 127
* 5 6879
= 6880 59
* 6667 1
* 112 1045
= 6882 6883
* 879 1
* 127 59
= 6885 6886
all 6887
spec 86 17 1027
spec 6888 112 6889
spec 6884 112 6890
refl 6878
law 6892
subst 6881 6877 6646 6891 6893
* 6668 1
* 5 6882
= 6895 6896
spec 85 1891 6514
spec 6897 112 6898
subst 6876 6878 6647 6894 6899
refl 6873
law 6901
subst 6875 6867 6647 6900 6902
+ 1 6870
= 6871 6904
spec 53 6644 1027
refl 6868
law 6907
subst 6905 6866 6644 6906 6908
subst 6872 6873 6833 6903 6909
* 6668 216
+ 6869 6895
= 6911 6912
* 6763 8
* 6763 5
* 6763 1
+ 6915 6916
= 6914 6917
all 6918
spec 74 6644 1027
spec 6919 51 6920
spec 6913 112 6921
subst 6865 6868 6833 6910 6922
refl 6843
law 6924
subst 6864 6841 6833 6923 6925
subst 6847 6848 6834 6862 6926
* 6810 1
+ 6895 238
= 6928 6929
* 6764 1
+ 6916 59
= 6931 6932
all 6933
spec 80 6644 1027
spec 6934 17 6935
spec 6930 6808 6936
subst 6832 6843 6834 6927 6937
subst 6832 6834 6661 6840 6938
refl 6829
law 6940
subst 6831 6823 6661 6939 6941
+ 1 6826
= 6827 6943
= 6825 1
* 64 51
* 64 112
+ 6946 6947
* 1879 51
* 1879 127
+ 6949 6950
= 6951 1
+ 64 6947
+ 1879 6950
= 6954 1890
* 1879 1
* 5 70
= 6956 6957
spec 85 5 6514
spec 6958 112 6959
refl 6953
law 6961
subst 6955 6947 6643 6960 6962
+ 1 6950
= 6951 6964
spec 53 64 1027
refl 6948
law 6967
subst 6965 6946 64 6966 6968
subst 6952 6953 6814 6963 6969
* 1879 216
+ 6949 6956
= 6971 6972
* 1891 8
* 1891 5
* 1891 1
+ 6975 6976
= 6974 6977
all 6978
spec 74 64 1027
spec 6979 51 6980
spec 6973 112 6981
subst 6945 6948 6814 6970 6982
refl 6824
law 6984
subst 6944 6822 6814 6983 6985
subst 6828 6829 6815 6942 6986
* 6811 1
+ 6956 6928
= 6988 6989
* 6715 1
+ 6976 59
= 6991 6992
all 6993
spec 80 64 1027
spec 6994 6806 6995
spec 6990 6808 6996
subst 6813 6824 6815 6987 6997
subst 6813 6815 6663 6821 6998
* 6807 283
* 6811 561
= 7001 6988
+ 112 51
spec 6412 51 6413
= 1 6187
= 6187 1
+ 112 0
s 7007
= 6194 193
add0 112
law 7010
refl 7008
law 7012
subst 7009 7007 112 7011 7013
addS 112 0
law 7015
subst 7006 7008 283 7014 7016
refl 7003
law 7018
subst 7005 7003 283 7017 7019
subst 1872 7003 6808 7004 7020
refl 7000
law 7022
subst 7002 283 6808 7021 7023
* 1 561
= 6656 7025
= 6655 1
+ 64 6644
+ 7028 17
+ 1879 6668
+ 7030 1
+ 1879 6696
= 7031 7032
spec 6799 6644 6800
spec 7033 17 7034
= 6655 1998
= 6654 1
* 1 6706
* 5 25
+ 1879 59
= 7039 7040
spec 73 5 6062
spec 7041 1891 7042
= 6654 59
= 870 1
= 870 42
spec 1240 17 1241
refl 445
law 7048
subst 7046 348 1891 7047 7049
subst 7045 6715 6706 6724 7050
refl 448
law 7052
subst 7044 445 6706 7051 7053
subst 7037 7038 7028 7043 7054
refl 449
law 7056
subst 7036 448 7028 7055 7057
subst 7027 7029 6807 7035 7058
refl 450
law 7060
subst 7026 449 6807 7059 7061
subst 6805 7000 6809 7024 7062
subst 6805 6809 6663 6999 7063
refl 451
law 7065
subst 6804 450 6663 7064 7066
subst 6659 6664 6653 6803 7067
subst 6658 451 6653 7068 7066
+ 6647 6706
+ 6644 7070
+ 6643 7071
+ 64 7072
+ 17 7073
+ 17 6667
+ 6671 7075
+ 6668 7076
+ 6666 7077
+ 1879 7078
+ 112 7079
= 7080 1
+ 17 7072
+ 64 7082
+ 112 7078
+ 1879 7084
= 7085 1890
= 7084 1
+ 17 7071
+ 6643 7088
+ 112 7077
+ 6666 7090
= 7091 6689
= 7090 1
+ 17 7070
+ 6644 7094
+ 112 7076
+ 6668 7096
= 7097 6696
= 7096 1
+ 6647 6707
+ 112 7075
+ 6671 7101
= 7102 6703
refl 7100
law 7104
subst 7103 6707 6649 6714 7105
+ 112 6703
+ 6671 113
= 7107 7108
spec 6711 6647 6712
spec 7109 6706 7110
subst 7099 7100 6650 7106 7111
refl 7095
law 7113
subst 7098 7094 6650 7112 7114
+ 112 6696
+ 6668 113
= 7116 7117
spec 6711 6644 6712
spec 7118 7070 7119
subst 7093 7095 6651 7115 7120
refl 7089
law 7122
subst 7092 7088 6651 7121 7123
+ 112 6689
+ 6666 113
= 7125 7126
spec 6711 6643 6712
spec 7127 7071 7128
subst 7087 7089 6652 7124 7129
refl 7083
law 7131
subst 7086 7082 6652 7130 7132
+ 112 1890
+ 1879 113
= 7134 7135
spec 6711 64 6712
spec 7136 7072 7137
subst 7081 7083 6653 7133 7138
= 6640 113
= 6639 1
+ 1 1237
+ 51 7142
* 7143 6706
* 5 127
+ 5 7145
+ 51 7146
* 7147 7075
= 7148 1
+ 6643 6833
+ 64 7150
+ 6706 7151
+ 6666 6835
+ 1879 7153
+ 7075 7154
= 7155 1
+ 6647 1891
+ 6644 7157
+ 6643 7158
+ 64 7159
+ 5 7160
+ 6671 6667
+ 6668 7162
+ 6666 7163
+ 1879 7164
+ 17 7165
= 7166 1
+ 5 7159
+ 64 7168
+ 17 7164
+ 1879 7170
= 7171 1890
= 7170 1
+ 5 7158
+ 6643 7174
+ 17 7163
+ 6666 7176
= 7177 6689
= 7176 1
+ 5 7157
+ 6644 7180
+ 17 7162
+ 6668 7182
= 7183 6696
+ 17 6703
+ 6671 25
= 7185 7186
spec 6265 6647 6266
spec 7187 1891 7188
refl 7181
law 7190
subst 7184 7180 7070 7189 7191
+ 17 6696
+ 6668 25
= 7193 7194
spec 6265 6644 6266
spec 7195 7157 7196
subst 7179 7181 7071 7192 7197
refl 7175
law 7199
subst 7178 7174 7071 7198 7200
+ 17 6689
+ 6666 25
= 7202 7203
spec 6265 6643 6266
spec 7204 7158 7205
subst 7173 7175 7072 7201 7206
refl 7169
law 7208
subst 7172 7168 7072 7207 7209
+ 17 1890
+ 1879 25
= 7211 7212
spec 6265 64 6266
spec 7213 7159 7214
subst 7167 7169 7073 7210 7215
+ 1891 7151
+ 5 7217
+ 6667 7154
+ 17 7219
= 7220 25
= 7219 1
+ 1891 7150
+ 64 7223
+ 6667 7153
+ 1879 7225
= 7226 1890
= 7225 1
+ 1891 6833
+ 6643 7229
+ 6667 6835
+ 6666 7231
= 7232 6689
= 7231 1
+ 1891 6647
+ 6644 7235
+ 6667 6671
+ 6668 7237
= 7238 6696
spec 6722 6647 6723
refl 7236
law 7241
subst 7239 7235 7157 7240 7242
+ 6667 6696
+ 6668 6720
= 7244 7245
+ 5839 8
+ 5839 1
+ 5 7248
= 7247 7249
all 7250
spec 34 1891 1027
spec 7251 6644 7252
spec 7246 6647 7253
subst 7234 7236 7158 7243 7254
refl 7230
law 7256
subst 7233 7229 7158 7255 7257
+ 6667 6689
+ 6666 6720
= 7259 7260
spec 7251 6643 7252
spec 7261 6833 7262
subst 7228 7230 7159 7258 7263
refl 7224
law 7265
subst 7227 7223 7159 7264 7266
+ 6667 1890
+ 1879 6720
= 7268 7269
spec 7251 64 7252
spec 7270 7150 7271
subst 7222 7224 7160 7267 7272
refl 7218
law 7274
subst 7221 7217 7160 7273 7275
+ 7075 1
+ 17 6720
= 7277 7278
spec 5915 1891 5916
spec 7279 7151 7280
subst 7156 7218 7161 7276 7281
subst 7156 7161 7073 7216 7282
* 51 6706
* 7142 6706
+ 7284 7285
* 51 7075
* 7146 7075
+ 7287 7288
= 7289 1
+ 6706 7285
+ 7075 7288
= 7292 7277
= 7288 1
+ 6643 6647
+ 7028 7295
+ 6666 6671
+ 7030 7297
= 7298 1
+ 6644 7295
+ 64 7300
+ 6668 7297
+ 1879 7302
= 7303 1890
+ 6668 6689
+ 6666 6696
= 7305 7306
+ 6763 1
+ 5 7308
= 6766 7309
all 7310
spec 34 6644 1027
spec 7311 6643 7312
spec 7307 6647 7313
refl 7301
law 7315
subst 7304 7300 7150 7314 7316
spec 7033 7295 7034
subst 7299 7301 7151 7317 7318
* 1237 6706
+ 7038 7320
* 5 7075
* 7145 7075
+ 7322 7323
= 7324 1
+ 7028 7320
+ 7030 7323
= 7327 7031
= 7323 1
* 1237 5
* 1237 1891
+ 7330 7331
* 7145 17
* 7145 6667
+ 7333 7334
= 7335 1
+ 6643 7331
+ 6666 7334
= 7338 6689
= 7334 1
* 112 1891
* 1 7341
* 127 6667
* 5 7343
= 7344 59
= 7343 1
* 348 112
* 869 127
= 7348 1239
refl 7347
law 7350
subst 7349 348 1891 7047 7351
= 1 7348
* 869 1
* 127 238
= 7354 7355
all 6529
spec 86 112 1027
spec 7357 17 7358
spec 7356 112 7359
subst 7353 7347 7341 7360 7351
subst 7346 7347 6877 7352 7361
subst 7346 6877 6646 6891 7362
refl 7342
law 7364
subst 7345 7341 6646 7363 7365
* 7145 1
* 5 1045
= 7367 7368
spec 85 112 6514
spec 7369 1891 7370
subst 7340 7342 6647 7366 7371
refl 7337
law 7373
subst 7339 7331 6647 7372 7374
+ 1 7334
= 7335 7376
= 7333 1
* 1 148
* 5 146
= 7380 59
spec 1240 5 1241
refl 7379
law 7383
subst 7381 148 6642 7382 7384
spec 7369 5 7370
subst 7378 7379 6643 7385 7386
refl 7332
law 7388
subst 7377 7330 6643 7387 7389
subst 7336 7337 7295 7375 7390
* 7145 25
+ 7333 7367
= 7392 7393
* 17 364
* 7395 8
* 7395 5
* 7395 1
+ 7397 7398
= 7396 7399
all 7400
spec 74 1237 1027
spec 7401 5 7402
spec 7394 1891 7403
subst 7329 7332 7295 7391 7404
refl 7326
law 7406
subst 7328 7320 7295 7405 7407
+ 1 7323
= 7324 7409
refl 7321
law 7411
subst 7410 7038 7028 7043 7412
subst 7325 7326 7296 7408 7413
* 7146 1
+ 59 7367
= 7415 7416
spec 79 1237 6088
spec 7417 6706 7418
subst 7294 7321 7296 7414 7419
subst 7294 7296 7151 7319 7420
refl 7291
law 7422
subst 7293 7285 7151 7421 7423
+ 1 7288
= 7289 7425
= 7287 1
* 51 1891
+ 742 7428
* 51 6667
+ 2986 7430
= 7431 1
+ 5 7428
+ 17 7430
= 7434 25
spec 56 1891 1027
refl 7433
law 7437
subst 7435 7428 1891 7436 7438
+ 1 7430
= 7431 7440
spec 56 5 1027
refl 7429
law 7443
subst 7441 742 5 7442 7444
subst 7432 7433 6706 7439 7445
* 51 25
+ 2986 55
= 7447 7448
* 51 8
+ 742 55
= 7450 7451
all 7452
spec 74 51 1027
spec 7453 5 7454
spec 7449 1891 7455
subst 7427 7429 6706 7446 7456
refl 7286
law 7458
subst 7426 7284 6706 7457 7459
subst 7290 7291 7152 7424 7460
* 7147 1
+ 55 7415
= 7462 7463
spec 6178 7142 6179
spec 7464 6706 7465
subst 7149 7286 7152 7461 7466
subst 7149 7152 7073 7283 7467
* 7143 445
* 7147 870
= 7470 7462
refl 7469
law 7472
subst 7471 445 6706 7051 7473
* 1 870
= 6639 7475
= 666 1
+ 7142 51
+ 7146 51
= 7479 1
+ 51 1237
+ 1 7481
+ 5 216
+ 51 8
= 7483 7484
spec 34 1 1027
spec 33 51 7486
spec 7485 1237 7487
+ 1237 51
+ 1 7489
+ 7145 51
+ 5 7491
= 7492 8
+ 7145 1
+ 1 7145
= 7494 7495
spec 15 1237 1027
spec 7496 51 7497
refl 7490
law 7499
subst 7493 7489 7481 7498 7500
+ 7146 1
+ 5 7494
= 7502 7503
spec 22 1237 5958
spec 7504 51 7505
subst 7480 7490 7482 7501 7506
subst 7480 7482 7143 7488 7507
s 7142
= 1 7479
+ 7142 0
s 7511
+ 7146 0
s 7513
= 7514 193
add0 7142
law 7516
refl 7512
law 7518
subst 7515 7511 7142 7517 7519
addS 7142 0
law 7521
subst 7480 7512 7509 7520 7522
refl 7478
law 7524
subst 7510 7478 7509 7523 7525
= 666 193
= 568 1
* 6808 1
* 6157 5
= 7530 1
+ 55 238
+ 742 879
= 7533 1
+ 1 238
+ 5 879
= 7536 8
refl 7535
law 7538
subst 7537 238 1237 1242 7539
+ 1 879
= 7533 7541
refl 7532
law 7543
subst 7542 55 1 6574 7544
subst 7534 7535 7142 7540 7545
* 6157 1
+ 55 1045
= 7547 7548
spec 6178 112 6179
spec 7549 1 7550
subst 7531 7532 7142 7546 7551
= 568 64
refl 288
law 7554
subst 7553 283 6808 7021 7555
subst 7528 7529 7142 7552 7556
refl 444
law 7558
subst 7527 288 7142 7557 7559
subst 7477 7509 7478 7526 7560
subst 7477 7478 7143 7508 7561
refl 446
law 7563
subst 7476 444 7143 7562 7564
subst 7141 7469 7144 7474 7565
subst 7141 7144 7073 7468 7566
refl 447
law 7568
subst 7140 446 7073 7567 7569
subst 6641 7074 6653 7139 7570
subst 6641 6653 451 7069 7571
gen 7572
gen 7573
gen 7574
gen 7575
mp 456 6638 7576
intro 7577
imp 423 5368
all 7579
imp 7580 89
all 7581
imp 7582 89
imp 204 7583
all 7584
spec 7584 1 1027
spec 92 1 1027
mp 92 7586 7587
intro 7588
imp 287 5368
all 7590
imp 7591 89
all 7592
imp 7593 89
imp 379 7594
imp 7584 7595
all 7596
= 7 0
imp 7598 89
all 7599
imp 7600 89
imp 7601 434
all 7602
imp 7603 89
all 7604
imp 7605 89
imp 97 7606
ind 7584
s 2566
* 7609 1
* 303 0
s 7611
= 7610 7612
imp 7613 89
all 7614
imp 7615 89
imp 7601 7616
all 7617
spec 7604 0 1027
spec 181 1 1027
imp 97 186
imp 760 7621
= 665 17
imp 7623 89
all 7624
imp 7625 89
imp 108 1805
imp 7626 7627
all 7628
spec 125 193 1027
spec 7629 0 7630
spec 7622 1 7631
mp 7601 7632 1027
mp 97 7633 1327
mp 180 7620 7634
intro 7635
dne 7636
intro 7637
gen 7638
mp 7618 7619 7639
intro 7640
intro 7641
mp 7607 7608 7642
spec 4577 5 4578
mp 102 7644 4580
mp 379 7645 1027
mp 204 1027 7646
* 4000 17
s 7648
= 5378 7649
imp 7650 89
all 7651
imp 7652 89
imp 2904 7653
all 7654
imp 7655 89
all 7656
imp 7657 89
* 384 5
= 7659 5575
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
= 169 112
imp 7666 89
all 7667
imp 7668 89
* 514 5
= 7670 5586
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 902 7677
imp 1650 7678
imp 3998 7679
imp 1076 7680
imp 2556 4044
imp 229 7682
all 7683
* 685 5
s 5618
= 7685 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 379 7693
imp 4133 7694
imp 7684 7695
imp 1115 7696
all 7697
= 216 519
imp 7699 89
all 7700
imp 7701 89
= 59 690
imp 7703 89
all 7704
imp 7705 89
imp 363 7706
imp 229 7707
all 7708
* 3281 5
* 4225 1
s 7711
= 7710 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 379 7719
imp 375 7720
imp 7709 7721
imp 7702 7722
all 7723
all 7724
spec 400 112 1027
spec 7725 17 7726
spec 7698 17 7727
spec 7681 5 7728
mp 359 7729 1027
mp 371 7730 1027
mp 1646 7731 1686
mp 7669 7732 1027
* 5726 17
s 7734
= 5754 7735
imp 7736 89
all 7737
imp 7738 89
imp 2919 7739
all 7740
imp 7741 89
all 7742
imp 7743 89
= 7 1742
imp 7745 89
all 7746
imp 7747 89
* 4325 1
* 4356 17
s 7750
= 7749 7751
imp 7752 89
all 7753
imp 7754 89
imp 7748 7755
all 7756
imp 7757 89
all 7758
imp 7759 89
* 127 7735
+ 7761 17
* 5726 7762
s 7763
= 5754 7764
imp 7765 89
all 7766
imp 7767 89
imp 2919 7768
all 7769
* 17 5575
+ 7771 1
spec 7758 7772 1027
* 3281 1
= 7774 5
imp 7775 89
all 7776
imp 7777 89
s 5831
* 5427 7779
* 112 7779
+ 7781 5
* 4000 7782
s 7783
= 1 7764
* 5726 1
s 7786
* 127 7787
+ 7788 1
* 5726 7789
s 7790
* 5728 7787
= 7791 7792
* 4356 1
s 7794
* 5 7795
+ 7796 1
* 4356 7797
s 7798
* 4356 5
s 7800
* 7801 7795
= 7799 7802
all 7803
spec 411 4000 1027
spec 7804 112 7805
spec 7793 5 7806
refl 7784
law 7808
subst 7785 7784 7780 7807 7809
imp 1272 89
* 5728 7735
= 5754 7812
imp 7813 89
all 7814
imp 7815 89
* 4356 364
s 7817
= 7774 7818
imp 7819 89
all 7820
imp 7821 89
* 7818 5
= 7774 7823
imp 7824 89
all 7825
imp 7826 89
imp 7822 7827
= 5678 17
imp 7829 89
all 7830
imp 7831 89
= 5678 69
imp 7833 89
all 7834
imp 7835 89
imp 7832 7836
all 7837
* 193 512
s 7839
spec 249 7840 1027
spec 7838 5427 7841
spec 7828 7779 7842
= 7749 7818
imp 7844 89
all 7845
imp 7846 89
imp 1080 7847
spec 7848 1 1027
spec 209 127 5318
spec 252 1 1027
spec 251 127 7851
mp 2919 7852 1027
mp 3317 7850 7853
mp 7811 7854 1027
mp 878 7849 7855
mp 5758 7843 7856
mp 7816 1027 7857
intro 7858
* 4356 112
s 7860
* 7818 7861
= 7749 7862
imp 7863 89
all 7864
imp 7865 89
subst 1576 1 127 1027 1585
* 1742 690
s 7868
* 7869 1
= 7870 5
imp 7871 89
all 7872
imp 7873 89
* 7779 5427
= 1 7812
* 5728 1
* 1 5728
= 7877 7878
spec 66 5427 1027
spec 7879 7779 7880
refl 7780
law 7882
subst 7876 7780 7875 7881 7883
* 563 519
s 7885
* 7886 1
= 7887 7735
imp 7888 89
all 7889
imp 7890 89
= 7870 7861
imp 7892 89
all 7893
imp 7894 89
* 7861 5
= 7870 7896
imp 7897 89
all 7898
imp 7899 89
imp 7895 7900
* 2177 1471
s 7902
* 7903 1
= 7904 17
imp 7905 89
all 7906
imp 7907 89
= 7904 69
imp 7909 89
all 7910
imp 7911 89
imp 7908 7912
all 7913
* 561 512
s 7915
spec 249 7916 1027
spec 7914 7779 7917
spec 7901 5427 7918
* 7916 17
= 7920 7779
spec 7889 17 1027
mp 7921 7922 1027
intro 7923
mp 7891 7919 7924
subst 7874 7875 7780 7884 7925
subst 7866 127 1 7867 7926
mp 7816 1027 7927
intro 7928
mp 7811 7859 7929
intro 7930
dne 7931
subst 7778 7780 7784 7810 7932
intro 7933
gen 7934
mp 7770 7773 7935
intro 7936
mp 7760 1027 7937
intro 7938
gen 7939
mp 7662 1027 7940
intro 7941
dne 7942
mp 7744 1027 7943
intro 7944
gen 7945
mp 7665 7733 7946
intro 7947
dne 7948
mp 7658 1027 7949
intro 7950
gen 7951
mp 7582 7647 7952
intro 7953
dne 7954
intro 7955
intro 7956
gen 7957
mp 7597 7643 7958
mp 7585 7589 7959
intro 7960
intro 7961
gen 7962
gen 7963
mp 443 7578 7964
intro 7965
s 148
* 17 7967
+ 7968 5
* 112 7969
s 7970
= 7971 1
* 17 17
* 5 7973
* 1 7974
+ 1286 1879
+ 7975 7976
+ 51 7977
s 348
* 7979 7967
= 1 7980
= 7980 1
+ 51 1879
+ 51 1286
* 7983 7984
+ 51 1891
+ 51 6642
* 7986 7987
= 7988 1
+ 7975 1879
+ 7984 7990
* 5 6646
+ 7992 1891
+ 7987 7993
= 7994 1
+ 1286 7990
+ 51 7996
+ 6642 7993
+ 51 7998
= 7999 216
+ 7992 1
+ 6642 8001
+ 6642 1
+ 7992 8003
= 8002 8004
+ 6665 8
+ 6665 1
+ 5 8007
= 8006 8008
all 8009
spec 34 1286 1027
spec 8010 7975 8011
spec 8005 1879 8012
refl 7997
law 8014
subst 8000 7996 7977 8013 8015
+ 7987 1
+ 51 8003
= 8017 8018
+ 1992 1
= 8020 7484
all 8021
spec 23 51 1027
spec 8022 1286 8023
spec 8019 7990 8024
subst 7995 7997 7978 8016 8025
* 51 7984
* 1879 7984
+ 8027 8028
* 51 7987
* 1891 7987
+ 8030 8031
= 8032 1
+ 7984 8028
+ 7987 8031
= 8035 8017
= 8031 1
+ 1879 7975
spec 1894 7975 1895
* 1879 1286
+ 6949 8040
* 1891 51
* 1891 6642
+ 8042 8043
= 8044 1
+ 1879 8040
+ 1891 8043
= 8047 1892
= 8043 1
* 1 7973
* 5 8050
* 5 6645
* 17 8052
= 8053 1
* 64 7973
spec 6958 7973 6959
* 59 7973
* 69 6645
* 1 6645
= 8058 8059
= 70 1286
spec 66 5 1027
spec 8061 1 8062
refl 8057
law 8064
subst 8060 59 64 8063 8065
= 1 8058
* 148 1
* 112 59
= 8068 8069
all 8070
spec 86 5 1027
spec 8071 1 8072
spec 84 7973 8073
subst 8067 8057 8051 8074 8065
subst 8054 8057 8055 8066 8075
subst 8054 8055 7975 8056 8076
* 17 1286
* 5 8078
* 112 6642
* 17 8080
= 8081 70
= 8080 1
* 1286 17
* 6642 1
* 5 238
= 8085 8086
spec 85 17 6514
spec 8087 17 8088
* 70 17
* 148 112
= 8091 1237
spec 1883 1 1884
refl 8090
law 8094
subst 8092 70 1286 8093 8095
= 1 8091
spec 6888 1 6889
spec 8070 17 8098
subst 8097 8090 8078 8099 8095
subst 8083 8090 8084 8096 8100
subst 8083 8084 8050 8089 8101
refl 8079
law 8103
subst 8082 8078 8050 8102 8104
* 17 238
= 6976 8106
spec 8071 17 8072
spec 8107 1286 8108
subst 8049 8079 8051 8105 8109
subst 8049 8051 7975 8077 8110
refl 8046
law 8112
subst 8048 8040 7975 8111 8113
+ 1 8043
= 8044 8115
spec 53 1879 1027
refl 8041
law 8118
subst 8116 6949 1879 8117 8119
subst 8045 8046 8038 8114 8120
* 1891 216
+ 8042 6976
= 8122 8123
* 6667 8
* 6667 5
+ 8126 6882
= 8125 8127
all 8128
spec 74 1879 1027
spec 8129 51 8130
spec 8124 1286 8131
subst 8037 8041 8038 8121 8132
subst 8037 8038 7990 8039 8133
refl 8034
law 8135
subst 8036 8028 7990 8134 8136
+ 1 8031
= 8032 8138
= 8030 1
* 51 51
* 51 1286
+ 8141 8142
* 51 6642
+ 8141 8144
= 8145 1
+ 51 8142
+ 51 8144
= 8148 216
spec 56 1286 1027
refl 8147
law 8151
subst 8149 8142 1286 8150 8152
+ 1 8144
= 8145 8154
spec 56 51 1027
refl 8143
law 8157
subst 8155 8141 51 8156 8158
subst 8146 8147 7984 8153 8159
* 51 216
+ 8141 55
= 8161 8162
spec 7453 51 7454
spec 8163 1286 8164
subst 8140 8143 7984 8160 8165
refl 8029
law 8167
subst 8139 8027 7984 8166 8168
subst 8033 8034 7991 8137 8169
* 7986 1
+ 55 6976
= 8171 8172
spec 6178 1879 6179
spec 8173 7984 8174
subst 7989 8029 7991 8170 8175
subst 7989 7991 7978 8026 8176
* 7983 402
* 7986 7967
= 8179 8171
= 7967 1
+ 1286 51
+ 1 6642
= 8003 8183
spec 15 1286 1027
spec 8184 51 8185
s 1286
+ 6642 51
= 1 8188
= 8188 1
+ 1286 0
s 8191
+ 6642 0
s 8193
= 8194 193
add0 1286
law 8196
refl 8192
law 8198
subst 8195 8191 1286 8197 8199
addS 1286 0
law 8201
subst 8190 8192 8187 8200 8202
refl 8182
law 8204
subst 8189 8182 8187 8203 8205
= 7967 193
refl 402
law 8208
subst 8207 70 1286 8093 8209
subst 8181 8187 8182 8206 8210
subst 8181 8182 7984 8186 8211
refl 8178
law 8213
subst 8180 402 7984 8212 8214
* 1 7967
= 7980 8216
= 7979 1
+ 1879 51
spec 1894 51 1895
s 1879
+ 1891 51
= 1 8222
= 8222 1
+ 1879 0
s 8225
+ 1891 0
s 8227
= 8228 193
add0 1879
law 8230
refl 8226
law 8232
subst 8229 8225 1879 8231 8233
addS 1879 0
law 8235
subst 8224 8226 8221 8234 8236
refl 8219
law 8238
subst 8223 8219 8221 8237 8239
= 7979 193
refl 407
law 8242
subst 8241 69 1879 1885 8243
subst 8218 8221 8219 8240 8244
subst 8218 8219 7983 8220 8245
refl 408
law 8247
subst 8217 407 7983 8246 8248
subst 7982 8178 7985 8215 8249
subst 7982 7985 7978 8177 8250
subst 7981 408 7978 8251 8248
+ 7977 51
+ 6642 1891
+ 7992 8254
+ 8255 51
= 8256 1
+ 51 7976
+ 7975 8258
+ 7992 216
+ 51 8001
= 8260 8261
* 17 6670
+ 8263 8
+ 8263 1
+ 5 8265
= 8264 8266
all 8267
spec 34 7975 1027
spec 8268 51 8269
spec 8262 7976 8270
+ 7976 51
+ 7975 8272
+ 8254 51
+ 7992 8274
= 8275 8001
= 8274 1
+ 1286 7983
+ 6642 216
= 8279 8018
spec 8010 51 8011
spec 8280 1879 8281
+ 1286 8219
+ 6642 8222
= 8284 8003
refl 8283
law 8286
subst 8285 8219 7983 8220 8287
+ 8254 1
+ 6642 1892
= 8289 8290
+ 6665 5
+ 8292 1
= 8293 8006
all 8294
spec 23 1286 1027
spec 8295 1879 8296
spec 8291 51 8297
subst 8277 8283 8278 8288 8298
subst 8277 8278 8258 8282 8299
refl 8273
law 8301
subst 8276 8272 8258 8300 8302
+ 8255 1
+ 7992 8289
= 8304 8305
+ 8263 5
+ 8307 1
= 8308 8264
all 8309
spec 23 7975 1027
spec 8310 7976 8311
spec 8306 51 8312
subst 8257 8273 8259 8303 8313
subst 8257 8259 7978 8271 8314
s 7977
= 1 8256
+ 7977 0
s 8318
+ 8255 0
s 8320
= 8321 193
add0 7977
law 8323
refl 8319
law 8325
subst 8322 8318 7977 8324 8326
addS 7977 0
law 8328
subst 8257 8319 8316 8327 8329
refl 8253
law 8331
subst 8317 8253 8316 8330 8332
= 7971 193
= 7970 1
* 1 1879
+ 8336 5
+ 1 8337
* 17 8338
* 5 1891
+ 8340 17
+ 5 8341
* 112 8342
= 8343 1
* 17 8337
+ 70 8345
* 112 8341
+ 148 8347
= 8348 1
+ 1286 8345
+ 6642 8347
= 8351 8003
= 8347 1
* 17 8336
+ 8354 69
* 112 8340
+ 8356 348
= 8357 1
+ 7975 69
+ 7992 348
= 8360 8001
refl 8359
law 8362
subst 8361 69 1879 1885 8363
= 8357 2011
= 8356 1
* 17 1879
* 1 8367
* 5 7341
= 8369 59
= 7341 1
* 1879 17
spec 8107 17 8108
* 69 17
= 7347 1237
refl 8374
law 8376
subst 8375 69 1879 1885 8377
= 1 7347
* 348 1
* 112 70
= 8380 8381
spec 6888 5 6889
spec 8382 17 8383
subst 8379 8374 8367 8384 8377
subst 8371 8374 8372 8378 8385
subst 8371 8372 7974 8373 8386
refl 8368
law 8388
subst 8370 8367 7974 8387 8389
* 1286 1879
spec 8087 1879 8088
* 70 1879
* 148 1891
= 8394 6644
refl 8393
law 8396
subst 8395 70 1286 8093 8397
= 1 8394
spec 8070 1879 8098
subst 8399 8393 8354 8400 8397
subst 8366 8393 8391 8398 8401
subst 8366 8391 8368 8392 8402
subst 8366 8368 7975 8390 8403
refl 8355
law 8405
subst 8365 8354 7975 8404 8406
subst 8358 8359 7990 8364 8407
+ 8340 1
* 112 8409
+ 8356 238
= 8410 8411
spec 2024 8336 2025
spec 8412 5 8413
subst 8353 8355 7990 8408 8414
refl 8350
law 8416
subst 8352 8345 7990 8415 8417
+ 1 8347
= 8348 8419
refl 8346
law 8421
subst 8420 70 1286 8093 8422
subst 8349 8350 7996 8418 8423
spec 2024 1 2025
spec 6024 8337 8425
subst 8344 8346 7996 8424 8426
subst 8344 7996 7977 8013 8427
= 7970 238
= 7969 1
+ 8337 1
+ 8341 5
= 8432 1
+ 8336 13
+ 8340 8
+ 5 8409
= 8435 8436
* 17 6667
+ 8438 8
+ 8438 1
+ 5 8440
= 8439 8441
all 8442
spec 34 8336 1027
spec 8443 1 8444
spec 8437 5 8445
+ 8336 8
+ 8340 18
= 8448 8409
refl 8447
law 8450
subst 8449 8 13 6223 8451
+ 8341 1
+ 8340 25
= 8453 8454
+ 8438 5
+ 8456 1
= 8457 8439
all 8458
spec 23 8336 1027
spec 8459 5 8460
spec 8455 1 8461
subst 8433 8447 8434 8452 8462
subst 8433 8434 8338 8446 8463
= 7969 13
= 7968 1
* 5 7984
* 17 7987
= 8468 1
+ 5 8336
spec 2033 8336 2034
* 5 1286
+ 6009 8472
* 17 6642
+ 2002 8474
= 8475 1
+ 5 8472
+ 17 8474
= 8478 25
= 8474 1
* 64 17
spec 6958 17 6959
* 59 17
* 69 112
= 8484 1237
refl 8483
law 8486
subst 8485 59 64 8063 8487
= 1 8484
spec 84 17 8073
subst 8489 8483 8472 8490 8487
subst 8480 8483 8481 8488 8491
subst 8480 8481 8336 8482 8492
refl 8477
law 8494
subst 8479 8472 8336 8493 8495
+ 1 8474
= 8475 8497
refl 8473
law 8499
subst 8498 6009 5 6034 8500
subst 8476 8477 8470 8496 8501
spec 6041 1286 6042
subst 8469 8473 8470 8502 8503
subst 8469 8470 8337 8471 8504
= 7968 70
refl 403
law 8507
subst 8506 402 7984 8212 8508
subst 8466 8467 8337 8505 8509
refl 404
law 8511
subst 8465 403 8337 8510 8512
subst 8430 8431 8338 8464 8513
refl 405
law 8515
subst 8429 404 8338 8514 8516
subst 8335 8339 7977 8428 8517
refl 406
law 8519
subst 8334 405 7977 8518 8520
subst 7972 8316 8253 8333 8521
subst 7972 8253 7978 8315 8522
subst 7972 7978 408 8252 8523
gen 8524
gen 8525
gen 8526
mp 412 7966 8527
intro 8528
* 3677 5
* 7916 1
s 8531
= 8530 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
= 58 364
imp 8540 89
all 8541
spec 3997 193 1027
spec 220 1 1027
mp 220 8543 8544
= 113 127
imp 8546 89
all 8547
imp 8548 89
imp 635 186
imp 1958 8550
spec 7629 17 7630
spec 8551 112 8552
+ 193 5
= 8554 17
spec 421 5 1027
+ 6 17
= 8557 1
+ 51 13
+ 168 5
= 1 8560
= 8560 1
+ 1994 5
= 8563 1
+ 51 18
= 8565 216
refl 7484
law 8567
subst 8566 8 13 6223 8568
+ 1994 1
+ 51 25
= 8570 8571
spec 8022 5 8023
spec 8572 1 8573
subst 8564 7484 8559 8569 8574
= 8560 13
refl 7
law 8577
subst 8576 6 1992 2055 8578
subst 8562 8020 8559 8575 8579
subst 8561 7 8559 8580 8578
+ 216 5
spec 8022 1 8023
spec 8021 5 8583
= 8557 42
= 6 1
+ 1 51
spec 15 1 1027
spec 14 51 8588
= 1 2032
= 2032 1
s 1249
= 2040 193
add0 1
law 8594
refl 8592
law 8596
subst 8593 1249 1 8595 8597
addS 1 0
law 8599
subst 8591 8592 193 8598 8600
refl 8587
law 8602
subst 8590 8587 193 8601 8603
subst 8586 8587 216 8589 8604
refl 8554
law 8606
subst 8585 193 216 8605 8607
subst 8558 8582 8559 8584 8608
subst 8558 8559 7 8581 8609
subst 8558 7 17 1027 8610
mp 8555 8556 8611
intro 8612
mp 423 8553 8613
mp 8549 8614 1027
mp 902 8545 8615
* 4159 5
s 7887
= 8617 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
* 3677 1
* 3676 3676
* 3676 8627
s 8628
= 8626 8629
imp 8630 89
all 8631
= 216 3676
imp 8633 89
all 8634
imp 8635 89
spec 346 380 1027
= 216 568
imp 8638 89
all 8639
imp 8640 89
imp 229 8641
imp 2502 8642
spec 236 168 1027
spec 8643 364 8644
mp 2498 8645 5553
mp 1115 8646 1027
mp 8636 8637 8647
* 563 690
s 8649
* 8650 5
s 7870
= 8651 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
* 561 17
* 561 4158
* 8660 8661
+ 8662 5
* 4159 8663
= 8664 8618
imp 8665 89
all 8666
imp 8667 89
* 283 3676
* 2592 8669
+ 8670 1
spec 8657 8671 1027
* 3677 8671
* 7916 8670
s 8674
= 8673 8675
spec 8666 8670 1027
= 8664 1
* 3677 8670
+ 8679 8626
* 4159 8662
+ 8681 8617
= 8682 1
+ 8679 8629
* 4158 4158
* 4158 8685
s 8686
+ 8681 8687
= 8688 1
* 513 8670
s 8690
+ 8679 8691
* 4048 8662
s 8693
+ 8681 8694
= 8695 1
+ 3677 513
* 8697 8670
s 8698
+ 4159 4048
* 8700 8662
s 8701
* 1 8662
s 8703
= 8702 8704
= 1 7886
= 7886 1
+ 283 168
* 8708 512
s 8709
+ 561 283
* 8711 519
s 8712
= 8713 1
+ 3676 513
s 8715
= 1 8700
+ 4159 1
+ 4158 1
s 8719
= 8718 8720
spec 11 3676 1027
spec 8721 513 8722
refl 8697
law 8724
subst 8717 8697 8716 8723 8725
= 8713 193
* 8711 1
+ 571 288
= 8728 8729
+ 563 5
* 8731 1
+ 4797 59
= 8732 8733
all 8734
spec 80 283 1027
spec 8735 168 8736
spec 8730 512 8737
refl 8710
law 8739
subst 8727 8709 8715 8738 8740
subst 8714 8716 8697 8726 8741
* 1 519
s 8743
= 7886 8744
+ 283 17
s 8746
= 1 8711
addS 283 17
law 8749
refl 8708
law 8751
subst 8748 8708 8747 8750 8752
= 563 193
+ 561 112
= 1 8755
refl 8746
law 8757
subst 8756 8746 127 1027 8758
refl 561
law 8760
subst 8754 127 8746 8759 8761
subst 6186 8747 8708 8753 8762
refl 7916
law 8764
subst 8745 561 8708 8763 8765
subst 8707 8710 8697 8742 8766
subst 8706 7916 8697 8767 8765
refl 8699
law 8769
subst 8705 8697 7916 8768 8770
+ 8679 8690
s 8772
+ 8681 8693
s 8774
= 8775 193
= 1 8701
* 8700 1
* 4159 1
* 4048 1
+ 8779 8780
= 8778 8781
+ 8650 5
* 8783 1
* 8650 1
+ 8785 59
= 8784 8786
all 8787
spec 80 3677 1027
spec 8788 513 8789
spec 8782 8670 8790
refl 8698
law 8792
subst 8777 8698 8772 8791 8793
refl 8773
law 8795
subst 8776 8772 8698 8794 8796
addS 8679 8690
law 8798
subst 8696 8773 8699 8797 8799
subst 8696 8699 8675 8771 8800
+ 8681 193
= 8688 8802
= 1 8693
= 8693 1
* 168 2592
* 512 8669
* 8806 8807
* 519 8661
* 1 8809
= 8810 8686
* 283 8660
= 1 8812
= 8812 1
* 283 2578
* 283 17
* 561 8816
= 8817 571
refl 8815
law 8819
subst 8818 2578 512 1027 8820
+ 8340 6642
+ 1879 8822
+ 5 8823
= 1 8817
= 8817 1
+ 5 1879
* 6808 8827
* 6157 6648
= 8829 1
+ 8827 8822
+ 6648 1
+ 17 1892
= 8832 8833
spec 5915 1879 5916
spec 8834 8822 8835
* 51 8827
* 112 8827
+ 8837 8838
* 51 6648
* 127 6648
+ 8840 8841
= 8842 1
+ 8827 8838
+ 6648 8841
= 8845 8832
= 8841 1
+ 6642 8340
+ 1 6665
= 8007 8849
spec 15 6642 1027
spec 8850 8340 8851
* 112 1879
+ 148 8853
* 127 1891
+ 146 8855
= 8856 1
+ 6642 8853
+ 6665 8855
= 8859 8007
= 8855 1
* 5 348
* 17 869
= 8863 70
refl 8862
law 8865
subst 8864 348 1891 7047 8866
* 6642 17
* 6665 1
* 17 1045
= 8869 8870
spec 8071 112 8072
spec 8871 17 8872
* 148 17
* 146 112
= 8875 1237
refl 8874
law 8877
subst 8876 148 6642 7382 8878
= 1 8875
* 146 1
* 127 70
= 8881 8882
spec 7357 5 7358
spec 8883 17 8884
subst 8880 8874 8853 8885 8878
subst 8861 8874 8868 8879 8886
subst 8861 8868 8862 8873 8887
subst 8861 8862 8340 8867 8888
refl 8858
law 8890
subst 8860 8853 8340 8889 8891
+ 1 8855
= 8856 8893
refl 8854
law 8895
subst 8894 148 6642 7382 8896
subst 8857 8858 8848 8892 8897
* 127 25
+ 146 1045
= 8899 8900
* 364 8
+ 1095 2268
= 8902 8903
all 8904
spec 74 112 1027
spec 8905 5 8906
spec 8901 1879 8907
subst 8847 8854 8848 8898 8908
subst 8847 8848 8822 8852 8909
refl 8844
law 8911
subst 8846 8838 8822 8910 8912
+ 1 8841
= 8842 8914
= 8840 1
* 51 1879
+ 742 8917
+ 2986 7428
= 8919 1
+ 5 8917
+ 17 7428
= 8922 25
spec 56 1879 1027
refl 8921
law 8925
subst 8923 8917 1879 8924 8926
+ 1 7428
= 8919 8928
refl 8918
law 8930
subst 8929 742 5 7442 8931
subst 8920 8921 8827 8927 8932
spec 7449 1879 7455
subst 8916 8918 8827 8933 8934
refl 8839
law 8936
subst 8915 8837 8827 8935 8937
subst 8843 8844 8831 8913 8938
spec 7549 8827 7550
subst 8830 8839 8831 8939 8940
subst 8830 8831 8824 8836 8941
* 6808 2578
* 6157 8816
= 8944 7547
= 8816 1
* 1994 5
* 6808 17
= 8948 1
+ 742 69
+ 2986 348
= 8951 1
+ 5 69
+ 17 348
= 8954 25
refl 8953
law 8956
subst 8955 69 1879 1885 8957
= 8951 2011
refl 8950
law 8960
subst 8959 742 5 7442 8961
subst 8952 8953 8827 8958 8962
= 7529 7532
spec 6178 17 6179
spec 8964 5 8965
subst 8949 8950 8827 8963 8966
= 8816 1286
= 283 1
spec 1999 51 2000
= 1 7003
= 7003 1
= 7008 193
add0 17
law 8974
refl 2042
law 8976
subst 8973 2041 17 8975 8977
addS 17 0
law 8979
subst 8972 2042 168 8978 8980
refl 2036
law 8982
subst 8971 2036 168 8981 8983
subst 8969 2036 1994 8970 8984
refl 2578
law 8986
subst 8968 168 1994 8985 8987
subst 8946 8947 8827 8967 8988
refl 8943
law 8990
subst 8945 2578 8827 8989 8991
* 1 8816
= 8817 8993
subst 8994 283 6808 7021 8820
subst 8826 8943 8828 8992 8995
subst 8826 8828 8824 8942 8996
subst 8825 8815 8824 8997 8820
+ 5 6642
* 1994 8999
+ 17 6665
* 6808 9001
= 9002 1
+ 1879 8340
+ 8999 9004
+ 1891 8438
+ 9001 9006
= 9007 1
+ 6642 9004
+ 5 9009
+ 6665 9006
+ 17 9011
= 9012 25
= 9011 1
+ 1879 8848
+ 6665 8438
+ 1891 9016
= 9017 1892
refl 9015
law 9019
subst 9018 8848 8822 8852 9020
+ 6665 1892
+ 1891 8007
= 9022 9023
+ 6779 8
+ 6779 1
+ 5 9026
= 9025 9027
all 9028
spec 34 6642 1027
spec 9029 1879 9030
spec 9024 8340 9031
subst 9014 9015 8823 9021 9032
refl 9010
law 9034
subst 9013 9009 8823 9033 9035
+ 9001 1
+ 17 8007
= 9037 9038
spec 5915 6642 5916
spec 9039 9004 9040
subst 9008 9010 8824 9036 9041
* 51 8999
* 17 8999
+ 9043 9044
* 51 9001
* 112 9001
+ 9046 9047
= 9048 1
+ 8999 9044
+ 9001 9047
= 9051 9037
= 9047 1
+ 69 8474
* 112 6665
+ 348 9055
= 9056 1
+ 1879 8474
+ 1891 9055
= 9059 1892
= 9055 1
* 1879 112
spec 8107 112 8108
* 348 127
= 9064 1239
refl 8484
law 9066
subst 9065 69 1879 1885 9067
= 1 9064
spec 8382 112 8383
subst 9069 8484 8474 9070 9067
subst 9061 8484 9062 9068 9071
subst 9061 9062 8340 9063 9072
refl 9058
law 9074
subst 9060 8474 8340 9073 9075
+ 1 9055
= 9056 9077
refl 9054
law 9079
subst 9078 69 1879 1885 9080
subst 9057 9058 9004 9076 9081
* 112 25
+ 348 238
= 9083 9084
spec 2024 5 2025
spec 9085 6642 9086
subst 9053 9054 9004 9082 9087
refl 9050
law 9089
subst 9052 9044 9004 9088 9090
+ 1 9047
= 9048 9092
= 9046 1
+ 742 8144
* 51 6665
+ 2986 9096
= 9097 1
+ 5 8144
+ 17 9096
= 9100 25
spec 56 6642 1027
refl 9099
law 9103
subst 9101 8144 6642 9102 9104
+ 1 9096
= 9097 9106
refl 9095
law 9108
subst 9107 742 5 7442 9109
subst 9098 9099 8999 9105 9110
spec 7449 6642 7455
subst 9094 9095 8999 9111 9112
refl 9045
law 9114
subst 9093 9043 8999 9113 9115
subst 9049 9050 9005 9091 9116
spec 8964 8999 8965
subst 9003 9045 9005 9117 9118
subst 9003 9005 8824 9042 9119
* 1994 2592
* 6808 8660
= 9122 7529
= 8660 1
* 6808 5
* 6157 17
= 9126 1
+ 742 148
+ 2986 146
= 9129 1
+ 5 148
+ 17 146
= 9132 25
refl 9131
law 9134
subst 9133 148 6642 7382 9135
+ 1 146
= 9129 9137
refl 9128
law 9139
subst 9138 742 5 7442 9140
subst 9130 9131 8999 9136 9141
spec 7549 5 7550
subst 9127 9128 8999 9142 9143
= 8660 1286
refl 2592
law 9146
subst 9145 283 6808 7021 9147
subst 9124 9125 8999 9144 9148
refl 9121
law 9150
subst 9123 2592 8999 9149 9151
* 1 8660
= 8812 9153
refl 8806
law 9155
subst 9154 168 1994 8985 9156
subst 8814 9121 9000 9152 9157
subst 8814 9000 8824 9120 9158
subst 8814 8824 8815 8998 9159
subst 8814 8815 3676 8821 9160
subst 8813 8806 3676 9161 9156
* 4158 1
= 9163 8686
= 1 8809
= 8809 1
* 512 283
* 9167 3676
* 519 561
* 9169 4158
* 1 4158
= 9170 9171
* 519 1
= 9173 8743
spec 66 512 1027
spec 9174 283 9175
refl 9168
law 9177
subst 9172 9167 3676 9176 9178
= 1 9170
* 9169 1
* 519 571
= 9181 9182
* 1486 1
* 690 59
= 9184 9185
all 9186
spec 86 512 1027
spec 9187 283 9188
spec 9183 3676 9189
subst 9180 9168 8807 9190 9178
subst 9166 9168 8627 9179 9191
refl 8807
law 9193
subst 9165 8807 8627 9192 9194
refl 8628
law 9196
subst 9164 8627 8807 9195 9197
subst 8811 3676 8806 9162 9198
* 8660 1
* 4048 9200
* 8812 9173
= 9201 9202
* 5635 59
* 690 1
* 568 9205
= 9204 9206
all 9207
* 4793 59
* 3261 70
= 9209 9210
all 9211
all 9212
spec 354 168 1027
spec 9213 512 9214
spec 9208 2592 9215
spec 9203 8669 9216
subst 8805 8808 8628 9199 9217
refl 8690
law 9219
subst 8804 8690 8628 9218 9220
refl 8684
law 9222
subst 8803 8628 8690 9221 9223
subst 8689 8692 8675 8801 9224
+ 8681 1
= 8682 9226
refl 8680
law 9228
subst 9227 8626 8629 1027 9229
subst 8683 8684 8675 9225 9230
+ 8662 1
* 4159 9232
+ 8681 8779
= 9233 9234
* 8650 8
+ 8651 8785
= 9236 9237
all 9238
spec 74 3677 1027
spec 9239 8670 9240
spec 9235 1 9241
subst 8678 8680 8675 9231 9242
mp 8676 8677 9243
intro 9244
mp 8668 8672 9245
intro 9246
mp 8659 1027 9247
intro 9248
gen 9249
mp 8632 8648 9250
intro 9251
dne 9252
mp 8625 1027 9253
intro 9254
gen 9255
mp 8542 8616 9256
intro 9257
dne 9258
mp 8539 1027 9259
intro 9260
gen 9261
mp 378 1027 9262
intro 9263
dne 9264
intro 9265
intro 9266
intro 9267
intro 9268
gen 9269
gen 9270
gen 9271
gen 9272
mp 401 8529 9273
intro 9274
* 869 69
= 9276 1
* 112 83
* 112 69
* 127 9279
= 9280 1
* 112 6957
* 146 148
= 1 9283
spec 8883 70 8884
refl 350
law 9286
subst 9284 350 9282 9285 9287
= 9280 1045
= 9279 1
* 17 148
= 1 9291
= 9291 1
= 9291 70
refl 6957
law 9295
subst 9294 70 1286 8093 9296
subst 9293 8472 8336 8493 9297
subst 9292 6957 8336 9298 9296
* 17 64
= 8853 1
* 1 69
= 8862 59
refl 9302
law 9304
subst 9303 69 1879 1885 9305
* 1286 5
spec 8087 5 8088
* 70 5
= 8874 1286
refl 9309
law 9311
subst 9310 70 1286 8093 9312
= 1 8874
spec 8070 5 8098
subst 9314 9309 9300 9315 9312
subst 9301 9309 9307 9313 9316
subst 9301 9307 9302 9308 9317
subst 9301 9302 8336 9306 9318
= 9279 238
refl 83
law 9321
subst 9320 59 64 8063 9322
subst 9290 9300 8336 9319 9323
subst 9290 8336 6957 9299 9324
refl 9278
law 9326
subst 9289 83 6957 9325 9327
subst 9281 9282 350 9288 9328
spec 7356 59 7359
subst 9277 9278 350 9329 9330
gen 9331
gen 9332
gen 9333
gen 9334
mp 355 9275 9335
intro 9336
* 17 7973
s 9338
= 2581 9339
imp 9340 89
all 9341
imp 9342 89
s 59
* 6 9344
= 9345 341
spec 9341 9344 1027
s 64
* 193 9348
* 1 1
* 1 9350
s 9351
= 9349 9352
s 6
* 6 5
s 9355
* 9354 9356
= 9357 1
+ 9350 9351
+ 9350 9359
+ 9350 9360
+ 1 9361
+ 1 9362
+ 1 9363
+ 51 9364
+ 51 9365
* 193 193
* 193 9367
s 9368
* 6 6
* 6 9370
s 9371
= 1 9372
= 9372 1
+ 9365 51
+ 339 340
+ 339 9376
+ 339 9377
+ 5 9378
+ 5 9379
+ 5 9380
+ 51 9381
+ 9382 51
= 9383 1
+ 9364 51
+ 51 9385
+ 9381 51
+ 51 9387
= 9388 216
= 9387 1
+ 51 9363
+ 1 9391
spec 7485 9363 7487
+ 9363 51
+ 1 9394
+ 9380 51
+ 5 9396
= 9397 8
= 9396 1
+ 51 9362
+ 1 9400
spec 7485 9362 7487
+ 9362 51
+ 1 9403
+ 9379 51
+ 5 9405
= 9406 8
= 9405 1
+ 51 9361
+ 1 9409
spec 7485 9361 7487
+ 9361 51
+ 1 9412
+ 9378 51
+ 5 9414
= 9415 8
= 9414 1
+ 51 9360
+ 9350 9418
+ 339 216
+ 339 1
+ 51 9421
= 9420 9422
+ 7973 8
+ 7973 1
+ 5 9425
= 9424 9426
all 9427
spec 34 9350 1027
spec 9428 51 9429
spec 9423 9360 9430
+ 9360 51
+ 9350 9432
+ 9377 51
+ 339 9434
= 9435 9421
= 9434 1
+ 51 9359
+ 9350 9438
spec 9423 9359 9430
+ 9359 51
+ 9350 9441
+ 9376 51
+ 339 9443
= 9444 9421
= 9443 1
+ 51 9351
+ 9350 9447
spec 9423 9351 9430
+ 9351 51
+ 9350 9450
+ 340 51
+ 339 9452
= 9453 9421
+ 340 1
+ 1 340
= 9455 9456
spec 15 9351 1027
spec 9457 51 9458
refl 9451
law 9460
subst 9454 9450 9447 9459 9461
+ 9376 1
+ 339 9455
= 9463 9464
+ 7973 5
+ 9466 1
= 9467 9424
all 9468
spec 23 9350 1027
spec 9469 9351 9470
spec 9465 51 9471
subst 9446 9451 9448 9462 9472
subst 9446 9448 9438 9449 9473
refl 9442
law 9475
subst 9445 9441 9438 9474 9476
+ 9377 1
+ 339 9463
= 9478 9479
spec 9469 9359 9470
spec 9480 51 9481
subst 9437 9442 9439 9477 9482
subst 9437 9439 9418 9440 9483
refl 9433
law 9485
subst 9436 9432 9418 9484 9486
+ 9378 1
+ 339 9478
= 9488 9489
spec 9469 9360 9470
spec 9490 51 9491
subst 9417 9433 9419 9487 9492
subst 9417 9419 9409 9431 9493
refl 9413
law 9495
subst 9416 9412 9409 9494 9496
+ 9379 1
+ 5 9488
= 9498 9499
spec 22 9361 5958
spec 9500 51 9501
subst 9408 9413 9410 9497 9502
subst 9408 9410 9400 9411 9503
refl 9404
law 9505
subst 9407 9403 9400 9504 9506
+ 9380 1
+ 5 9498
= 9508 9509
spec 22 9362 5958
spec 9510 51 9511
subst 9399 9404 9401 9507 9512
subst 9399 9401 9391 9402 9513
refl 9395
law 9515
subst 9398 9394 9391 9514 9516
+ 9381 1
+ 5 9508
= 9518 9519
spec 22 9363 5958
spec 9520 51 9521
subst 9390 9395 9392 9517 9522
subst 9390 9392 9365 9393 9523
refl 9386
law 9525
subst 9389 9385 9365 9524 9526
+ 9382 1
+ 51 9518
= 9528 9529
spec 8022 9364 8023
spec 9530 51 9531
subst 9384 9386 9366 9527 9532
s 9365
= 1 9383
+ 9365 0
s 9536
+ 9382 0
s 9538
= 9539 193
add0 9365
law 9541
refl 9537
law 9543
subst 9540 9536 9365 9542 9544
addS 9365 0
law 9546
subst 9384 9537 9534 9545 9547
refl 9375
law 9549
subst 9535 9375 9534 9548 9550
= 9372 193
= 9371 1
+ 1 9350
+ 1 9554
+ 51 9555
* 216 9556
+ 5 339
+ 5 9558
+ 51 9559
* 1992 9560
= 9561 1
+ 1 9360
+ 9556 9563
+ 5 9377
+ 9560 9565
= 9566 1
+ 9555 9563
+ 51 9568
+ 9559 9565
+ 51 9570
= 9571 216
= 9570 1
+ 9554 9563
+ 1 9574
+ 9558 9565
+ 5 9576
= 9577 8
= 9576 1
+ 9350 9563
+ 1 9580
+ 339 9565
+ 5 9582
= 9583 8
+ 339 8
+ 5 9421
= 9585 9586
spec 9428 1 9429
spec 9587 9360 9588
refl 9581
law 9590
subst 9584 9580 9362 9589 9591
+ 9558 1
= 9593 9586
spec 22 9350 5958
spec 9594 9563 9595
subst 9579 9581 9363 9592 9596
refl 9575
law 9598
subst 9578 9574 9363 9597 9599
+ 9559 1
+ 5 9593
= 9601 9602
spec 22 9554 5958
spec 9603 9563 9604
subst 9573 9575 9364 9600 9605
refl 9569
law 9607
subst 9572 9568 9364 9606 9608
+ 9560 1
+ 51 9601
= 9610 9611
spec 8022 9555 8023
spec 9612 9563 9613
subst 9567 9569 9365 9609 9614
* 51 9556
* 1 9556
+ 9616 9617
* 51 9560
* 5 9560
+ 9619 9620
= 9621 1
+ 9556 9617
+ 9560 9620
= 9624 9610
= 9620 1
* 1 9555
+ 52 9627
* 5 9559
+ 6009 9629
= 9630 1
+ 1 9627
+ 5 9629
= 9633 8
= 9629 1
* 1 9554
+ 9350 9636
* 5 9558
+ 339 9638
= 9639 9421
* 5 8
+ 339 59
= 9641 9642
spec 73 1 6062
spec 9643 9350 9644
refl 9637
law 9646
subst 9640 9636 9359 9645 9647
spec 9643 9554 9644
subst 9635 9637 9360 9648 9649
refl 9632
law 9651
subst 9634 9627 9360 9650 9652
+ 1 9629
= 9630 9654
refl 9628
law 9656
subst 9655 52 1 6070 9657
subst 9631 9632 9563 9653 9658
spec 6077 9555 6078
subst 9626 9628 9563 9659 9660
refl 9623
law 9662
subst 9625 9617 9563 9661 9663
+ 1 9620
= 9621 9665
= 9619 1
* 51 9555
+ 8141 9668
* 51 9559
+ 8141 9670
= 9671 1
+ 51 9668
+ 51 9670
= 9674 216
= 9670 1
* 51 9554
+ 55 9677
* 51 9558
+ 742 9679
= 9680 1
+ 1 9677
+ 5 9679
= 9683 8
= 9679 1
* 51 9350
+ 55 9686
* 51 339
+ 742 9688
= 9689 1
+ 1 9686
+ 5 9688
= 9692 8
spec 56 9350 1027
refl 9691
law 9695
subst 9693 9686 9350 9694 9696
+ 1 9688
= 9689 9698
refl 9687
law 9700
subst 9699 55 1 6574 9701
subst 9690 9691 9554 9697 9702
spec 7453 1 7454
spec 7452 9350 9704
subst 9685 9687 9554 9703 9705
refl 9682
law 9707
subst 9684 9677 9554 9706 9708
+ 1 9679
= 9680 9710
refl 9678
law 9712
subst 9711 55 1 6574 9713
subst 9681 9682 9555 9709 9714
spec 7452 9554 9704
subst 9676 9678 9555 9715 9716
refl 9673
law 9718
subst 9675 9668 9555 9717 9719
+ 1 9670
= 9671 9721
refl 9669
law 9723
subst 9722 8141 51 8156 9724
subst 9672 9673 9556 9720 9725
spec 8163 9555 8164
subst 9667 9669 9556 9726 9727
refl 9618
law 9729
subst 9666 9616 9556 9728 9730
subst 9622 9623 9564 9664 9731
spec 6178 1 6179
spec 6177 9556 9733
subst 9562 9618 9564 9732 9734
subst 9562 9564 9365 9615 9735
* 216 9367
* 1992 9370
= 9738 6175
= 9370 1
* 216 216
* 1992 1992
= 9742 1
+ 216 9554
spec 8021 9554 8583
* 1 216
+ 8161 9746
* 51 1992
* 5 1992
+ 9748 9749
= 9750 1
+ 216 9746
+ 1992 9749
= 9753 8020
= 9749 1
+ 52 9350
+ 6009 339
+ 1 339
= 9757 9758
refl 9756
law 9760
subst 9759 52 1 6070 9761
spec 6077 1 6078
subst 9755 9756 9554 9762 9763
refl 9752
law 9765
subst 9754 9746 9554 9764 9766
+ 1 9749
= 9750 9768
= 9748 1
+ 8141 742
= 9771 1
+ 51 55
+ 51 742
= 9774 216
refl 9773
law 9776
subst 9775 55 1 6574 9777
+ 1 742
= 9771 9779
refl 8162
law 9781
subst 9780 8141 51 8156 9782
subst 9772 9773 216 9778 9783
spec 8163 1 8164
subst 9770 8162 216 9784 9785
refl 9747
law 9787
subst 9769 8161 216 9786 9788
subst 9751 9752 9744 9767 9789
spec 6177 216 9733
subst 9743 9747 9744 9790 9791
subst 9743 9744 9556 9745 9792
* 216 193
* 1992 6
= 9795 6175
refl 9794
law 9797
subst 9796 193 216 8605 9798
* 1 6
= 9370 9800
refl 9367
law 9802
subst 9801 193 216 8605 9803
subst 9740 9794 9741 9799 9804
subst 9740 9741 9556 9793 9805
refl 9737
law 9807
subst 9739 9367 9556 9806 9808
* 1 9370
= 9371 9810
refl 9368
law 9812
subst 9811 193 216 8605 9813
subst 9553 9737 9557 9809 9814
subst 9553 9557 9365 9736 9815
refl 9369
law 9817
subst 9552 9368 9365 9816 9818
subst 9374 9534 9375 9551 9819
subst 9374 9375 9366 9533 9820
subst 9373 9369 9366 9821 9818
+ 51 216
+ 51 9554
* 9823 9824
+ 51 1992
+ 51 9558
* 9826 9827
= 9828 1
+ 1 9563
+ 51 9830
+ 9824 9831
+ 5 9565
+ 51 9833
+ 9827 9834
= 9835 1
+ 9554 9831
+ 51 9837
+ 9558 9834
+ 51 9839
= 9840 216
= 9839 1
+ 9350 9831
+ 1 9843
+ 339 9834
+ 5 9845
= 9846 8
= 9845 1
+ 9350 9830
+ 51 9849
+ 339 9833
+ 51 9851
= 9852 216
= 9851 1
spec 9587 9563 9588
subst 9854 9581 9363 9592 9855
refl 9850
law 9857
subst 9853 9849 9363 9856 9858
spec 9423 9830 9430
subst 9848 9850 9391 9859 9860
refl 9844
law 9862
subst 9847 9843 9391 9861 9863
spec 9594 9831 9595
subst 9842 9844 9392 9864 9865
subst 9842 9392 9365 9393 9866
refl 9838
law 9868
subst 9841 9837 9365 9867 9869
+ 9827 1
+ 51 9593
= 9871 9872
spec 8022 9554 8023
spec 9873 9831 9874
subst 9836 9838 9366 9870 9875
* 51 9824
* 216 9824
+ 9877 9878
* 51 9827
* 1992 9827
+ 9880 9881
= 9882 1
+ 9824 9878
+ 9827 9881
= 9885 9871
= 9881 1
+ 1 9359
+ 9824 9888
+ 5 9376
+ 9827 9890
= 9891 1
+ 9554 9888
+ 51 9893
+ 9558 9890
+ 51 9895
= 9896 216
= 9895 1
+ 9350 9888
+ 1 9899
+ 339 9890
+ 5 9901
= 9902 8
spec 9587 9359 9588
refl 9900
law 9905
subst 9903 9899 9563 9904 9906
spec 9594 9888 9595
subst 9898 9900 9830 9907 9908
refl 9894
law 9910
subst 9897 9893 9830 9909 9911
spec 9873 9888 9874
subst 9892 9894 9831 9912 9913
* 1 9824
+ 9877 9915
* 5 9827
+ 9880 9917
= 9918 1
+ 9824 9915
+ 9827 9917
= 9921 9871
= 9917 1
+ 52 9636
+ 6009 9638
= 9925 1
+ 1 9636
+ 5 9638
= 9928 8
refl 9927
law 9930
subst 9929 9636 9359 9645 9931
+ 1 9638
= 9925 9933
refl 9924
law 9935
subst 9934 52 1 6070 9936
subst 9926 9927 9888 9932 9937
spec 6077 9554 6078
subst 9923 9924 9888 9938 9939
refl 9920
law 9941
subst 9922 9915 9888 9940 9942
+ 1 9917
= 9918 9944
= 9880 1
+ 8141 9677
+ 8141 9679
= 9948 1
+ 51 9677
+ 51 9679
= 9951 216
refl 9950
law 9953
subst 9952 9677 9554 9706 9954
= 9948 9710
refl 9947
law 9957
subst 9956 8141 51 8156 9958
subst 9949 9950 9824 9955 9959
spec 8163 9554 8164
subst 9946 9947 9824 9960 9961
refl 9916
law 9963
subst 9945 9877 9824 9962 9964
subst 9919 9920 9889 9943 9965
spec 6177 9824 9733
subst 9887 9916 9889 9966 9967
subst 9887 9889 9831 9914 9968
refl 9884
law 9970
subst 9886 9878 9831 9969 9971
+ 1 9881
= 9882 9973
refl 9879
law 9975
subst 9974 9877 9824 9962 9976
subst 9883 9884 9832 9972 9977
* 9826 1
+ 55 6175
= 9979 9980
spec 6178 216 6179
spec 9981 9824 9982
subst 9829 9879 9832 9978 9983
subst 9829 9832 9366 9876 9984
* 193 1
s 9986
* 9823 9987
* 9826 9356
= 9989 9979
= 9356 1
+ 9554 51
+ 9558 51
= 9993 1
+ 51 9350
+ 1 9995
spec 7485 9350 7487
+ 9350 51
+ 1 9998
+ 339 51
+ 5 10000
= 10001 8
= 9421 9758
spec 15 9350 1027
spec 10003 51 10004
refl 9999
law 10006
subst 10002 9998 9995 10005 10007
spec 9594 51 9595
subst 9994 9999 9996 10008 10009
subst 9994 9996 9824 9997 10010
s 9554
= 1 9993
+ 9554 0
s 10014
+ 9558 0
s 10016
= 10017 193
add0 9554
law 10019
refl 10015
law 10021
subst 10018 10014 9554 10020 10022
addS 9554 0
law 10024
subst 9994 10015 10012 10023 10025
refl 9992
law 10027
subst 10013 9992 10012 10026 10028
= 9356 193
= 9355 1
* 216 1
* 1992 5
= 10033 1
+ 55 9350
+ 742 339
= 10036 9758
refl 10035
law 10038
subst 10037 55 1 6574 10039
spec 6177 1 9733
subst 10034 10035 9554 10040 10041
= 9355 64
refl 9986
law 10044
subst 10043 193 216 8605 10045
subst 10031 10032 9554 10042 10046
refl 9987
law 10048
subst 10030 9986 9554 10047 10049
subst 9991 10012 9992 10029 10050
subst 9991 9992 9824 10011 10051
refl 9988
law 10053
subst 9990 9987 9824 10052 10054
* 1 9356
= 9357 10056
s 193
= 9354 1
+ 216 51
+ 1992 51
= 10061 1
+ 51 8587
+ 51 2032
= 10064 216
refl 10063
law 10066
subst 10065 8587 216 8589 10067
spec 8021 51 8583
subst 10062 10063 9823 10068 10069
s 216
= 1 10061
+ 216 0
s 10073
+ 1992 0
s 10075
= 10076 193
add0 216
law 10078
refl 10074
law 10080
subst 10077 10073 216 10079 10081
addS 216 0
law 10083
subst 10062 10074 10071 10082 10084
refl 10060
law 10086
subst 10072 10060 10071 10085 10087
= 9354 193
refl 10058
law 10090
subst 10089 193 216 8605 10091
subst 10059 10071 10060 10088 10092
subst 10059 10060 9823 10070 10093
* 10058 9987
refl 10095
law 10096
subst 10057 10058 9823 10094 10097
subst 9358 9988 9825 10055 10098
subst 9358 9825 9366 9985 10099
subst 9358 9366 9369 9822 10100
subst 9353 193 5 2884 10101
mp 9346 9347 10102
intro 10103
mp 9343 1027 10104
intro 10105
gen 10106
mp 196 2874 10107
intro 10108
dne 10109
intro 10110
gen 10111
mp 347 9337 10112
intro 10113
spec 198 1 1027
mp 192 10115 2840
intro 10116
gen 10117
mp 338 10114 10118
intro 10119
imp 316 89
all 10121
= 4598 17
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
imp 616 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
* 193 5
spec 300 10133 1027
spec 10132 17 10134
imp 624 89
all 10136
imp 10137 89
spec 10136 1 1027
imp 4605 624
* 381 1
+ 10141 5
= 10142 512
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 3471 10147
imp 10148 89
imp 10149 3871
all 10150
= 309 519
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 307 10156
imp 10157 89
= 519 318
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 307 10163
imp 10164 89
imp 10158 10165
all 10166
all 10167
spec 329 112 1027
spec 10168 17 10169
spec 10151 5 10170
spec 10140 1 10171
mp 316 10172 1027
mp 325 10139 10173
intro 10174
mp 10138 1027 10175
intro 10176
gen 10177
mp 10122 10135 10178
intro 10179
dne 10180
gen 10181
gen 10182
gen 10183
mp 336 10120 10184
intro 10185
mp 315 1027 4744
intro 10187
dne 10188
mp 307 1027 10189
mp 313 1027 1027
intro 10191
intro 10192
mp 315 1027 10193
intro 10194
dne 10195
spec 464 1 1027
= 1 4757
subst 10198 309 127 1027 4765
subst 2557 309 318 4766 10199
mp 319 10197 10200
intro 10201
mp 466 1027 10202
intro 10203
gen 10204
mp 312 10196 10205
intro 10206
dne 10207
mp 322 10190 10208
intro 10209
intro 10210
gen 10211
gen 10212
gen 10213
gen 10214
mp 330 10186 10215
intro 10216
= 289 168
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 287 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 299 10227
all 10228
= 2889 0
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 2888 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
ind 299
+ 58 0
= 10241 0
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 220 10246
imp 10247 89
spec 10237 0 1027
mp 220 1027 8544
* 193 0
+ 10251 0
= 10252 0
spec 10243 0 1027
* 6 0
+ 10255 0
= 10256 1
mul0 193
law 10258
add0 10251
law 10260
subst 10257 10251 0 10259 10261
mp 10253 10254 10262
intro 10263
mp 10245 10250 10264
intro 10265
mp 10248 10249 10266
intro 10267
mp 10239 10240 10268
+ 571 5
= 10270 283
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 2904 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
mp 293 1027 1027
intro 10281
intro 10282
mp 295 1027 10283
intro 10284
dne 10285
+ 4797 5
= 10287 561
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 2919 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
= 6 283
imp 10298 89
+ 764 1
= 10300 561
imp 10301 89
all 10302
imp 10303 89
+ 571 168
= 10305 283
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10304 10310
imp 10311 89
spec 10295 6 1027
imp 2031 89
s 283
+ 10315 1
= 10316 5
imp 10317 89
all 10318
imp 10319 89
imp 10314 10320
imp 1805 10321
spec 210 6 1027
spec 10322 283 10323
mp 3843 10324 1027
mp 10299 10325 1027
mp 10304 1027 10326
+ 288 6
= 10328 168
spec 10307 1 1027
+ 568 168
= 10331 1
s 289
s 4787
= 10334 193
refl 10333
law 10336
subst 10335 289 17 1027 10337
addS 288 5
law 10339
subst 10332 10333 168 10338 10340
mp 10329 10330 10341
intro 10342
mp 10309 10327 10343
intro 10344
mp 10312 10313 10345
intro 10346
mp 10297 1027 10347
intro 10348
+ 571 0
= 10350 283
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
imp 2502 10355
imp 10356 89
spec 10295 0 1027
spec 220 112 1027
mp 2502 1027 10359
* 283 193
+ 10361 0
= 10362 168
spec 10352 193 1027
+ 5215 0
= 10365 1
+ 288 283
= 5059 1
+ 64 1
+ 64 168
= 10369 10370
= 1 561
= 1 168
refl 6
law 10374
subst 10373 6 283 1027 10375
subst 10372 283 6 10376 1907
+ 58 6
refl 10378
law 10379
subst 10371 6 283 10377 10380
subst 10368 10328 168 10341 10381
mulS 283 1
law 10383
add0 10361
law 10385
subst 10366 10361 10367 10384 10386
subst 10366 10367 168 10382 10387
mp 10363 10364 10388
intro 10389
mp 10354 10360 10390
intro 10391
mp 10357 10358 10392
intro 10393
mp 10297 1027 10394
intro 10395
mp 10299 10349 10396
intro 10397
dne 10398
mp 10297 1027 10399
intro 10400
gen 10401
mp 292 10286 10402
intro 10403
dne 10404
intro 10405
mp 295 1027 4949
intro 10407
dne 10408
mp 287 10406 10409
mp 10280 1027 10410
intro 10411
gen 10412
mp 298 1027 10413
intro 10414
dne 10415
intro 10416
gen 10417
mp 10229 10269 10418
gen 10419
mp 301 10217 10420
intro 10421
= 8 283
imp 10423 89
all 10424
imp 10425 89
imp 10426 268
imp 229 10427
all 10428
imp 10429 272
imp 10430 89
imp 10431 89
imp 229 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 280 10437
all 10438
= 8 0
imp 10440 89
all 10441
imp 10442 89
imp 10443 268
imp 229 10444
all 10445
imp 10446 200
imp 10447 89
imp 10448 89
imp 229 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
ind 280
= 59 168
imp 10456 89
all 10457
imp 10458 89
imp 10443 10459
imp 229 10460
all 10461
imp 102 89
imp 10462 10463
imp 10464 89
imp 10465 89
imp 220 10466
imp 10467 89
spec 10452 193 1027
= 216 0
imp 10470 89
all 10471
imp 10472 89
spec 181 0 1027
spec 1320 1 1321
spec 1319 0 10475
mp 229 10476 1027
mp 10443 10477 1027
mp 10473 10474 10478
intro 10479
dne 10480
intro 10481
intro 10482
gen 10483
mp 10462 1027 10484
mp 102 10485 4580
intro 10486
mp 10465 10250 10487
intro 10488
mp 10468 10469 10489
intro 10490
mp 10454 10455 10491
= 8 561
imp 10493 89
all 10494
imp 10495 89
imp 10496 268
imp 229 10497
all 10498
imp 635 89
imp 10499 10500
imp 10501 89
imp 10502 89
imp 229 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
* 5 168
= 216 10509
imp 10510 89
all 10511
imp 10512 89
* 17 283
= 59 10514
imp 10515 89
all 10516
imp 10517 89
imp 10426 10518
imp 229 10519
all 10520
= 113 10509
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10521 10526
imp 10527 89
imp 10528 89
imp 10513 10529
imp 10530 89
spec 10506 9800 1027
spec 236 1 1027
spec 235 6 10533
mp 229 10534 1027
spec 220 5 1027
mp 1315 10535 10536
mp 10513 1027 10537
imp 10373 89
= 70 112
imp 10540 89
all 10541
imp 10542 89
= 70 148
imp 10544 89
all 10545
imp 10546 89
imp 10543 10547
spec 249 1 1027
spec 248 5 10549
spec 10548 168 10550
imp 363 416
imp 229 10552
spec 10553 1 1027
mp 229 10554 1027
spec 251 17 7851
spec 209 168 5318
mp 10426 10557 1027
mp 10539 10558 1027
mp 287 10556 10559
mp 264 10555 10560
mp 268 10551 10561
mp 10518 1027 10562
intro 10563
= 64 10509
spec 10516 5 1027
= 1286 10514
subst 1576 1 168 1027 1585
* 1 283
= 288 10569
spec 66 168 1027
spec 10570 5 10571
subst 10567 168 1 10568 10572
mp 10565 10566 10573
intro 10574
mp 10518 1027 10575
intro 10576
mp 10539 10564 10577
intro 10578
dne 10579
intro 10580
intro 10581
gen 10582
mp 10521 1027 10583
= 8 10509
imp 10585 89
all 10586
imp 10587 89
spec 3169 1 3170
spec 5474 9800 10589
mp 121 10590 1027
spec 259 1 1027
spec 258 6 10592
mp 1315 10593 10536
mp 10588 10591 10594
mp 10525 10584 10595
intro 10596
mp 10528 10538 10597
intro 10598
mp 10531 10532 10599
intro 10600
intro 10601
mp 121 1027 1027
intro 10603
intro 10604
mp 273 1027 10605
intro 10606
dne 10607
mp 121 10602 10608
intro 10609
mp 271 1027 1027
intro 10611
intro 10612
mp 273 1027 10613
intro 10614
dne 10615
mp 271 10610 10616
intro 10617
mp 274 1027 1027
intro 10619
intro 10620
mp 276 1027 10621
intro 10622
dne 10623
mp 274 10618 10624
intro 10625
mp 276 1027 3804
intro 10627
dne 10628
mp 229 10626 10629
intro 10630
mp 277 10631 1027
mp 10508 1027 10632
intro 10633
gen 10634
mp 279 1027 10635
intro 10636
dne 10637
intro 10638
gen 10639
mp 10439 10492 10640
gen 10641
mp 282 10422 10642
intro 10643
+ 2002 1
= 10645 69
imp 10646 89
all 10647
imp 10648 89
= 25 2002
imp 10650 89
all 10651
imp 10652 89
= 113 2004
imp 10654 89
all 10655
imp 10656 89
+ 2004 1
= 10658 5
imp 10659 89
all 10660
imp 10661 89
imp 10662 121
imp 10657 10663
spec 5475 6009 5476
spec 10664 59 10665
= 5 6009
spec 5325 6009 5326
= 1 2002
refl 6009
law 10670
subst 10669 6009 5 6034 10671
mp 10667 10668 10672
mp 10653 10666 10673
= 10658 148
imp 10675 89
all 10676
imp 10677 89
imp 229 10678
imp 1646 10679
all 1656
= 1188 148
imp 10682 89
all 10683
imp 10684 89
imp 108 10685
imp 2548 10686
all 10687
all 10688
spec 157 5 1027
spec 10689 5 10690
spec 10681 51 10691
spec 10680 1 10692
mp 3835 10693 3837
mp 229 10694 1027
mp 10649 10674 10695
intro 10696
gen 10697
gen 10698
mp 260 10644 10699
intro 10700
+ 2036 1
= 10702 2032
imp 10703 89
all 10704
imp 10705 89
= 6731 18
imp 10707 89
all 10708
imp 10709 89
imp 10710 5472
all 10711
spec 166 5 1027
spec 10712 1 10713
spec 164 51 10714
= 169 2032
imp 10716 89
all 10717
imp 10718 89
= 10702 168
imp 10720 89
all 10721
imp 10722 89
+ 7003 1
= 10724 283
imp 10725 89
all 10726
imp 10727 89
= 10724 5
imp 10729 89
all 10730
imp 10731 89
imp 1805 10732
imp 10728 10733
+ 6187 1
= 10735 17
imp 10736 89
all 10737
imp 10738 89
= 10735 5
imp 10740 89
all 10741
imp 10742 89
imp 108 10743
imp 10739 10744
all 10745
spec 125 2032 1027
spec 10746 6 10747
spec 10734 8587 10748
= 2032 6
imp 2038 10732
spec 110 2032 1027
spec 10751 6 10752
subst 10373 6 1992 2055 10375
subst 2038 1992 6 10754 2035
mp 10750 10753 10755
mp 10723 10749 10756
= 7 2032
imp 10758 89
all 10759
imp 10760 89
imp 186 1805
imp 2565 10762
spec 3901 193 3902
spec 10763 8587 10764
mp 173 10765 1027
= 193 8587
imp 8586 186
spec 110 193 1027
spec 10768 8587 10769
subst 8590 8587 216 8589 8603
subst 8586 216 8587 10771 8605
mp 10767 10770 10772
mp 10761 10766 10773
mp 10719 10757 10774
mp 10706 10715 10775
intro 10776
gen 10777
gen 10778
mp 253 10701 10779
intro 10780
= 1045 348
imp 10782 89
all 10783
imp 10784 89
* 112 64
= 10786 69
spec 10783 64 1027
* 127 1879
= 10789 1
* 238 5
* 879 17
= 10792 1286
refl 10791
law 10794
subst 10793 238 17 1027 10795
= 1 10792
spec 7357 1 7358
spec 6887 5 10798
subst 10797 10791 10786 10799 10795
subst 10790 10791 69 10796 10800
mp 10787 10788 10801
intro 10802
mp 10785 1027 10803
intro 10804
gen 10805
mp 241 1027 10806
intro 10807
dne 10808
intro 10809
gen 10810
gen 10811
gen 10812
mp 250 10781 10813
intro 10814
+ 8141 1
= 10816 69
imp 10817 89
all 10818
imp 10819 89
= 216 8141
imp 10821 89
all 10822
imp 10823 89
= 10816 5
imp 10825 89
all 10826
imp 10827 89
imp 10828 229
imp 10824 10829
spec 1320 8141 1321
spec 10830 59 10831
= 51 8141
= 51 1
imp 10834 229
spec 110 51 1027
spec 10835 8141 10836
= 1 8141
refl 8141
law 10839
subst 10838 8141 51 8156 10840
mp 10833 10837 10841
mp 10824 10832 10842
= 10816 148
imp 10844 89
all 10845
imp 10846 89
imp 229 10847
imp 493 10848
= 5533 879
imp 10850 89
all 10851
imp 10852 89
imp 108 10853
imp 359 10854
all 10855
spec 5548 5 5549
spec 10856 51 10857
spec 10849 1 10858
mp 225 10859 1027
mp 229 10860 1027
mp 10820 10843 10861
intro 10862
intro 10863
gen 10864
gen 10865
mp 237 10815 10866
intro 10867
gen 1328
mp 221 10868 10869
intro 10870
spec 3901 1 3902
spec 7628 5 10872
spec 4308 1 4309
mp 108 10874 1027
mp 187 10875 1027
mp 186 10873 10876
mp 204 10877 1027
mp 3887 3888 10878
intro 10879
dne 10880
intro 10881
intro 10882
gen 10883
gen 10884
mp 215 10871 10885
intro 10886
mp 192 10115 1027
spec 940 1 1027
+ 561 5
= 10890 1
= 1 133
refl 135
law 10893
subst 10892 135 17 1027 10894
subst 827 17 135 10895 1339
= 10890 128
+ 51 1998
+ 112 193
+ 127 6
= 1 10900
= 10900 1
+ 112 216
+ 127 1992
= 10904 1
+ 51 113
+ 51 1959
= 10907 216
spec 6412 1 6413
refl 10906
law 10910
subst 10908 113 1998 10909 10911
+ 127 216
+ 51 128
= 10913 10914
spec 6424 51 6425
spec 10915 1 10916
subst 10905 10906 10898 10912 10917
= 10900 128
refl 10899
law 10920
subst 10919 193 216 8605 10921
subst 10902 10903 10898 10918 10922
subst 10901 10899 10898 10923 10921
+ 6808 1
+ 6157 5
= 10926 1
+ 6157 1
= 10928 10914
spec 8022 112 8023
spec 10929 1 10930
subst 10927 10906 10898 10912 10931
= 10890 13
refl 665
law 10934
subst 10933 283 6808 7021 10935
subst 10891 10925 10898 10932 10936
subst 10891 10898 10899 10924 10937
subst 10897 193 5 2884 10938
subst 10891 135 17 10896 10939
mp 7623 10889 10940
intro 10941
mp 942 1027 10942
intro 10943
gen 10944
mp 196 10888 10945
intro 10946
dne 10947
mp 7626 1027 10948
intro 10949
= 112 113
= 1 7007
refl 2041
law 10953
subst 10952 2041 17 8975 10954
subst 10951 0 1 2838 10955
subst 1437 25 5 1027 10956
mp 37 1027 10957
intro 10958
dne 10959
mp 7626 1027 10960
intro 10961
mp 192 10950 10962
intro 10963
dne 10964
mp 7626 1027 10965
intro 10966
gen 10967
mp 107 1027 10968
intro 10969
dne 10970
intro 10971
intro 10972
gen 10973
gen 10974
mp 211 10887 10975
intro 10976
imp 186 89
= 8 168
imp 10979 89
all 10980
imp 10981 89
imp 10978 10982
all 10983
imp 206 10984
all 10985
imp 97 89
imp 10987 10443
all 10988
ind 206
mp 97 1027 1327
intro 10991
dne 10992
intro 10993
gen 10994
mp 10989 10990 10995
= 25 283
imp 10997 89
all 10998
imp 10999 89
spec 175 1 1027
spec 174 17 11001
imp 10500 363
spec 11003 1 1027
imp 635 2528
spec 175 17 1027
spec 11005 1 11006
mp 121 11007 1027
subst 2506 193 5 2884 11008
mp 7626 1027 11009
intro 11010
mp 272 11004 11011
mp 264 11002 11012
subst 10496 193 5 2884 11013
mp 11000 1027 11014
intro 11015
gen 11016
mp 196 10888 11017
intro 11018
dne 11019
mp 10982 1027 11020
intro 11021
spec 97 6 1027
subst 10426 0 1 2838 11023
mp 10982 1027 11024
intro 11025
mp 192 11022 11026
intro 11027
dne 11028
intro 11029
gen 11030
intro 11031
gen 11032
mp 10986 10996 11033
mp 207 10977 11034
intro 11035
= 193 0
imp 11037 89
= 6 193
imp 11039 89
all 11040
imp 11041 89
imp 11038 11042
imp 198 11043
all 11044
= 0 0
imp 11046 89
= 0 193
imp 11048 89
all 11049
imp 11050 89
imp 11047 11051
ind 198
mp 11046 1027 1229
intro 11054
dne 11055
intro 11056
mp 11052 11053 11057
= 193 193
spec 11040 1 1027
refl 193
law 11061
mp 11059 11060 11062
intro 11063
intro 11064
intro 11065
gen 11066
mp 11045 11058 11067
mp 199 11036 11068
intro 11069
mp 186 10873 1027
spec 110 1 1027
spec 109 5 11072
subst 846 5 1 1027 2833
mp 1576 11073 11074
mp 204 11071 11075
mp 3887 3888 11076
intro 11077
intro 11078
gen 11079
gen 11080
mp 190 11070 11081
intro 11082
nz 1
law 11084
+ 5 193
= 11086 2039
+ 1 6
= 11088 1249
= 6 0
imp 11089 11090
+ 1 168
= 11092 13
= 168 5
imp 11093 11094
all 11095
spec 46 193 1027
spec 11096 0 11097
spec 11091 5 11098
+ 17 6
= 11100 1
= 1 2041
refl 2039
law 11103
subst 11102 2039 5 2045 11104
subst 8562 5 2039 11105 1027
+ 17 1992
= 11107 1
+ 17 216
= 11109 8571
spec 6265 51 6266
spec 11110 1 11111
subst 11108 7484 8559 8569 11112
= 11100 25
refl 11086
law 11115
subst 11114 193 216 8605 11116
subst 11101 7483 8559 11113 11117
subst 11101 8559 7 8581 11118
subst 11101 7 2039 11106 11119
mp 11087 11099 11120
mp 11037 11085 11121
mp 89 1027 11122
intro 11123
gen 11124
mp 179 1027 11125
intro 11126
dne 11127
intro 11128
gen 11129
mp 182 11083 11130
intro 11131
spec 2563 1 1027
= 2134 193
= 1 135
refl 25
law 11136
subst 11135 25 5 1027 11137
subst 846 5 25 11138 2833
= 2134 1
+ 51 42
s 25
= 1 2135
= 2135 1
+ 42 51
+ 5 112
+ 11146 51
= 11147 1
+ 1 1994
spec 7485 17 7487
+ 1 2036
+ 5 7003
= 11152 8
refl 11151
law 11154
subst 11153 2036 1994 8970 11155
+ 11146 1
= 11157 6263
spec 22 17 5958
spec 11158 51 11159
subst 11148 11151 11149 11156 11160
subst 11148 11149 11141 11150 11161
s 42
= 1 11147
+ 42 0
s 11165
+ 11146 0
s 11167
= 11168 193
add0 42
law 11170
refl 11166
law 11172
subst 11169 11165 42 11171 11173
addS 42 0
law 11175
subst 11148 11166 11163 11174 11176
refl 11145
law 11178
subst 11164 11145 11163 11177 11179
= 2135 193
spec 1999 1 2000
refl 11142
law 11183
subst 11181 25 42 11182 11184
subst 11144 11163 11145 11180 11185
subst 11144 11145 11141 11162 11186
subst 11143 11142 11141 11187 11184
+ 6808 5
= 11189 1
+ 51 135
= 11191 216
refl 8571
law 11193
subst 11192 25 42 11182 11194
= 10925 10906
spec 8022 17 8023
spec 11196 1 11197
subst 11190 8571 11141 11195 11198
= 2134 13
refl 169
law 11201
subst 11200 168 1994 8985 11202
subst 11140 8570 11141 11199 11203
subst 11140 11141 11142 11188 11204
subst 11134 25 5 11139 11205
mp 170 11133 11206
intro 11207
mp 2565 1027 11208
intro 11209
gen 11210
mp 107 1027 11211
intro 11212
dne 11213
intro 11214
gen 11215
gen 11216
mp 176 11132 11217
intro 11218
spec 130 1 1027
+ 113 5
= 11221 18
= 6731 113
= 1959 112
imp 11223 11224
= 3231 8
= 3230 5
imp 11226 11227
all 11228
spec 40 113 1027
spec 11229 17 11230
spec 11225 5 11231
+ 1959 17
= 11233 1
+ 1 11146
+ 133 5
= 1 11236
= 11236 1
+ 17 127
+ 11239 5
= 11240 1
+ 5 1998
spec 32 112 6281
+ 17 1959
= 11244 25
refl 6263
law 11246
subst 11245 113 1998 10909 11247
+ 11239 1
+ 17 128
= 11249 11250
spec 5915 112 5916
spec 11251 1 11252
subst 11241 6263 11242 11248 11253
subst 11241 11242 11235 11243 11254
= 11236 13
spec 6412 5 6413
refl 159
law 11258
subst 11256 135 11146 11257 11259
subst 11238 11157 11235 11255 11260
subst 11237 159 11235 11261 11259
+ 1998 5
+ 5 127
+ 11264 17
= 11265 1
+ 1 135
+ 5 133
= 11268 8
refl 11267
law 11270
subst 11269 135 11146 11257 11271
+ 11264 1
= 11273 6433
spec 22 112 5958
spec 11274 5 11275
subst 11266 11267 11235 11272 11276
= 11233 42
refl 11221
law 11279
subst 11278 113 1998 10909 11280
subst 11234 11263 11235 11277 11281
subst 11234 11235 159 11262 11282
subst 11234 159 18 1027 11283
mp 11222 11232 11284
mp 114 11220 11285
intro 11286
mp 132 1027 11287
intro 11288
gen 11289
mp 162 1027 11290
intro 11291
dne 11292
intro 11293
gen 11294
gen 11295
gen 11296
mp 167 11219 11297
intro 11298
= 1082 146
imp 11300 89
all 11301
imp 11302 89
* 512 127
+ 11304 1
= 11305 1081
imp 11306 89
all 11307
imp 11308 89
+ 6642 1045
+ 1081 11310
= 11311 146
spec 11307 11310 1027
+ 6665 64
+ 11304 11314
= 11315 1237
= 1 5800
refl 475
law 11318
subst 11317 475 127 1027 11319
subst 2266 127 475 11320 2688
* 5800 5
+ 6665 11322
+ 11304 11323
* 5800 1
= 11324 11325
= 1 1959
refl 113
law 11328
subst 11327 113 17 1027 11329
subst 827 17 113 11330 1339
= 11324 1
+ 6642 6779
+ 2741 11333
+ 64 11334
* 475 113
* 5800 1959
= 1 11337
= 11337 1
+ 5 364
* 11340 1998
+ 17 512
* 11342 11264
= 11343 1
+ 64 6642
+ 2741 6779
+ 11345 11346
+ 1879 6665
* 127 512
+ 761 11349
+ 11348 11350
= 11351 1
+ 6642 11346
+ 64 11353
+ 6665 11350
+ 1879 11355
= 11356 1890
+ 6665 5885
+ 761 8007
= 11358 11359
spec 9029 2741 9030
spec 11360 6779 11361
refl 11354
law 11363
subst 11357 11353 11334 11362 11364
+ 11348 1
+ 1879 8007
= 11366 11367
spec 6799 6642 6800
spec 11368 11346 11369
subst 11352 11354 11335 11365 11370
* 5 1998
* 364 1998
+ 11372 11373
* 17 11264
* 512 11264
+ 11375 11376
= 11377 1
+ 11345 11373
+ 11348 11376
= 11380 11366
= 11376 1
+ 2268 1081
+ 1134 11304
= 11384 1
+ 2741 1081
+ 761 11304
= 11387 5885
spec 6498 112 6499
refl 11386
law 11390
subst 11388 1081 6779 11389 11391
+ 1 11304
= 11384 11393
refl 11383
law 11395
subst 11394 2268 2741 6500 11396
subst 11385 11386 11346 11392 11397
* 512 8
+ 1134 6497
= 11399 11400
* 519 8
+ 1458 9173
= 11402 11403
all 11404
spec 74 364 1027
spec 11405 1 11406
spec 11401 112 11407
subst 11382 11383 11346 11398 11408
refl 11379
law 11410
subst 11381 11373 11346 11409 11411
+ 1 11376
= 11377 11413
= 11375 1
+ 59 6642
+ 69 6665
= 11417 8849
refl 11416
law 11419
subst 11418 59 64 8063 11420
spec 6025 1 6026
spec 72 112 11422
subst 11415 11416 11345 11421 11423
refl 11374
law 11425
subst 11414 11372 11345 11424 11426
subst 11378 11379 11347 11412 11427
* 11342 1
+ 70 6497
= 11429 11430
* 135 1
+ 238 59
= 11432 11433
all 11434
spec 80 5 1027
spec 11435 364 11436
spec 11431 1998 11437
subst 11344 11374 11347 11428 11438
subst 11344 11347 11335 11371 11439
* 11340 113
* 11342 1959
= 11442 11429
refl 11441
law 11444
subst 11443 113 1998 10909 11445
* 1 1959
= 11337 11447
spec 6119 5 6120
refl 11336
law 11450
subst 11448 475 11340 11449 11451
subst 11339 11441 11341 11446 11452
subst 11339 11341 11335 11440 11453
subst 11338 11336 11335 11454 11451
+ 2741 6642
+ 64 11456
+ 6779 11457
+ 761 6665
+ 1879 11459
+ 11349 11460
= 11461 1
+ 6779 11456
+ 64 11463
+ 11349 11459
+ 1879 11465
= 11466 1890
= 11465 1
+ 6779 6642
+ 2741 11469
+ 11349 6665
+ 761 11471
= 11472 5885
+ 11349 1
+ 1 11349
= 11474 11475
spec 15 6779 1027
spec 11476 6642 11477
refl 11470
law 11479
subst 11473 11469 11333 11478 11480
+ 11349 5885
+ 761 11474
= 11482 11483
* 364 519
+ 11485 8
+ 11485 1
+ 5 11487
= 11486 11488
all 11489
spec 34 6779 1027
spec 11490 2741 11491
spec 11484 6642 11492
subst 11468 11470 11334 11481 11493
refl 11464
law 11495
subst 11467 11463 11334 11494 11496
+ 11349 1890
+ 1879 11474
= 11498 11499
spec 11490 64 11491
spec 11500 11456 11501
subst 11462 11464 11335 11497 11502
* 475 1
+ 6642 11504
+ 6779 11505
+ 11349 11323
= 11507 11474
= 11323 1
+ 64 2741
+ 6642 11510
+ 1879 761
+ 6665 11512
= 11513 1
+ 6642 2741
+ 64 11515
+ 6665 761
+ 1879 11517
= 11518 1890
spec 8850 2741 8851
refl 11516
law 11521
subst 11519 11515 11456 11520 11522
+ 6665 1890
= 11524 11367
spec 9029 64 9030
spec 11525 2741 11526
subst 11514 11516 11457 11523 11527
= 11323 8007
= 11322 1
* 11340 1
* 11342 5
= 11532 1
+ 59 2268
+ 69 1134
= 11535 1
+ 64 2268
+ 1879 1134
= 11538 1890
refl 11537
law 11540
subst 11539 2268 2741 6500 11541
= 11535 6504
refl 11534
law 11544
subst 11543 59 64 8063 11545
subst 11536 11537 11510 11542 11546
spec 11431 1 11437
subst 11533 11534 11510 11547 11548
= 11322 64
refl 11504
law 11551
subst 11550 475 11340 11449 11552
subst 11530 11531 11510 11549 11553
refl 11505
law 11555
subst 11529 11504 11510 11554 11556
subst 11509 11511 11457 11528 11557
refl 11506
law 11559
subst 11508 11505 11457 11558 11560
+ 1 11323
= 11324 11562
+ 1081 11505
refl 11564
law 11565
subst 11563 1081 6779 11389 11566
subst 11332 11506 11458 11561 11567
subst 11332 11458 11335 11503 11568
subst 11332 11335 11336 11455 11569
subst 11326 113 17 11331 11570
subst 11316 475 127 11321 11571
mp 11312 11313 11572
intro 11573
mp 11309 1027 11574
intro 11575
gen 11576
mp 116 1027 11577
intro 11578
dne 11579
mp 11303 1027 11580
intro 11581
gen 11582
mp 131 1027 11583
intro 11584
dne 11585
intro 11586
intro 11587
gen 11588
gen 11589
gen 11590
gen 11591
mp 158 11299 11592
intro 11593
+ 2101 1
= 11595 133
imp 11596 89
all 11597
imp 11598 89
+ 2120 1
= 11600 2101
imp 11601 89
all 11602
imp 11603 89
+ 2101 8
= 11605 133
spec 11602 8 1027
+ 2120 18
= 11608 1998
+ 5800 1
= 11608 11610
= 11608 1
+ 112 364
+ 5 11613
+ 1 11614
+ 475 113
+ 5800 1959
= 1 11617
= 11617 1
+ 11340 1998
+ 11342 11264
= 11621 1
+ 1 11613
+ 5 11623
spec 32 11613 6281
+ 364 1998
+ 5 11626
+ 512 11264
+ 17 11628
= 11629 25
= 11628 1
+ 1 2101
+ 5 2120
= 11633 8
spec 6119 112 6120
refl 11632
law 11636
subst 11634 2101 11613 11635 11637
+ 512 8
+ 5 1669
= 11639 11640
+ 519 8
+ 5 3331
= 11642 11643
all 11644
spec 34 364 1027
spec 11645 1 11646
spec 11641 112 11647
subst 11631 11632 11623 11638 11648
refl 11627
law 11650
subst 11630 11626 11623 11649 11651
+ 11342 1
+ 17 1669
= 11653 11654
spec 5915 364 5916
spec 11655 1998 11656
subst 11622 11627 11624 11652 11657
subst 11622 11624 11615 11625 11658
+ 11340 113
+ 11342 1959
= 11661 11653
refl 11660
law 11663
subst 11662 113 1998 10909 11664
+ 1 1959
= 11617 11666
refl 11616
law 11668
subst 11667 475 11340 11449 11669
subst 11619 11660 11620 11665 11670
subst 11619 11620 11615 11659 11671
subst 11618 11616 11615 11672 11669
+ 11613 13
+ 127 512
+ 11675 5967
= 11676 1
+ 1 11340
+ 112 11678
+ 5 11342
+ 127 11680
= 11681 1
+ 112 11340
+ 1 11683
+ 127 11342
+ 5 11685
= 11686 8
+ 127 25
= 11688 11250
spec 6424 5 6425
spec 11689 364 11690
refl 11684
law 11692
subst 11687 11683 11614 11691 11693
spec 6434 11340 6435
subst 11682 11684 11615 11694 11695
+ 364 13
+ 112 11697
+ 512 5967
+ 127 11699
= 11700 128
= 11699 1
+ 1 475
+ 5 5800
= 11704 8
refl 11703
law 11706
subst 11705 475 11340 11449 11707
spec 11641 5 11647
subst 11702 11703 11678 11708 11709
refl 11698
law 11711
subst 11701 11697 11678 11710 11712
+ 11675 1
+ 127 1669
= 11714 11715
+ 475 1
= 11717 6421
all 11718
spec 23 112 1027
spec 11719 364 11720
spec 11716 13 11721
subst 11677 11698 11679 11713 11722
subst 11677 11679 11615 11696 11723
+ 11613 8
+ 11675 18
= 11726 11714
refl 11725
law 11728
subst 11727 8 13 6223 11729
+ 1 18
= 11608 11731
refl 11605
law 11733
subst 11732 2101 11613 11635 11734
subst 11612 11725 11674 11730 11735
subst 11612 11674 11615 11724 11736
subst 11612 11615 11616 11673 11737
subst 11611 113 17 11331 11738
subst 11609 475 127 11321 11739
mp 11606 11607 11740
intro 11741
mp 11604 1027 11742
intro 11743
gen 11744
mp 116 1027 11745
intro 11746
dne 11747
mp 11599 1027 11748
intro 11749
gen 11750
mp 131 1027 11751
intro 11752
dne 11753
intro 11754
intro 11755
gen 11756
gen 11757
gen 11758
gen 11759
mp 145 11594 11760
intro 11761
= 6432 17
spec 2546 8 1027
+ 364 18
= 11765 1
= 11765 13
= 1 3230
subst 11768 1959 112 1027 3415
subst 1272 112 1959 11769 1274
+ 1 11264
+ 3230 5
= 1 11772
= 11772 1
+ 3610 5
= 11775 1
+ 5 2674
spec 32 127 6281
+ 17 475
= 11779 25
spec 6188 1 6189
refl 6433
law 11782
subst 11780 128 2674 11781 11783
+ 3610 1
+ 17 1657
= 11785 11786
spec 5915 127 5916
spec 11787 1 11788
subst 11776 6433 11777 11784 11789
subst 11776 11777 11771 11778 11790
= 11772 13
spec 6188 5 6189
refl 6731
law 11794
subst 11792 1959 11264 11793 11795
subst 11774 11273 11771 11791 11796
subst 11773 6731 11771 11797 11795
+ 127 13
+ 364 5967
= 11800 1
+ 5 3230
= 11802 8
refl 11666
law 11804
subst 11803 1959 11264 11793 11805
all 11641
spec 34 127 1027
spec 11807 1 11808
spec 6423 5 11809
subst 11801 11666 11771 11806 11810
= 11765 1657
refl 6432
law 11813
subst 11812 8 13 6223 11814
subst 11766 11799 11771 11811 11815
subst 11766 11771 6731 11798 11816
subst 11767 1959 112 11770 11817
subst 11766 113 17 11331 11818
mp 11763 11764 11819
intro 11820
mp 2548 1027 11821
intro 11822
gen 11823
mp 116 1027 11824
intro 11825
dne 11826
mp 5472 1027 11827
intro 11828
gen 11829
mp 116 1027 11830
intro 11831
dne 11832
intro 11833
intro 11834
gen 11835
gen 11836
gen 11837
mp 126 11762 11838
intro 11839
= 2039 1
spec 106 0 1027
= 2041 1
subst 11843 5 1 1027 2045
mp 11841 11842 11844
intro 11845
intro 11846
gen 11847
gen 11848
mp 111 11840 11849
intro 11850
= 8587 193
spec 100 51 1027
= 1 6
subst 11854 193 216 8605 11062
subst 8591 216 193 11855 8589
mp 11852 11853 11856
intro 11857
gen 11858
mp 103 11851 11859
intro 11860
spec 95 1 1027
mp 3 11862 2363
intro 11863
gen 11864
mp 98 11861 11865
intro 11866
= 1249 1
spec 90 0 1027
mp 11868 11869 8595
intro 11870
gen 11871
mp 93 11867 11872
intro 11873
* 69 193
* 5 193
* 17 11876
= 11875 11877
imp 84 11878
all 11879
* 59 0
* 1 0
* 5 11882
= 11881 11883
ind 84
* 69 0
= 11886 1
* 5 0
= 3189 70
= 1 11888
mul0 1
law 11891
refl 11882
law 11893
subst 11890 11882 0 11892 11894
refl 11888
law 11896
subst 11889 0 11882 11895 11897
= 1 3189
mul0 5
law 11900
subst 11899 11888 0 11901 11897
subst 1220 11888 11883 11898 11902
mul0 59
law 11904
subst 11887 0 11883 11903 11905
mp 11884 11885 11906
* 348 6
= 11908 1
+ 82 69
* 348 5
+ 11911 348
= 11912 1
+ 83 69
+ 9279 348
= 11915 1
+ 59 5
* 17 11917
+ 69 17
* 112 11919
= 11920 238
= 1 955
mulS 5 1
law 11923
refl 11876
law 11925
subst 11922 11876 11917 11924 11926
refl 11918
law 11928
subst 11921 11917 11876 11927 11929
= 1 11920
* 112 812
+ 9279 238
= 11932 11933
spec 2024 59 2025
spec 11934 5 11935
subst 11931 11918 11914 11936 11929
subst 11916 11918 11877 11930 11937
= 11912 2011
refl 11910
law 11940
subst 11939 82 83 1027 11941
subst 11913 11914 11877 11938 11942
mulS 69 1
law 11944
subst 11909 11910 11877 11943 11945
intro 11946
gen 11947
mp 11880 11907 11948
gen 11949
gen 11950
mp 87 11874 11951
intro 11952
* 1966 5
= 11954 1
* 1 18
* 5 1966
= 11957 1
+ 1286 64
+ 6642 1879
= 11960 1
+ 70 64
+ 148 1879
= 11963 965
spec 66 1 1027
spec 65 5 11965
refl 11962
law 11967
subst 11964 64 59 11966 11968
= 11960 1880
spec 65 17 11965
refl 11959
law 11972
subst 11970 1286 70 11971 11973
subst 11961 11962 77 11969 11974
* 5 113
+ 6642 59
= 11976 11977
spec 73 17 6062
spec 11978 5 11979
subst 11958 11959 77 11975 11980
* 1966 1
* 1 1966
= 11982 11983
spec 66 18 1027
spec 11984 1 11985
subst 11955 11956 77 11981 11986
gen 11987
gen 11988
gen 11989
mp 81 11953 11990
intro 11991
* 17 11086
* 17 193
+ 69 11994
= 11993 11995
imp 72 11996
all 11997
* 5 1249
+ 59 11888
= 11999 12000
ind 72
* 17 2039
= 12003 1
= 69 1
+ 59 0
+ 69 0
= 12007 812
refl 12006
law 12009
subst 12008 0 11888 11902 12010
= 1 12007
add0 59
law 12013
subst 12012 12006 59 12014 12010
subst 12005 12006 12000 12011 12015
= 12003 70
refl 11999
law 12018
subst 12017 1249 1 8595 12019
subst 12004 59 12000 12016 12020
mp 12001 12002 12021
* 112 11100
= 12023 1
* 17 9
s 18
* 112 12026
= 12027 1
+ 68 17
* 112 18
+ 12030 112
= 12031 1
+ 71 17
+ 348 148
+ 12034 112
= 12035 1
+ 70 17
+ 69 12037
+ 148 112
+ 348 12039
= 12040 903
* 112 6
= 1 12042
mulS 17 1
law 12044
refl 11994
law 12046
subst 12043 11994 12037 12045 12047
refl 12038
law 12049
subst 12041 12037 11994 12048 12050
+ 12034 1
+ 348 965
= 12052 12053
+ 1398 1
+ 869 8
= 12055 12056
all 12057
spec 23 69 1027
spec 12058 70 12059
spec 12054 17 12060
subst 12036 12038 11995 12051 12061
= 12031 1998
refl 12029
law 12064
subst 12063 68 71 1027 12065
subst 12032 12033 11995 12062 12066
mulS 17 8
law 12068
subst 12028 12029 11995 12067 12069
= 12023 238
addS 5 1
law 12072
refl 11993
law 12074
subst 12071 11086 9 12073 12075
subst 12024 12025 11995 12070 12076
intro 12077
gen 12078
mp 11998 12022 12079
gen 12080
gen 12081
mp 75 11992 12082
intro 12083
= 11876 10133
imp 65 12085
all 12086
= 11882 48
ind 65
= 11888 1
subst 12090 0 48 1282 11892
mp 12088 12089 12091
= 955 1
= 11919 1
+ 64 5
* 6 17
= 1 12096
spec 62 1 1027
spec 61 5 12098
refl 10133
law 12100
subst 12097 10133 12095 12099 12101
= 11919 42
refl 11917
law 12104
subst 12103 59 64 1027 12105
subst 12094 12095 10133 12102 12106
subst 12093 11917 10133 12107 11924
intro 12108
gen 12109
mp 12087 12092 12110
gen 12111
mp 67 12084 12112
intro 12113
* 6 193
+ 11876 193
= 12115 12116
imp 61 12117
all 12118
+ 11882 0
= 10251 12120
ind 61
= 10255 1
+ 11888 0
= 1 12124
add0 11882
law 12126
refl 12120
law 12128
subst 12125 12120 11882 12127 12129
subst 1220 11882 12120 12130 11895
subst 12123 0 12120 12131 10259
mp 12121 12122 12132
* 168 6
= 12134 1
+ 2578 168
= 12136 1
+ 60 6
+ 69 5
+ 12139 168
= 12140 1
+ 60 5
s 12142
+ 12139 17
s 12144
= 12145 1
+ 11917 1
s 12147
+ 11919 5
s 12149
= 12150 1
+ 11917 193
+ 11919 6
= 12153 11088
refl 12152
law 12155
subst 12154 11917 11876 11927 12156
= 1 12153
addS 11917 1
law 12159
subst 12158 12152 12148 12160 12156
subst 12151 12152 12116 12157 12161
= 12145 193
+ 12139 1
+ 812 5
= 12164 12165
+ 445 1
+ 903 5
= 12167 12168
all 12169
spec 29 59 1027
spec 12170 1 12171
spec 12166 5 12172
refl 12143
law 12174
subst 12163 12142 12147 12173 12175
subst 12146 12148 12116 12162 12176
addS 60 5
law 12178
subst 12141 12143 12116 12177 12179
= 12136 11092
subst 12181 58 60 1027 10380
subst 12137 12138 12116 12180 12182
mulS 6 1
law 12184
subst 12135 10378 12116 12183 12185
intro 12186
gen 12187
mp 12119 12133 12188
gen 12189
mp 63 12114 12190
intro 12191
* 51 193
= 12193 193
imp 56 12194
all 12195
* 51 0
= 12197 0
ind 56
mul0 51
law 12200
mp 12198 12199 12201
* 51 6
= 12203 1
+ 55 51
+ 742 51
= 12206 1
+ 55 0
s 12208
+ 742 0
s 12210
= 12211 1
s 55
= 743 193
refl 12213
law 12215
subst 12214 55 1 1027 12216
= 12211 193
add0 55
law 12219
refl 12209
law 12221
subst 12218 12208 55 12220 12222
subst 12212 12213 193 12217 12223
addS 55 0
law 12225
subst 12207 12209 193 12224 12226
mulS 51 1
law 12228
subst 12204 12205 193 12227 12229
intro 12230
gen 12231
mp 12196 12202 12232
mp 57 12192 12233
intro 12234
= 6009 1
+ 11882 1
+ 11888 5
= 12238 1
= 12238 13
refl 12237
law 12241
subst 12240 11882 0 11892 12242
subst 12239 2 1 2363 12243
mulS 1 0
law 12245
subst 12236 12237 1 12244 12246
gen 12247
mp 54 12235 12248
intro 12249
* 0 193
= 12251 0
imp 49 12252
all 12253
* 0 0
= 12255 0
ind 49
mul0 0
law 12258
mp 12256 12257 12259
* 0 6
= 12261 1
+ 48 0
+ 1267 0
= 12264 1
add0 48
law 12266
subst 12265 48 0 1027 12267
mulS 0 1
law 12269
subst 12262 12263 0 12268 12270
intro 12271
gen 12272
mp 12254 12260 12273
mp 50 12250 12274
intro 12275
= 113 25
imp 12277 1396
= 128 8
imp 12279 2413
all 12280
spec 40 17 1027
spec 12281 5 12282
spec 12278 1 12283
= 135 1
= 11146 1
spec 14 5 8588
subst 12286 13 8 12287 1027
subst 12285 42 8 12288 11182
mp 36 12284 12289
intro 12290
gen 12291
gen 12292
gen 12293
mp 47 12276 12294
intro 12295
+ 17 193
= 12297 11086
imp 12298 37
imp 38 12299
all 12300
= 2039 1249
imp 12302 104
ind 38
subst 11843 1249 1 8595 1027
subst 886 2039 1 12305 11105
intro 12306
mp 12303 12304 12307
= 11142 9
inj 25 8
law 12310
+ 112 6
= 12312 1
subst 12313 11086 9 12073 1027
= 1 12312
addS 17 1
law 12316
refl 12297
law 12318
subst 12315 12297 11142 12317 12319
subst 11144 12297 9 12314 12320
mp 12309 12311 12321
mp 36 1027 12322
intro 12323
intro 12324
gen 12325
mp 12301 12308 12326
gen 12327
gen 12328
mp 41 12296 12329
intro 12330
+ 112 18
= 12332 1
+ 1966 5
= 12334 1
+ 5967 1
+ 17 112
+ 12337 1
= 12338 6709
spec 5915 17 5916
spec 12339 1 12340
= 12334 13
spec 1999 5 2000
refl 19
law 12344
subst 12342 18 5967 12343 12345
subst 12335 12336 31 12341 12346
= 1 12334
+ 1966 1
= 12349 6708
spec 6733 5 6734
spec 12350 1 12351
subst 12348 19 20 12352 12345
subst 12333 19 31 12347 12353
gen 12354
gen 12355
gen 12356
mp 35 12331 12357
intro 12358
+ 17 13
+ 135 17
= 1 12361
spec 6733 1 6734
spec 5914 5 12363
refl 26
law 12365
subst 12362 26 12360 12364 12366
= 12332 113
refl 20
law 12369
subst 12368 8 13 6223 12370
subst 12333 12360 26 12367 12371
subst 12335 20 26 12372 12352
gen 12373
gen 12374
gen 12375
mp 30 12359 12376
intro 12377
+ 18 193
+ 17 11086
= 12379 12380
imp 21 12381
all 12382
+ 8 0
+ 5 1249
= 12384 12385
ind 21
+ 18 0
= 12388 1
= 18 25
= 1 2039
refl 1249
law 12392
subst 12391 1249 1 8595 12393
refl 8
law 12395
subst 12390 1 1249 12394 12396
add0 8
law 12398
subst 12389 8 12385 12397 12399
mp 12386 12387 12400
+ 1966 6
= 12402 1
s 19
s 12334
= 12405 1
s 20
s 12332
= 12408 1
+ 17 9
+ 112 12026
= 12411 113
= 1 11100
subst 12413 11086 9 12073 11116
refl 12410
law 12415
subst 12412 9 11086 12414 12416
= 1 12411
addS 17 8
law 12419
subst 12418 12410 12407 12420 12416
subst 12409 12410 12380 12417 12421
= 12405 193
refl 12404
law 12424
subst 12423 19 20 1027 12425
subst 12406 12407 12380 12422 12426
addS 18 1
law 12428
subst 12403 12404 12380 12427 12429
intro 12430
gen 12431
mp 12383 12401 12432
gen 12433
gen 12434
mp 24 12378 12435
intro 12436
= 11086 8554
imp 14 12438
all 12439
= 1249 2
ind 14
+ 0 5
= 1 12443
refl 2
law 12445
subst 12444 2 1 2363 12446
subst 11841 1 2 12447 8595
mp 12441 12442 12448
= 12026 1
s 13
= 1 8557
spec 11 1 1027
spec 10 5 12453
subst 12452 8554 12451 12454 8607
= 12026 193
refl 9
law 12457
subst 12456 8 13 1027 12458
subst 12450 12451 8554 12455 12459
subst 11101 9 8554 12460 12073
intro 12461
gen 12462
mp 12440 12449 12463
gen 12464
mp 16 12437 12465
intro 12466
+ 6 193
s 11086
= 12468 12469
imp 10 12470
all 12471
+ 193 0
= 12473 8592
ind 10
+ 6 0
= 12476 1
subst 11039 1 1249 12394 11062
add0 193
law 12479
subst 12477 193 8592 12478 12480
mp 12474 12475 12481
+ 168 6
= 12483 1
s 7
s 8560
= 12486 1
s 9
s 12026
= 12489 193
refl 12488
law 12491
subst 12490 9 11086 12414 12492
= 12486 193
refl 12485
law 12495
subst 12494 7 9 1027 12496
subst 12487 12488 12469 12493 12497
addS 6 1
law 12499
subst 12484 12485 12469 12498 12500
intro 12501
gen 12502
mp 12472 12482 12503
gen 12504
mp 12 12467 12505
intro 12506
+ 0 193
= 12508 193
imp 3 12509
all 12510
+ 0 0
= 12512 0
ind 3
add0 0
law 12515
mp 12513 12514 12516
+ 0 6
= 12518 1
s 2
s 12443
= 12521 193
refl 12520
law 12523
subst 12522 2 1 1027 12524
addS 0 1
law 12526
subst 12519 12520 193 12525 12527
intro 12528
gen 12529
mp 12511 12517 12530
mp 4 12507 12531"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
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
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((n1 * n3) + n4) = n0) → False)) → False)) → ((((∀ n4 : Nat, ((((n1 * n3) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False)) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → (((∃ n4 : Nat, ((n3 + n4) = n2)) → (∃ n4 : Nat, (((n1 * n3) + n4) = n0))) ∧ ((∃ n4 : Nat, (((n1 * n3) + n4) = n0)) → (∃ n4 : Nat, ((n3 + n4) = n2)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))))))) :=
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
