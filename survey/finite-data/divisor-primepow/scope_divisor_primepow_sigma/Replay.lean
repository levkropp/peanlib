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
imp 100 84
imp 95 108
all 109
all 110
= 25 6
imp 112 10
all 113
imp 114 10
imp 115 115
all 116
all 117
s 90
+ 119 2
= 120 6
imp 121 10
all 122
imp 123 10
= 2 90
imp 125 10
= 2 6
imp 126 127
imp 89 128
all 129
imp 130 10
imp 124 131
imp 132 10
* 90 6
s 134
= 120 135
imp 136 10
all 137
imp 138 10
* 2 135
+ 140 90
= 14 141
imp 142 10
all 143
imp 144 10
imp 145 10
imp 139 146
imp 147 10
= 25 33
imp 149 10
all 150
imp 151 10
* 6 40
s 153
+ 154 2
s 24
* 156 0
s 157
= 155 158
imp 159 10
all 160
imp 161 10
* 2 158
+ 163 153
= 4 164
imp 165 10
all 166
imp 167 10
imp 168 10
imp 162 169
imp 170 10
imp 64 171
imp 152 172
all 173
all 174
+ 5 2
v n5
s 177
* 178 6
s 179
= 176 180
imp 181 10
all 182
imp 183 10
* 2 180
+ 185 4
= 14 186
imp 187 10
all 188
imp 189 10
imp 190 10
imp 184 191
imp 192 10
imp 193 10
imp 175 194
imp 195 10
imp 196 10
imp 148 197
imp 198 10
imp 199 10
all 200
imp 201 10
imp 202 10
all 203
imp 204 10
= 96 4
imp 206 10
all 207
imp 208 10
= 25 177
imp 210 10
all 211
imp 212 10
v n9
* 6 214
s 215
+ 216 2
= 217 158
imp 218 10
all 219
imp 220 10
+ 163 215
= 4 222
imp 223 10
all 224
imp 225 10
imp 226 10
imp 221 227
imp 228 10
imp 64 229
imp 213 230
all 231
all 232
* 1 6
s 234
= 176 235
imp 236 10
all 237
imp 238 10
* 2 235
+ 240 4
= 14 241
imp 242 10
all 243
imp 244 10
imp 245 10
imp 239 246
imp 247 10
imp 248 10
imp 233 249
imp 250 10
imp 251 10
imp 148 252
imp 253 10
imp 254 10
all 255
imp 256 10
imp 257 10
all 258
imp 259 10
imp 260 10
imp 209 261
imp 262 10
imp 263 10
all 264
imp 265 10
imp 89 266
imp 205 267
all 268
all 269
all 270
imp 133 271
all 272
* 6 33
s 274
+ 275 2
= 276 158
imp 277 10
all 278
imp 279 10
+ 163 274
= 4 281
imp 282 10
all 283
imp 284 10
imp 285 10
imp 280 286
imp 287 10
imp 64 288
imp 30 289
all 290
all 291
imp 23 10
imp 292 293
imp 294 10
imp 295 10
imp 148 296
imp 297 10
imp 298 10
all 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 304 95
all 305
all 306
imp 95 307
all 308
+ 4 2
= 310 0
imp 311 10
all 312
imp 313 10
= 25 40
imp 315 10
all 316
imp 317 10
imp 318 230
all 319
all 320
s 26
* 322 6
s 323
= 176 324
imp 325 10
all 326
imp 327 10
* 2 324
+ 329 4
= 14 330
imp 331 10
all 332
imp 333 10
imp 334 10
imp 328 335
imp 336 10
imp 337 10
imp 321 338
imp 339 10
imp 340 10
imp 148 341
imp 342 10
imp 343 10
all 344
imp 345 10
imp 346 10
all 347
imp 348 10
imp 152 230
all 350
all 351
= 3 180
imp 353 10
all 354
imp 355 10
+ 185 0
= 14 357
imp 358 10
all 359
imp 360 10
imp 361 10
imp 356 362
imp 363 10
imp 364 10
imp 352 365
imp 366 10
imp 367 10
imp 148 368
imp 369 10
imp 370 10
all 371
imp 372 10
imp 373 10
all 374
imp 375 10
* 14 2
= 377 6
imp 378 10
all 379
imp 380 10
imp 376 381
imp 349 382
imp 314 383
all 384
all 385
all 386
all 387
all 388
= 120 177
imp 390 10
all 391
imp 392 10
= 176 0
imp 394 10
all 395
imp 396 10
imp 376 115
imp 349 398
imp 397 399
imp 393 400
all 401
all 402
all 403
all 404
all 405
* 40 26
= 25 407
imp 408 10
all 409
imp 410 10
imp 411 230
all 412
all 413
* 26 4
s 415
* 416 6
s 417
= 3 418
imp 419 10
all 420
imp 421 10
* 2 418
+ 423 0
= 14 424
imp 425 10
all 426
imp 427 10
imp 428 10
imp 422 429
imp 430 10
imp 431 10
imp 414 432
imp 433 10
imp 434 10
imp 148 435
imp 436 10
imp 437 10
all 438
imp 439 10
imp 440 10
all 441
imp 442 10
imp 304 443
all 444
all 445
imp 304 446
all 447
all 448
all 449
= 25 82
imp 451 10
all 452
imp 453 10
* 6 26
s 455
+ 456 2
= 457 158
imp 458 10
all 459
imp 460 10
+ 163 455
= 4 462
imp 463 10
all 464
imp 465 10
imp 466 10
imp 461 467
imp 468 10
imp 64 469
imp 454 470
all 471
all 472
= 3 135
imp 474 10
all 475
imp 476 10
+ 140 0
= 14 478
imp 479 10
all 480
imp 481 10
imp 482 10
imp 477 483
imp 484 10
imp 485 10
imp 473 486
imp 487 10
imp 488 10
imp 148 489
imp 490 10
imp 491 10
all 492
imp 493 10
imp 494 10
all 495
imp 496 10
imp 497 125
all 498
all 499
= 25 90
imp 501 10
all 502
imp 503 10
* 6 177
s 505
+ 506 2
= 507 158
imp 508 10
all 509
imp 510 10
+ 163 505
= 4 512
imp 513 10
all 514
imp 515 10
imp 516 10
imp 511 517
imp 518 10
imp 64 519
imp 504 520
all 521
all 522
* 119 6
s 524
= 3 525
imp 526 10
all 527
imp 528 10
* 2 525
+ 530 0
= 14 531
imp 532 10
all 533
imp 534 10
imp 535 10
imp 529 536
imp 537 10
imp 538 10
imp 523 539
imp 540 10
imp 541 10
imp 148 542
imp 543 10
imp 544 10
all 545
imp 546 10
imp 547 10
all 548
imp 549 10
all 550
imp 551 10
imp 500 552
imp 553 10
imp 554 10
imp 450 555
imp 556 10
imp 557 10
imp 406 558
imp 559 10
imp 560 10
imp 389 561
imp 562 10
imp 563 10
imp 309 564
imp 565 10
imp 566 10
imp 273 567
imp 568 10
imp 569 10
imp 118 570
imp 571 10
imp 572 10
imp 111 573
imp 574 10
imp 575 10
imp 107 576
imp 577 10
imp 578 10
imp 81 579
imp 580 10"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
= 48 5
imp 747 89
all 748
imp 749 89
imp 750 206
all 751
= 70 5
imp 753 89
all 754
imp 755 89
imp 207 123
imp 756 757
all 758
all 759
= 5 0
imp 761 89
imp 219 89
imp 259 763
imp 764 89
imp 298 765
imp 762 766
all 767
all 768
imp 219 762
imp 259 770
all 771
all 772
imp 201 201
all 774
all 775
imp 298 119
imp 756 777
all 778
all 779
= 59 51
imp 781 89
all 782
imp 783 89
= 1 51
imp 784 785
all 786
s 51
+ 788 1
* 51 5
s 790
= 789 791
imp 792 89
all 793
imp 794 89
* 1 791
+ 796 51
= 17 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 795 802
imp 803 89
= 184 0
imp 805 89
all 806
imp 807 89
* 5 542
s 809
+ 810 1
s 183
* 812 127
s 813
= 811 814
imp 815 89
all 816
imp 817 89
* 1 814
+ 819 809
= 142 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 818 825
imp 826 89
imp 355 827
imp 808 828
all 829
all 830
= 695 791
imp 832 89
all 833
imp 834 89
+ 796 127
= 17 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 835 841
imp 842 89
imp 843 89
imp 831 844
imp 845 89
imp 846 89
imp 804 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 785
all 856
all 857
* 5 394
s 859
+ 860 1
= 861 814
imp 862 89
all 863
imp 864 89
+ 819 859
= 142 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 865 871
imp 872 89
imp 355 873
imp 808 874
all 875
all 876
imp 804 89
imp 877 878
imp 879 89
imp 880 89
imp 804 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
all 889
s 542
= 184 891
imp 892 89
all 893
imp 894 89
* 5 549
s 896
+ 897 1
= 898 814
imp 899 89
all 900
imp 901 89
+ 819 896
= 142 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 902 908
imp 909 89
imp 355 910
imp 895 911
all 912
all 913
s 591
* 915 5
s 916
= 695 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 127
= 17 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
imp 930 89
imp 914 931
imp 932 89
imp 933 89
imp 804 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
= 184 549
imp 943 89
all 944
imp 945 89
* 5 720
s 947
+ 948 1
= 949 814
imp 950 89
all 951
imp 952 89
+ 819 947
= 142 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 953 959
imp 960 89
imp 355 961
imp 946 962
all 963
all 964
* 593 5
s 966
= 695 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 127
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 804 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
* 1 127
= 5 993
imp 994 89
imp 992 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 942 1000
all 1001
all 1002
all 1003
imp 231 89
all 1005
imp 1006 89
imp 1007 206
all 1008
imp 298 298
imp 102 1010
all 1011
imp 1012 89
imp 92 1013
imp 1014 89
imp 1015 89
imp 102 1016
imp 1017 89
all 1018
+ 69 1
= 1020 127
imp 1021 89
imp 453 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 259 1030
all 1031
all 1032
= 17 0
= 1 127
imp 1034 1035
+ 268 5
= 1037 142
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 453 1042
imp 1043 89
imp 523 1044
imp 1045 89
imp 1036 1046
imp 1047 89
imp 1024 1048
all 1049
all 1050
all 1051
all 1052
= 1 17
imp 761 1054
+ 70 5
= 1056 127
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 409 1061
imp 1062 89
imp 255 1063
imp 1064 89
imp 1055 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
all 1070
all 1071
imp 446 298
imp 527 1073
all 1074
imp 1075 89
imp 298 1076
imp 1077 89
imp 1078 89
imp 446 1079
imp 1080 89
imp 527 298
imp 446 1082
all 1083
imp 1084 89
imp 446 1085
imp 1086 89
imp 1087 89
imp 298 1088
imp 1089 89
imp 1081 1090
all 1091
all 1092
all 1093
= 268 18
imp 1095 89
all 1096
imp 1097 89
= 268 5
imp 1099 89
all 1100
imp 1101 89
imp 1098 1102
imp 272 1103
all 1104
all 1105
all 1106
imp 1098 272
imp 1102 1108
all 1109
all 1110
all 1111
+ 17 163
+ 0 268
= 1113 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 756
all 1122
all 1123
* 394 5
+ 142 1125
* 394 1
+ 127 1127
= 1126 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
+ 127 1125
+ 17 1127
= 1136 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
= 1126 1137
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1144 1151
imp 1135 1152
all 1153
all 1154
all 1155
all 1156
* 142 5
+ 127 1158
* 142 1
+ 17 1160
= 1159 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
+ 17 1158
+ 127 1160
= 1169 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1168 1177
all 1178
all 1179
all 1180
= 1160 127
imp 1182 89
all 1183
imp 1184 89
imp 1168 1144
imp 1185 1186
all 1187
all 1188
all 1189
all 1190
imp 756 1121
all 1192
all 1193
imp 398 298
imp 527 1195
all 1196
imp 1197 89
imp 527 1198
imp 1199 89
imp 1200 89
imp 446 1201
imp 1202 89
imp 446 1195
all 1204
imp 1205 89
imp 527 1206
imp 1207 89
imp 1208 89
imp 298 1209
imp 1210 89
imp 1203 1211
imp 1135 1212
all 1213
all 1214
all 1215
all 1216
imp 1034 761
= 7 142
imp 1219 89
all 1220
imp 1221 89
+ 378 1
= 1223 142
imp 1224 89
imp 1222 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 523 1230
imp 1231 89
imp 1218 1232
imp 1233 89
imp 1024 1234
all 1235
all 1236
all 1237
all 1238
imp 761 206
imp 255 1027
imp 1241 89
imp 1240 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
all 1247
all 1248
= 695 394
imp 1250 89
all 1251
imp 1252 89
* 142 127
+ 1254 17
= 1255 394
imp 1256 89
imp 1253 1257
imp 1258 89
= 7 394
imp 1260 89
all 1261
imp 1262 89
+ 1158 1
= 1264 394
imp 1265 89
imp 1263 1266
imp 1267 89
= 127 5
= 17 1
imp 1270 89
imp 1269 1271
imp 1272 89
imp 1268 1273
imp 1259 1274
all 1275
all 1276
all 1277
all 1278
all 1279
all 1280
imp 1048 1024
imp 1234 1282
imp 523 1283
all 1284
all 1285
all 1286
all 1287
imp 1048 1021
imp 1234 1289
all 1290
all 1291
all 1292
all 1293
+ 142 268
= 1113 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1067 1302
all 1303
all 1304
all 1305
= 127 0
= 5 17
imp 1307 1308
= 184 142
imp 1310 89
all 1311
imp 1312 89
+ 1160 17
= 1314 127
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 389 1321
imp 1322 89
imp 1309 1323
imp 1324 89
imp 398 1082
all 1326
imp 1327 89
imp 446 1328
imp 1329 89
imp 1330 89
imp 527 1331
imp 1332 89
imp 1211 1333
imp 1325 1334
all 1335
all 1336
all 1337
all 1338
imp 1081 89
all 1340
imp 1341 89
imp 405 1342
all 1343
all 1344
all 1345
all 1342
all 1347
imp 756 1102
imp 272 1349
all 1350
all 1351
all 1352
* 378 1
= 1354 163
imp 1355 89
all 1356
imp 1357 89
imp 756 1358
all 1359
all 1360
all 1361
imp 1034 89
imp 1358 756
imp 1363 1364
all 1365
all 1366
all 1367
= 268 394
imp 1369 89
all 1370
imp 1371 89
= 268 142
imp 1373 89
all 1374
imp 1375 89
= 59 542
imp 1377 89
all 1378
imp 1379 89
imp 398 527
imp 1380 1381
all 1382
imp 1383 89
imp 1376 1384
imp 1385 89
imp 1386 89
imp 1372 1387
imp 1388 89
* 17 394
= 59 1390
imp 1391 89
all 1392
imp 1393 89
* 17 142
= 59 1395
imp 1396 89
all 1397
imp 1398 89
* 17 127
= 59 1400
imp 1401 89
all 1402
imp 1403 89
imp 1399 1404
imp 1394 1405
imp 1389 1406
all 1407
all 1408
all 1409
all 1410
all 1411
imp 119 756
all 1413
all 1414
imp 298 785
imp 446 1416
all 1417
= 55 17
imp 1419 89
all 1420
imp 1421 89
imp 298 784
imp 446 1423
all 1424
imp 1425 89
imp 97 1426
imp 1427 89
imp 1428 89
imp 1422 1429
imp 1430 89
imp 1418 1431
all 1432
all 1433
imp 446 785
imp 298 1435
all 1436
= 59 378
imp 1438 89
all 1439
imp 1440 89
imp 1441 446
imp 446 1441
imp 1443 89
imp 1442 1444
imp 1445 89
imp 1437 1446
all 1447
all 1448
all 1449
imp 1418 1437
all 1451
all 1452
= 789 17
imp 1454 89
all 1455
imp 1456 89
imp 785 89
imp 1458 1054
imp 446 1459
all 1460
imp 1461 89
imp 1457 1462
imp 1463 89
imp 756 89
imp 1418 1465
imp 1465 1418
imp 1467 89
imp 1466 1468
imp 1469 89
imp 1464 1470
all 1471
all 1472
* 183 720
s 1474
= 7 1475
imp 1476 89
all 1477
imp 1478 89
v n9
* 1 1475
+ 1481 5
= 1480 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1479 1487
imp 1488 89
imp 1489 558
imp 541 1490
all 1491
all 1492
= 184 127
imp 1494 89
all 1495
imp 1496 89
= 394 673
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 671 1502
imp 1503 89
imp 1504 558
imp 1497 1505
imp 1493 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
all 1513
imp 713 911
all 1515
all 1516
imp 709 89
imp 1517 1518
imp 1519 89
imp 1520 89
imp 804 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
* 127 394
s 1530
+ 1531 1
= 1532 917
imp 1533 89
all 1534
imp 1535 89
+ 922 1530
= 17 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1536 1542
imp 1543 89
imp 1544 89
imp 914 1545
imp 1546 89
imp 1547 89
imp 804 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1529 1556
all 1557
all 1558
all 1559
= 789 5
imp 1561 89
all 1562
imp 1563 89
= 1 5
imp 1458 1565
imp 298 1566
all 1567
imp 1568 89
imp 1564 1569
imp 1570 89
= 592 967
imp 1572 89
all 1573
imp 1574 89
+ 972 142
= 17 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1575 1581
imp 1582 89
imp 1583 89
imp 965 1584
imp 1585 89
imp 1586 89
imp 804 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
* 5 1480
s 1596
+ 1597 1
= 1598 814
imp 1599 89
all 1600
imp 1601 89
+ 819 1596
= 142 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1602 1608
imp 1609 89
imp 355 1610
imp 541 1611
all 1612
all 1613
* 313 5
s 1615
= 592 1616
imp 1617 89
all 1618
imp 1619 89
* 1 1616
+ 1621 142
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
imp 1629 89
imp 1614 1630
imp 1631 89
imp 1632 89
imp 804 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 393 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 298 1647
imp 1595 1648
all 1649
all 1650
all 1651
imp 1571 1652
all 1653
imp 1529 259
all 1655
all 1656
imp 259 1657
all 1658
imp 1529 89
all 1660
imp 1661 89
all 1662
all 1663
imp 992 119
imp 1595 1665
all 1666
all 1667
all 1668
all 1669
imp 713 1611
all 1671
all 1672
imp 1673 1518
imp 1674 89
imp 1675 89
imp 804 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
+ 720 542
= 184 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 1611
all 1690
all 1691
* 394 127
s 1693
+ 1694 1
+ 542 142
s 1696
* 1697 5
s 1698
= 1695 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 1693
= 17 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
imp 1712 89
imp 1692 1713
imp 1714 89
imp 1715 89
imp 804 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1684 1724
all 1725
all 1726
imp 1529 1727
all 1728
all 1729
all 1730
= 184 720
imp 1732 89
all 1733
imp 1734 89
imp 1735 1611
all 1736
all 1737
* 891 5
s 1739
= 592 1740
imp 1741 89
all 1742
imp 1743 89
* 1 1740
+ 1745 142
= 17 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1744 1751
imp 1752 89
imp 1753 89
imp 1738 1754
imp 1755 89
imp 1756 89
imp 804 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 946 1611
all 1766
all 1767
imp 1768 981
imp 1769 89
imp 1770 89
imp 804 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 756
imp 1765 1780
imp 147 1781
all 1782
all 1783
all 1784
all 1785
all 1786
= 592 127
imp 1788 89
all 1789
imp 1790 89
s 161
+ 1792 1
= 1793 163
imp 1794 89
all 1795
imp 1796 89
imp 123 1797
imp 255 1798
imp 1791 1799
all 1800
all 1801
all 1802
all 1803
= 246 394
imp 1805 89
all 1806
imp 1807 89
imp 1779 123
imp 1765 1809
imp 147 1810
imp 1808 1811
all 1812
all 1813
all 1814
all 1815
all 1816
= 789 394
imp 1818 89
all 1819
imp 1820 89
imp 1779 201
imp 1765 1822
imp 1791 1823
imp 1821 1824
all 1825
all 1826
all 1827
all 1828
all 1829
* 720 542
= 184 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 1611
all 1836
all 1837
* 542 142
s 1839
* 1840 5
s 1841
= 695 1842
imp 1843 89
all 1844
imp 1845 89
* 1 1842
+ 1847 127
= 17 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1846 1853
imp 1854 89
imp 1855 89
imp 1838 1856
imp 1857 89
imp 1858 89
imp 804 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1529 1867
all 1868
all 1869
imp 1529 1870
all 1871
all 1872
all 1873
= 184 51
imp 1875 89
all 1876
imp 1877 89
imp 1878 874
all 1879
all 1880
* 788 5
s 1882
= 695 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 127
= 17 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
imp 1896 89
imp 1881 1897
imp 1898 89
imp 1899 89
imp 804 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
all 1908
imp 1909 89
imp 858 1910
imp 1911 89
imp 1912 89
imp 1874 1913
imp 1914 89
imp 1915 89
imp 1830 1916
imp 1917 89
imp 1918 89
imp 1787 1919
imp 1920 89
imp 1921 89
imp 1659 1922
imp 1923 89
imp 1924 89
imp 1654 1925
imp 1926 89
imp 1927 89
imp 776 1928
imp 1929 89
imp 1930 89
imp 773 1931
imp 1932 89
imp 1933 89
imp 769 1934
imp 1935 89
hyp
mp 746 1937 1937
mp 769 1937 1937
mp 773 1937 1937
mp 776 1937 1937
mp 1654 1937 1937
mp 1659 1937 1937
mp 1787 1937 1937
mp 1830 1937 1937
mp 1874 1937 1937
mp 858 1937 1937
mp 1909 1947 1937
intro 1948
mp 1912 1946 1949
intro 1950
mp 1915 1945 1951
intro 1952
mp 1918 1944 1953
intro 1954
mp 1921 1943 1955
intro 1956
mp 1924 1942 1957
intro 1958
mp 1927 1941 1959
intro 1960
mp 1930 1940 1961
intro 1962
mp 1933 1939 1963
intro 1964
mp 1936 1938 1965
intro 1966
intro 1967
imp 1878 828
all 1969
all 1970
imp 1971 1897
imp 1972 89
imp 1973 89
imp 804 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
spec 56 1 1937
* 127 142
s 1984
+ 1985 1
= 1986 1883
imp 1987 89
all 1988
imp 1989 89
+ 1888 1984
= 17 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1990 1996
imp 1997 89
imp 1998 89
imp 1971 1999
imp 2000 89
imp 2001 89
imp 804 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 855 2010
spec 1559 1 1937
spec 1558 0 2012
spec 2011 51 2013
spec 889 1 1937
mp 889 2014 2015
subst 1982 55 1 1983 2016
gen 2017
mp 1909 1968 2018
intro 2019
* 720 891
= 184 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 1611
all 2026
all 2027
* 542 591
s 2029
* 2030 5
s 2031
= 695 2032
imp 2033 89
all 2034
imp 2035 89
* 1 2032
+ 2037 127
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2036 2043
imp 2044 89
imp 2045 89
imp 2028 2046
imp 2047 89
imp 2048 89
imp 804 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 942 2057
all 2058
imp 1869 2059
all 2060
* 549 0
= 184 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 962
all 2067
all 2068
* 394 0
s 2070
* 2071 5
s 2072
= 695 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 127
= 17 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
imp 2086 89
imp 2069 2087
imp 2088 89
imp 2089 89
imp 804 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 855 2098
all 2099
ind 1869
* 720 0
= 184 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 1611
all 2107
all 2108
* 542 0
s 2110
* 2111 5
s 2112
= 695 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 127
= 17 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
imp 2126 89
imp 2109 2127
imp 2128 89
imp 2129 89
imp 804 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 808 911
all 2139
all 2140
imp 2141 844
imp 2142 89
imp 2143 89
imp 804 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 785
spec 857 5 1937
spec 2153 1 2154
mp 855 2155 1937
refl 1
law 2157
subst 1565 1 51 2156 2158
= 789 1616
imp 2160 89
all 2161
imp 2162 89
+ 1621 51
= 17 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2163 2169
imp 2170 89
imp 2171 89
imp 1614 2172
imp 2173 89
imp 2174 89
imp 804 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
* 17 0
* 127 0
= 1 2185
mul0 17
law 2187
refl 2184
law 2189
subst 2186 2184 0 2188 2190
spec 889 127 1937
subst 2183 0 2184 2191 2192
subst 2138 51 1 2159 2193
intro 2194
gen 2195
mp 2100 2101 2196
s 549
= 184 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 962
all 2203
all 2204
s 593
* 2206 5
s 2207
= 695 2208
imp 2209 89
all 2210
imp 2211 89
* 1 2208
+ 2213 127
= 17 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2212 2219
imp 2220 89
imp 2221 89
imp 2205 2222
imp 2223 89
imp 2224 89
imp 804 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
= 695 1740
imp 2234 89
all 2235
imp 2236 89
+ 1745 127
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2237 2243
imp 2244 89
imp 2245 89
imp 1738 2246
imp 2247 89
imp 2248 89
imp 804 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
* 1 142
= 5 2258
imp 2259 89
imp 2257 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2233 2265
imp 895 1611
all 2267
all 2268
imp 2269 931
imp 2270 89
imp 2271 89
imp 804 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
v n10
* 5 2281
s 2282
+ 2283 1
= 2284 814
imp 2285 89
all 2286
imp 2287 89
+ 819 2282
= 142 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2288 2294
imp 2295 89
imp 355 2296
imp 946 2297
all 2298
all 2299
imp 2300 981
imp 2301 89
imp 2302 89
imp 804 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
* 1 394
= 5 2312
imp 2313 89
imp 2311 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2280 2319
all 2320
spec 1003 17 1937
spec 2321 5 2322
spec 2266 1 2323
mp 942 2324 1937
* 1480 2198
= 184 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 2297
all 2331
all 2332
* 549 593
s 2334
* 2335 5
s 2336
= 592 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 142
= 17 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
imp 2350 89
imp 2333 2351
imp 2352 89
imp 2353 89
imp 804 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
s 720
* 2281 2363
= 184 2364
imp 2365 89
all 2366
imp 2367 89
v n11
* 5 2369
s 2370
+ 2371 1
= 2372 814
imp 2373 89
all 2374
imp 2375 89
+ 819 2370
= 142 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2376 2382
imp 2383 89
imp 355 2384
imp 2368 2385
all 2386
all 2387
s 2021
* 2389 5
s 2390
= 695 2391
imp 2392 89
all 2393
imp 2394 89
* 1 2391
+ 2396 127
= 17 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2395 2402
imp 2403 89
imp 2404 89
imp 2388 2405
imp 2406 89
imp 2407 89
imp 804 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
refl 5
law 2417
subst 1054 5 993 1937 2418
imp 541 2385
all 2420
all 2421
* 142 549
s 2423
+ 2424 1
= 2425 1616
imp 2426 89
all 2427
imp 2428 89
+ 1621 2423
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 89
imp 2422 2438
imp 2439 89
imp 2440 89
imp 804 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
+ 161 142
* 142 183
+ 1693 394
= 2452 1
+ 1395 142
* 394 313
= 1 2455
= 2455 1
+ 51 17
* 142 2458
+ 51 127
* 394 2460
= 2461 1
+ 142 1395
+ 394 1
+ 1 394
= 2464 2465
spec 15 142 1937
spec 2466 1395 2467
* 142 51
+ 2469 161
* 394 51
+ 2471 1693
= 2472 1
+ 142 161
+ 394 1693
= 2475 2464
= 1127 2312
spec 66 142 1937
spec 2477 17 2478
refl 2474
law 2480
subst 2476 161 1395 2479 2481
+ 1 1693
= 2472 2483
spec 53 142 1937
refl 2470
law 2486
subst 2484 2469 142 2485 2487
subst 2473 2474 2463 2482 2488
* 394 246
+ 2471 1127
= 2490 2491
* 542 8
* 542 5
* 542 1
+ 2494 2495
= 2493 2496
all 2497
spec 74 142 1937
spec 2498 51 2499
spec 2492 17 2500
subst 2462 2470 2463 2489 2501
subst 2462 2463 2454 2468 2502
= 2455 1127
= 313 1
+ 17 51
+ 1 127
= 128 2507
spec 15 17 1937
spec 2508 51 2509
+ 127 51
= 1 2511
= 2511 1
+ 17 0
s 2514
+ 127 0
s 2516
= 2517 208
add0 17
law 2519
refl 2515
law 2521
subst 2518 2514 17 2520 2522
addS 17 0
law 2524
subst 2513 2515 183 2523 2525
refl 2506
law 2527
subst 2512 2506 183 2526 2528
subst 2505 2506 2458 2510 2529
refl 2451
law 2531
subst 2504 183 2458 2530 2532
subst 2457 2459 2454 2503 2533
subst 2456 2451 2454 2534 2532
= 2452 2465
refl 2450
law 2537
subst 2536 161 1395 2479 2538
subst 2453 2454 2451 2535 2539
= 184 1480
imp 2541 89
all 2542
imp 2543 89
imp 2544 2297
all 2545
all 2546
+ 891 1
* 2198 5
s 2549
= 2548 2550
imp 2551 89
all 2552
imp 2553 89
* 1 2550
+ 2555 542
= 17 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2554 2561
imp 2562 89
imp 2563 89
imp 2547 2564
imp 2565 89
imp 2566 89
imp 804 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
= 184 2281
imp 2576 89
all 2577
imp 2578 89
imp 2579 2385
all 2580
all 2581
* 2363 5
s 2583
= 695 2584
imp 2585 89
all 2586
imp 2587 89
* 1 2584
+ 2589 127
= 17 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2588 2595
imp 2596 89
imp 2597 89
imp 2582 2598
imp 2599 89
imp 2600 89
imp 804 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
* 2281 720
+ 2610 2281
= 184 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 2385
all 2616
all 2617
s 1254
+ 2619 1
+ 1831 720
s 2621
* 2622 5
s 2623
= 2620 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 1254
= 17 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
imp 2637 89
imp 2618 2638
imp 2639 89
imp 2640 89
imp 804 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2609 2649
v n12
* 5 2651
s 2652
+ 2653 1
= 2654 814
imp 2655 89
all 2656
imp 2657 89
+ 819 2652
= 142 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2658 2664
imp 2665 89
imp 355 2666
imp 713 2667
all 2668
all 2669
imp 2670 1518
imp 2671 89
imp 2672 89
imp 804 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
* 2369 1480
+ 2682 542
= 184 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 2667
all 2688
all 2689
* 1480 549
+ 2691 142
s 2692
* 2693 5
s 2694
= 1695 2695
imp 2696 89
all 2697
imp 2698 89
* 1 2695
+ 2700 1693
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
imp 2708 89
imp 2690 2709
imp 2710 89
imp 2711 89
imp 804 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2681 2720
all 2721
= 184 2691
imp 2723 89
all 2724
imp 2725 89
imp 2726 2297
all 2727
all 2728
* 549 394
s 2730
* 2731 5
s 2732
= 695 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 127
= 17 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
imp 2746 89
imp 2729 2747
imp 2748 89
imp 2749 89
imp 804 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
= 184 2610
imp 2759 89
all 2760
imp 2761 89
imp 2762 2385
all 2763
all 2764
s 1831
* 2766 5
s 2767
= 695 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 127
= 17 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
imp 2781 89
imp 2765 2782
imp 2783 89
imp 2784 89
imp 804 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
v n13
* 5 2794
s 2795
+ 2796 1
= 2797 814
imp 2798 89
all 2799
imp 2800 89
+ 819 2795
= 142 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2801 2807
imp 2808 89
imp 355 2809
imp 713 2810
all 2811
all 2812
imp 2813 1518
imp 2814 89
imp 2815 89
imp 804 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
* 2651 2281
+ 2825 542
= 184 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 2810
all 2831
all 2832
+ 2610 142
s 2834
* 2835 5
s 2836
= 1695 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 1693
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
imp 2850 89
imp 2833 2851
imp 2852 89
imp 2853 89
imp 804 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2824 2862
all 2863
all 2864
imp 2793 2865
v n14
* 5 2867
s 2868
+ 2869 1
= 2870 814
imp 2871 89
all 2872
imp 2873 89
+ 819 2868
= 142 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2874 2880
imp 2881 89
imp 355 2882
imp 713 2883
all 2884
all 2885
imp 2886 1518
imp 2887 89
imp 2888 89
imp 804 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 1689 2883
all 2898
all 2899
imp 2900 1713
imp 2901 89
imp 2902 89
imp 804 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2897 2911
all 2912
all 2913
imp 2681 2914
all 2915
spec 1730 394 1937
spec 2916 161 2917
spec 2866 1 2918
imp 2257 2793
spec 2920 1 1937
mp 992 2921 1937
mp 2758 2919 2922
spec 2722 142 2923
spec 2650 127 2924
mp 2575 2925 1937
subst 2449 2450 2451 2540 2926
subst 2416 993 5 2419 2927
intro 2928
mp 994 1937 1937
intro 2930
intro 2931
mp 996 1937 2932
intro 2933
dne 2934
mp 994 2929 2935
intro 2936
mp 992 1937 1937
intro 2938
intro 2939
mp 996 1937 2940
intro 2941
dne 2942
mp 992 2937 2943
intro 2944
mp 997 2945 1937
mp 2362 1937 2946
intro 2947
gen 2948
mp 999 2325 2949
intro 2950
dne 2951
intro 2952
gen 2953
intro 2954
gen 2955
mp 2061 2197 2956
intro 2957
gen 2958
gen 2959
gen 2960
mp 1874 2020 2961
intro 2962
+ 1390 1
= 2964 5
imp 2965 89
all 2966
imp 2967 89
= 184 1390
imp 2969 89
all 2970
imp 2971 89
* 127 542
= 695 2973
imp 2974 89
all 2975
imp 2976 89
+ 2973 1
= 2978 5
imp 2979 89
all 2980
imp 2981 89
= 695 5
imp 2983 89
all 2984
imp 2985 89
imp 2982 2986
imp 2977 2987
= 592 17
imp 2989 89
all 2990
imp 2991 89
= 592 5
imp 2993 89
all 2994
imp 2995 89
imp 123 2996
imp 2992 2997
all 2998
* 5 142
spec 140 6 1937
spec 2999 3000 3001
spec 2988 1 3002
* 51 17
s 3004
+ 3005 1
= 3006 1390
imp 3007 89
all 3008
imp 3009 89
= 184 3005
imp 3011 89
all 3012
imp 3013 89
* 51 127
s 3015
= 695 3016
imp 3017 89
all 3018
imp 3019 89
+ 3016 1
= 3021 5
imp 3022 89
all 3023
imp 3024 89
imp 3025 2986
imp 3020 3026
spec 2999 791 3001
spec 3027 3000 3028
= 6 791
= 183 1
imp 3031 2986
spec 125 6 1937
spec 3032 791 3033
+ 51 5
= 1 3005
= 3005 1
+ 5 51
= 25 42
spec 15 5 1937
spec 3039 51 3040
= 1 2506
= 2506 1
+ 5 0
s 3044
= 2515 208
add0 5
law 3047
refl 3045
law 3049
subst 3046 3044 5 3048 3050
addS 5 0
law 3052
subst 3043 3045 6 3051 3053
refl 3038
law 3055
subst 3042 3038 6 3054 3056
= 3005 208
spec 56 5 1937
refl 791
law 3060
subst 3058 790 5 3059 3061
subst 3037 6 3038 3057 3062
subst 3037 3038 3035 3041 3063
subst 3036 791 3035 3064 3061
subst 3031 3038 3035 3041 3057
subst 3031 3035 791 3065 3066
mp 3030 3034 3067
mp 3014 3029 3068
* 394 17
+ 3070 1
= 3071 1390
imp 3072 89
all 3073
imp 3074 89
= 3006 3070
imp 3076 89
all 3077
imp 3078 89
* 542 127
= 3021 3080
imp 3081 89
all 3082
imp 3083 89
+ 3080 1
= 3085 5
imp 3086 89
all 3087
imp 3088 89
imp 3089 3025
imp 3084 3090
* 51 142
s 3092
+ 3093 1
= 3094 17
imp 3095 89
all 3096
imp 3097 89
= 3094 5
imp 3099 89
all 3100
imp 3101 89
imp 123 3102
imp 3098 3103
all 3104
spec 140 791 1937
spec 3105 1158 3106
spec 3091 3000 3107
= 25 17
imp 3109 89
all 3110
imp 3111 89
= 789 542
imp 3113 89
all 3114
imp 3115 89
= 3021 2494
imp 3117 89
all 3118
imp 3119 89
imp 136 3120
imp 523 3121
imp 3116 3122
= 789 549
imp 3124 89
all 3125
imp 3126 89
* 549 5
= 3006 3128
imp 3129 89
all 3130
imp 3131 89
imp 123 3132
imp 255 3133
imp 3127 3134
all 3135
= 789 127
imp 3137 89
all 3138
imp 3139 89
= 3006 163
imp 3141 89
all 3142
imp 3143 89
imp 123 3144
imp 255 3145
imp 3140 3146
all 3147
all 3148
spec 1803 51 1937
spec 3149 142 3150
spec 3136 5 3151
spec 3123 5 3152
mp 1821 3153 1937
= 695 2550
imp 3155 89
all 3156
imp 3157 89
+ 2555 127
= 17 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3158 3164
imp 3165 89
imp 3166 89
imp 2547 3167
imp 3168 89
imp 3169 89
imp 804 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 259
imp 713 2385
all 3180
all 3181
imp 3182 1518
imp 3183 89
imp 3184 89
imp 804 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 259
all 3194
spec 1658 142 1937
= 246 788
imp 3197 89
all 3198
imp 3199 89
imp 1564 259
imp 3200 3201
imp 123 259
imp 255 3203
all 3204
spec 140 51 1937
spec 3205 788 3206
spec 3202 142 3207
spec 117 51 1937
mp 3200 3208 3209
mp 1821 3210 1937
mp 1808 3196 3211
spec 3195 127 3212
spec 3179 5 3213
mp 1765 3214 1937
mp 255 3154 3215
spec 107 5 1937
mp 3112 3216 3217
mp 3079 3108 3218
= 1158 3000
= 3070 1
imp 3221 3089
spec 125 1158 1937
spec 3222 3000 3223
spec 2477 5 2478
mp 3220 3224 3225
mp 3075 3219 3226
mp 3010 3069 3227
mp 2972 3003 3228
= 184 2363
imp 3230 89
all 3231
imp 3232 89
imp 3233 1611
all 3234
all 3235
s 891
* 3237 5
s 3238
= 2425 3239
imp 3240 89
all 3241
imp 3242 89
* 1 3239
+ 3244 2423
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3243 3250
imp 3251 89
imp 3252 89
imp 3236 3253
imp 3254 89
imp 3255 89
imp 804 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
= 246 542
imp 3265 89
all 3266
imp 3267 89
+ 593 1
= 3269 142
imp 3270 89
all 3271
imp 3272 89
s 1480
= 184 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 2297
all 3279
all 3280
* 394 720
s 3282
+ 3283 1
s 2198
* 3285 5
s 3286
= 3284 3287
imp 3288 89
all 3289
imp 3290 89
* 1 3287
+ 3292 3282
= 17 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3291 3298
imp 3299 89
imp 3300 89
imp 3281 3301
imp 3302 89
imp 3303 89
imp 804 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 1735 2297
all 3313
all 3314
imp 3315 2246
imp 3316 89
imp 3317 89
imp 804 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 2982
imp 3312 3327
imp 3273 3328
imp 3268 3329
= 246 549
imp 3331 89
all 3332
imp 3333 89
= 2548 394
imp 3335 89
all 3336
imp 3337 89
s 2281
= 184 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 2385
all 3344
all 3345
s 2363
* 3347 5
s 3348
= 592 3349
imp 3350 89
all 3351
imp 3352 89
* 1 3349
+ 3354 142
= 17 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3353 3360
imp 3361 89
imp 3362 89
imp 3346 3363
imp 3364 89
imp 3365 89
imp 804 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 2544 2385
all 3375
all 3376
imp 3377 3167
imp 3378 89
imp 3379 89
imp 804 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 123
imp 3374 3389
imp 3338 3390
imp 3334 3391
all 3392
= 246 720
imp 3394 89
all 3395
imp 3396 89
+ 2198 1
= 3398 127
imp 3399 89
all 3400
imp 3401 89
s 2369
= 184 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 2667
all 3408
all 3409
s 3274
* 3411 5
s 3412
= 592 3413
imp 3414 89
all 3415
imp 3416 89
* 1 3413
+ 3418 142
= 17 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3417 3424
imp 3425 89
imp 3426 89
imp 3410 3427
imp 3428 89
imp 3429 89
imp 804 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 946 2667
all 3439
all 3440
imp 3441 981
imp 3442 89
imp 3443 89
imp 804 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 123
imp 3438 3453
imp 3402 3454
imp 3397 3455
all 3456
all 3457
= 246 1480
imp 3459 89
all 3460
imp 3461 89
imp 1735 2810
all 3463
all 3464
imp 3465 1754
imp 3466 89
imp 3467 89
imp 804 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 946 2810
all 3477
all 3478
imp 3479 981
imp 3480 89
imp 3481 89
imp 804 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 123
imp 3476 3491
imp 147 3492
imp 3462 3493
all 3494
all 3495
all 3496
spec 1816 142 1937
spec 3497 313 3498
spec 3458 17 3499
spec 3393 3000 3500
spec 3330 1 3501
mp 1808 3502 3211
mp 1791 3503 1937
* 127 720
s 3505
+ 3506 1
= 3507 3287
imp 3508 89
all 3509
imp 3510 89
+ 3292 3505
= 17 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3511 3517
imp 3518 89
imp 3519 89
imp 3281 3520
imp 3521 89
imp 3522 89
imp 804 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3178 3531
imp 895 2385
all 3533
all 3534
* 127 1480
s 3536
+ 3537 1
= 3538 917
imp 3539 89
all 3540
imp 3541 89
+ 922 3536
= 17 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3542 3548
imp 3549 89
imp 3550 89
imp 3535 3551
imp 3552 89
imp 3553 89
imp 804 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3193 3562
all 3563
spec 1559 142 1937
spec 3564 127 3565
spec 3532 5 3566
mp 1765 3567 1937
mp 3264 3504 3568
mp 1779 3569 1937
mp 2968 3229 3570
intro 3571
intro 3572
intro 3573
intro 3574
gen 3575
gen 3576
gen 3577
gen 3578
gen 3579
mp 1830 2963 3580
intro 3581
imp 207 136
imp 1102 3583
spec 759 5 1937
spec 3584 1 3585
= 2464 142
imp 3587 89
all 3588
imp 3589 89
= 3269 2550
imp 3591 89
all 3592
imp 3593 89
+ 2555 394
= 17 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3594 3600
imp 3601 89
imp 3602 89
imp 2547 3603
imp 3604 89
imp 3605 89
imp 804 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3326 1102
imp 3614 3615
imp 3590 3616
+ 542 1
= 3618 394
imp 3619 89
all 3620
imp 3621 89
= 592 2584
imp 3623 89
all 3624
imp 3625 89
+ 2589 142
= 17 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3626 3632
imp 3633 89
imp 3634 89
imp 2582 3635
imp 3636 89
imp 3637 89
imp 804 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3388 756
imp 3646 3647
imp 3622 3648
all 3649
+ 549 1
= 3651 127
imp 3652 89
all 3653
imp 3654 89
= 184 2369
imp 3656 89
all 3657
imp 3658 89
imp 3659 2667
all 3660
all 3661
* 3274 5
s 3663
= 592 3664
imp 3665 89
all 3666
imp 3667 89
* 1 3664
+ 3669 142
= 17 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 3668 3675
imp 3676 89
imp 3677 89
imp 3662 3678
imp 3679 89
imp 3680 89
imp 804 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3452 756
imp 3689 3690
imp 3655 3691
all 3692
all 3693
imp 3490 756
imp 3476 3695
imp 147 3696
all 3697
all 3698
all 3699
spec 1786 142 1937
spec 3700 127 3701
spec 3694 17 3702
spec 3650 5 3703
spec 3617 1 3704
mp 147 3705 1937
mp 1765 3706 1937
mp 1779 3707 1937
mp 756 3586 3708
= 0 1
imp 3710 89
imp 259 3711
spec 204 0 1937
spec 3712 1 3713
imp 3326 259
mp 1808 3196 1937
spec 3195 17 3716
spec 3715 1 3717
mp 1779 3718 1937
mp 259 3714 3719
subst 1565 1 0 1937 2158
mp 3710 3720 3721
intro 3722
mp 207 3709 3723
intro 3724
intro 3725
intro 3726
intro 3727
gen 3728
gen 3729
gen 3730
gen 3731
gen 3732
mp 1817 3582 3733
intro 3734
* 591 17
+ 3736 1
= 3737 163
imp 3738 89
all 3739
imp 3740 89
= 1793 3736
imp 3742 89
all 3743
imp 3744 89
* 593 127
= 1695 3746
imp 3747 89
all 3748
imp 3749 89
+ 3746 1
= 3751 5
imp 3752 89
all 3753
imp 3754 89
= 1695 5
imp 3756 89
all 3757
imp 3758 89
imp 3755 3759
imp 3750 3760
+ 1840 1
= 3762 17
imp 3763 89
all 3764
imp 3765 89
= 3762 5
imp 3767 89
all 3768
imp 3769 89
imp 123 3770
imp 3766 3771
all 3772
s 163
spec 140 3774 1937
spec 3773 1615 3775
spec 3761 70 3776
+ 161 51
+ 3778 1
= 3779 3736
imp 3780 89
all 3781
imp 3782 89
= 1793 3778
imp 3784 89
all 3785
imp 3786 89
+ 1693 51
= 1695 3788
imp 3789 89
all 3790
imp 3791 89
+ 3788 1
= 3793 5
imp 3794 89
all 3795
imp 3796 89
imp 3797 3759
imp 3792 3798
+ 163 51
spec 3773 3800 3775
spec 3799 1615 3801
= 3774 3800
= 1792 1
imp 3804 3759
spec 125 3774 1937
spec 3805 3800 3806
* 5 127
+ 51 3808
= 1 3778
= 3778 1
+ 3808 51
+ 1395 1
+ 1 1395
= 3813 3814
spec 15 3808 1937
spec 3815 51 3816
+ 1 51
= 3778 3818
= 1160 2258
spec 66 127 1937
spec 3820 5 3821
refl 3800
law 3823
subst 3819 163 3808 3822 3824
subst 3811 3812 3809 3817 3825
subst 3810 3800 3809 3826 3824
s 3808
+ 1395 51
= 1 3829
= 3829 1
+ 3808 0
s 3832
+ 1395 0
s 3834
= 3835 208
add0 3808
law 3837
refl 3833
law 3839
subst 3836 3832 3808 3838 3840
addS 3808 0
law 3842
subst 3831 3833 3828 3841 3843
refl 3812
law 3845
subst 3830 3812 3828 3844 3846
= 1792 208
refl 3774
law 3849
subst 3848 163 3808 3822 3850
subst 3804 3828 3812 3847 3851
subst 3804 3812 3809 3817 3852
subst 3804 3809 3800 3827 3853
mp 3803 3807 3854
mp 3787 3802 3855
+ 161 17
+ 3857 1
= 3858 3736
imp 3859 89
all 3860
imp 3861 89
= 3779 3857
imp 3863 89
all 3864
imp 3865 89
+ 1693 127
= 3793 3867
imp 3868 89
all 3869
imp 3870 89
+ 3867 1
= 3872 5
imp 3873 89
all 3874
imp 3875 89
imp 3876 3797
imp 3871 3877
+ 1839 51
+ 3879 1
= 3880 17
imp 3881 89
all 3882
imp 3883 89
= 3880 5
imp 3885 89
all 3886
imp 3887 89
imp 123 3888
imp 3884 3889
all 3890
+ 163 5
spec 140 3800 1937
spec 3891 3892 3893
spec 3878 1615 3894
= 162 161
imp 3896 89
all 3897
imp 3898 89
+ 1693 1
= 3900 1693
imp 3901 89
all 3902
imp 3903 89
+ 1693 5
= 3793 3905
imp 3906 89
all 3907
imp 3908 89
imp 259 3909
imp 3904 3910
+ 1839 1
= 3912 1839
imp 3913 89
all 3914
imp 3915 89
+ 1839 17
+ 3917 1
+ 1839 5
= 3918 3919
imp 3920 89
all 3921
imp 3922 89
imp 123 3923
imp 3916 3924
all 3925
+ 2730 1
= 3927 127
imp 3928 89
all 3929
imp 3930 89
+ 2730 17
+ 3932 1
= 3933 150
imp 3934 89
all 3935
imp 3936 89
imp 123 3937
imp 3931 3938
all 3939
all 3940
spec 159 163 1937
spec 3941 163 3942
spec 3926 51 3943
spec 3911 5 3944
spec 107 163 1937
mp 3899 3945 3946
mp 255 3947 1937
mp 3866 3895 3948
= 3892 1615
= 3857 1
imp 3951 3876
spec 125 3892 1937
spec 3952 1615 3953
+ 5 3808
= 1 3736
= 3736 1
* 2460 5
+ 51 142
* 3959 17
= 3960 1
+ 790 163
+ 3004 161
= 3963 1
+ 5 163
+ 17 161
= 3966 25
refl 3965
law 3968
subst 3967 163 3808 3822 3969
+ 1 161
= 3963 3971
refl 3962
law 3973
subst 3972 790 5 3059 3974
subst 3964 3965 3955 3970 3975
* 3959 1
+ 55 1160
= 3977 3978
* 3035 1
+ 55 59
= 3980 3981
all 3982
spec 80 51 1937
spec 3983 127 3984
spec 3979 5 3985
subst 3961 3962 3955 3976 3986
* 1 17
= 3736 3988
= 591 1
+ 1 142
= 143 3991
spec 15 127 1937
spec 3992 51 3993
+ 142 51
= 1 3995
= 3995 1
+ 142 0
s 3998
= 3999 208
add0 127
law 4001
refl 2517
law 4003
subst 4000 2516 127 4002 4004
addS 127 0
law 4006
subst 3997 2517 313 4005 4007
refl 2511
law 4009
subst 3996 2511 313 4008 4010
subst 3990 2511 2460 3994 4011
refl 1615
law 4013
subst 3989 313 2460 4012 4014
subst 3957 3958 3955 3987 4015
subst 3956 1615 3955 4016 4014
+ 3808 5
spec 3815 5 3816
= 3857 42
refl 3892
law 4021
subst 4020 163 3808 3822 4022
subst 3951 4018 3955 4019 4023
subst 3951 3955 1615 4017 4024
mp 3950 3954 4025
mp 3862 3949 4026
mp 3783 3856 4027
mp 3745 3777 4028
= 3751 1158
imp 4030 89
all 4031
imp 4032 89
imp 136 4033
imp 3273 4034
* 891 17
+ 4036 1
= 4037 1125
imp 4038 89
all 4039
imp 4040 89
imp 123 4041
imp 3338 4042
all 4043
* 2198 17
+ 4045 1
= 4046 163
imp 4047 89
all 4048
imp 4049 89
imp 123 4050
imp 3402 4051
all 4052
all 4053
spec 172 313 1937
spec 4054 17 4055
spec 4044 5 4056
spec 4035 1 4057
mp 1791 4058 1937
mp 123 4059 1937
mp 3741 4029 4060
intro 4061
intro 4062
intro 4063
gen 4064
gen 4065
gen 4066
gen 4067
mp 1804 3735 4068
intro 4069
imp 3193 89
all 4071
imp 2681 89
all 4073
imp 4074 89
spec 1663 394 1937
spec 4075 1 4076
= 1127 5
imp 4078 89
all 4079
imp 4080 89
imp 3377 3603
imp 4082 89
imp 4083 89
imp 804 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
s 3080
+ 4093 1
= 4094 2550
imp 4095 89
all 4096
imp 4097 89
+ 2555 3080
= 17 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4098 4104
imp 4105 89
imp 4106 89
imp 3377 4107
imp 4108 89
imp 4109 89
imp 804 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 2579 2667
all 4119
all 4120
* 549 142
s 4122
+ 4123 1
= 4124 2584
imp 4125 89
all 4126
imp 4127 89
+ 2589 4122
= 17 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 4128 4134
imp 4135 89
imp 4136 89
imp 4121 4137
imp 4138 89
imp 4139 89
imp 804 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4121 2598
imp 4149 89
imp 4150 89
imp 804 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
= 1158 1
imp 4159 4160
imp 4148 4161
imp 3659 2810
all 4163
all 4164
imp 4165 3678
imp 4166 89
imp 4167 89
imp 804 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
= 695 3664
imp 4177 89
all 4178
imp 4179 89
+ 3669 127
= 17 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4180 4186
imp 4187 89
imp 4188 89
imp 4165 4189
imp 4190 89
imp 4191 89
imp 804 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 119
imp 4176 4201
all 4202
imp 946 2883
all 4204
all 4205
imp 4206 1584
imp 4207 89
imp 4208 89
imp 804 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4206 981
imp 4218 89
imp 4219 89
imp 804 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 119
imp 4217 4229
all 4230
all 4231
spec 1669 542 1937
spec 4232 142 4233
spec 4203 268 4234
spec 4162 17 4235
imp 541 2667
all 4237
all 4238
= 4124 1616
imp 4240 89
all 4241
imp 4242 89
+ 1621 4122
= 17 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4251 89
imp 4239 4252
imp 4253 89
imp 4254 89
imp 804 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
+ 2369 549
= 184 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 2667
all 4269
all 4270
* 549 127
s 4272
+ 4273 1
+ 1480 394
s 4275
* 4276 5
s 4277
= 4274 4278
imp 4279 89
all 4280
imp 4281 89
* 1 4278
+ 4283 4272
= 17 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4282 4289
imp 4290 89
imp 4291 89
imp 4271 4292
imp 4293 89
imp 4294 89
imp 804 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 3452 4303
+ 2651 542
= 184 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 2810
all 4310
all 4311
* 720 127
s 4313
+ 4314 1
+ 2281 142
s 4316
* 4317 5
s 4318
= 4315 4319
imp 4320 89
all 4321
imp 4322 89
* 1 4319
+ 4324 4313
= 17 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4323 4330
imp 4331 89
imp 4332 89
imp 4312 4333
imp 4334 89
imp 4335 89
imp 804 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 2824 4344
all 4345
= 2548 2584
imp 4347 89
all 4348
imp 4349 89
+ 2589 542
= 17 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4350 4356
imp 4357 89
imp 4358 89
imp 2582 4359
imp 4360 89
imp 4361 89
imp 804 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 3662 4189
imp 4371 89
imp 4372 89
imp 804 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
+ 2794 542
= 184 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 2883
all 4387
all 4388
+ 2369 142
s 4390
* 4391 5
s 4392
= 1695 4393
imp 4394 89
all 4395
imp 4396 89
* 1 4393
+ 4398 1693
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4397 4404
imp 4405 89
imp 4406 89
imp 4389 4407
imp 4408 89
imp 4409 89
imp 804 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 2897 4418
all 4419
all 4420
imp 4381 4421
v n15
* 5 4423
s 4424
+ 4425 1
= 4426 814
imp 4427 89
all 4428
imp 4429 89
+ 819 4424
= 142 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4430 4436
imp 4437 89
imp 355 4438
imp 713 4439
all 4440
all 4441
imp 4442 1518
imp 4443 89
imp 4444 89
imp 804 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 1689 4439
all 4454
all 4455
imp 4456 1713
imp 4457 89
imp 4458 89
imp 804 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4453 4467
all 4468
all 4469
imp 2824 4470
all 4471
spec 1730 542 1937
spec 4472 394 4473
spec 4422 127 4474
mp 4370 4475 1937
spec 4346 5 4476
spec 4304 1 4477
mp 3193 4478 1937
subst 4263 505 142 1937 4479
mp 4118 4236 4480
mp 4092 4481 1937
= 268 268
= 1160 1158
imp 4484 89
spec 4485 1 1937
refl 268
law 4487
mp 4483 4486 4488
intro 4489
subst 4081 268 17 4482 4490
mp 1185 1937 4491
intro 4492
gen 4493
mp 4072 4077 4494
intro 4495
dne 4496
mp 272 1937 4497
intro 4498
gen 4499
mp 146 1937 4500
intro 4501
dne 4502
intro 4503
intro 4504
intro 4505
gen 4506
gen 4507
gen 4508
gen 4509
gen 4510
mp 1787 4070 4511
intro 4512
+ 720 891
= 184 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 1611
all 4519
all 4520
+ 542 591
s 4522
* 4523 5
s 4524
= 1695 4525
imp 4526 89
all 4527
imp 4528 89
* 1 4525
+ 4530 1693
= 17 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4529 4536
imp 4537 89
imp 4538 89
imp 4521 4539
imp 4540 89
imp 4541 89
imp 804 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 2280 4550
all 4551
imp 1726 4552
all 4553
imp 808 962
all 4555
all 4556
imp 4557 844
imp 4558 89
imp 4559 89
imp 804 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
+ 549 0
= 184 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 962
all 4574
all 4575
+ 394 0
s 4577
* 4578 5
s 4579
= 2620 4580
imp 4581 89
all 4582
imp 4583 89
* 1 4580
+ 4585 1254
= 17 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4584 4591
imp 4592 89
imp 4593 89
imp 4576 4594
imp 4595 89
imp 4596 89
imp 804 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4568 4605
all 4606
ind 1726
+ 720 0
= 184 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 1611
all 4614
all 4615
+ 542 0
s 4617
* 4618 5
s 4619
= 695 4620
imp 4621 89
all 4622
imp 4623 89
* 1 4620
+ 4625 127
= 17 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4624 4631
imp 4632 89
imp 4633 89
imp 4616 4634
imp 4635 89
imp 4636 89
imp 804 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
= 1 69
= 70 17
imp 808 1611
all 4648
all 4649
imp 4650 844
imp 4651 89
imp 4652 89
imp 804 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 785
spec 857 127 1937
spec 4662 1 4663
mp 4568 4664 1937
subst 1565 1 51 4665 2158
spec 53 5 1937
subst 4647 51 1 4666 4667
refl 59
law 4669
subst 4646 59 5 4668 4670
= 3269 1616
imp 4672 89
all 4673
imp 4674 89
+ 1621 394
= 17 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4675 4681
imp 4682 89
imp 4683 89
imp 1614 4684
imp 4685 89
imp 4686 89
imp 804 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
= 1 2516
refl 2514
law 4697
subst 4696 2514 17 2520 4698
subst 4695 17 2514 4699 1937
subst 4645 5 59 4671 4700
intro 4701
gen 4702
mp 4607 4608 4703
imp 2202 2297
all 4705
all 4706
imp 4707 2222
imp 4708 89
imp 4709 89
imp 804 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 1735 2385
all 4719
all 4720
imp 4721 2246
imp 4722 89
imp 4723 89
imp 804 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
* 1 542
= 5 4733
imp 4734 89
imp 4732 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4718 4740
imp 3535 931
imp 4742 89
imp 4743 89
imp 804 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
* 1 549
= 5 4753
imp 4754 89
imp 3452 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4752 4760
all 4761
spec 1003 142 1937
spec 4762 5 4763
spec 4741 1 4764
mp 2280 4765 1937
+ 1480 2198
= 184 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 2297
all 4772
all 4773
+ 549 593
s 4775
* 4776 5
s 4777
= 3762 4778
imp 4779 89
all 4780
imp 4781 89
* 1 4778
+ 4783 1839
= 17 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4782 4789
imp 4790 89
imp 4791 89
imp 4774 4792
imp 4793 89
imp 4794 89
imp 804 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
+ 2281 2363
= 184 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 2385
all 4809
all 4810
s 4514
* 4812 5
s 4813
= 695 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 127
= 17 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
imp 4827 89
imp 4811 4828
imp 4829 89
imp 4830 89
imp 804 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
* 268 394
* 1158 542
= 4841 1
* 127 2312
* 142 809
= 4844 1160
subst 1054 5 2312 1937 2418
refl 4843
law 4847
subst 4845 2312 5 4846 4848
* 1 1530
= 1 4844
= 4844 1
* 993 394
* 3000 1
* 5 1160
= 4854 4855
spec 86 1 1937
spec 85 127 4857
spec 4856 394 4858
= 4841 4733
spec 3820 1 3821
refl 4840
law 4862
subst 4860 268 993 4861 4863
= 1 4841
* 1158 1
* 142 59
= 4866 4867
* 1125 1
* 394 59
= 4869 4870
all 4871
spec 86 127 1937
spec 4872 1 4873
spec 4868 394 4874
subst 4865 4840 4843 4875 4863
subst 4852 4840 4853 4864 4876
subst 4852 4853 4850 4859 4877
subst 4851 4843 4850 4878 4848
subst 4842 4853 4850 4859 4864
subst 4842 4850 4843 4879 4880
subst 4842 4843 163 4849 4881
* 4122 1480
s 4883
+ 4884 1
= 4885 1616
imp 4886 89
all 4887
imp 4888 89
+ 1621 4883
= 17 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4889 4895
imp 4896 89
imp 4897 89
imp 2422 4898
imp 4899 89
imp 4900 89
imp 804 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
s 148
+ 142 183
+ 394 127
s 4912
= 4913 1
+ 17 142
+ 51 4915
+ 394 313
= 1 4917
= 4917 1
+ 142 2458
+ 394 2460
= 4921 1
+ 51 148
+ 51 4912
= 4924 246
spec 2466 17 2467
refl 4923
law 4927
subst 4925 148 4915 4926 4928
+ 394 246
+ 51 2464
= 4930 4931
+ 542 8
+ 5 3618
= 4933 4934
all 4935
spec 34 142 1937
spec 4936 51 4937
spec 4932 17 4938
subst 4922 4923 4916 4929 4939
= 4917 2464
refl 4911
law 4942
subst 4941 183 2458 2530 4943
subst 4919 4920 4916 4940 4944
subst 4918 4911 4916 4945 4943
+ 4915 51
+ 127 394
+ 4948 51
= 4949 1
+ 17 3959
+ 127 246
+ 51 128
= 4952 4953
+ 142 8
+ 5 143
= 4955 4956
all 4957
spec 34 17 1937
spec 4958 51 4959
spec 4954 142 4960
+ 17 3995
+ 394 51
+ 127 4963
= 4964 128
spec 2466 51 2467
refl 4962
law 4967
subst 4965 3995 3959 4966 4968
+ 4948 1
+ 127 2464
= 4970 4971
+ 142 5
+ 4973 1
= 4974 4955
all 4975
spec 23 17 1937
spec 4976 142 4977
spec 4972 51 4978
subst 4950 4962 4951 4969 4979
subst 4950 4951 4916 4961 4980
s 4915
= 1 4949
+ 4915 0
s 4984
+ 4948 0
s 4986
= 4987 208
add0 4915
law 4989
refl 4985
law 4991
subst 4988 4984 4915 4990 4992
addS 4915 0
law 4994
subst 4950 4985 4982 4993 4995
refl 4947
law 4997
subst 4983 4947 4982 4996 4998
= 4913 208
refl 4910
law 5001
subst 5000 148 4915 4926 5002
subst 4914 4982 4947 4999 5003
subst 4914 4947 4916 4981 5004
subst 4914 4916 4911 4946 5005
+ 1480 549
= 184 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 2297
all 5012
all 5013
+ 549 394
s 5015
* 5016 5
s 5017
= 4094 5018
imp 5019 89
all 5020
imp 5021 89
* 1 5018
+ 5023 3080
= 17 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5022 5029
imp 5030 89
imp 5031 89
imp 5014 5032
imp 5033 89
imp 5034 89
imp 804 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
+ 2281 720
= 184 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 2385
all 5049
all 5050
s 1685
* 5052 5
s 5053
= 695 5054
imp 5055 89
all 5056
imp 5057 89
* 1 5054
+ 5059 127
= 17 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5058 5065
imp 5066 89
imp 5067 89
imp 5051 5068
imp 5069 89
imp 5070 89
imp 804 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
s 5044
= 184 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 2385
all 5085
all 5086
s 5052
* 5088 5
s 5089
= 3538 5090
imp 5091 89
all 5092
imp 5093 89
* 1 5090
+ 5095 3536
= 17 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5094 5101
imp 5102 89
imp 5103 89
imp 5087 5104
imp 5105 89
imp 5106 89
imp 804 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5079 5115
imp 895 2667
all 5117
all 5118
* 127 2281
s 5120
+ 5121 1
= 5122 917
imp 5123 89
all 5124
imp 5125 89
+ 922 5120
= 17 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
imp 5134 89
imp 5119 5135
imp 5136 89
imp 5137 89
imp 804 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 2681 5146
all 5147
spec 1559 394 1937
spec 5148 148 5149
spec 5116 268 5150
= 4274 5054
imp 5152 89
all 5153
imp 5154 89
+ 5059 4272
= 17 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5155 5161
imp 5162 89
imp 5163 89
imp 5051 5164
imp 5165 89
imp 5166 89
imp 804 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 4732 5175
spec 5176 1 1937
mp 2311 5177 1937
mp 5043 5151 5178
subst 4909 4910 4911 5006 5179
subst 4839 4840 163 4882 5180
intro 5181
mp 2313 1937 1937
intro 5183
intro 5184
mp 2315 1937 5185
intro 5186
dne 5187
mp 2313 5182 5188
intro 5189
mp 2311 1937 1937
intro 5191
intro 5192
mp 2315 1937 5193
intro 5194
dne 5195
mp 2311 5190 5196
intro 5197
mp 2316 5198 1937
mp 4803 1937 5199
intro 5200
gen 5201
mp 2318 4766 5202
intro 5203
dne 5204
intro 5205
gen 5206
intro 5207
gen 5208
mp 4554 4704 5209
intro 5210
gen 5211
gen 5212
gen 5213
mp 1731 4513 5214
intro 5215
= 592 2208
imp 5217 89
all 5218
imp 5219 89
+ 2213 142
= 17 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5220 5226
imp 5227 89
imp 5228 89
imp 2205 5229
imp 5230 89
imp 5231 89
imp 804 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 2233 119
imp 5240 5241
all 5242
all 5243
imp 1668 5244
all 5245
= 592 791
imp 5247 89
all 5248
imp 5249 89
+ 796 142
= 17 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5250 5256
imp 5257 89
imp 5258 89
imp 2141 5259
imp 5260 89
imp 5261 89
imp 804 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 2152 119
imp 5270 5271
all 5272
all 5273
ind 1668
imp 4568 785
spec 857 17 1937
spec 5276 1 5277
mp 2152 5278 1937
subst 1565 1 51 5279 2158
spec 5276 5 5277
mp 5270 5281 1937
subst 1270 51 1 5280 5282
intro 5283
intro 5284
gen 5285
gen 5286
mp 5274 5275 5287
= 17 2258
imp 5289 89
imp 2257 5290
imp 5291 89
imp 5292 89
all 5293
= 695 3239
imp 5295 89
all 5296
imp 5297 89
+ 3244 127
= 17 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5298 5304
imp 5305 89
imp 5306 89
imp 3236 5307
imp 5308 89
imp 5309 89
imp 804 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 3178 2314
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5318 5323
imp 895 2297
all 5325
all 5326
imp 5327 931
imp 5328 89
imp 5329 89
imp 804 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 946 2385
all 5339
all 5340
imp 5341 981
imp 5342 89
imp 5343 89
imp 804 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 4735
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5338 5357
all 5358
spec 1003 127 1937
spec 5359 17 5360
spec 5324 5 5361
mp 5240 5362 1937
= 17 2312
imp 5364 89
imp 3178 5365
imp 5366 89
imp 5367 89
all 5368
= 592 3239
imp 5370 89
all 5371
imp 5372 89
+ 3244 142
= 17 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5373 5379
imp 5380 89
imp 5381 89
imp 3236 5382
imp 5383 89
imp 5384 89
imp 804 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
= 695 3287
imp 5394 89
all 5395
imp 5396 89
+ 3292 127
= 17 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5397 5403
imp 5404 89
imp 5405 89
imp 3281 5406
imp 5407 89
imp 5408 89
imp 804 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 2609 4735
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5417 5422
spec 4762 127 4763
spec 5423 5 5424
mp 5393 5425 1937
= 127 17
= 142 1
* 17 542
= 5429 1
mp 5364 1937 1937
intro 5431
intro 5432
mp 5366 1937 5433
intro 5434
dne 5435
refl 17
law 5437
subst 1035 17 2312 5436 5438
= 5429 4733
= 592 2550
imp 5441 89
all 5442
imp 5443 89
+ 2555 142
= 17 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 5452 89
imp 2547 5453
imp 5454 89
imp 5455 89
imp 804 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
= 3269 2584
imp 5465 89
all 5466
imp 5467 89
+ 2589 394
= 17 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5468 5474
imp 5475 89
imp 5476 89
imp 2582 5477
imp 5478 89
imp 5479 89
imp 804 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 2609 1270
imp 5488 5489
imp 4381 119
imp 3689 5491
all 5492
spec 5493 5 1937
spec 5490 1 5494
= 127 859
imp 5496 89
imp 5464 5497
mp 5464 1937 1937
intro 5499
intro 5500
mp 5498 1937 5501
intro 5502
dne 5503
mp 5464 5495 5504
mp 3178 1937 1937
intro 5506
intro 5507
mp 5366 1937 5508
intro 5509
dne 5510
mp 3178 5505 5511
refl 859
law 5513
subst 5440 5 1 5512 5514
subst 5430 2312 17 5439 5515
mp 5496 1937 1937
intro 5517
intro 5518
mp 5498 1937 5519
intro 5520
dne 5521
subst 5428 859 17 5516 5522
mp 5427 1937 5523
intro 5524
gen 5525
mp 5369 5426 5526
intro 5527
dne 5528
mp 37 1937 5529
intro 5530
gen 5531
mp 5294 5363 5532
intro 5533
dne 5534
intro 5535
intro 5536
gen 5537
gen 5538
intro 5539
gen 5540
mp 5246 5288 5541
gen 5542
mp 1670 5216 5543
intro 5544
imp 942 89
all 5546
imp 5547 89
imp 1662 5548
all 5549
imp 855 89
all 5551
imp 5552 89
ind 1662
spec 5551 51 1937
mp 889 5555 2015
intro 5556
mp 5553 5554 5557
imp 2233 89
all 5559
imp 5560 89
spec 5559 3988 1937
s 2973
+ 5563 1
= 5564 2208
imp 5565 89
all 5566
imp 5567 89
+ 2213 2973
= 17 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5568 5574
imp 5575 89
imp 5576 89
imp 2205 5577
imp 5578 89
imp 5579 89
imp 804 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 992 5588
* 127 549
s 5590
+ 5591 1
= 5592 917
imp 5593 89
all 5594
imp 5595 89
+ 922 5590
= 17 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5596 5602
imp 5603 89
imp 5604 89
imp 2269 5605
imp 5606 89
imp 5607 89
imp 804 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 1684 5616
all 5617
spec 1559 17 1937
spec 5618 5 5619
spec 5589 1 5620
mp 1529 5621 1937
mp 1556 5562 5622
intro 5623
mp 5561 1937 5624
intro 5625
gen 5626
mp 1661 1937 5627
intro 5628
dne 5629
intro 5630
gen 5631
mp 5550 5558 5632
gen 5633
mp 1664 5545 5634
intro 5635
imp 942 259
all 5637
imp 1656 5638
all 5639
imp 855 259
all 5641
ind 1656
spec 107 51 1937
subst 259 51 1 2159 5644
intro 5645
gen 5646
mp 5642 5643 5647
subst 1054 5 993 2935 2418
spec 266 1 1937
spec 265 127 5650
imp 2257 259
spec 5652 1 1937
mp 992 5653 2943
mp 259 5651 5654
mp 389 5655 1937
subst 259 993 5 5649 5656
mp 255 1937 5657
intro 5658
gen 5659
mp 999 2325 5660
intro 5661
dne 5662
intro 5663
gen 5664
intro 5665
gen 5666
mp 5640 5648 5667
intro 5668
gen 5669
mp 1659 5636 5670
intro 5671
= 8 591
imp 5673 89
all 5674
imp 5675 89
imp 5676 1642
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 298 5681
imp 5240 5682
all 5683
all 5684
imp 1651 5685
all 5686
imp 541 962
all 5688
all 5689
imp 5690 1630
imp 5691 89
imp 5692 89
imp 804 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 1007 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 298 5707
imp 5270 5708
all 5709
all 5710
ind 1651
= 2 0
imp 5713 89
all 5714
imp 5715 89
imp 2152 89
imp 5716 5717
imp 5718 89
spec 5705 0 1937
spec 107 0 1937
mp 5716 1937 5721
spec 786 1 1937
subst 756 5 51 5282 1937
mp 784 5723 5724
subst 1565 1 51 5725 2158
spec 889 17 1937
subst 4568 51 1 5726 5727
mp 2152 5722 5728
intro 5729
mp 5719 5720 5730
intro 5731
intro 5732
intro 5733
gen 5734
gen 5735
mp 5711 5712 5736
= 8 593
imp 5738 89
all 5739
imp 5740 89
imp 541 2297
all 5742
all 5743
imp 5744 4684
imp 5745 89
imp 5746 89
imp 804 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5741 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
= 1127 17
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
= 8 394
imp 5767 89
all 5768
imp 5769 89
imp 5770 5756
imp 5771 89
imp 5772 89
all 5773
= 8 542
imp 5775 89
all 5776
imp 5777 89
imp 2422 1630
imp 5779 89
imp 5780 89
imp 804 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5778 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 298 5795
imp 5464 5796
= 8 549
imp 5798 89
all 5799
imp 5800 89
imp 4239 1630
imp 5802 89
imp 5803 89
imp 804 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5801 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 298 5818
imp 3646 5819
all 5820
spec 5821 1 1937
spec 5797 5 5822
mp 2257 5823 1937
= 70 859
imp 5825 89
all 5826
imp 5827 89
imp 5828 756
imp 756 5828
imp 5830 89
imp 5829 5831
imp 1380 785
imp 446 5833
all 5834
= 59 549
imp 5836 89
all 5837
imp 5838 89
imp 5839 785
imp 298 5840
all 5841
= 59 5429
imp 5843 89
all 5844
imp 5845 89
imp 5846 298
imp 298 5846
imp 5848 89
imp 5847 5849
imp 5850 89
imp 5842 5851
spec 1449 1 1937
spec 1448 142 5853
spec 5852 5 5854
imp 1380 1435
all 5856
imp 5839 1416
all 5858
imp 5859 5842
spec 1452 142 1937
spec 5860 5 5861
imp 5857 5766
imp 5766 5857
imp 5864 89
imp 5863 5865
= 1 394
imp 1458 5867
imp 1380 5868
all 5869
imp 5870 89
imp 1821 5871
imp 5872 89
= 1 542
imp 1458 5874
imp 5839 5875
all 5876
imp 5877 89
imp 3116 5878
imp 5879 89
= 2495 5
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5859 5885
imp 5885 5859
imp 5887 89
imp 5886 5888
imp 5889 89
imp 5880 5890
spec 1472 142 1937
spec 5891 5 5892
mp 5873 5893 1937
mp 5864 1937 1937
intro 5895
intro 5896
mp 5866 5894 5897
intro 5898
dne 5899
mp 5766 5900 1937
mp 5857 5862 5901
mp 5835 5855 5902
mp 5829 1937 1937
intro 5904
intro 5905
mp 5832 5903 5906
intro 5907
dne 5908
subst 1102 17 2258 1937 1937
mp 5828 5909 5910
mp 756 5824 5911
= 8 891
imp 5913 89
all 5914
imp 5915 89
= 2548 1616
imp 5917 89
all 5918
imp 5919 89
+ 1621 542
= 17 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5920 5926
imp 5927 89
imp 5928 89
imp 2422 5929
imp 5930 89
imp 5931 89
imp 804 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5916 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
spec 5944 1 1937
= 2464 593
imp 5948 89
all 5949
imp 5950 89
= 25 542
imp 5952 89
all 5953
imp 5954 89
= 3618 5
imp 5956 89
all 5957
imp 5958 89
imp 5959 123
imp 5955 5960
spec 140 1 1937
spec 139 142 5962
spec 5961 591 5963
mp 5770 5964 1937
spec 117 142 1937
mp 5951 5965 5966
mp 5741 1937 5967
mp 5755 5968 1937
intro 5969
mp 5758 5947 5970
intro 5971
intro 5972
mp 5755 1937 1937
intro 5974
intro 5975
mp 5771 1937 5976
intro 5977
dne 5978
mp 5755 5973 5979
intro 5980
mp 5770 1937 1937
intro 5982
intro 5983
mp 5771 1937 5984
intro 5985
dne 5986
mp 5770 5981 5987
intro 5988
mp 5772 5989 1937
mp 5946 1937 5990
intro 5991
gen 5992
mp 5774 5912 5993
intro 5994
dne 5995
mp 5761 1937 5996
intro 5997
= 8 2198
imp 5999 89
all 6000
imp 6001 89
= 3398 1616
imp 6003 89
all 6004
imp 6005 89
+ 1621 549
= 17 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6006 6012
imp 6013 89
imp 6014 89
imp 4239 6015
imp 6016 89
imp 6017 89
imp 804 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6002 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 4239 4684
imp 6033 89
imp 6034 89
imp 804 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 5801 6044
imp 6045 89
imp 6046 89
all 6047
= 70 127
imp 6049 89
all 6050
imp 6051 89
= 2548 3664
imp 6053 89
all 6054
imp 6055 89
+ 3669 542
= 17 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6056 6062
imp 6063 89
imp 6064 89
imp 3662 6065
imp 6066 89
imp 6067 89
imp 804 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
= 8 720
imp 6077 89
all 6078
imp 6079 89
imp 541 2810
all 6081
all 6082
imp 6083 1630
imp 6084 89
imp 6085 89
imp 804 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6080 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 527 6100
imp 6076 6101
= 184 2651
imp 6103 89
all 6104
imp 6105 89
imp 6106 2810
all 6107
all 6108
* 3339 5
s 6110
= 592 6111
imp 6112 89
all 6113
imp 6114 89
* 1 6111
+ 6116 142
= 17 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6115 6122
imp 6123 89
imp 6124 89
imp 6109 6125
imp 6126 89
imp 6127 89
imp 804 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
= 8 1480
imp 6137 89
all 6138
imp 6139 89
imp 541 2883
all 6141
all 6142
imp 6143 1630
imp 6144 89
imp 6145 89
imp 804 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6140 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 298 6160
imp 6136 6161
all 6162
spec 6163 17 1937
spec 6102 5 6164
mp 5488 6165 1937
spec 6050 1 1937
= 549 208
imp 6168 89
all 6169
= 542 0
imp 6171 89
spec 213 542 1937
= 0 542
spec 3712 542 3713
spec 3202 542 3207
mp 3200 6176 3209
= 59 720
imp 6178 89
all 6179
imp 6180 89
= 1 549
imp 1458 6182
imp 6181 6183
all 6184
imp 6185 89
imp 3127 6186
mp 3127 1937 1937
intro 6188
intro 6189
mp 6187 1937 6190
intro 6191
dne 6192
mp 3127 6177 6193
mp 3334 6175 6194
refl 542
law 6196
subst 6182 542 0 1937 6197
mp 6174 6195 6198
intro 6199
mp 6172 6173 6200
= 69 127
* 69 208
* 127 208
= 6203 6204
* 378 208
* 142 208
= 6206 6207
= 378 142
imp 6208 6209
* 1254 208
= 6211 236
= 1254 5
imp 6212 6213
all 6214
spec 244 69 1937
spec 6215 127 6216
spec 6210 1 6217
= 1354 1160
* 378 720
= 6220 1
* 549 17
* 6222 5
* 4313 17
= 6224 1
= 542 1
refl 5590
law 6227
subst 6226 5590 5590 6228 1937
subst 3221 394 5590 6229 1937
= 3988 3070
= 1 4313
refl 6222
law 6233
subst 6232 6222 142 1937 6234
refl 1158
law 6236
subst 6231 142 6222 6235 6237
subst 6225 1158 5590 6230 6238
* 17 549
* 5 6240
= 1 6224
* 6240 5
* 3505 17
= 6244 1
* 17 896
* 17 720
* 127 6247
= 6248 1
* 5 17
* 6250 549
* 1400 1
* 17 268
= 6252 6253
* 163 1
* 127 59
= 6255 6256
all 6257
spec 86 5 1937
spec 6258 17 6259
spec 6254 549 6260
* 69 549
* 1 720
= 6220 6263
= 268 993
spec 66 17 1937
spec 6265 5 6266
refl 6262
law 6268
subst 6264 69 6250 6267 6269
= 1 6220
* 127 70
= 1354 6272
all 4868
spec 86 17 1937
spec 6274 5 6275
spec 6273 549 6276
subst 6271 6262 6246 6277 6269
subst 6249 6262 6251 6270 6278
subst 6249 6251 6241 6261 6279
* 17 3128
* 720 17
* 127 6282
= 6283 268
* 720 1
= 6285 6263
spec 66 549 1937
spec 6286 5 6287
refl 6281
law 6289
subst 6284 3128 896 6288 6290
* 3505 1
* 127 6285
= 6292 6293
spec 6274 549 6275
spec 6294 5 6295
subst 6245 6281 6246 6291 6296
subst 6245 6246 6241 6280 6297
= 6224 3988
spec 6286 17 6287
refl 6223
law 6301
subst 6299 6222 6240 6300 6302
subst 6225 6243 6241 6298 6303
subst 6242 6223 6241 6304 6302
subst 6221 6251 6241 6261 6270
subst 6221 6241 6223 6305 6306
subst 6221 6223 5590 6239 6307
subst 6219 549 208 1937 6308
mp 6205 6218 6309
mp 6202 1937 6310
intro 6311
gen 6312
mp 6170 6201 6313
intro 6314
dne 6315
mp 295 6167 6316
intro 6317
mp 6052 6166 6318
= 8 2363
imp 6320 89
all 6321
imp 6322 89
+ 2363 1
= 6324 1616
imp 6325 89
all 6326
imp 6327 89
+ 1621 720
= 17 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
imp 6336 89
imp 6083 6337
imp 6338 89
imp 6339 89
imp 804 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6323 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
= 7 2198
imp 6355 89
all 6356
imp 6357 89
= 184 593
imp 6359 89
all 6360
imp 6361 89
imp 6362 2667
all 6363
all 6364
s 313
* 6366 5
s 6367
= 3398 6368
imp 6369 89
all 6370
imp 6371 89
* 1 6368
+ 6373 549
= 17 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6372 6379
imp 6380 89
imp 6381 89
imp 6365 6382
imp 6383 89
imp 6384 89
imp 804 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6358 6394
imp 6395 89
spec 6352 208 1937
spec 190 1 1937
spec 189 542 6398
mp 5801 6399 1937
mp 6358 1937 6400
imp 895 2810
all 6402
all 6403
imp 6404 931
imp 6405 89
imp 6406 89
imp 804 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
= 3505 1
subst 6232 6222 6240 6300 6234
subst 6416 6222 142 1937 6417
* 127 2369
s 6419
+ 6420 1
= 6421 917
imp 6422 89
all 6423
imp 6424 89
+ 922 6419
= 17 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6425 6431
imp 6432 89
imp 6433 89
imp 6404 6434
imp 6435 89
imp 6436 89
imp 804 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 2824 6445
imp 895 2883
all 6447
all 6448
* 127 2651
s 6450
+ 6451 1
= 6452 917
imp 6453 89
all 6454
imp 6455 89
+ 922 6450
= 17 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6456 6462
imp 6463 89
imp 6464 89
imp 6449 6465
imp 6466 89
imp 6467 89
imp 804 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 2897 6476
all 6477
spec 1559 549 1937
spec 6478 1 6479
spec 6446 17 6480
mp 6043 6481 1937
subst 6415 6240 142 6418 6482
mp 6393 6401 6483
intro 6484
mp 6396 6397 6485
intro 6486
intro 6487
mp 6043 1937 1937
intro 6489
intro 6490
mp 6045 1937 6491
intro 6492
dne 6493
mp 6043 6488 6494
intro 6495
mp 5801 1937 1937
intro 6497
intro 6498
mp 6045 1937 6499
intro 6500
dne 6501
mp 5801 6496 6502
intro 6503
mp 6046 6504 1937
mp 6354 1937 6505
intro 6506
gen 6507
mp 6048 6319 6508
intro 6509
dne 6510
mp 6032 1937 6511
intro 6512
gen 6513
mp 1375 1937 6514
intro 6515
dne 6516
mp 5946 1937 6517
intro 6518
gen 6519
mp 5764 1937 6520
intro 6521
dne 6522
mp 5761 1937 6523
intro 6524
mp 5766 5998 6525
intro 6526
dne 6527
intro 6528
mp 5289 1937 1937
intro 6530
intro 6531
mp 5291 1937 6532
intro 6533
dne 6534
mp 5289 6529 6535
intro 6536
mp 2257 1937 1937
intro 6538
intro 6539
mp 5291 1937 6540
intro 6541
dne 6542
mp 2257 6537 6543
intro 6544
mp 5292 6545 1937
mp 5761 1937 6546
intro 6547
gen 6548
mp 5294 5363 6549
intro 6550
dne 6551
intro 6552
intro 6553
gen 6554
gen 6555
intro 6556
gen 6557
mp 5687 5737 6558
intro 6559
gen 6560
mp 1654 5672 6561
intro 6562
* 142 542
s 6564
+ 6565 1
= 6566 2208
imp 6567 89
all 6568
imp 6569 89
+ 2213 6564
= 17 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6570 6576
imp 6577 89
imp 6578 89
imp 2205 6579
imp 6580 89
imp 6581 89
imp 804 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
* 394 549
s 6591
+ 6592 1
= 6593 3239
imp 6594 89
all 6595
imp 6596 89
+ 3244 6591
= 17 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6597 6603
imp 6604 89
imp 6605 89
imp 3236 6606
imp 6607 89
imp 6608 89
imp 804 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
= 7 411
imp 6618 89
all 6619
imp 6620 89
* 1 411
+ 6622 5
= 542 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6621 6628
imp 6629 89
imp 6630 355
imp 3233 6631
all 6632
all 6633
imp 6634 89
imp 6605 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 558 355
imp 3278 6643
all 6644
all 6645
imp 6646 89
imp 5405 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
= 1480 722
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 719 6660
imp 6661 89
imp 6662 355
imp 713 6663
all 6664
all 6665
imp 6666 89
imp 709 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
all 6675
all 6676
spec 745 5 1937
spec 6677 1 6678
spec 743 313 6679
spec 6655 1395 6680
* 542 720
s 6682
+ 6683 1
= 6684 3287
imp 6685 89
all 6686
imp 6687 89
+ 3292 6682
= 17 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6688 6694
imp 6695 89
imp 6696 89
imp 3281 6697
imp 6698 89
imp 6699 89
imp 804 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
* 549 1480
s 6709
+ 6710 1
= 6711 3349
imp 6712 89
all 6713
imp 6714 89
+ 3354 6709
= 17 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6715 6721
imp 6722 89
imp 6723 89
imp 3346 6724
imp 6725 89
imp 6726 89
imp 804 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
= 127 797
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 795 6740
imp 6741 89
= 394 348
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 337 6747
imp 6748 89
= 394 2289
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 2288 6754
imp 6755 89
imp 6749 6756
imp 3278 6757
all 6758
all 6759
= 127 6689
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6688 6765
imp 6766 89
imp 6767 89
imp 6760 6768
imp 6769 89
imp 6770 89
imp 6742 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
spec 6733 5 1937
spec 6774 1 1937
= 789 3016
imp 6779 89
all 6780
imp 6781 89
* 1 3016
+ 6783 51
= 142 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6782 6789
imp 6790 89
= 246 891
imp 6792 89
all 6793
imp 6794 89
= 246 2198
imp 6796 89
all 6797
imp 6798 89
= 7 3093
imp 6800 89
all 6801
imp 6802 89
* 1 3093
+ 6804 5
= 394 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6803 6810
imp 6811 89
= 7 3005
imp 6813 89
all 6814
imp 6815 89
* 1 3005
+ 6817 5
= 127 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6816 6823
imp 6824 89
imp 6812 6825
imp 6799 6826
spec 6633 0 1937
spec 6827 51 6828
spec 250 394 1937
mp 6795 6829 6830
mp 6791 6831 1937
mp 804 1937 6832
= 5 549
imp 6834 89
* 812 394
s 6836
= 1598 6837
imp 6838 89
all 6839
imp 6840 89
* 1 6837
+ 6842 1596
= 542 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 6841 6848
imp 6849 89
+ 812 1
= 6851 2363
imp 6852 89
all 6853
imp 6854 89
+ 6366 1
= 6856 3274
imp 6857 89
all 6858
imp 6859 89
* 6366 542
s 6861
= 7 6862
imp 6863 89
all 6864
imp 6865 89
* 1 6862
+ 6867 5
= 549 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6866 6873
imp 6874 89
* 6366 142
s 6876
= 7 6877
imp 6878 89
all 6879
imp 6880 89
* 1 6877
+ 6882 5
= 394 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6881 6888
imp 6889 89
imp 6875 6890
imp 6860 6891
imp 729 6630
imp 3343 6893
all 6894
spec 6895 6 1937
spec 6892 6263 6896
= 6856 6
imp 6898 89
all 6899
imp 6900 89
imp 2986 6901
spec 190 6 1937
spec 6902 549 6903
mp 1735 6904 1937
mp 6855 6897 6905
= 695 1480
imp 6907 89
all 6908
imp 6909 89
* 313 542
s 6911
= 7 6912
imp 6913 89
all 6914
imp 6915 89
* 1 6912
+ 6917 5
= 549 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6916 6923
imp 6924 89
= 2284 6862
imp 6926 89
all 6927
imp 6928 89
+ 6867 2282
= 549 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6929 6935
imp 6936 89
imp 6925 6937
imp 6910 6938
* 812 549
s 6940
= 2372 6941
imp 6942 89
all 6943
imp 6944 89
* 1 6941
+ 6946 2370
= 720 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6945 6952
imp 6953 89
imp 729 6954
imp 2579 6955
all 6956
spec 6957 5 1937
spec 6939 1 6958
mp 1735 6959 1937
all 6895
imp 3407 1490
all 6962
all 6963
= 695 3274
imp 6965 89
all 6966
imp 6967 89
imp 654 6925
imp 6968 6969
imp 6964 6970
s 2651
= 184 6972
imp 6973 89
all 6974
imp 6975 89
* 183 1480
s 6977
= 7 6978
imp 6979 89
all 6980
imp 6981 89
* 1 6978
+ 6983 5
= 2281 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6982 6989
imp 6990 89
imp 6991 729
imp 6976 6992
all 6993
all 6994
imp 6630 729
imp 3343 6996
imp 6995 6997
all 6998
* 183 2281
s 7000
= 7 7001
imp 7002 89
all 7003
imp 7004 89
* 1 7001
+ 7006 5
= 2369 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7005 7012
imp 7013 89
imp 7014 1489
imp 541 7015
all 7016
all 7017
imp 558 1489
imp 1497 7019
imp 7018 7020
all 7021
all 7022
* 183 2369
s 7024
= 7 7025
imp 7026 89
all 7027
imp 7028 89
* 1 7025
+ 7030 5
= 2651 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7029 7036
imp 7037 89
= 2281 551
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 548 7043
imp 7044 89
imp 7038 7045
imp 541 7046
all 7047
all 7048
= 720 673
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 671 7054
imp 7055 89
imp 7056 6991
imp 1497 7057
imp 7049 7058
all 7059
all 7060
all 7061
* 183 2651
s 7063
= 7 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 5
= 2794 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
imp 7077 558
imp 541 7078
all 7079
all 7080
imp 1504 7014
imp 1497 7082
imp 7081 7083
all 7084
all 7085
all 7086
all 7087
= 2867 1482
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 1479 7093
imp 7094 89
imp 7095 558
imp 541 7096
all 7097
all 7098
= 2651 551
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 548 7104
imp 7105 89
imp 1504 7106
imp 1497 7107
imp 7099 7108
all 7109
all 7110
all 7111
all 7112
all 7113
spec 1513 394 1937
spec 7114 142 7115
spec 7088 127 7116
spec 7062 17 7117
spec 7023 2198 7118
spec 6999 5 7119
spec 6971 1 7120
mp 6961 7121 1937
mp 3233 7122 1937
mp 355 7123 1937
mp 6630 6960 7124
mp 6850 6906 7125
intro 7126
= 25 720
imp 7128 89
all 7129
imp 7130 89
imp 1271 2986
imp 136 7132
spec 225 5 1937
spec 7133 549 7134
= 695 6
imp 7136 89
all 7137
imp 7138 89
imp 7139 136
spec 282 5 1937
spec 7140 549 7141
mp 3233 7142 1937
mp 7131 7135 7143
mp 6835 7144 1937
mp 1735 7127 7145
mp 1610 1937 7146
intro 7147
* 17 2281
s 7149
+ 7150 1
s 6
* 7152 142
s 7153
= 7151 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 7149
= 394 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
subst 1054 5 549 1937 2418
* 3411 142
s 7169
= 2284 7170
imp 7171 89
all 7172
imp 7173 89
* 1 7170
+ 7175 2282
= 394 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7174 7181
imp 7182 89
* 2363 127
s 7184
= 7 7185
imp 7186 89
all 7187
imp 7188 89
* 1 7185
+ 7190 5
= 142 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7189 7196
imp 7197 89
= 3398 7185
imp 7199 89
all 7200
imp 7201 89
+ 7190 549
= 142 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7202 7208
imp 7209 89
* 3274 142
s 7211
= 6324 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 720
= 394 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
= 7 7212
imp 7226 89
all 7227
imp 7228 89
+ 7217 5
= 394 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7229 7235
imp 7236 89
= 549 1
imp 7237 7238
imp 7225 7239
* 3339 394
s 7241
= 184 7242
imp 7243 89
all 7244
imp 7245 89
* 1 7242
+ 7247 17
= 542 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7246 7253
imp 7254 89
= 7 7242
imp 7256 89
all 7257
imp 7258 89
+ 7247 5
= 542 7260
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 7259 7265
imp 7266 89
imp 7267 119
imp 7255 7268
all 7269
= 184 6912
imp 7271 89
all 7272
imp 7273 89
+ 6917 17
= 549 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
imp 6925 119
imp 7282 7283
all 7284
all 7285
= 720 492
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 490 7291
imp 7292 89
= 720 647
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 646 7298
imp 7299 89
imp 7300 119
imp 7293 7301
all 7302
all 7303
all 7304
spec 660 127 1937
spec 7305 17 7306
spec 7286 549 7307
spec 7270 542 7308
spec 7240 1 7309
* 2363 394
s 7311
= 3398 7312
imp 7313 89
all 7314
imp 7315 89
* 1 7312
+ 7317 549
= 542 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7316 7323
imp 7324 89
= 6324 2363
imp 7326 89
all 7327
imp 7328 89
+ 3274 1
= 7330 3274
imp 7331 89
all 7332
imp 7333 89
* 3274 542
s 7335
= 7 7336
imp 7337 89
all 7338
imp 7339 89
* 1 7336
+ 7341 5
= 549 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7340 7347
imp 7348 89
imp 7349 7237
imp 7334 7350
spec 6895 549 1937
spec 7351 542 7352
spec 107 2198 1937
mp 7329 7353 7354
mp 7325 7355 1937
mp 7210 7310 7356
= 184 455
imp 7358 89
all 7359
imp 7360 89
* 1 455
+ 7362 17
= 394 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7361 7368
imp 7369 89
subst 7370 5 549 1937 1937
mp 7198 7357 7371
subst 7183 542 1 7372 1937
subst 7167 549 5 7168 7373
mp 1610 1937 7374
intro 7375
mp 6835 7148 7376
intro 7377
dne 7378
intro 7379
intro 7380
gen 7381
gen 7382
mp 3236 1937 7383
mp 6605 7384 1937
intro 7385
mp 6608 6833 7386
intro 7387
mp 6611 6778 7388
intro 7389
mp 6776 6777 7390
intro 7391
intro 7392
mp 6634 1937 1937
intro 7394
intro 7395
mp 6636 1937 7396
intro 7397
dne 7398
mp 6634 7393 7399
intro 7400
mp 6605 1937 1937
intro 7402
intro 7403
mp 6636 1937 7404
intro 7405
dne 7406
mp 6605 7401 7407
intro 7408
mp 6637 7409 1937
mp 6735 1937 7410
intro 7411
gen 7412
mp 6639 1937 7413
intro 7414
dne 7415
mp 6708 1937 7416
intro 7417
gen 7418
mp 6642 6681 7419
intro 7420
dne 7421
intro 7422
mp 709 1937 1937
intro 7424
intro 7425
mp 1519 1937 7426
intro 7427
dne 7428
mp 709 7423 7429
intro 7430
mp 1517 1937 1937
intro 7432
intro 7433
mp 1519 1937 7434
intro 7435
dne 7436
mp 1517 7431 7437
intro 7438
mp 1520 1937 1937
intro 7440
intro 7441
mp 1522 1937 7442
intro 7443
dne 7444
mp 1520 7439 7445
intro 7446
mp 804 1937 1937
intro 7448
intro 7449
mp 1522 1937 7450
intro 7451
dne 7452
mp 804 7447 7453
intro 7454
mp 1523 7455 1937
mp 6617 1937 7456
intro 7457
gen 7458
mp 1525 1937 7459
intro 7460
dne 7461
mp 6590 1937 7462
intro 7463
gen 7464
mp 1528 1937 7465
intro 7466
dne 7467
intro 7468
gen 7469
gen 7470
gen 7471
mp 1560 6563 7472
intro 7473
* 313 549
s 7475
= 7 7476
imp 7477 89
all 7478
imp 7479 89
* 1 7476
+ 7481 5
= 720 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7480 7487
imp 7488 89
imp 7489 89
all 7490
imp 1489 89
all 7492
imp 7493 89
= 2281 348
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 337 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
all 7504
spec 365 542 1937
spec 7505 394 7506
spec 7494 5 7507
= 184 7476
imp 7509 89
all 7510
imp 7511 89
+ 7481 17
= 720 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7512 7518
imp 7519 89
* 591 720
s 7521
= 7 7522
imp 7523 89
all 7524
imp 7525 89
* 1 7522
+ 7527 5
= 1480 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7526 7533
imp 7534 89
= 184 414
imp 7536 89
all 7537
imp 7538 89
* 1 414
+ 7540 17
= 542 7541
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 7539 7546
imp 7547 89
= 7 414
imp 7549 89
all 7550
imp 7551 89
+ 7540 5
= 542 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 7552 7558
imp 7559 89
* 591 542
s 7561
= 184 7562
imp 7563 89
all 7564
imp 7565 89
* 1 7562
+ 7567 17
= 549 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7566 7573
imp 7574 89
= 7 7562
imp 7576 89
all 7577
imp 7578 89
+ 7567 5
= 549 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 7579 7585
imp 7586 89
imp 7587 119
imp 7575 7588
* 593 549
s 7590
= 184 7591
imp 7592 89
all 7593
imp 7594 89
* 1 7591
+ 7596 17
= 720 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7595 7602
imp 7603 89
= 7 7591
imp 7605 89
all 7606
imp 7607 89
+ 7596 5
= 720 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 7608 7614
imp 7615 89
imp 7616 119
imp 7604 7617
all 7618
* 313 720
s 7620
= 184 7621
imp 7622 89
all 7623
imp 7624 89
* 1 7621
+ 7626 17
= 1480 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7625 7632
imp 7633 89
= 7 7621
imp 7635 89
all 7636
imp 7637 89
+ 7626 5
= 1480 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7638 7644
imp 7645 89
imp 7646 119
imp 7634 7647
all 7648
all 7649
= 2281 492
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 490 7655
imp 7656 89
= 2281 647
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 646 7662
imp 7663 89
imp 7664 119
imp 7657 7665
all 7666
all 7667
all 7668
spec 660 394 1937
spec 7669 142 7670
spec 7650 17 7671
spec 7619 1 7672
spec 7589 5 7673
= 695 142
imp 7675 89
all 7676
imp 7677 89
= 592 394
imp 7679 89
all 7680
imp 7681 89
imp 7535 7587
imp 7682 7683
imp 713 6992
all 7685
spec 7686 17 1937
spec 7684 1 7687
mp 7678 7688 1937
mp 7489 7689 1937
mp 7560 7674 7690
mp 7548 7691 1937
subst 7535 1 5 7692 1937
mp 7520 1937 7693
intro 7694
gen 7695
mp 7491 7508 7696
intro 7697
dne 7698
intro 7699
intro 7700
intro 7701
gen 7702
gen 7703
gen 7704
gen 7705
gen 7706
gen 7707
gen 7708
mp 1514 7474 7709
intro 7710
= 5 51
= 51 5
= 51 1
imp 7714 89
imp 1564 7715
spec 204 51 1937
spec 7716 5 7717
mp 1457 1937 1937
intro 7719
intro 7720
mp 1463 1937 7721
intro 7722
dne 7723
mp 1457 7718 7724
subst 1054 5 51 1937 2418
mp 7713 7725 7726
intro 7727
imp 4647 89
all 7729
imp 7730 89
spec 1417 5 1937
spec 92 5 1937
mp 7731 7732 7733
mp 756 7734 1937
mp 7712 7728 7735
intro 7736
intro 7737
mp 1466 1937 7738
imp 1458 1035
imp 527 7740
all 7741
imp 7742 89
imp 3140 7743
mp 7742 1937 1937
intro 7745
intro 7746
mp 7744 1937 7747
intro 7748
dne 7749
spec 7741 1 7750
mp 446 7751 1937
mp 1458 7752 1937
subst 446 1 17 7753 1937
mp 272 1937 7754
intro 7755
dne 7756
intro 7757
intro 7758
gen 7759
intro 7760
mp 1467 7739 7761
intro 7762
intro 7763
gen 7764
gen 7765
mp 1473 7711 7766
intro 7767
imp 527 1435
spec 7769 1 1937
mp 446 7770 1937
mp 298 7771 1937
intro 7772
intro 7773
gen 7774
intro 7775
gen 7776
gen 7777
mp 1453 7768 7778
intro 7779
* 17 51
spec 53 17 1937
= 59 163
imp 7783 89
all 7784
imp 7785 89
imp 446 784
imp 298 7787
all 7788
imp 7789 89
imp 1422 7790
imp 7791 89
imp 7792 89
imp 97 7793
imp 7794 89
= 55 127
imp 7796 89
all 7797
imp 7798 89
imp 527 784
imp 446 7800
all 7801
imp 7802 89
imp 7799 7803
imp 7804 89
imp 7805 89
imp 1422 7806
imp 7807 89
= 59 161
imp 7809 89
all 7810
imp 7811 89
= 59 1254
imp 7813 89
all 7814
imp 7815 89
= 59 2469
imp 7817 89
all 7818
imp 7819 89
imp 7816 7820
imp 7812 7821
imp 7808 7822
= 55 142
imp 7824 89
all 7825
imp 7826 89
imp 398 784
imp 527 7828
all 7829
imp 7830 89
imp 7827 7831
imp 7832 89
imp 7833 89
imp 7799 7834
imp 7835 89
= 59 7781
imp 7837 89
all 7838
imp 7839 89
imp 1399 7840
imp 1404 7841
imp 7836 7842
all 7843
imp 1380 527
imp 398 7845
all 7846
imp 7847 89
imp 1372 7848
imp 7849 89
imp 7850 89
imp 1376 7851
imp 7852 89
imp 1394 1404
imp 1399 7854
imp 7853 7855
all 7856
all 7857
spec 1411 1 1937
spec 1410 5 7859
spec 7858 51 7860
spec 7844 17 7861
spec 7823 1 7862
spec 1433 1 1937
spec 1432 5 7864
mp 1437 7865 1937
mp 7795 7863 7866
= 3988 70
spec 7784 17 1937
= 1 163
spec 6265 1 6266
refl 70
law 7872
subst 7870 70 3988 7871 7873
mp 7868 7869 7874
intro 7875
mp 7786 7867 7876
mp 1441 7877 1937
subst 756 7781 17 7782 7878
intro 7879
mp 1442 1937 7880
= 70 142
imp 7882 89
all 7883
imp 7884 89
= 70 1158
imp 7886 89
all 7887
imp 7888 89
imp 7885 7889
spec 279 1 1937
spec 278 17 7891
spec 7890 5 7892
mp 446 7893 1937
intro 7894
mp 1443 7881 7895
intro 7896
intro 7897
gen 7898
gen 7899
gen 7900
mp 1450 7780 7901
intro 7902
spec 97 5 1937
mp 1422 1937 7904
spec 97 1 1937
mp 97 1937 7906
spec 1414 1 1937
spec 1413 51 7908
mp 785 7909 7772
intro 7910
intro 7911
gen 7912
mp 1425 7907 7913
intro 7914
mp 1428 7905 7915
intro 7916
intro 7917
gen 7918
gen 7919
mp 1434 7903 7920
intro 7921
subst 1102 5 1 1937 7733
intro 7923
gen 7924
gen 7925
mp 1415 7922 7926
intro 7927
= 59 2973
imp 7929 89
all 7930
imp 7931 89
= 59 1530
imp 7933 89
all 7934
imp 7935 89
= 59 2423
imp 7937 89
all 7938
imp 7939 89
= 59 6564
imp 7941 89
all 7942
imp 7943 89
imp 7944 298
imp 7940 7945
all 7946
imp 7947 89
imp 7936 7948
imp 7949 89
imp 7950 89
imp 7932 7951
imp 7952 89
imp 7953 89
all 7954
= 59 3282
imp 7956 89
all 7957
imp 7958 89
imp 7959 1073
all 7960
imp 7961 89
imp 298 7962
imp 7963 89
imp 7964 89
imp 7940 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
spec 1347 3000 1937
spec 7970 3808 7971
= 70 1984
imp 7973 89
all 7974
imp 7975 89
= 268 1530
imp 7977 89
all 7978
imp 7979 89
= 268 2973
imp 7981 89
all 7982
imp 7983 89
mp 7950 1937 1937
intro 7985
intro 7986
mp 7952 1937 7987
intro 7988
dne 7989
mp 7947 1937 1937
intro 7991
intro 7992
mp 7949 7990 7993
intro 7994
dne 7995
spec 7946 17 7996
= 1390 1390
spec 7982 394 1937
refl 1390
law 8000
mp 7998 7999 8001
intro 8002
mp 7984 7997 8003
= 1395 1395
spec 7978 142 1937
refl 1395
law 8007
mp 8005 8006 8008
intro 8009
mp 7980 8004 8010
* 142 394
= 268 8012
imp 8013 89
all 8014
imp 8015 89
= 70 8012
imp 8017 89
all 8018
imp 8019 89
= 1160 5
imp 8021 89
all 8022
imp 8023 89
imp 1102 8024
imp 1185 8025
imp 756 4081
imp 5765 8027
all 8028
spec 1352 17 1937
spec 8029 5 8030
spec 8026 1984 8031
= 268 6564
imp 8033 89
all 8034
imp 8035 89
= 268 2423
imp 8037 89
all 8038
imp 8039 89
= 59 6591
imp 8041 89
all 8042
imp 8043 89
imp 8044 446
imp 7959 8045
= 70 6564
imp 8047 89
all 8048
imp 8049 89
all 8046
imp 8051 89
imp 8050 8052
= 70 2423
imp 8054 89
all 8055
imp 8056 89
imp 8053 89
imp 8058 89
imp 8057 8059
mp 8058 1937 1937
intro 8061
intro 8062
mp 8060 1937 8063
intro 8064
dne 8065
mp 8051 1937 1937
intro 8067
intro 8068
mp 8053 8066 8069
intro 8070
dne 8071
spec 8046 17 8072
mp 8040 8073 1937
mp 8036 8074 1937
mp 272 8032 8075
* 394 542
= 59 8077
imp 8078 89
all 8079
imp 8080 89
* 3070 1
= 8082 1125
imp 8083 89
all 8084
imp 8085 89
imp 756 8086
* 542 17
* 8088 1
= 8089 2494
imp 8090 89
all 8091
imp 8092 89
imp 756 8093
all 8094
spec 1361 127 1937
spec 8095 1 8096
spec 8087 142 8097
imp 5839 1380
imp 6181 8099
= 1127 542
imp 8101 89
all 8102
imp 8103 89
all 8100
imp 8105 89
imp 8104 8106
= 1127 549
imp 8108 89
all 8109
imp 8110 89
imp 8107 89
imp 8112 89
imp 8111 8113
mp 8112 1937 1937
intro 8115
intro 8116
mp 8114 1937 8117
intro 8118
dne 8119
mp 8105 1937 1937
intro 8121
intro 8122
mp 8107 8120 8123
intro 8124
dne 8125
spec 8100 1 8126
= 4866 2423
imp 8128 89
all 8129
imp 8130 89
imp 1307 89
= 142 0
imp 8133 89
imp 8086 756
imp 8134 8135
= 394 0
imp 8137 89
imp 8093 756
imp 8138 8139
all 8140
spec 1367 127 1937
spec 8141 1 8142
spec 8136 542 8143
mp 8132 8144 1937
= 1 1158
subst 8146 268 5 1937 4488
mp 8057 1937 1937
intro 8148
intro 8149
mp 8060 1937 8150
intro 8151
dne 8152
subst 7959 5 268 8147 8153
mp 8131 8145 8154
mp 5839 8127 8155
= 4866 6564
imp 8157 89
all 8158
imp 8159 89
spec 8136 394 8143
mp 8132 8161 1937
mp 8050 1937 1937
intro 8163
intro 8164
mp 8053 8066 8165
intro 8166
dne 8167
subst 8044 5 268 8147 8168
mp 8160 8162 8169
mp 1380 8156 8170
mp 398 8098 8171
subst 8081 268 5 1937 8172
mp 8020 8076 8173
mp 8016 1937 8174
intro 8175
gen 8176
mp 1101 8011 8177
intro 8178
dne 8179
mp 7976 1937 8180
intro 8181
gen 8182
mp 7955 7972 8183
intro 8184
dne 8185
mp 1404 1937 8186
intro 8187
= 1 1400
= 993 0
subst 1054 5 0 1937 2418
spec 49 17 1937
subst 8190 0 5 8191 8192
refl 6250
law 8194
subst 8189 6250 0 8193 8195
spec 102 1 1937
subst 756 0 6250 8196 8197
mp 1404 1937 8198
intro 8199
mp 762 8188 8200
intro 8201
dne 8202
intro 8203
intro 8204
intro 8205
gen 8206
gen 8207
gen 8208
gen 8209
gen 8210
mp 1412 7928 8211
intro 8212
spec 270 1 1937
= 142 208
imp 8215 89
all 8216
spec 213 127 1937
mp 8132 8218 1937
= 163 17
* 163 208
= 8221 235
* 161 208
= 8223 6204
= 161 127
imp 8224 8225
* 1693 208
= 8227 236
= 1693 5
imp 8228 8229
all 8230
spec 244 163 1937
spec 8231 17 8232
spec 8226 1 8233
* 161 1
= 8235 268
* 161 394
= 8237 1
* 1254 5
* 394 142
* 8240 17
= 8241 1
subst 8242 161 1395 2479 1937
* 5 1984
= 1 8241
* 1984 5
* 8012 17
= 8247 1
* 127 3000
* 142 1390
= 8250 1
* 3808 142
* 1395 1
* 17 1160
= 8253 8254
spec 6258 127 6259
spec 8255 142 8256
* 163 142
= 8237 2312
refl 8258
law 8260
subst 8259 163 3808 3822 8261
= 1 8237
* 142 70
= 8235 8264
spec 4872 5 4873
spec 8265 142 8266
subst 8263 8258 8249 8267 8261
subst 8251 8258 8252 8262 8268
subst 8251 8252 8244 8257 8269
* 127 1158
* 142 3070
= 8272 1160
refl 8271
law 8274
subst 8273 1158 3000 3225 8275
* 8012 1
* 142 1127
= 8277 8278
spec 4872 142 4873
spec 8279 5 8280
subst 8248 8271 8249 8276 8281
subst 8248 8249 8244 8270 8282
= 8241 3988
spec 2477 127 2478
refl 8239
law 8286
subst 8284 1254 1984 8285 8287
subst 8242 8246 8244 8283 8288
subst 8245 8239 8244 8289 8287
subst 8238 8252 8244 8257 8262
subst 8238 8244 8239 8290 8291
subst 8238 8239 1395 8243 8292
subst 8236 142 208 1937 8293
mp 8222 8234 8294
mp 8220 1937 8295
intro 8296
gen 8297
mp 8217 8219 8298
intro 8299
dne 8300
mp 753 8214 8301
intro 8302
mp 272 1937 8303
intro 8304
gen 8305
mp 1357 1937 8306
intro 8307
dne 8308
intro 8309
intro 8310
gen 8311
gen 8312
gen 8313
mp 1368 8213 8314
intro 8315
* 1254 1
= 8317 161
imp 8318 89
all 8319
imp 8320 89
spec 8319 1 1937
= 8239 1
* 142 163
= 8324 1160
refl 6272
law 8326
subst 8325 70 5 1937 8327
* 1 1400
= 1 8324
= 8324 1
* 127 3988
* 142 3808
= 8333 1
* 1 378
* 5 1254
= 8336 59
spec 3820 17 3821
refl 8335
law 8339
subst 8337 378 1400 8338 8340
* 993 17
spec 4856 17 4858
* 268 17
* 1158 127
= 8345 993
refl 8344
law 8347
subst 8346 268 993 4861 8348
= 1 8345
spec 4868 17 4874
subst 8350 8344 8332 8351 8348
subst 8334 8344 8342 8349 8352
subst 8334 8342 8335 8343 8353
subst 8334 8335 8329 8341 8354
subst 8325 70 3988 7871 8327
subst 8331 8332 8329 8355 8356
subst 8330 6272 8329 8357 8327
= 8246 1
* 17 993
= 8249 1
* 3988 127
* 3808 1
* 5 268
= 8363 8364
spec 85 17 4857
spec 8365 127 8366
* 70 127
= 8258 2258
refl 8368
law 8370
subst 8369 70 3988 7871 8371
= 1 8258
spec 6274 1 6275
spec 6257 127 8374
subst 8373 8368 8360 8375 8371
subst 8361 8368 8362 8372 8376
subst 8361 8362 8329 8367 8377
= 8271 268
refl 6253
law 8380
subst 8379 268 993 4861 8381
* 1984 1
* 127 1160
= 8383 8384
spec 6274 127 6275
spec 8385 1 8386
subst 8359 6253 8360 8382 8387
subst 8359 8360 8329 8378 8388
= 8239 64
refl 1354
law 8391
subst 8390 378 1400 8338 8392
subst 8323 6252 8329 8389 8393
subst 8323 8329 6272 8358 8394
subst 8323 6272 163 8328 8395
mp 1355 8322 8396
intro 8397
mp 8321 1937 8398
intro 8399
gen 8400
mp 755 1937 8401
intro 8402
dne 8403
intro 8404
gen 8405
gen 8406
gen 8407
mp 1362 8316 8408
intro 8409
= 1160 17
imp 8411 89
all 8412
imp 8413 89
= 1127 127
imp 8415 89
all 8416
imp 8417 89
= 4867 17
spec 8416 59 1937
* 394 69
= 8421 1
* 3070 5
= 8423 1
= 8423 64
refl 4866
law 8426
subst 8425 1158 127 1937 8427
subst 8424 268 17 1937 8428
= 1 8423
* 394 70
= 8082 8431
* 2494 1
* 542 59
= 8433 8434
all 8435
spec 86 142 1937
spec 8436 5 8437
spec 8432 1 8438
subst 8430 4866 4867 8439 8427
subst 8422 4866 17 8429 8440
mp 8419 8420 8441
intro 8442
mp 8418 1937 8443
intro 8444
gen 8445
mp 271 1937 8446
intro 8447
dne 8448
mp 8414 1937 8449
intro 8450
gen 8451
mp 271 1937 8452
intro 8453
dne 8454
intro 8455
intro 8456
gen 8457
gen 8458
gen 8459
mp 1353 8410 8460
intro 8461
= 128 127
imp 8463 89
all 8464
imp 8465 89
imp 398 1073
all 8467
imp 8468 89
imp 298 8469
imp 8470 89
imp 8471 89
imp 527 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8466 8477
= 25 142
imp 8479 89
all 8480
imp 8481 89
imp 8482 1342
all 8483
spec 1345 5 1937
spec 8484 5 8485
spec 8478 1 8486
mp 3112 8487 3217
gen 8488
gen 8489
mp 1348 8462 8490
intro 8491
= 25 313
imp 8493 89
all 8494
imp 8495 89
imp 8496 1342
all 8497
all 8498
imp 1345 8499
all 8500
= 25 0
imp 8502 89
all 8503
imp 8504 89
imp 8505 1342
all 8506
all 8507
ind 1345
imp 446 1010
all 8510
imp 8511 89
imp 92 8512
imp 8513 89
imp 8514 89
imp 298 8515
imp 8516 89
spec 1340 1 1937
imp 446 446
imp 298 8519
all 8520
imp 8521 89
imp 7731 8522
imp 8523 89
imp 8524 89
imp 756 8525
imp 8526 89
spec 1008 5 1937
mp 8505 8528 1937
subst 1054 5 0 8529 2418
spec 1018 1 1937
subst 8527 0 5 8530 8531
mp 8517 8518 8532
intro 8533
intro 8534
gen 8535
gen 8536
mp 8508 8509 8537
imp 1034 1565
= 1037 17
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 453 8544
imp 8545 89
imp 523 8546
imp 8547 89
imp 8539 8548
imp 8549 89
imp 8550 89
all 8551
spec 1071 1 1937
spec 1070 5 8553
imp 1333 89
all 8555
imp 8556 89
imp 1211 89
all 8558
= 25 394
imp 8560 89
all 8561
imp 8562 89
imp 8563 1342
imp 5955 1342
all 8565
spec 8566 1 1937
spec 8564 17 8567
= 7 591
imp 8569 89
all 8570
imp 8571 89
spec 282 1 1937
spec 281 127 8573
= 128 591
imp 8575 89
all 8576
imp 8577 89
imp 665 201
imp 1313 8579
= 695 17
imp 8581 89
all 8582
imp 8583 89
imp 123 2986
imp 8584 8585
all 8586
spec 140 208 1937
spec 8587 17 8588
spec 8580 313 8589
mp 8547 1937 1937
intro 8591
intro 8592
mp 8549 1937 8593
intro 8594
dne 8595
= 0 17
imp 8597 89
= 2 127
imp 8599 89
all 8600
imp 8601 89
imp 3711 259
imp 112 8603
spec 225 0 1937
spec 8604 17 8605
spec 112 17 1937
mp 8602 8606 8607
refl 0
law 8609
subst 206 0 17 1937 8610
mp 1034 1937 8611
intro 8612
mp 8598 8608 8613
mp 523 8596 8614
mp 453 1937 1937
intro 8616
intro 8617
mp 8545 8615 8618
intro 8619
dne 8620
mp 453 8590 8621
mp 8578 8622 1937
mp 8572 8574 8623
mp 393 8568 8624
imp 1380 1195
all 8626
imp 8627 89
imp 527 8628
imp 8629 89
imp 8630 89
imp 398 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
spec 8634 1 1937
= 17 127
imp 8133 8638
+ 1127 127
= 8640 142
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 1253 8645
imp 8646 89
imp 1808 8647
imp 8648 89
imp 8639 8649
imp 8650 89
imp 1380 298
imp 527 8652
all 8653
imp 8654 89
imp 398 8655
imp 8656 89
imp 8657 89
imp 446 8658
imp 8659 89
imp 8660 8633
imp 8651 8661
= 5 142
imp 8137 8663
+ 2495 17
= 8665 394
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
imp 713 8670
imp 8671 89
imp 3268 8672
imp 8673 89
imp 8664 8674
imp 8675 89
imp 5839 298
imp 446 8677
all 8678
imp 8679 89
imp 1380 8680
imp 8681 89
imp 8682 89
imp 298 8683
imp 8684 89
imp 5839 8652
all 8686
imp 8687 89
imp 398 8688
imp 8689 89
imp 8690 89
imp 1380 8691
imp 8692 89
imp 8685 8693
imp 8676 8694
all 8695
imp 6171 1308
* 549 1
+ 8698 17
= 8699 127
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
imp 946 8704
imp 8705 89
imp 3334 8706
imp 8707 89
imp 8697 8708
imp 8709 89
imp 6181 298
imp 446 8711
all 8712
imp 8713 89
imp 5839 8714
imp 8715 89
imp 8716 89
imp 298 8717
imp 8718 89
imp 6181 1082
all 8720
imp 8721 89
imp 446 8722
imp 8723 89
imp 8724 89
imp 5839 8725
imp 8726 89
imp 8719 8727
imp 8710 8728
all 8729
all 8730
spec 1338 127 1937
spec 8731 17 8732
spec 8696 5 8733
spec 8662 1 8734
mp 1325 8735 1937
mp 1211 8736 1937
mp 1333 8637 8737
intro 8738
mp 8636 1937 8739
intro 8740
gen 8741
mp 8559 8625 8742
intro 8743
dne 8744
mp 8557 1937 8745
intro 8746
gen 8747
mp 8552 8554 8748
intro 8749
dne 8750
mp 1342 1937 8751
intro 8752
subst 8527 0 5 8191 8531
mp 8517 8518 8754
intro 8755
mp 1342 1937 8756
intro 8757
mp 762 8753 8758
intro 8759
dne 8760
intro 8761
gen 8762
gen 8763
intro 8764
gen 8765
mp 8501 8538 8766
mp 1346 8492 8767
intro 8768
imp 398 8652
all 8770
imp 8771 89
imp 398 8772
imp 8773 89
imp 8774 89
imp 527 8775
imp 8776 89
imp 8777 8633
imp 1380 1073
all 8779
imp 8780 89
imp 298 8781
imp 8782 89
imp 8783 89
imp 398 8784
imp 8785 89
imp 446 8652
all 8787
imp 8788 89
imp 398 8789
imp 8790 89
imp 8791 89
imp 298 8792
imp 8793 89
imp 8786 8794
all 8795
spec 1093 17 1937
spec 8796 127 8797
spec 8778 1 8798
+ 142 1127
= 1136 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
+ 142 2494
+ 394 2495
= 8808 8809
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8660 8777
imp 8816 8817
+ 394 3128
+ 127 8698
= 8819 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 398 8677
all 8828
imp 8829 89
imp 1380 8830
imp 8831 89
imp 8832 89
imp 527 8833
imp 8834 89
imp 8835 8685
imp 8827 8836
all 8837
* 720 5
+ 142 8839
+ 127 6285
= 8840 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 527 8711
all 8849
imp 8850 89
imp 5839 8851
imp 8852 89
imp 8853 89
imp 446 8854
imp 8855 89
imp 8856 8719
imp 8848 8857
all 8858
all 8859
spec 1216 127 1937
spec 8860 5 8861
spec 8838 17 8862
spec 8818 1 8863
imp 8133 1035
+ 1127 5
= 8866 142
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 1263 8871
imp 8872 89
imp 1808 8873
imp 8874 89
imp 8865 8875
imp 8876 89
+ 17 2494
= 8878 8809
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8877 8885
= 1 142
imp 761 8887
= 1056 394
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 409 8893
imp 8894 89
imp 255 8895
imp 8896 89
imp 8888 8897
imp 8898 89
+ 542 268
= 1113 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8899 8907
all 8908
spec 1305 17 1937
spec 8909 127 8910
spec 8886 5 8911
mp 1325 8912 1937
mp 8807 8864 8913
mp 1211 8914 1937
mp 1203 8799 8915
intro 8916
intro 8917
gen 8918
gen 8919
gen 8920
gen 8921
mp 1339 8769 8922
intro 8923
imp 1034 206
+ 163 1
= 8926 142
imp 8927 89
imp 1222 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 523 8933
imp 8934 89
imp 8925 8935
imp 8936 89
imp 8937 89
all 8938
= 1020 394
imp 8940 89
imp 453 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 255 8946
imp 8947 89
imp 1240 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
spec 1248 17 1937
spec 8953 5 8954
+ 394 1160
= 1159 8956
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
spec 8961 1 1937
+ 5 70
+ 127 2184
= 8965 8966
spec 1297 0 1937
= 1113 1
+ 163 17
= 8970 1
+ 142 2185
= 1 8972
= 8972 1
= 8972 143
refl 8966
law 8976
subst 8975 2184 0 2188 8977
subst 8974 2516 127 4002 8978
subst 8973 8966 127 8979 8977
= 5 127
imp 1034 8981
+ 268 17
= 8983 142
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 1497 8988
imp 8989 89
imp 523 8990
imp 8991 89
imp 8982 8992
imp 8993 89
imp 1307 761
= 162 394
imp 8996 89
imp 1263 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 389 9002
imp 9003 89
imp 8995 9004
imp 9005 89
imp 1307 8887
+ 1160 5
= 9008 394
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 1222 9013
imp 9014 89
imp 389 9015
imp 9016 89
imp 9007 9017
imp 9018 89
imp 9019 8927
imp 9006 9020
imp 8133 761
= 7 542
imp 9023 89
all 9024
imp 9025 89
= 3071 542
imp 9027 89
imp 9026 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 1808 9033
imp 9034 89
imp 9022 9035
imp 9036 89
imp 8133 5867
= 8866 542
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 1263 9043
imp 9044 89
imp 1808 9045
imp 9046 89
imp 9038 9047
imp 9048 89
imp 9049 1265
imp 9037 9050
all 9051
= 1223 549
imp 9053 89
imp 1222 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 523 9059
imp 9060 89
imp 1218 9061
imp 9062 89
imp 1034 5874
= 1037 549
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 453 9069
imp 9070 89
imp 523 9071
imp 9072 89
imp 9064 9073
imp 9074 89
= 1020 542
imp 9075 9076
imp 9063 9077
all 9078
all 9079
spec 1293 127 1937
spec 9080 17 9081
spec 9052 1 9082
spec 9021 5 9083
mp 8937 9084 1937
mp 8994 9085 1937
subst 8971 127 8966 8980 9086
+ 3988 5
= 1 8970
= 8970 42
refl 1056
law 9091
subst 9090 70 3988 7871 9092
subst 9089 1056 9088 9093 9092
+ 5 3988
spec 3039 3988 3040
= 1113 25
refl 8965
law 9098
subst 9097 70 3988 7871 9099
subst 8969 9095 9088 9096 9100
subst 8969 9088 1056 9094 9101
subst 8969 1056 8966 9087 9102
mp 8967 8968 9103
intro 9104
mp 1299 8964 9105
intro 9106
mp 8963 1937 9107
intro 9108
gen 9109
mp 8939 8955 9110
intro 9111
dne 9112
intro 9113
gen 9114
gen 9115
gen 9116
mp 1306 8924 9117
intro 9118
imp 1307 1034
+ 1254 1
= 9121 394
imp 9122 89
imp 1263 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 389 9128
imp 9129 89
imp 9120 9130
imp 9131 89
imp 9019 1227
imp 9132 9133
imp 389 9134
imp 9049 1268
imp 9037 9136
imp 1808 9137
all 9138
imp 9076 89
imp 453 9140
imp 9141 89
imp 9075 9142
imp 9063 9143
imp 523 9144
all 9145
all 9146
spec 1287 127 1937
spec 9147 17 9148
spec 9139 5 9149
spec 9135 1 9150
mp 523 9151 8614
mp 1234 9152 1937
mp 1048 9153 1937
mp 1021 1937 1937
intro 9155
intro 9156
mp 1023 9154 9157
intro 9158
dne 9159
mp 1021 1937 9160
intro 9161
= 475 1
mp 1036 1937 1937
intro 9164
intro 9165
mp 1047 1937 9166
intro 9167
dne 9168
mp 1034 9169 1937
spec 3 1 1937
= 475 13
= 378 1
* 0 5
spec 49 5 1937
= 378 3988
refl 69
law 9177
subst 9176 17 0 1937 9178
subst 9173 9174 0 9175 9179
refl 1020
law 9181
subst 9172 69 0 9180 9182
subst 9163 2 1 9171 9183
subst 9163 1 127 9170 9184
mp 1021 1937 9185
intro 9186
mp 1363 9162 9187
intro 9188
dne 9189
intro 9190
intro 9191
gen 9192
gen 9193
gen 9194
gen 9195
mp 1294 9119 9196
intro 9197
mp 1231 1937 1937
intro 9199
intro 9200
mp 1233 1937 9201
intro 9202
dne 9203
mp 523 9204 1937
= 475 142
imp 9206 89
imp 1313 9207
imp 9208 89
= 1314 394
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 1313 9214
imp 9215 89
imp 1253 9211
imp 9217 89
+ 8240 1
= 9219 542
imp 9220 89
imp 9026 9221
imp 9222 89
= 127 1
imp 1308 89
imp 9224 9225
+ 1254 5
= 9227 394
imp 9228 89
imp 541 9229
imp 9230 89
= 695 542
imp 9232 89
all 9233
imp 9234 89
+ 8240 17
= 9236 542
imp 9237 89
imp 9235 9238
imp 9239 89
+ 1125 1
= 9241 542
imp 9242 89
imp 9026 9243
imp 9244 89
= 142 5
imp 9246 1271
imp 9247 89
imp 9245 9248
imp 9240 9249
= 592 549
imp 9251 89
all 9252
imp 9253 89
* 542 394
+ 9255 127
= 9256 549
imp 9257 89
imp 9254 9258
imp 9259 89
= 7 549
imp 9261 89
all 9262
imp 9263 89
+ 2494 1
= 9265 549
imp 9266 89
imp 9264 9267
imp 9268 89
= 394 5
imp 9224 89
imp 9270 9271
imp 9272 89
imp 9269 9273
imp 9260 9274
all 9275
= 695 720
imp 9277 89
all 9278
imp 9279 89
* 549 542
+ 9281 17
= 9282 720
imp 9283 89
imp 9280 9284
imp 9285 89
= 7 720
imp 9287 89
all 9288
imp 9289 89
+ 3128 1
= 9291 720
imp 9292 89
imp 9290 9293
imp 9294 89
= 542 5
imp 9296 1271
imp 9297 89
imp 9295 9298
imp 9286 9299
all 9300
all 9301
+ 4313 17
= 9303 1480
imp 9304 89
imp 6910 9305
imp 9306 89
= 7 1480
imp 9308 89
all 9309
imp 9310 89
+ 8839 1
= 9312 1480
imp 9313 89
imp 9311 9314
imp 9315 89
imp 9316 1273
imp 9307 9317
all 9318
all 9319
all 9320
= 1255 2281
imp 9322 89
imp 1253 9323
imp 9324 89
= 1264 2281
imp 9326 89
imp 1263 9327
imp 9328 89
imp 9329 1273
imp 9325 9330
all 9331
all 9332
all 9333
all 9334
spec 1280 394 1937
spec 9335 142 9336
spec 9321 127 9337
spec 9302 5 9338
spec 9276 1 9339
spec 9250 17 9340
mp 9231 9341 1937
mp 9218 9342 1937
mp 1308 1937 1937
intro 9344
intro 9345
mp 9226 9343 9346
intro 9347
dne 9348
subst 9223 5 17 9349 1937
intro 9350
mp 1253 1937 1937
mp 9210 9352 1937
intro 9353
mp 9218 9351 9354
mp 1259 1937 9355
intro 9356
gen 9357
mp 9212 1937 9358
intro 9359
dne 9360
intro 9361
mp 9213 1937 1937
intro 9363
intro 9364
mp 9215 1937 9365
intro 9366
dne 9367
mp 9213 9362 9368
intro 9369
mp 1313 1937 1937
intro 9371
intro 9372
mp 9215 1937 9373
intro 9374
dne 9375
mp 1313 9370 9376
intro 9377
imp 1307 8663
imp 389 9216
imp 9380 89
imp 9379 9381
mp 9380 1937 1937
intro 9383
intro 9384
mp 9382 1937 9385
intro 9386
dne 9387
mp 389 9388 1937
mp 9216 9378 9389
intro 9390
mp 1224 1937 1937
intro 9392
intro 9393
mp 1226 1937 9394
intro 9395
dne 9396
mp 1224 9391 9397
intro 9398
mp 1222 1937 1937
intro 9400
intro 9401
mp 1226 1937 9402
intro 9403
dne 9404
mp 1222 9399 9405
intro 9406
mp 1227 9407 1937
mp 9209 1937 9408
intro 9409
gen 9410
mp 1229 9205 9411
intro 9412
dne 9413
intro 9414
intro 9415
intro 9416
gen 9417
gen 9418
gen 9419
gen 9420
mp 1288 9198 9421
intro 9422
= 394 208
imp 9424 89
all 9425
spec 367 142 1937
= 246 313
imp 9428 89
all 9429
imp 9430 89
= 246 591
imp 9432 89
all 9433
imp 9434 89
imp 2996 259
imp 9435 9436
spec 3205 183 3206
spec 9437 142 9438
imp 112 250
spec 190 0 1937
spec 9440 17 9441
mp 8602 9442 8607
mp 9431 9439 9443
intro 9352
intro 9445
mp 1258 1937 9446
intro 9447
dne 9448
mp 1253 9444 9449
mp 1808 9427 9450
= 142 17
imp 1269 89
imp 9452 9453
imp 9454 89
= 592 6
imp 9456 89
all 9457
imp 9458 89
* 208 142
+ 9460 127
= 9461 542
imp 9462 89
imp 9459 9463
imp 9464 89
* 208 17
+ 9466 5
= 9467 542
imp 9468 89
imp 188 9469
imp 9470 89
= 128 394
imp 9472 89
all 9473
imp 9474 89
= 2464 127
imp 9476 89
all 9477
imp 9478 89
= 394 1
imp 5778 9480
imp 5959 9481
spec 229 142 1937
spec 9482 17 9483
= 695 183
imp 9485 89
all 9486
imp 9487 89
* 6 127
+ 9489 17
= 9490 549
+ 58 142
= 9492 549
imp 9493 393
imp 9491 9494
imp 9488 9495
= 592 313
imp 9497 89
all 9498
imp 9499 89
* 183 5
+ 9501 127
= 9502 720
* 183 1
+ 9504 394
= 9505 720
imp 9506 219
imp 9503 9507
imp 9500 9508
all 9509
= 3269 591
imp 9511 89
all 9512
imp 9513 89
+ 1615 142
= 9515 1480
= 617 1480
imp 9517 219
imp 9516 9518
imp 9514 9519
all 9520
all 9521
= 599 2281
= 602 2281
imp 9524 219
imp 9523 9525
imp 597 9526
all 9527
all 9528
all 9529
= 599 2369
= 602 2369
imp 9532 219
imp 9531 9533
imp 597 9534
all 9535
all 9536
all 9537
all 9538
spec 611 542 1937
spec 9539 1 9540
spec 9530 5 9541
spec 9522 127 9542
spec 9510 17 9543
spec 9496 142 9544
mp 188 9545 1937
mp 9468 9546 1937
mp 9462 9547 1937
mp 9479 9484 9548
= 3269 183
imp 9550 89
all 9551
imp 9552 89
* 6 394
+ 9554 142
= 9555 549
+ 58 17
= 9557 549
imp 9558 5778
imp 9556 9559
imp 9553 9560
= 2548 313
imp 9562 89
all 9563
imp 9564 89
+ 9501 394
= 9566 720
+ 9504 127
= 9568 720
imp 9569 219
imp 9567 9570
imp 9565 9571
all 9572
= 3398 591
imp 9574 89
all 9575
imp 9576 89
+ 1615 542
= 9578 1480
imp 9579 9518
imp 9577 9580
all 9581
all 9582
spec 9530 127 9541
spec 9583 5 9584
spec 9573 142 9585
spec 9561 17 9586
mp 9459 9587 1937
mp 9462 9588 1937
mp 9468 9589 1937
mp 9475 9549 9590
mp 9452 1937 9591
+ 9460 5
= 9461 9593
= 3991 42
imp 9595 9452
= 2465 13
imp 9597 9270
all 9598
spec 46 127 1937
spec 9599 5 9600
spec 9596 9460 9601
= 9555 1
= 9490 9557
refl 142
law 9605
subst 5867 142 17 9591 9606
refl 9467
law 9608
subst 9604 17 142 9607 9609
= 1 9490
subst 9611 9467 542 1937 9609
subst 7238 9467 9593 9610 9612
subst 9603 542 9593 9613 1937
mp 9594 9602 9614
mp 1269 9592 9615
intro 9616
intro 9617
mp 9468 1937 1937
intro 9619
intro 9620
mp 9470 1937 9621
intro 9622
dne 9623
mp 9468 9618 9624
intro 9625
mp 188 1937 1937
intro 9627
intro 9628
mp 9470 1937 9629
intro 9630
dne 9631
mp 188 9626 9632
intro 9633
+ 993 17
= 9635 549
imp 9636 89
imp 2986 9637
imp 9638 89
subst 9639 394 208 1937 1937
mp 9471 9634 9640
intro 9641
mp 9462 1937 1937
intro 9643
intro 9644
mp 9464 1937 9645
intro 9646
dne 9647
mp 9462 9642 9648
intro 9649
mp 9459 1937 1937
intro 9651
intro 9652
mp 9464 1937 9653
intro 9654
dne 9655
mp 9459 9650 9656
intro 9657
= 3269 5
imp 9659 89
all 9660
imp 9661 89
+ 2312 142
= 9663 549
imp 9664 89
imp 9662 9665
imp 9666 89
subst 9667 394 208 1937 1937
mp 9465 9658 9668
mp 9455 1937 9669
intro 9670
gen 9671
mp 9426 9451 9672
intro 9673
dne 9674
intro 9675
intro 9676
gen 9677
gen 9678
gen 9679
gen 9680
gen 9681
gen 9682
mp 1281 9423 9683
intro 9684
= 1020 142
imp 9686 89
imp 453 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 259 9695
spec 1032 5 1937
spec 9696 1 9697
spec 8604 1 8605
spec 112 1 1937
mp 112 9699 9700
subst 206 0 1 1937 8610
mp 206 1937 9702
intro 9703
mp 3711 9701 9704
mp 259 9698 9705
imp 8939 89
imp 1307 206
imp 1268 89
all 9709
imp 9710 89
imp 389 9711
imp 9712 89
imp 9708 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
spec 9716 5 1937
imp 1227 9132
imp 1268 9037
all 9721
imp 9142 9063
all 9723
all 9724
spec 1238 127 1937
spec 9725 17 9726
spec 9722 5 9727
spec 9720 1 9728
mp 1024 9729 1937
mp 1234 9719 9730
intro 9731
mp 9718 1937 9732
intro 9733
gen 9734
mp 1026 1937 9735
intro 9736
dne 9737
mp 9707 1937 9738
intro 9739
gen 9740
mp 1029 9706 9741
intro 9742
dne 9743
mp 1247 1937 9744
intro 9745
= 0 0
imp 206 9747
* 5 0
+ 9749 1
= 9750 17
imp 9751 89
imp 409 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 259 9757
imp 9758 89
imp 9748 9759
imp 9760 89
spec 1245 0 1937
intro 8610
mp 9748 1937 9763
mp 259 3714 1937
mp 3710 9765 3721
intro 9766
dne 9767
intro 9768
mp 9758 9764 9769
intro 9770
mp 9761 9762 9771
intro 9772
mp 1247 1937 9773
intro 9774
mp 207 9746 9775
intro 9776
dne 9777
gen 9778
gen 9779
mp 1249 9685 9780
intro 9781
spec 3712 17 3713
= 246 183
imp 9784 89
all 9785
imp 9786 89
imp 201 259
imp 9787 9788
spec 3205 208 3206
spec 9789 17 9790
spec 9440 1 9441
mp 112 9792 9700
mp 250 9791 9793
mp 1023 1937 8618
intro 9795
dne 9796
mp 453 9794 9797
mp 523 9783 9798
subst 1035 17 0 1937 5438
mp 8597 9799 9800
intro 9801
dne 9802
intro 9803
mp 1218 1937 9804
spec 1228 1 1937
mp 1024 9806 1937
intro 9807
intro 9808
mp 1231 9805 9809
intro 9810
intro 9811
gen 9812
gen 9813
gen 9814
gen 9815
mp 1239 9782 9816
intro 9817
+ 127 69
+ 0 70
= 9819 9820
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
spec 1123 1 1937
spec 1122 5 9828
+ 142 69
= 9830 9820
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
+ 142 70
= 9819 9838
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
+ 142 163
+ 394 268
= 9846 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
+ 394 163
+ 17 268
= 9855 9856
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
= 9846 9856
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9863 9870
imp 9854 9871
+ 394 1158
= 9873 1170
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
= 9873 1161
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 1168 9887
imp 9880 9888
all 9889
spec 1156 1 1937
spec 1155 5 9891
spec 9890 17 9892
spec 9872 0 9893
+ 127 70
= 9830 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
= 1113 9847
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9863 9909
spec 1180 1 1937
spec 1179 17 9911
spec 9910 5 9912
= 70 394
imp 9914 89
all 9915
imp 9916 89
+ 394 2494
+ 17 2495
= 9918 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 9863
imp 9917 9927
= 268 542
imp 9929 89
all 9930
imp 9931 89
+ 127 3128
+ 17 8698
= 9933 9934
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 1168
imp 9932 9942
all 9943
spec 1190 1 1937
spec 1189 127 9945
spec 9944 17 9946
spec 9928 5 9947
mp 1200 1937 1937
intro 9949
intro 9950
mp 1202 1937 9951
intro 9952
dne 9953
mp 527 1937 1937
intro 9955
intro 9956
mp 1199 9954 9957
intro 9958
dne 9959
mp 527 9948 9960
mp 1135 9961 1937
mp 9902 9913 9962
mp 9845 9894 9963
spec 1193 1 1937
spec 1192 17 9965
mp 446 1937 1937
intro 9967
intro 9968
mp 1202 1937 9969
intro 9970
dne 9971
mp 446 9966 9972
mp 9837 9964 9973
mp 9827 9829 9974
mp 298 1937 9975
mp 527 1937 9960
imp 1380 446
imp 398 9978
all 9979
imp 9980 89
imp 9917 9981
imp 9982 89
imp 9983 89
imp 7885 9984
mp 9983 1937 1937
intro 9986
intro 9987
mp 9985 1937 9988
intro 9989
dne 9990
mp 9980 1937 1937
intro 9992
intro 9993
mp 9982 9991 9994
intro 9995
dne 9996
spec 9979 1 9997
+ 394 69
= 9999 9820
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
spec 1122 127 9828
= 9999 9838
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
+ 542 163
= 10015 9847
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
= 10015 9856
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 9863 10029
imp 10022 10030
+ 549 1158
= 10032 1170
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
= 10032 1161
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 1168 10046
imp 10039 10047
all 10048
spec 1155 127 9891
spec 10049 17 10050
spec 10031 0 10051
+ 394 70
= 9830 10053
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
spec 9910 127 9912
= 70 542
imp 10062 89
all 10063
imp 10064 89
= 8819 9934
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 9863
imp 10065 10073
= 268 549
imp 10075 89
all 10076
imp 10077 89
+ 127 8839
+ 17 6285
= 10079 10080
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 1168
imp 10078 10088
all 10089
spec 1189 142 9945
spec 10090 17 10091
spec 10074 127 10092
mp 398 10093 1937
+ 142 2495
= 9918 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
+ 542 3128
= 10103 9934
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
+ 17 3128
+ 542 8698
= 10111 10112
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10110 10119
+ 17 8839
= 10121 8841
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10087 10128
all 10129
spec 1180 142 1937
spec 10130 127 10131
spec 10120 17 10132
mp 10102 10133 1937
mp 8816 10094 10134
mp 10060 10061 10135
mp 10014 10052 10136
mp 446 9966 1937
mp 9837 10137 10138
mp 10006 10007 10139
mp 527 9998 10140
mp 398 10141 1937
intro 10142
intro 10143
gen 10144
mp 1205 9977 10145
intro 10146
mp 1208 9976 10147
intro 10148
intro 10149
intro 10150
gen 10151
gen 10152
gen 10153
gen 10154
mp 1217 9818 10155
intro 10156
+ 0 1160
= 1159 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
+ 17 2185
= 10166 1114
imp 10167 89
all 10168
imp 10169 89
spec 10163 0 1937
+ 5 2184
= 10172 9820
spec 10168 1 1937
= 10166 1
= 163 1
+ 0 163
= 1 10177
= 10177 1
+ 0 3988
spec 3 3988 1937
= 10177 2
refl 9820
law 10183
subst 10182 70 3988 7871 10184
subst 10179 10180 3988 10181 10185
subst 10178 9820 3988 10186 10184
subst 10176 3988 9820 10187 7871
subst 7870 70 5 1937 7873
subst 1270 70 9820 10188 10189
= 10166 25
refl 10172
law 10192
subst 10191 2184 0 2188 10193
subst 10175 3044 5 3048 10194
subst 10175 5 9820 10190 10195
mp 10173 10174 10196
intro 10197
mp 10170 10171 10198
intro 10199
mp 10165 1937 10200
intro 10201
gen 10202
mp 755 1937 10203
intro 10204
dne 10205
intro 10206
gen 10207
gen 10208
mp 1194 10157 10209
intro 10210
+ 127 2495
= 8808 10212
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
+ 142 8698
= 8819 10220
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
+ 542 8839
+ 394 6285
= 10228 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
* 549 378
+ 394 10237
= 10238 10220
imp 10239 89
all 10240
imp 10241 89
spec 10234 69 1937
* 542 69
+ 142 10244
* 542 70
+ 127 10246
= 10245 10247
spec 10240 70 1937
= 10238 1
* 8088 5
+ 142 10251
* 4272 17
+ 394 10253
= 10254 1
+ 394 8088
= 10256 1
= 8808 1
+ 127 8089
* 4272 5
+ 142 10260
= 10261 1
* 1 5429
+ 10263 127
* 549 163
+ 142 10265
= 1 10266
= 10266 1
+ 127 10263
spec 3992 10263 3993
= 10266 143
= 10265 1
* 542 3988
* 549 3808
= 10274 1
* 1 8088
* 5 4272
= 10277 59
= 8698 4753
spec 66 542 1937
spec 10279 17 10280
refl 10276
law 10282
subst 10278 8088 5429 10281 10283
* 4733 17
* 896 1
* 5 8698
= 10286 10287
spec 85 542 4857
spec 10288 17 10289
* 2495 17
* 3128 127
= 10292 993
spec 10279 1 10280
refl 10291
law 10295
subst 10293 2495 4733 10294 10296
= 1 10292
* 3128 1
* 549 59
= 10299 10300
* 8839 1
* 720 59
= 10302 10303
all 10304
spec 86 542 1937
spec 10305 1 10306
spec 10301 17 10307
subst 10298 10291 10273 10308 10296
subst 10275 10291 10285 10297 10309
subst 10275 10285 10276 10290 10310
subst 10275 10276 10263 10284 10311
= 10265 8698
refl 10246
law 10314
subst 10313 70 3988 7871 10315
subst 10272 10273 10263 10312 10316
refl 10247
law 10318
subst 10271 10246 10263 10317 10319
subst 10268 10269 10264 10270 10320
subst 10267 10247 10264 10321 10319
= 10261 143
= 10260 1
* 5429 1
* 5590 5
= 10326 1
* 17 4733
* 127 896
= 10329 1
* 3988 542
spec 8365 542 8366
* 70 542
* 163 549
= 10334 4753
refl 10333
law 10336
subst 10335 70 3988 7871 10337
= 1 10334
spec 6257 542 8374
subst 10339 10333 10328 10340 10337
subst 10330 10333 10331 10338 10341
subst 10330 10331 10263 10332 10342
* 17 2495
* 127 3128
= 10345 268
refl 10344
law 10347
subst 10346 2495 4733 10294 10348
* 5590 1
* 127 8698
= 10350 10351
spec 6274 542 6275
spec 10352 1 10353
subst 10327 10344 10328 10349 10354
subst 10327 10328 10263 10343 10355
= 10260 64
refl 8089
law 10358
subst 10357 8088 5429 10281 10359
subst 10324 10325 10263 10356 10360
refl 10259
law 10362
subst 10323 8089 10263 10361 10363
subst 10262 10269 10264 10270 10364
subst 10262 10264 10247 10322 10365
+ 142 64
= 8808 10367
= 1 4272
refl 8088
law 10370
subst 10369 8088 394 1937 10371
refl 1128
law 10373
subst 10368 394 8088 10372 10374
subst 10258 10259 10247 10366 10375
subst 10257 1128 10247 10376 1937
+ 394 3988
= 10254 10378
refl 10252
law 10380
subst 10379 8088 394 1937 10381
subst 10255 1126 10247 10377 10382
* 5 5429
+ 10384 142
= 1 10254
+ 142 10384
spec 2466 10384 2467
= 10254 2464
= 10253 1
* 5429 5
* 5590 17
= 10392 1
* 17 809
* 127 6240
= 10395 1
* 6250 542
spec 6254 542 6260
* 69 542
* 378 549
= 10400 4753
refl 10399
law 10402
subst 10401 69 6250 6267 10403
= 1 10400
spec 6273 542 6276
subst 10405 10399 10394 10406 10403
subst 10396 10399 10397 10404 10407
subst 10396 10397 10384 10398 10408
* 17 2494
* 127 6222
= 10411 268
spec 10279 5 10280
refl 10410
law 10414
subst 10412 2494 809 10413 10415
spec 10352 5 10353
subst 10393 10410 10394 10416 10417
subst 10393 10394 10384 10409 10418
= 10253 3988
refl 10251
law 10421
subst 10420 8088 5429 10281 10422
subst 10390 10391 10384 10419 10423
subst 10389 10251 10384 10424 10381
subst 10255 10387 10385 10388 10425
subst 10386 10252 10385 10426 10381
= 10238 2464
= 10237 1
* 542 6250
* 549 1400
= 10431 1
* 5 8088
* 17 4272
= 10434 70
refl 10433
law 10436
subst 10435 8088 5429 10281 10437
* 809 17
* 6240 1
* 17 8698
= 10440 10441
spec 6258 542 6259
spec 10442 17 10443
* 2494 17
* 6222 127
= 10446 993
refl 10445
law 10448
subst 10447 2494 809 10413 10449
= 1 10446
* 6222 1
* 549 70
= 10452 10453
spec 10305 5 10306
spec 10454 17 10455
subst 10451 10445 10430 10456 10449
subst 10432 10445 10439 10450 10457
subst 10432 10439 10433 10444 10458
subst 10432 10433 10384 10438 10459
= 10237 8698
refl 10244
law 10462
subst 10461 69 6250 6267 10463
subst 10429 10430 10384 10460 10464
refl 10245
law 10466
subst 10428 10244 10384 10465 10467
subst 10250 10387 10385 10388 10468
subst 10250 10385 10252 10427 10469
subst 10250 10252 10247 10383 10470
mp 10248 10249 10471
intro 10472
mp 10242 10243 10473
intro 10474
mp 10236 1937 10475
intro 10476
gen 10477
mp 1131 1937 10478
intro 10479
dne 10480
mp 10227 1937 10481
intro 10482
gen 10483
mp 1134 1937 10484
intro 10485
dne 10486
mp 10219 1937 10487
intro 10488
gen 10489
mp 1184 1937 10490
intro 10491
dne 10492
intro 10493
intro 10494
gen 10495
gen 10496
gen 10497
gen 10498
mp 1191 10211 10499
intro 10500
spec 8814 1 1937
= 1161 1159
spec 8802 5 1937
+ 142 3070
= 1 10505
refl 1159
law 10507
subst 10506 1159 1161 1937 10508
mp 10503 10504 10509
intro 10510
mp 8804 10502 10511
intro 10512
mp 8816 1937 10513
intro 10514
gen 10515
mp 1164 1937 10516
intro 10517
dne 10518
mp 8807 1937 10519
intro 10520
gen 10521
mp 1167 1937 10522
intro 10523
dne 10524
intro 10525
gen 10526
gen 10527
gen 10528
mp 1181 10501 10529
intro 10530
= 9918 10212
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
= 10103 10220
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
+ 549 8839
= 10546 10229
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
* 1480 5
+ 720 10554
* 1480 1
+ 542 10556
= 10555 10557
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
* 720 148
+ 549 10565
= 10566 10229
imp 10567 89
all 10568
imp 10569 89
spec 10562 150 1937
* 549 150
+ 542 10572
* 549 25
+ 142 10574
= 10573 10575
spec 10568 25 1937
= 10566 1
+ 542 4272
+ 10579 3128
* 720 142
+ 549 10581
+ 10582 6282
= 10583 1
+ 394 6222
+ 10585 3128
+ 542 4313
+ 10587 6282
= 10588 1
+ 8819 6222
+ 542 6282
+ 10591 4313
= 10592 1
+ 10220 6222
+ 394 8839
+ 10595 4313
= 10596 1
+ 6240 142
+ 4753 10598
* 720 150
+ 394 10600
= 1 10601
= 10601 1
+ 4753 6240
+ 142 10604
+ 947 3505
+ 394 10606
= 10607 1
+ 142 6240
+ 4753 10609
+ 394 3505
+ 947 10611
+ 947 1
= 10612 10613
spec 2466 6240 2467
refl 10610
law 10616
subst 10614 10609 10598 10615 10617
+ 394 10613
+ 947 2464
= 10619 10620
spec 4936 4753 4937
spec 10621 6240 10622
subst 10608 10610 10599 10618 10623
= 10601 2464
= 10600 1
* 549 42
+ 5 127
* 720 10628
= 10629 1
+ 8698 6222
+ 8839 4313
= 10632 1
+ 4753 6222
+ 947 4313
= 10635 10613
refl 10634
law 10637
subst 10636 6222 6240 6300 10638
+ 1 4313
= 10632 10640
spec 6286 1 6287
refl 10631
law 10643
subst 10641 8698 4753 10642 10644
subst 10633 10634 10604 10639 10645
* 720 8
+ 8839 6285
= 10647 10648
* 1480 8
+ 10554 10556
= 10650 10651
all 10652
spec 74 549 1937
spec 10653 1 10654
spec 10649 17 10655
subst 10630 10631 10604 10646 10656
= 10600 6285
spec 2508 1 2509
refl 10574
law 10660
subst 10658 25 42 10659 10661
subst 10626 10627 10604 10657 10662
refl 10575
law 10664
subst 10625 10574 10604 10663 10665
subst 10603 10605 10599 10624 10666
subst 10602 10575 10599 10667 10665
+ 4753 142
+ 10669 6240
+ 947 394
+ 10671 3505
= 10672 1
+ 10671 1
= 10674 10620
* 17 1480
+ 10676 5
+ 10677 1
+ 10676 8
= 10678 10679
all 10680
spec 23 4753 1937
spec 10681 142 10682
spec 10675 6240 10683
subst 10673 10610 10599 10618 10684
+ 10669 6222
+ 10671 4313
= 10687 10674
refl 10686
law 10689
subst 10688 6222 6240 6300 10690
= 10596 10640
= 10595 1
+ 142 4753
spec 2466 4753 2467
= 10595 2464
refl 10220
law 10697
subst 10696 8698 4753 10642 10698
subst 10693 10694 10669 10695 10699
refl 10594
law 10701
subst 10692 10220 10669 10700 10702
subst 10597 10686 10670 10691 10703
subst 10597 10670 10599 10685 10704
subst 10597 10599 10575 10668 10705
= 10592 10640
refl 10590
law 10708
subst 10707 8819 10220 1937 10709
subst 10593 10594 10575 10706 10710
+ 6240 394
+ 896 10712
= 1 10592
+ 896 394
+ 10715 6240
+ 6247 542
+ 10717 3505
= 10718 1
+ 394 6240
+ 896 10720
+ 542 3505
+ 6247 10722
+ 6247 1
= 10723 10724
+ 1 542
= 3618 10726
spec 15 394 1937
spec 10727 6240 10728
refl 10721
law 10730
subst 10725 10720 10712 10729 10731
+ 10717 1
+ 6247 3618
= 10733 10734
+ 3536 5
+ 10736 1
+ 3536 8
= 10737 10738
all 10739
spec 23 896 1937
spec 10740 394 10741
spec 10735 6240 10742
subst 10719 10721 10713 10732 10743
+ 10715 6222
+ 10717 4313
= 10746 10733
refl 10745
law 10748
subst 10747 6222 6240 6300 10749
= 10591 1
+ 394 896
spec 10727 896 10728
= 10591 3618
refl 8819
law 10755
subst 10754 3128 896 6288 10756
subst 10751 10752 10715 10753 10757
subst 10707 8819 10715 10758 10709
subst 10593 10745 10716 10750 10759
subst 10593 10716 10713 10744 10760
subst 10714 10590 10713 10761 10709
+ 10712 896
+ 3505 542
+ 10764 6247
= 10765 1
+ 6240 10715
+ 3505 10724
+ 3505 1
+ 6247 10769
= 10768 10770
* 142 1480
+ 10772 8
+ 10772 1
+ 5 10774
= 10773 10775
all 10776
spec 34 6240 1937
spec 10777 896 10778
spec 10771 394 10779
+ 6240 10752
+ 542 6247
+ 3505 10782
= 10783 10769
refl 10781
law 10785
subst 10784 10752 10715 10753 10786
+ 10764 1
+ 3505 3618
= 10788 10789
+ 10772 5
+ 10791 1
= 10792 10773
all 10793
spec 23 6240 1937
spec 10794 394 10795
spec 10790 896 10796
subst 10766 10781 10767 10787 10797
subst 10766 10767 10713 10780 10798
+ 10712 3128
+ 10764 6282
= 10801 10788
refl 10800
law 10803
subst 10802 3128 896 6288 10804
+ 1 6282
= 10588 10806
= 10587 1
= 10587 3618
refl 10585
law 10810
subst 10809 6222 6240 6300 10811
subst 10808 10720 10712 10729 10812
refl 10586
law 10814
subst 10807 10585 10712 10813 10815
subst 10589 10800 10763 10805 10816
subst 10589 10763 10713 10799 10817
subst 10589 10713 10590 10762 10818
subst 10589 10590 10575 10711 10819
= 10583 10806
refl 10580
law 10822
subst 10821 10579 10585 1937 10823
subst 10584 10586 10575 10820 10824
+ 5590 542
+ 896 10826
= 1 10583
+ 10826 896
* 142 720
+ 10830 549
+ 10831 6247
= 10832 1
+ 896 542
+ 5590 10834
+ 10830 10724
+ 10830 1
+ 6247 10837
= 10836 10838
* 394 1480
+ 10840 8
+ 10840 1
+ 5 10842
= 10841 10843
all 10844
spec 34 5590 1937
spec 10845 896 10846
spec 10839 542 10847
+ 542 896
+ 5590 10849
+ 549 6247
+ 10830 10851
= 10852 10837
+ 1 549
= 3651 10854
spec 15 542 1937
spec 10855 896 10856
refl 10850
law 10858
subst 10853 10849 10834 10857 10859
+ 10831 1
+ 10830 3651
= 10861 10862
+ 10840 5
+ 10864 1
= 10865 10841
all 10866
spec 23 5590 1937
spec 10867 542 10868
spec 10863 896 10869
subst 10833 10850 10835 10860 10870
subst 10833 10835 10827 10848 10871
+ 10826 3128
+ 10831 6282
= 10874 10861
refl 10873
law 10876
subst 10875 3128 896 6288 10877
= 10582 1
+ 542 5590
spec 10855 5590 10856
= 10582 3651
spec 6286 127 6287
refl 10579
law 10884
subst 10882 4272 5590 10883 10885
subst 10879 10880 10826 10881 10886
subst 10821 10579 10826 10887 10823
subst 10584 10873 10829 10878 10888
subst 10584 10829 10827 10872 10889
subst 10828 10580 10827 10890 10823
+ 896 5590
+ 542 10892
+ 6247 10830
+ 549 10894
= 10895 1
+ 896 10880
+ 549 10830
+ 6247 10898
= 10899 10724
refl 10897
law 10901
subst 10900 10880 10826 10881 10902
+ 549 10724
+ 6247 3651
= 10904 10905
+ 720 8
+ 720 1
+ 5 10908
= 10907 10909
all 10910
spec 34 542 1937
spec 10911 896 10912
spec 10906 5590 10913
subst 10896 10897 10827 10903 10914
= 10566 3651
= 10565 1
* 549 10628
* 720 4915
= 10919 1
+ 3128 4272
+ 6282 10581
= 10922 1
+ 896 4272
+ 6247 10581
= 10925 10724
refl 10924
law 10927
subst 10926 4272 5590 10883 10928
+ 1 10581
= 10922 10930
refl 10921
law 10932
subst 10931 3128 896 6288 10933
subst 10923 10924 10892 10929 10934
* 720 25
+ 6282 6285
= 10936 10937
spec 10653 5 10654
spec 10938 127 10939
subst 10920 10921 10892 10935 10940
= 10565 6285
spec 3992 5 3993
refl 10572
law 10944
subst 10942 150 10628 10943 10945
subst 10917 10918 10892 10941 10946
refl 10573
law 10948
subst 10916 10572 10892 10947 10949
subst 10578 10893 10827 10915 10950
subst 10578 10827 10580 10891 10951
subst 10578 10580 10575 10825 10952
mp 10576 10577 10953
intro 10954
mp 10570 10571 10955
intro 10956
mp 10564 1937 10957
intro 10958
gen 10959
mp 10223 1937 10960
intro 10961
dne 10962
mp 10553 1937 10963
intro 10964
gen 10965
mp 10226 1937 10966
intro 10967
dne 10968
mp 10545 1937 10969
intro 10970
gen 10971
mp 1131 1937 10972
intro 10973
dne 10974
mp 10538 1937 10975
intro 10976
gen 10977
mp 1134 1937 10978
intro 10979
dne 10980
intro 10981
intro 10982
gen 10983
gen 10984
gen 10985
gen 10986
mp 1157 10531 10987
intro 10988
+ 127 161
= 1160 10990
imp 10991 89
all 10992
imp 10993 89
= 1160 161
imp 10995 89
all 10996
imp 10997 89
= 1127 4973
imp 10999 89
all 11000
imp 11001 89
= 1127 142
imp 11003 89
all 11004
imp 11005 89
imp 11002 11006
imp 4081 11007
= 2495 18
imp 11009 89
all 11010
imp 11011 89
= 2495 17
imp 11013 89
all 11014
imp 11015 89
imp 11012 11016
imp 5884 11017
all 11018
spec 1111 127 1937
spec 11019 17 11020
spec 11008 163 11021
= 163 163
spec 10996 5 1937
refl 163
law 11025
mp 11023 11024 11026
intro 11027
mp 10998 11022 11028
= 268 1113
spec 10992 1 1937
= 1 10990
refl 1113
law 11033
subst 11032 1113 1114 1937 11034
+ 0 1158
= 1 11036
= 11036 1
+ 0 993
spec 3 993 1937
= 11036 2
refl 1114
law 11042
subst 11041 268 993 4861 11043
subst 11038 11039 993 11040 11044
subst 11037 1114 993 11045 11043
subst 4160 993 1114 11046 4861
subst 4160 1114 1113 11035 11047
mp 11030 11031 11048
intro 11049
mp 10994 11029 11050
mp 1185 1937 11051
intro 11052
gen 11053
mp 1117 1937 11054
intro 11055
dne 11056
mp 272 1937 11057
intro 11058
gen 11059
mp 1120 1937 11060
intro 11061
dne 11062
intro 11063
gen 11064
gen 11065
mp 1124 10989 11066
intro 11067
+ 5 17
= 268 11069
imp 11070 89
all 11071
imp 11072 89
= 1160 18
imp 11074 89
all 11075
imp 11076 89
imp 11077 8024
imp 8414 11078
= 1127 18
imp 11080 89
all 11081
imp 11082 89
imp 11083 4081
imp 5765 11084
all 11085
spec 1106 17 1937
spec 11086 1 11087
spec 11079 5 11088
mp 1102 11089 1937
spec 3039 1 3040
subst 8024 8 13 11091 1937
mp 11073 11090 11092
intro 11093
intro 11094
gen 11095
gen 11096
gen 11097
mp 1112 11068 11098
intro 11099
+ 127 17
= 1160 11101
imp 11102 89
all 11103
+ 142 127
+ 11105 1
= 11106 142
imp 11107 89
all 11108
imp 11109 89
spec 102 142 1937
subst 5884 0 17 9800 11111
intro 11112
= 128 0
imp 11114 89
all 11115
imp 11116 89
spec 1008 17 1937
+ 127 142
+ 11119 1
+ 0 142
= 11120 11121
imp 11122 89
all 11123
imp 11124 89
+ 0 5
= 4974 11126
imp 11127 89
all 11128
imp 11129 89
= 143 0
imp 11131 89
all 11132
imp 11133 89
imp 11130 11134
+ 505 1
= 11136 18
imp 11137 89
all 11138
imp 11139 89
= 2464 17
imp 11141 89
all 11142
imp 11143 89
imp 11140 11144
all 11145
spec 181 17 1937
spec 11146 0 11147
spec 11135 127 11148
= 11106 11121
imp 11150 89
all 11151
imp 11152 89
= 11120 11105
imp 11154 89
all 11155
imp 11156 89
+ 142 394
+ 11158 1
+ 394 142
= 11159 11160
imp 11161 89
all 11162
imp 11163 89
+ 11160 1
= 11165 5
imp 11166 89
all 11167
imp 11168 89
= 11159 5
imp 11170 89
all 11171
imp 11172 89
imp 11169 11173
imp 11164 11174
+ 0 127
+ 394 542
+ 11177 1
= 11178 17
imp 11179 89
all 11180
imp 11181 89
= 11178 5
imp 11183 89
all 11184
imp 11185 89
imp 123 11186
imp 11182 11187
all 11188
+ 17 127
spec 140 11190 1937
spec 11189 11101 11191
spec 11175 11176 11192
= 11190 11101
= 11119 1
imp 11195 11173
spec 125 11190 1937
spec 11196 11101 11197
= 1 11105
spec 3992 17 3993
refl 11101
law 11201
subst 11199 11101 11190 11200 11202
mp 11194 11198 11203
mp 11157 11193 11204
= 143 11121
imp 11206 89
all 11207
imp 11208 89
= 11165 394
imp 11210 89
all 11211
imp 11212 89
= 2464 5
imp 11214 89
all 11215
imp 11216 89
imp 11217 11169
imp 11213 11218
+ 542 394
+ 11220 1
= 11221 17
imp 11222 89
all 11223
imp 11224 89
= 11221 5
imp 11226 89
all 11227
imp 11228 89
imp 123 11229
imp 11225 11230
all 11231
spec 140 11101 1937
spec 11232 127 11233
spec 11219 11176 11234
mp 11110 11235 1937
= 127 11176
imp 5428 11217
spec 125 127 1937
spec 11238 11176 11239
= 1 11121
spec 3 127 1937
refl 11176
law 11243
subst 11241 11176 127 11242 11244
mp 11237 11240 11245
mp 11209 11236 11246
mp 11153 11205 11247
mp 11125 11149 11248
mp 11117 11118 11249
mp 1034 11113 11250
intro 11251
= 9241 142
imp 11253 89
all 11254
imp 11255 89
= 11106 1125
imp 11257 89
all 11258
imp 11259 89
= 11165 8088
imp 11261 89
all 11262
imp 11263 89
+ 8088 1
= 11265 5
imp 11266 89
all 11267
imp 11268 89
imp 11269 11169
imp 11264 11270
spec 11232 1160 11233
spec 11271 127 11272
= 11101 1160
= 11105 1
imp 11275 11169
spec 125 11101 1937
spec 11276 1160 11277
= 1 1125
refl 1160
law 11280
subst 11279 1160 11101 1937 11281
mp 11274 11278 11282
mp 11260 11273 11283
= 3071 142
imp 11285 89
all 11286
imp 11287 89
= 9241 3070
imp 11289 89
all 11290
imp 11291 89
= 11265 3080
imp 11293 89
all 11294
imp 11295 89
imp 3089 11269
imp 11296 11297
+ 4272 1
= 11299 17
imp 11300 89
all 11301
imp 11302 89
= 11299 5
imp 11304 89
all 11305
imp 11306 89
imp 123 11307
imp 11303 11308
all 11309
spec 140 1160 1937
spec 11310 1158 11311
spec 11298 127 11312
= 2464 394
imp 11314 89
all 11315
imp 11316 89
= 3618 542
imp 11318 89
all 11319
imp 11320 89
= 11265 2494
imp 11322 89
all 11323
imp 11324 89
imp 123 11325
imp 11321 11326
= 3651 549
imp 11328 89
all 11329
imp 11330 89
+ 6222 1
= 11332 3128
imp 11333 89
all 11334
imp 11335 89
imp 123 11336
imp 11331 11337
all 11338
= 10908 127
imp 11340 89
all 11341
imp 11342 89
+ 6282 1
= 11344 163
imp 11345 89
all 11346
imp 11347 89
imp 123 11348
imp 11343 11349
all 11350
all 11351
spec 172 142 1937
spec 11352 142 11353
spec 11339 1 11354
spec 11327 5 11355
spec 107 142 1937
mp 11317 11356 11357
imp 302 294
spec 221 5 1937
spec 11359 1 11360
mp 215 11361 1937
mp 219 11358 11362
mp 11292 11313 11363
= 1158 127
spec 3222 127 3223
mp 11365 11366 1937
mp 11288 11364 11367
mp 11256 11284 11368
mp 11110 11252 11369
mp 8418 1937 11370
intro 11371
= 2495 142
imp 11373 89
all 11374
imp 11375 89
spec 11374 1 1937
= 8800 11105
+ 1 2494
= 11379 3991
= 2494 142
imp 11380 11381
+ 1 6222
= 11383 13
= 6222 5
imp 11384 11385
all 11386
spec 46 1127 1937
spec 11387 127 11388
spec 11382 142 11389
= 9918 1
+ 3070 1127
+ 3080 2494
= 11393 1
* 394 25
* 542 150
= 11396 1
= 11396 2495
refl 11395
law 11399
subst 11398 25 5 1937 11400
subst 11397 1125 11105 1937 11401
= 1 11396
* 542 128
+ 3080 2495
= 11404 11405
* 549 8
+ 3128 8698
= 11407 11408
all 11409
spec 74 394 1937
spec 11410 17 11411
spec 11406 1 11412
subst 11403 11395 11392 11413 11400
subst 11394 11395 11105 11402 11414
= 9918 11379
= 1 3080
refl 3070
law 11418
subst 11417 3070 142 1937 11419
refl 8800
law 11421
subst 11416 142 3070 11420 11422
subst 11391 11392 11105 11415 11423
mp 11378 11390 11424
mp 8415 11377 11425
intro 11426
mp 11376 1937 11427
intro 11428
gen 11429
mp 122 1937 11430
intro 11431
dne 11432
mp 8418 1937 11433
intro 11434
mp 215 11372 11435
intro 11436
dne 11437
mp 8418 1937 11438
intro 11439
gen 11440
mp 11104 1937 11441
intro 11442
dne 11443
mp 8414 1937 11444
intro 11445
gen 11446
mp 271 1937 11447
intro 11448
dne 11449
intro 11450
intro 11451
gen 11452
gen 11453
gen 11454
mp 1107 11100 11455
intro 11456
mp 1078 1937 1937
intro 11458
intro 11459
mp 1080 1937 11460
intro 11461
dne 11462
mp 298 1937 1937
intro 11464
intro 11465
mp 1077 11463 11466
intro 11467
dne 11468
mp 298 1937 11469
mp 1080 1937 9969
intro 11471
dne 11472
mp 446 1937 11473
imp 527 446
imp 398 11475
all 11476
imp 11477 89
imp 6052 11478
imp 11479 89
imp 11480 89
imp 7885 11481
mp 11480 1937 1937
intro 11483
intro 11484
mp 11482 1937 11485
intro 11486
dne 11487
mp 11477 1937 1937
intro 11489
intro 11490
mp 11479 11488 11491
intro 11492
dne 11493
spec 11476 1 11494
mp 527 11495 1937
mp 446 11496 1937
intro 11497
intro 11498
gen 11499
mp 1084 11474 11500
intro 11501
mp 1087 11470 11502
intro 11503
intro 11504
gen 11505
gen 11506
gen 11507
mp 1094 11457 11508
intro 11509
imp 1048 89
all 11511
imp 11512 89
imp 9019 89
all 11514
imp 11515 89
spec 11514 1 1937
imp 1227 9019
imp 1268 9049
all 11519
imp 9142 9075
all 11521
all 11522
spec 1052 127 1937
spec 11523 17 11524
spec 11520 5 11525
spec 11518 1 11526
mp 1024 11527 1937
mp 1048 11517 11528
intro 11529
mp 11516 1937 11530
intro 11531
gen 11532
mp 1026 1937 11533
intro 11534
dne 11535
mp 11513 1937 11536
intro 11537
gen 11538
mp 1029 9706 11539
intro 11540
dne 11541
mp 1070 1937 11542
intro 11543
= 5 5
imp 206 11545
+ 59 17
= 11547 17
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 201 11552
imp 11553 89
imp 259 11554
imp 11555 89
imp 11546 11556
imp 11557 89
spec 1068 5 1937
intro 2418
mp 11546 1937 11560
mp 11555 11561 9769
intro 11562
mp 11558 11559 11563
intro 11564
mp 1070 1937 11565
intro 11566
mp 207 11544 11567
intro 11568
dne 11569
gen 11570
gen 11571
mp 1072 11510 11572
intro 11573
mp 1036 1937 9804
mp 453 1937 9797
spec 1039 5 1937
mp 1023 1937 9157
intro 11578
dne 11579
mp 1021 11577 11580
intro 11581
mp 1041 11576 11582
intro 11583
intro 11584
mp 1045 11575 11585
intro 11586
intro 11587
gen 11588
gen 11589
gen 11590
gen 11591
mp 1053 11574 11592
intro 11593
spec 367 1 1937
mp 259 11595 1937
imp 8933 89
all 11597
imp 11598 89
imp 8946 89
all 11600
imp 11601 89
subst 1054 5 208 1937 2418
= 7 183
imp 11604 89
all 11605
imp 11606 89
+ 9504 5
= 11608 142
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 11607 11613
imp 11614 89
imp 11615 89
all 11616
spec 330 1 1937
spec 329 17 11618
+ 1615 1
= 11620 394
imp 11621 89
imp 8572 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
= 7 593
imp 11631 89
all 11632
imp 11633 89
+ 598 1
= 11635 542
imp 11636 89
imp 11634 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
spec 11643 1 1937
imp 616 11610
imp 11647 89
spec 11625 5 1937
mp 616 1937 1937
mp 11609 11650 1937
intro 11651
mp 11648 11649 11652
intro 11653
mp 11627 11646 11654
intro 11655
mp 11645 1937 11656
intro 11657
gen 11658
mp 11611 1937 11659
intro 11660
dne 11661
intro 11662
mp 11612 1937 1937
intro 11664
intro 11665
mp 11614 1937 11666
intro 11667
dne 11668
mp 11612 11663 11669
intro 11670
mp 11607 1937 1937
intro 11672
intro 11673
mp 11614 1937 11674
intro 11675
dne 11676
mp 11607 11671 11677
intro 11678
mp 11615 11679 1937
mp 11630 1937 11680
intro 11681
gen 11682
mp 11617 11619 11683
intro 11684
dne 11685
subst 11602 208 5 11603 11686
mp 11599 1937 11687
intro 11688
gen 11689
mp 211 11596 11690
intro 11691
dne 11692
intro 11693
gen 11694
gen 11695
mp 1033 11594 11696
intro 11697
mp 102 1937 8197
spec 92 1 1937
mp 92 1937 11700
intro 1937
intro 11702
gen 11703
mp 1012 11701 11704
intro 11705
mp 1015 11699 11706
intro 11707
gen 11708
mp 1019 11698 11709
intro 11710
spec 229 1 1937
spec 228 0 11712
mp 1007 11713 1937
mp 112 11714 9700
intro 11715
gen 11716
mp 1009 11711 11717
intro 11718
imp 5294 89
= 127 2312
imp 11721 89
imp 3178 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
* 593 17
s 11728
= 7 11729
imp 11730 89
all 11731
imp 11732 89
* 1 11729
+ 11734 5
= 127 11735
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
imp 11733 11740
imp 11741 89
imp 11742 89
all 11743
imp 6749 89
all 11745
imp 11746 89
all 11747
spec 365 5 1937
spec 11748 1 11749
spec 363 127 11750
= 142 4733
imp 11752 89
imp 2609 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
spec 11756 1 1937
= 142 797
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
imp 795 11764
imp 11765 89
= 542 348
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 337 11771
imp 11772 89
= 542 1603
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 1602 11778
imp 11779 89
imp 11773 11780
imp 1735 11781
all 11782
all 11783
= 184 1740
imp 11785 89
all 11786
imp 11787 89
+ 1745 17
= 142 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11788 11794
imp 11795 89
imp 11796 89
imp 11784 11797
imp 11798 89
imp 11799 89
imp 11766 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
spec 3176 17 1937
= 789 3005
imp 11807 89
all 11808
imp 11809 89
+ 6817 51
= 127 11811
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
imp 11810 11816
imp 11817 89
* 812 142
s 11819
= 949 11820
imp 11821 89
all 11822
imp 11823 89
* 1 11820
+ 11825 947
= 394 11826
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11824 11831
imp 11832 89
imp 1504 11833
imp 946 11834
all 11835
all 11836
imp 11837 11743
imp 11838 89
imp 11839 89
imp 11818 11840
imp 11841 89
spec 11803 5 1937
mp 11818 1937 1937
= 695 2363
imp 11845 89
all 11846
imp 11847 89
* 6366 394
s 11849
= 1598 11850
imp 11851 89
all 11852
imp 11853 89
* 1 11850
+ 11855 1596
= 542 11856
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 11854 11861
imp 11862 89
imp 7560 11863
imp 11848 11864
* 812 542
s 11866
= 2284 11867
imp 11868 89
all 11869
imp 11870 89
* 1 11867
+ 11872 2282
= 549 11873
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11871 11878
imp 11879 89
imp 558 11880
imp 3278 11881
all 11882
spec 11883 5 1937
spec 11865 1 11884
= 3651 2198
imp 11886 89
all 11887
imp 11888 89
= 10908 5
imp 11890 89
all 11891
imp 11892 89
imp 11893 2986
imp 9280 11894
spec 2999 542 3001
spec 11895 891 11896
mp 946 11897 1937
spec 117 542 1937
mp 11889 11898 11899
mp 2202 11885 11900
mp 1504 11901 1937
intro 11902
intro 11903
gen 11904
gen 11905
mp 11837 1937 11906
mp 11742 11907 1937
intro 11908
mp 11839 11844 11909
intro 11910
mp 11842 11843 11911
intro 11912
mp 11805 11806 11913
intro 11914
mp 3178 1937 11915
* 2206 17
s 11917
= 811 11918
imp 11919 89
all 11920
imp 11921 89
* 1 11918
+ 11923 809
= 127 11924
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
imp 11922 11929
imp 11930 89
= 592 11918
imp 11932 89
all 11933
imp 11934 89
+ 11923 142
= 127 11936
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 11935 11941
imp 11942 89
* 3237 127
s 11944
= 3269 11945
imp 11946 89
all 11947
imp 11948 89
* 1 11945
+ 11950 394
= 142 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11949 11956
imp 11957 89
= 7 11945
imp 11959 89
all 11960
imp 11961 89
+ 11950 5
= 142 11963
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 11962 11968
imp 11969 89
imp 11970 5428
imp 11958 11971
* 3285 142
s 11973
= 184 11974
imp 11975 89
all 11976
imp 11977 89
* 1 11974
+ 11979 17
= 394 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11978 11985
imp 11986 89
= 7 11974
imp 11988 89
all 11989
imp 11990 89
+ 11979 5
= 394 11992
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 11991 11997
imp 11998 89
imp 11999 119
imp 11987 12000
all 12001
imp 7560 119
imp 7548 12003
all 12004
all 12005
= 549 492
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 490 12011
imp 12012 89
= 549 647
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 646 12018
imp 12019 89
imp 12020 119
imp 12013 12021
all 12022
all 12023
all 12024
spec 660 17 1937
spec 12025 5 12026
spec 12006 591 12027
spec 12002 127 12028
spec 11972 2312 12029
mp 11943 12030 1937
= 3269 593
imp 12032 89
all 12033
imp 12034 89
= 2548 891
imp 12036 89
all 12037
imp 12038 89
* 891 127
s 12040
= 7 12041
imp 12042 89
all 12043
imp 12044 89
* 1 12041
+ 12046 5
= 142 12047
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 12045 12052
imp 12053 89
= 898 11945
imp 12055 89
all 12056
imp 12057 89
+ 11950 896
= 142 12059
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 12058 12064
imp 12065 89
imp 12054 12066
imp 12039 12067
imp 2202 11834
all 12069
spec 12070 142 1937
spec 12068 1 12071
spec 107 591 1937
mp 12035 12072 12073
mp 11742 12074 1937
mp 11931 12031 12075
mp 11721 11916 12076
intro 12077
mp 11724 11759 12078
intro 12079
mp 11758 1937 12080
intro 12081
gen 12082
mp 11744 11751 12083
intro 12084
dne 12085
intro 12086
mp 930 1937 1937
intro 12088
intro 12089
mp 932 1937 12090
intro 12091
dne 12092
mp 930 12087 12093
intro 12094
mp 914 1937 1937
intro 12096
intro 12097
mp 932 1937 12098
intro 12099
dne 12100
mp 914 12095 12101
intro 12102
mp 933 1937 1937
intro 12104
intro 12105
mp 935 1937 12106
intro 12107
dne 12108
mp 933 12103 12109
intro 12110
mp 935 1937 7450
intro 12112
dne 12113
mp 804 12111 12114
intro 12115
mp 936 12116 1937
mp 11727 1937 12117
intro 12118
gen 12119
mp 938 1937 12120
intro 12121
dne 12122
mp 11720 1937 12123
intro 12124
gen 12125
mp 941 1937 12126
intro 12127
dne 12128
intro 12129
gen 12130
gen 12131
gen 12132
mp 1004 11719 12133
intro 12134
= 51 797
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 795 12140
imp 12141 89
= 51 348
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
imp 337 12147
imp 12148 89
s 3000
+ 12150 1
= 12151 814
imp 12152 89
all 12153
imp 12154 89
+ 819 3000
= 51 12156
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 12155 12161
imp 12162 89
imp 12149 12163
imp 808 12164
all 12165
all 12166
imp 12142 89
imp 12167 12168
imp 12169 89
imp 12170 89
imp 12142 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
spec 887 51 1937
* 51 51
s 12178
= 789 12179
imp 12180 89
all 12181
imp 12182 89
* 1 12179
+ 12184 51
= 51 12185
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
imp 12183 12190
imp 12191 89
* 183 51
s 12193
= 7 12194
imp 12195 89
all 12196
imp 12197 89
* 1 12194
+ 12199 5
= 51 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 12198 12205
imp 12206 89
+ 3828 1
* 812 51
s 12209
= 12208 12210
imp 12211 89
all 12212
imp 12213 89
* 1 12210
+ 12215 3808
= 51 12216
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
imp 12214 12221
imp 12222 89
imp 12207 12223
imp 808 12224
all 12225
all 12226
imp 12192 89
imp 12227 12228
imp 12229 89
imp 12230 89
imp 12192 12231
imp 12232 89
spec 12174 51 1937
+ 788 0
= 12235 12179
spec 12181 0 1937
= 12235 1
+ 51 51
= 1 12179
= 12179 1
= 1 12239
= 12239 1
+ 51 0
s 12244
= 12245 208
add0 51
law 12247
refl 12245
law 12249
subst 12246 12244 51 12248 12250
addS 51 0
law 12252
subst 12243 12245 788 12251 12253
refl 12239
law 12255
subst 12242 12239 788 12254 12256
= 12179 208
spec 56 51 1937
refl 12179
law 12260
subst 12258 12178 51 12259 12261
subst 12241 788 12239 12257 12262
subst 12240 12179 12239 12263 12261
+ 12239 0
add0 12239
law 12266
+ 1 0
= 12235 12268
refl 12235
law 12270
subst 12269 788 12239 12257 12271
subst 12238 12265 12239 12267 12272
subst 12238 12239 12179 12264 12273
mp 12236 12237 12274
intro 12275
mp 12183 1937 12276
* 0 12179
+ 12278 51
= 51 12279
spec 12187 0 1937
= 1 12279
= 12279 1
+ 0 51
spec 3 51 1937
= 12279 3818
= 12278 1
* 0 12239
spec 49 12239 1937
= 12278 48
refl 12278
law 12291
subst 12290 12179 12239 12263 12292
subst 12287 12288 0 12289 12293
refl 12279
law 12295
subst 12286 12278 0 12294 12296
subst 12283 12284 51 12285 12297
subst 12282 12279 51 12298 12296
mp 12280 12281 12299
intro 12300
mp 12189 12277 12301
intro 12302
mp 12192 1937 12303
= 184 17
imp 12305 89
all 12306
imp 12307 89
spec 196 5 1937
= 2 17
imp 12310 89
all 12311
imp 12312 89
= 695 0
imp 12314 89
all 12315
imp 12316 89
imp 112 2986
imp 12317 12318
spec 2999 0 3001
spec 12319 5 12320
mp 808 12321 1937
spec 112 5 1937
mp 12313 12322 12323
mp 12308 12309 12324
intro 12325
dne 12326
intro 12327
intro 12328
gen 12329
gen 12330
mp 12227 1937 12331
mp 12192 12332 12303
intro 12333
mp 12230 12304 12334
intro 12335
mp 12233 12234 12336
intro 12337
mp 12176 12177 12338
intro 12339
gen 12340
mp 890 12135 12341
intro 12342
= 17 51
= 592 3005
imp 12345 89
all 12346
imp 12347 89
+ 6817 142
= 127 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12348 12354
imp 12355 89
imp 6825 9224
imp 12356 12357
= 184 3016
imp 12359 89
all 12360
imp 12361 89
+ 6783 17
= 142 12363
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12362 12368
imp 12369 89
= 7 3016
imp 12371 89
all 12372
imp 12373 89
+ 6783 5
= 142 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 12374 12380
imp 12381 89
imp 12382 119
imp 12370 12383
all 12384
= 542 492
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
imp 490 12390
imp 12391 89
= 542 647
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
imp 646 12397
imp 12398 89
imp 12399 119
imp 12392 12400
all 12401
all 12402
all 12403
spec 660 5 1937
spec 12404 1 12405
spec 658 0 12406
spec 12385 17 12407
spec 12358 51 12408
mp 843 12409 1937
mp 804 12410 1937
intro 12411
mp 843 1937 1937
intro 12413
intro 12414
mp 845 1937 12415
intro 12416
dne 12417
mp 843 12412 12418
intro 12419
mp 831 1937 1937
intro 12421
intro 12422
mp 845 1937 12423
intro 12424
dne 12425
mp 831 12420 12426
intro 12427
mp 846 1937 1937
intro 12429
intro 12430
mp 848 1937 12431
intro 12432
dne 12433
mp 846 12428 12434
intro 12435
mp 848 1937 7450
intro 12437
dne 12438
mp 804 12436 12439
intro 12440
mp 849 12441 1937
mp 12344 1937 12442
intro 12443
gen 12444
mp 851 1937 12445
intro 12446
dne 12447
mp 7712 1937 12448
intro 12449
gen 12450
mp 854 1937 12451
intro 12452
dne 12453
intro 12454
gen 12455
gen 12456
mp 858 12343 12457
intro 12458
spec 779 1 1937
spec 778 51 12460
mp 784 12461 1937
mp 97 12462 7906
intro 12463
gen 12464
mp 787 12459 12465
intro 12466
imp 294 1270
imp 136 12468
spec 229 5 1937
spec 12469 1 12470
mp 756 3586 1937
mp 207 12472 1937
mp 123 12471 12473
spec 759 1 1937
spec 758 5 12475
mp 298 12476 1937
mp 762 12477 1937
mp 219 12474 12478
mp 119 1937 12479
intro 12480
subst 119 0 5 8191 1937
intro 12482
= 48 17
imp 12484 89
all 12485
imp 12486 89
spec 751 5 1937
subst 446 1 0 1937 1937
mp 12487 12488 12489
mp 761 12483 12490
subst 1565 1 5 12491 2158
mp 119 1937 12492
intro 12493
mp 207 12481 12494
intro 12495
dne 12496
mp 119 1937 12497
intro 12498
subst 1270 0 1 3721 1937
intro 12500
spec 751 1 1937
subst 298 5 0 1937 1937
mp 750 12502 12503
mp 206 12501 12504
mp 119 1937 12505
intro 12506
mp 762 12499 12507
intro 12508
dne 12509
intro 12510
intro 12511
gen 12512
gen 12513
mp 780 12467 12514
intro 12515
gen 11702
gen 12517
mp 776 12516 12518
intro 12519
= 246 0
imp 12521 89
all 12522
imp 12523 89
spec 196 0 1937
spec 3205 1 3206
spec 3204 0 12526
mp 259 12527 1937
subst 123 5 0 1937 1937
mp 1007 12528 12529
mp 12524 12525 12530
intro 12531
intro 12532
intro 12533
gen 12534
gen 12535
mp 773 12520 12536
intro 12537
mp 761 1937 12490
intro 12539
mp 206 12540 9702
intro 12541
mp 3711 9701 12542
mp 259 1937 12543
mp 219 12544 12478
intro 12545
intro 12546
intro 12547
gen 12548
gen 12549
mp 769 12538 12550
intro 12551
= 8926 17
imp 12553 89
all 12554
imp 12555 89
= 128 163
imp 12557 89
all 12558
imp 12559 89
= 143 161
imp 12561 89
all 12562
imp 12563 89
= 162 5
imp 12565 89
all 12566
imp 12567 89
imp 12568 665
imp 12564 12569
imp 123 11217
imp 11144 12571
all 12572
spec 140 17 1937
spec 12573 70 12574
spec 12570 5 12575
= 143 1158
imp 12577 89
all 12578
imp 12579 89
imp 259 12580
spec 289 17 1937
spec 12581 1 12582
mp 259 12583 9705
mp 12560 12576 12584
imp 10176 12568
spec 125 70 1937
spec 12586 5 12587
mp 753 12588 1937
mp 12556 12585 12589
intro 12590
= 163 268
subst 12592 1 0 1937 7873
subst 10176 2184 0 2188 12593
subst 1270 70 0 12594 10189
mp 761 1937 12595
intro 12596
mp 207 12591 12597
mp 132 1937 12598
intro 12599
gen 12600
mp 755 1937 12601
intro 12602
dne 12603
intro 12604
intro 12605
gen 12606
gen 12607
mp 760 12552 12608
intro 12609
spec 49 1 1937
= 1 9174
refl 48
law 12613
subst 12612 48 5 1937 12614
subst 1270 48 0 12611 12615
mp 761 1937 12616
intro 12617
gen 12618
mp 749 1937 12619
intro 12620
dne 12621
intro 12622
gen 12623
mp 752 12610 12624
intro 12625
imp 393 298
imp 259 12627
all 12628
+ 394 17
+ 12630 1
= 12631 5
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 12629 12636
imp 12637 89
imp 12638 89
imp 259 12639
imp 12640 89
imp 12641 89
all 12642
+ 542 127
+ 12644 1
= 12645 5
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
imp 301 12650
imp 12651 89
imp 12652 89
imp 259 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
spec 311 128 1937
spec 12658 5 12659
imp 1489 355
imp 946 12661
all 12662
all 12663
imp 12664 89
imp 1583 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 729 680
imp 713 12674
all 12675
all 12676
imp 12677 89
all 12678
imp 5770 298
imp 259 12680
all 12681
imp 1489 680
imp 946 12683
all 12684
all 12685
imp 12686 89
all 12687
imp 12688 89
imp 5959 12689
imp 12682 12690
imp 259 12691
= 3651 5
imp 12693 89
all 12694
imp 12695 89
imp 6991 680
imp 541 12697
all 12698
all 12699
imp 12700 89
all 12701
imp 12702 89
imp 12696 12703
imp 301 12704
imp 259 12705
all 12706
= 2369 551
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
imp 548 12712
imp 12713 89
imp 12714 680
imp 541 12715
all 12716
all 12717
imp 12718 89
all 12719
imp 12720 89
imp 11893 12721
imp 301 12722
imp 259 12723
all 12724
all 12725
spec 693 142 1937
spec 12726 127 12727
spec 12707 17 12728
spec 12692 1 12729
mp 259 12730 1937
mp 12629 12731 1937
= 2464 12630
imp 12733 89
all 12734
imp 12735 89
= 3618 12644
imp 12737 89
all 12738
imp 12739 89
imp 12649 5959
imp 12740 12741
= 3651 17
imp 12743 89
all 12744
imp 12745 89
imp 123 12696
imp 12746 12747
all 12748
spec 140 142 1937
spec 12749 4973 12750
spec 12742 1 12751
= 4973 4973
spec 12734 5 1937
refl 4973
law 12755
mp 12753 12754 12756
intro 12757
mp 12736 12752 12758
mp 12635 12759 1937
mp 11217 12732 12760
= 3269 1740
imp 12762 89
all 12763
imp 12764 89
+ 1745 394
= 17 12766
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
imp 12765 12771
imp 12772 89
imp 6991 355
imp 1735 12774
all 12775
all 12776
imp 12777 89
imp 12773 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
s 3746
= 592 12787
imp 12788 89
all 12789
imp 12790 89
* 1 12787
+ 12792 142
= 5 12793
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
imp 12791 12798
imp 12799 89
= 142 6623
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 6621 12805
imp 12806 89
= 127 6623
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 6621 12812
imp 12813 89
imp 12807 12814
imp 946 12815
all 12816
all 12817
imp 12818 89
imp 12800 12819
imp 12820 89
imp 12821 89
all 12822
imp 5770 446
imp 259 12824
all 12825
imp 5778 527
imp 259 12827
all 12828
* 891 142
s 12830
= 184 12831
imp 12832 89
all 12833
imp 12834 89
* 1 12831
+ 12836 17
= 5 12837
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
imp 12835 12842
imp 12843 89
= 394 551
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
imp 548 12849
imp 12850 89
imp 12851 565
imp 1735 12852
all 12853
all 12854
imp 12855 89
imp 12844 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 294 12861
imp 12829 12862
imp 523 12863
imp 294 398
imp 259 12865
all 12866
= 5 7541
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
imp 7539 12872
imp 12873 89
= 542 722
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
imp 719 12879
imp 12880 89
= 127 722
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
imp 719 12886
imp 12887 89
imp 12881 12888
imp 541 12889
all 12890
all 12891
imp 12892 89
imp 12874 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 393 12898
imp 12867 12899
imp 389 12900
all 12901
spec 581 1 1937
spec 580 5 12903
spec 12902 127 12904
spec 12864 17 12905
mp 255 12906 1937
mp 12826 12907 1937
= 12645 17
imp 12909 89
all 12910
imp 12911 89
= 128 12644
imp 12913 89
all 12914
imp 12915 89
+ 549 142
= 143 12917
imp 12918 89
all 12919
imp 12920 89
+ 12917 1
= 12922 5
imp 12923 89
all 12924
imp 12925 89
imp 12926 665
imp 12921 12927
spec 12573 12630 12574
spec 12928 5 12929
+ 17 394
= 12931 12630
spec 12914 394 1937
spec 2508 394 2509
mp 12932 12933 12934
intro 12935
mp 12916 12930 12936
mp 12912 12937 1937
mp 132 12908 12938
imp 7014 355
imp 2544 12940
all 12941
all 12942
imp 12943 89
imp 2563 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
spec 12950 1 1937
imp 1489 12814
imp 946 12954
all 12955
all 12956
imp 12957 89
imp 12800 12958
imp 12959 89
spec 12781 17 1937
mp 12800 1937 1937
= 394 6918
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 6916 12967
imp 12968 89
= 142 6918
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 6916 12974
imp 12975 89
imp 12969 12976
imp 9280 12977
= 394 722
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 719 12983
imp 12984 89
imp 12881 12985
imp 2544 12986
all 12987
spec 12988 5 1937
spec 12978 1 12989
mp 946 12990 1937
* 313 1480
s 12992
= 7 12993
imp 12994 89
all 12995
imp 12996 89
* 1 12993
+ 12998 5
= 2281 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12997 13004
imp 13005 89
imp 13006 12969
imp 9280 13007
imp 7014 12881
imp 2544 13009
all 13010
spec 13011 5 1937
spec 13008 1 13012
mp 946 13013 1937
mp 1489 13014 1937
mp 12807 12991 13015
intro 13016
intro 13017
gen 13018
gen 13019
mp 12957 12962 13020
intro 13021
mp 12960 12961 13022
intro 13023
mp 12783 12953 13024
intro 13025
intro 13026
mp 12818 1937 1937
intro 13028
intro 13029
mp 12820 1937 13030
intro 13031
dne 13032
mp 12818 13027 13033
intro 13034
intro 12962
intro 13036
mp 12820 1937 13037
intro 13038
dne 13039
mp 12800 13035 13040
intro 13041
mp 12821 13042 1937
mp 12952 1937 13043
intro 13044
gen 13045
mp 12823 12939 13046
intro 13047
dne 13048
mp 12786 1937 13049
intro 13050
gen 13051
mp 12679 12761 13052
intro 13053
dne 13054
intro 13055
mp 12635 1937 1937
intro 13057
intro 13058
mp 12637 1937 13059
intro 13060
dne 13061
mp 12635 13056 13062
intro 13063
mp 12629 1937 1937
intro 13065
intro 13066
mp 12637 1937 13067
intro 13068
dne 13069
mp 12629 13064 13070
intro 13071
mp 12638 1937 1937
intro 13073
intro 13074
mp 12640 1937 13075
intro 13076
dne 13077
mp 12638 13072 13078
intro 13079
mp 259 1937 1937
intro 13081
intro 13082
mp 12640 1937 13083
intro 13084
dne 13085
mp 259 13080 13086
intro 13087
mp 12641 13088 1937
mp 12673 1937 13089
intro 13090
gen 13091
mp 12643 12660 13092
intro 13093
dne 13094
gen 13095
gen 13096
gen 13097
gen 13098
mp 746 12626 13099
intro 13100
imp 729 12814
imp 1313 13102
all 13103
all 13104
imp 13105 89
all 13106
imp 13107 89
imp 294 13108
all 13109
spec 13109 5 1937
mp 3112 13111 3217
intro 13112
= 184 591
imp 13114 89
all 13115
imp 13116 89
imp 13117 13102
all 13118
all 13119
imp 13120 89
all 13121
imp 13122 89
imp 453 13123
imp 13109 13124
all 13125
imp 808 681
all 13127
all 13128
imp 13129 89
all 13130
imp 13131 89
imp 12313 13132
ind 13109
= 0 348
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 337 13139
imp 13140 89
imp 6630 13141
imp 808 13142
all 13143
all 13144
spec 13130 0 1937
mp 13145 13146 12331
intro 13147
intro 13148
mp 13133 13134 13149
mp 294 1937 1937
imp 1489 565
imp 6362 13152
all 13153
all 13154
imp 13155 89
all 13156
imp 13157 89
imp 6925 89
all 13159
imp 729 89
all 13161
imp 13162 89
= 1480 348
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 337 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
all 13173
spec 365 394 1937
spec 13174 142 13175
spec 13163 5 13176
imp 6991 12888
imp 895 13178
all 13179
all 13180
imp 13181 89
all 13182
imp 13183 89
* 591 394
s 13185
= 184 13186
imp 13187 89
all 13188
imp 13189 89
* 1 13186
+ 13191 17
= 5 13192
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
imp 13190 13197
imp 13198 89
imp 12985 12888
imp 713 13200
all 13201
all 13202
imp 13203 89
imp 13199 13204
imp 13205 89
imp 13206 89
all 13207
imp 5770 1380
imp 259 13209
all 13210
* 593 542
s 13212
= 184 13213
imp 13214 89
all 13215
imp 13216 89
* 1 13213
+ 13218 17
= 5 13219
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 13217 13224
imp 13225 89
= 542 1482
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 1479 13231
imp 13232 89
= 127 1482
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 1479 13238
imp 13239 89
imp 13233 13240
imp 946 13241
all 13242
all 13243
imp 13244 89
imp 13226 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 5770 13250
imp 13211 13251
imp 1808 13252
imp 294 5839
imp 259 13254
all 13255
= 5 7513
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 7512 13261
imp 13262 89
= 549 6984
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 6982 13268
imp 13269 89
= 127 6984
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
imp 6982 13275
imp 13276 89
imp 13270 13277
imp 541 13278
all 13279
all 13280
imp 13281 89
imp 13263 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 5778 13287
imp 13256 13288
imp 3268 13289
all 13290
= 720 551
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 548 13296
imp 13297 89
imp 13298 565
imp 541 13299
all 13300
all 13301
imp 13302 89
imp 537 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 294 13308
imp 530 13309
imp 523 13310
all 13311
all 13312
spec 581 5 1937
spec 13313 127 13314
spec 13291 17 13315
spec 13253 1 13316
mp 389 13317 1937
imp 5801 1380
imp 259 13319
spec 13320 1 1937
mp 259 13321 1937
= 143 542
imp 13323 89
all 13324
imp 13325 89
imp 11217 123
imp 8563 13327
spec 139 127 5962
spec 13328 394 13329
mp 393 13330 1937
mp 13326 13331 1937
mp 5778 13322 13332
intro 13333
intro 13334
gen 13335
mp 401 13318 13336
= 3651 142
imp 13338 89
all 13339
imp 13340 89
imp 11893 123
imp 7131 13342
spec 139 542 5962
spec 13343 127 13344
* 591 549
s 13346
= 7 13347
imp 13348 89
all 13349
imp 13350 89
* 1 13347
+ 13352 5
= 720 13353
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 13351 13358
imp 13359 89
imp 13360 6080
imp 1489 6140
all 13362
= 8 2281
imp 13364 89
all 13365
imp 13366 89
imp 7501 13367
all 13368
all 13369
spec 586 542 1937
spec 13370 394 13371
spec 13363 17 13372
spec 13361 1 13373
mp 6925 13374 1937
mp 5801 13345 13375
mp 13341 13376 1937
mp 393 13337 13377
imp 7014 13240
imp 2202 13379
all 13380
all 13381
imp 13382 89
all 13383
imp 13384 89
spec 13383 1 1937
= 5 394
imp 13387 89
= 695 549
imp 13389 89
all 13390
imp 13391 89
= 542 7639
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
imp 7638 13397
imp 13398 89
= 142 7639
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
imp 7638 13404
imp 13405 89
imp 13399 13406
imp 13392 13407
= 394 6984
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 6982 13413
imp 13414 89
imp 13270 13415
imp 1735 13416
all 13417
spec 13418 5 1937
spec 13408 1 13419
mp 713 13420 1937
* 313 2281
s 13422
= 7 13423
imp 13424 89
all 13425
imp 13426 89
* 1 13423
+ 13428 5
= 2369 13429
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 13427 13434
imp 13435 89
imp 13436 13399
imp 13392 13437
imp 7038 13270
imp 1735 13439
all 13440
spec 13441 5 1937
spec 13438 1 13442
mp 713 13443 1937
mp 6991 13444 1937
mp 12985 13421 13445
intro 13446
spec 7133 394 7134
spec 7140 394 7141
mp 895 13449 1937
mp 5955 13448 13450
mp 13388 13451 1937
mp 713 13447 13452
mp 12888 1937 13453
intro 13454
* 6 720
s 13456
= 184 13457
imp 13458 89
all 13459
imp 13460 89
* 1 13457
+ 13462 17
= 142 13463
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 13461 13468
imp 13469 89
subst 1054 5 394 1937 2418
* 891 1480
s 13472
= 7 13473
imp 13474 89
all 13475
imp 13476 89
* 1 13473
+ 13478 5
= 2281 13479
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 13477 13484
imp 13485 89
* 2198 720
s 13487
= 7 13488
imp 13489 89
all 13490
imp 13491 89
* 1 13488
+ 13493 5
= 142 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13492 13499
imp 13500 89
= 592 13473
imp 13502 89
all 13503
imp 13504 89
+ 13478 142
= 2281 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13505 13511
imp 13512 89
* 2198 2281
s 13514
= 3269 13515
imp 13516 89
all 13517
imp 13518 89
* 1 13515
+ 13520 394
= 2369 13521
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13519 13526
imp 13527 89
= 7 13515
imp 13529 89
all 13530
imp 13531 89
+ 13520 5
= 2369 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 13532 13538
imp 13539 89
imp 13540 5428
imp 13528 13541
* 2363 2369
s 13543
= 184 13544
imp 13545 89
all 13546
imp 13547 89
* 1 13544
+ 13549 17
= 2651 13550
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 13548 13555
imp 13556 89
= 7 13544
imp 13558 89
all 13559
imp 13560 89
+ 13549 5
= 2651 13562
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 13561 13567
imp 13568 89
imp 13569 119
imp 13557 13570
all 13571
* 313 2651
s 13573
= 184 13574
imp 13575 89
all 13576
imp 13577 89
* 1 13574
+ 13579 17
= 2794 13580
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
imp 13578 13585
imp 13586 89
= 7 13574
imp 13588 89
all 13589
imp 13590 89
+ 13579 5
= 2794 13592
imp 13593 89
all 13594
imp 13595 89
imp 13596 89
imp 13591 13597
imp 13598 89
imp 13599 119
imp 13587 13600
all 13601
all 13602
= 2867 492
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 490 13608
imp 13609 89
= 2867 647
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
imp 646 13615
imp 13616 89
imp 13617 119
imp 13610 13618
all 13619
all 13620
all 13621
spec 660 1480 1937
spec 13622 720 13623
spec 13603 394 13624
spec 13572 127 13625
spec 13542 1 13626
mp 13513 13627 1937
mp 13486 13628 1937
subst 13501 127 1 13629 1937
intro 13630
* 6 2281
s 13632
= 184 13633
imp 13634 89
all 13635
imp 13636 89
* 1 13633
+ 13638 17
= 2369 13639
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
imp 13637 13644
imp 13645 89
refl 394
law 13647
subst 5874 394 5 13471 13648
subst 13646 5 394 13649 1937
mp 13486 13631 13650
subst 13470 394 5 13471 13651
mp 12888 1937 13652
intro 13653
mp 13388 13455 13654
intro 13655
dne 13656
intro 13657
intro 13658
gen 13659
gen 13660
mp 13181 13386 13661
intro 13662
intro 13663
mp 13203 1937 1937
intro 13665
intro 13666
mp 13205 1937 13667
intro 13668
dne 13669
mp 13203 13664 13670
intro 13671
mp 13199 1937 1937
intro 13673
intro 13674
mp 13205 1937 13675
intro 13676
dne 13677
mp 13199 13672 13678
intro 13679
mp 13206 13680 1937
mp 13385 1937 13681
intro 13682
gen 13683
mp 13208 13378 13684
intro 13685
dne 13686
mp 13184 1937 13687
intro 13688
gen 13689
mp 13160 13177 13690
intro 13691
dne 13692
mp 13158 1937 13693
intro 13694
gen 13695
mp 13107 13151 13696
intro 13697
dne 13698
intro 13699
= 25 183
imp 13701 89
all 13702
imp 13703 89
imp 201 123
imp 13704 13705
spec 139 208 5962
spec 13706 17 13707
spec 117 1 1937
mp 117 13708 13709
mp 453 13710 1937
mp 294 13700 13711
intro 13712
intro 13713
gen 13714
mp 13126 13150 13715
mp 13110 13113 13716
intro 13717
intro 13718
intro 13719
gen 13720
gen 13721
gen 13722
gen 13723
mp 694 13101 13724
intro 13725
+ 500 5
= 13727 394
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 646 13732
imp 13733 89
+ 500 17
= 13735 394
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 490 13740
imp 13741 89
= 695 13186
imp 13743 89
all 13744
imp 13745 89
* 13186 1
+ 13747 127
= 13748 542
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 13746 13753
imp 13754 89
= 7 13186
imp 13756 89
all 13757
imp 13758 89
+ 13747 5
= 13760 542
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 13759 13765
imp 13766 89
imp 13767 1270
imp 13755 13768
* 13213 1
+ 13770 17
= 13771 549
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 13217 13776
imp 13777 89
= 7 13213
imp 13779 89
all 13780
imp 13781 89
+ 13770 5
= 13783 549
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13782 13788
imp 13789 89
imp 13790 119
imp 13778 13791
all 13792
= 617 720
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 616 13798
imp 13799 89
= 319 720
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 317 13805
imp 13806 89
imp 13807 119
imp 13800 13808
all 13809
all 13810
spec 636 142 1937
spec 13811 332 13812
spec 13793 5 13813
spec 13769 1 13814
+ 13191 5
= 542 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13759 13821
imp 13822 89
imp 13823 13767
* 544 1
+ 13825 5
= 13826 549
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
imp 548 13831
imp 13832 89
imp 558 13833
all 13834
= 720 348
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
imp 337 13840
imp 13841 89
= 339 720
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 337 13847
imp 13848 89
imp 13842 13849
all 13850
all 13851
spec 641 142 1937
spec 13852 127 13853
spec 13835 17 13854
spec 13824 5 13855
mp 499 13856 1937
mp 13742 13815 13857
spec 13824 1 13855
mp 654 13859 1937
mp 13734 13858 13860
intro 13861
intro 13862
gen 13863
gen 13864
gen 13865
gen 13866
gen 13867
mp 661 13726 13868
intro 13869
mp 337 1937 1937
intro 13871
intro 13872
mp 354 1937 13873
intro 13874
dne 13875
mp 337 1937 13876
mp 352 1937 1937
intro 13878
intro 13879
mp 354 1937 13880
intro 13881
dne 13882
spec 13737 1 1937
* 458 5
+ 13885 17
= 13886 1
subst 5867 142 348 1937 9606
= 13886 42
= 500 491
spec 66 333 1937
spec 13890 1 13891
refl 339
law 13893
subst 13889 338 347 13892 13894
subst 13887 348 142 13888 13895
mp 340 13884 13896
intro 13897
mp 13739 1937 13898
intro 13899
gen 13900
mp 351 13883 13901
intro 13902
dne 13903
mp 343 13877 13904
intro 13905
intro 13906
gen 13907
gen 13908
gen 13909
gen 13910
mp 642 13870 13911
intro 13912
imp 603 89
all 13914
+ 598 17
= 599 13916
= 3991 2507
= 142 127
imp 13918 13919
spec 9599 17 9600
spec 13920 598 13921
+ 11728 142
= 13923 1
* 593 1
+ 13925 127
+ 11728 127
= 13926 13927
= 695 593
imp 13929 89
all 13930
imp 13931 89
= 592 891
imp 13933 89
all 13934
imp 13935 89
+ 966 127
= 13937 542
+ 13925 142
= 13939 542
imp 13940 219
imp 13938 13941
imp 13936 13942
= 3269 2198
imp 13944 89
all 13945
imp 13946 89
+ 1739 142
= 13948 549
* 891 1
+ 13950 394
= 13951 549
imp 13952 219
imp 13949 13953
imp 13947 13954
all 13955
= 2548 2363
imp 13957 89
all 13958
imp 13959 89
+ 2549 394
= 13961 720
* 2198 1
+ 13963 17
= 13964 720
imp 13965 219
imp 13962 13966
imp 13960 13967
all 13968
all 13969
= 592 3274
imp 13971 89
all 13972
imp 13973 89
+ 2583 127
= 13975 1480
* 2363 1
+ 13977 17
= 13978 1480
imp 13979 219
imp 13976 13980
imp 13974 13981
all 13982
all 13983
all 13984
all 9530
spec 611 394 1937
spec 13986 142 13987
spec 13985 17 13988
spec 13970 127 13989
spec 13956 1 13990
spec 13943 5 13991
mp 13932 13992 1937
mp 603 13993 1937
mp 600 13994 1937
mp 123 12471 13995
= 3269 891
imp 13997 89
all 13998
imp 13999 89
= 13923 542
= 13926 542
imp 14002 294
imp 14001 14003
imp 14000 14004
= 2548 2198
imp 14006 89
all 14007
imp 14008 89
+ 1739 394
= 14010 549
+ 13950 142
= 14012 549
imp 14013 219
imp 14011 14014
imp 14009 14015
all 14016
= 3398 2363
imp 14018 89
all 14019
imp 14020 89
+ 2549 542
= 14022 720
imp 14023 13966
imp 14021 14024
all 14025
all 14026
spec 13985 127 13988
spec 14027 17 14028
spec 14017 5 14029
spec 14005 1 14030
mp 597 14031 1937
mp 600 14032 1937
mp 603 14033 1937
mp 219 13996 14034
subst 1054 5 1 14035 2418
subst 1565 1 5 14036 2158
refl 13916
law 14038
subst 13928 5 1 14037 14039
= 1 13937
refl 602
law 14042
subst 14041 602 394 1937 14043
subst 6226 602 13916 14040 14044
subst 13924 394 13916 14045 1937
mp 13917 13922 14046
mp 5427 1937 14047
intro 14048
gen 14049
mp 13915 1937 14050
intro 14051
dne 14052
mp 37 1937 14053
intro 14054
gen 14055
mp 620 1937 14056
intro 14057
dne 14058
intro 14059
mp 628 1937 1937
intro 14061
intro 14062
mp 630 1937 14063
intro 14064
dne 14065
mp 628 14060 14066
intro 14067
mp 317 1937 1937
intro 14069
intro 14070
mp 630 1937 14071
intro 14072
dne 14073
mp 317 14068 14074
intro 14075
mp 631 14076 1937
intro 14077
mp 621 1937 1937
intro 14079
intro 14080
mp 623 1937 14081
intro 14082
dne 14083
mp 621 14078 14084
intro 14085
intro 11650
intro 14087
mp 623 1937 14088
intro 14089
dne 14090
mp 616 14086 14091
intro 14092
mp 624 14093 1937
intro 14094
intro 14095
gen 14096
gen 14097
gen 14098
gen 14099
mp 637 13913 14100
intro 14101
s 13923
+ 14103 1
= 14104 13923
imp 14105 89
all 14106
imp 14107 89
spec 196 599 1937
+ 13937 1
= 14110 13923
imp 14111 89
all 14112
imp 14113 89
= 14104 13937
imp 14115 89
all 14116
imp 14117 89
+ 12040 394
s 14119
+ 14120 1
+ 4036 142
= 14121 14122
imp 14123 89
all 14124
imp 14125 89
+ 14122 1
= 14127 5
imp 14128 89
all 14129
imp 14130 89
= 14121 5
imp 14132 89
all 14133
imp 14134 89
imp 14131 14135
imp 14126 14136
* 2198 142
+ 14138 542
s 14139
+ 14140 1
= 14141 17
imp 14142 89
all 14143
imp 14144 89
= 14141 5
imp 14146 89
all 14147
imp 14148 89
imp 123 14149
imp 14145 14150
all 14151
s 599
spec 140 14153 1937
spec 14152 602 14154
spec 14137 599 14155
+ 11728 593
+ 14157 1
= 14158 13937
imp 14159 89
all 14160
imp 14161 89
= 14104 14157
imp 14163 89
all 14164
imp 14165 89
+ 12040 891
= 14121 14167
imp 14168 89
all 14169
imp 14170 89
+ 14167 1
= 14172 5
imp 14173 89
all 14174
imp 14175 89
imp 14176 14135
imp 14171 14177
+ 598 591
spec 14152 14179 14154
spec 14178 602 14180
+ 11728 591
+ 14182 1
= 14183 14157
imp 14184 89
all 14185
imp 14186 89
= 14104 14182
imp 14188 89
all 14189
imp 14190 89
+ 12040 593
= 14121 14192
imp 14193 89
all 14194
imp 14195 89
+ 14192 1
= 14197 5
imp 14198 89
all 14199
imp 14200 89
imp 14201 14135
imp 14196 14202
+ 598 313
spec 14152 14204 14154
spec 14203 14179 14205
= 14153 14204
= 14103 1
imp 14208 14135
spec 125 14153 1937
spec 14209 14204 14210
= 1 14182
addS 598 127
law 14213
refl 14204
law 14215
subst 14212 14204 14153 14214 14216
mp 14207 14211 14217
mp 14191 14206 14218
+ 11728 1
= 14220 11728
imp 14221 89
all 14222
imp 14223 89
+ 12040 1
= 14225 12040
imp 14226 89
all 14227
imp 14228 89
+ 12040 5
= 14197 14230
imp 14231 89
all 14232
imp 14233 89
imp 9662 14234
imp 14229 14235
+ 14138 1
= 14237 14138
imp 14238 89
all 14239
imp 14240 89
+ 14138 17
+ 14242 1
+ 14138 5
= 14243 14244
imp 14245 89
all 14246
imp 14247 89
imp 123 14248
imp 14241 14249
all 14250
+ 7311 1
= 14252 127
imp 14253 89
all 14254
imp 14255 89
+ 7311 17
+ 14257 1
= 14258 150
imp 14259 89
all 14260
imp 14261 89
imp 123 14262
imp 14256 14263
all 14264
all 14265
spec 159 598 1937
spec 14266 598 14267
spec 14251 313 14268
spec 14236 591 14269
spec 107 598 1937
mp 14224 14270 14271
mp 597 14272 1937
mp 14187 14219 14273
mp 14166 14181 14274
+ 966 1
= 14276 13937
imp 14277 89
all 14278
imp 14279 89
= 14158 966
imp 14281 89
all 14282
imp 14283 89
= 14172 4036
imp 14285 89
all 14286
imp 14287 89
= 4037 5
imp 14289 89
all 14290
imp 14291 89
imp 14292 14176
imp 14288 14293
+ 14138 2198
+ 14295 1
= 14296 17
imp 14297 89
all 14298
imp 14299 89
= 14296 5
imp 14301 89
all 14302
imp 14303 89
imp 123 14304
imp 14300 14305
all 14306
spec 140 14179 1937
spec 14307 601 14308
spec 14294 602 14309
* 593 183
+ 14311 1
= 14312 966
imp 14313 89
all 14314
imp 14315 89
= 14158 14311
imp 14317 89
all 14318
imp 14319 89
* 891 313
= 14172 14321
imp 14322 89
all 14323
imp 14324 89
+ 14321 1
= 14326 5
imp 14327 89
all 14328
imp 14329 89
imp 14330 14176
imp 14325 14331
* 591 6
spec 14307 14333 14308
spec 14332 601 14334
= 14179 14333
= 14157 1
imp 14337 14176
spec 125 14179 1937
spec 14338 14333 14339
= 1 14311
mulS 591 5
law 14342
refl 14333
law 14344
subst 14341 14333 14179 14343 14345
mp 14336 14340 14346
mp 14320 14335 14347
= 14326 1739
imp 14349 89
all 14350
imp 14351 89
imp 2986 14352
imp 12039 14353
= 3398 2198
imp 14355 89
all 14356
imp 14357 89
= 4046 2549
imp 14359 89
all 14360
imp 14361 89
imp 123 14362
imp 14358 14363
all 14364
= 6324 127
imp 14366 89
all 14367
imp 14368 89
* 2363 17
+ 14370 1
= 14371 163
imp 14372 89
all 14373
imp 14374 89
imp 123 14375
imp 14369 14376
all 14377
all 14378
spec 172 591 1937
spec 14379 591 14380
spec 14365 6 14381
spec 14354 1 14382
mp 12035 14383 12073
mp 201 14384 1937
mp 14316 14348 14385
mp 14284 14310 14386
= 602 602
spec 14278 17 1937
mp 14388 14389 14043
intro 14390
mp 14280 14387 14391
mp 14162 14275 14392
mp 14118 14156 14393
= 602 599
= 13937 1
imp 14396 14131
spec 125 602 1937
spec 14397 599 14398
= 1 13923
refl 599
law 14401
subst 14400 599 394 1937 14402
subst 14396 394 599 14403 1937
mp 14395 14399 14404
mp 14114 14394 14405
mp 14108 14109 14406
intro 14407
spec 589 1 1937
spec 588 5 14409
mp 763 14410 1937
mp 201 14408 14411
intro 14412
dne 14413
intro 14414
intro 14415
intro 14416
gen 14417
gen 14418
gen 14419
gen 14420
gen 14421
gen 14422
mp 612 14102 14423
intro 14424
imp 1565 89
spec 225 1 1937
spec 224 5 14427
mp 219 14428 11362
imp 1270 136
spec 125 5 1937
spec 14430 1 14431
subst 1565 1 5 1937 2158
mp 119 14432 14433
mp 123 1937 14434
intro 14435
mp 14426 14429 14436
intro 14437
gen 14438
gen 14439
mp 590 14425 14440
intro 14441
+ 5 347
= 14443 142
spec 8561 347 1937
* 5 458
+ 17 14446
= 14447 1
spec 3039 347 3040
subst 14448 348 142 13888 14449
mp 14444 14445 14450
intro 14451
mp 8563 1937 14452
intro 14453
gen 14454
mp 351 13883 14455
intro 14456
dne 14457
intro 14458
gen 14459
gen 14460
gen 14461
gen 14462
mp 587 14442 14463
intro 14464
s 9554
* 14466 1
* 13186 17
s 14468
= 14467 14469
imp 14470 89
all 14471
imp 14472 89
imp 1222 14473
all 14474
imp 14475 89
all 14476
imp 219 398
imp 259 14478
all 14479
* 6 542
s 14481
* 14482 1
* 6912 17
s 14484
= 14483 14485
imp 14486 89
all 14487
imp 14488 89
imp 453 14489
all 14490
imp 14491 89
all 14492
imp 14493 89
imp 14480 14494
imp 389 14495
spec 472 17 1937
spec 14496 5 14497
mp 523 14498 1937
mp 530 14499 1937
+ 13191 127
= 5 14501
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 13746 14506
imp 14507 89
imp 729 12888
imp 713 14509
all 14510
all 14511
imp 14512 89
imp 14508 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
s 13885
* 457 394
+ 14520 17
* 14519 14521
+ 394 14522
= 14523 492
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 490 14528
imp 14529 89
* 13213 127
s 14531
* 13212 549
+ 14533 142
* 14532 14534
+ 549 14535
= 14536 551
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
imp 548 14541
imp 14542 89
imp 558 14543
imp 541 14544
all 14545
all 14546
imp 14547 89
imp 14530 14548
imp 14549 89
s 338
* 332 142
+ 14552 5
* 14551 14553
+ 142 14554
spec 14516 14555 1937
= 25 457
imp 14557 89
all 14558
imp 14559 89
imp 136 7139
spec 190 5 1937
spec 14561 332 14562
= 143 457
imp 14564 89
all 14565
imp 14566 89
imp 11217 136
imp 9475 14568
= 143 17
imp 14570 89
all 14571
imp 14572 89
imp 123 665
imp 14573 14574
all 14575
spec 140 5 1937
spec 14576 127 14577
spec 14569 332 14578
mp 8482 14579 1937
+ 3092 1
= 14581 457
imp 14582 89
all 14583
imp 14584 89
= 143 3092
imp 14586 89
all 14587
imp 14588 89
* 51 394
= 2464 14590
imp 14591 89
all 14592
imp 14593 89
+ 14590 1
= 14595 5
imp 14596 89
all 14597
imp 14598 89
imp 14599 11217
imp 14594 14600
= 3618 17
imp 14602 89
all 14603
imp 14604 89
imp 123 5959
imp 14605 14606
all 14607
spec 140 127 1937
spec 14608 3015 14609
spec 14601 332 14610
= 127 3015
spec 11238 3015 11239
= 1 3092
spec 56 127 1937
refl 3015
law 14616
subst 14614 3015 127 14615 14617
mp 14612 14613 14618
mp 14589 14611 14619
= 143 142
imp 14621 89
all 14622
imp 14623 89
= 14595 598
imp 14625 89
all 14626
imp 14627 89
imp 11217 14628
imp 9435 14629
= 246 593
imp 14631 89
all 14632
imp 14633 89
+ 3004 1
= 14635 966
imp 14636 89
all 14637
imp 14638 89
imp 123 14639
imp 14634 14640
all 14641
= 14635 163
imp 14643 89
all 14644
imp 14645 89
imp 123 14646
imp 523 14647
all 14648
all 14649
spec 172 51 1937
spec 14650 183 14651
spec 14642 127 14652
spec 14630 127 14653
spec 250 17 1937
mp 9431 14654 14655
spec 107 127 1937
mp 14624 14656 14657
mp 14585 14620 14658
mp 14567 14580 14659
mp 14560 14563 14660
mp 490 1937 14661
* 1 14553
+ 14663 142
* 14664 333
+ 14665 5
= 14555 14666
spec 14525 14664 1937
s 500
* 14669 14521
+ 394 14670
* 1 14521
+ 14672 394
* 14673 458
+ 14674 17
= 14671 14675
s 13747
* 13185 542
+ 14678 5
* 14677 14679
+ 542 14680
* 1 14679
+ 14682 542
* 14683 13186
+ 14684 5
= 14681 14685
all 14686
s 13770
* 13212 17
+ 14689 5
* 14688 14690
+ 17 14691
* 1 14690
+ 14693 17
* 14694 13213
+ 14695 5
= 14692 14696
all 14697
all 14698
spec 485 332 1937
spec 14699 142 14700
spec 14687 5 14701
spec 14676 1 14702
mp 14667 14668 14703
intro 14704
mp 14527 14662 14705
intro 14706
mp 14530 1937 14707
= 13825 14535
imp 14709 89
all 14710
imp 14711 89
* 7476 1
= 14713 5
imp 14714 89
all 14715
imp 14716 89
+ 720 5
= 14718 7513
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 7512 14723
imp 14724 89
imp 14717 14725
imp 7520 14726
+ 14678 127
* 14469 14728
= 184 7522
imp 14730 89
all 14731
imp 14732 89
+ 7527 17
= 1480 14734
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
imp 14733 14739
imp 14740 89
* 7522 1
= 14742 5
imp 14743 89
all 14744
imp 14745 89
+ 1480 5
= 14747 14734
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 14733 14752
imp 14753 89
imp 14746 14754
imp 14741 14755
all 14756
= 184 12993
imp 14758 89
all 14759
imp 14760 89
+ 12998 17
= 2281 14762
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
imp 14761 14767
imp 14768 89
* 12993 1
= 14770 5
imp 14771 89
all 14772
imp 14773 89
+ 2281 5
= 14775 14762
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
imp 14761 14780
imp 14781 89
imp 14774 14782
imp 14769 14783
all 14784
all 14785
= 2369 492
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 490 14791
imp 14792 89
+ 2369 5
= 14794 492
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
imp 490 14799
imp 14800 89
imp 504 14801
imp 14793 14802
all 14803
all 14804
all 14805
spec 518 542 1937
spec 14806 394 14807
spec 14786 5 14808
spec 14757 1 14809
spec 14727 14729 14810
mp 558 14811 1937
= 13825 14532
imp 14813 89
all 14814
imp 14815 89
* 891 549
s 14817
* 14818 142
s 14819
= 14713 14820
imp 14821 89
all 14822
imp 14823 89
* 14820 5
= 14713 14825
imp 14826 89
all 14827
imp 14828 89
imp 14824 14829
= 14742 17
imp 14831 89
all 14832
imp 14833 89
= 14742 69
imp 14835 89
all 14836
imp 14837 89
imp 14834 14838
all 14839
spec 279 14466 1937
spec 14840 14469 14841
spec 14830 14728 14842
* 6 549
s 14844
* 14845 1
= 14846 14820
imp 14847 89
all 14848
imp 14849 89
imp 9026 14850
spec 14851 5 1937
mp 541 14852 1937
mp 14816 14843 14853
mp 14712 14812 14854
intro 14855
intro 14856
gen 14857
gen 14858
mp 14547 14708 14859
intro 14860
mp 14550 14556 14861
intro 14862
mp 14518 1937 14863
intro 14864
gen 14865
mp 14477 14500 14866
intro 14867
dne 14868
intro 14869
intro 14870
intro 14871
gen 14872
gen 14873
gen 14874
gen 14875
mp 582 14465 14876
intro 14877
mp 490 1937 1937
intro 14879
intro 14880
mp 498 1937 14881
intro 14882
dne 14883
mp 490 1937 14884
mp 496 1937 1937
intro 14886
intro 14887
mp 498 1937 14888
intro 14889
dne 14890
+ 542 17
= 14892 14501
imp 14893 89
all 14894
imp 14895 89
= 13747 17
imp 14897 89
all 14898
+ 549 127
+ 13218 142
= 14900 14901
imp 14902 89
all 14903
imp 14904 89
* 8 13186
+ 14906 127
= 14892 14907
spec 14903 8 1937
* 18 13213
+ 14910 142
= 2507 14911
* 5 13186
+ 14913 127
subst 6182 542 14914 1937 6197
* 17 13213
+ 14916 142
+ 14917 1
= 14918 14911
* 13213 5
= 1 14920
refl 13747
law 14922
subst 14921 13747 17 1937 14923
subst 1035 17 13747 14924 5438
+ 14917 14920
= 14926 1
* 1 8012
* 5 8012
+ 859 127
+ 14929 14930
+ 5 14931
+ 2312 14932
+ 14928 14933
+ 1 14934
= 1 14911
= 14911 1
+ 14929 859
+ 5 14938
+ 2312 14939
+ 14928 14940
+ 1 14941
+ 14942 127
* 5 8077
* 17 8077
+ 14945 5429
+ 17 14946
+ 809 14947
+ 14944 14948
+ 5 14949
+ 14950 142
= 14951 1
+ 14941 127
+ 1 14953
+ 14949 142
+ 5 14955
= 14956 8
= 14955 1
+ 14940 127
+ 14928 14959
+ 14948 142
+ 14944 14961
+ 14944 1
= 14962 14963
= 14961 1
+ 14939 127
+ 2312 14966
+ 14947 142
+ 809 14968
+ 809 1
= 14969 14970
= 14968 1
+ 14938 127
+ 5 14973
+ 14946 142
+ 17 14975
= 14976 25
+ 14946 1
+ 5429 1
+ 14945 14979
= 14978 14980
* 542 549
* 127 14982
+ 14983 5
+ 14984 1
+ 14983 8
= 14985 14986
all 14987
spec 23 14929 1937
spec 14988 859 14989
spec 14981 127 14990
refl 14974
law 14992
subst 14977 14973 14931 14991 14993
+ 14947 1
+ 17 14978
= 14995 14996
+ 127 8
= 174 14998
all 14999
spec 23 5 1937
spec 15000 14938 15001
spec 14997 127 15002
subst 14972 14974 14932 14994 15003
refl 14967
law 15005
subst 14971 14966 14932 15004 15006
+ 14948 1
+ 809 14995
= 15008 15009
+ 6240 5
+ 15011 1
+ 6240 8
= 15012 15013
all 15014
spec 23 2312 1937
spec 15015 14939 15016
spec 15010 127 15017
subst 14965 14967 14933 15007 15018
refl 14960
law 15020
subst 14964 14959 14933 15019 15021
+ 14949 1
+ 14944 15008
= 15023 15024
* 17 14982
+ 15026 5
+ 15027 1
+ 15026 8
= 15028 15029
all 15030
spec 23 14928 1937
spec 15031 14940 15032
spec 15025 127 15033
subst 14958 14960 14934 15022 15034
refl 14954
law 15036
subst 14957 14953 14934 15035 15037
+ 14950 1
+ 5 15023
= 15039 15040
spec 23 1 1937
spec 22 14941 15042
spec 15041 127 15043
subst 14952 14954 14935 15038 15044
= 14911 3991
= 14910 1
+ 8012 394
+ 51 15048
* 13 15049
+ 8077 542
+ 51 15051
* 11069 15052
= 15053 1
+ 14928 2312
+ 1 15055
+ 15056 14939
+ 14944 809
+ 5 15058
+ 15059 14947
= 15060 1
+ 15055 14939
+ 1 15062
+ 15058 14947
+ 5 15064
= 15065 8
+ 15058 1
+ 14944 14970
= 15067 15068
spec 15031 2312 15032
spec 15069 14939 15070
refl 15063
law 15072
subst 15066 15062 14941 15071 15073
+ 15059 1
+ 5 15067
= 15075 15076
spec 22 15055 15042
spec 15077 14939 15078
subst 15061 15063 14942 15074 15079
* 1 15049
* 5 15049
+ 15081 15082
* 5 15052
* 17 15052
+ 15084 15085
= 15086 1
+ 15056 15082
+ 15059 15085
= 15089 15075
= 15085 1
* 5 51
* 5 15048
+ 15092 15093
* 17 15051
+ 7781 15095
= 15096 1
+ 5 15093
+ 17 15095
= 15099 25
+ 8077 1
* 17 15101
+ 14945 70
= 15102 15103
* 127 8
+ 163 268
= 15105 15106
all 15107
spec 74 5 1937
spec 15108 8012 15109
spec 15104 394 15110
refl 15098
law 15112
subst 15100 15093 14938 15111 15113
+ 1 15095
= 15096 15115
refl 15094
law 15117
subst 15116 15092 5 4667 15118
subst 15097 15098 14939 15114 15119
* 17 246
+ 7781 70
= 15121 15122
spec 15108 51 15109
spec 15123 15048 15124
subst 15091 15094 14939 15120 15125
refl 15088
law 15127
subst 15090 15082 14939 15126 15128
+ 1 15085
= 15086 15130
= 15084 1
* 1 15048
+ 52 15133
* 5 15051
+ 15092 15135
= 15136 1
+ 1 15133
+ 5 15135
= 15139 8
* 5 15101
+ 14944 59
= 15141 15142
spec 74 1 1937
spec 73 8012 15144
spec 15143 394 15145
refl 15138
law 15147
subst 15140 15133 15055 15146 15148
+ 1 15135
= 15136 15150
spec 53 1 1937
refl 15134
law 15153
subst 15151 52 1 15152 15154
subst 15137 15138 15056 15149 15155
* 5 246
+ 15092 59
= 15157 15158
spec 73 51 15144
spec 15159 15048 15160
subst 15132 15134 15056 15156 15161
refl 15083
law 15163
subst 15131 15081 15056 15162 15164
subst 15087 15088 15057 15129 15165
* 11069 1
+ 59 70
= 15167 15168
spec 80 1 1937
spec 79 5 15170
spec 15169 15049 15171
subst 15054 15083 15057 15166 15172
subst 15054 15057 14942 15080 15173
* 13 13186
* 11069 13213
= 15176 15167
= 13213 1
+ 15048 51
+ 15051 51
= 15180 1
+ 51 394
+ 8012 15182
+ 8077 246
+ 51 15101
= 15184 15185
+ 14982 8
+ 14982 1
+ 5 15188
= 15187 15189
all 15190
spec 34 8012 1937
spec 15191 51 15192
spec 15186 394 15193
+ 8012 4963
+ 542 51
+ 8077 15196
= 15197 15101
spec 10727 51 10728
refl 15195
law 15200
subst 15198 4963 15182 15199 15201
+ 15051 1
+ 8077 3618
= 15203 15204
+ 14982 5
+ 15206 1
= 15207 15187
all 15208
spec 23 8012 1937
spec 15209 394 15210
spec 15205 51 15211
subst 15181 15195 15183 15202 15212
subst 15181 15183 15049 15194 15213
s 15048
= 1 15180
+ 15048 0
s 15217
+ 15051 0
s 15219
= 15220 208
add0 15048
law 15222
refl 15218
law 15224
subst 15221 15217 15048 15223 15225
addS 15048 0
law 15227
subst 15181 15218 15215 15226 15228
refl 15179
law 15230
subst 15216 15179 15215 15229 15231
= 13213 208
= 13212 1
* 3959 394
* 15182 542
= 15236 1
+ 394 8012
spec 10727 8012 10728
+ 14590 8012
* 51 542
+ 15241 8077
+ 1 8077
= 15242 15243
spec 56 394 1937
refl 15240
law 15246
subst 15244 14590 394 15245 15247
* 15182 1
+ 55 1127
= 15249 15250
spec 3983 142 3984
spec 15251 394 15252
subst 15237 15240 15238 15248 15253
subst 15237 15238 15048 15239 15254
= 13212 4733
= 593 1
= 1 4963
= 4963 1
= 4578 208
add0 142
law 15261
refl 3999
law 15263
subst 15260 3998 142 15262 15264
addS 142 0
law 15266
subst 15259 3999 591 15265 15267
refl 3995
law 15269
subst 15258 3995 591 15268 15270
subst 15257 3995 3959 4966 15271
refl 13185
law 15273
subst 15256 591 3959 15272 15274
subst 15234 15235 15048 15255 15275
refl 13186
law 15277
subst 15233 13185 15048 15276 15278
subst 15178 15215 15179 15232 15279
subst 15178 15179 15049 15214 15280
refl 15175
law 15282
subst 15177 13186 15049 15281 15283
= 14910 13218
refl 14906
law 15286
subst 15285 8 13 11091 15287
subst 15047 15175 15050 15284 15288
subst 15047 15050 14942 15174 15289
refl 14907
law 15291
subst 15046 14906 14942 15290 15292
subst 14937 14943 14935 15045 15293
subst 14936 14907 14935 15294 15292
+ 14932 15056
+ 5429 142
+ 14945 15297
+ 17 15298
+ 15299 15059
= 15300 1
+ 2312 14931
+ 14928 15302
+ 1 15303
+ 5 15304
+ 809 15298
+ 14944 15306
+ 5 15307
+ 17 15308
= 15309 1
+ 5 15303
+ 1 15311
+ 17 15307
+ 5 15313
= 15314 8
= 15313 1
+ 5 15302
+ 14928 15317
+ 17 15306
+ 14944 15319
= 15320 14963
+ 17 14970
+ 809 25
= 15322 15323
+ 5 128
= 14998 15325
all 15326
spec 34 5 1937
spec 15327 2312 15328
spec 15324 14931 15329
refl 15318
law 15331
subst 15321 15317 14933 15330 15332
+ 17 14963
+ 14944 25
= 15334 15335
spec 15327 14928 15328
spec 15336 15302 15337
subst 15316 15318 14934 15333 15338
refl 15312
law 15340
subst 15315 15311 14934 15339 15341
spec 15327 1 15328
spec 32 15303 15343
subst 15310 15312 14935 15342 15344
+ 14931 15056
+ 5 15346
+ 15298 15059
+ 17 15348
= 15349 25
= 15348 1
+ 2312 14930
+ 14928 15352
+ 1 15353
+ 14929 15354
+ 809 15297
+ 14944 15356
+ 5 15357
+ 14945 15358
= 15359 1
+ 14929 15353
+ 1 15361
+ 14945 15357
+ 5 15363
= 15364 8
= 15363 1
+ 14929 15352
+ 14928 15367
+ 14945 15356
+ 14944 15369
= 15370 14963
+ 14945 14970
+ 14945 1
+ 809 15373
= 15372 15374
+ 14983 1
+ 5 15376
= 14986 15377
all 15378
spec 34 14929 1937
spec 15379 2312 15380
spec 15375 14930 15381
refl 15368
law 15383
subst 15371 15367 15302 15382 15384
+ 14945 14963
+ 14944 15373
= 15386 15387
spec 15379 14928 15380
spec 15388 15352 15389
subst 15366 15368 15303 15385 15390
refl 15362
law 15392
subst 15365 15361 15303 15391 15393
+ 14945 8
+ 5 15373
= 15395 15396
spec 15379 1 15380
spec 15397 15353 15398
subst 15360 15362 15304 15394 15399
+ 14930 15056
+ 14929 15401
+ 15297 15059
+ 14945 15403
= 15404 15373
= 15403 1
+ 2312 127
+ 14928 15407
+ 1 15408
+ 859 15409
+ 809 142
+ 14944 15411
+ 5 15412
+ 5429 15413
= 15414 1
+ 859 15408
+ 1 15416
+ 5429 15412
+ 5 15418
= 15419 8
= 15418 1
+ 859 15407
+ 14928 15422
+ 5429 15411
+ 14944 15424
= 15425 14963
+ 5429 14970
+ 809 14979
= 15427 15428
+ 5590 8
+ 5590 1
+ 5 15431
= 15430 15432
all 15433
spec 34 859 1937
spec 15434 2312 15435
spec 15429 127 15436
refl 15423
law 15438
subst 15426 15422 15352 15437 15439
+ 5429 14963
+ 14944 14979
= 15441 15442
spec 15434 14928 15435
spec 15443 15407 15444
subst 15421 15423 15353 15440 15445
refl 15417
law 15447
subst 15420 15416 15353 15446 15448
+ 5429 8
+ 5 14979
= 15450 15451
spec 15434 1 15435
spec 15452 15408 15453
subst 15415 15417 15354 15449 15454
+ 127 15056
+ 859 15456
+ 142 15059
+ 5429 15458
= 15459 14979
= 15458 1
+ 127 15055
+ 1 15462
+ 142 15058
+ 5 15464
= 15465 8
= 15464 1
+ 127 2312
+ 14928 15468
+ 142 809
+ 14944 15470
= 15471 14963
spec 3992 2312 3993
refl 15469
law 15474
subst 15472 15468 15407 15473 15475
+ 142 14963
+ 14944 143
= 15477 15478
+ 394 8
+ 5 2464
= 15480 15481
all 15482
spec 34 127 1937
spec 15483 14928 15484
spec 15479 2312 15485
subst 15467 15469 15408 15476 15486
refl 15463
law 15488
subst 15466 15462 15408 15487 15489
spec 15483 1 15484
spec 4957 15055 15491
subst 15461 15463 15409 15490 15492
refl 15457
law 15494
subst 15460 15456 15409 15493 15495
+ 15297 1
+ 5429 143
= 15497 15498
+ 5590 5
+ 15500 1
= 15501 15430
all 15502
spec 23 859 1937
spec 15503 127 15504
spec 15499 15056 15505
subst 15406 15457 15410 15496 15506
subst 15406 15410 15354 15455 15507
refl 15402
law 15509
subst 15405 15401 15354 15508 15510
+ 15298 1
+ 14945 15497
= 15512 15513
spec 14988 14930 14989
spec 15514 15056 15515
subst 15351 15402 15355 15511 15516
subst 15351 15355 15304 15400 15517
refl 15347
law 15519
subst 15350 15346 15304 15518 15520
+ 15299 1
+ 17 15512
= 15522 15523
spec 15000 14931 15001
spec 15524 15056 15525
subst 15301 15347 15305 15521 15526
subst 15301 15305 14935 15345 15527
+ 14932 13747
+ 15299 14920
= 15530 15522
= 14920 1
* 15049 1
* 15052 5
= 15534 1
* 15048 1
+ 55 15536
* 15051 5
+ 790 15538
= 15539 1
+ 1 15536
+ 5 15538
= 15542 8
= 15538 1
+ 8277 1127
* 8077 5
+ 15546 2494
= 15547 1
+ 14928 1127
+ 14944 2494
= 15550 14963
= 2495 4733
spec 66 394 1937
spec 15552 1 15553
refl 15549
law 15555
subst 15551 1127 2312 15554 15556
= 15547 11379
= 15546 1
* 142 2312
* 394 809
= 15561 1
* 2258 394
* 859 1
* 5 1127
= 15564 15565
spec 85 142 4857
spec 15566 394 15567
* 1160 394
* 1125 542
= 15570 4733
spec 2477 1 2478
refl 15569
law 15573
subst 15571 1160 2258 15572 15574
= 1 15570
spec 8436 1 8437
spec 4871 394 15577
subst 15576 15569 15560 15578 15574
subst 15562 15569 15563 15575 15579
subst 15562 15563 14928 15568 15580
* 394 2494
= 15582 1127
refl 8278
law 15584
subst 15583 1127 2312 15554 15585
* 8077 1
* 394 2495
= 15587 15588
spec 8436 394 8437
spec 15589 1 15590
subst 15559 8278 15560 15586 15591
subst 15559 15560 14928 15581 15592
refl 15545
law 15594
subst 15558 8277 14928 15593 15595
subst 15548 15549 15055 15557 15596
* 15051 1
+ 15587 2495
= 15598 15599
* 15206 1
* 14982 1
+ 15602 59
= 15601 15603
all 15604
spec 80 8012 1937
spec 15605 394 15606
spec 15600 1 15607
subst 15544 15545 15055 15597 15608
refl 15541
law 15610
subst 15543 15536 15055 15609 15611
+ 1 15538
= 15539 15613
refl 15537
law 15615
subst 15614 55 1 1983 15616
subst 15540 15541 15056 15612 15617
* 15052 1
+ 55 15598
= 15619 15620
spec 3983 15048 3984
spec 15621 1 15622
subst 15535 15537 15056 15618 15623
= 14920 64
subst 15625 13186 15049 15281 14923
subst 15532 15533 15056 15624 15626
refl 15529
law 15628
subst 15531 13747 15056 15627 15629
+ 1 14920
= 14926 15631
= 14917 1
= 14917 3991
= 14916 1
= 14916 70
refl 14913
law 15637
subst 15636 13186 15049 15281 15638
subst 15635 15082 14939 15126 15639
refl 14914
law 15641
subst 15634 14913 14939 15640 15642
subst 15633 14966 14932 15004 15643
+ 14914 13747
refl 15645
law 15646
subst 15632 14914 14932 15644 15647
subst 14927 15529 15296 15630 15648
subst 14927 15296 14935 15528 15649
subst 14927 14935 14907 15295 15650
subst 14919 13747 17 14925 15651
subst 14912 14914 542 14915 15652
mp 14908 14909 15653
intro 15654
mp 14905 1937 15655
intro 15656
gen 15657
mp 14899 1937 15658
intro 15659
dne 15660
mp 14896 1937 15661
intro 15662
gen 15663
mp 495 14891 15664
intro 15665
dne 15666
mp 509 14885 15667
intro 15668
intro 15669
intro 15670
gen 15671
gen 15672
gen 15673
gen 15674
gen 15675
mp 519 14878 15676
intro 15677
* 696 1255
+ 127 15679
= 15680 1
* 1 3808
* 127 127
* 17 15683
* 1 15684
+ 17 1400
+ 5 15686
+ 15685 15687
+ 8329 15688
+ 15682 15689
+ 64 15690
* 5 1255
+ 15692 127
* 15693 591
+ 15694 17
= 1 15695
= 15695 1
+ 15685 15686
+ 8329 15698
+ 15682 15699
+ 64 15700
+ 15701 5
* 5 1395
* 142 142
* 127 15704
* 5 15705
+ 127 1984
+ 15706 15707
+ 8244 15708
+ 15703 15709
+ 6250 15710
+ 15711 17
= 15712 1
+ 15700 5
+ 64 15714
+ 15710 17
+ 6250 15716
+ 6250 1
= 15717 15718
= 15716 1
+ 15699 5
+ 15682 15721
+ 15709 17
+ 15703 15723
+ 15703 1
= 15724 15725
= 15723 1
+ 15698 5
+ 8329 15728
+ 15708 17
+ 8244 15730
+ 8244 1
= 15731 15732
= 15730 1
+ 15686 5
+ 15685 15735
+ 15707 17
+ 15706 15737
+ 15706 1
= 15738 15739
= 15737 1
+ 5 1400
+ 17 15742
+ 127 25
+ 17 128
= 15744 15745
spec 4958 5 4959
spec 15746 1400 15747
+ 1400 5
+ 17 15749
+ 1984 17
+ 127 15751
= 15752 128
+ 1984 1
+ 1 1984
= 15754 15755
spec 15 1400 1937
spec 15756 5 15757
refl 15750
law 15759
subst 15753 15749 15742 15758 15760
+ 15707 1
+ 127 15754
= 15762 15763
spec 4976 1400 4977
spec 15764 5 15765
subst 15741 15750 15743 15761 15766
subst 15741 15743 15687 15748 15767
refl 15736
law 15769
subst 15740 15735 15687 15768 15770
+ 15708 1
+ 15706 15762
= 15772 15773
* 394 394
* 142 15775
* 17 15776
+ 15777 5
+ 15778 1
+ 15777 8
= 15779 15780
all 15781
spec 23 15685 1937
spec 15782 15686 15783
spec 15774 5 15784
subst 15734 15736 15688 15771 15785
refl 15729
law 15787
subst 15733 15728 15688 15786 15788
+ 15709 1
+ 8244 15772
= 15790 15791
* 17 8012
+ 15793 5
+ 15794 1
+ 15793 8
= 15795 15796
all 15797
spec 23 8329 1937
spec 15798 15698 15799
spec 15792 5 15800
subst 15727 15729 15689 15789 15801
refl 15722
law 15803
subst 15726 15721 15689 15802 15804
+ 15710 1
+ 15703 15790
= 15806 15807
* 17 1530
+ 15809 5
+ 15810 1
+ 15809 8
= 15811 15812
all 15813
spec 23 15682 1937
spec 15814 15699 15815
spec 15808 5 15816
subst 15720 15722 15690 15805 15817
refl 15715
law 15819
subst 15719 15714 15690 15818 15820
+ 15711 1
+ 6250 15806
= 15822 15823
+ 15749 1
+ 1400 8
= 15825 15826
all 15827
spec 23 64 1937
spec 15828 15700 15829
spec 15824 5 15830
subst 15713 15715 15691 15821 15831
= 15695 42
= 15694 1
+ 8329 17
+ 64 15835
* 15836 2460
+ 8244 127
+ 6250 15838
* 15839 3959
= 15840 1
+ 64 15682
+ 15842 15699
+ 6250 15703
+ 15844 1
+ 6250 15725
= 15845 15846
spec 15828 15682 15829
spec 15847 15699 15848
* 64 2460
* 15835 2460
+ 15850 15851
* 6250 3959
* 15838 3959
+ 15853 15854
= 15855 1
+ 15842 15851
+ 15844 15854
= 15858 15845
= 15854 1
+ 8329 15685
+ 15861 15686
+ 8244 15706
+ 15863 1
+ 8244 15739
= 15864 15865
spec 15798 15685 15799
spec 15866 15686 15867
* 8329 2460
* 17 2460
+ 15869 15870
* 8244 3959
* 127 3959
+ 15872 15873
= 15874 1
+ 15861 15870
+ 15863 15873
= 15877 15864
= 15873 1
+ 7781 1400
* 127 51
+ 15881 1984
= 15882 15755
refl 15880
law 15884
subst 15883 7781 17 7782 15885
* 127 246
+ 15881 268
= 15887 15888
* 142 8
+ 1158 1160
= 15890 15891
all 15892
spec 74 17 1937
spec 15893 51 15894
spec 15889 127 15895
subst 15879 15880 15686 15886 15896
refl 15876
law 15898
subst 15878 15870 15686 15897 15899
+ 1 15873
= 15874 15901
= 15872 1
* 8329 51
* 8329 127
+ 15904 15905
* 8244 51
* 8244 142
+ 15907 15908
= 15909 1
+ 8329 15905
+ 8244 15908
= 15912 15732
= 15908 1
* 1400 127
* 1 15915
* 1984 142
* 5 15917
= 15918 59
spec 8385 127 8386
refl 15916
law 15921
subst 15919 15915 15684 15920 15922
* 8244 1
* 5 8383
= 15924 15925
spec 85 1400 4857
spec 15926 127 15927
subst 15914 15916 15685 15923 15928
refl 15911
law 15930
subst 15913 15905 15685 15929 15931
+ 1 15908
= 15909 15933
spec 53 8329 1937
refl 15906
law 15936
subst 15934 15904 8329 15935 15937
subst 15910 15911 15861 15932 15938
* 8244 246
+ 15907 15924
= 15940 15941
* 15793 8
* 15793 5
* 15793 1
+ 15944 15945
= 15943 15946
all 15947
spec 74 8329 1937
spec 15948 51 15949
spec 15942 127 15950
subst 15903 15906 15861 15939 15951
refl 15871
law 15953
subst 15902 15869 15861 15952 15954
subst 15875 15876 15862 15900 15955
* 15838 1
+ 15924 268
= 15957 15958
* 15794 1
+ 15945 59
= 15960 15961
all 15962
spec 80 8329 1937
spec 15963 17 15964
spec 15959 2460 15965
subst 15860 15871 15862 15956 15966
subst 15860 15862 15699 15868 15967
refl 15857
law 15969
subst 15859 15851 15699 15968 15970
+ 1 15854
= 15855 15972
= 15853 1
* 64 51
* 64 127
+ 15975 15976
* 6250 51
* 6250 142
+ 15978 15979
= 15980 1
+ 64 15976
+ 6250 15979
= 15983 15718
* 6250 1
* 5 70
= 15985 15986
spec 85 5 4857
spec 15987 127 15988
refl 15982
law 15990
subst 15984 15976 15682 15989 15991
+ 1 15979
= 15980 15993
spec 53 64 1937
refl 15977
law 15996
subst 15994 15975 64 15995 15997
subst 15981 15982 15842 15992 15998
* 6250 246
+ 15978 15985
= 16000 16001
* 1400 8
* 1400 5
+ 16004 6252
= 16003 16005
all 16006
spec 74 64 1937
spec 16007 51 16008
spec 16002 127 16009
subst 15974 15977 15842 15999 16010
refl 15852
law 16012
subst 15973 15850 15842 16011 16013
subst 15856 15857 15843 15971 16014
* 15839 1
+ 15985 15957
= 16016 16017
* 15749 1
+ 6252 59
= 16019 16020
all 16021
spec 80 64 1937
spec 16022 15835 16023
spec 16018 2460 16024
subst 15841 15852 15843 16015 16025
subst 15841 15843 15701 15849 16026
* 15836 313
* 15839 591
= 16029 16016
refl 16028
law 16031
subst 16030 313 2460 4012 16032
* 1 591
= 15694 16034
= 15693 1
+ 64 8329
+ 16037 17
+ 6250 8244
+ 16039 1
+ 6250 15732
= 16040 16041
spec 15828 8329 15829
spec 16042 17 16043
= 15693 2507
= 15692 1
* 1 15742
* 5 25
+ 6250 59
= 16048 16049
spec 73 5 15144
spec 16050 1400 16051
= 15692 59
= 1255 1
= 1255 42
refl 475
law 16056
subst 16055 378 1400 8338 16057
subst 16054 15749 15742 15758 16058
refl 478
law 16060
subst 16053 475 15742 16059 16061
subst 16046 16047 16037 16052 16062
refl 479
law 16064
subst 16045 478 16037 16063 16065
subst 16036 16038 15836 16044 16066
refl 480
law 16068
subst 16035 479 15836 16067 16069
subst 15834 16028 15837 16033 16070
subst 15834 15837 15701 16027 16071
refl 481
law 16073
subst 15833 480 15701 16072 16074
subst 15697 15702 15691 15832 16075
subst 15696 481 15691 16076 16074
+ 15685 15742
+ 8329 16078
+ 15682 16079
+ 64 16080
+ 17 16081
+ 17 1984
+ 15706 16083
+ 8244 16084
+ 15703 16085
+ 6250 16086
+ 127 16087
= 16088 1
+ 17 16080
+ 64 16090
+ 127 16086
+ 6250 16092
= 16093 15718
= 16092 1
+ 17 16079
+ 15682 16096
+ 127 16085
+ 15703 16098
= 16099 15725
= 16098 1
+ 17 16078
+ 8329 16102
+ 127 16084
+ 8244 16104
= 16105 15732
= 16104 1
+ 15685 15743
+ 127 16083
+ 15706 16109
= 16110 15739
refl 16108
law 16112
subst 16111 15743 15687 15748 16113
+ 127 15739
+ 15706 128
= 16115 16116
spec 4958 15685 4959
spec 16117 15742 16118
subst 16107 16108 15688 16114 16119
refl 16103
law 16121
subst 16106 16102 15688 16120 16122
+ 127 15732
+ 8244 128
= 16124 16125
spec 4958 8329 4959
spec 16126 16078 16127
subst 16101 16103 15689 16123 16128
refl 16097
law 16130
subst 16100 16096 15689 16129 16131
+ 127 15725
+ 15703 128
= 16133 16134
spec 4958 15682 4959
spec 16135 16079 16136
subst 16095 16097 15690 16132 16137
refl 16091
law 16139
subst 16094 16090 15690 16138 16140
+ 127 15718
+ 6250 128
= 16142 16143
spec 4958 64 4959
spec 16144 16080 16145
subst 16089 16091 15691 16141 16146
= 15680 128
= 15679 1
+ 1 993
+ 51 16150
* 16151 15742
+ 5 3000
+ 51 16153
* 16154 16083
= 16155 1
+ 15682 15861
+ 64 16157
+ 15742 16158
+ 15703 15863
+ 6250 16160
+ 16083 16161
= 16162 1
+ 15685 1400
+ 8329 16164
+ 15682 16165
+ 64 16166
+ 5 16167
+ 15706 1984
+ 8244 16169
+ 15703 16170
+ 6250 16171
+ 17 16172
= 16173 1
+ 5 16166
+ 64 16175
+ 17 16171
+ 6250 16177
= 16178 15718
= 16177 1
+ 5 16165
+ 15682 16181
+ 17 16170
+ 15703 16183
= 16184 15725
= 16183 1
+ 5 16164
+ 8329 16187
+ 17 16169
+ 8244 16189
= 16190 15732
+ 17 15739
+ 15706 25
= 16192 16193
spec 15327 15685 15328
spec 16194 1400 16195
refl 16188
law 16197
subst 16191 16187 16078 16196 16198
+ 17 15732
+ 8244 25
= 16200 16201
spec 15327 8329 15328
spec 16202 16164 16203
subst 16186 16188 16079 16199 16204
refl 16182
law 16206
subst 16185 16181 16079 16205 16207
+ 17 15725
+ 15703 25
= 16209 16210
spec 15327 15682 15328
spec 16211 16165 16212
subst 16180 16182 16080 16208 16213
refl 16176
law 16215
subst 16179 16175 16080 16214 16216
+ 17 15718
+ 6250 25
= 16218 16219
spec 15327 64 15328
spec 16220 16166 16221
subst 16174 16176 16081 16217 16222
+ 1400 16158
+ 5 16224
+ 1984 16161
+ 17 16226
= 16227 25
= 16226 1
+ 1400 16157
+ 64 16230
+ 1984 16160
+ 6250 16232
= 16233 15718
= 16232 1
+ 1400 15861
+ 15682 16236
+ 1984 15863
+ 15703 16238
= 16239 15725
= 16238 1
+ 1400 15685
+ 8329 16242
+ 1984 15706
+ 8244 16244
= 16245 15732
spec 15756 15685 15757
refl 16243
law 16248
subst 16246 16242 16164 16247 16249
+ 1984 15732
+ 8244 15754
= 16251 16252
+ 8012 8
+ 8012 1
+ 5 16255
= 16254 16256
all 16257
spec 34 1400 1937
spec 16258 8329 16259
spec 16253 15685 16260
subst 16241 16243 16165 16250 16261
refl 16237
law 16263
subst 16240 16236 16165 16262 16264
+ 1984 15725
+ 15703 15754
= 16266 16267
spec 16258 15682 16259
spec 16268 15861 16269
subst 16235 16237 16166 16265 16270
refl 16231
law 16272
subst 16234 16230 16166 16271 16273
+ 1984 15718
+ 6250 15754
= 16275 16276
spec 16258 64 16259
spec 16277 16157 16278
subst 16229 16231 16167 16274 16279
refl 16225
law 16281
subst 16228 16224 16167 16280 16282
+ 16083 1
+ 17 15754
= 16284 16285
spec 15000 1400 15001
spec 16286 16158 16287
subst 16163 16225 16168 16283 16288
subst 16163 16168 16081 16223 16289
* 51 15742
* 16150 15742
+ 16291 16292
* 51 16083
* 16153 16083
+ 16294 16295
= 16296 1
+ 15742 16292
+ 16083 16295
= 16299 16284
= 16295 1
+ 15682 15685
+ 16037 16302
+ 15703 15706
+ 16039 16304
= 16305 1
+ 8329 16302
+ 64 16307
+ 8244 16304
+ 6250 16309
= 16310 15718
+ 8244 15725
+ 15703 15732
= 16312 16313
+ 15793 1
+ 5 16315
= 15796 16316
all 16317
spec 34 8329 1937
spec 16318 15682 16319
spec 16314 15685 16320
refl 16308
law 16322
subst 16311 16307 16157 16321 16323
spec 16042 16302 16043
subst 16306 16308 16158 16324 16325
* 993 15742
+ 16047 16327
* 5 16083
* 3000 16083
+ 16329 16330
= 16331 1
+ 16037 16327
+ 16039 16330
= 16334 16040
= 16330 1
* 993 5
* 993 1400
+ 16337 16338
* 3000 17
* 3000 1984
+ 16340 16341
= 16342 1
+ 15682 16338
+ 15703 16341
= 16345 15725
= 16341 1
* 127 1400
* 1 16348
* 142 1984
* 5 16350
= 16351 59
= 16350 1
* 378 127
* 1254 142
= 16355 2258
refl 16354
law 16357
subst 16356 378 1400 8338 16358
= 1 16355
* 142 268
= 8317 16361
spec 4872 17 4873
spec 16362 127 16363
subst 16360 16354 16348 16364 16358
subst 16353 16354 15915 16359 16365
subst 16353 15915 15684 15920 16366
refl 16349
law 16368
subst 16352 16348 15684 16367 16369
spec 4856 1400 4858
subst 16347 16349 15685 16370 16371
refl 16344
law 16373
subst 16346 16338 15685 16372 16374
+ 1 16341
= 16342 16376
= 16340 1
* 1 163
* 5 161
= 16380 59
refl 16379
law 16382
subst 16381 163 3808 3822 16383
spec 4856 5 4858
subst 16378 16379 15682 16384 16385
refl 16339
law 16387
subst 16377 16337 15682 16386 16388
subst 16343 16344 16302 16375 16389
* 3000 25
+ 16340 4854
= 16391 16392
* 1390 8
* 1390 5
* 1390 1
+ 16395 16396
= 16394 16397
all 16398
spec 74 993 1937
spec 16399 5 16400
spec 16393 1400 16401
subst 16336 16339 16302 16390 16402
refl 16333
law 16404
subst 16335 16327 16302 16403 16405
+ 1 16330
= 16331 16407
refl 16328
law 16409
subst 16408 16047 16037 16052 16410
subst 16332 16333 16303 16406 16411
* 16153 1
+ 59 4854
= 16413 16414
spec 79 993 15170
spec 16415 15742 16416
subst 16301 16328 16303 16412 16417
subst 16301 16303 16158 16326 16418
refl 16298
law 16420
subst 16300 16292 16158 16419 16421
+ 1 16295
= 16296 16423
= 16294 1
* 51 1400
+ 790 16426
* 51 1984
+ 3004 16428
= 16429 1
+ 5 16426
+ 17 16428
= 16432 25
spec 56 1400 1937
refl 16431
law 16435
subst 16433 16426 1400 16434 16436
+ 1 16428
= 16429 16438
refl 16427
law 16440
subst 16439 790 5 3059 16441
subst 16430 16431 15742 16437 16442
* 51 25
+ 3004 55
= 16444 16445
* 51 8
+ 790 55
= 16447 16448
all 16449
spec 74 51 1937
spec 16450 5 16451
spec 16446 1400 16452
subst 16425 16427 15742 16443 16453
refl 16293
law 16455
subst 16424 16291 15742 16454 16456
subst 16297 16298 16159 16422 16457
* 16154 1
+ 55 16413
= 16459 16460
spec 3983 16150 3984
spec 16461 15742 16462
subst 16156 16293 16159 16458 16463
subst 16156 16159 16081 16290 16464
* 16151 475
* 16154 1255
= 16467 16459
refl 16466
law 16469
subst 16468 475 15742 16059 16470
* 1 1255
= 15679 16472
= 696 1
+ 16150 51
+ 16153 51
= 16476 1
+ 51 993
+ 1 16478
+ 5 246
+ 51 8
= 16480 16481
spec 34 1 1937
spec 33 51 16483
spec 16482 993 16484
+ 993 51
+ 1 16486
+ 3000 51
+ 5 16488
= 16489 8
+ 3000 1
+ 1 3000
= 16491 16492
spec 15 993 1937
spec 16493 51 16494
refl 16487
law 16496
subst 16490 16486 16478 16495 16497
+ 16153 1
+ 5 16491
= 16499 16500
spec 22 993 15042
spec 16501 51 16502
subst 16477 16487 16479 16498 16503
subst 16477 16479 16151 16485 16504
s 16150
= 1 16476
+ 16150 0
s 16508
+ 16153 0
s 16510
= 16511 208
add0 16150
law 16513
refl 16509
law 16515
subst 16512 16508 16150 16514 16516
addS 16150 0
law 16518
subst 16477 16509 16506 16517 16519
refl 16475
law 16521
subst 16507 16475 16506 16520 16522
= 696 208
= 598 1
* 2460 1
* 3959 5
= 16527 1
+ 55 268
+ 790 1158
= 16530 1
+ 1 268
+ 5 1158
= 16533 8
refl 16532
law 16535
subst 16534 268 993 4861 16536
+ 1 1158
= 16530 16538
refl 16529
law 16540
subst 16539 55 1 1983 16541
subst 16531 16532 16150 16537 16542
spec 3979 1 3985
subst 16528 16529 16150 16543 16544
= 598 64
refl 318
law 16547
subst 16546 313 2460 4012 16548
subst 16525 16526 16150 16545 16549
refl 474
law 16551
subst 16524 318 16150 16550 16552
subst 16474 16506 16475 16523 16553
subst 16474 16475 16151 16505 16554
refl 476
law 16556
subst 16473 474 16151 16555 16557
subst 16149 16466 16152 16471 16558
subst 16149 16152 16081 16465 16559
refl 477
law 16561
subst 16148 476 16081 16560 16562
subst 15681 16082 15691 16147 16563
subst 15681 15691 481 16077 16564
gen 16565
gen 16566
gen 16567
gen 16568
mp 486 15678 16569
intro 16570
imp 453 14473
all 16572
imp 16573 89
all 16574
imp 16575 89
imp 219 16576
all 16577
spec 16577 1 1937
spec 107 1 1937
mp 107 16579 16580
intro 16581
imp 317 14473
all 16583
imp 16584 89
all 16585
imp 16586 89
imp 409 16587
imp 16577 16588
all 16589
= 7 0
imp 16591 89
all 16592
imp 16593 89
imp 16594 464
all 16595
imp 16596 89
all 16597
imp 16598 89
imp 112 16599
ind 16577
s 9489
* 16602 1
* 333 0
s 16604
= 16603 16605
imp 16606 89
all 16607
imp 16608 89
imp 16594 16609
all 16610
spec 16597 0 1937
spec 196 1 1937
imp 112 201
imp 808 16614
spec 8587 0 8588
spec 16615 1 16616
mp 16594 16617 1937
mp 112 16618 9700
mp 195 16613 16619
intro 16620
dne 16621
intro 16622
gen 16623
mp 16611 16612 16624
intro 16625
intro 16626
mp 16600 16601 16627
spec 13706 5 13707
mp 117 16629 13709
mp 409 16630 1937
mp 219 1937 16631
* 13213 17
s 16633
= 14483 16634
imp 16635 89
all 16636
imp 16637 89
imp 8572 16638
all 16639
imp 16640 89
all 16641
imp 16642 89
* 414 5
= 16644 14677
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
all 16649
* 544 5
= 16651 14688
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
imp 1222 16658
imp 14624 16659
imp 13211 16660
imp 1808 16661
imp 5778 5839
imp 259 16663
all 16664
* 715 5
s 14713
= 16666 16667
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 409 16674
imp 8563 16675
imp 16665 16676
imp 3268 16677
all 16678
imp 393 6181
imp 259 16680
all 16681
* 1475 5
* 7621 1
s 16684
= 16683 16685
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 409 16692
imp 405 16693
imp 16682 16694
imp 3334 16695
all 16696
all 16697
spec 430 127 1937
spec 16698 17 16699
spec 16679 17 16700
spec 16662 5 16701
mp 389 16702 1937
mp 401 16703 1937
spec 107 17 1937
mp 8466 16704 16705
mp 1497 16706 1937
* 14818 17
s 16708
= 14846 16709
imp 16710 89
all 16711
imp 16712 89
imp 11634 16713
all 16714
imp 16715 89
all 16716
imp 16717 89
= 7 891
imp 16719 89
all 16720
imp 16721 89
* 13457 1
* 13488 17
s 16724
= 16723 16725
imp 16726 89
all 16727
imp 16728 89
imp 16722 16729
all 16730
imp 16731 89
all 16732
imp 16733 89
* 142 16709
+ 16735 17
* 14818 16736
s 16737
= 14846 16738
imp 16739 89
all 16740
imp 16741 89
imp 11634 16742
all 16743
* 17 14677
+ 16745 1
spec 16732 16746 1937
* 1475 1
= 16748 5
imp 16749 89
all 16750
imp 16751 89
s 14920
* 14532 16753
* 127 16753
+ 16755 5
* 13213 16756
s 16757
= 1 16738
* 14818 1
s 16760
* 142 16761
+ 16762 1
* 14818 16763
s 16764
* 14820 16761
= 16765 16766
* 13488 1
s 16768
* 5 16769
+ 16770 1
* 13488 16771
s 16772
* 13488 5
s 16774
* 16775 16769
= 16773 16776
all 16777
spec 441 13213 1937
spec 16778 127 16779
spec 16767 5 16780
refl 16758
law 16782
subst 16759 16758 16754 16781 16783
imp 8887 89
* 14820 16709
= 14846 16786
imp 16787 89
all 16788
imp 16789 89
* 13488 394
s 16791
= 16748 16792
imp 16793 89
all 16794
imp 16795 89
* 16792 5
= 16748 16797
imp 16798 89
all 16799
imp 16800 89
imp 16796 16801
= 14770 17
imp 16803 89
all 16804
imp 16805 89
= 14770 69
imp 16807 89
all 16808
imp 16809 89
imp 16806 16810
all 16811
* 208 542
s 16813
spec 279 16814 1937
spec 16812 14532 16815
spec 16802 16753 16816
= 16723 16792
imp 16818 89
all 16819
imp 16820 89
imp 9026 16821
spec 16822 1 1937
spec 224 142 14427
spec 281 142 8573
mp 11634 16825 1937
mp 5770 16824 16826
mp 16785 16827 1937
mp 1263 16823 16828
mp 14850 16817 16829
mp 16790 1937 16830
intro 16831
* 13488 127
s 16833
* 16792 16834
= 16723 16835
imp 16836 89
all 16837
imp 16838 89
subst 1565 1 142 1937 2158
* 891 720
s 16841
* 16842 1
= 16843 5
imp 16844 89
all 16845
imp 16846 89
* 16753 14532
= 1 16786
* 14820 1
* 1 14820
= 16850 16851
spec 66 14532 1937
spec 16852 16753 16853
refl 16754
law 16855
subst 16849 16754 16848 16854 16856
* 7591 1
= 16858 16709
imp 16859 89
all 16860
imp 16861 89
= 16843 16834
imp 16863 89
all 16864
imp 16865 89
* 16834 5
= 16843 16867
imp 16868 89
all 16869
imp 16870 89
imp 16866 16871
* 2198 1480
s 16873
* 16874 1
= 16875 17
imp 16876 89
all 16877
imp 16878 89
= 16875 69
imp 16880 89
all 16881
imp 16882 89
imp 16879 16883
all 16884
spec 279 7562 1937
spec 16885 16753 16886
spec 16872 14532 16887
* 7562 17
= 16889 16753
spec 16860 17 1937
mp 16890 16891 1937
intro 16892
mp 16862 16888 16893
subst 16847 16848 16754 16857 16894
subst 16839 142 1 16840 16895
mp 16790 1937 16896
intro 16897
mp 16785 16832 16898
intro 16899
dne 16900
subst 16752 16754 16758 16784 16901
intro 16902
gen 16903
mp 16744 16747 16904
intro 16905
mp 16734 1937 16906
intro 16907
gen 16908
mp 16647 1937 16909
intro 16910
dne 16911
mp 16718 1937 16912
intro 16913
gen 16914
mp 16650 16707 16915
intro 16916
dne 16917
mp 16643 1937 16918
intro 16919
gen 16920
mp 16575 16632 16921
intro 16922
dne 16923
intro 16924
intro 16925
gen 16926
mp 16590 16628 16927
mp 16578 16582 16928
intro 16929
intro 16930
gen 16931
gen 16932
mp 473 16571 16933
intro 16934
* 17 3774
+ 16936 5
* 127 16937
s 16938
= 16939 1
* 17 17
* 5 16941
* 1 16942
+ 3988 6250
+ 16943 16944
+ 51 16945
s 378
* 16947 3774
= 1 16948
= 16948 1
+ 51 6250
+ 51 3988
* 16951 16952
+ 51 1400
* 16954 3809
= 16955 1
+ 16943 6250
+ 16952 16957
* 5 15684
+ 16959 1400
+ 3809 16960
= 16961 1
+ 3988 16957
+ 51 16963
+ 3808 16960
+ 51 16965
= 16966 246
+ 16959 1
+ 3808 16968
+ 3808 1
+ 16959 16970
= 16969 16971
+ 1395 8
+ 5 3813
= 16973 16974
all 16975
spec 34 3988 1937
spec 16976 16943 16977
spec 16972 6250 16978
refl 16964
law 16980
subst 16967 16963 16945 16979 16981
+ 3809 1
+ 51 16970
= 16983 16984
+ 3035 1
= 16986 16481
all 16987
spec 23 51 1937
spec 16988 3988 16989
spec 16985 16957 16990
subst 16962 16964 16946 16982 16991
* 51 16952
* 6250 16952
+ 16993 16994
* 51 3809
* 1400 3809
+ 16996 16997
= 16998 1
+ 16952 16994
+ 3809 16997
= 17001 16983
= 16997 1
+ 6250 16943
+ 1400 1
+ 1 1400
= 17005 17006
spec 15 6250 1937
spec 17007 16943 17008
* 6250 3988
+ 15978 17010
* 1400 51
* 1400 3808
+ 17012 17013
= 17014 1
+ 6250 17010
+ 1400 17013
= 17017 17005
= 17013 1
* 1 16941
* 5 17020
* 5 15683
* 17 17022
= 17023 1
* 64 16941
spec 15987 16941 15988
* 59 16941
* 69 15683
* 1 15683
= 17028 17029
= 70 3988
spec 66 5 1937
spec 17031 1 17032
refl 17027
law 17034
subst 17030 59 64 17033 17035
= 1 17028
spec 6258 1 6259
spec 84 16941 17038
subst 17037 17027 17021 17039 17035
subst 17024 17027 17025 17036 17040
subst 17024 17025 16943 17026 17041
* 17 3988
* 5 17043
* 127 3808
* 17 17045
= 17046 70
= 17045 1
* 3988 17
spec 8365 17 8366
* 70 17
* 163 127
= 17052 993
refl 17051
law 17054
subst 17053 70 3988 7871 17055
= 1 17052
spec 6257 17 8374
subst 17057 17051 17043 17058 17055
subst 17048 17051 17049 17056 17059
subst 17048 17049 17020 17050 17060
refl 17044
law 17062
subst 17047 17043 17020 17061 17063
spec 6254 3988 6260
subst 17019 17044 17021 17064 17065
subst 17019 17021 16943 17042 17066
refl 17016
law 17068
subst 17018 17010 16943 17067 17069
+ 1 17013
= 17014 17071
spec 53 6250 1937
refl 17011
law 17074
subst 17072 15978 6250 17073 17075
subst 17015 17016 17004 17070 17076
* 1400 246
+ 17012 6252
= 17078 17079
* 1984 8
+ 8246 8383
= 17081 17082
all 17083
spec 74 6250 1937
spec 17084 51 17085
spec 17080 3988 17086
subst 17003 17011 17004 17077 17087
subst 17003 17004 16957 17009 17088
refl 17000
law 17090
subst 17002 16994 16957 17089 17091
+ 1 16997
= 16998 17093
= 16996 1
* 51 3988
+ 12178 17096
* 51 3808
+ 12178 17098
= 17099 1
+ 51 17096
+ 51 17098
= 17102 246
spec 56 3988 1937
refl 17101
law 17105
subst 17103 17096 3988 17104 17106
+ 1 17098
= 17099 17108
refl 17097
law 17110
subst 17109 12178 51 12259 17111
subst 17100 17101 16952 17107 17112
* 51 246
+ 12178 55
= 17114 17115
spec 16450 51 16451
spec 17116 3988 17117
subst 17095 17097 16952 17113 17118
refl 16995
law 17120
subst 17094 16993 16952 17119 17121
subst 16999 17000 16958 17092 17122
* 16954 1
+ 55 6252
= 17124 17125
spec 3983 6250 3984
spec 17126 16952 17127
subst 16956 16995 16958 17123 17128
subst 16956 16958 16946 16992 17129
* 16951 432
* 16954 3774
= 17132 17124
= 3774 1
+ 3988 51
+ 1 3808
= 16970 17136
spec 15 3988 1937
spec 17137 51 17138
s 3988
= 1 3812
= 3812 1
+ 3988 0
s 17143
= 3833 208
add0 3988
law 17146
refl 17144
law 17148
subst 17145 17143 3988 17147 17149
addS 3988 0
law 17151
subst 17142 17144 17140 17150 17152
refl 17135
law 17154
subst 17141 17135 17140 17153 17155
= 3774 208
refl 432
law 17158
subst 17157 70 3988 7871 17159
subst 17134 17140 17135 17156 17160
subst 17134 17135 16952 17139 17161
refl 17131
law 17163
subst 17133 432 16952 17162 17164
* 1 3774
= 16948 17166
= 16947 1
+ 6250 51
spec 17007 51 17008
s 6250
+ 1400 51
= 1 17172
= 17172 1
+ 6250 0
s 17175
+ 1400 0
s 17177
= 17178 208
add0 6250
law 17180
refl 17176
law 17182
subst 17179 17175 6250 17181 17183
addS 6250 0
law 17185
subst 17174 17176 17171 17184 17186
refl 17169
law 17188
subst 17173 17169 17171 17187 17189
= 16947 208
refl 437
law 17192
subst 17191 69 6250 6267 17193
subst 17168 17171 17169 17190 17194
subst 17168 17169 16951 17170 17195
refl 438
law 17197
subst 17167 437 16951 17196 17198
subst 16950 17131 16953 17165 17199
subst 16950 16953 16946 17130 17200
subst 16949 438 16946 17201 17198
+ 16945 51
+ 3808 1400
+ 16959 17204
+ 17205 51
= 17206 1
+ 51 16944
+ 16943 17208
+ 16959 246
+ 51 16968
= 17210 17211
* 17 15705
+ 17213 8
+ 17213 1
+ 5 17215
= 17214 17216
all 17217
spec 34 16943 1937
spec 17218 51 17219
spec 17212 16944 17220
+ 16944 51
+ 16943 17222
+ 17204 51
+ 16959 17224
= 17225 16968
= 17224 1
+ 3988 16951
+ 3808 246
= 17229 16984
spec 16976 51 16977
spec 17230 6250 17231
+ 3988 17169
+ 3808 17172
= 17234 16970
refl 17233
law 17236
subst 17235 17169 16951 17170 17237
+ 17204 1
+ 3808 17005
= 17239 17240
+ 1395 5
+ 17242 1
= 17243 16973
all 17244
spec 23 3988 1937
spec 17245 6250 17246
spec 17241 51 17247
subst 17227 17233 17228 17238 17248
subst 17227 17228 17208 17232 17249
refl 17223
law 17251
subst 17226 17222 17208 17250 17252
+ 17205 1
+ 16959 17239
= 17254 17255
+ 17213 5
+ 17257 1
= 17258 17214
all 17259
spec 23 16943 1937
spec 17260 16944 17261
spec 17256 51 17262
subst 17207 17223 17209 17253 17263
subst 17207 17209 16946 17221 17264
s 16945
= 1 17206
+ 16945 0
s 17268
+ 17205 0
s 17270
= 17271 208
add0 16945
law 17273
refl 17269
law 17275
subst 17272 17268 16945 17274 17276
addS 16945 0
law 17278
subst 17207 17269 17266 17277 17279
refl 17203
law 17281
subst 17267 17203 17266 17280 17282
= 16939 208
= 16938 1
* 1 6250
+ 17286 5
+ 1 17287
* 17 17288
* 5 1400
+ 17290 17
+ 5 17291
* 127 17292
= 17293 1
* 17 17287
+ 70 17295
* 127 17291
+ 163 17297
= 17298 1
+ 3988 17295
+ 3808 17297
= 17301 16970
= 17297 1
* 17 17286
+ 17304 69
* 127 17290
+ 17306 378
= 17307 1
+ 16943 69
+ 16959 378
= 17310 16968
refl 17309
law 17312
subst 17311 69 6250 6267 17313
+ 1 378
= 17307 17315
= 17306 1
* 17 6250
* 1 17318
* 5 16348
= 17320 59
= 16348 1
* 6250 17
spec 6254 17 6260
* 69 17
= 16354 993
refl 17325
law 17327
subst 17326 69 6250 6267 17328
= 1 16354
spec 6273 17 6276
subst 17330 17325 17318 17331 17328
subst 17322 17325 17323 17329 17332
subst 17322 17323 16942 17324 17333
refl 17319
law 17335
subst 17321 17318 16942 17334 17336
* 3988 6250
spec 8365 6250 8366
* 70 6250
* 163 1400
= 17341 8329
refl 17340
law 17343
subst 17342 70 3988 7871 17344
= 1 17341
spec 6257 6250 8374
subst 17346 17340 17304 17347 17344
subst 17317 17340 17338 17345 17348
subst 17317 17338 17319 17339 17349
subst 17317 17319 16943 17337 17350
refl 17305
law 17352
subst 17316 17304 16943 17351 17353
subst 17308 17309 16957 17314 17354
+ 17290 1
* 127 17356
+ 17306 268
= 17357 17358
spec 15893 17286 15894
spec 17359 5 17360
subst 17303 17305 16957 17355 17361
refl 17300
law 17363
subst 17302 17295 16957 17362 17364
+ 1 17297
= 17298 17366
refl 17296
law 17368
subst 17367 70 3988 7871 17369
subst 17299 17300 16963 17365 17370
spec 15893 1 15894
spec 15107 17287 17372
subst 17294 17296 16963 17371 17373
subst 17294 16963 16945 16979 17374
= 16938 268
= 16937 1
+ 17287 1
+ 17291 5
= 17379 1
+ 17286 13
+ 17290 8
+ 5 17356
= 17382 17383
* 17 1984
+ 17385 8
+ 17385 1
+ 5 17387
= 17386 17388
all 17389
spec 34 17286 1937
spec 17390 1 17391
spec 17384 5 17392
+ 17286 8
+ 17290 18
= 17395 17356
refl 17394
law 17397
subst 17396 8 13 11091 17398
+ 17291 1
+ 17290 25
= 17400 17401
+ 17385 5
+ 17403 1
= 17404 17386
all 17405
spec 23 17286 1937
spec 17406 5 17407
spec 17402 1 17408
subst 17380 17394 17381 17399 17409
subst 17380 17381 17288 17393 17410
= 16937 13
= 16936 1
* 5 16952
* 17 3809
= 17415 1
+ 5 17286
spec 3039 17286 3040
* 5 3988
+ 15092 17419
* 17 3808
+ 7781 17421
= 17422 1
+ 5 17419
+ 17 17421
= 17425 25
= 17421 1
* 64 17
spec 15987 17 15988
* 59 17
* 69 127
= 17431 993
refl 17430
law 17433
subst 17432 59 64 17033 17434
= 1 17431
spec 84 17 17038
subst 17436 17430 17419 17437 17434
subst 17427 17430 17428 17435 17438
subst 17427 17428 17286 17429 17439
refl 17424
law 17441
subst 17426 17419 17286 17440 17442
+ 1 17421
= 17422 17444
refl 17420
law 17446
subst 17445 15092 5 4667 17447
subst 17423 17424 17417 17443 17448
spec 15123 3988 15124
subst 17416 17420 17417 17449 17450
subst 17416 17417 17287 17418 17451
= 16936 70
refl 433
law 17454
subst 17453 432 16952 17162 17455
subst 17413 17414 17287 17452 17456
refl 434
law 17458
subst 17412 433 17287 17457 17459
subst 17377 17378 17288 17411 17460
refl 435
law 17462
subst 17376 434 17288 17461 17463
subst 17285 17289 16945 17375 17464
refl 436
law 17466
subst 17284 435 16945 17465 17467
subst 16940 17266 17203 17283 17468
subst 16940 17203 16946 17265 17469
subst 16940 16946 438 17202 17470
gen 17471
gen 17472
gen 17473
mp 442 16935 17474
intro 17475
* 6912 5
* 7562 1
s 17478
= 17477 17479
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
= 58 394
imp 17487 89
all 17488
spec 13210 208 1937
spec 250 1 1937
mp 250 17490 17491
= 128 142
imp 17493 89
all 17494
imp 17495 89
spec 8580 127 8589
+ 208 5
= 17498 17
spec 451 5 1937
+ 6 17
= 17501 1
+ 51 13
+ 183 5
= 1 17504
= 17504 1
+ 2458 5
= 17507 1
+ 51 18
= 17509 246
refl 16481
law 17511
subst 17510 8 13 11091 17512
+ 2458 1
+ 51 25
= 17514 17515
spec 16988 5 16989
spec 17516 1 17517
subst 17508 16481 17503 17513 17518
= 17504 13
refl 7
law 17521
subst 17520 6 3035 3066 17522
subst 17506 16986 17503 17519 17523
subst 17505 7 17503 17524 17522
+ 246 5
spec 16988 1 16989
spec 16987 5 17527
= 17501 42
= 6 1
spec 15 1 1937
spec 14 51 17531
= 1 3038
= 3038 1
s 12268
= 3045 208
add0 1
law 17537
refl 17535
law 17539
subst 17536 12268 1 17538 17540
addS 1 0
law 17542
subst 17534 17535 208 17541 17543
refl 3818
law 17545
subst 17533 3818 208 17544 17546
subst 17530 3818 246 17532 17547
refl 17498
law 17549
subst 17529 208 246 17548 17550
subst 17502 17526 17503 17528 17551
subst 17502 17503 7 17525 17552
subst 17502 7 17 1937 17553
mp 17499 17500 17554
intro 17555
mp 453 17497 17556
mp 17496 17557 1937
mp 1222 17492 17558
* 13347 5
s 16858
= 17560 17561
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
* 6912 1
* 6911 6911
* 6911 17570
s 17571
= 17569 17572
imp 17573 89
all 17574
= 246 6911
imp 17576 89
all 17577
imp 17578 89
spec 376 410 1937
= 246 598
imp 17581 89
all 17582
imp 17583 89
imp 259 17584
imp 9435 17585
spec 266 183 1937
spec 17586 394 17587
mp 9431 17588 14655
mp 3268 17589 1937
mp 17579 17580 17590
* 593 720
s 17592
* 17593 5
s 16843
= 17594 17595
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
* 591 13346
* 3736 17603
+ 17604 5
* 13347 17605
= 17606 17561
imp 17607 89
all 17608
imp 17609 89
* 313 6911
* 1615 17611
+ 17612 1
spec 17600 17613 1937
* 6912 17613
* 7562 17612
s 17616
= 17615 17617
spec 17608 17612 1937
= 17606 1
* 6912 17612
+ 17621 17569
* 13347 17604
+ 17623 17560
= 17624 1
+ 17621 17572
* 13346 13346
* 13346 17627
s 17628
+ 17623 17629
= 17630 1
* 543 17612
s 17632
+ 17621 17633
* 7475 17604
s 17635
+ 17623 17636
= 17637 1
+ 6912 543
* 17639 17612
s 17640
+ 13347 7475
* 17642 17604
s 17643
* 1 17604
s 17645
= 17644 17646
= 1 7591
= 7591 1
+ 313 183
* 17650 542
s 17651
+ 591 313
* 17653 549
s 17654
= 17655 1
+ 6911 543
s 17657
= 1 17642
+ 13347 1
+ 13346 1
s 17661
= 17660 17662
spec 11 6911 1937
spec 17663 543 17664
refl 17639
law 17666
subst 17659 17639 17658 17665 17667
= 17655 208
* 17653 1
+ 601 318
= 17670 17671
+ 593 5
* 17673 1
+ 13925 59
= 17674 17675
all 17676
spec 80 313 1937
spec 17677 183 17678
spec 17672 542 17679
refl 17652
law 17681
subst 17669 17651 17657 17680 17682
subst 17656 17658 17639 17668 17683
s 4753
= 7591 17685
+ 313 17
s 17687
= 1 17653
addS 313 17
law 17690
refl 17650
law 17692
subst 17689 17650 17688 17691 17693
= 593 208
+ 591 127
= 1 17696
refl 17687
law 17698
subst 17697 17687 142 1937 17699
refl 591
law 17701
subst 17695 142 17687 17700 17702
subst 15257 17688 17650 17694 17703
refl 7562
law 17705
subst 17686 591 17650 17704 17706
subst 17649 17652 17639 17684 17707
subst 17648 7562 17639 17708 17706
refl 17641
law 17710
subst 17647 17639 7562 17709 17711
+ 17621 17632
s 17713
+ 17623 17635
s 17715
= 17716 208
= 1 17643
* 17642 1
* 13347 1
* 7475 1
+ 17720 17721
= 17719 17722
+ 17593 5
* 17724 1
* 17593 1
+ 17726 59
= 17725 17727
all 17728
spec 80 6912 1937
spec 17729 543 17730
spec 17723 17612 17731
refl 17640
law 17733
subst 17718 17640 17713 17732 17734
refl 17714
law 17736
subst 17717 17713 17640 17735 17737
addS 17621 17632
law 17739
subst 17638 17714 17641 17738 17740
subst 17638 17641 17617 17712 17741
+ 17623 208
= 17630 17743
= 1 17635
= 17635 1
* 183 1615
* 542 17611
* 17747 17748
* 549 17603
* 1 17750
= 17751 17628
* 313 3736
= 1 17753
= 17753 1
* 313 9501
* 313 17
* 591 17757
= 17758 601
refl 17756
law 17760
subst 17759 9501 542 1937 17761
+ 17290 3808
+ 6250 17763
+ 5 17764
= 1 17758
= 17758 1
+ 5 6250
* 2460 17768
* 3959 15686
= 17770 1
+ 17768 17763
+ 15686 1
+ 17 17005
= 17773 17774
spec 15000 6250 15001
spec 17775 17763 17776
* 51 17768
* 127 17768
+ 17778 17779
* 51 15686
* 142 15686
+ 17781 17782
= 17783 1
+ 17768 17779
+ 15686 17782
= 17786 17773
= 17782 1
+ 3808 17290
spec 3815 17290 3816
* 127 6250
+ 163 17791
* 142 1400
+ 161 17793
= 17794 1
+ 3808 17791
+ 1395 17793
= 17797 3813
= 17793 1
* 5 378
* 17 1254
= 17801 70
refl 17800
law 17803
subst 17802 378 1400 8338 17804
* 3808 17
spec 8255 17 8256
* 163 17
* 161 127
= 17809 993
refl 17808
law 17811
subst 17810 163 3808 3822 17812
= 1 17809
spec 8265 17 8266
subst 17814 17808 17791 17815 17812
subst 17799 17808 17806 17813 17816
subst 17799 17806 17800 17807 17817
subst 17799 17800 17290 17805 17818
refl 17796
law 17820
subst 17798 17791 17290 17819 17821
+ 1 17793
= 17794 17823
refl 17792
law 17825
subst 17824 163 3808 3822 17826
subst 17795 17796 17789 17822 17827
* 142 25
+ 161 1160
= 17829 17830
* 394 8
+ 1125 1127
= 17832 17833
all 17834
spec 74 127 1937
spec 17835 5 17836
spec 17831 6250 17837
subst 17788 17792 17789 17828 17838
subst 17788 17789 17763 17790 17839
refl 17785
law 17841
subst 17787 17779 17763 17840 17842
+ 1 17782
= 17783 17844
= 17781 1
* 51 6250
+ 790 17847
+ 3004 16426
= 17849 1
+ 5 17847
+ 17 16426
= 17852 25
spec 56 6250 1937
refl 17851
law 17855
subst 17853 17847 6250 17854 17856
+ 1 16426
= 17849 17858
refl 17848
law 17860
subst 17859 790 5 3059 17861
subst 17850 17851 17768 17857 17862
spec 16446 6250 16452
subst 17846 17848 17768 17863 17864
refl 17780
law 17866
subst 17845 17778 17768 17865 17867
subst 17784 17785 17772 17843 17868
spec 3979 17768 3985
subst 17771 17780 17772 17869 17870
subst 17771 17772 17765 17777 17871
* 2460 9501
* 3959 17757
= 17874 3977
= 17757 1
* 2458 5
* 2460 17
= 17878 1
+ 790 69
+ 3004 378
= 17881 1
+ 5 69
+ 17 378
= 17884 25
refl 17883
law 17886
subst 17885 69 6250 6267 17887
= 17881 17315
refl 17880
law 17890
subst 17889 790 5 3059 17891
subst 17882 17883 17768 17888 17892
= 16526 16529
spec 3983 17 3984
spec 17894 5 17895
subst 17879 17880 17768 17893 17896
= 17757 3988
refl 9501
law 17899
subst 17898 183 2458 2530 17900
subst 17876 17877 17768 17897 17901
refl 17873
law 17903
subst 17875 9501 17768 17902 17904
* 1 17757
= 17758 17906
subst 17907 313 2460 4012 17761
subst 17767 17873 17769 17905 17908
subst 17767 17769 17765 17872 17909
subst 17766 17756 17765 17910 17761
* 2458 3955
+ 17 1395
* 2460 17913
= 17914 1
+ 6250 17290
+ 3955 17916
+ 1400 17385
+ 17913 17918
= 17919 1
+ 3808 17916
+ 5 17921
+ 1395 17918
+ 17 17923
= 17924 25
= 17923 1
+ 6250 17789
+ 1395 17385
+ 1400 17928
= 17929 17005
refl 17927
law 17931
subst 17930 17789 17763 17790 17932
+ 1395 17005
+ 1400 3813
= 17934 17935
+ 1530 8
+ 1530 1
+ 5 17938
= 17937 17939
all 17940
spec 34 3808 1937
spec 17941 6250 17942
spec 17936 17290 17943
subst 17926 17927 17764 17933 17944
refl 17922
law 17946
subst 17925 17921 17764 17945 17947
+ 17913 1
+ 17 3813
= 17949 17950
spec 15000 3808 15001
spec 17951 17916 17952
subst 17920 17922 17765 17948 17953
* 51 3955
* 17 3955
+ 17955 17956
* 51 17913
* 127 17913
+ 17958 17959
= 17960 1
+ 3955 17956
+ 17913 17959
= 17963 17949
= 17959 1
+ 69 17421
* 127 1395
+ 378 17967
= 17968 1
+ 6250 17421
+ 1400 17967
= 17971 17005
= 17967 1
* 6250 127
spec 6254 127 6260
* 378 142
= 17976 2258
refl 17431
law 17978
subst 17977 69 6250 6267 17979
= 1 17976
spec 6273 127 6276
subst 17981 17431 17421 17982 17979
subst 17973 17431 17974 17980 17983
subst 17973 17974 17290 17975 17984
refl 17970
law 17986
subst 17972 17421 17290 17985 17987
+ 1 17967
= 17968 17989
refl 17966
law 17991
subst 17990 69 6250 6267 17992
subst 17969 17970 17916 17988 17993
* 127 25
+ 378 268
= 17995 17996
spec 15893 5 15894
spec 17997 3808 17998
subst 17965 17966 17916 17994 17999
refl 17962
law 18001
subst 17964 17956 17916 18000 18002
+ 1 17959
= 17960 18004
= 17958 1
+ 790 17098
* 51 1395
+ 3004 18008
= 18009 1
+ 5 17098
+ 17 18008
= 18012 25
spec 56 3808 1937
refl 18011
law 18015
subst 18013 17098 3808 18014 18016
+ 1 18008
= 18009 18018
refl 18007
law 18020
subst 18019 790 5 3059 18021
subst 18010 18011 3955 18017 18022
spec 16446 3808 16452
subst 18006 18007 3955 18023 18024
refl 17957
law 18026
subst 18005 17955 3955 18025 18027
subst 17961 17962 17917 18003 18028
spec 17894 3955 17895
subst 17915 17957 17917 18029 18030
subst 17915 17917 17765 17954 18031
* 2458 1615
* 2460 3736
= 18034 16526
refl 18033
law 18036
subst 18035 1615 3955 4016 18037
* 1 3736
= 17753 18039
refl 17747
law 18041
subst 18040 183 2458 2530 18042
subst 17755 18033 17912 18038 18043
subst 17755 17912 17765 18032 18044
subst 17755 17765 17756 17911 18045
subst 17755 17756 6911 17762 18046
subst 17754 17747 6911 18047 18042
* 13346 1
= 18049 17628
= 1 17750
= 17750 1
* 542 313
* 18053 6911
* 549 591
* 18055 13346
* 1 13346
= 18056 18057
spec 10279 313 10280
refl 18054
law 18060
subst 18058 18053 6911 18059 18061
= 1 18056
* 18055 1
* 549 601
= 18064 18065
spec 10305 313 10306
spec 18066 6911 18067
subst 18063 18054 17748 18068 18061
subst 18052 18054 17570 18062 18069
refl 17748
law 18071
subst 18051 17748 17570 18070 18072
refl 17571
law 18074
subst 18050 17570 17748 18073 18075
subst 17752 6911 17747 18048 18076
* 3736 1
* 7475 18078
* 17753 8698
= 18079 18080
* 7521 59
* 598 6285
= 18082 18083
all 18084
* 11728 59
* 966 70
= 18086 18087
all 18088
all 18089
spec 384 183 1937
spec 18090 542 18091
spec 18085 1615 18092
spec 18081 17611 18093
subst 17746 17749 17571 18077 18094
refl 17632
law 18096
subst 17745 17632 17571 18095 18097
refl 17626
law 18099
subst 17744 17571 17632 18098 18100
subst 17631 17634 17617 17742 18101
+ 17623 1
= 17624 18103
refl 17622
law 18105
subst 18104 17569 17572 1937 18106
subst 17625 17626 17617 18102 18107
+ 17604 1
* 13347 18109
+ 17623 17720
= 18110 18111
* 17593 8
+ 17594 17726
= 18113 18114
all 18115
spec 74 6912 1937
spec 18116 17612 18117
spec 18112 1 18118
subst 17620 17622 17617 18108 18119
mp 17618 17619 18120
intro 18121
mp 17610 17614 18122
intro 18123
mp 17602 1937 18124
intro 18125
gen 18126
mp 17575 17591 18127
intro 18128
dne 18129
mp 17568 1937 18130
intro 18131
gen 18132
mp 17489 17559 18133
intro 18134
dne 18135
mp 17486 1937 18136
intro 18137
gen 18138
mp 408 1937 18139
intro 18140
dne 18141
intro 18142
intro 18143
intro 18144
intro 18145
gen 18146
gen 18147
gen 18148
gen 18149
mp 431 17476 18150
intro 18151
* 1254 69
= 18153 1
* 127 83
* 127 69
* 142 18156
= 18157 1
* 127 15986
* 161 163
= 1 18160
spec 8265 70 8266
refl 380
law 18163
subst 18161 380 18159 18162 18164
= 18157 1160
= 18156 1
* 17 163
= 1 18168
= 18168 1
= 18168 70
refl 15986
law 18172
subst 18171 70 3988 7871 18173
subst 18170 17419 17286 17440 18174
subst 18169 15986 17286 18175 18173
* 17 64
= 17791 1
* 1 69
= 17800 59
refl 18179
law 18181
subst 18180 69 6250 6267 18182
* 3988 5
spec 8365 5 8366
* 70 5
= 17808 3988
refl 18186
law 18188
subst 18187 70 3988 7871 18189
= 1 17808
spec 6257 5 8374
subst 18191 18186 18177 18192 18189
subst 18178 18186 18184 18190 18193
subst 18178 18184 18179 18185 18194
subst 18178 18179 17286 18183 18195
= 18156 268
refl 83
law 18198
subst 18197 59 64 17033 18199
subst 18167 18177 17286 18196 18200
subst 18167 17286 15986 18176 18201
refl 18155
law 18203
subst 18166 83 15986 18202 18204
subst 18158 18159 380 18165 18205
spec 16362 59 16363
subst 18154 18155 380 18206 18207
gen 18208
gen 18209
gen 18210
gen 18211
mp 385 18152 18212
intro 18213
* 17 16941
s 18215
= 9504 18216
imp 18217 89
all 18218
imp 18219 89
s 59
* 6 18221
= 18222 371
spec 18218 18221 1937
s 64
* 208 18225
* 1 1
* 1 18227
s 18228
= 18226 18229
* 6 5
s 18231
* 7152 18232
= 18233 1
+ 18227 18228
+ 18227 18235
+ 18227 18236
+ 1 18237
+ 1 18238
+ 1 18239
+ 51 18240
+ 51 18241
* 208 208
* 208 18243
s 18244
* 6 6
* 6 18246
s 18247
= 1 18248
= 18248 1
+ 18241 51
+ 369 370
+ 369 18252
+ 369 18253
+ 5 18254
+ 5 18255
+ 5 18256
+ 51 18257
+ 18258 51
= 18259 1
+ 18240 51
+ 51 18261
+ 18257 51
+ 51 18263
= 18264 246
= 18263 1
+ 51 18239
+ 1 18267
spec 16482 18239 16484
+ 18239 51
+ 1 18270
+ 18256 51
+ 5 18272
= 18273 8
= 18272 1
+ 51 18238
+ 1 18276
spec 16482 18238 16484
+ 18238 51
+ 1 18279
+ 18255 51
+ 5 18281
= 18282 8
= 18281 1
+ 51 18237
+ 1 18285
spec 16482 18237 16484
+ 18237 51
+ 1 18288
+ 18254 51
+ 5 18290
= 18291 8
= 18290 1
+ 51 18236
+ 18227 18294
+ 369 246
+ 369 1
+ 51 18297
= 18296 18298
+ 16941 8
+ 16941 1
+ 5 18301
= 18300 18302
all 18303
spec 34 18227 1937
spec 18304 51 18305
spec 18299 18236 18306
+ 18236 51
+ 18227 18308
+ 18253 51
+ 369 18310
= 18311 18297
= 18310 1
+ 51 18235
+ 18227 18314
spec 18299 18235 18306
+ 18235 51
+ 18227 18317
+ 18252 51
+ 369 18319
= 18320 18297
= 18319 1
+ 51 18228
+ 18227 18323
spec 18299 18228 18306
+ 18228 51
+ 18227 18326
+ 370 51
+ 369 18328
= 18329 18297
+ 370 1
+ 1 370
= 18331 18332
spec 15 18228 1937
spec 18333 51 18334
refl 18327
law 18336
subst 18330 18326 18323 18335 18337
+ 18252 1
+ 369 18331
= 18339 18340
+ 16941 5
+ 18342 1
= 18343 18300
all 18344
spec 23 18227 1937
spec 18345 18228 18346
spec 18341 51 18347
subst 18322 18327 18324 18338 18348
subst 18322 18324 18314 18325 18349
refl 18318
law 18351
subst 18321 18317 18314 18350 18352
+ 18253 1
+ 369 18339
= 18354 18355
spec 18345 18235 18346
spec 18356 51 18357
subst 18313 18318 18315 18353 18358
subst 18313 18315 18294 18316 18359
refl 18309
law 18361
subst 18312 18308 18294 18360 18362
+ 18254 1
+ 369 18354
= 18364 18365
spec 18345 18236 18346
spec 18366 51 18367
subst 18293 18309 18295 18363 18368
subst 18293 18295 18285 18307 18369
refl 18289
law 18371
subst 18292 18288 18285 18370 18372
+ 18255 1
+ 5 18364
= 18374 18375
spec 22 18237 15042
spec 18376 51 18377
subst 18284 18289 18286 18373 18378
subst 18284 18286 18276 18287 18379
refl 18280
law 18381
subst 18283 18279 18276 18380 18382
+ 18256 1
+ 5 18374
= 18384 18385
spec 22 18238 15042
spec 18386 51 18387
subst 18275 18280 18277 18383 18388
subst 18275 18277 18267 18278 18389
refl 18271
law 18391
subst 18274 18270 18267 18390 18392
+ 18257 1
+ 5 18384
= 18394 18395
spec 22 18239 15042
spec 18396 51 18397
subst 18266 18271 18268 18393 18398
subst 18266 18268 18241 18269 18399
refl 18262
law 18401
subst 18265 18261 18241 18400 18402
+ 18258 1
+ 51 18394
= 18404 18405
spec 16988 18240 16989
spec 18406 51 18407
subst 18260 18262 18242 18403 18408
s 18241
= 1 18259
+ 18241 0
s 18412
+ 18258 0
s 18414
= 18415 208
add0 18241
law 18417
refl 18413
law 18419
subst 18416 18412 18241 18418 18420
addS 18241 0
law 18422
subst 18260 18413 18410 18421 18423
refl 18251
law 18425
subst 18411 18251 18410 18424 18426
= 18248 208
= 18247 1
+ 1 18227
+ 1 18430
+ 51 18431
* 246 18432
+ 5 369
+ 5 18434
+ 51 18435
* 3035 18436
= 18437 1
+ 1 18236
+ 18432 18439
+ 5 18253
+ 18436 18441
= 18442 1
+ 18431 18439
+ 51 18444
+ 18435 18441
+ 51 18446
= 18447 246
= 18446 1
+ 18430 18439
+ 1 18450
+ 18434 18441
+ 5 18452
= 18453 8
= 18452 1
+ 18227 18439
+ 1 18456
+ 369 18441
+ 5 18458
= 18459 8
+ 369 8
+ 5 18297
= 18461 18462
spec 18304 1 18305
spec 18463 18236 18464
refl 18457
law 18466
subst 18460 18456 18238 18465 18467
+ 18434 1
= 18469 18462
spec 22 18227 15042
spec 18470 18439 18471
subst 18455 18457 18239 18468 18472
refl 18451
law 18474
subst 18454 18450 18239 18473 18475
+ 18435 1
+ 5 18469
= 18477 18478
spec 22 18430 15042
spec 18479 18439 18480
subst 18449 18451 18240 18476 18481
refl 18445
law 18483
subst 18448 18444 18240 18482 18484
+ 18436 1
+ 51 18477
= 18486 18487
spec 16988 18431 16989
spec 18488 18439 18489
subst 18443 18445 18241 18485 18490
* 51 18432
* 1 18432
+ 18492 18493
* 51 18436
* 5 18436
+ 18495 18496
= 18497 1
+ 18432 18493
+ 18436 18496
= 18500 18486
= 18496 1
* 1 18431
+ 52 18503
* 5 18435
+ 15092 18505
= 18506 1
+ 1 18503
+ 5 18505
= 18509 8
= 18505 1
* 1 18430
+ 18227 18512
* 5 18434
+ 369 18514
= 18515 18297
* 5 8
+ 369 59
= 18517 18518
spec 73 1 15144
spec 18519 18227 18520
refl 18513
law 18522
subst 18516 18512 18235 18521 18523
spec 18519 18430 18520
subst 18511 18513 18236 18524 18525
refl 18508
law 18527
subst 18510 18503 18236 18526 18528
+ 1 18505
= 18506 18530
refl 18504
law 18532
subst 18531 52 1 15152 18533
subst 18507 18508 18439 18529 18534
spec 15159 18431 15160
subst 18502 18504 18439 18535 18536
refl 18499
law 18538
subst 18501 18493 18439 18537 18539
+ 1 18496
= 18497 18541
= 18495 1
* 51 18431
+ 12178 18544
* 51 18435
+ 12178 18546
= 18547 1
+ 51 18544
+ 51 18546
= 18550 246
= 18546 1
* 51 18430
+ 55 18553
* 51 18434
+ 790 18555
= 18556 1
+ 1 18553
+ 5 18555
= 18559 8
= 18555 1
* 51 18227
+ 55 18562
* 51 369
+ 790 18564
= 18565 1
+ 1 18562
+ 5 18564
= 18568 8
spec 56 18227 1937
refl 18567
law 18571
subst 18569 18562 18227 18570 18572
+ 1 18564
= 18565 18574
refl 18563
law 18576
subst 18575 55 1 1983 18577
subst 18566 18567 18430 18573 18578
spec 16450 1 16451
spec 16449 18227 18580
subst 18561 18563 18430 18579 18581
refl 18558
law 18583
subst 18560 18553 18430 18582 18584
+ 1 18555
= 18556 18586
refl 18554
law 18588
subst 18587 55 1 1983 18589
subst 18557 18558 18431 18585 18590
spec 16449 18430 18580
subst 18552 18554 18431 18591 18592
refl 18549
law 18594
subst 18551 18544 18431 18593 18595
+ 1 18546
= 18547 18597
refl 18545
law 18599
subst 18598 12178 51 12259 18600
subst 18548 18549 18432 18596 18601
spec 17116 18431 17117
subst 18543 18545 18432 18602 18603
refl 18494
law 18605
subst 18542 18492 18432 18604 18606
subst 18498 18499 18440 18540 18607
spec 3983 1 3984
spec 3982 18432 18609
subst 18438 18494 18440 18608 18610
subst 18438 18440 18241 18491 18611
* 246 18243
* 3035 18246
= 18614 3980
= 18246 1
* 246 246
* 3035 3035
= 18618 1
+ 246 18430
spec 16987 18430 17527
* 1 246
+ 17114 18622
* 51 3035
* 5 3035
+ 18624 18625
= 18626 1
+ 246 18622
+ 3035 18625
= 18629 16986
= 18625 1
+ 52 18227
+ 15092 369
+ 1 369
= 18633 18634
refl 18632
law 18636
subst 18635 52 1 15152 18637
spec 15159 1 15160
subst 18631 18632 18430 18638 18639
refl 18628
law 18641
subst 18630 18622 18430 18640 18642
+ 1 18625
= 18626 18644
= 18624 1
+ 12178 790
= 18647 1
+ 51 55
+ 51 790
= 18650 246
refl 18649
law 18652
subst 18651 55 1 1983 18653
+ 1 790
= 18647 18655
refl 17115
law 18657
subst 18656 12178 51 12259 18658
subst 18648 18649 246 18654 18659
spec 17116 1 17117
subst 18646 17115 246 18660 18661
refl 18623
law 18663
subst 18645 17114 246 18662 18664
subst 18627 18628 18620 18643 18665
spec 3982 246 18609
subst 18619 18623 18620 18666 18667
subst 18619 18620 18432 18621 18668
* 246 208
* 3035 6
= 18671 3980
refl 18670
law 18673
subst 18672 208 246 17548 18674
* 1 6
= 18246 18676
refl 18243
law 18678
subst 18677 208 246 17548 18679
subst 18616 18670 18617 18675 18680
subst 18616 18617 18432 18669 18681
refl 18613
law 18683
subst 18615 18243 18432 18682 18684
* 1 18246
= 18247 18686
refl 18244
law 18688
subst 18687 208 246 17548 18689
subst 18429 18613 18433 18685 18690
subst 18429 18433 18241 18612 18691
refl 18245
law 18693
subst 18428 18244 18241 18692 18694
subst 18250 18410 18251 18427 18695
subst 18250 18251 18242 18409 18696
subst 18249 18245 18242 18697 18694
+ 51 246
+ 51 18430
* 18699 18700
+ 51 3035
+ 51 18434
* 18702 18703
= 18704 1
+ 1 18439
+ 51 18706
+ 18700 18707
+ 5 18441
+ 51 18709
+ 18703 18710
= 18711 1
+ 18430 18707
+ 51 18713
+ 18434 18710
+ 51 18715
= 18716 246
= 18715 1
+ 18227 18707
+ 1 18719
+ 369 18710
+ 5 18721
= 18722 8
= 18721 1
+ 18227 18706
+ 51 18725
+ 369 18709
+ 51 18727
= 18728 246
= 18727 1
spec 18463 18439 18464
subst 18730 18457 18239 18468 18731
refl 18726
law 18733
subst 18729 18725 18239 18732 18734
spec 18299 18706 18306
subst 18724 18726 18267 18735 18736
refl 18720
law 18738
subst 18723 18719 18267 18737 18739
spec 18470 18707 18471
subst 18718 18720 18268 18740 18741
subst 18718 18268 18241 18269 18742
refl 18714
law 18744
subst 18717 18713 18241 18743 18745
+ 18703 1
+ 51 18469
= 18747 18748
spec 16988 18430 16989
spec 18749 18707 18750
subst 18712 18714 18242 18746 18751
* 51 18700
* 246 18700
+ 18753 18754
* 51 18703
* 3035 18703
+ 18756 18757
= 18758 1
+ 18700 18754
+ 18703 18757
= 18761 18747
= 18757 1
+ 1 18235
+ 18700 18764
+ 5 18252
+ 18703 18766
= 18767 1
+ 18430 18764
+ 51 18769
+ 18434 18766
+ 51 18771
= 18772 246
= 18771 1
+ 18227 18764
+ 1 18775
+ 369 18766
+ 5 18777
= 18778 8
spec 18463 18235 18464
refl 18776
law 18781
subst 18779 18775 18439 18780 18782
spec 18470 18764 18471
subst 18774 18776 18706 18783 18784
refl 18770
law 18786
subst 18773 18769 18706 18785 18787
spec 18749 18764 18750
subst 18768 18770 18707 18788 18789
* 1 18700
+ 18753 18791
* 5 18703
+ 18756 18793
= 18794 1
+ 18700 18791
+ 18703 18793
= 18797 18747
= 18793 1
+ 52 18512
+ 15092 18514
= 18801 1
+ 1 18512
+ 5 18514
= 18804 8
refl 18803
law 18806
subst 18805 18512 18235 18521 18807
+ 1 18514
= 18801 18809
refl 18800
law 18811
subst 18810 52 1 15152 18812
subst 18802 18803 18764 18808 18813
spec 15159 18430 15160
subst 18799 18800 18764 18814 18815
refl 18796
law 18817
subst 18798 18791 18764 18816 18818
+ 1 18793
= 18794 18820
= 18756 1
+ 12178 18553
+ 12178 18555
= 18824 1
+ 51 18553
+ 51 18555
= 18827 246
refl 18826
law 18829
subst 18828 18553 18430 18582 18830
= 18824 18586
refl 18823
law 18833
subst 18832 12178 51 12259 18834
subst 18825 18826 18700 18831 18835
spec 17116 18430 17117
subst 18822 18823 18700 18836 18837
refl 18792
law 18839
subst 18821 18753 18700 18838 18840
subst 18795 18796 18765 18819 18841
spec 3982 18700 18609
subst 18763 18792 18765 18842 18843
subst 18763 18765 18707 18790 18844
refl 18760
law 18846
subst 18762 18754 18707 18845 18847
+ 1 18757
= 18758 18849
refl 18755
law 18851
subst 18850 18753 18700 18838 18852
subst 18759 18760 18708 18848 18853
* 18702 1
+ 55 3980
= 18855 18856
spec 3983 246 3984
spec 18857 18700 18858
subst 18705 18755 18708 18854 18859
subst 18705 18708 18242 18752 18860
* 208 1
s 18862
* 18699 18863
* 18702 18232
= 18865 18855
= 18232 1
+ 18430 51
+ 18434 51
= 18869 1
+ 51 18227
+ 1 18871
spec 16482 18227 16484
+ 18227 51
+ 1 18874
+ 369 51
+ 5 18876
= 18877 8
= 18297 18634
spec 15 18227 1937
spec 18879 51 18880
refl 18875
law 18882
subst 18878 18874 18871 18881 18883
spec 18470 51 18471
subst 18870 18875 18872 18884 18885
subst 18870 18872 18700 18873 18886
s 18430
= 1 18869
+ 18430 0
s 18890
+ 18434 0
s 18892
= 18893 208
add0 18430
law 18895
refl 18891
law 18897
subst 18894 18890 18430 18896 18898
addS 18430 0
law 18900
subst 18870 18891 18888 18899 18901
refl 18868
law 18903
subst 18889 18868 18888 18902 18904
= 18232 208
= 18231 1
* 246 1
* 3035 5
= 18909 1
+ 55 18227
+ 790 369
= 18912 18634
refl 18911
law 18914
subst 18913 55 1 1983 18915
spec 3982 1 18609
subst 18910 18911 18430 18916 18917
= 18231 64
refl 18862
law 18920
subst 18919 208 246 17548 18921
subst 18907 18908 18430 18918 18922
refl 18863
law 18924
subst 18906 18862 18430 18923 18925
subst 18867 18888 18868 18905 18926
subst 18867 18868 18700 18887 18927
refl 18864
law 18929
subst 18866 18863 18700 18928 18930
* 1 18232
= 18233 18932
s 208
= 7152 1
+ 246 51
+ 3035 51
= 18937 1
+ 51 3818
+ 51 3038
= 18940 246
refl 18939
law 18942
subst 18941 3818 246 17532 18943
spec 16987 51 17527
subst 18938 18939 18699 18944 18945
s 246
= 1 18937
+ 246 0
s 18949
+ 3035 0
s 18951
= 18952 208
add0 246
law 18954
refl 18950
law 18956
subst 18953 18949 246 18955 18957
addS 246 0
law 18959
subst 18938 18950 18947 18958 18960
refl 18936
law 18962
subst 18948 18936 18947 18961 18963
= 7152 208
refl 18934
law 18966
subst 18965 208 246 17548 18967
subst 18935 18947 18936 18964 18968
subst 18935 18936 18699 18946 18969
* 18934 18863
refl 18971
law 18972
subst 18933 18934 18699 18970 18973
subst 18234 18864 18701 18931 18974
subst 18234 18701 18242 18861 18975
subst 18234 18242 18245 18698 18976
subst 18230 208 5 11603 18977
mp 18223 18224 18978
intro 18979
mp 18220 1937 18980
intro 18981
gen 18982
mp 211 11596 18983
intro 18984
dne 18985
intro 18986
gen 18987
mp 377 18214 18988
intro 18989
spec 213 1 1937
mp 207 18991 9767
intro 18992
gen 18993
mp 368 18990 18994
intro 18995
imp 346 89
all 18997
= 13727 17
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
imp 646 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
* 208 5
spec 330 19009 1937
spec 19008 17 19010
imp 654 89
all 19012
imp 19013 89
spec 19012 1 1937
imp 13734 654
* 411 1
+ 19017 5
= 19018 542
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
imp 6621 19023
imp 19024 89
imp 19025 6630
all 19026
= 339 549
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
imp 337 19032
imp 19033 89
= 549 348
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
imp 337 19039
imp 19040 89
imp 19034 19041
all 19042
all 19043
spec 359 127 1937
spec 19044 17 19045
spec 19027 5 19046
spec 19016 1 19047
mp 346 19048 1937
mp 355 19015 19049
intro 19050
mp 19014 1937 19051
intro 19052
gen 19053
mp 18998 19011 19054
intro 19055
dne 19056
gen 19057
gen 19058
gen 19059
mp 366 18996 19060
intro 19061
mp 345 1937 13873
intro 19063
dne 19064
mp 337 1937 19065
mp 343 1937 1937
intro 19067
intro 19068
mp 345 1937 19069
intro 19070
dne 19071
spec 494 1 1937
= 1 13886
subst 19074 339 142 1937 13894
subst 9480 339 348 13895 19075
mp 349 19073 19076
intro 19077
mp 496 1937 19078
intro 19079
gen 19080
mp 342 19072 19081
intro 19082
dne 19083
mp 352 19066 19084
intro 19085
intro 19086
gen 19087
gen 19088
gen 19089
gen 19090
mp 360 19062 19091
intro 19092
= 319 183
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
imp 317 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
imp 329 19103
all 19104
= 11608 0
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
imp 11607 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
ind 329
+ 58 0
= 19117 0
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
imp 250 19122
imp 19123 89
spec 19113 0 1937
mp 250 1937 17491
* 208 0
+ 19127 0
= 19128 0
spec 19119 0 1937
* 6 0
+ 19131 0
= 19132 1
mul0 208
law 19134
add0 19127
law 19136
subst 19133 19127 0 19135 19137
mp 19129 19130 19138
intro 19139
mp 19121 19126 19140
intro 19141
mp 19124 19125 19142
intro 19143
mp 19115 19116 19144
+ 601 5
= 19146 313
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
imp 8572 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
mp 323 1937 1937
intro 19157
intro 19158
mp 325 1937 19159
intro 19160
dne 19161
+ 13925 5
= 19163 591
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 11634 19168
imp 19169 89
imp 19170 89
all 19171
imp 19172 89
= 6 313
imp 19174 89
= 6851 591
imp 19176 89
all 19177
imp 19178 89
+ 601 183
= 19180 313
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
imp 19179 19185
imp 19186 89
spec 19171 6 1937
imp 3031 89
= 6856 5
imp 19190 89
all 19191
imp 19192 89
imp 19189 19193
imp 2986 19194
spec 225 6 1937
spec 19195 313 19196
mp 13117 19197 1937
mp 19175 19198 1937
mp 19179 1937 19199
+ 318 6
= 19201 183
spec 19182 1 1937
+ 598 183
= 19204 1
s 319
s 13916
= 19207 208
refl 19206
law 19209
subst 19208 319 17 1937 19210
addS 318 5
law 19212
subst 19205 19206 183 19211 19213
mp 19202 19203 19214
intro 19215
mp 19184 19200 19216
intro 19217
mp 19187 19188 19218
intro 19219
mp 19173 1937 19220
intro 19221
+ 601 0
= 19223 313
imp 19224 89
all 19225
imp 19226 89
imp 19227 89
imp 9435 19228
imp 19229 89
spec 19171 0 1937
spec 250 127 1937
mp 9435 1937 19232
* 313 208
+ 19234 0
= 19235 183
spec 19225 208 1937
+ 14333 0
= 19238 1
+ 318 313
= 14179 1
+ 64 1
+ 64 183
= 19242 19243
= 1 591
= 1 183
refl 6
law 19247
subst 19246 6 313 1937 19248
refl 313
law 19250
subst 19245 313 6 19249 19251
+ 58 6
refl 19253
law 19254
subst 19244 6 313 19252 19255
subst 19241 19201 183 19214 19256
mulS 313 1
law 19258
add0 19234
law 19260
subst 19239 19234 19240 19259 19261
subst 19239 19240 183 19257 19262
mp 19236 19237 19263
intro 19264
mp 19227 19233 19265
intro 19266
mp 19230 19231 19267
intro 19268
mp 19173 1937 19269
intro 19270
mp 19175 19222 19271
intro 19272
dne 19273
mp 19173 1937 19274
intro 19275
gen 19276
mp 322 19162 19277
intro 19278
dne 19279
intro 19280
mp 325 1937 14071
intro 19282
dne 19283
mp 317 19281 19284
mp 19156 1937 19285
intro 19286
gen 19287
mp 328 1937 19288
intro 19289
dne 19290
intro 19291
gen 19292
mp 19105 19145 19293
gen 19294
mp 331 19093 19295
intro 19296
= 8 313
imp 19298 89
all 19299
imp 19300 89
imp 19301 298
imp 259 19302
all 19303
imp 19304 302
imp 19305 89
imp 19306 89
imp 259 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
imp 310 19312
all 19313
imp 1007 298
imp 259 19315
all 19316
imp 19317 215
imp 19318 89
imp 19319 89
imp 259 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
ind 310
= 59 183
imp 19327 89
all 19328
imp 19329 89
imp 1007 19330
imp 259 19331
all 19332
imp 117 89
imp 19333 19334
imp 19335 89
imp 19336 89
imp 250 19337
imp 19338 89
spec 19323 208 1937
mp 1007 12528 1937
mp 12524 12525 19341
intro 19342
dne 19343
intro 19344
intro 19345
gen 19346
mp 19333 1937 19347
mp 117 19348 13709
intro 19349
mp 19336 19126 19350
intro 19351
mp 19339 19340 19352
intro 19353
mp 19325 19326 19354
imp 5676 298
imp 259 19356
all 19357
imp 665 89
imp 19358 19359
imp 19360 89
imp 19361 89
imp 259 19362
imp 19363 89
imp 19364 89
all 19365
imp 19366 89
* 5 183
= 246 19368
imp 19369 89
all 19370
imp 19371 89
* 17 313
= 59 19373
imp 19374 89
all 19375
imp 19376 89
imp 19301 19377
imp 259 19378
all 19379
= 128 19368
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
imp 19380 19385
imp 19386 89
imp 19387 89
imp 19372 19388
imp 19389 89
spec 19365 18676 1937
spec 265 6 5650
mp 259 19392 1937
spec 250 5 1937
mp 9787 19393 19394
mp 19372 1937 19395
imp 19246 89
= 70 163
imp 19398 89
all 19399
imp 19400 89
imp 6052 19401
spec 278 5 7891
spec 19402 183 19403
imp 393 446
imp 259 19405
spec 19406 1 1937
mp 259 19407 1937
spec 281 17 8573
spec 224 183 14427
mp 19301 19410 1937
mp 19397 19411 1937
mp 317 19409 19412
mp 294 19408 19413
mp 298 19404 19414
mp 19377 1937 19415
intro 19416
= 64 19368
spec 19375 5 1937
= 3988 19373
subst 1565 1 183 1937 2158
* 1 313
= 318 19422
spec 66 183 1937
spec 19423 5 19424
subst 19420 183 1 19421 19425
mp 19418 19419 19426
intro 19427
mp 19377 1937 19428
intro 19429
mp 19397 19417 19430
intro 19431
dne 19432
intro 19433
intro 19434
gen 19435
mp 19380 1937 19436
= 8 19368
imp 19438 89
all 19439
imp 19440 89
spec 12573 1 12574
spec 14575 18676 19442
mp 136 19443 1937
spec 289 1 1937
spec 288 6 19445
mp 9787 19446 19394
mp 19441 19444 19447
mp 19384 19437 19448
intro 19449
mp 19387 19396 19450
intro 19451
mp 19390 19391 19452
intro 19453
intro 19454
mp 136 1937 1937
intro 19456
intro 19457
mp 303 1937 19458
intro 19459
dne 19460
mp 136 19455 19461
intro 19462
mp 301 1937 1937
intro 19464
intro 19465
mp 303 1937 19466
intro 19467
dne 19468
mp 301 19463 19469
intro 19470
mp 304 1937 1937
intro 19472
intro 19473
mp 306 1937 19474
intro 19475
dne 19476
mp 304 19471 19477
intro 19478
mp 306 1937 13083
intro 19480
dne 19481
mp 259 19479 19482
intro 19483
mp 307 19484 1937
mp 19367 1937 19485
intro 19486
gen 19487
mp 309 1937 19488
intro 19489
dne 19490
intro 19491
gen 19492
mp 19314 19355 19493
gen 19494
mp 312 19297 19495
intro 19496
+ 7781 1
= 19498 69
imp 19499 89
all 19500
imp 19501 89
= 25 7781
imp 19503 89
all 19504
imp 19505 89
= 128 15881
imp 19507 89
all 19508
imp 19509 89
+ 15881 1
= 19511 5
imp 19512 89
all 19513
imp 19514 89
imp 19515 136
imp 19510 19516
spec 14576 15092 14577
spec 19517 59 19518
= 5 15092
spec 14430 15092 14431
= 1 7781
refl 15092
law 19523
subst 19522 15092 5 4667 19524
mp 19520 19521 19525
mp 19506 19519 19526
= 19511 163
imp 19528 89
all 19529
imp 19530 89
imp 259 19531
imp 8466 19532
= 162 1158
imp 19534 89
all 19535
imp 19536 89
imp 123 19537
imp 14624 19538
all 19539
= 3071 163
imp 19541 89
all 19542
imp 19543 89
imp 123 19544
imp 9479 19545
all 19546
all 19547
spec 172 5 1937
spec 19548 5 19549
spec 19540 51 19550
spec 19533 1 19551
mp 3112 19552 3217
mp 259 19553 1937
mp 19502 19527 19554
intro 19555
gen 19556
gen 19557
mp 290 19497 19558
intro 19559
+ 2506 1
= 19561 3038
imp 19562 89
all 19563
imp 19564 89
= 4974 18
imp 19566 89
all 19567
imp 19568 89
imp 19569 14573
all 19570
spec 181 5 1937
spec 19571 1 19572
spec 179 51 19573
= 184 3038
imp 19575 89
all 19576
imp 19577 89
= 19561 183
imp 19579 89
all 19580
imp 19581 89
+ 2511 1
= 19583 313
imp 19584 89
all 19585
imp 19586 89
= 19583 5
imp 19588 89
all 19589
imp 19590 89
imp 2986 19591
imp 19587 19592
+ 3995 1
= 19594 17
imp 19595 89
all 19596
imp 19597 89
= 19594 5
imp 19599 89
all 19600
imp 19601 89
imp 123 19602
imp 19598 19603
all 19604
spec 140 3038 1937
spec 19605 6 19606
spec 19593 3818 19607
= 3038 6
imp 3043 19591
spec 125 3038 1937
spec 19610 6 19611
subst 19246 6 3035 3066 19248
subst 3043 3035 6 19613 3041
mp 19609 19612 19614
mp 19582 19608 19615
= 7 3038
imp 19617 89
all 19618
imp 19619 89
imp 201 2986
imp 9488 19621
spec 2999 208 3001
spec 19622 3818 19623
mp 188 19624 1937
= 208 3818
imp 17530 201
spec 125 208 1937
spec 19627 3818 19628
subst 17533 3818 246 17532 17546
subst 17530 246 3818 19630 17548
mp 19626 19629 19631
mp 19620 19625 19632
mp 19578 19616 19633
mp 19565 19574 19634
intro 19635
gen 19636
gen 19637
mp 283 19560 19638
intro 19639
= 1160 378
imp 19641 89
all 19642
imp 19643 89
* 127 64
= 19645 69
spec 19642 64 1937
* 142 6250
= 19648 1
* 268 5
* 1158 17
= 19651 3988
refl 19650
law 19653
subst 19652 268 17 1937 19654
= 1 19651
spec 4868 5 4874
subst 19656 19650 19645 19657 19654
subst 19649 19650 69 19655 19658
mp 19646 19647 19659
intro 19660
mp 19644 1937 19661
intro 19662
gen 19663
mp 271 1937 19664
intro 19665
dne 19666
intro 19667
gen 19668
gen 19669
gen 19670
mp 280 19640 19671
intro 19672
+ 12178 1
= 19674 69
imp 19675 89
all 19676
imp 19677 89
= 246 12178
imp 19679 89
all 19680
imp 19681 89
= 19674 5
imp 19683 89
all 19684
imp 19685 89
imp 19686 259
imp 19682 19687
spec 3205 12178 3206
spec 19688 59 19689
= 51 12178
imp 7714 259
spec 125 51 1937
spec 19692 12178 19693
= 1 12178
refl 12178
law 19696
subst 19695 12178 51 12259 19697
mp 19691 19694 19698
mp 19682 19690 19699
= 19674 163
imp 19701 89
all 19702
imp 19703 89
imp 259 19704
imp 523 19705
= 14635 1158
imp 19707 89
all 19708
imp 19709 89
imp 123 19710
imp 389 19711
all 19712
spec 14650 5 14651
spec 19713 51 19714
spec 19706 1 19715
mp 255 19716 1937
mp 259 19717 1937
mp 19678 19700 19718
intro 19719
intro 19720
gen 19721
gen 19722
mp 267 19673 19723
intro 19724
gen 9793
mp 251 19725 19726
intro 19727
imp 132 89
= 236 235
= 235 6204
imp 19731 8638
imp 17496 19732
= 6204 236
imp 19734 1269
imp 14573 19735
all 19736
spec 241 5 1937
spec 19737 17 19738
spec 19733 1 19739
imp 19359 393
spec 221 17 1937
spec 19741 5 19742
mp 19729 19743 1937
mp 405 19740 19744
* 127 6
= 1 19746
refl 235
law 19748
subst 19747 235 236 1937 19749
mp 19730 19745 19750
subst 1054 5 17 19751 2418
mp 37 1937 19752
intro 19753
= 6204 235
imp 19755 5427
imp 147 19756
= 6207 236
imp 19758 9246
imp 11144 19759
all 19760
spec 241 17 1937
spec 19761 5 19762
spec 19757 1 19763
mp 132 19764 1937
mp 237 19765 1937
mp 37 1937 19766
intro 19767
mp 19729 19754 19768
intro 19769
dne 19770
intro 19771
gen 19772
gen 19773
gen 19774
mp 245 19728 19775
intro 19776
= 18676 0
= 142 143
= 1 3998
refl 2516
law 19781
subst 19780 2516 127 4002 19782
subst 19779 0 1 3721 19783
subst 5428 128 17 1937 19784
intro 19785
= 19242 0
= 15718 0
imp 19788 206
spec 233 64 1937
spec 19789 1 19790
+ 6250 5
= 19792 1
= 1 19368
mulS 1 5
law 19795
refl 18676
law 19797
subst 19794 18676 19242 19796 19798
subst 19793 18676 0 1937 19799
mp 19787 19791 19800
mp 206 19786 19801
intro 19802
+ 19746 18676
+ 19746 0
= 19804 19805
+ 1 19368
= 19807 12268
= 19368 0
imp 19808 19809
+ 1 19373
= 19811 13
= 19373 5
imp 19812 19813
all 19814
spec 46 18676 1937
spec 19815 0 19816
spec 19810 19746 19817
+ 2451 19368
= 19819 1
* 128 6
* 4973 183
= 19822 1
* 17 6
* 127 183
= 19825 1
+ 2451 0
= 1 19827
add0 19746
law 19829
refl 19805
law 19831
subst 19828 19805 19746 19830 19832
= 1 2451
refl 19746
law 19835
subst 19834 19746 19824 1937 19836
subst 19826 19746 19805 19833 19837
* 1 183
= 19822 19839
refl 19821
law 19841
subst 19840 128 17 1937 19842
subst 19823 19824 19805 19838 19843
+ 3808 127
+ 64 19845
+ 1 19846
= 1 19822
* 2507 3035
+ 5 142
* 19850 2458
= 19851 1
+ 1 64
+ 19853 19845
+ 17768 1
+ 5 15718
= 19855 19856
spec 22 64 15042
spec 19857 19845 19858
* 1 3035
* 127 3035
+ 19860 19861
* 5 2458
+ 19863 2459
= 19864 1
+ 19853 19861
+ 17768 2459
= 19867 19855
= 2459 1
+ 127 3808
spec 3992 3808 3993
+ 15881 163
= 2470 1
+ 127 163
= 2474 143
refl 19874
law 19876
subst 19875 163 3808 3822 19877
= 2470 3971
spec 53 127 1937
refl 19872
law 19881
subst 19879 15881 127 19880 19882
subst 19873 19874 19870 19878 19883
* 142 246
+ 2469 1160
= 19885 19886
spec 17835 51 17836
spec 19887 5 19888
subst 19869 19872 19870 19884 19889
subst 19869 19870 19845 19871 19890
refl 19866
law 19892
subst 19868 19861 19845 19891 19893
+ 1 2459
= 19864 19895
= 19863 1
+ 52 64
+ 15092 6250
+ 1 6250
= 19899 19900
refl 19898
law 19902
subst 19901 52 1 15152 19903
spec 15159 5 15160
subst 19897 19898 19853 19904 19905
refl 19862
law 19907
subst 19896 19860 19853 19906 19908
subst 19865 19866 19854 19894 19909
* 19850 1
+ 59 1160
= 19911 19912
spec 79 127 15170
spec 19913 3035 19914
subst 19852 19862 19854 19910 19915
subst 19852 19854 19847 19859 19916
* 2507 6
* 19850 183
= 19919 19911
refl 19918
law 19921
subst 19920 6 3035 3066 19922
spec 3992 1 3993
subst 19840 128 2507 19924 19842
subst 19823 19918 19849 19923 19925
subst 19823 19849 19847 19917 19926
subst 19848 19821 19847 19927 19842
+ 19845 19853
+ 2454 17768
= 19930 1
+ 64 127
+ 1 19932
+ 3808 19933
+ 6250 142
+ 5 19935
+ 1395 19936
= 19937 1
+ 3808 19932
+ 1 19939
+ 1395 19935
+ 5 19941
= 19942 8
+ 1395 15718
+ 6250 3813
= 19944 19945
spec 17941 64 17942
spec 19946 127 19947
refl 19940
law 19949
subst 19943 19939 19846 19948 19950
spec 17941 1 17942
spec 16975 19932 19952
subst 19938 19940 19847 19951 19953
+ 127 19853
+ 3808 19955
+ 142 17768
+ 1395 19957
= 19958 3813
= 19957 1
+ 127 64
+ 1 19961
+ 142 6250
+ 5 19963
= 19964 8
spec 3992 64 3993
refl 19962
law 19967
subst 19965 19961 19932 19966 19968
spec 4957 64 15491
subst 19960 19962 19933 19969 19970
refl 19956
law 19972
subst 19959 19955 19933 19971 19973
+ 2454 1
+ 1395 143
= 19975 19976
+ 1530 5
+ 19978 1
= 19979 17937
all 19980
spec 23 3808 1937
spec 19981 127 19982
spec 19977 19853 19983
subst 19931 19956 19934 19974 19984
subst 19931 19934 19847 19954 19985
+ 19845 18676
+ 2454 19368
= 19988 19975
= 19368 1
= 19368 59
subst 19991 6 3035 3066 19798
subst 19990 19860 19853 19906 19992
refl 19987
law 19994
subst 19989 18676 19853 19993 19995
= 19819 19807
= 2451 1
= 2451 1160
subst 19999 6 3035 3066 19836
subst 19998 19861 19845 19891 20000
refl 19804
law 20002
subst 19997 19746 19845 20001 20003
subst 19820 19987 19929 19996 20004
subst 19820 19929 19847 19986 20005
subst 19820 19847 19821 19928 20006
subst 19820 19821 19805 19844 20007
mp 19806 19818 20008
mp 19778 19803 20009
mp 5427 1937 20010
intro 20011
gen 20012
mp 131 1937 20013
intro 20014
dne 20015
intro 20016
intro 20017
gen 20018
gen 20019
gen 20020
mp 242 19777 20021
intro 20022
+ 5 208
= 20024 0
= 208 0
imp 20025 20026
imp 232 20027
all 20028
= 12268 0
imp 20030 9747
ind 232
mp 20031 20032 9763
= 9 0
nz 8
law 20035
s 18
= 20037 1
+ 17 6
= 1 20039
addS 5 1
law 20041
refl 20024
law 20043
subst 20040 20024 9 20042 20044
subst 20038 20024 0 1937 20045
mp 20034 20036 20046
intro 20047
dne 20048
intro 20049
intro 20050
gen 20051
mp 20029 20033 20052
gen 20053
mp 234 20023 20054
intro 20055
spec 2999 1 3001
spec 8586 5 20057
spec 7133 1 7134
mp 123 20059 1937
mp 202 20060 1937
mp 201 20058 20061
mp 219 20062 1937
mp 12308 12309 20063
intro 20064
dne 20065
intro 20066
intro 20067
gen 20068
gen 20069
mp 230 20056 20070
intro 20071
mp 207 18991 1937
spec 1789 1 1937
+ 591 5
= 20075 1
= 1 148
refl 150
law 20078
subst 20077 150 17 1937 20079
subst 1035 17 150 20080 5438
= 20075 143
+ 51 2507
+ 127 208
+ 142 6
= 1 20085
= 20085 1
+ 142 3035
= 20088 1
+ 51 4973
= 20090 246
refl 4953
law 20092
subst 20091 128 2507 19924 20093
+ 142 246
+ 51 143
= 20095 20096
spec 15483 51 15484
spec 20097 1 20098
subst 20089 4953 20083 20094 20099
= 20085 143
refl 20084
law 20102
subst 20101 208 246 17548 20103
subst 20087 4952 20083 20100 20104
subst 20086 20084 20083 20105 20103
+ 2460 1
+ 3959 5
= 20108 1
+ 3959 1
= 20110 20096
spec 16988 127 16989
spec 20111 1 20112
subst 20109 4953 20083 20094 20113
= 20075 13
refl 695
law 20116
subst 20115 313 2460 4012 20117
subst 20076 20107 20083 20114 20118
subst 20076 20083 20084 20106 20119
subst 20082 208 5 11603 20120
subst 20076 150 17 20081 20121
mp 8581 20074 20122
intro 20123
mp 1791 1937 20124
intro 20125
gen 20126
mp 211 20073 20127
intro 20128
dne 20129
mp 8584 1937 20130
intro 20131
= 127 128
subst 20133 0 1 3721 4699
subst 9224 25 5 1937 20134
mp 37 1937 20135
intro 20136
dne 20137
mp 8584 1937 20138
intro 20139
mp 207 20132 20140
intro 20141
dne 20142
mp 8584 1937 20143
intro 20144
gen 20145
mp 122 1937 20146
intro 20147
dne 20148
intro 20149
intro 20150
gen 20151
gen 20152
mp 226 20072 20153
intro 20154
imp 201 89
= 8 183
imp 20157 89
all 20158
imp 20159 89
imp 20156 20160
all 20161
imp 221 20162
all 20163
imp 112 89
imp 20165 1007
all 20166
ind 221
mp 112 1937 9700
intro 20169
dne 20170
intro 20171
gen 20172
mp 20167 20168 20173
spec 189 17 6398
spec 19741 1 1937
imp 665 9459
spec 190 17 1937
spec 20177 1 20178
mp 136 20179 1937
subst 2996 208 5 11603 20180
mp 8584 1937 20181
intro 20182
mp 302 20176 20183
mp 294 20175 20184
subst 5676 208 5 11603 20185
mp 8496 1937 20186
intro 20187
gen 20188
mp 211 20073 20189
intro 20190
dne 20191
mp 20160 1937 20192
intro 20193
spec 112 6 1937
subst 19301 0 1 3721 20195
mp 20160 1937 20196
intro 20197
mp 207 20194 20198
intro 20199
dne 20200
intro 20201
gen 20202
intro 20203
gen 20204
mp 20164 20174 20205
mp 222 20155 20206
intro 20207
imp 20026 89
= 6 208
imp 20210 89
all 20211
imp 20212 89
imp 20209 20213
imp 213 20214
all 20215
imp 9747 89
= 0 208
imp 20218 89
all 20219
imp 20220 89
imp 20217 20221
ind 213
mp 9747 1937 8610
intro 20224
dne 20225
intro 20226
mp 20222 20223 20227
= 208 208
spec 20211 1 1937
refl 208
law 20231
mp 20229 20230 20232
intro 20233
intro 20234
intro 20235
gen 20236
mp 20216 20228 20237
mp 214 20208 20238
intro 20239
mp 201 20058 1937
spec 125 1 1937
spec 124 5 20242
subst 1054 5 1 1937 2418
mp 1565 20243 20244
mp 219 20241 20245
mp 12308 12309 20246
intro 20247
intro 20248
gen 20249
gen 20250
mp 205 20240 20251
intro 20252
nz 1
law 20254
= 20024 3044
+ 1 6
= 20257 12268
= 6 0
imp 20258 20259
+ 1 183
= 20261 13
= 183 5
imp 20262 20263
all 20264
spec 46 208 1937
spec 20265 0 20266
spec 20260 5 20267
= 20039 1
= 1 2514
refl 3044
law 20271
subst 20270 3044 5 3048 20272
subst 17506 5 3044 20273 1937
+ 17 3035
= 20275 1
+ 17 246
= 20277 17515
spec 15327 51 15328
spec 20278 1 20279
subst 20276 16481 17503 17513 20280
= 20039 25
subst 20282 208 246 17548 20044
subst 20269 16480 17503 20281 20283
subst 20269 17503 7 17525 20284
subst 20269 7 3044 20274 20285
mp 20256 20268 20286
mp 20026 20255 20287
mp 89 1937 20288
intro 20289
gen 20290
mp 194 1937 20291
intro 20292
dne 20293
intro 20294
gen 20295
mp 197 20253 20296
intro 20297
spec 9486 1 1937
+ 313 5
= 20300 208
= 1 150
refl 25
law 20303
subst 20302 25 5 1937 20304
subst 1054 5 25 20305 2418
= 20300 1
+ 51 42
s 25
s 150
= 1 20310
= 20310 1
+ 42 51
+ 10628 51
= 20314 1
+ 1 2458
spec 16482 17 16484
+ 1 2506
+ 5 2511
= 20319 8
refl 20318
law 20321
subst 20320 2506 2458 2510 20322
+ 10628 1
= 20324 15325
spec 22 17 15042
spec 20325 51 20326
subst 20315 20318 20316 20323 20327
subst 20315 20316 20308 20317 20328
s 42
= 1 20314
+ 42 0
s 20332
+ 10628 0
s 20334
= 20335 208
add0 42
law 20337
refl 20333
law 20339
subst 20336 20332 42 20338 20340
addS 42 0
law 20342
subst 20315 20333 20330 20341 20343
refl 20313
law 20345
subst 20331 20313 20330 20344 20346
= 20310 208
refl 20309
law 20349
subst 20348 25 42 10659 20350
subst 20312 20330 20313 20347 20351
subst 20312 20313 20308 20329 20352
subst 20311 20309 20308 20353 20350
+ 2460 5
= 20355 1
+ 51 150
= 20357 246
refl 17515
law 20359
subst 20358 25 42 10659 20360
= 20107 4953
spec 16988 17 16989
spec 20362 1 20363
subst 20356 17515 20308 20361 20364
= 20300 13
refl 184
law 20367
subst 20366 183 2458 2530 20368
subst 20307 17514 20308 20365 20369
subst 20307 20308 20309 20354 20370
subst 20301 25 5 20306 20371
mp 185 20299 20372
intro 20373
mp 9488 1937 20374
intro 20375
gen 20376
mp 122 1937 20377
intro 20378
dne 20379
intro 20380
gen 20381
gen 20382
mp 191 20298 20383
intro 20384
spec 145 1 1937
+ 128 5
= 20387 18
= 4974 128
= 4973 127
imp 20389 20390
= 12631 8
= 12630 5
imp 20392 20393
all 20394
spec 40 128 1937
spec 20395 17 20396
spec 20391 5 20397
+ 4973 17
= 20399 1
+ 1 10628
+ 148 5
= 1 20402
= 20402 1
+ 4915 5
= 20405 1
+ 5 2507
spec 32 127 15343
+ 17 4973
= 20409 25
refl 15325
law 20411
subst 20410 128 2507 19924 20412
+ 4915 1
+ 17 143
= 20414 20415
spec 15000 127 15001
spec 20416 1 20417
subst 20406 15325 20407 20413 20418
subst 20406 20407 20401 20408 20419
= 20402 13
refl 174
law 20422
subst 20421 150 10628 10943 20423
subst 20404 20324 20401 20420 20424
subst 20403 174 20401 20425 20423
+ 2507 5
+ 19850 17
= 20428 1
+ 1 150
+ 5 148
= 20431 8
refl 20430
law 20433
subst 20432 150 10628 10943 20434
+ 19850 1
= 20436 4956
spec 22 127 15042
spec 20437 5 20438
subst 20429 20430 20401 20435 20439
= 20399 42
refl 20387
law 20442
subst 20441 128 2507 19924 20443
subst 20400 20427 20401 20440 20444
subst 20400 20401 174 20426 20445
subst 20400 174 18 1937 20446
mp 20388 20398 20447
mp 129 20386 20448
intro 20449
mp 147 1937 20450
intro 20451
gen 20452
mp 177 1937 20453
intro 20454
dne 20455
intro 20456
gen 20457
gen 20458
gen 20459
mp 182 20385 20460
intro 20461
= 3900 161
imp 20463 89
all 20464
imp 20465 89
= 3912 1693
imp 20467 89
all 20468
imp 20469 89
+ 3808 1160
+ 1693 20471
= 20472 161
spec 20468 20471 1937
+ 1395 64
+ 1839 20475
= 20476 993
= 1 14892
refl 505
law 20479
subst 20478 505 142 1937 20480
subst 5867 142 505 20481 9606
* 14892 5
+ 1395 20483
+ 1839 20484
* 14892 1
= 20485 20486
= 1 4973
refl 128
law 20489
subst 20488 128 17 1937 20490
subst 1035 17 128 20491 5438
= 20485 1
+ 3808 1530
+ 2312 20494
+ 64 20495
* 505 128
* 14892 4973
= 1 20498
= 20498 1
+ 5 394
* 20501 2507
+ 17 542
* 20503 19850
= 20504 1
+ 64 3808
+ 2312 1530
+ 20506 20507
+ 6250 1395
+ 809 6564
+ 20509 20510
= 20511 1
+ 3808 20507
+ 64 20513
+ 1395 20510
+ 6250 20515
= 20516 15718
+ 1395 14970
+ 809 3813
= 20518 20519
spec 17941 2312 17942
spec 20520 1530 20521
refl 20514
law 20523
subst 20517 20513 20495 20522 20524
+ 20509 1
= 20526 19945
spec 15828 3808 15829
spec 20527 20507 20528
subst 20512 20514 20496 20525 20529
* 5 2507
* 394 2507
+ 20531 20532
* 17 19850
* 542 19850
+ 20534 20535
= 20536 1
+ 20506 20532
+ 20509 20535
= 20539 20526
= 20535 1
+ 1127 1693
+ 2494 1839
= 20543 1
+ 2312 1693
+ 809 1839
= 20546 14970
spec 15552 127 15553
refl 20545
law 20549
subst 20547 1693 1530 20548 20550
+ 1 1839
= 20543 20552
refl 20542
law 20554
subst 20553 1127 2312 15554 20555
subst 20544 20545 20507 20551 20556
spec 11410 1 11411
spec 2497 127 20558
subst 20541 20542 20507 20557 20559
refl 20538
law 20561
subst 20540 20532 20507 20560 20562
+ 1 20535
= 20536 20564
= 20534 1
+ 59 3808
+ 69 1395
= 20568 3814
refl 20567
law 20570
subst 20569 59 64 17033 20571
spec 15108 1 15109
spec 72 127 20573
subst 20566 20567 20506 20572 20574
refl 20533
law 20576
subst 20565 20531 20506 20575 20577
subst 20537 20538 20508 20563 20578
* 20503 1
+ 70 2495
= 20580 20581
* 150 1
+ 268 59
= 20583 20584
all 20585
spec 80 5 1937
spec 20586 394 20587
spec 20582 2507 20588
subst 20505 20533 20508 20579 20589
subst 20505 20508 20496 20530 20590
* 20501 128
* 20503 4973
= 20593 20580
refl 20592
law 20595
subst 20594 128 2507 19924 20596
* 1 4973
= 20498 20598
spec 10727 5 10728
refl 20497
law 20601
subst 20599 505 20501 20600 20602
subst 20500 20592 20502 20597 20603
subst 20500 20502 20496 20591 20604
subst 20499 20497 20496 20605 20602
+ 2312 3808
+ 64 20607
+ 1530 20608
+ 809 1395
+ 6250 20610
+ 6564 20611
= 20612 1
+ 1530 20607
+ 64 20614
+ 6564 20610
+ 6250 20616
= 20617 15718
= 20616 1
+ 1530 3808
+ 2312 20620
+ 6564 1395
+ 809 20622
= 20623 14970
+ 6564 1
+ 1 6564
= 20625 20626
spec 15 1530 1937
spec 20627 3808 20628
refl 20621
law 20630
subst 20624 20620 20494 20629 20631
+ 6564 14970
+ 809 20625
= 20633 20634
+ 6591 8
+ 6591 1
+ 5 20637
= 20636 20638
all 20639
spec 34 1530 1937
spec 20640 2312 20641
spec 20635 3808 20642
subst 20619 20621 20495 20632 20643
refl 20615
law 20645
subst 20618 20614 20495 20644 20646
+ 6564 15718
+ 6250 20625
= 20648 20649
spec 20640 64 20641
spec 20650 20607 20651
subst 20613 20615 20496 20647 20652
* 505 1
+ 3808 20654
+ 1530 20655
+ 6564 20484
= 20657 20625
= 20484 1
+ 64 2312
+ 3808 20660
+ 6250 809
+ 1395 20662
= 20663 1
+ 3808 2312
+ 64 20665
+ 1395 809
+ 6250 20667
= 20668 15718
spec 3815 2312 3816
refl 20666
law 20671
subst 20669 20665 20607 20670 20672
spec 19946 2312 19947
subst 20664 20666 20608 20673 20674
= 20484 3813
= 20483 1
* 20501 1
* 20503 5
= 20679 1
+ 59 1127
+ 69 2494
= 20682 1
+ 64 1127
+ 6250 2494
= 20685 15718
refl 20684
law 20687
subst 20686 1127 2312 15554 20688
= 20682 11379
refl 20681
law 20691
subst 20690 59 64 17033 20692
subst 20683 20684 20660 20689 20693
spec 20582 1 20588
subst 20680 20681 20660 20694 20695
= 20483 64
refl 20654
law 20698
subst 20697 505 20501 20600 20699
subst 20677 20678 20660 20696 20700
refl 20655
law 20702
subst 20676 20654 20660 20701 20703
subst 20659 20661 20608 20675 20704
refl 20656
law 20706
subst 20658 20655 20608 20705 20707
+ 1 20484
= 20485 20709
+ 1693 20655
refl 20711
law 20712
subst 20710 1693 1530 20548 20713
subst 20493 20656 20609 20708 20714
subst 20493 20609 20496 20653 20715
subst 20493 20496 20497 20606 20716
subst 20487 128 17 20492 20717
subst 20477 505 142 20482 20718
mp 20473 20474 20719
intro 20720
mp 20470 1937 20721
intro 20722
gen 20723
mp 131 1937 20724
intro 20725
dne 20726
mp 20466 1937 20727
intro 20728
gen 20729
mp 146 1937 20730
intro 20731
dne 20732
intro 20733
intro 20734
gen 20735
gen 20736
gen 20737
gen 20738
mp 173 20462 20739
intro 20740
+ 4912 1
= 20742 148
imp 20743 89
all 20744
imp 20745 89
+ 1696 1
= 20747 4912
imp 20748 89
all 20749
imp 20750 89
+ 4912 8
= 20752 148
spec 20749 8 1937
+ 1696 18
= 20755 2507
+ 14892 1
= 20755 20757
= 20755 1
+ 5 4948
+ 1 20760
+ 505 128
+ 14892 4973
= 1 20763
= 20763 1
+ 20501 2507
+ 20503 19850
= 20767 1
+ 1 4948
+ 5 20769
spec 32 4948 15343
+ 394 2507
+ 5 20772
+ 542 19850
+ 17 20774
= 20775 25
= 20774 1
+ 1 4912
+ 5 1696
= 20779 8
spec 10727 127 10728
refl 20778
law 20782
subst 20780 4912 4948 20781 20783
+ 549 8
+ 5 3651
= 20785 20786
all 20787
spec 34 394 1937
spec 20788 1 20789
spec 4935 127 20790
subst 20777 20778 20769 20784 20791
refl 20773
law 20793
subst 20776 20772 20769 20792 20794
+ 20503 1
+ 17 3618
= 20796 20797
spec 15000 394 15001
spec 20798 2507 20799
subst 20768 20773 20770 20795 20800
subst 20768 20770 20761 20771 20801
+ 20501 128
+ 20503 4973
= 20804 20796
refl 20803
law 20806
subst 20805 128 2507 19924 20807
+ 1 4973
= 20763 20809
refl 20762
law 20811
subst 20810 505 20501 20600 20812
subst 20765 20803 20766 20808 20813
subst 20765 20766 20761 20802 20814
subst 20764 20762 20761 20815 20812
+ 4948 13
+ 142 542
+ 20818 11069
= 20819 1
+ 1 20501
+ 127 20821
+ 5 20503
+ 142 20823
= 20824 1
+ 127 20501
+ 1 20826
+ 142 20503
+ 5 20828
= 20829 8
+ 142 25
= 20831 20415
spec 15483 5 15484
spec 20832 394 20833
refl 20827
law 20835
subst 20830 20826 20760 20834 20836
spec 4957 20501 15491
subst 20825 20827 20761 20837 20838
+ 394 13
+ 127 20840
+ 542 11069
+ 142 20842
= 20843 143
= 20842 1
+ 1 505
+ 5 14892
= 20847 8
refl 20846
law 20849
subst 20848 505 20501 20600 20850
spec 4935 5 20790
subst 20845 20846 20821 20851 20852
refl 20841
law 20854
subst 20844 20840 20821 20853 20855
+ 20818 1
+ 142 3618
= 20857 20858
= 11136 15480
all 20860
spec 23 127 1937
spec 20861 394 20862
spec 20859 13 20863
subst 20820 20841 20822 20856 20864
subst 20820 20822 20761 20839 20865
+ 4948 8
+ 20818 18
= 20868 20857
refl 20867
law 20870
subst 20869 8 13 11091 20871
+ 1 18
= 20755 20873
refl 20752
law 20875
subst 20874 4912 4948 20781 20876
subst 20759 20867 20817 20872 20877
subst 20759 20817 20761 20866 20878
subst 20759 20761 20762 20816 20879
subst 20758 128 17 20492 20880
subst 20756 505 142 20482 20881
mp 20753 20754 20882
intro 20883
mp 20751 1937 20884
intro 20885
gen 20886
mp 131 1937 20887
intro 20888
dne 20889
mp 20746 1937 20890
intro 20891
gen 20892
mp 146 1937 20893
intro 20894
dne 20895
intro 20896
intro 20897
gen 20898
gen 20899
gen 20900
gen 20901
mp 160 20741 20902
intro 20903
= 4955 17
spec 9477 8 1937
+ 394 18
= 20907 1
= 20907 13
= 1 12630
subst 20910 4973 127 1937 12756
refl 127
law 20912
subst 8887 127 4973 20911 20913
+ 1 19850
+ 12630 5
= 1 20916
= 20916 1
+ 12931 5
= 20919 1
+ 5 3991
spec 32 142 15343
+ 17 505
= 20923 25
spec 2466 1 2467
refl 4956
law 20926
subst 20924 143 3991 20925 20927
+ 12931 1
+ 17 2464
= 20929 20930
spec 15000 142 15001
spec 20931 1 20932
subst 20920 4956 20921 20928 20933
subst 20920 20921 20915 20922 20934
= 20916 13
spec 2466 5 2467
refl 4974
law 20938
subst 20936 4973 19850 20937 20939
subst 20918 20436 20915 20935 20940
subst 20917 4974 20915 20941 20939
+ 142 13
+ 394 11069
= 20944 1
+ 5 12630
= 20946 8
refl 20809
law 20948
subst 20947 4973 19850 20937 20949
spec 4936 1 4937
spec 15482 5 20951
subst 20945 20809 20915 20950 20952
= 20907 2464
refl 4955
law 20955
subst 20954 8 13 11091 20956
subst 20908 20943 20915 20953 20957
subst 20908 20915 4974 20942 20958
subst 20909 4973 127 20914 20959
subst 20908 128 17 20492 20960
mp 20905 20906 20961
intro 20962
mp 9479 1937 20963
intro 20964
gen 20965
mp 131 1937 20966
intro 20967
dne 20968
mp 14573 1937 20969
intro 20970
gen 20971
mp 131 1937 20972
intro 20973
dne 20974
intro 20975
intro 20976
gen 20977
gen 20978
gen 20979
mp 141 20904 20980
intro 20981
= 3044 1
spec 121 0 1937
= 2514 1
subst 20985 5 1 1937 3048
mp 20983 20984 20986
intro 20987
intro 20988
gen 20989
gen 20990
mp 126 20982 20991
intro 20992
= 3818 208
spec 115 51 1937
= 1 6
subst 20996 208 246 17548 20232
subst 17534 246 208 20997 17532
mp 20994 20995 20998
intro 20999
gen 21000
mp 118 20993 21001
intro 21002
spec 110 1 1937
mp 3 21004 9171
intro 21005
gen 21006
mp 113 21003 21007
intro 21008
= 12268 1
spec 105 0 1937
mp 21010 21011 17538
intro 21012
gen 21013
mp 108 21009 21014
intro 21015
* 1 0
= 21017 0
spec 100 0 1937
mul0 1
law 21020
mp 21018 21019 21021
intro 21022
gen 21023
mp 103 21016 21024
intro 21025
spec 95 1 1937
mp 56 21027 1983
intro 21028
gen 21029
mp 98 21026 21030
intro 21031
spec 90 51 1937
mp 53 21033 15152
intro 21034
gen 21035
mp 93 21032 21036
intro 21037
* 17 236
= 6203 21039
imp 84 21040
all 21041
* 59 0
* 5 21017
= 21043 21044
ind 84
* 69 0
= 21047 1
= 2184 70
= 1 9749
refl 21017
law 21051
subst 21050 21017 0 21021 21052
refl 9749
law 21054
subst 21049 0 21017 21053 21055
= 1 2184
mul0 5
law 21058
subst 21057 9749 0 21059 21055
subst 3710 9749 21044 21056 21060
mul0 59
law 21062
subst 21048 0 21044 21061 21063
mp 21045 21046 21064
* 378 6
= 21066 1
+ 82 69
* 378 5
+ 21069 378
= 21070 1
+ 83 69
+ 18156 378
= 21073 1
+ 59 5
* 17 21075
+ 69 17
* 127 21077
= 21078 268
= 1 19824
mulS 5 1
law 21081
refl 236
law 21083
subst 21080 236 21075 21082 21084
refl 21076
law 21086
subst 21079 21075 236 21085 21087
= 1 21078
* 127 1020
+ 18156 268
= 21090 21091
spec 15893 59 15894
spec 21092 5 21093
subst 21089 21076 21072 21094 21087
subst 21074 21076 21039 21088 21095
= 21070 17315
refl 21068
law 21098
subst 21097 82 83 1937 21099
subst 21071 21072 21039 21096 21100
mulS 69 1
law 21102
subst 21067 21068 21039 21101 21103
intro 21104
gen 21105
mp 21042 21065 21106
gen 21107
gen 21108
mp 87 21038 21109
intro 21110
* 11101 5
= 21112 1
* 1 18
* 5 11101
= 21115 1
+ 3988 64
+ 3808 6250
= 21118 1
+ 70 64
+ 163 6250
= 21121 8926
spec 66 1 1937
spec 65 5 21123
refl 21120
law 21125
subst 21122 64 59 21124 21126
= 21118 19900
spec 65 17 21123
refl 21117
law 21130
subst 21128 3988 70 21129 21131
subst 21119 21120 77 21127 21132
* 5 128
+ 3808 59
= 21134 21135
spec 73 17 15144
spec 21136 5 21137
subst 21116 21117 77 21133 21138
* 11101 1
* 1 11101
= 21140 21141
spec 66 18 1937
spec 21142 1 21143
subst 21113 21114 77 21139 21144
gen 21145
gen 21146
gen 21147
mp 81 21111 21148
intro 21149
* 17 20024
+ 69 235
= 21151 21152
imp 72 21153
all 21154
* 5 12268
+ 59 9749
= 21156 21157
ind 72
* 17 3044
= 21160 1
= 69 1
+ 59 0
+ 69 0
= 21164 1020
refl 21163
law 21166
subst 21165 0 9749 21060 21167
= 1 21164
add0 59
law 21170
subst 21169 21163 59 21171 21167
subst 21162 21163 21157 21168 21172
= 21160 70
refl 21156
law 21175
subst 21174 12268 1 17538 21176
subst 21161 59 21157 21173 21177
mp 21158 21159 21178
* 127 20039
= 21180 1
* 17 9
* 127 20037
= 21183 1
+ 68 17
* 127 18
+ 21186 127
= 21187 1
+ 71 17
+ 378 163
+ 21190 127
= 21191 1
+ 70 17
+ 69 21193
+ 163 127
+ 378 21195
= 21196 1223
mulS 17 1
law 21198
subst 19747 235 21193 21199 19749
refl 21194
law 21201
subst 21197 21193 235 21200 21202
+ 21190 1
+ 378 8926
= 21204 21205
+ 9227 1
+ 1254 8
= 21207 21208
all 21209
spec 23 69 1937
spec 21210 70 21211
spec 21206 17 21212
subst 21192 21194 21152 21203 21213
= 21187 2507
refl 21185
law 21216
subst 21215 68 71 1937 21217
subst 21188 21189 21152 21214 21218
mulS 17 8
law 21220
subst 21184 21185 21152 21219 21221
= 21180 268
refl 21151
law 21224
subst 21223 20024 9 20042 21225
subst 21181 21182 21152 21222 21226
intro 21227
gen 21228
mp 21155 21179 21229
gen 21230
gen 21231
mp 75 21150 21232
intro 21233
= 236 19009
imp 65 21235
all 21236
= 21017 48
ind 65
= 9749 1
subst 12612 48 0 12611 12614
subst 21240 0 48 21241 21021
mp 21238 21239 21242
= 19824 1
= 21077 1
+ 64 5
* 6 17
= 1 21247
spec 62 1 1937
spec 61 5 21249
refl 19009
law 21251
subst 21248 19009 21246 21250 21252
= 21077 42
refl 21075
law 21255
subst 21254 59 64 1937 21256
subst 21245 21246 19009 21253 21257
subst 21244 21075 19009 21258 21082
intro 21259
gen 21260
mp 21237 21243 21261
gen 21262
mp 67 21234 21263
intro 21264
* 6 208
+ 236 208
= 21266 21267
imp 61 21268
all 21269
+ 21017 0
= 19127 21271
ind 61
= 19131 1
+ 9749 0
= 1 21275
add0 21017
law 21277
refl 21271
law 21279
subst 21276 21271 21017 21278 21280
subst 3710 21017 21271 21281 21053
subst 21274 0 21271 21282 19135
mp 21272 21273 21283
* 183 6
= 21285 1
+ 9501 183
= 21287 1
+ 60 6
+ 69 5
+ 21290 183
= 21291 1
+ 60 5
s 21293
+ 21290 17
s 21295
= 21296 1
+ 21075 1
s 21298
+ 21077 5
s 21300
= 21301 1
+ 21075 208
+ 21077 6
= 21304 20257
refl 21303
law 21306
subst 21305 21075 236 21085 21307
= 1 21304
addS 21075 1
law 21310
subst 21309 21303 21299 21311 21307
subst 21302 21303 21267 21308 21312
= 21296 208
+ 21290 1
+ 1020 5
= 21315 21316
+ 475 1
+ 1223 5
= 21318 21319
all 21320
spec 29 59 1937
spec 21321 1 21322
spec 21317 5 21323
refl 21294
law 21325
subst 21314 21293 21298 21324 21326
subst 21297 21299 21267 21313 21327
addS 60 5
law 21329
subst 21292 21294 21267 21328 21330
= 21287 20261
subst 21332 58 60 1937 19255
subst 21288 21289 21267 21331 21333
mulS 6 1
law 21335
subst 21286 19253 21267 21334 21336
intro 21337
gen 21338
mp 21270 21284 21339
gen 21340
mp 63 21265 21341
intro 21342
* 51 208
= 21344 208
imp 56 21345
all 21346
* 51 0
= 21348 0
ind 56
mul0 51
law 21351
mp 21349 21350 21352
* 51 6
= 21354 1
+ 55 51
+ 790 51
= 21357 1
+ 55 0
s 21359
+ 790 0
s 21361
= 21362 1
s 55
= 791 208
refl 21364
law 21366
subst 21365 55 1 1937 21367
= 21362 208
add0 55
law 21370
refl 21360
law 21372
subst 21369 21359 55 21371 21373
subst 21363 21364 208 21368 21374
addS 55 0
law 21376
subst 21358 21360 208 21375 21377
mulS 51 1
law 21379
subst 21355 21356 208 21378 21380
intro 21381
gen 21382
mp 21347 21353 21383
mp 57 21343 21384
intro 21385
= 15092 1
+ 21017 1
+ 9749 5
= 21389 1
= 21389 13
refl 21388
law 21392
subst 21391 21017 0 21021 21393
subst 21390 2 1 9171 21394
mulS 1 0
law 21396
subst 21387 21388 1 21395 21397
gen 21398
mp 54 21386 21399
intro 21400
* 0 208
= 21402 0
imp 49 21403
all 21404
* 0 0
= 21406 0
ind 49
mul0 0
law 21409
mp 21407 21408 21410
* 0 6
= 21412 1
+ 48 0
+ 9174 0
= 21415 1
add0 48
law 21417
subst 21416 48 0 1937 21418
mulS 0 1
law 21420
subst 21413 21414 0 21419 21421
intro 21422
gen 21423
mp 21405 21411 21424
mp 50 21401 21425
intro 21426
= 128 25
imp 21428 5427
= 143 8
imp 21430 9246
all 21431
spec 40 17 1937
spec 21432 5 21433
spec 21429 1 21434
= 150 1
= 10628 1
spec 14 5 17531
subst 21437 13 8 21438 1937
subst 21436 42 8 21439 10659
mp 36 21435 21440
intro 21441
gen 21442
gen 21443
gen 21444
mp 47 21427 21445
intro 21446
+ 17 208
= 21448 20024
imp 21449 37
imp 38 21450
all 21451
= 3044 12268
imp 21453 119
ind 38
subst 20985 12268 1 17538 1937
subst 1270 3044 1 21456 20273
intro 21457
mp 21454 21455 21458
= 20309 9
inj 25 8
law 21461
+ 127 6
= 21463 1
subst 21464 20024 9 20042 1937
= 1 21463
addS 17 1
law 21467
refl 21448
law 21469
subst 21466 21448 20309 21468 21470
subst 20312 21448 9 21465 21471
mp 21460 21462 21472
mp 36 1937 21473
intro 21474
intro 21475
gen 21476
mp 21452 21459 21477
gen 21478
gen 21479
mp 41 21447 21480
intro 21481
+ 127 18
= 21483 1
+ 11101 5
= 21485 1
+ 11069 1
+ 11190 1
= 21488 15745
spec 15000 17 15001
spec 21489 1 21490
= 21485 13
spec 2508 5 2509
refl 19
law 21494
subst 21492 18 11069 21493 21495
subst 21486 21487 31 21491 21496
= 1 21485
+ 11101 1
= 21499 15744
spec 4976 5 4977
spec 21500 1 21501
subst 21498 19 20 21502 21495
subst 21484 19 31 21497 21503
gen 21504
gen 21505
gen 21506
mp 35 21482 21507
intro 21508
+ 17 13
+ 150 17
= 1 21511
spec 4976 1 4977
spec 14999 5 21513
refl 26
law 21515
subst 21512 26 21510 21514 21516
= 21483 128
refl 20
law 21519
subst 21518 8 13 11091 21520
subst 21484 21510 26 21517 21521
subst 21486 20 26 21522 21502
gen 21523
gen 21524
gen 21525
mp 30 21509 21526
intro 21527
+ 18 208
+ 17 20024
= 21529 21530
imp 21 21531
all 21532
+ 8 0
+ 5 12268
= 21534 21535
ind 21
+ 18 0
= 21538 1
= 18 25
= 1 3044
refl 12268
law 21542
subst 21541 12268 1 17538 21543
refl 8
law 21545
subst 21540 1 12268 21544 21546
add0 8
law 21548
subst 21539 8 21535 21547 21549
mp 21536 21537 21550
+ 11101 6
= 21552 1
s 19
s 21485
= 21555 1
s 20
s 21483
= 21558 1
+ 17 9
+ 127 20037
= 21561 128
refl 21560
law 21563
subst 21562 9 20024 20045 21564
= 1 21561
addS 17 8
law 21567
subst 21566 21560 21557 21568 21564
subst 21559 21560 21530 21565 21569
= 21555 208
refl 21554
law 21572
subst 21571 19 20 1937 21573
subst 21556 21557 21530 21570 21574
addS 18 1
law 21576
subst 21553 21554 21530 21575 21577
intro 21578
gen 21579
mp 21533 21551 21580
gen 21581
gen 21582
mp 24 21528 21583
intro 21584
= 20024 17498
imp 14 21586
all 21587
= 12268 2
ind 14
= 1 11126
refl 2
law 21592
subst 21591 2 1 9171 21593
subst 20983 1 2 21594 17538
mp 21589 21590 21595
s 13
= 1 17501
spec 11 1 1937
spec 10 5 21599
subst 21598 17498 21597 21600 17550
= 20037 208
refl 9
law 21603
subst 21602 8 13 1937 21604
subst 20038 21597 17498 21601 21605
subst 20269 9 17498 21606 20042
intro 21607
gen 21608
mp 21588 21596 21609
gen 21610
mp 16 21585 21611
intro 21612
+ 6 208
s 20024
= 21614 21615
imp 10 21616
all 21617
+ 208 0
= 21619 17535
ind 10
+ 6 0
= 21622 1
subst 20210 1 12268 21544 20232
add0 208
law 21625
subst 21623 208 17535 21624 21626
mp 21620 21621 21627
+ 183 6
= 21629 1
s 7
s 17504
= 21632 1
s 9
s 20037
= 21635 208
refl 21634
law 21637
subst 21636 9 20024 20045 21638
= 21632 208
refl 21631
law 21641
subst 21640 7 9 1937 21642
subst 21633 21634 21615 21639 21643
addS 6 1
law 21645
subst 21630 21631 21615 21644 21646
intro 21647
gen 21648
mp 21618 21628 21649
gen 21650
mp 12 21613 21651
intro 21652
+ 0 208
= 21654 208
imp 3 21655
all 21656
+ 0 0
= 21658 0
ind 3
add0 0
law 21661
mp 21659 21660 21662
+ 0 6
= 21664 1
s 2
s 11126
= 21667 208
refl 21666
law 21669
subst 21668 2 1 1937 21670
addS 0 1
law 21672
subst 21665 21666 208 21671 21673
intro 21674
gen 21675
mp 21657 21663 21676
mp 4 21653 21677"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 12
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 12
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 12 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 12 result11
    (link Peanis.Theory.pa target part11.rest 5 result12
    (link Peanis.Theory.pa target part12.rest 7 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n0 = 0) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 * n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 * n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n3)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n0 = 0) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3))))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 * n5) = n4)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 * n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 * n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n3)) * n6))) + n4))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0))))))))))))))))))) :=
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
