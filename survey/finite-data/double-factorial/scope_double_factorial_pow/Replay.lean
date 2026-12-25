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
* 6 33
s 140
+ 141 2
= 142 106
imp 143 10
all 144
imp 145 10
+ 111 140
= 4 147
imp 148 10
all 149
imp 150 10
imp 151 10
imp 146 152
imp 153 10
imp 64 154
imp 30 155
all 156
all 157
imp 158 124
imp 159 10
imp 160 10
imp 100 161
imp 162 10
imp 163 10
all 164
imp 165 10
imp 166 10
all 167
imp 168 10
imp 169 10
all 170
imp 171 10
all 172
all 173
* 84 24
= 2 175
* 6 14
s 177
+ 178 2
s 1
* 180 4
s 181
= 179 182
imp 183 10
all 184
imp 185 10
v n5
* 2 182
+ 188 177
= 187 189
imp 190 10
all 191
imp 192 10
imp 193 10
imp 186 194
imp 195 10
imp 176 196
all 197
imp 64 198
imp 30 199
all 200
all 201
imp 202 124
imp 203 10
imp 204 10
imp 100 205
imp 206 10
imp 207 10
all 208
imp 209 10
imp 210 10
all 211
imp 212 10
imp 213 10
all 214
imp 215 10
all 216
s 175
= 2 218
imp 219 196
all 220
imp 64 221
imp 30 222
all 223
all 224
imp 225 124
imp 226 10
imp 227 10
imp 100 228
imp 229 10
imp 230 10
all 231
imp 232 10
imp 233 10
all 234
imp 235 10
imp 236 10
all 237
imp 238 10
all 239
= 25 40
imp 241 10
all 242
imp 243 10
imp 244 199
all 245
all 246
s 187
+ 248 2
s 26
* 250 6
s 251
= 249 252
imp 253 10
all 254
imp 255 10
* 2 252
+ 257 187
= 14 258
imp 259 10
all 260
imp 261 10
imp 262 10
imp 256 263
imp 264 10
imp 265 10
imp 247 266
imp 267 10
imp 268 10
imp 100 269
imp 270 10
imp 271 10
all 272
imp 273 10
imp 274 10
all 275
imp 276 10
* 6 84
s 278
+ 279 2
= 280 106
imp 281 10
all 282
imp 283 10
+ 111 278
= 4 285
imp 286 10
all 287
imp 288 10
imp 289 10
imp 284 290
imp 291 10
imp 64 292
imp 244 293
all 294
all 295
+ 5 2
= 297 252
imp 298 10
all 299
imp 300 10
+ 257 4
= 14 302
imp 303 10
all 304
imp 305 10
imp 306 10
imp 301 307
imp 308 10
imp 309 10
imp 296 310
imp 311 10
imp 312 10
imp 100 313
imp 314 10
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
imp 244 120
all 322
all 323
= 3 252
imp 325 10
all 326
imp 327 10
+ 257 0
= 14 329
imp 330 10
all 331
imp 332 10
imp 333 10
imp 328 334
imp 335 10
imp 336 10
imp 324 337
imp 338 10
imp 339 10
imp 100 340
imp 341 10
imp 342 10
all 343
imp 344 10
imp 345 10
all 346
imp 347 10
* 6 2
= 14 349
imp 348 350
imp 321 351
imp 277 352
all 353
all 354
all 355
all 356
imp 244 222
all 358
all 359
imp 360 310
imp 361 10
imp 362 10
imp 100 363
imp 364 10
imp 365 10
all 366
imp 367 10
imp 368 10
all 369
imp 370 10
* 84 40
s 372
= 25 373
imp 374 10
all 375
imp 376 10
imp 377 120
all 378
all 379
* 84 26
s 381
s 382
* 383 6
s 384
= 3 385
imp 386 10
all 387
imp 388 10
* 2 385
+ 390 0
= 14 391
imp 392 10
all 393
imp 394 10
imp 395 10
imp 389 396
imp 397 10
imp 398 10
imp 380 399
imp 400 10
imp 401 10
imp 100 402
imp 403 10
imp 404 10
all 405
imp 406 10
imp 407 10
all 408
imp 409 10
* 14 6
= 2 411
imp 410 412
imp 371 413
imp 277 414
all 415
all 416
all 417
all 418
s 40
= 25 420
imp 421 10
all 422
imp 423 10
imp 424 199
all 425
all 426
s 250
* 428 6
s 429
= 249 430
imp 431 10
all 432
imp 433 10
* 2 430
+ 435 187
= 14 436
imp 437 10
all 438
imp 439 10
imp 440 10
imp 434 441
imp 442 10
imp 443 10
imp 427 444
imp 445 10
imp 446 10
imp 100 447
imp 448 10
imp 449 10
all 450
imp 451 10
imp 452 10
all 453
imp 454 10
s 373
= 25 456
imp 457 10
all 458
imp 459 10
imp 460 120
all 461
all 462
s 383
* 464 6
s 465
= 3 466
imp 467 10
all 468
imp 469 10
* 2 466
+ 471 0
= 14 472
imp 473 10
all 474
imp 475 10
imp 476 10
imp 470 477
imp 478 10
imp 479 10
imp 463 480
imp 481 10
imp 482 10
imp 100 483
imp 484 10
imp 485 10
all 486
imp 487 10
imp 488 10
all 489
imp 490 10
imp 491 412
imp 371 492
imp 455 493
all 494
all 495
all 496
all 497
* 84 2
= 6 499
imp 500 10
+ 499 83
= 6 502
imp 501 503
imp 504 10
all 505
imp 506 10
all 507
imp 508 10
imp 498 509
imp 510 10
imp 511 10
imp 419 512
imp 513 10
imp 514 10
imp 357 515
imp 516 10
imp 517 10
imp 240 518
imp 519 10
imp 520 10
imp 217 521
imp 522 10
imp 523 10
imp 174 524
imp 525 10
imp 526 10
imp 139 527
imp 528 10
imp 529 10
imp 81 530
imp 531 10"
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
s 51
+ 717 1
* 51 5
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
= 169 0
imp 734 89
all 735
imp 736 89
* 168 5
s 738
+ 739 1
s 168
* 741 112
s 742
= 740 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 738
= 127 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
imp 325 756
imp 737 757
all 758
all 759
imp 733 89
imp 760 761
imp 762 89
imp 763 89
imp 733 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
* 168 690
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n9
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 528
imp 511 789
all 790
all 791
= 169 112
imp 793 89
all 794
imp 795 89
= 364 643
imp 797 89
all 798
imp 799 89
imp 800 89
imp 641 801
imp 802 89
imp 803 528
imp 796 804
imp 792 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
imp 683 757
all 814
all 815
imp 679 89
imp 816 817
imp 818 89
imp 819 89
imp 733 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
s 512
= 169 829
imp 830 89
all 831
imp 832 89
imp 833 757
all 834
all 835
* 561 112
s 837
+ 838 1
s 561
* 840 5
s 841
= 839 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 837
= 17 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 836 856
imp 857 89
imp 858 89
imp 733 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 828 867
all 868
all 869
imp 828 89
all 871
imp 872 89
all 873
* 5 364
s 875
+ 876 1
= 877 743
imp 878 89
all 879
imp 880 89
+ 748 875
= 127 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 881 887
imp 888 89
imp 325 889
imp 737 890
all 891
all 892
imp 893 761
imp 894 89
imp 895 89
imp 733 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
all 904
* 5 519
s 906
+ 907 1
= 908 743
imp 909 89
all 910
imp 911 89
+ 748 906
= 127 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 912 918
imp 919 89
imp 325 920
imp 683 921
all 922
all 923
imp 924 817
imp 925 89
imp 926 89
imp 733 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 833 921
all 936
all 937
* 112 364
s 939
+ 940 1
= 941 842
imp 942 89
all 943
imp 944 89
+ 847 939
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 938 954
imp 955 89
imp 956 89
imp 733 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 935 965
all 966
all 967
all 968
imp 935 89
all 970
imp 971 89
all 972
all 973
* 717 168
= 1 975
* 5 17
s 977
+ 978 1
s 283
* 980 127
s 981
= 979 982
imp 983 89
all 984
imp 985 89
* 1 982
+ 987 977
= 364 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 986 993
imp 994 89
imp 976 995
all 996
imp 325 997
imp 737 998
all 999
all 1000
imp 1001 761
imp 1002 89
imp 1003 89
imp 733 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
= 169 519
imp 1013 89
all 1014
imp 1015 89
imp 1016 998
all 1017
all 1018
* 563 5
s 1020
= 562 1021
imp 1022 89
all 1023
imp 1024 89
* 1 1021
+ 1026 127
= 17 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1025 1032
imp 1033 89
imp 1034 89
imp 1019 1035
imp 1036 89
imp 1037 89
imp 733 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
s 519
= 169 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 998
all 1052
all 1053
* 112 127
s 1055
+ 1056 1
s 563
* 1058 5
s 1059
= 1057 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 1055
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1054 1074
imp 1075 89
imp 1076 89
imp 733 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 976 1085
imp 1046 1086
all 1087
all 1088
all 1089
imp 683 998
all 1091
all 1092
imp 1093 817
imp 1094 89
imp 1095 89
imp 733 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
all 1107
s 975
= 1 1109
imp 1110 995
all 1111
imp 325 1112
imp 737 1113
all 1114
all 1115
imp 1116 761
imp 1117 89
imp 1118 89
imp 733 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1016 1113
all 1128
all 1129
imp 1130 1035
imp 1131 89
imp 1132 89
imp 733 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1051 1113
all 1142
all 1143
imp 1144 1074
imp 1145 89
imp 1146 89
imp 733 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1110 1155
imp 1141 1156
all 1157
all 1158
all 1159
imp 683 1113
all 1161
all 1162
imp 1163 817
imp 1164 89
imp 1165 89
imp 733 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
all 1177
= 665 720
imp 1179 89
all 1180
imp 1181 89
+ 725 112
= 17 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1182 1188
imp 1189 89
imp 1190 89
imp 1001 1191
imp 1192 89
imp 1193 89
imp 733 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
= 1 51
imp 1202 1203
all 1204
* 5 512
s 1206
+ 1207 1
= 1208 743
imp 1209 89
all 1210
imp 1211 89
+ 748 1206
= 127 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1212 1218
imp 1219 89
imp 325 1220
imp 737 1221
all 1222
all 1223
imp 1224 1191
imp 1225 89
imp 1226 89
imp 733 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 1203
all 1236
all 1237
imp 760 1191
imp 1239 89
imp 1240 89
imp 733 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 1203
all 1250
= 562 1060
imp 1252 89
all 1253
imp 1254 89
+ 1065 127
= 17 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 1263 89
imp 1054 1264
imp 1265 89
imp 1266 89
imp 733 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
= 169 690
imp 1276 89
all 1277
imp 1278 89
imp 1279 998
all 1280
all 1281
* 829 5
s 1283
= 665 1284
imp 1285 89
all 1286
imp 1287 89
* 1 1284
+ 1289 112
= 17 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1288 1295
imp 1296 89
imp 1297 89
imp 1282 1298
imp 1299 89
imp 1300 89
imp 733 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
= 17 59
imp 1310 89
imp 1309 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 976 1316
imp 1275 1317
all 1318
all 1319
all 1320
= 665 1021
imp 1322 89
all 1323
imp 1324 89
+ 1026 112
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
imp 1333 89
imp 1019 1334
imp 1335 89
imp 1336 89
imp 733 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 104
imp 1046 1346
all 1347
all 1348
all 1349
+ 563 1
= 1351 1284
imp 1352 89
all 1353
imp 1354 89
+ 1289 364
= 17 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1355 1361
imp 1362 89
imp 1363 89
imp 1282 1364
imp 1365 89
imp 1366 89
imp 733 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
s 690
= 169 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 998
all 1381
all 1382
s 829
* 1384 5
s 1385
= 562 1386
imp 1387 89
all 1388
imp 1389 89
* 1 1386
+ 1391 127
= 17 1392
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1390 1397
imp 1398 89
imp 1399 89
imp 1383 1400
imp 1401 89
imp 1402 89
imp 733 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
* 717 283
= 1 1412
* 1 17
= 5 1414
imp 1413 1415
imp 1411 1416
imp 1375 1417
all 1418
all 1419
all 1420
all 1421
= 665 842
imp 1423 89
all 1424
imp 1425 89
+ 847 112
= 17 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1426 1432
imp 1433 89
imp 1434 89
imp 938 1435
imp 1436 89
imp 1437 89
imp 733 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
* 5 690
s 1447
+ 1448 1
= 1449 743
imp 1450 89
all 1451
imp 1452 89
+ 748 1447
= 127 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1453 1459
imp 1460 89
imp 325 1461
imp 1016 1462
all 1463
all 1464
imp 1465 1334
imp 1466 89
imp 1467 89
imp 733 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
* 1 112
= 5 1477
imp 1478 89
imp 1476 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1446 1484
all 1485
all 1486
all 1487
imp 1465 1035
imp 1489 89
imp 1490 89
imp 733 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1476 104
imp 1499 1500
all 1501
all 1502
all 1503
all 1504
imp 1051 1462
all 1506
all 1507
= 665 1060
imp 1509 89
all 1510
imp 1511 89
+ 1065 112
= 17 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1512 1518
imp 1519 89
imp 1520 89
imp 1508 1521
imp 1522 89
imp 1523 89
imp 733 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
* 5 112
= 1 1533
imp 1532 1534
imp 1499 1535
all 1536
all 1537
all 1538
all 1539
imp 836 1435
imp 1541 89
imp 1542 89
imp 733 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1016 757
all 1552
all 1553
imp 1554 1334
imp 1555 89
imp 1556 89
imp 733 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
* 168 1
= 5 1566
imp 1567 89
imp 1565 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1551 1573
all 1574
all 1575
imp 1554 1035
imp 1577 89
imp 1578 89
imp 733 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1565 104
imp 1587 1588
all 1589
all 1590
all 1591
imp 1051 757
all 1593
all 1594
imp 1595 1521
imp 1596 89
imp 1597 89
imp 733 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
= 1 738
imp 1606 1607
imp 1587 1608
all 1609
all 1610
all 1611
* 5 717
s 1613
+ 1614 1
= 1615 743
imp 1616 89
all 1617
imp 1618 89
+ 748 1613
= 127 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1619 1625
imp 1626 89
imp 325 1627
imp 1279 1628
all 1629
all 1630
= 562 1284
imp 1632 89
all 1633
imp 1634 89
+ 1289 127
= 17 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1635 1641
imp 1642 89
imp 1643 89
imp 1631 1644
imp 1645 89
imp 1646 89
imp 733 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1279 757
all 1656
all 1657
imp 1658 1298
imp 1659 89
imp 1660 89
imp 733 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 1310
imp 1655 1670
imp 1375 1671
all 1672
all 1673
all 1674
all 1675
= 169 51
imp 1677 89
all 1678
imp 1679 89
imp 1680 757
all 1681
all 1682
* 717 5
s 1684
= 718 1685
imp 1686 89
all 1687
imp 1688 89
* 1 1685
+ 1690 51
= 17 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1689 1696
imp 1697 89
imp 1698 89
imp 1683 1699
imp 1700 89
imp 1701 89
imp 733 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
= 665 1685
imp 1711 89
all 1712
imp 1713 89
+ 1690 112
= 17 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
imp 1722 89
imp 1683 1723
imp 1724 89
imp 1725 89
imp 733 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 1203
all 1735
imp 1116 1191
imp 1737 89
imp 1738 89
imp 733 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 1203
all 1748
imp 1144 1264
imp 1750 89
imp 1751 89
imp 733 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1279 1113
all 1761
all 1762
imp 1763 1298
imp 1764 89
imp 1765 89
imp 733 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 1311
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1110 1779
imp 1760 1780
all 1781
all 1782
all 1783
imp 1130 1334
imp 1785 89
imp 1786 89
imp 733 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 104
imp 1141 1796
all 1797
all 1798
all 1799
imp 1763 1364
imp 1801 89
imp 1802 89
imp 733 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1380 1113
all 1812
all 1813
imp 1814 1400
imp 1815 89
imp 1816 89
imp 733 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
s 1412
= 1 1826
imp 1827 1415
imp 1825 1828
imp 1811 1829
all 1830
all 1831
all 1832
all 1833
imp 1763 1644
imp 1835 89
imp 1836 89
imp 733 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
* 717 690
s 1846
= 169 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 757
all 1852
all 1853
* 717 512
s 1855
s 1856
* 1857 5
s 1858
= 665 1859
imp 1860 89
all 1861
imp 1862 89
* 1 1859
+ 1864 112
= 17 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1863 1870
imp 1871 89
imp 1872 89
imp 1854 1873
imp 1874 89
imp 1875 89
imp 733 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
= 1 69
imp 1884 1885
imp 1845 1886
imp 1375 1887
all 1888
all 1889
all 1890
all 1891
= 1351 1386
imp 1893 89
all 1894
imp 1895 89
+ 1391 364
= 17 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1896 1902
imp 1903 89
imp 1904 89
imp 1383 1905
imp 1906 89
imp 1907 89
imp 733 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
s 1847
= 169 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 757
all 1922
all 1923
s 1857
* 1925 5
s 1926
= 665 1927
imp 1928 89
all 1929
imp 1930 89
* 1 1927
+ 1932 112
= 17 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1931 1938
imp 1939 89
imp 1940 89
imp 1924 1941
imp 1942 89
imp 1943 89
imp 733 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 1885
imp 1845 1953
imp 1916 1954
all 1955
all 1956
all 1957
all 1958
+ 69 1
= 1960 112
imp 1961 89
imp 423 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 229 1970
all 1971
all 1972
= 17 0
= 5 0
imp 1974 1975
= 7 127
imp 1977 89
all 1978
imp 1979 89
+ 348 1
= 1981 127
imp 1982 89
imp 1980 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 493 1988
imp 1989 89
imp 1976 1990
imp 1991 89
imp 1964 1992
all 1993
all 1994
all 1995
all 1996
imp 1975 191
imp 225 1967
imp 1999 89
imp 1998 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
all 2005
all 2006
= 1 112
imp 1974 2008
+ 238 5
= 2010 127
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 423 2015
imp 2016 89
imp 493 2017
imp 2018 89
imp 2009 2019
imp 2020 89
imp 1964 2021
all 2022
all 2023
all 2024
all 2025
= 1 17
imp 1975 2027
+ 70 5
= 2029 112
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 379 2034
imp 2035 89
imp 225 2036
imp 2037 89
imp 2028 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
all 2043
all 2044
= 717 0
= 1 5
imp 2046 2047
= 216 717
imp 2049 89
all 2050
imp 2051 89
= 7 717
imp 2053 89
all 2054
imp 2055 89
* 717 1
+ 2057 5
= 2058 17
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2056 2063
imp 2064 89
imp 2052 2065
imp 2066 89
imp 2048 2067
imp 2068 89
imp 192 1203
imp 2069 2070
all 2071
all 2072
= 665 364
imp 2074 89
all 2075
imp 2076 89
* 127 112
+ 2078 17
= 2079 364
imp 2080 89
imp 2077 2081
imp 2082 89
= 7 364
imp 2084 89
all 2085
imp 2086 89
* 127 5
+ 2088 1
= 2089 364
imp 2090 89
imp 2087 2091
imp 2092 89
= 112 5
= 17 1
imp 2095 89
imp 2094 2096
imp 2097 89
imp 2093 2098
imp 2083 2099
all 2100
all 2101
all 2102
all 2103
all 2104
all 2105
imp 2021 1964
imp 1992 2107
imp 493 2108
all 2109
all 2110
all 2111
all 2112
imp 2021 1961
imp 1992 2114
all 2115
all 2116
all 2117
all 2118
= 5 2057
imp 2120 89
+ 2057 51
= 5 2122
imp 2121 2123
imp 2124 89
all 2125
imp 2126 89
all 2127
imp 2128 89
imp 1959 2129
imp 2130 89
imp 2131 89
imp 1892 2132
imp 2133 89
imp 2134 89
imp 1676 2135
imp 2136 89
imp 2137 89
imp 1178 2138
imp 2139 89
imp 2140 89
imp 1108 2141
imp 2142 89
imp 2143 89
imp 974 2144
imp 2145 89
imp 2146 89
imp 874 2147
imp 2148 89
hyp
mp 716 2150 2150
mp 874 2150 2150
mp 974 2150 2150
mp 1108 2150 2150
mp 1178 2150 2150
mp 1676 2150 2150
mp 1892 2150 2150
mp 1959 2150 2150
mp 2128 2158 2150
intro 2159
mp 2131 2157 2160
intro 2161
mp 2134 2156 2162
intro 2163
mp 2137 2155 2164
intro 2165
mp 2140 2154 2166
intro 2167
mp 2143 2153 2168
intro 2169
mp 2146 2152 2170
intro 2171
mp 2149 2151 2172
intro 2173
intro 2174
imp 2046 191
+ 1684 1
= 2177 17
imp 2178 89
imp 2056 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2052 2184
imp 2185 89
imp 2176 2186
imp 2187 89
imp 2188 89
all 2189
spec 2006 1 2150
spec 2005 717 2191
= 17 2057
imp 2193 89
= 17 2122
imp 2194 2195
imp 2196 89
all 2197
imp 2198 89
imp 2046 2027
= 2058 112
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2056 2205
imp 2206 89
imp 2052 2207
imp 2208 89
imp 2200 2209
imp 2210 89
imp 2211 89
all 2212
imp 1975 2008
= 2029 127
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 379 2219
imp 2220 89
imp 225 2221
imp 2222 89
imp 2214 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
spec 2044 5 2150
spec 2228 717 2229
= 112 2057
imp 2231 89
= 112 2122
imp 2232 2233
imp 2234 89
all 2235
imp 2236 89
= 17 1684
imp 2238 89
+ 1684 51
= 17 2240
imp 2239 2241
spec 2235 5 2150
= 112 1
* 717 17
+ 2245 1
+ 2245 51
= 2246 2247
refl 1
law 2249
subst 2047 1 51 2150 2250
refl 2240
law 2252
subst 2248 51 1 2251 2253
+ 2245 5
= 1 2255
imp 2046 1975
= 2246 112
imp 2258 89
imp 2056 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2052 2264
imp 2265 89
imp 2257 2266
imp 2267 89
imp 2046 1974
* 717 112
+ 2270 1
= 2271 127
imp 2272 89
imp 2056 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2052 2278
imp 2279 89
imp 2269 2280
imp 2281 89
imp 2046 2008
= 2058 127
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2056 2288
imp 2289 89
imp 2052 2290
imp 2291 89
imp 2283 2292
imp 2293 89
imp 2294 2258
imp 2282 2295
= 2246 364
imp 2297 89
imp 2056 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2052 2303
imp 2304 89
imp 2257 2305
imp 2306 89
= 1 127
imp 2046 2308
= 2058 364
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2056 2314
imp 2315 89
imp 2052 2316
imp 2317 89
imp 2309 2318
imp 2319 89
= 2177 127
imp 2320 2321
imp 2307 2322
all 2323
= 1981 512
imp 2325 89
imp 1980 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 493 2331
imp 2332 89
imp 1976 2333
imp 2334 89
= 1 364
imp 1974 2336
= 2010 512
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 423 2342
imp 2343 89
imp 493 2344
imp 2345 89
imp 2337 2346
imp 2347 89
= 1960 364
imp 2348 2349
imp 2335 2350
all 2351
all 2352
spec 2118 17 2150
spec 2353 717 2354
spec 2324 5 2355
spec 2296 1 2356
mp 2268 2357 2150
mp 2211 2358 2150
refl 2177
law 2360
subst 2256 2177 17 2359 2361
subst 2244 2177 2240 2254 2362
intro 2363
imp 2294 2070
spec 2072 17 2150
spec 2365 1 2366
mp 2211 2367 2150
= 2246 2245
subst 2047 1 0 2150 2250
+ 2245 0
= 2371 1
+ 5 5
= 1 2245
= 2245 1
+ 51 51
* 2376 5
* 2376 17
= 2378 1
+ 719 719
* 51 17
+ 2381 2381
= 2382 1
+ 5 719
+ 17 2381
= 2385 25
spec 56 5 2150
refl 2384
law 2388
subst 2386 719 5 2387 2389
+ 1 2381
= 2382 2391
refl 2380
law 2393
subst 2392 719 5 2387 2394
subst 2383 2384 2373 2390 2395
* 2376 1
+ 55 55
= 2397 2398
+ 51 5
* 2400 1
+ 55 59
= 2401 2402
all 2403
spec 80 51 2150
spec 2404 51 2405
spec 2399 5 2406
subst 2379 2380 2373 2396 2407
= 2245 1414
= 1 2376
= 2376 1
+ 51 0
s 2412
= 2413 193
add0 51
law 2415
refl 2413
law 2417
subst 2414 2412 51 2416 2418
addS 51 0
law 2420
subst 2411 2413 717 2419 2421
refl 2376
law 2423
subst 2410 2376 717 2422 2424
refl 1684
law 2426
subst 2409 717 2376 2425 2427
subst 2375 2377 2373 2408 2428
subst 2374 1684 2373 2429 2427
+ 2373 0
add0 2373
law 2432
+ 1 0
= 2371 2434
+ 1684 0
refl 2436
law 2437
subst 2435 1684 2373 2429 2438
subst 2372 2431 2373 2433 2439
subst 2372 2373 1684 2430 2440
subst 2369 0 1 2370 2441
subst 2244 2177 1684 2442 2362
mp 2238 2150 2443
intro 2444
mp 192 2368 2445
mp 1203 2364 2446
intro 2447
mp 2242 2243 2448
intro 2449
mp 2237 2150 2450
intro 2451
gen 2452
mp 2213 2230 2453
intro 2454
dne 2455
mp 2199 2150 2456
intro 2457
gen 2458
mp 2190 2192 2459
intro 2460
dne 2461
gen 2462
mp 2128 2175 2463
intro 2464
imp 1974 89
= 112 0
imp 2467 1974
+ 2078 1
= 2469 364
imp 2470 89
imp 2087 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 359 2476
imp 2477 89
imp 2468 2478
imp 2479 89
imp 2467 2308
* 127 1
+ 2482 5
= 2483 364
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 1980 2488
imp 2489 89
imp 359 2490
imp 2491 89
imp 2481 2492
imp 2493 89
imp 2494 1985
imp 2480 2495
imp 359 2496
= 216 364
imp 2498 89
all 2499
imp 2500 89
= 127 0
imp 2502 1975
= 7 512
imp 2504 89
all 2505
imp 2506 89
* 364 17
+ 2508 1
= 2509 512
imp 2510 89
imp 2507 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2501 2516
imp 2517 89
imp 2503 2518
imp 2519 89
imp 2502 2336
* 364 1
+ 2522 5
= 2523 512
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2087 2528
imp 2529 89
imp 2501 2530
imp 2531 89
imp 2521 2532
imp 2533 89
imp 2534 2093
imp 2520 2535
imp 2501 2536
all 2537
= 1981 519
imp 2539 89
imp 1980 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 493 2545
imp 2546 89
imp 1976 2547
imp 2548 89
= 1 512
imp 1974 2550
= 2010 519
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 423 2556
imp 2557 89
imp 493 2558
imp 2559 89
imp 2551 2560
imp 2561 89
= 1960 512
imp 2563 89
imp 423 2564
imp 2565 89
imp 2562 2566
imp 2549 2567
imp 493 2568
all 2569
all 2570
spec 2112 112 2150
spec 2571 17 2572
spec 2538 5 2573
spec 2497 1 2574
= 0 17
imp 2576 89
= 2 112
imp 2578 89
all 2579
imp 2580 89
= 0 1
imp 2582 89
imp 2583 229
imp 97 2584
spec 210 0 2150
spec 2585 17 2586
spec 97 17 2150
mp 2581 2587 2588
refl 0
law 2590
subst 191 0 17 2150 2591
mp 1974 2150 2592
intro 2593
mp 2577 2589 2594
mp 493 2575 2595
mp 1992 2596 2150
mp 2021 2597 2150
mp 1961 2150 2150
intro 2599
intro 2600
mp 1963 2598 2601
intro 2602
dne 2603
mp 1961 2150 2604
intro 2605
= 445 1
mp 2009 2150 2150
intro 2608
intro 2609
mp 2020 2150 2610
intro 2611
dne 2612
mp 1974 2613 2150
spec 3 1 2150
= 445 13
= 348 1
* 0 5
spec 49 5 2150
= 348 1414
refl 69
law 2621
subst 2620 17 0 2150 2622
subst 2617 2618 0 2619 2623
refl 1960
law 2625
subst 2616 69 0 2624 2626
subst 2607 2 1 2615 2627
subst 2607 1 112 2614 2628
mp 1961 2150 2629
intro 2630
mp 2466 2606 2631
intro 2632
dne 2633
intro 2634
intro 2635
gen 2636
gen 2637
gen 2638
gen 2639
mp 2119 2465 2640
intro 2641
mp 1989 2150 2150
intro 2643
intro 2644
mp 1991 2150 2645
intro 2646
dne 2647
mp 493 2648 2150
= 169 127
imp 2650 89
all 2651
imp 2652 89
= 445 127
imp 2654 89
imp 2653 2655
imp 2656 89
+ 2482 17
= 2658 364
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2653 2663
imp 2664 89
imp 2077 2660
imp 2666 89
* 364 127
+ 2668 1
= 2669 512
imp 2670 89
imp 2507 2671
imp 2672 89
= 5 17
imp 2674 89
imp 2244 2675
+ 2078 5
= 2677 364
imp 2678 89
imp 511 2679
imp 2680 89
= 665 512
imp 2682 89
all 2683
imp 2684 89
+ 2668 17
= 2686 512
imp 2687 89
imp 2685 2688
imp 2689 89
* 364 5
+ 2691 1
= 2692 512
imp 2693 89
imp 2507 2694
imp 2695 89
= 127 5
imp 2697 2096
imp 2698 89
imp 2696 2699
imp 2690 2700
= 562 519
imp 2702 89
all 2703
imp 2704 89
* 512 364
+ 2706 112
= 2707 519
imp 2708 89
imp 2705 2709
imp 2710 89
= 7 519
imp 2712 89
all 2713
imp 2714 89
* 512 5
+ 2716 1
= 2717 519
imp 2718 89
imp 2715 2719
imp 2720 89
= 364 5
imp 2244 89
imp 2722 2723
imp 2724 89
imp 2721 2725
imp 2711 2726
all 2727
= 665 690
imp 2729 89
all 2730
imp 2731 89
* 519 512
+ 2733 17
= 2734 690
imp 2735 89
imp 2732 2736
imp 2737 89
= 7 690
imp 2739 89
all 2740
imp 2741 89
* 519 5
+ 2743 1
= 2744 690
imp 2745 89
imp 2742 2746
imp 2747 89
= 512 5
imp 2749 2096
imp 2750 89
imp 2748 2751
imp 2738 2752
all 2753
all 2754
= 665 779
imp 2756 89
all 2757
imp 2758 89
* 690 112
+ 2760 17
= 2761 779
imp 2762 89
imp 2759 2763
imp 2764 89
= 7 779
imp 2766 89
all 2767
imp 2768 89
* 690 5
+ 2770 1
= 2771 779
imp 2772 89
imp 2769 2773
imp 2774 89
imp 2775 2098
imp 2765 2776
all 2777
all 2778
all 2779
v n10
= 2079 2781
imp 2782 89
imp 2077 2783
imp 2784 89
= 2089 2781
imp 2786 89
imp 2087 2787
imp 2788 89
imp 2789 2098
imp 2785 2790
all 2791
all 2792
all 2793
all 2794
spec 2105 364 2150
spec 2795 127 2796
spec 2780 112 2797
spec 2755 5 2798
spec 2728 1 2799
spec 2701 17 2800
mp 2681 2801 2150
mp 2667 2802 2150
mp 2674 2150 2150
intro 2804
intro 2805
mp 2676 2803 2806
intro 2807
dne 2808
subst 2673 5 17 2809 2150
intro 2810
mp 2077 2150 2150
mp 2659 2812 2150
intro 2813
mp 2667 2811 2814
mp 2083 2150 2815
intro 2816
gen 2817
mp 2661 2150 2818
intro 2819
dne 2820
intro 2821
mp 2662 2150 2150
intro 2823
intro 2824
mp 2664 2150 2825
intro 2826
dne 2827
mp 2662 2822 2828
intro 2829
mp 2653 2150 2150
intro 2831
intro 2832
mp 2664 2150 2833
intro 2834
dne 2835
mp 2653 2830 2836
intro 2837
= 5 127
imp 2467 2839
imp 359 2665
imp 2841 89
imp 2840 2842
mp 2841 2150 2150
intro 2844
intro 2845
mp 2843 2150 2846
intro 2847
dne 2848
mp 359 2849 2150
mp 2665 2838 2850
intro 2851
mp 1982 2150 2150
intro 2853
intro 2854
mp 1984 2150 2855
intro 2856
dne 2857
mp 1982 2852 2858
intro 2859
mp 1980 2150 2150
intro 2861
intro 2862
mp 1984 2150 2863
intro 2864
dne 2865
mp 1980 2860 2866
intro 2867
mp 1985 2868 2150
mp 2657 2150 2869
intro 2870
gen 2871
mp 1987 2649 2872
intro 2873
dne 2874
intro 2875
intro 2876
intro 2877
gen 2878
gen 2879
gen 2880
gen 2881
mp 2113 2642 2882
intro 2883
= 364 193
imp 2885 89
all 2886
spec 337 127 2150
= 216 283
imp 2889 89
all 2890
imp 2891 89
= 216 561
imp 2893 89
all 2894
imp 2895 89
= 562 5
imp 2897 89
all 2898
imp 2899 89
imp 2900 229
imp 2896 2901
imp 108 229
imp 225 2903
all 2904
spec 125 51 2150
spec 2905 168 2906
spec 2902 127 2907
imp 97 220
spec 175 0 2150
spec 2909 17 2910
mp 2581 2911 2588
mp 2892 2908 2912
intro 2812
intro 2914
mp 2082 2150 2915
intro 2916
dne 2917
mp 2077 2913 2918
mp 2501 2888 2919
= 127 17
imp 2094 89
imp 2921 2922
imp 2923 89
= 562 6
imp 2925 89
all 2926
imp 2927 89
* 193 127
+ 2929 112
= 2930 512
imp 2931 89
imp 2928 2932
imp 2933 89
* 193 17
+ 2935 5
= 2936 512
imp 2937 89
imp 173 2938
imp 2939 89
= 113 364
imp 2941 89
all 2942
imp 2943 89
+ 364 1
= 2945 112
imp 2946 89
all 2947
imp 2948 89
+ 512 1
= 2950 5
imp 2951 89
all 2952
imp 2953 89
= 8 512
imp 2955 89
all 2956
imp 2957 89
= 364 1
imp 2958 2959
imp 2954 2960
spec 214 127 2150
spec 2961 17 2962
= 665 168
imp 2964 89
all 2965
imp 2966 89
* 6 112
+ 2968 17
= 2969 519
+ 58 127
= 2971 519
imp 2972 363
imp 2970 2973
imp 2967 2974
= 562 283
imp 2976 89
all 2977
imp 2978 89
+ 738 112
= 2980 690
+ 1566 364
= 2982 690
imp 2983 204
imp 2981 2984
imp 2979 2985
all 2986
= 1351 561
imp 2988 89
all 2989
imp 2990 89
* 283 5
+ 2992 127
= 2993 779
= 587 779
imp 2995 204
imp 2994 2996
imp 2991 2997
all 2998
all 2999
= 569 2781
= 572 2781
imp 3002 204
imp 3001 3003
imp 567 3004
all 3005
all 3006
all 3007
v n11
= 569 3009
= 572 3009
imp 3011 204
imp 3010 3012
imp 567 3013
all 3014
all 3015
all 3016
all 3017
spec 581 512 2150
spec 3018 1 3019
spec 3008 5 3020
spec 3000 112 3021
spec 2987 17 3022
spec 2975 127 3023
mp 173 3024 2150
mp 2937 3025 2150
mp 2931 3026 2150
mp 2949 2963 3027
= 1351 168
imp 3029 89
all 3030
imp 3031 89
* 6 364
+ 3033 127
= 3034 519
+ 58 17
= 3036 519
imp 3037 2958
imp 3035 3038
imp 3032 3039
+ 829 1
= 3041 283
imp 3042 89
all 3043
imp 3044 89
+ 738 364
= 3046 690
+ 1566 112
= 3048 690
imp 3049 204
imp 3047 3050
imp 3045 3051
all 3052
+ 1047 1
= 3054 561
imp 3055 89
all 3056
imp 3057 89
+ 2992 512
= 3059 779
imp 3060 2996
imp 3058 3061
all 3062
all 3063
spec 3008 112 3020
spec 3064 5 3065
spec 3053 127 3066
spec 3040 17 3067
mp 2928 3068 2150
mp 2931 3069 2150
mp 2937 3070 2150
mp 2944 3028 3071
mp 2921 2150 3072
+ 2929 5
= 2930 3074
+ 1 127
= 3076 42
imp 3077 2921
+ 1 364
= 3079 13
imp 3080 2722
all 3081
spec 46 112 2150
spec 3082 5 3083
spec 3078 2929 3084
= 3034 1
= 519 1
= 2969 3036
refl 127
law 3089
subst 2336 127 17 3072 3090
refl 2936
law 3092
subst 3088 17 127 3091 3093
= 1 2969
subst 3095 2936 512 2150 3093
subst 3087 2936 3074 3094 3096
subst 3086 512 3074 3097 2150
mp 3075 3085 3098
mp 2094 3073 3099
intro 3100
intro 3101
mp 2937 2150 2150
intro 3103
intro 3104
mp 2939 2150 3105
intro 3106
dne 3107
mp 2937 3102 3108
intro 3109
mp 173 2150 2150
intro 3111
intro 3112
mp 2939 2150 3113
intro 3114
dne 3115
mp 173 3110 3116
intro 3117
= 665 5
imp 3119 89
all 3120
imp 3121 89
+ 1477 17
= 3123 519
imp 3124 89
imp 3122 3125
imp 3126 89
subst 3127 364 193 2150 2150
mp 2940 3118 3128
intro 3129
mp 2931 2150 2150
intro 3131
intro 3132
mp 2933 2150 3133
intro 3134
dne 3135
mp 2931 3130 3136
intro 3137
mp 2928 2150 2150
intro 3139
intro 3140
mp 2933 2150 3141
intro 3142
dne 3143
mp 2928 3138 3144
intro 3145
= 1351 5
imp 3147 89
all 3148
imp 3149 89
* 1 364
+ 3151 127
= 3152 519
imp 3153 89
imp 3150 3154
imp 3155 89
subst 3156 364 193 2150 2150
mp 2934 3146 3157
mp 2924 2150 3158
intro 3159
gen 3160
mp 2887 2920 3161
intro 3162
dne 3163
intro 3164
intro 3165
gen 3166
gen 3167
gen 3168
gen 3169
gen 3170
gen 3171
mp 2106 2884 3172
intro 3173
= 8 51
imp 3175 89
all 3176
imp 3177 89
spec 214 1 2150
spec 213 51 3179
spec 252 1 2150
spec 251 51 3181
mp 2066 2150 2150
intro 3183
intro 3184
mp 2068 2150 3185
intro 3186
dne 3187
spec 220 51 2150
mp 2052 3188 3189
mp 2056 2150 2150
intro 3191
intro 3192
mp 2064 3190 3193
intro 3194
dne 3195
mp 2056 3182 3196
mp 3178 3180 3197
spec 2585 1 2586
spec 97 1 2150
mp 97 3199 3200
subst 191 0 1 2150 2591
mp 191 2150 3202
intro 3203
mp 2583 3201 3204
mp 229 3198 3205
intro 3206
intro 3207
gen 3208
gen 3209
mp 2073 3174 3210
intro 3211
= 1960 127
imp 3213 89
imp 423 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 229 3222
spec 1972 5 2150
spec 3223 1 3224
mp 229 3225 3205
imp 2021 89
all 3227
imp 3228 89
imp 2494 89
all 3230
imp 3231 89
spec 3230 1 2150
imp 1985 2494
imp 2093 2534
all 3235
imp 2566 2562
all 3237
all 3238
spec 2025 112 2150
spec 3239 17 3240
spec 3236 5 3241
spec 3234 1 3242
mp 1964 3243 2150
mp 2021 3233 3244
intro 3245
mp 3232 2150 3246
intro 3247
gen 3248
mp 1966 2150 3249
intro 3250
dne 3251
mp 3229 2150 3252
intro 3253
gen 3254
mp 1969 3226 3255
intro 3256
dne 3257
mp 2043 2150 3258
intro 3259
= 5 5
imp 191 3261
+ 59 17
= 3263 17
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 186 3268
imp 3269 89
imp 229 3270
imp 3271 89
imp 3262 3272
imp 3273 89
spec 2041 5 2150
refl 5
law 3276
intro 3277
mp 3262 2150 3278
imp 229 2583
spec 189 0 2150
spec 3280 1 3281
mp 229 3282 2150
mp 2582 3283 2370
intro 3284
dne 3285
intro 3286
mp 3271 3279 3287
intro 3288
mp 3274 3275 3289
intro 3290
mp 2043 2150 3291
intro 3292
mp 192 3260 3293
intro 3294
dne 3295
gen 3296
gen 3297
mp 2045 3212 3298
intro 3299
spec 3280 17 3281
= 216 168
imp 3302 89
all 3303
imp 3304 89
imp 186 229
imp 3305 3306
spec 2905 193 2906
spec 3307 17 3308
spec 2909 1 2910
mp 97 3310 3200
mp 220 3309 3311
mp 423 2150 2150
intro 3313
intro 3314
mp 1963 2150 3315
intro 3316
dne 3317
mp 423 3312 3318
mp 493 3301 3319
refl 17
law 3321
subst 2008 17 0 2150 3322
mp 2576 3320 3323
intro 3324
dne 3325
intro 3326
mp 2009 2150 3327
mp 423 2150 3318
spec 2012 5 2150
mp 1963 2150 2601
intro 3331
dne 3332
mp 1961 3330 3333
intro 3334
mp 2014 3329 3335
intro 3336
intro 3337
mp 2018 3328 3338
intro 3339
intro 3340
gen 3341
gen 3342
gen 3343
gen 3344
mp 2026 3300 3345
intro 3346
imp 1974 191
+ 148 1
= 3349 127
imp 3350 89
imp 1980 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 493 3356
imp 3357 89
imp 3348 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 2467 191
imp 2093 89
all 3365
imp 3366 89
imp 359 3367
imp 3368 89
imp 3364 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
spec 3372 5 2150
imp 1985 2480
imp 2093 2520
all 3377
imp 2566 2549
all 3379
all 3380
spec 1996 112 2150
spec 3381 17 3382
spec 3378 5 3383
spec 3376 1 3384
mp 1964 3385 2150
mp 1992 3375 3386
intro 3387
mp 3374 2150 3388
intro 3389
gen 3390
mp 1966 2150 3391
intro 3392
dne 3393
mp 3363 2150 3394
intro 3395
gen 3396
mp 1969 3226 3397
intro 3398
dne 3399
mp 2005 2150 3400
intro 3401
= 0 0
imp 191 3403
* 5 0
+ 3405 1
= 3406 17
imp 3407 89
imp 379 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 229 3413
imp 3414 89
imp 3404 3415
imp 3416 89
spec 2003 0 2150
intro 2591
mp 3404 2150 3419
mp 3414 3420 3287
intro 3421
mp 3417 3418 3422
intro 3423
mp 2005 2150 3424
intro 3425
mp 192 3402 3426
intro 3427
dne 3428
gen 3429
gen 3430
mp 2007 3347 3431
intro 3432
mp 1976 2150 3327
spec 1986 1 2150
mp 1964 3435 2150
intro 3436
intro 3437
mp 1989 3434 3438
intro 3439
intro 3440
gen 3441
gen 3442
gen 3443
gen 3444
mp 1997 3433 3445
intro 3446
spec 337 1 2150
mp 229 3448 2150
imp 3356 89
all 3450
imp 3451 89
imp 2349 89
imp 423 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
subst 2027 5 193 2150 3277
= 7 168
imp 3463 89
all 3464
imp 3465 89
+ 1566 5
= 3467 127
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3466 3472
imp 3473 89
imp 3474 89
all 3475
spec 300 1 2150
spec 299 17 3477
= 7 561
imp 3479 89
all 3480
imp 3481 89
+ 2992 1
= 3483 364
imp 3484 89
imp 3482 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
= 7 563
imp 3494 89
all 3495
imp 3496 89
+ 568 1
= 3498 512
imp 3499 89
imp 3497 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
spec 3506 1 2150
imp 586 3469
imp 3510 89
spec 3488 5 2150
mp 586 2150 2150
mp 3468 3513 2150
intro 3514
mp 3511 3512 3515
intro 3516
mp 3490 3509 3517
intro 3518
mp 3508 2150 3519
intro 3520
gen 3521
mp 3470 2150 3522
intro 3523
dne 3524
intro 3525
mp 3471 2150 2150
intro 3527
intro 3528
mp 3473 2150 3529
intro 3530
dne 3531
mp 3471 3526 3532
intro 3533
mp 3466 2150 2150
intro 3535
intro 3536
mp 3473 2150 3537
intro 3538
dne 3539
mp 3466 3534 3540
intro 3541
mp 3474 3542 2150
mp 3493 2150 3543
intro 3544
gen 3545
mp 3476 3478 3546
intro 3547
dne 3548
subst 3461 193 5 3462 3549
mp 3452 2150 3550
intro 3551
gen 3552
mp 196 3449 3553
intro 3554
dne 3555
intro 3556
gen 3557
gen 3558
mp 1973 3447 3559
intro 3560
= 169 779
imp 3562 89
all 3563
imp 3564 89
imp 3565 998
all 3566
all 3567
* 1047 5
s 3569
= 665 3570
imp 3571 89
all 3572
imp 3573 89
* 1 3570
+ 3575 112
= 17 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 3574 3581
imp 3582 89
imp 3583 89
imp 3568 3584
imp 3585 89
imp 3586 89
imp 733 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
spec 1107 112 2150
= 5 348
* 717 2781
s 3600
= 169 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 757
all 3606
all 3607
* 1917 5
s 3609
= 665 3610
imp 3611 89
all 3612
imp 3613 89
* 1 3610
+ 3615 112
= 17 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3614 3621
imp 3622 89
imp 3623 89
imp 3608 3624
imp 3625 89
imp 3626 89
imp 733 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
* 717 127
s 3638
spec 873 3639 2150
= 17 2078
* 717 364
s 3642
s 3643
* 3644 1
= 1858 1
* 3644 1533
* 17 127
* 1857 3648
= 3649 1
* 717 563
* 3651 5
* 3652 112
= 1 2668
* 1 127
* 717 829
* 3656 17
* 3657 127
= 3655 3658
= 3651 3651
s 2781
= 169 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 998
all 3666
all 3667
s 1376
* 3669 5
s 3670
= 3054 3671
imp 3672 89
all 3673
imp 3674 89
* 1 3671
+ 3676 519
= 17 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3675 3682
imp 3683 89
imp 3684 89
imp 3668 3685
imp 3686 89
imp 3687 89
imp 733 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
= 169 2781
imp 3697 89
all 3698
imp 3699 89
imp 3700 998
all 3701
all 3702
* 1376 5
s 3704
= 562 3705
imp 3706 89
all 3707
imp 3708 89
* 1 3705
+ 3710 127
= 17 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3709 3716
imp 3717 89
imp 3718 89
imp 3703 3719
imp 3720 89
imp 3721 89
imp 733 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
= 169 3009
imp 3731 89
all 3732
imp 3733 89
imp 3734 998
all 3735
all 3736
s 779
* 3738 5
s 3739
= 1351 3740
imp 3741 89
all 3742
imp 3743 89
* 1 3740
+ 3745 364
= 17 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3744 3751
imp 3752 89
imp 3753 89
imp 3737 3754
imp 3755 89
imp 3756 89
imp 733 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
s 3009
= 169 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 998
all 3771
all 3772
+ 1376 1
s 3738
* 3775 5
s 3776
= 3774 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 690
= 17 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
imp 3790 89
imp 3773 3791
imp 3792 89
imp 3793 89
imp 733 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
= 1 3656
= 364 1414
imp 3803 3804
imp 3802 3805
imp 3765 3806
v n12
= 169 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 998
all 3813
all 3814
* 3661 5
s 3816
= 3041 3817
imp 3818 89
all 3819
imp 3820 89
* 1 3817
+ 3822 512
= 17 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3821 3828
imp 3829 89
imp 3830 89
imp 3815 3831
imp 3832 89
imp 3833 89
imp 733 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
s 3808
= 169 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 998
all 3848
all 3849
s 3661
* 3851 5
s 3852
= 562 3853
imp 3854 89
all 3855
imp 3856 89
* 1 3853
+ 3858 127
= 17 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3857 3864
imp 3865 89
imp 3866 89
imp 3850 3867
imp 3868 89
imp 3869 89
imp 733 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
* 717 1047
= 1 3879
imp 3880 1478
imp 3878 3881
imp 3842 3882
all 3883
v n13
= 169 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 998
all 3890
all 3891
* 3766 5
s 3893
= 1351 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 364
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
imp 3907 89
imp 3892 3908
imp 3909 89
imp 3910 89
imp 733 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
s 3885
= 169 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 998
all 3925
all 3926
s 3766
* 3928 5
s 3929
= 562 3930
imp 3931 89
all 3932
imp 3933 89
* 1 3930
+ 3935 127
= 17 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3934 3941
imp 3942 89
imp 3943 89
imp 3927 3944
imp 3945 89
imp 3946 89
imp 733 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
* 717 1376
= 1 3956
imp 3957 1415
imp 3955 3958
imp 3919 3959
all 3960
all 3961
spec 1421 364 2150
spec 3962 5 3963
spec 3884 127 3964
spec 3807 3651 3965
mp 3730 3966 2150
mp 3696 3967 2150
refl 3651
law 3969
mp 3660 3968 3970
subst 2336 127 3652 3971 3090
refl 3653
law 3973
subst 3659 3652 127 3972 3974
refl 2078
law 3976
subst 3654 2078 3653 3975 3977
* 5 939
+ 3979 3979
+ 1533 3980
+ 1533 3981
= 1 3658
= 3658 1
+ 875 875
+ 5 3985
+ 5 3986
* 3987 112
* 17 512
+ 3989 3989
+ 17 3990
+ 17 3991
* 3992 127
= 3993 1
* 3986 112
+ 1533 3995
* 3991 127
+ 3648 3997
+ 3648 1
= 3998 3999
= 3997 1
* 3985 112
+ 1533 4002
* 3990 127
+ 3648 4004
= 4005 3999
= 4004 1
* 875 112
+ 4008 4008
* 3989 127
+ 4010 4010
= 4011 1
+ 3979 4008
* 127 512
* 17 4014
+ 4015 4010
+ 4015 1
= 4016 4017
= 4010 1
* 364 112
* 5 4020
* 512 127
* 17 4022
= 4023 70
* 512 1
* 1 512
= 4025 4026
spec 66 364 2150
spec 4027 112 4028
refl 4021
law 4030
subst 4024 4020 939 4029 4031
* 3989 1
* 17 4025
= 4033 4034
* 148 1
* 112 59
= 4036 4037
all 4038
spec 86 5 2150
spec 4039 364 4040
spec 4035 112 4041
subst 4019 4021 3979 4032 4042
refl 4013
law 4044
subst 4018 4008 3979 4043 4045
+ 1 4010
= 4011 4047
refl 4009
law 4049
subst 4048 4008 3979 4043 4050
subst 4012 4013 3980 4046 4051
* 3990 1
+ 4033 4033
= 4053 4054
* 112 519
+ 4056 5
* 4057 1
* 4056 1
+ 4059 59
= 4058 4060
all 4061
spec 80 875 2150
spec 4062 875 4063
spec 4055 112 4064
subst 4007 4009 3980 4052 4065
refl 4003
law 4067
subst 4006 4002 3980 4066 4068
* 3991 1
+ 70 4053
= 4070 4071
* 135 1
+ 238 59
= 4073 4074
all 4075
spec 80 5 2150
spec 4076 3985 4077
spec 4072 112 4078
subst 4001 4003 3981 4069 4079
refl 3996
law 4081
subst 4000 3995 3981 4080 4082
* 3992 1
+ 70 4070
= 4084 4085
spec 4076 3986 4077
spec 4086 112 4087
subst 3994 3996 3982 4083 4088
= 3658 3655
= 3657 1
+ 364 364
+ 51 4092
+ 51 4093
* 4094 5
+ 512 512
+ 51 4096
+ 51 4097
* 4098 17
= 4099 1
* 4093 5
+ 719 4101
* 4097 17
+ 2381 4103
= 4104 1
+ 5 4101
+ 17 4103
= 4107 25
= 4103 1
* 4092 5
+ 719 4110
* 4096 17
+ 2381 4112
= 4113 1
+ 5 4110
+ 17 4112
= 4116 25
= 4112 1
+ 2691 2691
* 512 17
+ 4120 4120
= 4121 1
+ 875 2691
+ 3989 4120
+ 3989 1
= 4124 4125
spec 4027 5 4028
refl 4123
law 4128
subst 4126 2691 875 4127 4129
+ 1 4120
= 4121 4131
refl 4119
law 4133
subst 4132 2691 875 4127 4134
subst 4122 4123 3985 4130 4135
* 4096 1
+ 4025 4025
= 4137 4138
+ 519 5
* 4140 1
* 519 1
+ 4142 59
= 4141 4143
all 4144
spec 80 364 2150
spec 4145 364 4146
spec 4139 5 4147
subst 4118 4119 3985 4136 4148
refl 4115
law 4150
subst 4117 4110 3985 4149 4151
+ 1 4112
= 4113 4153
refl 4111
law 4155
subst 4154 719 5 2387 4156
subst 4114 4115 3986 4152 4157
* 4097 1
+ 55 4137
= 4159 4160
spec 2404 4092 2405
spec 4161 5 4162
subst 4109 4111 3986 4158 4163
refl 4106
law 4165
subst 4108 4101 3986 4164 4166
+ 1 4103
= 4104 4168
refl 4102
law 4170
subst 4169 719 5 2387 4171
subst 4105 4106 3987 4167 4172
* 4098 1
+ 55 4159
= 4174 4175
spec 2404 4093 2405
spec 4176 5 4177
subst 4100 4102 3987 4173 4178
= 3657 1414
= 3656 1
+ 51 364
* 2376 4182
+ 51 512
* 2376 4184
= 4185 1
+ 4182 4182
+ 4184 4184
= 4188 1
+ 364 4182
+ 51 4190
+ 512 4184
+ 51 4192
= 4193 216
+ 512 216
+ 51 2950
= 4195 4196
+ 519 8
+ 519 1
+ 5 4199
= 4198 4200
all 4201
spec 34 364 2150
spec 4202 51 4203
spec 4197 364 4204
refl 4191
law 4206
subst 4194 4190 4093 4205 4207
+ 4184 1
= 4209 4196
+ 2400 1
+ 51 8
= 4211 4212
all 4213
spec 23 51 2150
spec 4214 364 4215
spec 4210 4182 4216
subst 4189 4191 4094 4208 4217
* 51 4182
+ 4219 4219
* 51 4184
+ 4221 4221
= 4222 1
+ 4182 4219
+ 4184 4221
= 4225 4209
= 4221 1
* 51 51
* 51 364
+ 4228 4229
* 51 512
+ 4228 4231
= 4232 1
+ 51 4229
+ 51 4231
= 4235 216
spec 56 364 2150
refl 4234
law 4238
subst 4236 4229 364 4237 4239
+ 1 4231
= 4232 4241
spec 56 51 2150
refl 4230
law 4244
subst 4242 4228 51 4243 4245
subst 4233 4234 4182 4240 4246
* 51 216
+ 4228 55
= 4248 4249
* 51 8
+ 719 55
= 4251 4252
all 4253
spec 74 51 2150
spec 4254 51 4255
spec 4250 364 4256
subst 4227 4230 4182 4247 4257
refl 4224
law 4259
subst 4226 4219 4182 4258 4260
+ 1 4221
= 4222 4262
refl 4220
law 4264
subst 4263 4219 4182 4258 4265
subst 4223 4224 4187 4261 4266
spec 2399 4182 2406
subst 4186 4220 4187 4267 4268
subst 4186 4187 4094 4218 4269
* 2376 563
* 2376 829
= 4272 2397
= 829 1
+ 364 51
+ 1 512
= 2950 4276
spec 15 364 2150
spec 4277 51 4278
+ 512 51
= 1 4280
= 4280 1
+ 364 0
s 4283
+ 512 0
s 4285
= 4286 193
add0 364
law 4288
refl 4284
law 4290
subst 4287 4283 364 4289 4291
addS 364 0
law 4293
subst 4282 4284 563 4292 4294
refl 4275
law 4296
subst 4281 4275 563 4295 4297
subst 4274 4275 4182 4279 4298
refl 4271
law 4300
subst 4273 563 4182 4299 4301
* 1 829
= 3656 4303
subst 4304 717 2376 2425 3970
subst 4181 4271 4183 4302 4305
subst 4181 4183 4094 4270 4306
refl 3652
law 4308
subst 4180 3651 4094 4307 4309
subst 4091 4095 3987 4179 4310
subst 4090 3652 3987 4311 3974
subst 3984 3988 3982 4089 4312
subst 3983 3653 3982 4313 3974
* 4094 1533
* 4098 3648
= 4316 1
* 51 1533
* 4093 1533
+ 4318 4319
* 51 3648
* 4097 3648
+ 4321 4322
= 4323 1
+ 1533 4319
+ 3648 4322
= 4326 3999
= 4322 1
* 4092 1533
+ 4318 4329
* 4096 3648
+ 4321 4331
= 4332 1
+ 1533 4329
+ 3648 4331
= 4335 3999
= 4331 1
* 364 1533
+ 4338 4338
* 512 3648
+ 4340 4340
= 4341 1
+ 3979 4338
+ 4015 4340
= 4344 4017
= 4340 1
* 2691 112
* 4120 127
= 4348 3655
refl 4347
law 4350
subst 4349 2691 875 4127 4351
= 1 4348
* 4120 1
* 512 70
= 4354 4355
* 2743 1
* 519 59
= 4357 4358
all 4359
spec 86 364 2150
spec 4360 5 4361
spec 4356 112 4362
subst 4353 4347 4338 4363 4351
subst 4346 4347 4008 4352 4364
subst 4346 4008 4021 4042 4365
subst 4346 4021 3979 4032 4366
refl 4343
law 4368
subst 4345 4338 3979 4367 4369
+ 1 4340
= 4341 4371
refl 4339
law 4373
subst 4372 4338 3979 4367 4374
subst 4342 4343 3980 4370 4375
spec 4139 1533 4147
subst 4337 4339 3980 4376 4377
refl 4334
law 4379
subst 4336 4329 3980 4378 4380
+ 1 4331
= 4332 4382
spec 56 1533 2150
refl 4330
law 4385
subst 4383 4318 1533 4384 4386
subst 4333 4334 3981 4381 4387
spec 4161 1533 4162
subst 4328 4330 3981 4388 4389
refl 4325
law 4391
subst 4327 4319 3981 4390 4392
+ 1 4322
= 4323 4394
refl 4320
law 4396
subst 4395 4318 1533 4384 4397
subst 4324 4325 3982 4393 4398
spec 4176 1533 4177
subst 4317 4320 3982 4399 4400
* 1 3648
= 3649 4402
= 1857 1
+ 4093 51
+ 4097 51
= 4406 1
+ 4092 51
+ 51 4408
+ 4096 51
+ 51 4410
= 4411 216
= 4410 1
+ 364 4275
+ 512 4280
= 4415 2950
refl 4414
law 4417
subst 4416 4275 4182 4279 4418
+ 4096 1
+ 512 2950
= 4420 4421
+ 4140 1
= 4423 4198
all 4424
spec 23 364 2150
spec 4425 364 4426
spec 4422 51 4427
subst 4413 4414 4190 4419 4428
subst 4413 4190 4093 4205 4429
refl 4409
law 4431
subst 4412 4408 4093 4430 4432
+ 4097 1
+ 51 4420
= 4434 4435
spec 4214 4092 4215
spec 4436 51 4437
subst 4407 4409 4094 4433 4438
s 4093
= 1 4406
+ 4093 0
s 4442
+ 4097 0
s 4444
= 4445 193
add0 4093
law 4447
refl 4443
law 4449
subst 4446 4442 4093 4448 4450
addS 4093 0
law 4452
subst 4407 4443 4440 4451 4453
refl 4405
law 4455
subst 4441 4405 4440 4454 4456
= 1857 193
= 1856 1
s 4092
= 1 4410
+ 4092 0
s 4462
+ 4096 0
s 4464
= 4465 193
add0 4092
law 4467
refl 4463
law 4469
subst 4466 4462 4092 4468 4470
addS 4092 0
law 4472
subst 4413 4463 4460 4471 4473
refl 4408
law 4475
subst 4461 4408 4460 4474 4476
= 1856 193
= 1855 1
* 2376 364
* 2376 512
= 4481 1
+ 4229 4229
+ 4231 4231
= 4484 1
+ 364 4229
+ 512 4231
= 4487 2950
refl 4486
law 4489
subst 4488 4229 364 4237 4490
= 4484 4241
refl 4483
law 4493
subst 4492 4229 364 4237 4494
subst 4485 4486 4092 4491 4495
spec 2399 364 2406
subst 4482 4483 4092 4496 4497
= 1855 4026
refl 3642
law 4500
subst 4499 717 2376 2425 4501
subst 4479 4480 4092 4498 4502
refl 3643
law 4504
subst 4478 3642 4092 4503 4505
subst 4459 4460 4408 4477 4506
subst 4459 4408 4093 4430 4507
refl 3644
law 4509
subst 4458 3643 4093 4508 4510
subst 4404 4440 4405 4457 4511
subst 4404 4405 4094 4439 4512
refl 3647
law 4514
subst 4403 3644 4094 4513 4515
subst 3650 4315 3982 4401 4516
subst 3650 3982 3653 4314 4517
subst 3650 3653 2078 3978 4518
* 1857 1
= 4520 3649
imp 3700 1113
all 4522
all 4523
= 3041 3705
imp 4525 89
all 4526
imp 4527 89
+ 3710 512
= 17 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4528 4534
imp 4535 89
imp 4536 89
imp 4524 4537
imp 4538 89
imp 4539 89
imp 733 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 3734 1113
all 4549
all 4550
= 3054 3740
imp 4552 89
all 4553
imp 4554 89
+ 3745 519
= 17 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4555 4561
imp 4562 89
imp 4563 89
imp 4551 4564
imp 4565 89
imp 4566 89
imp 733 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
* 717 3009
s 4576
= 169 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 757
all 4582
all 4583
* 717 779
s 4585
s 4586
* 4587 5
s 4588
= 665 4589
imp 4590 89
all 4591
imp 4592 89
* 1 4589
+ 4594 112
= 17 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4593 4600
imp 4601 89
imp 4602 89
imp 4584 4603
imp 4604 89
imp 4605 89
imp 733 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
= 1 3648
imp 4614 4615
imp 4575 4616
imp 3765 4617
imp 3812 1113
all 4619
all 4620
= 562 3817
imp 4622 89
all 4623
imp 4624 89
+ 3822 127
= 17 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4625 4631
imp 4632 89
imp 4633 89
imp 4621 4634
imp 4635 89
imp 4636 89
imp 733 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
* 717 3808
s 4646
= 169 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 757
all 4652
all 4653
s 3601
* 4655 5
s 4656
= 665 4657
imp 4658 89
all 4659
imp 4660 89
* 1 4657
+ 4662 112
= 17 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4661 4668
imp 4669 89
imp 4670 89
imp 4654 4671
imp 4672 89
imp 4673 89
imp 733 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
= 1 148
imp 4682 4683
imp 4645 4684
imp 3842 4685
all 4686
imp 3889 1113
all 4688
all 4689
= 562 3894
imp 4691 89
all 4692
imp 4693 89
+ 3899 127
= 17 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4694 4700
imp 4701 89
imp 4702 89
imp 4690 4703
imp 4704 89
imp 4705 89
imp 733 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
* 717 3885
s 4715
= 169 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 757
all 4721
all 4722
s 4577
* 4724 5
s 4725
= 665 4726
imp 4727 89
all 4728
imp 4729 89
* 1 4726
+ 4731 112
= 17 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4730 4737
imp 4738 89
imp 4739 89
imp 4723 4740
imp 4741 89
imp 4742 89
imp 733 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 1885
imp 4714 4752
imp 3919 4753
all 4754
all 4755
spec 1891 364 2150
spec 4756 5 4757
spec 4687 112 4758
spec 4618 1 4759
mp 3730 4760 2150
mp 4548 4761 2150
mp 3635 4762 2150
subst 2047 1 1533 4763 2250
subst 4521 1533 1 4764 4515
subst 3646 3647 2078 4519 4765
= 169 4655
imp 4767 89
all 4768
imp 4769 89
imp 4770 757
all 4771
all 4772
s 1917
* 4774 5
s 4775
= 1351 4776
imp 4777 89
all 4778
imp 4779 89
* 1 4776
+ 4781 364
= 17 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 4780 4787
imp 4788 89
imp 4789 89
imp 4773 4790
imp 4791 89
imp 4792 89
imp 733 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
= 562 4589
imp 4802 89
all 4803
imp 4804 89
+ 4594 127
= 17 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4805 4811
imp 4812 89
imp 4813 89
imp 4584 4814
imp 4815 89
imp 4816 89
imp 733 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
= 169 4724
imp 4826 89
all 4827
imp 4828 89
imp 4829 757
all 4830
all 4831
s 4587
* 4833 5
s 4834
= 665 4835
imp 4836 89
all 4837
imp 4838 89
* 1 4835
+ 4840 112
= 17 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4839 4846
imp 4847 89
imp 4848 89
imp 4832 4849
imp 4850 89
imp 4851 89
imp 733 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
= 1 1858
imp 4860 4861
imp 4825 4862
= 562 4657
imp 4864 89
all 4865
imp 4866 89
+ 4662 127
= 17 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4867 4873
imp 4874 89
imp 4875 89
imp 4654 4876
imp 4877 89
imp 4878 89
imp 733 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
s 4647
= 169 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 757
all 4893
all 4894
s 4655
* 4896 5
s 4897
= 665 4898
imp 4899 89
all 4900
imp 4901 89
* 1 4898
+ 4903 112
= 17 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4902 4909
imp 4910 89
imp 4911 89
imp 4895 4912
imp 4913 89
imp 4914 89
imp 733 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
* 717 519
s 4924
s 4925
* 4926 5
= 1 4927
imp 4923 4928
imp 4887 4929
all 4930
spec 1611 3643 2150
spec 4931 1 4932
spec 4863 17 4933
mp 3635 4934 2150
mp 4801 4935 2150
subst 2244 3645 2078 4766 4936
mp 3641 2150 4937
intro 4938
gen 4939
mp 3637 3640 4940
intro 4941
dne 4942
mp 3599 2150 4943
intro 4944
gen 4945
mp 3597 3598 4946
intro 4947
dne 4948
intro 4949
intro 4950
intro 4951
gen 4952
gen 4953
gen 4954
gen 4955
mp 1959 3561 4956
intro 4957
s 3956
= 169 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 757
all 4964
all 4965
s 3656
s 4967
* 4968 5
s 4969
= 665 4970
imp 4971 89
all 4972
imp 4973 89
* 1 4970
+ 4975 112
= 17 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4974 4981
imp 4982 89
imp 4983 89
imp 4966 4984
imp 4985 89
imp 4986 89
imp 733 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 1885
imp 1825 4996
imp 1916 4997
all 4998
all 4999
all 5000
imp 1891 5001
all 5002
= 1351 720
imp 5004 89
all 5005
imp 5006 89
+ 725 364
= 17 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5007 5013
imp 5014 89
imp 5015 89
imp 1001 5016
imp 5017 89
imp 5018 89
imp 733 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
= 562 720
imp 5028 89
all 5029
imp 5030 89
+ 725 127
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5031 5037
imp 5038 89
imp 5039 89
imp 1116 5040
imp 5041 89
imp 5042 89
imp 733 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
* 717 0
s 5052
= 169 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 757
all 5058
all 5059
s 5053
* 5061 5
s 5062
= 665 5063
imp 5064 89
all 5065
imp 5066 89
* 1 5063
+ 5068 112
= 17 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5067 5074
imp 5075 89
imp 5076 89
imp 5060 5077
imp 5078 89
imp 5079 89
imp 733 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 1885
imp 5051 5089
imp 5027 5090
all 5091
all 5092
all 5093
ind 1891
= 1 348
= 1414 51
spec 1204 17 2150
mp 5027 5098 2150
subst 2008 17 51 5099 3322
= 55 51
spec 1748 5 2150
mp 5051 5102 2150
subst 2027 5 51 5103 3277
subst 5101 51 5 5104 4243
subst 5097 51 17 5100 5105
subst 5096 69 51 5106 2622
spec 1735 1 2150
imp 511 757
all 5109
all 5110
s 2992
= 562 5112
imp 5113 89
all 5114
imp 5115 89
* 1 5112
+ 5117 127
= 17 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5116 5123
imp 5124 89
imp 5125 89
imp 5111 5126
imp 5127 89
imp 5128 89
imp 733 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
= 5053 193
= 5052 1
* 2376 0
mul0 2376
law 5141
* 1 0
= 5052 5143
refl 5052
law 5145
subst 5144 717 2376 2425 5146
subst 5139 5140 0 5142 5147
refl 5053
law 5149
subst 5138 5052 0 5148 5150
subst 5137 5053 51 5151 2150
mp 1734 5108 5152
subst 104 51 69 5107 5153
intro 5154
intro 5155
intro 5156
gen 5157
gen 5158
gen 5159
mp 5094 5095 5160
= 665 3705
imp 5162 89
all 5163
imp 5164 89
+ 3710 112
= 17 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5165 5171
imp 5172 89
imp 5173 89
imp 4524 5174
imp 5175 89
imp 5176 89
imp 733 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
spec 1177 127 2150
imp 4614 89
all 5189
spec 873 3643 2150
= 112 2668
imp 4923 89
all 5193
spec 873 1857 2150
= 127 2706
s 4926
* 5197 1
= 4775 1
* 5197 4927
* 1917 17
* 4774 5201
= 5202 1
* 4926 348
* 5197 5204
* 1917 2078
* 4774 5206
= 5207 1
* 3879 112
s 3879
* 5210 17
* 5209 5211
= 1 2733
* 3956 127
* 4959 112
* 5214 5215
= 4026 5216
= 1 519
= 3879 3879
+ 3738 1
= 5220 3853
imp 5221 89
all 5222
imp 5223 89
+ 3858 779
= 17 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5224 5230
imp 5231 89
imp 5232 89
imp 3850 5233
imp 5234 89
imp 5235 89
imp 733 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
= 3054 3894
imp 5245 89
all 5246
imp 5247 89
+ 3899 519
= 17 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5248 5254
imp 5255 89
imp 5256 89
imp 3892 5257
imp 5258 89
imp 5259 89
imp 733 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
+ 3661 1
= 5269 3930
imp 5270 89
all 5271
imp 5272 89
+ 3935 2781
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
imp 5281 89
imp 3927 5282
imp 5283 89
imp 5284 89
imp 733 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
= 519 3655
imp 3957 5294
imp 5293 5295
imp 5268 5296
v n14
= 169 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 998
all 5303
all 5304
* 3843 5
s 5306
= 3774 5307
imp 5308 89
all 5309
imp 5310 89
* 1 5307
+ 5312 690
= 17 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5311 5318
imp 5319 89
imp 5320 89
imp 5305 5321
imp 5322 89
imp 5323 89
imp 733 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
s 5298
= 169 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 998
all 5338
all 5339
s 3843
* 5341 5
s 5342
= 562 5343
imp 5344 89
all 5345
imp 5346 89
* 1 5343
+ 5348 127
= 17 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5347 5354
imp 5355 89
imp 5356 89
imp 5340 5357
imp 5358 89
imp 5359 89
imp 733 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
* 717 3738
= 1 5369
= 5 3151
imp 5370 5371
imp 5368 5372
imp 5332 5373
all 5374
v n15
= 169 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 998
all 5381
all 5382
* 3920 5
s 5384
= 1351 5385
imp 5386 89
all 5387
imp 5388 89
* 1 5385
+ 5390 364
= 17 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5389 5396
imp 5397 89
imp 5398 89
imp 5383 5399
imp 5400 89
imp 5401 89
imp 733 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
s 5376
= 169 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 998
all 5416
all 5417
s 3920
* 5419 5
s 5420
= 562 5421
imp 5422 89
all 5423
imp 5424 89
* 1 5421
+ 5426 127
= 17 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5425 5432
imp 5433 89
imp 5434 89
imp 5418 5435
imp 5436 89
imp 5437 89
imp 733 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
* 717 3661
= 1 5447
imp 5448 1415
imp 5446 5449
imp 5410 5450
all 5451
all 5452
spec 1421 519 2150
spec 5453 112 5454
spec 5375 512 5455
spec 5297 3879 5456
mp 3842 5457 2150
mp 5244 5458 2150
refl 3879
law 5460
mp 5219 5459 5461
refl 512
law 5463
subst 5218 512 5209 5462 5464
* 5214 1
= 5466 5216
= 5210 5210
imp 3847 1113
all 5469
all 5470
= 3774 3853
imp 5472 89
all 5473
imp 5474 89
+ 3858 690
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5475 5481
imp 5482 89
imp 5483 89
imp 5471 5484
imp 5485 89
imp 5486 89
imp 733 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
= 1351 3817
imp 5496 89
all 5497
imp 5498 89
+ 3822 364
= 17 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
imp 5507 89
imp 4621 5508
imp 5509 89
imp 5510 89
imp 733 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
= 3041 3894
imp 5520 89
all 5521
imp 5522 89
+ 3899 512
= 17 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5523 5529
imp 5530 89
imp 5531 89
imp 4690 5532
imp 5533 89
imp 5534 89
imp 733 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 3924 1113
all 5544
all 5545
= 5220 3930
imp 5547 89
all 5548
imp 5549 89
+ 3935 779
= 17 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5558 89
imp 5546 5559
imp 5560 89
imp 5561 89
imp 733 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
= 1 4959
= 512 1477
imp 5571 5572
imp 5570 5573
imp 5543 5574
imp 5302 1113
all 5576
all 5577
= 3054 5307
imp 5579 89
all 5580
imp 5581 89
+ 5312 519
= 17 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5582 5588
imp 5589 89
imp 5590 89
imp 5578 5591
imp 5592 89
imp 5593 89
imp 733 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5337 1113
all 5603
all 5604
imp 5605 5357
imp 5606 89
imp 5607 89
imp 733 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
s 5369
= 1 5617
= 5 3655
imp 5618 5619
imp 5616 5620
imp 5602 5621
all 5622
imp 5380 1113
all 5624
all 5625
imp 5626 5399
imp 5627 89
imp 5628 89
imp 733 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5415 1113
all 5638
all 5639
imp 5640 5435
imp 5641 89
imp 5642 89
imp 733 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
s 5447
= 1 5652
imp 5653 1415
imp 5651 5654
imp 5637 5655
all 5656
all 5657
spec 1833 519 2150
spec 5658 17 5659
spec 5623 364 5660
spec 5575 5210 5661
mp 5519 5662 2150
mp 5495 5663 2150
refl 5210
law 5665
mp 5468 5664 5666
refl 364
law 5668
subst 2550 364 5211 5667 5669
refl 5212
law 5671
subst 5467 5211 364 5670 5672
subst 5217 5209 512 5465 5673
refl 2706
law 5675
subst 5213 2706 5212 5674 5676
* 17 112
* 17 4056
* 519 519
* 112 5680
* 17 5681
+ 5682 5682
+ 5682 5683
+ 5682 5684
+ 5679 5685
+ 5679 5686
+ 5679 5687
+ 5679 5688
+ 5679 5689
+ 5679 5690
+ 5679 5691
+ 5679 5692
+ 5679 5693
+ 5679 5694
+ 5678 5695
+ 5678 5696
+ 5678 5697
+ 5678 5698
+ 5678 5699
+ 5678 5700
= 1 5216
= 5216 1
+ 4056 4056
+ 112 5704
+ 112 5705
* 17 519
+ 5707 5707
+ 17 5708
+ 17 5709
+ 17 5710
* 5706 5711
* 127 690
+ 5713 5713
+ 127 5714
+ 127 5715
* 112 690
+ 5717 5717
+ 112 5718
+ 112 5719
+ 112 5720
* 5716 5721
= 5722 1
+ 5679 5679
+ 5678 5724
+ 5678 5725
+ 5678 5726
+ 5678 5693
+ 5678 5728
+ 5678 5729
+ 5727 5730
* 112 5713
+ 5732 5732
+ 1055 5733
+ 1055 5734
+ 1055 5735
* 690 690
* 127 5737
* 112 5738
+ 5739 5739
+ 5739 5740
+ 5739 5741
+ 5732 5742
+ 5732 5743
+ 5732 5744
+ 5732 5745
+ 5732 5746
+ 5732 5747
+ 5732 5748
+ 5732 5749
+ 1055 5750
+ 1055 5751
+ 1055 5752
+ 5736 5753
= 5754 1
+ 5726 5730
+ 5678 5756
+ 5735 5753
+ 1055 5758
+ 1055 1
= 5759 5760
= 5758 1
+ 5725 5730
+ 5678 5763
+ 5734 5753
+ 1055 5765
= 5766 5760
= 5765 1
+ 5724 5730
+ 5678 5769
+ 5733 5753
+ 1055 5771
= 5772 5760
= 5771 1
+ 5678 5694
+ 5678 5775
+ 5678 5776
+ 5679 5777
+ 5732 5750
+ 1055 5779
+ 1055 5780
+ 1055 5781
+ 5732 5782
= 5783 1
+ 5679 5776
+ 5678 5785
+ 5732 5781
+ 1055 5787
= 5788 5760
= 5787 1
+ 5679 5775
+ 5678 5791
+ 5732 5780
+ 1055 5793
= 5794 5760
+ 5732 5760
+ 5732 1
+ 1055 5797
= 5796 5798
* 364 779
* 127 5800
+ 5801 8
+ 5801 1
+ 5 5803
= 5802 5804
all 5805
spec 34 5679 2150
spec 5806 5678 5807
spec 5799 5694 5808
refl 5792
law 5810
subst 5795 5791 5696 5809 5811
spec 5799 5775 5808
subst 5790 5792 5697 5812 5813
refl 5786
law 5815
subst 5789 5785 5697 5814 5816
spec 5799 5776 5808
subst 5784 5786 5698 5817 5818
+ 5679 5730
+ 5679 5820
+ 5732 5753
+ 5732 5822
= 5823 5797
= 5822 1
+ 5679 5729
+ 5678 5826
+ 5732 5752
+ 1055 5828
= 5829 5760
= 5828 1
+ 5679 5728
+ 5678 5832
+ 5732 5751
+ 1055 5834
= 5835 5760
spec 5799 5693 5808
refl 5833
law 5838
subst 5836 5832 5775 5837 5839
spec 5799 5728 5808
subst 5831 5833 5776 5840 5841
refl 5827
law 5843
subst 5830 5826 5776 5842 5844
spec 5799 5729 5808
subst 5825 5827 5777 5845 5846
refl 5821
law 5848
subst 5824 5820 5777 5847 5849
+ 5733 1
+ 5732 5797
= 5851 5852
+ 5801 5
+ 5854 1
= 5855 5802
all 5856
spec 23 5679 2150
spec 5857 5679 5858
spec 5853 5730 5859
subst 5774 5821 5778 5850 5860
subst 5774 5778 5698 5819 5861
refl 5770
law 5863
subst 5773 5769 5698 5862 5864
+ 5734 1
+ 1055 5851
= 5866 5867
* 127 364
+ 5869 5
+ 5870 1
+ 5869 8
= 5871 5872
all 5873
spec 23 5678 2150
spec 5874 5724 5875
spec 5868 5730 5876
subst 5768 5770 5699 5865 5877
refl 5764
law 5879
subst 5767 5763 5699 5878 5880
+ 5735 1
+ 1055 5866
= 5882 5883
spec 5874 5725 5875
spec 5884 5730 5885
subst 5762 5764 5700 5881 5886
refl 5757
law 5888
subst 5761 5756 5700 5887 5889
+ 5736 1
+ 1055 5882
= 5891 5892
spec 5874 5726 5875
spec 5893 5730 5894
subst 5755 5757 5701 5890 5895
* 112 5711
* 5705 5711
+ 5897 5898
* 127 5721
* 5715 5721
+ 5900 5901
= 5902 1
+ 5727 5898
+ 5736 5901
= 5905 5891
= 5901 1
+ 5727 5691
+ 5736 5748
= 5909 1
+ 5726 5691
+ 5678 5911
+ 5735 5748
+ 1055 5913
= 5914 5760
= 5913 1
+ 5725 5691
+ 5678 5917
+ 5734 5748
+ 1055 5919
= 5920 5760
= 5919 1
+ 5724 5691
+ 5678 5923
+ 5733 5748
+ 1055 5925
= 5926 5760
spec 5853 5691 5859
refl 5924
law 5929
subst 5927 5923 5693 5928 5930
spec 5868 5691 5876
subst 5922 5924 5728 5931 5932
refl 5918
law 5934
subst 5921 5917 5728 5933 5935
spec 5884 5691 5885
subst 5916 5918 5729 5936 5937
refl 5912
law 5939
subst 5915 5911 5729 5938 5940
spec 5893 5691 5894
subst 5910 5912 5730 5941 5942
* 5704 5711
+ 5897 5944
* 5714 5721
+ 5900 5946
= 5947 1
+ 5727 5944
+ 5736 5946
= 5950 5891
= 5946 1
+ 5679 5683
+ 5679 5953
+ 5679 5954
+ 5955 5955
+ 5732 5740
+ 5732 5957
+ 5732 5958
+ 5959 5959
= 5960 1
+ 5954 5955
+ 5679 5962
+ 5958 5959
+ 5732 5964
= 5965 5797
= 5964 1
+ 5953 5955
+ 5679 5968
+ 5957 5959
+ 5732 5970
= 5971 5797
= 5970 1
+ 5683 5955
+ 5679 5974
+ 5740 5959
+ 5732 5976
= 5977 5797
= 5976 1
+ 5679 5684
+ 5679 5980
+ 5679 5981
+ 5682 5982
+ 5732 5741
+ 5732 5984
+ 5732 5985
+ 5739 5986
= 5987 1
+ 5682 5981
+ 5679 5989
+ 5739 5985
+ 5732 5991
= 5992 5797
= 5991 1
+ 5682 5980
+ 5679 5995
+ 5739 5984
+ 5732 5997
= 5998 5797
+ 5739 5797
+ 5739 1
+ 5732 6001
= 6000 6002
* 779 779
* 364 6004
* 127 6005
+ 6006 8
+ 6006 1
+ 5 6008
= 6007 6009
all 6010
spec 34 5682 2150
spec 6011 5679 6012
spec 6003 5684 6013
refl 5996
law 6015
subst 5999 5995 5686 6014 6016
spec 6003 5980 6013
subst 5994 5996 5687 6017 6018
refl 5990
law 6020
subst 5993 5989 5687 6019 6021
spec 6003 5981 6013
subst 5988 5990 5688 6022 6023
+ 5682 5955
+ 5682 6025
+ 5739 5959
+ 5739 6027
= 6028 6001
= 6027 1
+ 5682 5954
+ 5679 6031
+ 5739 5958
+ 5732 6033
= 6034 5797
= 6033 1
+ 5682 5953
+ 5679 6037
+ 5739 5957
+ 5732 6039
= 6040 5797
spec 6003 5683 6013
refl 6038
law 6043
subst 6041 6037 5980 6042 6044
spec 6003 5953 6013
subst 6036 6038 5981 6045 6046
refl 6032
law 6048
subst 6035 6031 5981 6047 6049
spec 6003 5954 6013
subst 6030 6032 5982 6050 6051
refl 6026
law 6053
subst 6029 6025 5982 6052 6054
+ 5740 1
+ 5739 6001
= 6056 6057
+ 6006 5
+ 6059 1
= 6060 6007
all 6061
spec 23 5682 2150
spec 6062 5682 6063
spec 6058 5955 6064
subst 5979 6026 5983 6055 6065
subst 5979 5983 5688 6024 6066
refl 5975
law 6068
subst 5978 5974 5688 6067 6069
+ 5957 1
+ 5732 6056
= 6071 6072
spec 5857 5683 5858
spec 6073 5955 6074
subst 5973 5975 5689 6070 6075
refl 5969
law 6077
subst 5972 5968 5689 6076 6078
+ 5958 1
+ 5732 6071
= 6080 6081
spec 5857 5953 5858
spec 6082 5955 6083
subst 5967 5969 5690 6079 6084
refl 5963
law 6086
subst 5966 5962 5690 6085 6087
+ 5959 1
+ 5732 6080
= 6089 6090
spec 5857 5954 5858
spec 6091 5955 6092
subst 5961 5963 5691 6088 6093
* 4056 5711
+ 6095 6095
* 5713 5721
+ 6097 6097
= 6098 1
+ 5955 6095
+ 5959 6097
= 6101 6089
= 6097 1
* 4056 17
* 4056 5710
+ 6104 6105
* 5713 112
* 5713 5720
+ 6107 6108
= 6109 1
+ 5679 6105
+ 5732 6108
= 6112 5797
= 6108 1
* 4056 5709
+ 6104 6115
* 5713 5719
+ 6107 6117
= 6118 1
+ 5679 6115
+ 5732 6117
= 6121 5797
= 6117 1
* 4056 5708
+ 6104 6124
* 5713 5718
+ 6107 6126
= 6127 1
+ 5679 6124
+ 5732 6126
= 6130 5797
= 6126 1
* 4056 5707
+ 6133 6133
* 5713 5717
+ 6135 6135
= 6136 1
+ 5682 6133
+ 5739 6135
= 6139 6001
= 6135 1
* 17 5680
* 112 6142
* 112 5737
* 127 6144
= 6145 1
* 5678 5680
* 1055 1
* 112 2482
= 6148 6149
* 2088 1
* 127 59
= 6151 6152
all 6153
spec 86 17 2150
spec 6154 112 6155
spec 6150 5680 6156
* 348 5680
* 2078 5737
* 1 5737
= 6159 6160
= 2482 3655
spec 66 112 2150
spec 6162 17 6163
refl 6158
law 6165
subst 6161 348 5678 6164 6166
= 1 6159
* 2078 1
* 127 238
= 6169 6170
* 2691 1
* 364 59
= 6172 6173
all 6174
spec 86 112 2150
spec 6175 17 6176
spec 6171 5680 6177
subst 6168 6158 6143 6178 6166
subst 6146 6158 6147 6167 6179
subst 6146 6147 5682 6157 6180
* 519 5707
* 112 6182
* 690 5717
* 127 6184
= 6185 2482
= 6184 1
* 5707 519
* 5717 1
* 690 1
* 112 6190
= 6189 6191
spec 6154 519 6155
spec 6192 519 6193
* 519 17
* 6195 519
* 2760 690
* 1 690
= 6197 6198
= 6190 6198
spec 66 519 2150
spec 6200 17 6201
refl 6196
law 6203
subst 6199 6195 5707 6202 6204
= 1 6197
* 2760 1
* 690 238
= 6207 6208
* 779 5
* 6210 1
* 779 59
= 6211 6212
all 6213
spec 86 519 2150
spec 6214 17 6215
spec 6209 519 6216
subst 6206 6196 6182 6217 6204
subst 6187 6196 6188 6205 6218
subst 6187 6188 6142 6194 6219
refl 6183
law 6221
subst 6186 6182 6142 6220 6222
* 5713 1
* 127 6190
= 6224 6225
spec 6175 519 6176
spec 6226 5707 6227
subst 6141 6183 6143 6223 6228
subst 6141 6143 5682 6181 6229
refl 6138
law 6231
subst 6140 6133 5682 6230 6232
+ 1 6135
= 6136 6234
refl 6134
law 6236
subst 6235 6133 5682 6230 6237
subst 6137 6138 5683 6233 6238
+ 5717 1
* 5713 6240
+ 6135 6224
= 6241 6242
* 5800 8
* 5800 5
* 5800 1
+ 6245 6246
= 6244 6247
all 6248
spec 74 4056 2150
spec 6249 5707 6250
spec 6243 5707 6251
subst 6132 6134 5683 6239 6252
refl 6129
law 6254
subst 6131 6124 5683 6253 6255
+ 1 6126
= 6127 6257
= 6107 1
* 112 5707
* 127 5717
= 6261 1
* 5678 519
spec 6150 519 6156
* 348 519
* 2078 690
= 6266 6198
refl 6265
law 6268
subst 6267 348 5678 6164 6269
= 1 6266
spec 6171 519 6177
subst 6271 6265 6260 6272 6269
subst 6262 6265 6263 6270 6273
subst 6262 6263 5679 6264 6274
* 112 6195
* 127 2760
= 6277 2482
refl 6276
law 6279
subst 6278 6195 5707 6202 6280
spec 6226 17 6227
subst 6259 6276 6260 6281 6282
subst 6259 6260 5679 6275 6283
refl 6125
law 6285
subst 6258 6104 5679 6284 6286
subst 6128 6129 5953 6256 6287
* 5713 113
+ 6107 6224
= 6289 6290
spec 6249 17 6250
spec 6291 5708 6292
subst 6123 6125 5953 6288 6293
refl 6120
law 6295
subst 6122 6115 5953 6294 6296
+ 1 6117
= 6118 6298
refl 6116
law 6300
subst 6299 6104 5679 6284 6301
subst 6119 6120 5954 6297 6302
spec 6291 5709 6292
subst 6114 6116 5954 6303 6304
refl 6111
law 6306
subst 6113 6105 5954 6305 6307
+ 1 6108
= 6109 6309
refl 6106
law 6311
subst 6310 6104 5679 6284 6312
subst 6110 6111 5955 6308 6313
spec 6291 5710 6292
subst 6103 6106 5955 6314 6315
refl 6100
law 6317
subst 6102 6095 5955 6316 6318
+ 1 6097
= 6098 6320
refl 6096
law 6322
subst 6321 6095 5955 6316 6323
subst 6099 6100 5956 6319 6324
* 5714 1
+ 6224 6224
= 6326 6327
+ 5800 5
* 6329 1
+ 6246 59
= 6330 6331
all 6332
spec 80 4056 2150
spec 6333 4056 6334
spec 6328 5711 6335
subst 5952 6096 5956 6325 6336
subst 5952 5956 5691 6094 6337
refl 5949
law 6339
subst 5951 5944 5691 6338 6340
+ 1 5946
= 5947 6342
= 5900 1
* 112 5710
+ 348 6345
* 127 5720
+ 2078 6347
= 6348 1
+ 5678 6345
+ 1055 6347
= 6351 5760
= 6347 1
* 112 5709
+ 348 6354
* 127 5719
+ 2078 6356
= 6357 1
+ 5678 6354
+ 1055 6356
= 6360 5760
= 6356 1
* 112 5708
+ 348 6363
* 127 5718
+ 2078 6365
= 6366 1
+ 5678 6363
+ 1055 6365
= 6369 5760
= 6365 1
+ 6260 6260
+ 6261 6261
= 6373 1
+ 5679 6260
+ 5732 6261
= 6376 5797
refl 6375
law 6378
subst 6377 6260 5679 6275 6379
+ 1 6261
= 6373 6381
refl 6372
law 6383
subst 6382 6260 5679 6275 6384
subst 6374 6375 5724 6380 6385
* 127 6240
+ 6261 2482
= 6387 6388
* 364 8
+ 2691 2522
= 6390 6391
all 6392
spec 74 112 2150
spec 6393 5707 6394
spec 6389 5707 6395
subst 6371 6372 5724 6386 6396
refl 6368
law 6398
subst 6370 6363 5724 6397 6399
+ 1 6365
= 6366 6401
refl 6364
law 6403
subst 6402 348 5678 6164 6404
subst 6367 6368 5725 6400 6405
* 127 113
+ 2078 2482
= 6407 6408
spec 6393 17 6394
spec 6409 5708 6410
subst 6362 6364 5725 6406 6411
refl 6359
law 6413
subst 6361 6354 5725 6412 6414
+ 1 6356
= 6357 6416
refl 6355
law 6418
subst 6417 348 5678 6164 6419
subst 6358 6359 5726 6415 6420
spec 6409 5709 6410
subst 6353 6355 5726 6421 6422
refl 6350
law 6424
subst 6352 6345 5726 6423 6425
+ 1 6347
= 6348 6427
refl 6346
law 6429
subst 6428 348 5678 6164 6430
subst 6349 6350 5727 6426 6431
spec 6409 5710 6410
subst 6344 6346 5727 6432 6433
refl 5945
law 6435
subst 6343 5897 5727 6434 6436
subst 5948 5949 5908 6341 6437
* 5715 1
+ 2482 6326
= 6439 6440
* 475 1
+ 2522 59
= 6442 6443
all 6444
spec 80 112 2150
spec 6445 5704 6446
spec 6441 5711 6447
subst 5907 5945 5908 6438 6448
subst 5907 5908 5730 5943 6449
refl 5904
law 6451
subst 5906 5898 5730 6450 6452
+ 1 5901
= 5902 6454
refl 5899
law 6456
subst 6455 5897 5727 6434 6457
subst 5903 5904 5731 6453 6458
* 5716 1
+ 2482 6439
= 6460 6461
spec 6445 5705 6446
spec 6462 5711 6463
subst 5723 5899 5731 6459 6464
subst 5723 5731 5701 5896 6465
* 5706 5211
* 5716 5215
= 6468 6460
= 5215 1
+ 519 519
+ 51 6471
+ 51 6472
+ 51 6473
* 6474 17
+ 690 690
+ 51 6476
+ 51 6477
+ 51 6478
* 6479 112
= 6480 1
* 6473 17
+ 2381 6482
* 51 112
* 6478 112
+ 6484 6485
= 6486 1
+ 17 6482
+ 112 6485
= 6489 113
= 6485 1
* 6472 17
+ 2381 6492
* 6477 112
+ 6484 6494
= 6495 1
+ 17 6492
+ 112 6494
= 6498 113
= 6494 1
* 6471 17
+ 2381 6501
* 6476 112
+ 6484 6503
= 6504 1
+ 17 6501
+ 112 6503
= 6507 113
= 6503 1
+ 6195 6195
+ 2760 2760
= 6511 1
+ 5707 6195
+ 5717 2760
= 6514 6240
refl 6513
law 6516
subst 6515 6195 5707 6202 6517
+ 1 2760
= 6511 6519
refl 6510
law 6521
subst 6520 6195 5707 6202 6522
subst 6512 6513 5708 6518 6523
* 6476 1
+ 6190 6190
= 6525 6526
+ 779 5
* 6528 1
* 779 1
+ 6530 59
= 6529 6531
all 6532
spec 80 519 2150
spec 6533 519 6534
spec 6527 17 6535
subst 6509 6510 5708 6524 6536
refl 6506
law 6538
subst 6508 6501 5708 6537 6539
+ 1 6503
= 6504 6541
spec 56 17 2150
refl 6502
law 6544
subst 6542 2381 17 6543 6545
subst 6505 6506 5709 6540 6546
* 6477 1
+ 55 6525
= 6548 6549
spec 2404 6471 2405
spec 6550 17 6551
subst 6500 6502 5709 6547 6552
refl 6497
law 6554
subst 6499 6492 5709 6553 6555
+ 1 6494
= 6495 6557
refl 6493
law 6559
subst 6558 2381 17 6543 6560
subst 6496 6497 5710 6556 6561
* 6478 1
+ 55 6548
= 6563 6564
spec 2404 6472 2405
spec 6565 17 6566
subst 6491 6493 5710 6562 6567
refl 6488
law 6569
subst 6490 6482 5710 6568 6570
+ 1 6485
= 6486 6572
refl 6483
law 6574
subst 6573 2381 17 6543 6575
subst 6487 6488 5711 6571 6576
* 6479 1
+ 55 6563
= 6578 6579
spec 2404 6473 2405
spec 6580 17 6581
subst 6481 6483 5711 6577 6582
= 5215 1477
= 4959 1
+ 6473 51
+ 6478 51
= 6587 1
+ 6472 51
+ 51 6589
+ 6477 51
+ 51 6591
= 6592 216
= 6591 1
+ 6471 51
+ 51 6595
+ 6476 51
+ 51 6597
= 6598 216
= 6597 1
+ 51 519
+ 519 6601
+ 690 216
+ 690 1
+ 51 6604
= 6603 6605
+ 779 8
+ 779 1
+ 5 6608
= 6607 6609
all 6610
spec 34 519 2150
spec 6611 51 6612
spec 6606 519 6613
+ 519 51
+ 519 6615
+ 690 51
+ 690 6617
= 6618 6604
+ 1 690
= 6604 6620
spec 15 519 2150
spec 6621 51 6622
refl 6616
law 6624
subst 6619 6615 6601 6623 6625
+ 6476 1
+ 690 6604
= 6627 6628
+ 6528 1
= 6630 6607
all 6631
spec 23 519 2150
spec 6632 519 6633
spec 6629 51 6634
subst 6600 6616 6602 6626 6635
subst 6600 6602 6472 6614 6636
refl 6596
law 6638
subst 6599 6595 6472 6637 6639
+ 6477 1
+ 51 6627
= 6641 6642
spec 4214 6471 4215
spec 6643 51 6644
subst 6594 6596 6473 6640 6645
refl 6590
law 6647
subst 6593 6589 6473 6646 6648
+ 6478 1
+ 51 6641
= 6650 6651
spec 4214 6472 4215
spec 6652 51 6653
subst 6588 6590 6474 6649 6654
s 6473
= 1 6587
+ 6473 0
s 6658
+ 6478 0
s 6660
= 6661 193
add0 6473
law 6663
refl 6659
law 6665
subst 6662 6658 6473 6664 6666
addS 6473 0
law 6668
subst 6588 6659 6656 6667 6669
refl 6586
law 6671
subst 6657 6586 6656 6670 6672
= 4959 193
= 3956 1
* 2376 6601
+ 51 690
* 2376 6677
= 6678 1
+ 6601 6601
+ 6677 6677
= 6681 1
+ 51 6602
+ 690 6677
+ 51 6684
= 6685 216
refl 6683
law 6687
subst 6686 6602 6472 6614 6688
+ 6677 1
= 6690 6605
spec 4214 519 4215
spec 6691 6601 6692
subst 6682 6683 6473 6689 6693
* 51 6601
+ 6695 6695
* 51 6677
+ 6697 6697
= 6698 1
+ 6601 6695
+ 6677 6697
= 6701 6690
= 6697 1
* 51 519
+ 4228 6704
* 51 690
+ 4228 6706
= 6707 1
+ 51 6704
+ 51 6706
= 6710 216
spec 56 519 2150
refl 6709
law 6713
subst 6711 6704 519 6712 6714
+ 1 6706
= 6707 6716
refl 6705
law 6718
subst 6717 4228 51 4243 6719
subst 6708 6709 6601 6715 6720
spec 4250 519 4256
subst 6703 6705 6601 6721 6722
refl 6700
law 6724
subst 6702 6695 6601 6723 6725
+ 1 6697
= 6698 6727
refl 6696
law 6729
subst 6728 6695 6601 6723 6730
subst 6699 6700 6680 6726 6731
spec 2399 6601 2406
subst 6679 6696 6680 6732 6733
subst 6679 6680 6473 6694 6734
* 2376 1047
* 2376 1376
= 6737 2397
= 1376 1
= 1 6617
= 6617 1
+ 519 0
s 6742
+ 690 0
s 6744
= 6745 193
add0 519
law 6747
refl 6743
law 6749
subst 6746 6742 519 6748 6750
addS 519 0
law 6752
subst 6741 6743 1047 6751 6753
refl 6615
law 6755
subst 6740 6615 1047 6754 6756
subst 6739 6615 6601 6623 6757
refl 6736
law 6759
subst 6738 1047 6601 6758 6760
* 1 1376
= 3956 6762
subst 6763 717 2376 2425 5461
subst 6675 6736 6676 6761 6764
subst 6675 6676 6473 6735 6765
subst 6674 3879 6473 6766 5666
subst 6585 6656 6586 6673 6767
subst 6585 6586 6474 6655 6768
refl 5211
law 6770
subst 6584 5210 6474 6769 6771
subst 6470 6475 5711 6583 6772
refl 6467
law 6774
subst 6469 5211 5711 6773 6775
* 1 5215
= 5216 6777
= 5214 1
* 6473 112
* 6478 127
= 6781 1
* 6472 112
+ 6484 6783
* 51 127
* 6477 127
+ 6785 6786
= 6787 1
+ 112 6783
+ 127 6786
= 6790 128
= 6786 1
* 6471 112
+ 6484 6793
* 6476 127
+ 6785 6795
= 6796 1
+ 112 6793
+ 127 6795
= 6799 128
= 6795 1
* 519 112
+ 6802 6802
* 690 127
+ 6804 6804
= 6805 1
+ 4056 6802
+ 5713 6804
+ 5713 1
= 6808 6809
spec 6200 112 6201
refl 6807
law 6812
subst 6810 6802 4056 6811 6813
+ 1 6804
= 6805 6815
refl 6803
law 6817
subst 6816 6802 4056 6811 6818
subst 6806 6807 5704 6814 6819
spec 6527 112 6535
subst 6801 6803 5704 6820 6821
refl 6798
law 6823
subst 6800 6793 5704 6822 6824
+ 1 6795
= 6796 6826
spec 56 112 2150
refl 6794
law 6829
subst 6827 6484 112 6828 6830
subst 6797 6798 5705 6825 6831
spec 6550 112 6551
subst 6792 6794 5705 6832 6833
refl 6789
law 6835
subst 6791 6783 5705 6834 6836
+ 1 6786
= 6787 6838
refl 6784
law 6840
subst 6839 6484 112 6828 6841
subst 6788 6789 5706 6837 6842
spec 6565 112 6566
subst 6782 6784 5706 6843 6844
= 5214 3655
refl 5209
law 6847
subst 6846 3879 6473 6766 6848
subst 6779 6780 5706 6845 6849
subst 6778 5209 5706 6850 5672
subst 5703 6467 5712 6776 6851
subst 5703 5712 5701 6466 6852
subst 5702 5212 5701 6853 5672
* 6474 5726
* 6479 5735
= 6856 1
+ 5678 5730
+ 5726 6858
+ 1055 5753
+ 5735 6860
= 6861 1
+ 5725 6858
+ 5678 6863
+ 5734 6860
+ 1055 6865
= 6866 5760
= 6865 1
+ 5724 6858
+ 5678 6869
+ 5733 6860
+ 1055 6871
= 6872 5760
= 6871 1
+ 5678 5777
+ 5679 6875
+ 1055 5782
+ 5732 6877
= 6878 1
+ 5678 5778
+ 1055 5783
= 6881 5760
refl 6880
law 6883
subst 6882 5778 5698 5819 6884
spec 5799 5777 5808
subst 6879 6880 5699 6885 6886
+ 5679 6858
+ 5679 6888
+ 5732 6860
+ 5732 6890
= 6891 5797
= 6890 1
+ 5678 5820
+ 1055 5822
= 6895 5760
refl 6894
law 6897
subst 6896 5820 5777 5847 6898
spec 5799 5730 5808
subst 6893 6894 6875 6899 6900
refl 6889
law 6902
subst 6892 6888 6875 6901 6903
spec 5853 6858 5859
subst 6874 6889 6876 6904 6905
subst 6874 6876 5699 6887 6906
refl 6870
law 6908
subst 6873 6869 5699 6907 6909
spec 5868 6858 5876
subst 6868 6870 5700 6910 6911
refl 6864
law 6913
subst 6867 6863 5700 6912 6914
spec 5884 6858 5885
subst 6862 6864 5701 6915 6916
* 51 5726
* 6473 5726
+ 6918 6919
* 51 5735
* 6478 5735
+ 6921 6922
= 6923 1
+ 5726 6919
+ 5735 6922
= 6926 5882
= 6922 1
+ 5678 5691
+ 5678 6929
+ 5726 6930
+ 1055 5748
+ 1055 6932
+ 5735 6933
= 6934 1
+ 5725 6930
+ 5678 6936
+ 5734 6933
+ 1055 6938
= 6939 5760
= 6938 1
+ 5724 6930
+ 5678 6942
+ 5733 6933
+ 1055 6944
= 6945 5760
= 6944 1
+ 5678 5692
+ 5678 6948
+ 5679 6949
+ 1055 5749
+ 1055 6951
+ 5732 6952
= 6953 1
+ 5679 6948
+ 5678 6955
+ 5732 6951
+ 1055 6957
= 6958 5760
spec 5799 5692 5808
refl 6956
law 6961
subst 6959 6955 5728 6960 6962
spec 5799 6948 5808
subst 6954 6956 5729 6963 6964
+ 5679 6930
+ 5679 6966
+ 5732 6933
+ 5732 6968
= 6969 5797
= 6968 1
+ 5679 6929
+ 5678 6972
+ 5732 6932
+ 1055 6974
= 6975 5760
spec 5799 5691 5808
refl 6973
law 6978
subst 6976 6972 6948 6977 6979
spec 5799 6929 5808
subst 6971 6973 6949 6980 6981
refl 6967
law 6983
subst 6970 6966 6949 6982 6984
spec 5853 6930 5859
subst 6947 6967 6950 6985 6986
subst 6947 6950 5729 6965 6987
refl 6943
law 6989
subst 6946 6942 5729 6988 6990
spec 5868 6930 5876
subst 6941 6943 5730 6991 6992
refl 6937
law 6994
subst 6940 6936 5730 6993 6995
spec 5884 6930 5885
subst 6935 6937 6858 6996 6997
* 6472 5726
+ 6918 6999
* 6477 5735
+ 6921 7001
= 7002 1
+ 5726 6999
+ 5735 7001
= 7005 5882
= 7001 1
+ 5726 5689
+ 5735 5746
= 7009 1
+ 5725 5689
+ 5678 7011
+ 5734 5746
+ 1055 7013
= 7014 5760
= 7013 1
+ 5724 5689
+ 5678 7017
+ 5733 5746
+ 1055 7019
= 7020 5760
spec 5853 5689 5859
refl 7018
law 7023
subst 7021 7017 5691 7022 7024
spec 5868 5689 5876
subst 7016 7018 6929 7025 7026
refl 7012
law 7028
subst 7015 7011 6929 7027 7029
spec 5884 5689 5885
subst 7010 7012 6930 7030 7031
* 6471 5726
+ 6918 7033
* 6476 5735
+ 6921 7035
= 7036 1
+ 5726 7033
+ 5735 7035
= 7039 5882
= 7035 1
+ 5954 5954
+ 5958 5958
= 7043 1
+ 5953 5954
+ 5679 7045
+ 5957 5958
+ 5732 7047
= 7048 5797
= 7047 1
+ 5683 5954
+ 5679 7051
+ 5740 5958
+ 5732 7053
= 7054 5797
= 7053 1
+ 5682 6031
+ 5739 6033
= 7058 6001
refl 7057
law 7060
subst 7059 6031 5981 6047 7061
spec 6058 5954 6064
subst 7056 7057 5989 7062 7063
subst 7056 5989 5687 6019 7064
refl 7052
law 7066
subst 7055 7051 5687 7065 7067
spec 6073 5954 6074
subst 7050 7052 5688 7068 7069
refl 7046
law 7071
subst 7049 7045 5688 7070 7072
spec 6082 5954 6083
subst 7044 7046 5689 7073 7074
* 519 5726
+ 7076 7076
* 690 5735
+ 7078 7078
= 7079 1
+ 5954 7076
+ 5958 7078
= 7082 6080
= 7078 1
* 519 5678
* 519 5725
+ 7085 7086
* 690 1055
* 690 5734
+ 7088 7089
= 7090 1
+ 5679 7086
+ 5732 7089
= 7093 5797
= 7089 1
* 519 5724
+ 7085 7096
* 690 5733
+ 7088 7098
= 7099 1
+ 5679 7096
+ 5732 7098
= 7102 5797
= 7098 1
* 519 5679
+ 7105 7105
* 690 5732
+ 7107 7107
= 7108 1
+ 5682 7105
+ 5739 7107
= 7111 6001
= 7107 1
* 519 4056
* 17 7114
* 690 5713
* 112 7116
= 7117 238
= 7116 1
* 4056 519
spec 6226 519 6227
* 6802 519
* 6804 690
= 7123 6198
refl 7122
law 7125
subst 7124 6802 4056 6811 7126
= 1 7123
* 6804 1
* 690 2482
= 7129 7130
spec 6214 112 6215
spec 7131 519 7132
subst 7128 7122 7114 7133 7126
subst 7119 7122 7120 7127 7134
subst 7119 7120 5681 7121 7135
refl 7115
law 7137
subst 7118 7114 5681 7136 7138
* 5707 4056
spec 6192 4056 6193
* 6195 4056
* 2760 5713
* 1 5713
= 7143 7144
refl 7142
law 7146
subst 7145 6195 5707 6202 7147
= 1 7143
spec 6209 4056 6216
subst 7149 7142 7105 7150 7147
subst 7113 7142 7140 7148 7151
subst 7113 7140 7115 7141 7152
subst 7113 7115 5682 7139 7153
refl 7110
law 7155
subst 7112 7105 5682 7154 7156
+ 1 7107
= 7108 7158
refl 7106
law 7160
subst 7159 7105 5682 7154 7161
subst 7109 7110 5683 7157 7162
* 690 5797
+ 7107 6190
= 7164 7165
* 779 8
+ 6210 6530
= 7167 7168
all 7169
spec 74 519 2150
spec 7170 5679 7171
spec 7166 5679 7172
subst 7104 7106 5683 7163 7173
refl 7101
law 7175
subst 7103 7096 5683 7174 7176
+ 1 7098
= 7099 7178
= 7088 1
* 17 6802
* 112 6804
= 7182 238
refl 7181
law 7184
subst 7183 6802 4056 6811 7185
* 5707 112
spec 6192 112 6193
* 6195 112
* 2760 127
= 7190 3655
refl 7189
law 7192
subst 7191 6195 5707 6202 7193
= 1 7190
spec 6209 112 6216
subst 7195 7189 7085 7196 7193
subst 7180 7189 7187 7194 7197
subst 7180 7187 7181 7188 7198
subst 7180 7181 5679 7186 7199
refl 7097
law 7201
subst 7179 7085 5679 7200 7202
subst 7100 7101 5953 7177 7203
* 690 5760
+ 7088 6190
= 7205 7206
spec 7170 5678 7171
spec 7207 5724 7208
subst 7095 7097 5953 7204 7209
refl 7092
law 7211
subst 7094 7086 5953 7210 7212
+ 1 7089
= 7090 7214
refl 7087
law 7216
subst 7215 7085 5679 7200 7217
subst 7091 7092 5954 7213 7218
spec 7207 5725 7208
subst 7084 7087 5954 7219 7220
refl 7081
law 7222
subst 7083 7076 5954 7221 7223
+ 1 7078
= 7079 7225
refl 7077
law 7227
subst 7226 7076 5954 7221 7228
subst 7080 7081 7042 7224 7229
spec 6527 5726 6535
subst 7041 7077 7042 7230 7231
subst 7041 7042 5689 7075 7232
refl 7038
law 7234
subst 7040 7033 5689 7233 7235
+ 1 7035
= 7036 7237
= 6921 1
* 51 5678
* 51 5725
+ 7240 7241
* 51 1055
* 51 5734
+ 7243 7244
= 7245 1
+ 5678 7241
+ 1055 7244
= 7248 5760
= 7244 1
* 51 5724
+ 7240 7251
* 51 5733
+ 7243 7253
= 7254 1
+ 5678 7251
+ 1055 7253
= 7257 5760
= 7253 1
* 51 5679
+ 7260 7260
* 51 5732
+ 7262 7262
= 7263 1
+ 5679 7260
+ 5732 7262
= 7266 5797
spec 56 5679 2150
refl 7265
law 7269
subst 7267 7260 5679 7268 7270
+ 1 7262
= 7263 7272
refl 7261
law 7274
subst 7273 7260 5679 7268 7275
subst 7264 7265 5724 7271 7276
* 51 5797
+ 7262 55
= 7278 7279
spec 4254 5679 4255
spec 7280 5679 7281
subst 7259 7261 5724 7277 7282
refl 7256
law 7284
subst 7258 7251 5724 7283 7285
+ 1 7253
= 7254 7287
spec 56 5678 2150
refl 7252
law 7290
subst 7288 7240 5678 7289 7291
subst 7255 7256 5725 7286 7292
* 51 5760
+ 7243 55
= 7294 7295
spec 4254 5678 4255
spec 7296 5724 7297
subst 7250 7252 5725 7293 7298
refl 7247
law 7300
subst 7249 7241 5725 7299 7301
+ 1 7244
= 7245 7303
refl 7242
law 7305
subst 7304 7240 5678 7289 7306
subst 7246 7247 5726 7302 7307
spec 7296 5725 7297
subst 7239 7242 5726 7308 7309
refl 7034
law 7311
subst 7238 6918 5726 7310 7312
subst 7037 7038 7008 7236 7313
spec 6550 5726 6551
subst 7007 7034 7008 7314 7315
subst 7007 7008 6930 7032 7316
refl 7004
law 7318
subst 7006 6999 6930 7317 7319
+ 1 7001
= 7002 7321
refl 7000
law 7323
subst 7322 6918 5726 7310 7324
subst 7003 7004 6931 7320 7325
spec 6565 5726 6566
subst 6928 7000 6931 7326 7327
subst 6928 6931 6858 6998 7328
refl 6925
law 7330
subst 6927 6919 6858 7329 7331
+ 1 6922
= 6923 7333
refl 6920
law 7335
subst 7334 6918 5726 7310 7336
subst 6924 6925 6859 7332 7337
spec 6580 5726 6581
subst 6857 6920 6859 7338 7339
subst 6857 6859 5701 6917 7340
* 6474 5204
* 6479 5206
= 7343 6578
= 5206 1
* 6473 5678
* 6478 1055
= 7347 1
* 6472 5678
+ 7240 7349
* 6477 1055
+ 7243 7351
= 7352 1
+ 5678 7349
+ 1055 7351
= 7355 5760
= 7351 1
* 6471 5678
+ 7240 7358
* 6476 1055
+ 7243 7360
= 7361 1
+ 5678 7358
+ 1055 7360
= 7364 5760
= 7360 1
+ 7085 7085
+ 7088 7088
= 7368 1
+ 5679 7085
+ 5732 7088
= 7371 5797
refl 7370
law 7373
subst 7372 7085 5679 7200 7374
+ 1 7088
= 7368 7376
refl 7367
law 7378
subst 7377 7085 5679 7200 7379
subst 7369 7370 5724 7375 7380
spec 6527 5678 6535
subst 7366 7367 5724 7381 7382
refl 7363
law 7384
subst 7365 7358 5724 7383 7385
+ 1 7360
= 7361 7387
refl 7359
law 7389
subst 7388 7240 5678 7289 7390
subst 7362 7363 5725 7386 7391
spec 6550 5678 6551
subst 7357 7359 5725 7392 7393
refl 7354
law 7395
subst 7356 7349 5725 7394 7396
+ 1 7351
= 7352 7398
refl 7350
law 7400
subst 7399 7240 5678 7289 7401
subst 7353 7354 5726 7397 7402
spec 6565 5678 6566
subst 7348 7350 5726 7403 7404
* 6473 348
* 6478 2078
= 7407 6563
refl 7406
law 7409
subst 7408 348 5678 6164 7410
* 1 2078
= 5206 7412
= 1917 1
s 6472
= 1 6591
+ 6472 0
s 7417
+ 6477 0
s 7419
= 7420 193
add0 6472
law 7422
refl 7418
law 7424
subst 7421 7417 6472 7423 7425
addS 6472 0
law 7427
subst 6594 7418 7415 7426 7428
refl 6589
law 7430
subst 7416 6589 7415 7429 7431
= 1917 193
= 1847 1
s 6471
= 1 6597
+ 6471 0
s 7437
+ 6476 0
s 7439
= 7440 193
add0 6471
law 7442
refl 7438
law 7444
subst 7441 7437 6471 7443 7445
addS 6471 0
law 7447
subst 6600 7438 7435 7446 7448
refl 6595
law 7450
subst 7436 6595 7435 7449 7451
= 1847 193
= 1846 1
* 2376 519
* 2376 690
= 7456 1
+ 6704 6704
+ 6706 6706
= 7459 1
+ 519 6704
+ 690 6706
= 7462 6604
refl 7461
law 7464
subst 7463 6704 519 6712 7465
= 7459 6716
refl 7458
law 7468
subst 7467 6704 519 6712 7469
subst 7460 7461 6471 7466 7470
spec 2399 519 2406
subst 7457 7458 6471 7471 7472
= 1846 6198
refl 4924
law 7475
subst 7474 717 2376 2425 7476
subst 7454 7455 6471 7473 7477
refl 4925
law 7479
subst 7453 4924 6471 7478 7480
subst 7434 7435 6595 7452 7481
subst 7434 6595 6472 6637 7482
refl 4926
law 7484
subst 7433 4925 6472 7483 7485
subst 7414 7415 6589 7432 7486
subst 7414 6589 6473 6646 7487
refl 5204
law 7489
subst 7413 4926 6473 7488 7490
subst 7345 7406 7346 7411 7491
subst 7345 7346 5726 7405 7492
refl 7342
law 7494
subst 7344 5204 5726 7493 7495
* 1 5206
= 5207 7497
= 4774 1
= 4774 193
refl 5197
law 7501
subst 7500 4926 6473 7488 7502
subst 7499 6656 6586 6673 7503
subst 7499 6586 6474 6655 7504
refl 5205
law 7506
subst 7498 5197 6474 7505 7507
subst 5208 7342 6855 7496 7508
subst 5208 6855 5701 7341 7509
subst 5208 5701 5212 6854 7510
subst 5208 5212 2706 5677 7511
* 1917 1
* 4774 7513
= 7514 5207
= 1 2078
imp 4751 7516
imp 5543 7517
imp 5268 7518
= 562 5307
imp 7520 89
all 7521
imp 7522 89
+ 5312 127
= 17 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7523 7529
imp 7530 89
imp 7531 89
imp 5578 7532
imp 7533 89
imp 7534 89
imp 733 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
* 717 5298
s 7544
= 169 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 757
all 7550
all 7551
* 4888 5
s 7553
= 665 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 112
= 17 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
imp 7567 89
imp 7552 7568
imp 7569 89
imp 7570 89
imp 733 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
= 1 2691
imp 7579 7580
imp 7543 7581
imp 5332 7582
all 7583
= 562 5385
imp 7585 89
all 7586
imp 7587 89
+ 5390 127
= 17 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
imp 7596 89
imp 5626 7597
imp 7598 89
imp 7599 89
imp 733 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
* 717 5376
s 7609
= 169 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 757
all 7615
all 7616
s 4716
* 7618 5
s 7619
= 665 7620
imp 7621 89
all 7622
imp 7623 89
* 1 7620
+ 7625 112
= 17 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7624 7631
imp 7632 89
imp 7633 89
imp 7617 7634
imp 7635 89
imp 7636 89
imp 733 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 1885
imp 7608 7646
imp 5410 7647
all 7648
all 7649
spec 7650 112 2150
spec 7584 17 7651
spec 7519 5 7652
mp 3842 7653 2150
mp 5519 7654 2150
mp 4887 7655 2150
subst 2027 5 348 7656 3277
subst 7515 348 5 7657 7507
subst 5203 5205 2706 7512 7658
* 4774 1
= 7660 5202
= 1351 4726
imp 7662 89
all 7663
imp 7664 89
+ 4731 364
= 17 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7665 7671
imp 7672 89
imp 7673 89
imp 4723 7674
imp 7675 89
imp 7676 89
imp 733 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
= 169 7618
imp 7686 89
all 7687
imp 7688 89
imp 7689 757
all 7690
all 7691
s 4724
* 7693 5
s 7694
= 665 7695
imp 7696 89
all 7697
imp 7698 89
* 1 7695
+ 7700 112
= 17 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7699 7706
imp 7707 89
imp 7708 89
imp 7692 7709
imp 7710 89
imp 7711 89
imp 733 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
= 1 5201
imp 7720 7721
imp 7685 7722
= 562 7554
imp 7724 89
all 7725
imp 7726 89
+ 7559 127
= 17 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7727 7733
imp 7734 89
imp 7735 89
imp 7552 7736
imp 7737 89
imp 7738 89
imp 733 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
s 7545
= 169 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 757
all 7753
all 7754
s 4888
* 7756 5
s 7757
= 665 7758
imp 7759 89
all 7760
imp 7761 89
* 1 7758
+ 7763 112
= 17 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7762 7769
imp 7770 89
imp 7771 89
imp 7755 7772
imp 7773 89
imp 7774 89
imp 733 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
= 1 4588
imp 7783 7784
imp 7747 7785
all 7786
spec 1611 4925 2150
spec 7787 5 7788
spec 7723 1 7789
mp 4887 7790 2150
mp 4923 7791 2150
subst 2047 1 4927 7792 2250
refl 5200
law 7794
subst 7661 4927 1 7793 7795
subst 5199 5200 2706 7659 7796
= 169 7756
imp 7798 89
all 7799
imp 7800 89
imp 7801 757
all 7802
all 7803
s 4896
* 7805 5
s 7806
= 3054 7807
imp 7808 89
all 7809
imp 7810 89
* 1 7807
+ 7812 519
= 17 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7811 7818
imp 7819 89
imp 7820 89
imp 7804 7821
imp 7822 89
imp 7823 89
imp 733 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
= 562 7695
imp 7833 89
all 7834
imp 7835 89
+ 7700 127
= 17 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7836 7842
imp 7843 89
imp 7844 89
imp 7692 7845
imp 7846 89
imp 7847 89
imp 733 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
s 7618
= 169 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 757
all 7862
all 7863
s 7693
* 7865 5
s 7866
= 665 7867
imp 7868 89
all 7869
imp 7870 89
* 1 7867
+ 7872 112
= 17 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7871 7878
imp 7879 89
imp 7880 89
imp 7864 7881
imp 7882 89
imp 7883 89
imp 733 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
= 1 4775
imp 7892 7893
imp 7856 7894
= 562 7758
imp 7896 89
all 7897
imp 7898 89
+ 7763 127
= 17 7900
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7899 7905
imp 7906 89
imp 7907 89
imp 7755 7908
imp 7909 89
imp 7910 89
imp 733 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
s 7748
= 169 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 757
all 7925
all 7926
s 7756
* 7928 5
s 7929
= 665 7930
imp 7931 89
all 7932
imp 7933 89
* 1 7930
+ 7935 112
= 17 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7934 7941
imp 7942 89
imp 7943 89
imp 7927 7944
imp 7945 89
imp 7946 89
imp 733 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
= 1 4834
imp 7955 7956
imp 7919 7957
all 7958
spec 1611 4926 2150
spec 7959 1 7960
spec 7895 127 7961
mp 4923 7962 2150
= 3774 5112
imp 7964 89
all 7965
imp 7966 89
+ 5117 690
= 17 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7967 7973
imp 7974 89
imp 7975 89
imp 5111 7976
imp 7977 89
imp 7978 89
imp 733 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
= 1 4774
subst 7988 5197 6474 7505 7502
subst 6585 6474 5197 7989 6769
subst 7987 5210 5197 7990 2150
mp 7832 7963 7991
subst 2959 5198 2706 7797 7992
mp 5196 2150 7993
intro 7994
gen 7995
mp 5194 5195 7996
intro 7997
dne 7998
mp 5192 2150 7999
intro 8000
gen 8001
mp 5190 5191 8002
intro 8003
dne 8004
mp 3641 2150 8005
intro 8006
gen 8007
mp 5187 5188 8008
intro 8009
dne 8010
mp 3599 2150 8011
intro 8012
gen 8013
mp 3597 3598 8014
intro 8015
dne 8016
intro 8017
intro 8018
intro 8019
gen 8020
gen 8021
gen 8022
intro 8023
gen 8024
mp 5003 5161 8025
mp 1892 4958 8026
intro 8027
= 941 1386
imp 8029 89
all 8030
imp 8031 89
+ 1391 939
= 17 8033
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 8032 8038
imp 8039 89
imp 8040 89
imp 1814 8041
imp 8042 89
imp 8043 89
imp 733 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
= 169 3738
imp 8053 89
all 8054
imp 8055 89
imp 8056 1113
all 8057
all 8058
s 1047
* 8060 5
s 8061
= 1351 8062
imp 8063 89
all 8064
imp 8065 89
* 1 8062
+ 8067 364
= 17 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8066 8073
imp 8074 89
imp 8075 89
imp 8059 8076
imp 8077 89
imp 8078 89
imp 733 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
= 665 8062
imp 8088 89
all 8089
imp 8090 89
+ 8067 112
= 17 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 8091 8097
imp 8098 89
imp 8099 89
imp 8059 8100
imp 8101 89
imp 8102 89
imp 733 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 2095
imp 8087 8112
imp 3665 1113
all 8114
all 8115
= 562 3671
imp 8117 89
all 8118
imp 8119 89
+ 3676 127
= 17 8121
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 8120 8126
imp 8127 89
imp 8128 89
imp 8116 8129
imp 8130 89
imp 8131 89
imp 733 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
= 665 3671
imp 8141 89
all 8142
imp 8143 89
+ 3676 112
= 17 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8144 8150
imp 8151 89
imp 8152 89
imp 8116 8153
imp 8154 89
imp 8155 89
imp 733 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 104
imp 8140 8165
all 8166
spec 1799 283 2150
spec 8167 5 8168
spec 8113 1414 8169
mp 1825 8170 2150
imp 3565 1113
all 8172
all 8173
= 3041 3570
imp 8175 89
all 8176
imp 8177 89
+ 3575 512
= 17 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8178 8184
imp 8185 89
imp 8186 89
imp 8174 8187
imp 8188 89
imp 8189 89
imp 733 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
* 717 561
s 8199
= 1 8200
* 112 512
s 8202
+ 8203 1
= 8204 8062
imp 8205 89
all 8206
imp 8207 89
+ 8067 8202
= 17 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8208 8214
imp 8215 89
imp 8216 89
imp 8059 8217
imp 8218 89
imp 8219 89
imp 733 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8201 8228
imp 8198 8229
imp 4524 3719
imp 8231 89
imp 8232 89
imp 733 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
s 3651
= 1 8242
= 1057 3671
imp 8244 89
all 8245
imp 8246 89
+ 3676 1055
= 17 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
imp 8255 89
imp 8116 8256
imp 8257 89
imp 8258 89
imp 733 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8243 8267
imp 8241 8268
all 8269
spec 1159 112 2150
spec 8270 17 8271
spec 8230 1 8272
mp 1811 8273 2150
mp 1827 8274 2150
mp 8052 8171 8275
intro 8276
intro 8277
intro 8278
gen 8279
gen 8280
gen 8281
gen 8282
mp 1834 8028 8283
intro 8284
imp 1144 1521
imp 8286 89
imp 8287 89
imp 733 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 104
imp 1760 8297
all 8298
all 8299
imp 1799 8300
all 8301
imp 1747 104
imp 5051 8303
all 8304
all 8305
ind 1799
spec 1748 1 2150
mp 1747 8308 2150
subst 2047 1 51 8309 2250
subst 2095 51 1 8310 5103
intro 8311
intro 8312
gen 8313
gen 8314
mp 8306 8307 8315
imp 1827 89
all 8317
= 1109 1109
spec 8317 1109 2150
refl 1109
law 8321
mp 8319 8320 8322
intro 8323
imp 8174 3584
imp 8325 89
imp 8326 89
imp 733 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
= 112 59
imp 8336 89
imp 8335 8337
imp 8338 89
imp 8339 89
all 8340
imp 1814 1905
imp 8342 89
imp 8343 89
imp 733 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
= 3041 8062
imp 8353 89
all 8354
imp 8355 89
+ 8067 512
= 17 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8356 8362
imp 8363 89
imp 8364 89
imp 8059 8365
imp 8366 89
imp 8367 89
imp 733 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
= 127 59
imp 8377 89
imp 5185 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8201 8383
imp 8376 8384
= 665 3740
imp 8386 89
all 8387
imp 8388 89
+ 3745 112
= 17 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 8389 8395
imp 8396 89
imp 8397 89
imp 4551 8398
imp 8399 89
imp 8400 89
imp 733 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 1311
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8243 8414
imp 8140 8415
all 8416
spec 1783 112 2150
spec 8417 17 8418
spec 8385 1 8419
mp 8352 8420 2150
mp 1827 8421 2150
= 112 17
= 112 70
imp 8424 89
imp 5185 8425
imp 8426 89
imp 8427 89
all 8428
= 5 8200
= 3041 3671
imp 8431 89
all 8432
imp 8433 89
+ 3676 512
= 17 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8434 8440
imp 8441 89
imp 8442 89
imp 8116 8443
imp 8444 89
imp 8445 89
imp 733 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8409 8378
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8243 8459
imp 8454 8460
imp 3770 1113
all 8462
all 8463
= 562 3777
imp 8465 89
all 8466
imp 8467 89
+ 3782 127
= 17 8469
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 8468 8474
imp 8475 89
imp 8476 89
imp 8464 8477
imp 8478 89
imp 8479 89
imp 733 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
= 1 4967
= 665 3817
imp 8490 89
all 8491
imp 8492 89
+ 3822 112
= 17 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
imp 8493 8499
imp 8500 89
imp 8501 89
imp 4621 8502
imp 8503 89
imp 8504 89
imp 733 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 1311
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8489 8518
imp 8488 8519
all 8520
spec 1783 127 2150
spec 8521 17 8522
spec 8461 5 8523
mp 8087 8524 2150
mp 8430 8525 2150
= 127 112
mp 8424 2150 2150
intro 8528
intro 8529
mp 8426 2150 8530
intro 8531
dne 8532
refl 112
law 8534
subst 2308 112 70 8533 8535
= 348 238
imp 4551 3754
imp 8538 89
imp 8539 89
imp 733 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8409 2095
imp 8548 8549
imp 8513 104
imp 4645 8551
all 8552
spec 8553 5 2150
spec 8550 1 8554
= 127 69
imp 8556 89
imp 8241 8557
mp 8241 2150 2150
intro 8559
intro 8560
mp 8558 2150 8561
intro 8562
dne 8563
mp 8241 8555 8564
mp 5185 2150 2150
intro 8566
intro 8567
mp 8426 2150 8568
intro 8569
dne 8570
mp 5185 8565 8571
subst 8537 5 1 8572 2622
subst 2617 70 112 8536 8573
mp 8556 2150 2150
intro 8575
intro 8576
mp 8558 2150 8577
intro 8578
dne 8579
subst 2959 69 112 8574 8580
mp 8527 2150 8581
intro 8582
gen 8583
mp 8429 8526 8584
intro 8585
dne 8586
mp 8423 2150 8587
intro 8588
gen 8589
mp 8341 8422 8590
intro 8591
dne 8592
mp 37 2150 8593
intro 8594
gen 8595
mp 8318 8324 8596
intro 8597
dne 8598
intro 8599
intro 8600
gen 8601
gen 8602
intro 8603
gen 8604
mp 8302 8316 8605
mp 1800 8285 8606
intro 8607
imp 8335 8425
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
= 127 238
imp 8614 89
imp 5185 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
* 829 17
s 8621
= 7 8622
imp 8623 89
all 8624
imp 8625 89
* 1 8622
+ 8627 5
= 112 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 8626 8633
imp 8634 89
imp 8635 89
all 8636
= 364 318
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 307 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
all 8647
spec 335 5 2150
spec 8648 1 8649
spec 333 127 8650
= 364 2482
imp 8652 89
imp 8409 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
spec 8656 1 2150
= 127 726
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 724 8664
imp 8665 89
= 512 318
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 307 8671
imp 8672 89
= 519 988
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 986 8678
imp 8679 89
imp 1110 8680
all 8681
imp 8673 8682
imp 3565 8683
all 8684
all 8685
= 169 3570
imp 8687 89
all 8688
imp 8689 89
+ 3575 17
= 127 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8690 8696
imp 8697 89
imp 8698 89
imp 8686 8699
imp 8700 89
imp 8701 89
imp 8666 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
spec 5183 17 2150
s 2381
= 718 8709
imp 8710 89
all 8711
imp 8712 89
* 1 8709
+ 8714 51
= 112 8715
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 8713 8720
imp 8721 89
* 980 364
s 8723
= 979 8724
imp 8725 89
all 8726
imp 8727 89
* 1 8724
+ 8729 977
= 512 8730
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 8728 8735
imp 8736 89
imp 1110 8737
all 8738
imp 803 8739
imp 1279 8740
all 8741
all 8742
imp 8743 8636
imp 8744 89
imp 8745 89
imp 8722 8746
imp 8747 89
spec 8705 5 2150
mp 8722 2150 2150
= 665 3738
imp 8751 89
all 8752
imp 8753 89
= 7 384
imp 8755 89
all 8756
imp 8757 89
* 1 384
+ 8759 5
= 512 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8758 8765
imp 8766 89
* 840 512
s 8768
= 979 8769
imp 8770 89
all 8771
imp 8772 89
* 1 8769
+ 8774 977
= 519 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8773 8780
imp 8781 89
imp 1827 8782
all 8783
imp 8767 8784
imp 8754 8785
* 980 519
s 8787
= 979 8788
imp 8789 89
all 8790
imp 8791 89
* 1 8788
+ 8793 977
= 690 8794
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 8792 8799
imp 8800 89
imp 1110 8801
all 8802
imp 528 8803
imp 3665 8804
all 8805
spec 8806 5 2150
spec 8786 1 8807
= 6604 1376
imp 8809 89
all 8810
imp 8811 89
= 6608 5
imp 8813 89
all 8814
imp 8815 89
imp 8816 3122
imp 2759 8817
= 562 17
imp 8819 89
all 8820
imp 8821 89
imp 108 2900
imp 8822 8823
all 8824
spec 125 6 2150
spec 8825 519 8826
spec 8818 1047 8827
mp 1279 8828 2150
spec 102 519 2150
mp 8812 8829 8830
mp 1380 8808 8831
mp 803 8832 2150
intro 8833
intro 8834
gen 8835
gen 8836
mp 8743 2150 8837
mp 8635 8838 2150
intro 8839
mp 8745 8750 8840
intro 8841
mp 8748 8749 8842
intro 8843
mp 8707 8708 8844
intro 8845
mp 5185 2150 8846
s 2088
+ 8848 1
* 1384 17
s 8850
= 8849 8851
imp 8852 89
all 8853
imp 8854 89
* 1 8851
+ 8856 2088
= 112 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8855 8862
imp 8863 89
= 1351 8851
imp 8865 89
all 8866
imp 8867 89
+ 8856 364
= 112 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 8868 8874
imp 8875 89
* 8060 112
s 8877
= 3041 8878
imp 8879 89
all 8880
imp 8881 89
* 1 8878
+ 8883 512
= 127 8884
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 8882 8889
imp 8890 89
= 7 8878
imp 8892 89
all 8893
imp 8894 89
+ 8883 5
= 127 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8895 8901
imp 8902 89
imp 8903 2959
imp 8891 8904
* 3669 127
s 8906
= 169 8907
imp 8908 89
all 8909
imp 8910 89
* 1 8907
+ 8912 17
= 364 8913
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 8911 8918
imp 8919 89
= 7 8907
imp 8921 89
all 8922
imp 8923 89
+ 8912 5
= 364 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 8924 8930
imp 8931 89
imp 8932 104
imp 8920 8933
all 8934
= 169 384
imp 8936 89
all 8937
imp 8938 89
+ 8759 17
= 512 8940
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8939 8945
imp 8946 89
imp 8767 104
imp 8947 8948
all 8949
all 8950
= 519 462
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 460 8956
imp 8957 89
= 519 617
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
imp 616 8963
imp 8964 89
imp 8965 104
imp 8958 8966
all 8967
all 8968
all 8969
spec 630 17 2150
spec 8970 5 8971
spec 8951 563 8972
spec 8935 127 8973
spec 8905 238 8974
mp 8876 8975 2150
= 112 8242
= 979 8878
imp 8978 89
all 8979
imp 8980 89
+ 8883 977
= 127 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 8981 8987
imp 8988 89
imp 8489 8989
= 3041 829
imp 8991 89
all 8992
imp 8993 89
= 3054 1047
imp 8995 89
all 8996
imp 8997 89
* 1047 112
s 8999
= 7 9000
imp 9001 89
all 9002
imp 9003 89
* 1 9000
+ 9005 5
= 127 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9004 9011
imp 9012 89
= 1 5210
= 979 8907
imp 9015 89
all 9016
imp 9017 89
+ 8912 977
= 364 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9018 9024
imp 9025 89
imp 9014 9026
all 9027
imp 9013 9028
imp 8998 9029
imp 1380 8740
all 9031
spec 9032 364 2150
spec 9030 1 9033
spec 92 563 2150
mp 8994 9034 9035
mp 8635 9036 2150
spec 8990 112 9037
mp 8977 9038 2150
mp 8864 8976 9039
mp 8614 8847 9040
intro 9041
mp 8617 8659 9042
intro 9043
mp 8658 2150 9044
intro 9045
gen 9046
mp 8637 8651 9047
intro 9048
dne 9049
intro 9050
mp 1263 2150 2150
intro 9052
intro 9053
mp 1750 2150 9054
intro 9055
dne 9056
mp 1263 9051 9057
intro 9058
mp 1144 2150 2150
intro 9060
intro 9061
mp 1750 2150 9062
intro 9063
dne 9064
mp 1144 9059 9065
intro 9066
mp 1751 2150 2150
intro 9068
intro 9069
mp 1753 2150 9070
intro 9071
dne 9072
mp 1751 9067 9073
intro 9074
mp 733 2150 2150
intro 9076
intro 9077
mp 1753 2150 9078
intro 9079
dne 9080
mp 733 9075 9081
intro 9082
mp 1754 9083 2150
mp 8620 2150 9084
intro 9085
gen 9086
mp 1756 2150 9087
intro 9088
dne 9089
mp 8613 2150 9090
intro 9091
gen 9092
mp 1759 2150 9093
intro 9094
dne 9095
intro 9096
intro 9097
gen 9098
gen 9099
gen 9100
mp 1784 8608 9101
intro 9102
= 5 51
= 17 51
= 562 8709
imp 9106 89
all 9107
imp 9108 89
+ 8714 127
= 112 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9109 9115
imp 9116 89
= 7 8709
imp 9118 89
all 9119
imp 9120 89
+ 8714 5
= 112 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 9121 9127
imp 9128 89
imp 9129 2244
imp 9117 9130
s 6484
= 169 9132
imp 9133 89
all 9134
imp 9135 89
* 1 9132
+ 9137 17
= 127 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9136 9143
imp 9144 89
= 7 9132
imp 9146 89
all 9147
imp 9148 89
+ 9137 5
= 127 9150
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
imp 9149 9155
imp 9156 89
imp 9157 104
imp 9145 9158
all 9159
= 512 462
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 460 9165
imp 9166 89
= 512 617
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 616 9172
imp 9173 89
imp 9174 104
imp 9167 9175
all 9176
all 9177
all 9178
spec 630 5 2150
spec 9179 1 9180
spec 628 0 9181
spec 9160 17 9182
spec 9131 51 9183
mp 1190 9184 2150
mp 733 9185 2150
intro 9186
mp 1190 2150 2150
intro 9188
intro 9189
mp 1737 2150 9190
intro 9191
dne 9192
mp 1190 9187 9193
intro 9194
mp 1116 2150 2150
intro 9196
intro 9197
mp 1737 2150 9198
intro 9199
dne 9200
mp 1116 9195 9201
intro 9202
mp 1738 2150 2150
intro 9204
intro 9205
mp 1740 2150 9206
intro 9207
dne 9208
mp 1738 9203 9209
intro 9210
mp 1740 2150 9078
intro 9212
dne 9213
mp 733 9211 9214
intro 9215
mp 1741 9216 2150
mp 9105 2150 9217
intro 9218
gen 9219
mp 1743 2150 9220
intro 9221
dne 9222
mp 9104 2150 9223
intro 9224
gen 9225
mp 1746 2150 9226
intro 9227
dne 9228
intro 9229
gen 9230
mp 1749 9103 9231
intro 9232
= 562 1685
imp 9234 89
all 9235
imp 9236 89
+ 1690 127
= 17 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9237 9243
imp 9244 89
imp 9245 89
imp 1683 9246
imp 9247 89
imp 9248 89
imp 733 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 1734 104
imp 9257 9258
all 9259
spec 1591 51 2150
spec 9260 1 9261
spec 9259 51 9262
mp 1734 9263 2150
mp 1710 9264 2150
intro 9265
gen 9266
mp 1736 9233 9267
intro 9268
+ 9132 1
= 9270 1685
imp 9271 89
all 9272
imp 9273 89
+ 1690 6484
= 17 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9274 9280
imp 9281 89
imp 9282 89
imp 1683 9283
imp 9284 89
imp 9285 89
imp 733 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 1249 9294
spec 869 0 2150
spec 9295 51 9296
mp 772 9297 2150
subst 1734 4228 51 4243 9298
mp 1710 9269 9299
intro 9300
imp 1380 1628
all 9302
all 9303
imp 9304 1400
imp 9305 89
imp 9306 89
imp 733 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 1380 757
all 9316
all 9317
= 665 1386
imp 9319 89
all 9320
imp 9321 89
+ 1391 112
= 17 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 9322 9328
imp 9329 89
imp 9330 89
imp 9318 9331
imp 9332 89
imp 9333 89
imp 733 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 1310
imp 9315 9343
imp 1916 9344
all 9345
all 9346
all 9347
imp 1675 9348
all 9349
imp 737 1628
all 9351
all 9352
imp 9353 5040
imp 9354 89
imp 9355 89
imp 733 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 1249 1310
imp 9364 9365
imp 5027 9366
all 9367
all 9368
all 9369
ind 1675
= 64 51
imp 9353 1191
imp 9373 89
imp 9374 89
imp 733 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9383 1203
spec 1237 717 2150
spec 9384 5 9385
mp 9364 9386 2150
subst 2027 5 51 9387 3277
spec 1250 1 2150
mp 1249 9389 2150
subst 2047 1 51 9390 2250
subst 5101 51 1 9391 4243
subst 9372 51 5 9388 9392
refl 59
law 9394
subst 1885 59 51 9393 9395
subst 2244 51 59 9396 5099
intro 9397
intro 9398
intro 9399
gen 9400
gen 9401
gen 9402
mp 9370 9371 9403
= 112 69
imp 3700 1628
all 9406
all 9407
imp 9408 5174
imp 9409 89
imp 9410 89
imp 733 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
all 9420
imp 683 1628
all 9422
all 9423
imp 9424 817
imp 9425 89
imp 9426 89
imp 733 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
spec 973 717 2150
spec 9438 127 9439
= 127 348
imp 3734 757
all 9442
all 9443
imp 9444 8398
imp 9445 89
imp 9446 89
imp 733 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
spec 873 364 2150
= 364 2078
= 512 1
= 5209 1
* 3656 59
* 3879 69
= 9463 1
* 829 1
* 1613 9465
* 17 717
* 9467 3569
= 3655 9468
imp 3770 1628
all 9470
all 9471
= 3054 3777
imp 9473 89
all 9474
imp 9475 89
+ 3782 519
= 17 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 9476 9482
imp 9483 89
imp 9484 89
imp 9472 9485
imp 9486 89
imp 9487 89
imp 733 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 3734 1628
all 9497
all 9498
= 562 3740
imp 9500 89
all 9501
imp 9502 89
+ 3745 127
= 17 9504
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 9503 9509
imp 9510 89
imp 9511 89
imp 9499 9512
imp 9513 89
imp 9514 89
imp 733 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 3812 1628
all 9524
all 9525
imp 9526 5508
imp 9527 89
imp 9528 89
imp 733 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 3847 1628
all 9538
all 9539
= 665 3853
imp 9541 89
all 9542
imp 9543 89
+ 3858 112
= 17 9545
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 9544 9550
imp 9551 89
imp 9552 89
imp 9540 9553
imp 9554 89
imp 9555 89
imp 733 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
= 1 9467
imp 9564 9565
imp 9537 9566
imp 3889 1628
all 9568
all 9569
imp 9570 4703
imp 9571 89
imp 9572 89
imp 733 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 3924 1628
all 9582
all 9583
= 665 3930
imp 9585 89
all 9586
imp 9587 89
+ 3935 112
= 17 9589
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
imp 9588 9594
imp 9595 89
imp 9596 89
imp 9584 9597
imp 9598 89
imp 9599 89
imp 733 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
= 1 1613
imp 9608 9609
imp 9581 9610
all 9611
imp 1016 1628
all 9613
all 9614
imp 9615 1035
imp 9616 89
imp 9617 89
imp 733 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 1051 1628
all 9627
all 9628
imp 9629 1521
imp 9630 89
imp 9631 89
imp 733 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 9609
imp 9626 9641
all 9642
all 9643
spec 1539 717 2150
spec 9644 512 9645
spec 9612 5 9646
spec 9567 127 9647
mp 9523 9648 2150
mp 9496 9649 2150
subst 2336 127 1613 9650 3090
* 9467 1
= 9652 9468
imp 3770 757
all 9654
all 9655
= 3041 3777
imp 9657 89
all 9658
imp 9659 89
+ 3782 512
= 17 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9660 9666
imp 9667 89
imp 9668 89
imp 9656 9669
imp 9670 89
imp 9671 89
imp 733 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 3812 757
all 9681
all 9682
imp 9683 4634
imp 9684 89
imp 9685 89
imp 733 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 3847 757
all 9695
all 9696
imp 9697 9553
imp 9698 89
imp 9699 89
imp 733 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
= 1 3569
imp 9708 9709
imp 9694 9710
imp 3889 757
all 9712
all 9713
imp 9714 4703
imp 9715 89
imp 9716 89
imp 733 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 3924 757
all 9726
all 9727
imp 9728 9597
imp 9729 89
imp 9730 89
imp 733 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
= 1 3704
imp 9739 9740
imp 9725 9741
all 9742
spec 1611 512 2150
spec 9743 1 9744
spec 9711 112 9745
mp 9455 9746 2150
mp 9680 9747 2150
subst 2308 112 9465 9748 8535
refl 9466
law 9750
subst 9653 9465 112 9749 9751
subst 9469 1613 127 9651 9752
subst 3654 2078 9466 9753 3977
* 1 1206
+ 9755 9755
+ 64 9756
+ 64 9757
= 1 9468
= 9468 1
+ 1 4026
* 2373 9761
+ 17 17
+ 5 906
* 9763 9764
= 9765 1
+ 64 9755
+ 9767 9767
* 5 5707
+ 977 9769
+ 9770 9770
= 9771 1
+ 9755 9767
+ 64 9773
+ 9769 9770
+ 977 9775
+ 977 1
= 9776 9777
+ 9769 9777
+ 9769 1
+ 977 9780
= 9779 9781
* 17 5717
+ 9783 8
+ 9783 1
+ 5 9785
= 9784 9786
all 9787
spec 34 9755 2150
spec 9788 64 9789
spec 9782 9755 9790
refl 9774
law 9792
subst 9778 9773 9757 9791 9793
+ 9770 1
= 9795 9781
+ 5678 5
+ 9797 1
+ 5678 8
= 9798 9799
all 9800
spec 23 64 2150
spec 9801 9755 9802
spec 9796 9767 9803
subst 9772 9774 9758 9794 9804
* 5 9761
+ 9806 9806
* 17 9764
+ 9808 9808
= 9809 1
+ 9767 9806
+ 9770 9808
= 9812 9795
= 9808 1
* 5 4026
+ 59 9815
* 17 906
+ 69 9817
= 9818 1
+ 64 9815
+ 977 9817
= 9821 9777
= 9817 1
* 64 512
* 977 1
* 5 70
= 9825 9826
spec 86 1 2150
spec 85 5 9828
spec 9827 512 9829
* 59 512
* 69 519
* 1 519
= 9832 9833
= 70 1414
spec 66 5 2150
spec 9835 1 9836
refl 9831
law 9838
subst 9834 59 64 9837 9839
= 1 9832
spec 4039 1 4040
spec 84 512 9842
subst 9841 9831 9815 9843 9839
subst 9823 9831 9824 9840 9844
subst 9823 9824 9755 9830 9845
refl 9820
law 9847
subst 9822 9815 9755 9846 9848
+ 1 9817
= 9818 9850
refl 9816
law 9852
subst 9851 59 64 9837 9853
subst 9819 9820 9767 9849 9854
* 112 8
+ 148 238
= 9856 9857
all 9858
spec 74 5 2150
spec 9859 1 9860
spec 72 4026 9861
subst 9814 9816 9767 9855 9862
refl 9811
law 9864
subst 9813 9806 9767 9863 9865
+ 1 9808
= 9809 9867
refl 9807
law 9869
subst 9868 9806 9767 9863 9870
subst 9810 9811 9768 9866 9871
* 9763 1
+ 70 70
= 9873 9874
spec 4076 5 4077
spec 9875 9761 9876
subst 9766 9807 9768 9872 9877
subst 9766 9768 9758 9805 9878
* 2373 9465
* 9763 3569
= 9881 9873
= 3569 1
* 4184 1
* 6601 5
= 9885 1
+ 55 4025
+ 719 2743
= 9888 1
+ 1 4025
+ 5 2743
= 9891 8
= 4142 9833
spec 66 512 2150
spec 9893 1 9894
refl 9890
law 9896
subst 9892 4025 4026 9895 9897
+ 1 2743
= 9888 9899
spec 56 1 2150
refl 9887
law 9902
subst 9900 55 1 9901 9903
subst 9889 9890 9761 9898 9904
* 6601 1
+ 55 4142
= 9906 9907
spec 2404 512 2405
spec 9908 1 9909
subst 9886 9887 9761 9905 9910
= 3569 64
= 1047 1
+ 1 519
= 4199 9914
spec 15 512 2150
spec 9915 51 9916
= 1 6615
= 6615 1
= 6743 193
add0 512
law 9921
refl 4286
law 9923
subst 9920 4285 512 9922 9924
addS 512 0
law 9926
subst 9919 4286 829 9925 9927
refl 4280
law 9929
subst 9918 4280 829 9928 9930
subst 9913 4280 4184 9917 9931
refl 9465
law 9933
subst 9912 829 4184 9932 9934
subst 9883 9884 9761 9911 9935
refl 9880
law 9937
subst 9882 9465 9761 9936 9938
* 1 3569
= 9468 9940
= 9467 1
* 5 2376
* 17 2376
= 9944 1
* 5 51
+ 9946 9946
* 17 51
+ 9948 9948
= 9949 1
+ 5 9946
+ 17 9948
= 9952 25
spec 53 5 2150
refl 9951
law 9955
subst 9953 9946 5 9954 9956
+ 1 9948
= 9949 9958
refl 9947
law 9960
subst 9959 9946 5 9954 9961
subst 9950 9951 2373 9957 9962
* 17 216
+ 9948 70
= 9964 9965
spec 9859 51 9860
spec 9966 51 9967
subst 9945 9947 2373 9963 9968
= 9467 70
refl 1613
law 9971
subst 9970 717 2376 2425 9972
subst 9942 9943 2373 9969 9973
subst 9941 1613 2373 9974 9751
subst 9760 9880 9762 9939 9975
subst 9760 9762 9758 9879 9976
subst 9759 9466 9758 9977 9751
* 4098 64
* 6473 977
= 9980 1
* 51 64
* 4097 64
+ 9982 9983
* 51 977
* 6472 977
+ 9985 9986
= 9987 1
+ 64 9983
+ 977 9986
= 9990 9777
= 9986 1
* 4096 64
+ 9982 9993
* 6471 977
+ 9985 9995
= 9996 1
+ 64 9993
+ 977 9995
= 9999 9777
= 9995 1
* 512 64
+ 10002 10002
* 519 977
+ 10004 10004
= 10005 1
+ 9755 10002
+ 9769 10004
= 10008 9780
= 10004 1
* 1 2716
* 5 6195
= 10012 59
spec 9893 5 9894
refl 10011
law 10015
subst 10013 2716 1206 10014 10016
* 4026 5
* 906 1
* 5 4142
= 10019 10020
spec 85 512 9828
spec 10021 5 10022
* 4025 5
* 2743 17
= 10025 1414
refl 10024
law 10027
subst 10026 4025 4026 9895 10028
= 1 10025
* 2770 1
* 690 59
= 10031 10032
all 10033
spec 86 512 2150
spec 10034 1 10035
spec 4359 5 10036
subst 10030 10024 10002 10037 10028
subst 10010 10024 10018 10029 10038
subst 10010 10018 10011 10023 10039
subst 10010 10011 9755 10017 10040
refl 10007
law 10042
subst 10009 10002 9755 10041 10043
+ 1 10004
= 10005 10045
refl 10003
law 10047
subst 10046 10002 9755 10041 10048
subst 10006 10007 9756 10044 10049
* 6471 1
+ 4142 4142
= 10051 10052
+ 690 5
* 10054 1
+ 6190 59
= 10055 10056
all 10057
spec 80 512 2150
spec 10058 512 10059
spec 10053 64 10060
subst 10001 10003 9756 10050 10061
refl 9998
law 10063
subst 10000 9993 9756 10062 10064
+ 1 9995
= 9996 10066
spec 56 64 2150
refl 9994
law 10069
subst 10067 9982 64 10068 10070
subst 9997 9998 9757 10065 10071
* 6472 1
+ 55 10051
= 10073 10074
spec 2404 4096 2405
spec 10075 64 10076
subst 9992 9994 9757 10072 10077
refl 9989
law 10079
subst 9991 9983 9757 10078 10080
+ 1 9986
= 9987 10082
refl 9984
law 10084
subst 10083 9982 64 10068 10085
subst 9988 9989 9758 10081 10086
* 6473 1
+ 55 10073
= 10088 10089
spec 2404 4097 2405
spec 10090 64 10091
subst 9981 9984 9758 10087 10092
* 4098 59
* 6473 69
= 10095 10088
refl 10094
law 10097
subst 10096 59 64 9837 10098
* 1 69
= 9463 10100
= 3879 1
= 6676 1
= 6680 1
= 6683 216
+ 519 216
+ 51 4199
= 10106 10107
+ 690 8
+ 5 6604
= 10109 10110
all 10111
spec 34 512 2150
spec 10112 51 10113
spec 10108 512 10114
refl 4193
law 10116
subst 10105 4192 4097 10115 10117
+ 6601 1
= 10119 10107
spec 4214 512 4215
spec 10120 4184 10121
subst 10104 4193 4098 10118 10122
= 6696 1
= 6700 10119
= 6695 1
= 6705 1
= 6709 216
spec 56 512 2150
refl 4235
law 10130
subst 10128 4231 512 10129 10131
+ 1 6704
= 6705 10133
refl 4232
law 10135
subst 10134 4228 51 4243 10136
subst 10127 4235 4184 10132 10137
spec 4250 512 4256
subst 10126 4232 4184 10138 10139
refl 4225
law 10141
subst 10125 4221 4184 10140 10142
+ 1 6695
= 6696 10144
refl 4222
law 10146
subst 10145 4221 4184 10140 10147
subst 10124 4225 4188 10143 10148
spec 2399 4184 2406
subst 10103 4222 4188 10149 10150
subst 10103 4188 4098 10123 10151
= 6736 2397
refl 4272
law 10154
subst 10153 829 4184 9932 10155
* 1 1047
= 3879 10157
refl 3656
law 10159
subst 10158 717 2376 2425 10160
subst 10102 4272 4185 10156 10161
subst 10102 4185 4098 10152 10162
refl 9462
law 10164
subst 10101 3656 4098 10163 10165
subst 9464 10094 9979 10099 10166
subst 9464 9979 9758 10093 10167
subst 9464 9758 9466 9978 10168
subst 9464 9466 2078 9754 10169
* 3879 1
= 10171 9463
imp 9683 8502
imp 10173 89
imp 10174 89
imp 733 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 8424
imp 9537 10184
imp 3842 10185
= 665 3894
imp 10187 89
all 10188
imp 10189 89
+ 3899 112
= 17 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 10190 10196
imp 10197 89
imp 10198 89
imp 9714 10199
imp 10200 89
imp 10201 89
imp 733 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 8377
imp 9581 10211
imp 5268 10212
all 10213
= 1351 5307
imp 10215 89
all 10216
imp 10217 89
+ 5312 364
= 17 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10218 10224
imp 10225 89
imp 10226 89
imp 5305 10227
imp 10228 89
imp 10229 89
imp 733 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 5302 1628
all 10239
all 10240
imp 10241 7532
imp 10242 89
imp 10243 89
imp 733 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 5302 757
all 10253
all 10254
= 665 5307
imp 10256 89
all 10257
imp 10258 89
+ 5312 112
= 17 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10259 10265
imp 10266 89
imp 10267 89
imp 10255 10268
imp 10269 89
imp 10270 89
imp 733 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 1310
imp 10252 10280
imp 10238 10281
all 10282
all 10283
spec 10284 17 2150
spec 10214 5 10285
spec 10186 1 10286
mp 3765 10287 2150
mp 9523 10288 2150
mp 9455 10289 2150
subst 2008 17 59 10290 3322
subst 10172 59 17 10291 10165
subst 9461 9462 2078 10170 10292
= 3656 3656
imp 3880 5572
imp 5244 10295
imp 3842 10296
imp 3957 5619
imp 3955 10298
imp 5268 10299
all 10300
imp 5370 1415
imp 5368 10302
imp 10238 10303
all 10304
all 10305
spec 1421 512 2150
spec 10306 17 10307
spec 10301 364 10308
spec 10297 3656 10309
mp 3765 10310 2150
mp 3802 10311 2150
mp 10294 10312 10160
subst 9460 3657 2078 10293 10313
mp 9459 2150 10314
intro 10315
gen 10316
mp 9457 9458 10317
intro 10318
dne 10319
mp 9441 2150 10320
intro 10321
gen 10322
mp 9421 9440 10323
intro 10324
dne 10325
mp 9405 2150 10326
intro 10327
gen 10328
mp 3597 3598 10329
intro 10330
dne 10331
intro 10332
intro 10333
intro 10334
gen 10335
gen 10336
gen 10337
intro 10338
gen 10339
mp 9350 9404 10340
mp 1676 9301 10341
intro 10342
* 563 127
s 10344
+ 10345 1
= 10346 1060
imp 10347 89
all 10348
imp 10349 89
+ 1065 10344
= 17 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 10350 10356
imp 10357 89
imp 10358 89
imp 1595 10359
imp 10360 89
imp 10361 89
imp 733 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 9318 1400
imp 10371 89
imp 10372 89
imp 733 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 9342 104
imp 10381 10382
imp 8056 757
all 10384
all 10385
= 562 8062
imp 10387 89
all 10388
imp 10389 89
+ 8067 127
= 17 10391
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 10390 10396
imp 10397 89
imp 10398 89
imp 10386 10399
imp 10400 89
imp 10401 89
imp 733 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10386 8100
imp 10411 89
imp 10412 89
imp 733 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 104
imp 10410 10422
all 10423
spec 1591 168 2150
spec 10424 1 10425
spec 10383 738 10426
mp 1606 10427 2150
* 829 112
s 10429
+ 10430 1
= 10431 1386
imp 10432 89
all 10433
imp 10434 89
+ 1391 10429
= 17 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 10435 10441
imp 10442 89
imp 10443 89
imp 9318 10444
imp 10445 89
imp 10446 89
imp 733 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 1669 10455
spec 869 17 2150
spec 10456 5 10457
mp 1587 10458 2150
mp 10370 10428 10459
intro 10460
intro 10461
gen 10462
gen 10463
gen 10464
mp 1612 10343 10465
intro 10466
imp 1595 1264
imp 10468 89
imp 10469 89
imp 733 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 1606 104
imp 10478 10479
all 10480
all 10481
imp 1591 10482
all 10483
imp 760 5040
imp 10485 89
imp 10486 89
imp 733 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 1249 104
imp 10495 10496
all 10497
all 10498
ind 1591
spec 1250 5 2150
mp 10495 10501 2150
subst 2095 51 1 9391 10502
intro 10503
intro 10504
gen 10505
gen 10506
mp 10499 10500 10507
= 17 288
imp 10509 89
imp 1669 10510
imp 10511 89
imp 10512 89
all 10513
imp 3565 757
all 10515
all 10516
imp 10517 3584
imp 10518 89
imp 10519 89
imp 733 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
= 5 571
imp 10529 89
imp 10528 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 9342 10535
spec 1575 17 2150
spec 10536 5 10537
mp 10478 10538 2150
= 17 571
imp 10540 89
imp 10528 10541
imp 10542 89
imp 10543 89
all 10544
imp 3700 757
all 10546
all 10547
imp 10548 5174
imp 10549 89
imp 10550 89
imp 733 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
* 563 1
= 5 10560
imp 10561 89
imp 10559 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10421 10567
spec 1575 112 2150
spec 10568 5 10569
mp 10381 10570 2150
= 127 1
* 563 17
= 10573 1
mp 10540 2150 2150
intro 10575
intro 10576
mp 10542 2150 10577
intro 10578
dne 10579
subst 2008 17 571 10580 3322
= 10573 10560
= 562 3570
imp 10583 89
all 10584
imp 10585 89
+ 3575 127
= 17 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 10586 10592
imp 10593 89
imp 10594 89
imp 10517 10595
imp 10596 89
imp 10597 89
imp 733 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
= 1351 3705
imp 10607 89
all 10608
imp 10609 89
+ 3710 364
= 17 10611
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 10610 10616
imp 10617 89
imp 10618 89
imp 10548 10619
imp 10620 89
imp 10621 89
imp 733 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10559 2095
imp 10630 10631
imp 9444 9512
imp 10633 89
imp 10634 89
imp 733 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 9455 104
imp 10643 10644
all 10645
spec 10646 5 2150
spec 10632 1 10647
= 112 568
imp 10649 89
imp 10606 10650
mp 10606 2150 2150
intro 10652
intro 10653
mp 10651 2150 10654
intro 10655
dne 10656
mp 10606 10648 10657
mp 10528 2150 2150
intro 10659
intro 10660
mp 10542 2150 10661
intro 10662
dne 10663
mp 10528 10658 10664
refl 568
law 10666
subst 10582 5 1 10665 10667
subst 10574 571 17 10581 10668
mp 10649 2150 2150
intro 10670
intro 10671
mp 10651 2150 10672
intro 10673
dne 10674
subst 10572 568 17 10669 10675
mp 8423 2150 10676
intro 10677
gen 10678
mp 10545 10571 10679
intro 10680
dne 10681
mp 37 2150 10682
intro 10683
gen 10684
mp 10514 10539 10685
intro 10686
dne 10687
intro 10688
intro 10689
gen 10690
gen 10691
intro 10692
gen 10693
mp 10484 10508 10694
mp 1592 10467 10695
intro 10696
imp 10514 89
= 112 571
imp 10699 89
imp 10528 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
s 10573
= 7 10706
imp 10707 89
all 10708
imp 10709 89
* 1 10706
+ 10711 5
= 112 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10710 10717
imp 10718 89
imp 10719 89
all 10720
spec 333 112 8650
= 127 10560
imp 10723 89
imp 10559 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
spec 10727 1 2150
= 512 749
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 747 10735
imp 10736 89
imp 8673 10737
imp 1279 10738
all 10739
all 10740
= 169 1284
imp 10742 89
all 10743
imp 10744 89
+ 1289 17
= 127 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10745 10751
imp 10752 89
imp 10753 89
imp 10741 10754
imp 10755 89
imp 10756 89
imp 8666 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
spec 10526 17 2150
* 741 127
s 10764
= 740 10765
imp 10766 89
all 10767
imp 10768 89
* 1 10765
+ 10770 738
= 364 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10769 10776
imp 10777 89
imp 803 10778
imp 1016 10779
all 10780
all 10781
imp 10782 10720
imp 10783 89
imp 10784 89
imp 8722 10785
imp 10786 89
spec 10760 5 2150
= 665 1376
imp 10789 89
all 10790
imp 10791 89
+ 5112 1
= 10793 8724
imp 10794 89
all 10795
imp 10796 89
+ 8729 2992
= 512 10798
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 10797 10803
imp 10804 89
imp 8767 10805
imp 10792 10806
* 741 512
s 10808
= 740 10809
imp 10810 89
all 10811
imp 10812 89
* 1 10809
+ 10814 738
= 519 10815
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
imp 10813 10820
imp 10821 89
imp 528 10822
imp 8056 10823
all 10824
spec 10825 5 2150
spec 10807 1 10826
= 4199 1047
imp 10828 89
all 10829
imp 10830 89
= 6604 5
imp 10832 89
all 10833
imp 10834 89
imp 10835 3122
imp 2732 10836
spec 8825 512 8826
spec 10837 829 10838
mp 1016 10839 2150
spec 102 512 2150
mp 10831 10840 10841
mp 1051 10827 10842
mp 803 10843 2150
intro 10844
intro 10845
gen 10846
gen 10847
mp 10782 2150 10848
mp 10719 10849 2150
intro 10850
mp 10784 8750 10851
intro 10852
mp 10787 10788 10853
intro 10854
mp 10762 10763 10855
intro 10856
mp 10528 2150 10857
+ 1021 1
* 1058 17
s 10860
= 10859 10861
imp 10862 89
all 10863
imp 10864 89
* 1 10861
+ 10866 1020
= 112 10867
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 10865 10872
imp 10873 89
= 562 10861
imp 10875 89
all 10876
imp 10877 89
+ 10866 127
= 112 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 10878 10884
imp 10885 89
* 1384 112
s 10887
= 1351 10888
imp 10889 89
all 10890
imp 10891 89
* 1 10888
+ 10893 364
= 127 10894
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
imp 10892 10899
imp 10900 89
= 7 10888
imp 10902 89
all 10903
imp 10904 89
+ 10893 5
= 127 10906
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 10905 10911
imp 10912 89
imp 10913 10572
imp 10901 10914
* 8060 127
s 10916
= 169 10917
imp 10918 89
all 10919
imp 10920 89
* 1 10917
+ 10922 17
= 364 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10921 10928
imp 10929 89
= 7 10917
imp 10931 89
all 10932
imp 10933 89
+ 10922 5
= 364 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 10934 10940
imp 10941 89
imp 10942 104
imp 10930 10943
all 10944
spec 8951 561 8972
spec 10945 112 10946
spec 10915 571 10947
mp 10886 10948 2150
= 1351 563
imp 10950 89
all 10951
imp 10952 89
= 7 10430
imp 10954 89
all 10955
imp 10956 89
* 1 10430
+ 10958 5
= 127 10959
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
imp 10957 10964
imp 10965 89
+ 1284 1
= 10967 10888
imp 10968 89
all 10969
imp 10970 89
+ 10893 1283
= 127 10972
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
imp 10971 10977
imp 10978 89
imp 10966 10979
imp 8994 10980
imp 1051 10779
all 10982
spec 10983 127 2150
spec 10981 1 10984
spec 92 561 2150
mp 10953 10985 10986
mp 10719 10987 2150
mp 10874 10949 10988
mp 10699 10858 10989
intro 10990
mp 10702 10730 10991
intro 10992
mp 10729 2150 10993
intro 10994
gen 10995
mp 10721 10722 10996
intro 10997
dne 10998
intro 10999
mp 1434 2150 2150
intro 11001
intro 11002
mp 1541 2150 11003
intro 11004
dne 11005
mp 1434 11000 11006
intro 11007
mp 836 2150 2150
intro 11009
intro 11010
mp 1541 2150 11011
intro 11012
dne 11013
mp 836 11008 11014
intro 11015
mp 1542 2150 2150
intro 11017
intro 11018
mp 1544 2150 11019
intro 11020
dne 11021
mp 1542 11016 11022
intro 11023
mp 1544 2150 9078
intro 11025
dne 11026
mp 733 11024 11027
intro 11028
mp 1545 11029 2150
mp 10705 2150 11030
intro 11031
gen 11032
mp 1547 2150 11033
intro 11034
dne 11035
mp 10698 2150 11036
intro 11037
gen 11038
mp 1550 2150 11039
intro 11040
dne 11041
intro 11042
gen 11043
gen 11044
mp 1576 10697 11045
intro 11046
s 4014
+ 11048 1
= 11049 1060
imp 11050 89
all 11051
imp 11052 89
+ 1065 4014
= 17 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11053 11059
imp 11060 89
imp 11061 89
imp 1508 11062
imp 11063 89
imp 11064 89
imp 733 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
* 5 779
s 11074
+ 11075 1
= 11076 743
imp 11077 89
all 11078
imp 11079 89
+ 748 11074
= 127 11081
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 11080 11086
imp 11087 89
imp 325 11088
imp 1380 11089
all 11090
all 11091
imp 11092 1400
imp 11093 89
imp 11094 89
imp 733 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11092 9331
imp 11104 89
imp 11105 89
imp 733 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 104
imp 11103 11115
* 5 2781
s 11117
+ 11118 1
= 11119 743
imp 11120 89
all 11121
imp 11122 89
+ 748 11117
= 127 11124
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 11123 11129
imp 11130 89
imp 325 11131
imp 8056 11132
all 11133
all 11134
imp 11135 10399
imp 11136 89
imp 11137 89
imp 733 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11135 8100
imp 11147 89
imp 11148 89
imp 733 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 104
imp 11146 11158
all 11159
* 5 3009
s 11161
+ 11162 1
= 11163 743
imp 11164 89
all 11165
imp 11166 89
+ 748 11161
= 127 11168
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 11167 11173
imp 11174 89
imp 325 11175
imp 1016 11176
all 11177
all 11178
imp 11179 1035
imp 11180 89
imp 11181 89
imp 733 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11179 1334
imp 11191 89
imp 11192 89
imp 733 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11201 104
imp 11190 11202
all 11203
all 11204
spec 1504 112 2150
spec 11205 168 11206
spec 11160 1 11207
spec 11116 1533 11208
mp 1532 11209 2150
imp 1279 11089
all 11211
all 11212
imp 11213 1298
imp 11214 89
imp 11215 89
imp 733 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
s 4056
+ 11225 1
= 11226 1386
imp 11227 89
all 11228
imp 11229 89
+ 1391 4056
= 17 11231
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 11230 11236
imp 11237 89
imp 11238 89
imp 11092 11239
imp 11240 89
imp 11241 89
imp 733 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11224 11250
imp 683 11132
all 11252
all 11253
imp 11254 817
imp 11255 89
imp 11256 89
imp 733 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 833 11132
all 11266
all 11267
s 5717
+ 11269 1
= 11270 842
imp 11271 89
all 11272
imp 11273 89
+ 847 5717
= 17 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 11274 11280
imp 11281 89
imp 11282 89
imp 11268 11283
imp 11284 89
imp 11285 89
imp 733 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11265 11294
all 11295
spec 968 112 2150
spec 11296 17 11297
spec 11251 5 11298
mp 1499 11299 2150
mp 11073 11210 11300
intro 11301
intro 11302
gen 11303
gen 11304
gen 11305
gen 11306
mp 1540 11047 11307
intro 11308
imp 1508 1264
imp 11310 89
imp 11311 89
imp 733 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 1532 104
imp 11320 11321
all 11322
all 11323
imp 1503 11324
all 11325
imp 737 921
all 11327
all 11328
imp 11329 5040
imp 11330 89
imp 11331 89
imp 733 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11329 1191
imp 11341 89
imp 11342 89
imp 733 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 104
imp 11340 11352
all 11353
all 11354
ind 1503
imp 737 1462
all 11357
all 11358
imp 11359 1191
imp 11360 89
imp 11361 89
imp 733 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11370 1203
spec 1237 17 2150
spec 11371 1 11372
mp 11351 11373 2150
subst 2047 1 51 11374 2250
spec 11371 5 11372
mp 11340 11376 2150
subst 2095 51 1 11375 11377
intro 11378
intro 11379
gen 11380
gen 11381
mp 11355 11356 11382
= 17 3655
imp 11384 89
imp 11224 11385
imp 11386 89
imp 11387 89
all 11388
imp 3565 11132
all 11390
all 11391
imp 11392 3584
imp 11393 89
imp 11394 89
imp 733 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 5371 89
imp 11403 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11114 11409
imp 11268 1435
imp 11411 89
imp 11412 89
imp 733 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
= 5 4026
imp 11422 89
imp 11201 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11421 11428
all 11429
spec 1487 112 2150
spec 11430 17 11431
spec 11410 5 11432
mp 11320 11433 2150
= 17 3151
imp 11435 89
imp 11403 11436
imp 11437 89
imp 11438 89
all 11439
imp 3700 11176
all 11441
all 11442
imp 11443 5174
imp 11444 89
imp 11445 89
imp 733 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 11423
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11157 11459
imp 833 11176
all 11461
all 11462
imp 11463 1435
imp 11464 89
imp 11465 89
imp 733 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
* 5 3808
s 11475
+ 11476 1
= 11477 743
imp 11478 89
all 11479
imp 11480 89
+ 748 11475
= 127 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 11481 11487
imp 11488 89
imp 325 11489
imp 1016 11490
all 11491
all 11492
imp 11493 1334
imp 11494 89
imp 11495 89
imp 733 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
= 5 9833
imp 11505 89
imp 11504 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11474 11511
all 11512
spec 1487 127 2150
spec 11513 112 11514
spec 11460 5 11515
mp 11103 11516 2150
= 3989 1
mp 11435 2150 2150
intro 11519
intro 11520
mp 11437 2150 11521
intro 11522
dne 11523
subst 2008 17 3151 11524 3322
= 3989 4026
imp 11392 10595
imp 11527 89
imp 11528 89
imp 733 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11443 10619
imp 11538 89
imp 11539 89
imp 733 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 11454 2095
imp 11548 11549
imp 3734 11490
all 11551
all 11552
imp 11553 9512
imp 11554 89
imp 11555 89
imp 733 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11553 8398
imp 11565 89
imp 11566 89
imp 733 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11575 104
imp 11564 11576
all 11577
spec 11578 5 2150
spec 11550 1 11579
= 112 875
imp 11581 89
imp 11537 11582
mp 11537 2150 2150
intro 11584
intro 11585
mp 11583 2150 11586
intro 11587
dne 11588
mp 11537 11580 11589
mp 11403 2150 2150
intro 11591
intro 11592
mp 11437 2150 11593
intro 11594
dne 11595
mp 11403 11590 11596
refl 875
law 11598
subst 11526 5 1 11597 11599
subst 11518 3151 17 11525 11600
mp 11581 2150 2150
intro 11602
intro 11603
mp 11583 2150 11604
intro 11605
dne 11606
subst 10572 875 17 11601 11607
mp 8423 2150 11608
intro 11609
gen 11610
mp 11440 11517 11611
intro 11612
dne 11613
mp 37 2150 11614
intro 11615
gen 11616
mp 11389 11434 11617
intro 11618
dne 11619
intro 11620
intro 11621
gen 11622
gen 11623
intro 11624
gen 11625
mp 11326 11383 11626
gen 11627
mp 1505 11309 11628
intro 11629
imp 11389 89
= 112 3151
imp 11632 89
imp 11403 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
= 127 4026
imp 11639 89
imp 11454 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
spec 11643 1 2150
= 512 11081
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 11080 11651
imp 11652 89
imp 8673 11653
imp 1279 11654
all 11655
all 11656
imp 11657 10754
imp 11658 89
imp 11659 89
imp 8666 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
spec 11401 17 2150
= 1449 10765
imp 11667 89
all 11668
imp 11669 89
+ 10770 1447
= 364 11671
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
imp 11670 11676
imp 11677 89
imp 803 11678
imp 1016 11679
all 11680
all 11681
imp 11682 10720
imp 11683 89
imp 11684 89
imp 8722 11685
imp 11686 89
spec 11663 5 2150
= 11076 8724
imp 11689 89
all 11690
imp 11691 89
+ 8729 11074
= 512 11693
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 11692 11698
imp 11699 89
imp 8767 11700
imp 10792 11701
= 11119 10809
imp 11703 89
all 11704
imp 11705 89
+ 10814 11117
= 519 11707
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 11706 11712
imp 11713 89
imp 528 11714
imp 8056 11715
all 11716
spec 11717 5 2150
spec 11702 1 11718
mp 1051 11719 10842
mp 803 11720 2150
intro 11721
intro 11722
gen 11723
gen 11724
mp 11682 2150 11725
mp 10719 11726 2150
intro 11727
mp 11684 8750 11728
intro 11729
mp 11687 11688 11730
intro 11731
mp 11665 11666 11732
intro 11733
mp 11403 2150 11734
= 1208 10861
imp 11736 89
all 11737
imp 11738 89
+ 10866 1206
= 112 11740
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 11739 11745
imp 11746 89
spec 10915 3151 10947
mp 10886 11748 2150
= 908 10888
imp 11750 89
all 11751
imp 11752 89
+ 10893 906
= 127 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11753 11759
imp 11760 89
imp 10966 11761
imp 8994 11762
imp 1051 11679
all 11764
spec 11765 127 2150
spec 11763 1 11766
mp 10953 11767 10986
mp 10719 11768 2150
mp 11747 11749 11769
mp 11632 11735 11770
intro 11771
mp 11635 11646 11772
intro 11773
mp 11645 2150 11774
intro 11775
gen 11776
mp 10721 10722 11777
intro 11778
dne 11779
intro 11780
mp 1436 2150 11003
intro 11782
dne 11783
mp 1434 11781 11784
intro 11785
mp 938 2150 2150
intro 11787
intro 11788
mp 1436 2150 11789
intro 11790
dne 11791
mp 938 11786 11792
intro 11793
mp 1437 2150 2150
intro 11795
intro 11796
mp 1439 2150 11797
intro 11798
dne 11799
mp 1437 11794 11800
intro 11801
mp 1439 2150 9078
intro 11803
dne 11804
mp 733 11802 11805
intro 11806
mp 1440 11807 2150
mp 11638 2150 11808
intro 11809
gen 11810
mp 1442 2150 11811
intro 11812
dne 11813
mp 11631 2150 11814
intro 11815
gen 11816
mp 1445 2150 11817
intro 11818
dne 11819
intro 11820
gen 11821
gen 11822
gen 11823
mp 1488 11630 11824
intro 11825
imp 1383 8041
imp 11827 89
imp 11828 89
imp 733 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 8056 998
all 11838
all 11839
imp 11840 8076
imp 11841 89
imp 11842 89
imp 733 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11840 8100
imp 11852 89
imp 11853 89
imp 733 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 2095
imp 11851 11863
imp 3668 8129
imp 11865 89
imp 11866 89
imp 733 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 3668 8153
imp 11876 89
imp 11877 89
imp 733 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
imp 11886 104
imp 11875 11887
all 11888
spec 1349 283 2150
spec 11889 5 11890
spec 11864 1414 11891
mp 1411 11892 2150
imp 3568 8187
imp 11894 89
imp 11895 89
imp 733 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
= 1 8199
imp 11840 8217
imp 11906 89
imp 11907 89
imp 733 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11905 11916
imp 11904 11917
= 1 3651
imp 3668 8256
imp 11920 89
imp 11921 89
imp 733 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11919 11930
imp 3730 11931
all 11932
spec 1089 112 2150
spec 11933 17 11934
spec 11918 1 11935
mp 1375 11936 2150
mp 1413 11937 2150
mp 11837 11893 11938
intro 11939
intro 11940
intro 11941
gen 11942
gen 11943
gen 11944
gen 11945
mp 1422 11826 11946
intro 11947
imp 1054 1521
imp 11949 89
imp 11950 89
imp 733 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 104
imp 1275 11960
all 11961
all 11962
imp 1349 11963
all 11964
imp 1001 5040
imp 11966 89
imp 11967 89
imp 733 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 1202 104
imp 11976 11977
all 11978
all 11979
ind 1349
spec 1204 1 2150
mp 1202 11982 2150
subst 2047 1 51 11983 2250
spec 1204 5 2150
mp 11976 11985 2150
subst 2095 51 1 11984 11986
intro 11987
intro 11988
gen 11989
gen 11990
mp 11980 11981 11991
imp 1413 89
all 11993
= 975 975
spec 11993 975 2150
refl 975
law 11997
mp 11995 11996 11998
intro 11999
imp 3595 8337
imp 12001 89
imp 12002 89
all 12003
imp 11840 8365
imp 12005 89
imp 12006 89
imp 733 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 3703 5174
imp 12016 89
imp 12017 89
imp 733 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 8378
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 11905 12031
imp 12015 12032
imp 3737 8398
imp 12034 89
imp 12035 89
imp 733 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 12044 1311
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 11919 12049
imp 11875 12050
all 12051
spec 1320 112 2150
spec 12052 17 12053
spec 12033 1 12054
mp 1916 12055 2150
mp 1413 12056 2150
imp 12026 8425
imp 12058 89
imp 12059 89
all 12060
= 5 8199
imp 3668 8443
imp 12063 89
imp 12064 89
imp 733 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12044 8378
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 11919 12078
imp 12073 12079
imp 3773 8477
imp 12081 89
imp 12082 89
imp 733 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 3815 8502
imp 12092 89
imp 12093 89
imp 733 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 1311
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 3803 12107
imp 12091 12108
all 12109
spec 1320 127 2150
spec 12110 17 12111
spec 12080 5 12112
mp 11851 12113 2150
mp 12062 12114 2150
mp 12058 2150 8530
intro 12116
dne 12117
subst 2308 112 70 12118 8535
imp 12044 2095
imp 3765 12120
imp 3815 4634
imp 12122 89
imp 12123 89
imp 733 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 12102 104
imp 12132 12133
all 12134
spec 12135 5 2150
spec 12121 1 12136
imp 3730 8557
mp 3730 2150 2150
intro 12139
intro 12140
mp 12138 2150 12141
intro 12142
dne 12143
mp 3730 12137 12144
mp 12026 2150 2150
intro 12146
intro 12147
mp 12058 2150 12148
intro 12149
dne 12150
mp 12026 12145 12151
subst 8537 5 1 12152 2622
subst 2617 70 112 12119 12153
mp 12138 2150 8577
intro 12155
dne 12156
subst 2959 69 112 12154 12157
mp 8527 2150 12158
intro 12159
gen 12160
mp 12061 12115 12161
intro 12162
dne 12163
mp 8423 2150 12164
intro 12165
gen 12166
mp 12004 12057 12167
intro 12168
dne 12169
mp 37 2150 12170
intro 12171
gen 12172
mp 11994 12000 12173
intro 12174
dne 12175
intro 12176
intro 12177
gen 12178
gen 12179
intro 12180
gen 12181
mp 11965 11992 12182
mp 1350 11948 12183
intro 12184
imp 3595 8425
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12026 8615
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 12044 8653
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
spec 12198 1 2150
imp 976 8680
all 12202
imp 8673 12203
imp 3565 12204
all 12205
all 12206
imp 12207 8699
imp 12208 89
imp 12209 89
imp 8666 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
spec 12024 17 2150
imp 976 8737
all 12217
imp 803 12218
imp 1279 12219
all 12220
all 12221
imp 12222 8636
imp 12223 89
imp 12224 89
imp 8722 12225
imp 12226 89
spec 12213 5 2150
imp 1413 8782
all 12229
imp 8767 12230
imp 8754 12231
imp 976 8801
all 12233
imp 528 12234
imp 3665 12235
all 12236
spec 12237 5 2150
spec 12232 1 12238
mp 1380 12239 8831
mp 803 12240 2150
intro 12241
intro 12242
gen 12243
gen 12244
mp 12222 2150 12245
mp 8635 12246 2150
intro 12247
mp 12224 8750 12248
intro 12249
mp 12227 12228 12250
intro 12251
mp 12215 12216 12252
intro 12253
mp 12026 2150 12254
= 112 3651
imp 3803 8989
imp 3880 9026
all 12258
imp 9013 12259
imp 8998 12260
imp 1380 12219
all 12262
spec 12263 364 2150
spec 12261 1 12264
mp 8994 12265 9035
mp 8635 12266 2150
spec 12257 112 12267
mp 12256 12268 2150
mp 8864 8976 12269
mp 8614 12255 12270
intro 12271
mp 12192 12201 12272
intro 12273
mp 12200 2150 12274
intro 12275
gen 12276
mp 8637 8651 12277
intro 12278
dne 12279
intro 12280
mp 1265 2150 9054
intro 12282
dne 12283
mp 1263 12281 12284
intro 12285
mp 1054 2150 2150
intro 12287
intro 12288
mp 1265 2150 12289
intro 12290
dne 12291
mp 1054 12286 12292
intro 12293
mp 1266 2150 2150
intro 12295
intro 12296
mp 1268 2150 12297
intro 12298
dne 12299
mp 1266 12294 12300
intro 12301
mp 1268 2150 9078
intro 12303
dne 12304
mp 733 12302 12305
intro 12306
mp 1269 12307 2150
mp 12195 2150 12308
intro 12309
gen 12310
mp 1271 2150 12311
intro 12312
dne 12313
mp 12190 2150 12314
intro 12315
gen 12316
mp 1274 2150 12317
intro 12318
dne 12319
intro 12320
intro 12321
gen 12322
gen 12323
gen 12324
mp 1321 12185 12325
intro 12326
mp 1239 2150 9190
intro 12328
dne 12329
mp 1190 9187 12330
intro 12331
mp 760 2150 2150
intro 12333
intro 12334
mp 1239 2150 12335
intro 12336
dne 12337
mp 760 12332 12338
intro 12339
mp 1240 2150 2150
intro 12341
intro 12342
mp 1242 2150 12343
intro 12344
dne 12345
mp 1240 12340 12346
intro 12347
mp 1242 2150 9078
intro 12349
dne 12350
mp 733 12348 12351
intro 12352
mp 1243 12353 2150
mp 9105 2150 12354
intro 12355
gen 12356
mp 1245 2150 12357
intro 12358
dne 12359
mp 9104 2150 12360
intro 12361
gen 12362
mp 1248 2150 12363
intro 12364
dne 12365
intro 12366
gen 12367
mp 1251 12327 12368
intro 12369
mp 1225 2150 9190
intro 12371
dne 12372
mp 1190 9187 12373
intro 12374
mp 1224 2150 2150
intro 12376
intro 12377
mp 1225 2150 12378
intro 12379
dne 12380
mp 1224 12375 12381
intro 12382
mp 1226 2150 2150
intro 12384
intro 12385
mp 1228 2150 12386
intro 12387
dne 12388
mp 1226 12383 12389
intro 12390
mp 1228 2150 9078
intro 12392
dne 12393
mp 733 12391 12394
intro 12395
mp 1229 12396 2150
mp 9105 2150 12397
intro 12398
gen 12399
mp 1231 2150 12400
intro 12401
dne 12402
mp 9104 2150 12403
intro 12404
gen 12405
mp 1234 2150 12406
intro 12407
dne 12408
intro 12409
gen 12410
gen 12411
mp 1238 12370 12412
intro 12413
mp 1192 2150 9190
intro 12415
dne 12416
mp 1190 9187 12417
intro 12418
mp 1001 2150 2150
intro 12420
intro 12421
mp 1192 2150 12422
intro 12423
dne 12424
mp 1001 12419 12425
intro 12426
mp 1193 2150 2150
intro 12428
intro 12429
mp 1195 2150 12430
intro 12431
dne 12432
mp 1193 12427 12433
intro 12434
mp 1195 2150 9078
intro 12436
dne 12437
mp 733 12435 12438
intro 12439
mp 1196 12440 2150
mp 9105 2150 12441
intro 12442
gen 12443
mp 1198 2150 12444
intro 12445
dne 12446
mp 9104 2150 12447
intro 12448
gen 12449
mp 1201 2150 12450
intro 12451
dne 12452
intro 12453
gen 12454
mp 1205 12414 12455
intro 12456
imp 833 1113
all 12458
all 12459
imp 12460 1435
imp 12461 89
imp 12462 89
imp 733 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
imp 1177 12474
all 12475
imp 1747 89
all 12477
imp 12478 89
ind 1177
spec 12477 51 2150
mp 1127 12481 2150
intro 12482
mp 12479 12480 12483
imp 8296 89
all 12485
imp 12486 89
imp 1110 89
all 12488
* 717 6
s 12490
= 12491 12491
spec 12488 12491 2150
refl 12491
law 12494
mp 12492 12493 12495
intro 12496
imp 1814 9331
imp 12498 89
imp 12499 89
imp 733 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
spec 12509 64 2150
imp 1827 8052
imp 1811 12513
imp 8174 10595
imp 12515 89
imp 12516 89
imp 733 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
= 1057 8062
imp 12526 89
all 12527
imp 12528 89
+ 8067 1055
= 17 12530
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 12529 12535
imp 12536 89
imp 12537 89
imp 8059 12538
imp 12539 89
imp 12540 89
imp 733 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 8201 12549
imp 12525 12550
all 12551
spec 1159 17 2150
spec 12552 5 12553
spec 12514 1 12554
mp 1141 12555 2150
mp 1110 12556 2150
mp 1155 12512 12557
intro 12558
mp 12511 2150 12559
intro 12560
gen 12561
mp 12489 12497 12562
intro 12563
dne 12564
mp 12487 2150 12565
intro 12566
gen 12567
mp 1176 2150 12568
intro 12569
dne 12570
intro 12571
gen 12572
mp 12476 12484 12573
mp 1178 12457 12574
intro 12575
s 5869
+ 12577 1
= 12578 1386
imp 12579 89
all 12580
imp 12581 89
+ 1391 5869
= 17 12583
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 12582 12588
imp 12589 89
imp 12590 89
imp 1814 12591
imp 12592 89
imp 12593 89
imp 733 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
* 364 512
s 12603
+ 12604 1
= 12605 8062
imp 12606 89
all 12607
imp 12608 89
+ 8067 12603
= 17 12610
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 12609 12615
imp 12616 89
imp 12617 89
imp 8059 12618
imp 12619 89
imp 12620 89
imp 733 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
= 7 381
imp 12630 89
all 12631
imp 12632 89
* 1 381
+ 12634 5
= 512 12635
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 12633 12640
imp 12641 89
imp 12642 325
imp 8056 12643
all 12644
all 12645
imp 12646 89
imp 12617 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 528 325
imp 3665 12655
all 12656
all 12657
imp 12658 89
imp 8152 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
= 779 692
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 689 12672
imp 12673 89
imp 12674 325
imp 683 12675
all 12676
all 12677
imp 12678 89
imp 679 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
all 12687
all 12688
spec 715 5 2150
spec 12689 1 12690
spec 713 561 12691
spec 12667 5678 12692
* 512 519
s 12694
+ 12695 1
= 12696 3671
imp 12697 89
all 12698
imp 12699 89
+ 3676 12694
= 17 12701
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
imp 12700 12706
imp 12707 89
imp 12708 89
imp 8116 12709
imp 12710 89
imp 12711 89
imp 733 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
* 519 690
s 12721
+ 12722 1
= 12723 3777
imp 12724 89
all 12725
imp 12726 89
+ 3782 12721
= 17 12728
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 12727 12733
imp 12734 89
imp 12735 89
imp 8464 12736
imp 12737 89
imp 12738 89
imp 733 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
= 112 726
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 724 12752
imp 12753 89
= 512 988
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
imp 986 12759
imp 12760 89
imp 1110 12761
all 12762
imp 8644 12763
imp 3665 12764
all 12765
all 12766
= 112 12701
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
imp 12700 12772
imp 12773 89
imp 12774 89
imp 12767 12775
imp 12776 89
imp 12777 89
imp 12754 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
spec 12745 5 2150
spec 12781 1 2150
= 718 9132
imp 12786 89
all 12787
imp 12788 89
+ 9137 51
= 127 12790
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
imp 12789 12795
imp 12796 89
= 216 1047
imp 12798 89
all 12799
imp 12800 89
= 216 1376
imp 12802 89
all 12803
imp 12804 89
s 6785
= 7 12806
imp 12807 89
all 12808
imp 12809 89
* 1 12806
+ 12811 5
= 364 12812
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 12810 12817
imp 12818 89
imp 12819 9129
imp 12805 12820
spec 12645 0 2150
spec 12821 51 12822
spec 220 512 2150
mp 12801 12823 12824
mp 12797 12825 2150
mp 733 2150 12826
= 5 690
imp 12828 89
* 980 512
s 12830
= 979 12831
imp 12832 89
all 12833
imp 12834 89
* 1 12831
+ 12836 977
= 519 12837
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
imp 12835 12842
imp 12843 89
+ 980 1
= 12845 3661
imp 12846 89
all 12847
imp 12848 89
+ 840 1
= 12850 3766
imp 12851 89
all 12852
imp 12853 89
* 840 519
s 12855
= 7 12856
imp 12857 89
all 12858
imp 12859 89
* 1 12856
+ 12861 5
= 690 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 12860 12867
imp 12868 89
* 840 364
s 12870
= 7 12871
imp 12872 89
all 12873
imp 12874 89
* 1 12871
+ 12876 5
= 512 12877
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
imp 12875 12882
imp 12883 89
imp 12869 12884
imp 12854 12885
imp 3847 789
all 12887
spec 12888 168 2150
spec 12886 64 12889
= 665 2781
imp 12891 89
all 12892
imp 12893 89
= 12850 6
imp 12895 89
all 12896
imp 12897 89
imp 2900 12898
spec 175 168 2150
spec 12899 779 12900
mp 12894 12901 2150
mp 12849 12890 12902
s 1533
+ 12904 1
= 12905 12856
imp 12906 89
all 12907
imp 12908 89
+ 12861 1533
= 690 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12909 12915
imp 12916 89
imp 1827 12917
* 283 512
s 12919
= 169 12920
imp 12921 89
all 12922
imp 12923 89
* 1 12920
+ 12925 17
= 519 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12924 12931
imp 12932 89
= 562 3009
imp 12934 89
all 12935
imp 12936 89
* 561 519
s 12938
= 7 12939
imp 12940 89
all 12941
imp 12942 89
* 1 12939
+ 12944 5
= 690 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12943 12950
imp 12951 89
* 1058 690
s 12953
= 979 12954
imp 12955 89
all 12956
imp 12957 89
* 1 12954
+ 12959 977
= 779 12960
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 12958 12965
imp 12966 89
imp 8201 12967
all 12968
imp 12952 12969
imp 12937 12970
* 980 779
s 12972
= 979 12973
imp 12974 89
all 12975
imp 12976 89
* 1 12973
+ 12978 977
= 2781 12979
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 12977 12984
imp 12985 89
imp 1110 12986
all 12987
imp 788 12988
imp 3812 12989
all 12990
spec 12991 17 2150
spec 12971 5 12992
mp 12894 12993 2150
= 665 3661
imp 12995 89
all 12996
imp 12997 89
all 12888
* 168 779
s 13000
= 7 13001
imp 13002 89
all 13003
imp 13004 89
* 1 13001
+ 13006 5
= 2781 13007
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 13005 13012
imp 13013 89
imp 13014 699
imp 3924 13015
all 13016
all 13017
= 562 3766
imp 13019 89
all 13020
imp 13021 89
* 561 364
s 13023
= 7 13024
imp 13025 89
all 13026
imp 13027 89
* 1 13024
+ 13029 5
= 512 13030
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
imp 13028 13035
imp 13036 89
imp 13037 12952
imp 13022 13038
imp 13018 13039
* 168 2781
s 13041
= 7 13042
imp 13043 89
all 13044
imp 13045 89
* 1 13042
+ 13047 5
= 3009 13048
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 13046 13053
imp 13054 89
imp 13055 788
imp 5337 13056
all 13057
all 13058
imp 528 788
imp 3847 13060
imp 13059 13061
all 13062
* 168 3009
s 13064
= 7 13065
imp 13066 89
all 13067
imp 13068 89
* 1 13065
+ 13070 5
= 3808 13071
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 13069 13076
imp 13077 89
imp 13078 13014
imp 511 13079
all 13080
all 13081
imp 699 13014
imp 796 13083
imp 13082 13084
all 13085
all 13086
* 168 3808
s 13088
= 7 13089
imp 13090 89
all 13091
imp 13092 89
* 1 13089
+ 13094 5
= 3885 13095
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 13093 13100
imp 13101 89
= 3009 521
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
imp 518 13107
imp 13108 89
imp 13102 13109
imp 511 13110
all 13111
all 13112
= 779 643
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 641 13118
imp 13119 89
imp 13120 13055
imp 796 13121
imp 13113 13122
all 13123
all 13124
all 13125
* 168 3885
s 13127
= 7 13128
imp 13129 89
all 13130
imp 13131 89
* 1 13128
+ 13133 5
= 5298 13134
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 13132 13139
imp 13140 89
imp 13141 528
imp 511 13142
all 13143
all 13144
imp 803 13078
imp 796 13146
imp 13145 13147
all 13148
all 13149
all 13150
all 13151
= 5376 781
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 778 13157
imp 13158 89
imp 13159 528
imp 511 13160
all 13161
all 13162
= 3885 521
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 518 13168
imp 13169 89
imp 803 13170
imp 796 13171
imp 13163 13172
all 13173
all 13174
all 13175
all 13176
all 13177
spec 812 512 2150
spec 13178 364 13179
spec 13152 127 13180
spec 13126 112 13181
spec 13087 3738 13182
spec 13063 17 13183
spec 13040 5 13184
mp 12999 13185 2150
mp 12998 13186 2150
mp 469 13187 2150
mp 12933 12994 13188
spec 12918 1 13189
mp 1110 13190 2150
mp 12844 12903 13191
intro 13192
gen 13193
intro 13194
= 25 779
imp 13196 89
all 13197
imp 13198 89
imp 2096 3122
imp 121 13200
spec 210 5 2150
spec 13201 690 13202
= 665 6
imp 13204 89
all 13205
imp 13206 89
imp 13207 121
spec 252 5 2150
spec 13208 690 13209
mp 8056 13210 2150
mp 13199 13203 13211
mp 12829 13212 2150
mp 3565 13195 13213
mp 1112 2150 13214
intro 13215
* 690 779
= 13217 1
= 59 977
= 1 779
* 3661 127
s 13221
= 169 13222
imp 13223 89
all 13224
imp 13225 89
* 1 13222
+ 13227 17
= 364 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 13226 13233
imp 13234 89
= 5220 13222
imp 13236 89
all 13237
imp 13238 89
+ 13227 779
= 364 13240
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
imp 13239 13245
imp 13246 89
* 3766 364
s 13248
= 5269 13249
imp 13250 89
all 13251
imp 13252 89
* 1 13249
+ 13254 2781
= 512 13255
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
imp 13253 13260
imp 13261 89
= 7 13249
imp 13263 89
all 13264
imp 13265 89
+ 13254 5
= 512 13267
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
imp 13266 13272
imp 13273 89
= 779 1
imp 13274 13275
imp 13262 13276
* 3843 512
s 13278
= 169 13279
imp 13280 89
all 13281
imp 13282 89
* 1 13279
+ 13284 17
= 519 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13283 13290
imp 13291 89
= 7 13279
imp 13293 89
all 13294
imp 13295 89
+ 13284 5
= 519 13297
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
imp 13296 13302
imp 13303 89
imp 13304 104
imp 13292 13305
all 13306
* 283 519
s 13308
= 169 13309
imp 13310 89
all 13311
imp 13312 89
* 1 13309
+ 13314 17
= 690 13315
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 13313 13320
imp 13321 89
= 7 13309
imp 13323 89
all 13324
imp 13325 89
+ 13314 5
= 690 13327
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 13326 13332
imp 13333 89
imp 13334 104
imp 13322 13335
all 13336
all 13337
= 779 462
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
imp 460 13343
imp 13344 89
= 779 617
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 616 13350
imp 13351 89
imp 13352 104
imp 13345 13353
all 13354
all 13355
all 13356
spec 630 127 2150
spec 13357 112 13358
spec 13338 779 13359
spec 13307 690 13360
spec 13277 5 13361
* 3661 512
s 13363
= 5220 13364
imp 13365 89
all 13366
imp 13367 89
* 1 13364
+ 13369 779
= 519 13370
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
imp 13368 13375
imp 13376 89
= 5269 3661
imp 13378 89
all 13379
imp 13380 89
+ 3766 1
= 13382 3766
imp 13383 89
all 13384
imp 13385 89
* 3766 519
s 13387
= 7 13388
imp 13389 89
all 13390
imp 13391 89
* 1 13388
+ 13393 5
= 690 13394
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 13392 13399
imp 13400 89
imp 13401 13274
imp 13386 13402
spec 12888 779 2150
spec 13403 690 13404
spec 92 3738 2150
mp 13381 13405 13406
mp 13377 13407 2150
mp 13247 13362 13408
s 3033
= 665 13410
imp 13411 89
all 13412
imp 13413 89
* 1 13410
+ 13415 112
= 512 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 13414 13421
imp 13422 89
subst 13423 17 779 2150 2150
mp 13235 13409 13424
refl 690
law 13426
subst 13220 690 5 13425 13427
refl 64
law 13429
subst 13219 5 690 13428 13430
* 1 779
= 13432 11074
= 1 690
= 690 1
* 717 193
s 13436
= 5 13437
subst 13438 17 779 2150 2150
subst 2047 1 5617 13439 2250
subst 13435 5617 1 13440 2150
refl 519
law 13442
subst 13434 519 1 13441 13443
refl 6198
law 13445
subst 13433 1 519 13444 13446
subst 13218 6198 64 13431 13447
* 779 2781
s 13449
+ 13450 1
s 6
* 13452 364
s 13453
= 13451 13454
imp 13455 89
all 13456
imp 13457 89
* 1 13454
+ 13459 13449
= 512 13460
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 13458 13465
imp 13466 89
subst 2008 17 779 2150 3322
subst 13467 779 17 13468 2150
subst 12884 12721 64 13448 13469
intro 13470
gen 13471
mp 1112 2150 13472
intro 13473
mp 12829 13216 13474
intro 13475
dne 13476
intro 13477
intro 13478
gen 13479
gen 13480
mp 8059 2150 13481
mp 12617 13482 2150
intro 13483
mp 12620 12827 13484
intro 13485
mp 12623 12785 13486
intro 13487
mp 12783 12784 13488
intro 13489
intro 13490
mp 12646 2150 2150
intro 13492
intro 13493
mp 12648 2150 13494
intro 13495
dne 13496
mp 12646 13491 13497
intro 13498
mp 12617 2150 2150
intro 13500
intro 13501
mp 12648 2150 13502
intro 13503
dne 13504
mp 12617 13499 13505
intro 13506
mp 12649 13507 2150
mp 12747 2150 13508
intro 13509
gen 13510
mp 12651 2150 13511
intro 13512
dne 13513
mp 12720 2150 13514
intro 13515
gen 13516
mp 12654 12693 13517
intro 13518
dne 13519
intro 13520
mp 1034 2150 2150
intro 13522
intro 13523
mp 1131 2150 13524
intro 13525
dne 13526
mp 1034 13521 13527
intro 13528
mp 1130 2150 2150
intro 13530
intro 13531
mp 1131 2150 13532
intro 13533
dne 13534
mp 1130 13529 13535
intro 13536
mp 1132 2150 2150
intro 13538
intro 13539
mp 1134 2150 13540
intro 13541
dne 13542
mp 1132 13537 13543
intro 13544
mp 1134 2150 9078
intro 13546
dne 13547
mp 733 13545 13548
intro 13549
mp 1135 13550 2150
mp 12629 2150 13551
intro 13552
gen 13553
mp 1137 2150 13554
intro 13555
dne 13556
mp 12602 2150 13557
intro 13558
gen 13559
mp 1140 2150 13560
intro 13561
dne 13562
intro 13563
intro 13564
gen 13565
gen 13566
gen 13567
mp 1160 12576 13568
intro 13569
= 51 726
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 724 13575
imp 13576 89
= 51 318
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 307 13582
imp 13583 89
= 51 988
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 986 13589
imp 13590 89
imp 1110 13591
all 13592
imp 13584 13593
imp 737 13594
all 13595
all 13596
imp 13577 89
imp 13597 13598
imp 13599 89
imp 13600 89
imp 13577 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
spec 1125 51 2150
s 4228
= 718 13608
imp 13609 89
all 13610
imp 13611 89
* 1 13608
+ 13613 51
= 51 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13612 13619
imp 13620 89
* 168 51
s 13622
= 7 13623
imp 13624 89
all 13625
imp 13626 89
* 1 13623
+ 13628 5
= 51 13629
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 13627 13634
imp 13635 89
* 980 51
s 13637
= 979 13638
imp 13639 89
all 13640
imp 13641 89
* 1 13638
+ 13643 977
= 51 13644
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
imp 13642 13649
imp 13650 89
imp 1110 13651
all 13652
imp 13636 13653
imp 737 13654
all 13655
all 13656
imp 13621 89
imp 13657 13658
imp 13659 89
imp 13660 89
imp 13621 13661
imp 13662 89
spec 13604 51 2150
+ 717 0
= 13665 13608
spec 13610 0 2150
= 13665 1
= 1 13608
= 13608 1
= 13608 193
refl 13608
law 13672
subst 13671 4228 51 4243 13673
subst 13670 717 2376 2425 13674
subst 13669 13608 2376 13675 13673
+ 2376 0
add0 2376
law 13678
= 13665 2434
refl 13665
law 13681
subst 13680 717 2376 2425 13682
subst 13668 13677 2376 13679 13683
subst 13668 2376 13608 13676 13684
mp 13666 13667 13685
intro 13686
mp 13612 2150 13687
* 0 13608
+ 13689 51
= 51 13690
spec 13616 0 2150
= 1 13690
= 13690 1
+ 0 51
spec 3 51 2150
+ 1 51
= 13690 13697
= 13689 1
* 0 2376
spec 49 2376 2150
= 13689 48
refl 13689
law 13703
subst 13702 13608 2376 13675 13704
subst 13699 13700 0 13701 13705
refl 13690
law 13707
subst 13698 13689 0 13706 13708
subst 13694 13695 51 13696 13709
subst 13693 13690 51 13710 13708
mp 13691 13692 13711
intro 13712
mp 13618 13688 13713
intro 13714
mp 13621 2150 13715
= 169 17
imp 13717 89
all 13718
imp 13719 89
spec 181 5 2150
= 2 17
imp 13722 89
all 13723
imp 13724 89
= 665 0
imp 13726 89
all 13727
imp 13728 89
imp 97 3122
imp 13729 13730
spec 8825 0 8826
spec 13731 5 13732
mp 737 13733 2150
spec 97 5 2150
mp 13725 13734 13735
mp 13720 13721 13736
intro 13737
dne 13738
intro 13739
intro 13740
gen 13741
gen 13742
mp 13657 2150 13743
mp 13621 13744 13715
intro 13745
mp 13660 13716 13746
intro 13747
mp 13663 13664 13748
intro 13749
mp 13606 13607 13750
intro 13751
mp 1127 13570 13752
intro 13753
imp 833 998
all 13755
all 13756
imp 13757 1435
imp 13758 89
imp 13759 89
imp 733 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
imp 1107 13771
all 13772
imp 1202 89
all 13774
imp 13775 89
ind 1107
spec 13774 51 2150
mp 1012 13778 2150
intro 13779
mp 13776 13777 13780
imp 11959 89
all 13782
imp 13783 89
imp 976 89
all 13785
= 12490 12490
spec 13785 12490 2150
refl 12490
law 13789
mp 13787 13788 13790
intro 13791
imp 1383 9331
imp 13793 89
imp 13794 89
imp 733 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
spec 13804 64 2150
imp 1413 11837
imp 1375 13808
imp 3568 10595
imp 13810 89
imp 13811 89
imp 733 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 11840 12538
imp 13821 89
imp 13822 89
imp 733 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 11905 13831
imp 13820 13832
all 13833
spec 1089 17 2150
spec 13834 5 13835
spec 13809 1 13836
mp 1046 13837 2150
mp 976 13838 2150
mp 1085 13807 13839
intro 13840
mp 13806 2150 13841
intro 13842
gen 13843
mp 13786 13792 13844
intro 13845
dne 13846
mp 13784 2150 13847
intro 13848
gen 13849
mp 1106 2150 13850
intro 13851
dne 13852
intro 13853
gen 13854
mp 13773 13781 13855
mp 1108 13754 13856
intro 13857
imp 1383 12591
imp 13859 89
imp 13860 89
imp 733 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
imp 11840 12618
imp 13870 89
imp 13871 89
imp 733 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
imp 3668 12709
imp 13881 89
imp 13882 89
imp 733 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 3773 12736
imp 13892 89
imp 13893 89
imp 733 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 976 12761
all 13903
imp 8644 13904
imp 3665 13905
all 13906
all 13907
imp 13908 12775
imp 13909 89
imp 13910 89
imp 12754 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
spec 13900 5 2150
spec 13914 1 2150
imp 1413 12917
imp 11905 12967
all 13920
imp 12952 13921
imp 12937 13922
imp 976 12986
all 13924
imp 788 13925
imp 3812 13926
all 13927
spec 13928 17 2150
spec 13923 5 13929
mp 12894 13930 2150
mp 12933 13931 13188
spec 13919 1 13932
mp 976 13933 2150
mp 12844 12903 13934
intro 13935
gen 13936
intro 13937
mp 3565 13938 13213
mp 997 2150 13939
intro 13940
= 5 13436
subst 13942 17 779 2150 2150
subst 2047 1 5369 13943 2250
subst 13435 5369 1 13944 2150
subst 13434 519 1 13945 13443
subst 13433 1 519 13946 13446
subst 13218 6198 64 13431 13947
subst 12884 12721 64 13948 13469
intro 13949
gen 13950
mp 997 2150 13951
intro 13952
mp 12829 13941 13953
intro 13954
dne 13955
intro 13956
intro 13957
gen 13958
gen 13959
mp 11840 2150 13960
mp 12617 13961 2150
intro 13962
mp 13871 12827 13963
intro 13964
mp 13874 13918 13965
intro 13966
mp 13916 13917 13967
intro 13968
intro 13969
mp 12646 13970 13497
intro 13971
mp 12617 13972 13505
intro 13973
mp 12649 13974 2150
mp 13902 2150 13975
intro 13976
gen 13977
mp 12651 2150 13978
intro 13979
dne 13980
mp 13891 2150 13981
intro 13982
gen 13983
mp 12654 12693 13984
intro 13985
dne 13986
intro 13987
mp 1036 2150 13524
intro 13989
dne 13990
mp 1034 13988 13991
intro 13992
mp 1019 2150 2150
intro 13994
intro 13995
mp 1036 2150 13996
intro 13997
dne 13998
mp 1019 13993 13999
intro 14000
mp 1037 2150 2150
intro 14002
intro 14003
mp 1039 2150 14004
intro 14005
dne 14006
mp 1037 14001 14007
intro 14008
mp 1039 2150 9078
intro 14010
dne 14011
mp 733 14009 14012
intro 14013
mp 1040 14014 2150
mp 13880 2150 14015
intro 14016
gen 14017
mp 1042 2150 14018
intro 14019
dne 14020
mp 13869 2150 14021
intro 14022
gen 14023
mp 1045 2150 14024
intro 14025
dne 14026
intro 14027
intro 14028
gen 14029
gen 14030
gen 14031
mp 1090 13858 14032
intro 14033
imp 976 13591
all 14035
imp 13584 14036
imp 737 14037
all 14038
all 14039
imp 14040 13598
imp 14041 89
imp 14042 89
imp 13577 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
spec 1010 51 2150
imp 976 13651
all 14050
imp 13636 14051
imp 737 14052
all 14053
all 14054
imp 14055 13658
imp 14056 89
imp 14057 89
imp 13621 14058
imp 14059 89
spec 14046 51 2150
mp 14055 2150 13743
mp 13621 14062 13715
intro 14063
mp 14057 13716 14064
intro 14065
mp 14060 14061 14066
intro 14067
mp 14048 14049 14068
intro 14069
mp 1012 14034 14070
intro 14071
imp 1446 89
all 14073
imp 14074 89
imp 972 14075
all 14076
imp 1235 89
all 14078
imp 14079 89
ind 972
spec 14078 51 2150
spec 904 1 2150
mp 904 14082 14083
intro 14084
mp 14080 14081 14085
imp 1532 89
all 14087
imp 14088 89
spec 14087 1414 2150
= 8204 1060
imp 14091 89
all 14092
imp 14093 89
+ 1065 8202
= 17 14095
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
imp 14094 14100
imp 14101 89
imp 14102 89
imp 1508 14103
imp 14104 89
imp 14105 89
imp 733 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
imp 1476 14114
imp 683 11089
all 14116
all 14117
imp 14118 817
imp 14119 89
imp 14120 89
imp 733 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 833 11089
all 14130
all 14131
= 11226 842
imp 14133 89
all 14134
imp 14135 89
+ 847 4056
= 17 14137
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 14136 14142
imp 14143 89
imp 14144 89
imp 14132 14145
imp 14146 89
imp 14147 89
imp 733 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14129 14156
all 14157
spec 968 17 2150
spec 14158 5 14159
spec 14115 1 14160
mp 935 14161 2150
mp 965 14090 14162
intro 14163
mp 14089 2150 14164
intro 14165
gen 14166
mp 971 2150 14167
intro 14168
dne 14169
intro 14170
gen 14171
mp 14077 14086 14172
gen 14173
mp 974 14072 14174
intro 14175
* 364 519
s 14177
+ 14178 1
= 14179 1386
imp 14180 89
all 14181
imp 14182 89
+ 1391 14177
= 17 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14183 14189
imp 14190 89
imp 14191 89
imp 11092 14192
imp 14193 89
imp 14194 89
imp 733 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
imp 1380 12643
all 14204
all 14205
imp 14206 89
imp 14191 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
all 14213
imp 8056 12655
all 14215
all 14216
imp 14217 89
imp 8099 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
spec 713 283 12691
spec 14226 3648 14227
* 512 690
s 14229
+ 14230 1
= 14231 8062
imp 14232 89
all 14233
imp 14234 89
+ 8067 14229
= 17 14236
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 14235 14241
imp 14242 89
imp 14243 89
imp 11135 14244
imp 14245 89
imp 14246 89
imp 733 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 3665 11176
all 14256
all 14257
* 519 779
s 14259
+ 14260 1
= 14261 3671
imp 14262 89
all 14263
imp 14264 89
+ 3676 14259
= 17 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14265 14271
imp 14272 89
imp 14273 89
imp 14258 14274
imp 14275 89
imp 14276 89
imp 733 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
= 364 11124
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
imp 11123 14290
imp 14291 89
imp 8644 14292
imp 8056 14293
all 14294
all 14295
= 112 14236
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14235 14301
imp 14302 89
imp 14303 89
imp 14296 14304
imp 14305 89
imp 14306 89
imp 12754 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
spec 14283 5 2150
spec 14310 1 2150
= 216 829
imp 14315 89
all 14316
imp 14317 89
imp 12801 12820
spec 14205 0 2150
spec 14319 51 14320
spec 220 364 2150
mp 14318 14321 14322
mp 12797 14323 2150
mp 733 2150 14324
= 5 519
imp 14326 89
* 741 364
s 14328
= 11076 14329
imp 14330 89
all 14331
imp 14332 89
* 1 14329
+ 14334 11074
= 512 14335
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
imp 14333 14340
imp 14341 89
+ 741 1
= 14343 1376
imp 14344 89
all 14345
imp 14346 89
= 12845 3738
imp 14348 89
all 14349
imp 14350 89
= 7 12831
imp 14352 89
all 14353
imp 14354 89
+ 12836 5
= 519 14356
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
imp 14355 14361
imp 14362 89
= 7 982
imp 14364 89
all 14365
imp 14366 89
+ 987 5
= 364 14368
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 14367 14373
imp 14374 89
imp 14363 14375
imp 14351 14376
imp 699 12642
imp 3665 14378
all 14379
spec 14380 6 2150
spec 14377 6198 14381
= 12845 6
imp 14383 89
all 14384
imp 14385 89
imp 3122 14386
spec 175 6 2150
spec 14387 519 14388
mp 1279 14389 2150
mp 14347 14382 14390
= 7 12920
imp 14392 89
all 14393
imp 14394 89
+ 12925 5
= 519 14396
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 14395 14401
imp 14402 89
= 11119 12831
imp 14404 89
all 14405
imp 14406 89
+ 12836 11117
= 519 14408
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 14407 14413
imp 14414 89
imp 14403 14415
imp 2759 14416
* 741 519
s 14418
= 11163 14419
imp 14420 89
all 14421
imp 14422 89
* 1 14419
+ 14424 11161
= 690 14425
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
imp 14423 14430
imp 14431 89
imp 699 14432
imp 3700 14433
all 14434
spec 14435 5 2150
spec 14417 1 14436
mp 1279 14437 2150
all 14380
imp 3770 789
all 14440
all 14441
imp 624 14403
imp 8754 14443
imp 14442 14444
imp 3847 13015
all 14446
all 14447
imp 12642 699
imp 3665 14449
imp 14448 14450
all 14451
imp 511 13056
all 14453
all 14454
imp 796 13060
imp 14455 14456
all 14457
all 14458
= 2781 521
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 518 14464
imp 14465 89
imp 13078 14466
imp 511 14467
all 14468
all 14469
= 690 643
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
imp 641 14475
imp 14476 89
imp 14477 13014
imp 796 14478
imp 14470 14479
all 14480
all 14481
all 14482
imp 13102 528
imp 511 14484
all 14485
all 14486
imp 803 13055
imp 796 14488
imp 14487 14489
all 14490
all 14491
all 14492
all 14493
= 5298 781
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 778 14499
imp 14500 89
imp 14501 528
imp 511 14502
all 14503
all 14504
= 3808 521
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 518 14510
imp 14511 89
imp 803 14512
imp 796 14513
imp 14505 14514
all 14515
all 14516
all 14517
all 14518
all 14519
spec 812 364 2150
spec 14520 127 14521
spec 14494 112 14522
spec 14483 17 14523
spec 14459 1047 14524
spec 14452 5 14525
spec 14445 1 14526
mp 14439 14527 2150
mp 1380 14528 2150
mp 325 14529 2150
mp 12642 14438 14530
mp 14342 14391 14531
intro 14532
= 25 690
imp 14534 89
all 14535
imp 14536 89
spec 13201 519 13202
spec 13208 519 13209
mp 1380 14539 2150
mp 14537 14538 14540
mp 14327 14541 2150
mp 1279 14533 14542
mp 11088 2150 14543
intro 14544
* 17 2781
s 14546
+ 14547 1
* 13452 127
s 14549
= 14548 14550
imp 14551 89
all 14552
imp 14553 89
* 1 14550
+ 14555 14546
= 364 14556
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 14554 14561
imp 14562 89
subst 2027 5 519 2150 3277
* 3775 127
s 14565
= 11119 14566
imp 14567 89
all 14568
imp 14569 89
* 1 14566
+ 14571 11117
= 364 14572
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 14570 14577
imp 14578 89
* 1376 112
s 14580
= 7 14581
imp 14582 89
all 14583
imp 14584 89
* 1 14581
+ 14586 5
= 127 14587
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 14585 14592
imp 14593 89
= 3054 14581
imp 14595 89
all 14596
imp 14597 89
+ 14586 519
= 127 14599
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 14598 14604
imp 14605 89
* 3738 127
s 14607
= 3774 14608
imp 14609 89
all 14610
imp 14611 89
* 1 14608
+ 14613 690
= 364 14614
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 14612 14619
imp 14620 89
= 7 14608
imp 14622 89
all 14623
imp 14624 89
+ 14613 5
= 364 14626
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
imp 14625 14631
imp 14632 89
imp 14633 3087
imp 14621 14634
* 3661 364
s 14636
= 169 14637
imp 14638 89
all 14639
imp 14640 89
* 1 14637
+ 14642 17
= 512 14643
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 14641 14648
imp 14649 89
= 7 14637
imp 14651 89
all 14652
imp 14653 89
+ 14642 5
= 512 14655
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 14654 14660
imp 14661 89
imp 14662 104
imp 14650 14663
all 14664
imp 14403 104
imp 12933 14666
all 14667
all 14668
= 690 462
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 460 14674
imp 14675 89
= 690 617
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
imp 616 14681
imp 14682 89
imp 14683 104
imp 14676 14684
all 14685
all 14686
all 14687
spec 630 112 2150
spec 14688 17 14689
spec 14669 519 14690
spec 14665 512 14691
spec 14635 1 14692
* 1376 364
s 14694
= 3054 14695
imp 14696 89
all 14697
imp 14698 89
* 1 14695
+ 14700 519
= 512 14701
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
imp 14699 14706
imp 14707 89
= 3774 1376
imp 14709 89
all 14710
imp 14711 89
= 5220 3738
imp 14713 89
all 14714
imp 14715 89
* 3738 512
s 14717
= 7 14718
imp 14719 89
all 14720
imp 14721 89
* 1 14718
+ 14723 5
= 519 14724
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
imp 14722 14729
imp 14730 89
imp 14731 14633
imp 14716 14732
spec 14380 519 2150
spec 14733 512 14734
spec 92 1047 2150
mp 14712 14735 14736
mp 14708 14737 2150
mp 14606 14693 14738
= 169 425
imp 14740 89
all 14741
imp 14742 89
* 1 425
+ 14744 17
= 364 14745
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
imp 14743 14750
imp 14751 89
subst 14752 5 519 2150 2150
mp 14594 14739 14753
subst 14579 512 1 14754 2150
subst 14563 519 5 14564 14755
mp 11088 2150 14756
intro 14757
mp 14327 14545 14758
intro 14759
dne 14760
intro 14761
intro 14762
gen 14763
gen 14764
mp 11092 2150 14765
mp 14191 14766 2150
intro 14767
mp 14194 14325 14768
intro 14769
mp 14197 14314 14770
intro 14771
mp 14312 14313 14772
intro 14773
intro 14774
mp 14206 2150 2150
intro 14776
intro 14777
mp 14208 2150 14778
intro 14779
dne 14780
mp 14206 14775 14781
intro 14782
mp 14191 2150 2150
intro 14784
intro 14785
mp 14208 2150 14786
intro 14787
dne 14788
mp 14191 14783 14789
intro 14790
mp 14209 14791 2150
mp 14285 2150 14792
intro 14793
gen 14794
mp 14211 2150 14795
intro 14796
dne 14797
mp 14255 2150 14798
intro 14799
gen 14800
mp 14214 14228 14801
intro 14802
dne 14803
intro 14804
mp 679 2150 2150
intro 14806
intro 14807
mp 925 2150 14808
intro 14809
dne 14810
mp 679 14805 14811
intro 14812
mp 924 2150 2150
intro 14814
intro 14815
mp 925 2150 14816
intro 14817
dne 14818
mp 924 14813 14819
intro 14820
mp 926 2150 2150
intro 14822
intro 14823
mp 928 2150 14824
intro 14825
dne 14826
mp 926 14821 14827
intro 14828
mp 928 2150 9078
intro 14830
dne 14831
mp 733 14829 14832
intro 14833
mp 929 14834 2150
mp 14203 2150 14835
intro 14836
gen 14837
mp 931 2150 14838
intro 14839
dne 14840
mp 11073 2150 14841
intro 14842
gen 14843
mp 934 2150 14844
intro 14845
dne 14846
intro 14847
gen 14848
gen 14849
gen 14850
mp 969 14176 14851
intro 14852
* 5 127
s 14854
+ 14855 1
= 14856 743
imp 14857 89
all 14858
imp 14859 89
+ 748 14854
= 51 14861
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
imp 14860 14866
imp 14867 89
imp 13584 14868
imp 737 14869
all 14870
all 14871
imp 14872 13598
imp 14873 89
imp 14874 89
imp 13577 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
spec 902 51 2150
* 741 51
s 14882
= 12905 14883
imp 14884 89
all 14885
imp 14886 89
* 1 14883
+ 14888 1533
= 51 14889
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 14887 14894
imp 14895 89
imp 13636 14896
imp 737 14897
all 14898
all 14899
imp 14900 13658
imp 14901 89
imp 14902 89
imp 13621 14903
imp 14904 89
spec 14878 51 2150
mp 14900 2150 13743
mp 13621 14907 13715
intro 14908
mp 14902 13716 14909
intro 14910
mp 14905 14906 14911
intro 14912
mp 14880 14881 14913
intro 14914
gen 14915
mp 905 14853 14916
intro 14917
imp 1551 89
all 14919
imp 14920 89
imp 873 14921
all 14922
imp 1249 89
all 14924
imp 14925 89
ind 873
spec 14924 51 2150
mp 772 14928 2150
intro 14929
mp 14926 14927 14930
imp 1606 89
all 14932
imp 14933 89
spec 14932 58 2150
* 563 112
s 14936
+ 14937 1
= 14938 1060
imp 14939 89
all 14940
imp 14941 89
+ 1065 14936
= 17 14943
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
imp 14942 14948
imp 14949 89
imp 14950 89
imp 1595 14951
imp 14952 89
imp 14953 89
imp 733 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 1565 14962
spec 869 5 2150
spec 14963 1 14964
mp 828 14965 2150
mp 867 14935 14966
intro 14967
mp 14934 2150 14968
intro 14969
gen 14970
mp 872 2150 14971
intro 14972
dne 14973
intro 14974
gen 14975
mp 14923 14931 14976
mp 874 14918 14977
intro 14978
* 829 364
s 14980
+ 14981 1
= 14982 1386
imp 14983 89
all 14984
imp 14985 89
+ 1391 14980
= 17 14987
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
imp 14986 14992
imp 14993 89
imp 14994 89
imp 9318 14995
imp 14996 89
imp 14997 89
imp 733 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
imp 14994 14207
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
all 15012
* 283 17
spec 14226 15014 14227
* 1047 512
s 15016
+ 15017 1
= 15018 8062
imp 15019 89
all 15020
imp 15021 89
+ 8067 15016
= 17 15023
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
imp 15022 15028
imp 15029 89
imp 15030 89
imp 10386 15031
imp 15032 89
imp 15033 89
imp 733 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 3665 757
all 15043
all 15044
* 1376 519
s 15046
+ 15047 1
= 15048 3671
imp 15049 89
all 15050
imp 15051 89
+ 3676 15046
= 17 15053
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 15052 15058
imp 15059 89
imp 15060 89
imp 15045 15061
imp 15062 89
imp 15063 89
imp 733 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
= 364 749
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 747 15077
imp 15078 89
imp 8644 15079
imp 8056 15080
all 15081
all 15082
= 112 15023
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 15022 15088
imp 15089 89
imp 15090 89
imp 15083 15091
imp 15092 89
imp 15093 89
imp 12754 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
spec 15070 5 2150
spec 15097 1 2150
= 740 14329
imp 15102 89
all 15103
imp 15104 89
+ 14334 738
= 512 15106
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
imp 15105 15111
imp 15112 89
spec 14377 58 14381
mp 14347 15114 14390
= 10793 12831
imp 15116 89
all 15117
imp 15118 89
+ 12836 2992
= 519 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15119 15125
imp 15126 89
imp 14403 15127
imp 2759 15128
= 740 14419
imp 15130 89
all 15131
imp 15132 89
+ 14424 738
= 690 15134
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 15133 15139
imp 15140 89
imp 699 15141
imp 3700 15142
all 15143
spec 15144 5 2150
spec 15129 1 15145
mp 1279 15146 2150
mp 12642 15147 14530
mp 15113 15115 15148
intro 15149
mp 1279 15150 14542
mp 756 2150 15151
intro 15152
* 6 17
s 15154
+ 15155 1
= 15156 14550
imp 15157 89
all 15158
imp 15159 89
+ 14555 15154
= 364 15161
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 15160 15166
imp 15167 89
+ 3740 1
= 15169 14566
imp 15170 89
all 15171
imp 15172 89
+ 14571 3739
= 364 15174
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 15173 15179
imp 15180 89
subst 15181 512 1 14754 2150
subst 15168 519 5 14564 15182
mp 756 2150 15183
intro 15184
mp 14327 15153 15185
intro 15186
dne 15187
intro 15188
intro 15189
gen 15190
gen 15191
mp 9318 2150 15192
mp 14994 15193 2150
intro 15194
mp 14997 14325 15195
intro 15196
mp 15000 15101 15197
intro 15198
mp 15099 15100 15199
intro 15200
intro 15201
mp 15007 2150 14778
intro 15203
dne 15204
mp 14206 15202 15205
intro 15206
mp 14994 2150 2150
intro 15208
intro 15209
mp 15007 2150 15210
intro 15211
dne 15212
mp 14994 15207 15213
intro 15214
mp 15008 15215 2150
mp 15072 2150 15216
intro 15217
gen 15218
mp 15010 2150 15219
intro 15220
dne 15221
mp 15042 2150 15222
intro 15223
gen 15224
mp 15013 15015 15225
intro 15226
dne 15227
intro 15228
mp 818 2150 14808
intro 15230
dne 15231
mp 679 15229 15232
intro 15233
mp 816 2150 2150
intro 15235
intro 15236
mp 818 2150 15237
intro 15238
dne 15239
mp 816 15234 15240
intro 15241
mp 819 2150 2150
intro 15243
intro 15244
mp 821 2150 15245
intro 15246
dne 15247
mp 819 15242 15248
intro 15249
mp 821 2150 9078
intro 15251
dne 15252
mp 733 15250 15253
intro 15254
mp 822 15255 2150
mp 15006 2150 15256
intro 15257
gen 15258
mp 824 2150 15259
intro 15260
dne 15261
mp 10370 2150 15262
intro 15263
gen 15264
mp 827 2150 15265
intro 15266
dne 15267
intro 15268
gen 15269
gen 15270
mp 870 14979 15271
intro 15272
imp 13334 89
all 15274
imp 788 89
all 15276
imp 15277 89
= 2781 318
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
imp 307 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
all 15288
spec 335 512 2150
spec 15289 364 15290
spec 15278 5 15291
* 561 690
s 15293
= 7 15294
imp 15295 89
all 15296
imp 15297 89
* 1 15294
+ 15299 5
= 779 15300
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
imp 15298 15305
imp 15306 89
* 561 512
s 15308
= 169 15309
imp 15310 89
all 15311
imp 15312 89
* 1 15309
+ 15314 17
= 519 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 15313 15320
imp 15321 89
= 7 15309
imp 15323 89
all 15324
imp 15325 89
+ 15314 5
= 519 15327
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
imp 15326 15332
imp 15333 89
imp 15334 104
imp 15322 15335
* 563 519
s 15337
= 169 15338
imp 15339 89
all 15340
imp 15341 89
* 1 15338
+ 15343 17
= 690 15344
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
imp 15342 15349
imp 15350 89
= 7 15338
imp 15352 89
all 15353
imp 15354 89
+ 15343 5
= 690 15356
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
imp 15355 15361
imp 15362 89
imp 15363 104
imp 15351 15364
all 15365
* 283 690
s 15367
= 169 15368
imp 15369 89
all 15370
imp 15371 89
* 1 15368
+ 15373 17
= 779 15374
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
imp 15372 15379
imp 15380 89
= 7 15368
imp 15382 89
all 15383
imp 15384 89
+ 15373 5
= 779 15386
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 15385 15391
imp 15392 89
imp 15393 104
imp 15381 15394
all 15395
all 15396
= 2781 462
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 460 15402
imp 15403 89
= 2781 617
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
imp 616 15409
imp 15410 89
imp 15411 104
imp 15404 15412
all 15413
all 15414
all 15415
spec 630 364 2150
spec 15416 127 15417
spec 15397 17 15418
spec 15366 1 15419
spec 15336 5 15420
= 665 127
imp 15422 89
all 15423
imp 15424 89
= 562 364
imp 15426 89
all 15427
imp 15428 89
imp 15307 15334
imp 15429 15430
imp 683 13015
all 15432
spec 15433 17 2150
spec 15431 1 15434
mp 15425 15435 2150
mp 13334 15436 2150
mp 8767 15421 15437
mp 8947 15438 2150
subst 15307 1 5 15439 2150
mp 13322 2150 15440
intro 15441
gen 15442
mp 15275 15292 15443
intro 15444
dne 15445
intro 15446
intro 15447
intro 15448
gen 15449
gen 15450
gen 15451
gen 15452
gen 15453
gen 15454
gen 15455
mp 813 15273 15456
intro 15457
= 51 749
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
imp 747 15463
imp 15464 89
imp 13584 15465
imp 737 15466
all 15467
all 15468
imp 15469 13598
imp 15470 89
imp 15471 89
imp 13577 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
spec 770 51 2150
= 740 14883
imp 15479 89
all 15480
imp 15481 89
+ 14888 738
= 51 15483
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
imp 15482 15488
imp 15489 89
imp 13636 15490
imp 737 15491
all 15492
all 15493
imp 15494 13658
imp 15495 89
imp 15496 89
imp 13621 15497
imp 15498 89
spec 15475 51 2150
mp 15494 2150 13743
mp 13621 15501 13715
intro 15502
mp 15496 13716 15503
intro 15504
mp 15499 15500 15505
intro 15506
mp 15477 15478 15507
intro 15508
mp 772 15458 15509
intro 15510
imp 363 268
imp 229 15512
all 15513
+ 364 17
+ 15515 1
= 15516 5
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 15514 15521
imp 15522 89
imp 15523 89
imp 229 15524
imp 15525 89
imp 15526 89
all 15527
+ 512 112
+ 15529 1
= 15530 5
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
imp 271 15535
imp 15536 89
imp 15537 89
imp 229 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
spec 281 113 2150
spec 15543 5 15544
imp 788 325
imp 1016 15546
all 15547
all 15548
imp 15549 89
imp 1034 15550
imp 15551 89
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
imp 699 650
imp 683 15559
all 15560
all 15561
imp 15562 89
all 15563
= 2945 5
imp 15565 89
all 15566
imp 15567 89
= 8 364
imp 15569 89
all 15570
imp 15571 89
imp 15572 268
imp 229 15573
all 15574
imp 788 650
imp 1016 15576
all 15577
all 15578
imp 15579 89
all 15580
imp 15581 89
imp 2954 15582
imp 15575 15583
imp 229 15584
= 4199 5
imp 15586 89
all 15587
imp 15588 89
imp 13014 650
imp 511 15590
all 15591
all 15592
imp 15593 89
all 15594
imp 15595 89
imp 15589 15596
imp 271 15597
imp 229 15598
all 15599
imp 13109 650
imp 511 15601
all 15602
all 15603
imp 15604 89
all 15605
imp 15606 89
imp 10835 15607
imp 271 15608
imp 229 15609
all 15610
all 15611
spec 663 127 2150
spec 15612 112 15613
spec 15600 17 15614
spec 15585 1 15615
mp 229 15616 2150
mp 15514 15617 2150
= 2945 15515
imp 15619 89
all 15620
imp 15621 89
= 2950 15529
imp 15623 89
all 15624
imp 15625 89
imp 15534 2954
imp 15626 15627
= 4199 17
imp 15629 89
all 15630
imp 15631 89
imp 108 15589
imp 15632 15633
all 15634
+ 127 5
spec 125 127 2150
spec 15635 15636 15637
spec 15628 1 15638
= 15636 15636
spec 15620 5 2150
refl 15636
law 15642
mp 15640 15641 15643
intro 15644
mp 15622 15639 15645
mp 15520 15646 2150
mp 15568 15618 15647
imp 13014 325
imp 1279 15649
all 15650
all 15651
imp 15652 89
imp 1363 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
= 562 14937
imp 15662 89
all 15663
imp 15664 89
* 1 14937
+ 15666 127
= 5 15667
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
imp 15665 15672
imp 15673 89
= 127 12635
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
imp 12633 15679
imp 15680 89
= 112 12635
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 12633 15686
imp 15687 89
imp 15681 15688
imp 1016 15689
all 15690
all 15691
imp 15692 89
imp 15674 15693
imp 15694 89
imp 15695 89
all 15696
imp 15572 416
imp 229 15698
all 15699
imp 2958 497
imp 229 15701
all 15702
* 829 127
s 15704
= 169 15705
imp 15706 89
all 15707
imp 15708 89
* 1 15705
+ 15710 17
= 5 15711
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
imp 15709 15716
imp 15717 89
= 364 521
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
imp 518 15723
imp 15724 89
imp 15725 535
imp 1279 15726
all 15727
all 15728
imp 15729 89
imp 15718 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
imp 264 15735
imp 15703 15736
imp 493 15737
imp 264 368
imp 229 15739
all 15740
= 5 8940
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
imp 8939 15746
imp 15747 89
= 512 692
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
imp 689 15753
imp 15754 89
= 112 692
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
imp 689 15760
imp 15761 89
imp 15755 15762
imp 511 15763
all 15764
all 15765
imp 15766 89
imp 15748 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
imp 363 15772
imp 15741 15773
imp 359 15774
all 15775
spec 551 1 2150
spec 550 5 15777
spec 15776 112 15778
spec 15738 17 15779
mp 225 15780 2150
mp 15700 15781 2150
= 15530 17
imp 15783 89
all 15784
imp 15785 89
= 113 15529
imp 15787 89
all 15788
imp 15789 89
+ 519 127
= 128 15791
imp 15792 89
all 15793
imp 15794 89
+ 15791 1
= 15796 5
imp 15797 89
all 15798
imp 15799 89
imp 15800 635
imp 15795 15801
= 2945 17
imp 15803 89
all 15804
imp 15805 89
imp 108 15568
imp 15806 15807
all 15808
spec 125 17 2150
spec 15809 15515 15810
spec 15802 5 15811
+ 17 364
= 15813 15515
spec 15788 364 2150
+ 1 112
= 113 15816
spec 15 17 2150
spec 15817 364 15818
mp 15814 15815 15819
intro 15820
mp 15790 15812 15821
mp 15786 15822 2150
mp 117 15782 15823
imp 13055 325
imp 3565 15825
all 15826
all 15827
imp 15828 89
imp 8186 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
spec 15835 1 2150
imp 788 15688
imp 1016 15839
all 15840
all 15841
imp 15842 89
imp 15674 15843
imp 15844 89
spec 15656 17 2150
mp 15674 2150 2150
= 364 14396
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
imp 14395 15852
imp 15853 89
= 127 14396
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
imp 14395 15859
imp 15860 89
imp 15854 15861
imp 2732 15862
= 364 692
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 689 15868
imp 15869 89
imp 15755 15870
imp 3565 15871
all 15872
spec 15873 5 2150
spec 15863 1 15874
mp 1016 15875 2150
* 283 779
s 15877
= 7 15878
imp 15879 89
all 15880
imp 15881 89
* 1 15878
+ 15883 5
= 2781 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 15882 15889
imp 15890 89
imp 15891 15854
imp 2732 15892
imp 13055 15755
imp 3565 15894
all 15895
spec 15896 5 2150
spec 15893 1 15897
mp 1016 15898 2150
mp 788 15899 2150
mp 15681 15876 15900
intro 15901
intro 15902
gen 15903
gen 15904
mp 15842 15847 15905
intro 15906
mp 15845 15846 15907
intro 15908
mp 15658 15838 15909
intro 15910
intro 15911
mp 15692 2150 2150
intro 15913
intro 15914
mp 15694 2150 15915
intro 15916
dne 15917
mp 15692 15912 15918
intro 15919
intro 15847
intro 15921
mp 15694 2150 15922
intro 15923
dne 15924
mp 15674 15920 15925
intro 15926
mp 15695 15927 2150
mp 15837 2150 15928
intro 15929
gen 15930
mp 15697 15824 15931
intro 15932
dne 15933
mp 15661 2150 15934
intro 15935
gen 15936
mp 15564 15648 15937
intro 15938
dne 15939
intro 15940
mp 15520 2150 2150
intro 15942
intro 15943
mp 15522 2150 15944
intro 15945
dne 15946
mp 15520 15941 15947
intro 15948
mp 15514 2150 2150
intro 15950
intro 15951
mp 15522 2150 15952
intro 15953
dne 15954
mp 15514 15949 15955
intro 15956
mp 15523 2150 2150
intro 15958
intro 15959
mp 15525 2150 15960
intro 15961
dne 15962
mp 15523 15957 15963
intro 15964
mp 229 2150 2150
intro 15966
intro 15967
mp 15525 2150 15968
intro 15969
dne 15970
mp 229 15965 15971
intro 15972
mp 15526 15973 2150
mp 15558 2150 15974
intro 15975
gen 15976
mp 15528 15545 15977
intro 15978
dne 15979
gen 15980
gen 15981
gen 15982
gen 15983
mp 716 15511 15984
intro 15985
imp 699 15688
imp 2653 15987
all 15988
all 15989
imp 15990 89
all 15991
imp 15992 89
imp 264 15993
all 15994
= 25 17
imp 15996 89
all 15997
imp 15998 89
spec 15994 5 2150
spec 92 5 2150
mp 15999 16000 16001
intro 16002
= 169 561
imp 16004 89
all 16005
imp 16006 89
imp 16007 15987
all 16008
all 16009
imp 16010 89
all 16011
imp 16012 89
imp 423 16013
imp 15994 16014
all 16015
imp 737 651
all 16017
all 16018
imp 16019 89
all 16020
imp 16021 89
imp 13725 16022
ind 15994
= 0 318
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
imp 307 16029
imp 16030 89
imp 12642 16031
imp 737 16032
all 16033
all 16034
spec 16020 0 2150
mp 16035 16036 13743
intro 16037
intro 16038
mp 16023 16024 16039
mp 264 2150 2150
= 169 563
imp 16042 89
all 16043
imp 16044 89
imp 788 535
imp 16045 16046
all 16047
all 16048
imp 16049 89
all 16050
imp 16051 89
imp 14403 89
all 16053
imp 699 89
all 16055
imp 16056 89
= 779 318
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
imp 307 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
all 16067
spec 335 364 2150
spec 16068 127 16069
spec 16057 5 16070
imp 13014 15762
imp 833 16072
all 16073
all 16074
imp 16075 89
all 16076
imp 16077 89
= 169 13024
imp 16079 89
all 16080
imp 16081 89
+ 13029 17
= 5 16083
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 16082 16088
imp 16089 89
imp 15870 15762
imp 683 16091
all 16092
all 16093
imp 16094 89
imp 16090 16095
imp 16096 89
imp 16097 89
all 16098
= 59 512
imp 16100 89
all 16101
imp 16102 89
imp 15572 16103
imp 229 16104
all 16105
* 563 512
s 16107
= 169 16108
imp 16109 89
all 16110
imp 16111 89
* 1 16108
+ 16113 17
= 5 16114
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
imp 16112 16119
imp 16120 89
= 512 781
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 778 16126
imp 16127 89
= 112 781
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 778 16133
imp 16134 89
imp 16128 16135
imp 1016 16136
all 16137
all 16138
imp 16139 89
imp 16121 16140
imp 16141 89
imp 16142 89
all 16143
imp 16144 89
imp 15572 16145
imp 16106 16146
imp 2501 16147
= 216 512
imp 16149 89
all 16150
imp 16151 89
= 59 519
imp 16153 89
all 16154
imp 16155 89
imp 264 16156
imp 229 16157
all 16158
= 5 13315
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 13313 16164
imp 16165 89
= 519 13007
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
imp 13005 16171
imp 16172 89
= 112 13007
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
imp 13005 16178
imp 16179 89
imp 16173 16180
imp 511 16181
all 16182
all 16183
imp 16184 89
imp 16166 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 2958 16190
imp 16159 16191
imp 16152 16192
all 16193
= 690 521
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
imp 518 16199
imp 16200 89
imp 16201 535
imp 511 16202
all 16203
all 16204
imp 16205 89
imp 507 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 264 16211
imp 500 16212
imp 493 16213
all 16214
all 16215
spec 551 5 2150
spec 16216 112 16217
spec 16194 17 16218
spec 16148 1 16219
mp 359 16220 2150
= 8 519
imp 16222 89
all 16223
imp 16224 89
imp 16225 16103
imp 229 16226
spec 16227 1 2150
mp 229 16228 2150
= 128 512
imp 16230 89
all 16231
imp 16232 89
= 25 364
imp 16234 89
all 16235
imp 16236 89
imp 15568 108
imp 16237 16238
spec 125 1 2150
spec 124 112 16240
spec 16239 364 16241
mp 363 16242 2150
mp 16233 16243 2150
mp 2958 16229 16244
intro 16245
intro 16246
gen 16247
mp 371 16221 16248
= 4199 127
imp 16250 89
all 16251
imp 16252 89
imp 10835 108
imp 14537 16254
spec 124 512 16240
spec 16255 112 16256
= 8 690
imp 16258 89
all 16259
imp 16260 89
imp 12952 16261
= 8 779
imp 16263 89
all 16264
imp 16265 89
imp 788 16266
all 16267
= 8 2781
imp 16269 89
all 16270
imp 16271 89
imp 15285 16272
all 16273
all 16274
spec 556 512 2150
spec 16275 364 16276
spec 16268 17 16277
spec 16262 1 16278
mp 14403 16279 2150
mp 16225 16257 16280
mp 16253 16281 2150
mp 363 16249 16282
imp 13055 16135
imp 1051 16284
all 16285
all 16286
imp 16287 89
all 16288
imp 16289 89
spec 16288 1 2150
= 5 364
imp 16292 89
= 665 519
imp 16294 89
all 16295
imp 16296 89
= 512 15386
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
imp 15385 16302
imp 16303 89
= 127 15386
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 15385 16309
imp 16310 89
imp 16304 16311
imp 16297 16312
= 364 13007
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 13005 16318
imp 16319 89
imp 16173 16320
imp 1279 16321
all 16322
spec 16323 5 2150
spec 16313 1 16324
mp 683 16325 2150
* 283 2781
s 16327
= 7 16328
imp 16329 89
all 16330
imp 16331 89
* 1 16328
+ 16333 5
= 3009 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16332 16339
imp 16340 89
imp 16341 16304
imp 16297 16342
imp 13078 16173
imp 1279 16344
all 16345
spec 16346 5 2150
spec 16343 1 16347
mp 683 16348 2150
mp 13014 16349 2150
mp 15870 16326 16350
intro 16351
= 25 512
imp 16353 89
all 16354
imp 16355 89
spec 13201 364 13202
spec 13208 364 13209
mp 833 16358 2150
mp 16356 16357 16359
mp 16293 16360 2150
mp 683 16352 16361
mp 15762 2150 16362
intro 16363
* 6 690
s 16365
= 169 16366
imp 16367 89
all 16368
imp 16369 89
* 1 16366
+ 16371 17
= 127 16372
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
imp 16370 16377
imp 16378 89
subst 2027 5 364 2150 3277
* 829 779
s 16381
= 7 16382
imp 16383 89
all 16384
imp 16385 89
* 1 16382
+ 16387 5
= 2781 16388
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
imp 16386 16393
imp 16394 89
* 1047 690
s 16396
= 7 16397
imp 16398 89
all 16399
imp 16400 89
* 1 16397
+ 16402 5
= 127 16403
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
imp 16401 16408
imp 16409 89
= 562 16382
imp 16411 89
all 16412
imp 16413 89
+ 16387 127
= 2781 16415
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16414 16420
imp 16421 89
* 1047 2781
s 16423
= 1351 16424
imp 16425 89
all 16426
imp 16427 89
* 1 16424
+ 16429 364
= 3009 16430
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
imp 16428 16435
imp 16436 89
= 7 16424
imp 16438 89
all 16439
imp 16440 89
+ 16429 5
= 3009 16442
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
imp 16441 16447
imp 16448 89
imp 16449 10572
imp 16437 16450
* 1376 3009
s 16452
= 169 16453
imp 16454 89
all 16455
imp 16456 89
* 1 16453
+ 16458 17
= 3808 16459
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 16457 16464
imp 16465 89
= 7 16453
imp 16467 89
all 16468
imp 16469 89
+ 16458 5
= 3808 16471
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
imp 16470 16476
imp 16477 89
imp 16478 104
imp 16466 16479
all 16480
* 283 3808
s 16482
= 169 16483
imp 16484 89
all 16485
imp 16486 89
* 1 16483
+ 16488 17
= 3885 16489
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 16487 16494
imp 16495 89
= 7 16483
imp 16497 89
all 16498
imp 16499 89
+ 16488 5
= 3885 16501
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
imp 16500 16506
imp 16507 89
imp 16508 104
imp 16496 16509
all 16510
all 16511
= 5298 462
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 460 16517
imp 16518 89
= 5298 617
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
imp 616 16524
imp 16525 89
imp 16526 104
imp 16519 16527
all 16528
all 16529
all 16530
spec 630 779 2150
spec 16531 690 16532
spec 16512 364 16533
spec 16481 112 16534
spec 16451 1 16535
mp 16422 16536 2150
mp 16395 16537 2150
subst 16410 112 1 16538 2150
intro 16539
* 6 2781
s 16541
= 169 16542
imp 16543 89
all 16544
imp 16545 89
* 1 16542
+ 16547 17
= 3009 16548
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 16546 16553
imp 16554 89
subst 2550 364 5 16380 5669
subst 16555 5 364 16556 2150
mp 16395 16540 16557
subst 16379 364 5 16380 16558
mp 15762 2150 16559
intro 16560
mp 16293 16364 16561
intro 16562
dne 16563
intro 16564
intro 16565
gen 16566
gen 16567
mp 16075 16291 16568
intro 16569
intro 16570
mp 16094 2150 2150
intro 16572
intro 16573
mp 16096 2150 16574
intro 16575
dne 16576
mp 16094 16571 16577
intro 16578
mp 16090 2150 2150
intro 16580
intro 16581
mp 16096 2150 16582
intro 16583
dne 16584
mp 16090 16579 16585
intro 16586
mp 16097 16587 2150
mp 16290 2150 16588
intro 16589
gen 16590
mp 16099 16283 16591
intro 16592
dne 16593
mp 16078 2150 16594
intro 16595
gen 16596
mp 16054 16071 16597
intro 16598
dne 16599
mp 16052 2150 16600
intro 16601
gen 16602
mp 15992 16041 16603
intro 16604
dne 16605
intro 16606
= 25 168
imp 16608 89
all 16609
imp 16610 89
imp 186 108
imp 16611 16612
spec 124 193 16240
spec 16613 17 16614
spec 102 1 2150
mp 102 16615 16616
mp 423 16617 2150
mp 264 16607 16618
intro 16619
intro 16620
gen 16621
mp 16016 16040 16622
mp 15995 16003 16623
intro 16624
intro 16625
intro 16626
gen 16627
gen 16628
gen 16629
gen 16630
mp 664 15986 16631
intro 16632
+ 470 5
= 16634 364
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 616 16639
imp 16640 89
+ 470 17
= 16642 364
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
imp 460 16647
imp 16648 89
= 665 13024
imp 16650 89
all 16651
imp 16652 89
* 13024 1
+ 16654 112
= 16655 512
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
imp 16653 16660
imp 16661 89
+ 16654 5
= 16663 512
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
imp 13028 16668
imp 16669 89
imp 16670 2095
imp 16662 16671
* 16108 1
+ 16673 17
= 16674 519
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
imp 16112 16679
imp 16680 89
= 7 16108
imp 16682 89
all 16683
imp 16684 89
+ 16673 5
= 16686 519
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 16685 16691
imp 16692 89
imp 16693 104
imp 16681 16694
all 16695
= 587 690
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
imp 586 16701
imp 16702 89
= 289 690
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 287 16708
imp 16709 89
imp 16710 104
imp 16703 16711
all 16712
all 16713
spec 606 127 2150
spec 16714 302 16715
spec 16696 5 16716
spec 16672 1 16717
imp 13037 16670
* 514 1
+ 16720 5
= 16721 519
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
imp 518 16726
imp 16727 89
imp 528 16728
all 16729
= 690 318
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
imp 307 16735
imp 16736 89
= 309 690
imp 16738 89
all 16739
imp 16740 89
imp 16741 89
imp 307 16742
imp 16743 89
imp 16737 16744
all 16745
all 16746
spec 611 127 2150
spec 16747 112 16748
spec 16730 17 16749
spec 16719 5 16750
mp 469 16751 2150
mp 16649 16718 16752
spec 16719 1 16750
mp 624 16754 2150
mp 16641 16753 16755
intro 16756
intro 16757
gen 16758
gen 16759
gen 16760
gen 16761
gen 16762
mp 631 16633 16763
intro 16764
mp 307 2150 2150
intro 16766
intro 16767
mp 324 2150 16768
intro 16769
dne 16770
mp 307 2150 16771
mp 322 2150 2150
intro 16773
intro 16774
mp 324 2150 16775
intro 16776
dne 16777
spec 16644 1 2150
* 428 5
+ 16780 17
= 16781 1
subst 2336 127 318 2150 3090
= 16781 42
= 470 461
spec 66 303 2150
spec 16785 1 16786
refl 309
law 16788
subst 16784 308 317 16787 16789
subst 16782 318 127 16783 16790
mp 310 16779 16791
intro 16792
mp 16646 2150 16793
intro 16794
gen 16795
mp 321 16778 16796
intro 16797
dne 16798
mp 313 16772 16799
intro 16800
intro 16801
gen 16802
gen 16803
gen 16804
gen 16805
mp 612 16765 16806
intro 16807
imp 573 89
all 16809
+ 568 17
= 569 16811
= 3076 15816
imp 16813 8527
spec 3082 17 3083
spec 16814 568 16815
+ 10573 127
= 16817 1
+ 10560 112
+ 10573 112
= 16819 16820
imp 264 2095
imp 121 16822
spec 214 5 2150
spec 16823 1 16824
= 665 563
imp 16826 89
all 16827
imp 16828 89
= 562 829
imp 16830 89
all 16831
imp 16832 89
+ 1020 112
= 16834 512
+ 10560 127
= 16836 512
imp 16837 204
imp 16835 16838
imp 16833 16839
= 1351 1047
imp 16841 89
all 16842
imp 16843 89
+ 1283 127
= 16845 519
+ 9465 364
= 16847 519
imp 16848 204
imp 16846 16849
imp 16844 16850
all 16851
= 3041 1376
imp 16853 89
all 16854
imp 16855 89
+ 3569 364
= 16857 690
* 1047 1
+ 16859 17
= 16860 690
imp 16861 204
imp 16858 16862
imp 16856 16863
all 16864
all 16865
= 562 3738
imp 16867 89
all 16868
imp 16869 89
+ 3704 112
= 16871 779
* 1376 1
+ 16873 17
= 16874 779
imp 16875 204
imp 16872 16876
imp 16870 16877
all 16878
all 16879
all 16880
all 3008
spec 581 364 2150
spec 16882 127 16883
spec 16881 17 16884
spec 16866 112 16885
spec 16852 1 16886
spec 16840 5 16887
mp 16829 16888 2150
mp 573 16889 2150
mp 570 16890 2150
mp 108 16825 16891
= 1351 829
imp 16893 89
all 16894
imp 16895 89
= 16817 512
= 16819 512
imp 16898 264
imp 16897 16899
imp 16896 16900
= 3041 1047
imp 16902 89
all 16903
imp 16904 89
+ 1283 364
= 16906 519
+ 9465 127
= 16908 519
imp 16909 204
imp 16907 16910
imp 16905 16911
all 16912
= 3054 1376
imp 16914 89
all 16915
imp 16916 89
+ 3569 512
= 16918 690
imp 16919 16862
imp 16917 16920
all 16921
all 16922
spec 16881 112 16884
spec 16923 17 16924
spec 16913 5 16925
spec 16901 1 16926
mp 567 16927 2150
mp 570 16928 2150
mp 573 16929 2150
mp 204 16892 16930
subst 2027 5 1 16931 3277
subst 2047 1 5 16932 2250
refl 16811
law 16934
subst 16821 5 1 16933 16935
= 1 16834
refl 572
law 16938
subst 16937 572 364 2150 16939
subst 9460 572 16811 16936 16940
subst 16818 364 16811 16941 2150
mp 16812 16816 16942
mp 8423 2150 16943
intro 16944
gen 16945
mp 16810 2150 16946
intro 16947
dne 16948
mp 37 2150 16949
intro 16950
gen 16951
mp 590 2150 16952
intro 16953
dne 16954
intro 16955
mp 598 2150 2150
intro 16957
intro 16958
mp 600 2150 16959
intro 16960
dne 16961
mp 598 16956 16962
intro 16963
mp 287 2150 2150
intro 16965
intro 16966
mp 600 2150 16967
intro 16968
dne 16969
mp 287 16964 16970
intro 16971
mp 601 16972 2150
intro 16973
mp 591 2150 2150
intro 16975
intro 16976
mp 593 2150 16977
intro 16978
dne 16979
mp 591 16974 16980
intro 16981
intro 3513
intro 16983
mp 593 2150 16984
intro 16985
dne 16986
mp 586 16982 16987
intro 16988
mp 594 16989 2150
intro 16990
intro 16991
gen 16992
gen 16993
gen 16994
gen 16995
mp 607 16808 16996
intro 16997
s 16817
+ 16999 1
= 17000 16817
imp 17001 89
all 17002
imp 17003 89
spec 181 569 2150
+ 16834 1
= 17006 16817
imp 17007 89
all 17008
imp 17009 89
= 17000 16834
imp 17011 89
all 17012
imp 17013 89
+ 10429 364
s 17015
+ 17016 1
+ 8621 127
= 17017 17018
imp 17019 89
all 17020
imp 17021 89
+ 17018 1
= 17023 5
imp 17024 89
all 17025
imp 17026 89
= 17017 5
imp 17028 89
all 17029
imp 17030 89
imp 17027 17031
imp 17022 17032
* 1047 127
+ 17034 512
s 17035
+ 17036 1
= 17037 17
imp 17038 89
all 17039
imp 17040 89
= 17037 5
imp 17042 89
all 17043
imp 17044 89
imp 108 17045
imp 17041 17046
all 17047
s 569
spec 125 17049 2150
spec 17048 572 17050
spec 17033 569 17051
+ 10573 563
+ 17053 1
= 17054 16834
imp 17055 89
all 17056
imp 17057 89
= 17000 17053
imp 17059 89
all 17060
imp 17061 89
+ 10429 829
= 17017 17063
imp 17064 89
all 17065
imp 17066 89
+ 17063 1
= 17068 5
imp 17069 89
all 17070
imp 17071 89
imp 17072 17031
imp 17067 17073
+ 568 561
spec 17048 17075 17050
spec 17074 572 17076
+ 10573 561
+ 17078 1
= 17079 17053
imp 17080 89
all 17081
imp 17082 89
= 17000 17078
imp 17084 89
all 17085
imp 17086 89
+ 10429 563
= 17017 17088
imp 17089 89
all 17090
imp 17091 89
+ 17088 1
= 17093 5
imp 17094 89
all 17095
imp 17096 89
imp 17097 17031
imp 17092 17098
+ 568 283
spec 17048 17100 17050
spec 17099 17075 17101
= 17049 17100
= 16999 1
imp 17104 17031
spec 110 17049 2150
spec 17105 17100 17106
= 1 17078
addS 568 112
law 17109
refl 17100
law 17111
subst 17108 17100 17049 17110 17112
mp 17103 17107 17113
mp 17087 17102 17114
+ 10573 1
= 17116 10573
imp 17117 89
all 17118
imp 17119 89
+ 10429 1
= 17121 10429
imp 17122 89
all 17123
imp 17124 89
+ 10429 5
= 17093 17126
imp 17127 89
all 17128
imp 17129 89
imp 3150 17130
imp 17125 17131
+ 17034 1
= 17133 17034
imp 17134 89
all 17135
imp 17136 89
+ 17034 17
+ 17138 1
+ 17034 5
= 17139 17140
imp 17141 89
all 17142
imp 17143 89
imp 108 17144
imp 17137 17145
all 17146
+ 14694 1
= 17148 112
imp 17149 89
all 17150
imp 17151 89
+ 14694 17
+ 17153 1
= 17154 135
imp 17155 89
all 17156
imp 17157 89
imp 108 17158
imp 17152 17159
all 17160
all 17161
spec 144 568 2150
spec 17162 568 17163
spec 17147 283 17164
spec 17132 561 17165
spec 92 568 2150
mp 17120 17166 17167
mp 567 17168 2150
mp 17083 17115 17169
mp 17062 17077 17170
+ 1020 1
= 17172 16834
imp 17173 89
all 17174
imp 17175 89
= 17054 1020
imp 17177 89
all 17178
imp 17179 89
= 17068 8621
imp 17181 89
all 17182
imp 17183 89
+ 8621 1
= 17185 5
imp 17186 89
all 17187
imp 17188 89
imp 17189 17072
imp 17184 17190
+ 17034 1047
+ 17192 1
= 17193 17
imp 17194 89
all 17195
imp 17196 89
= 17193 5
imp 17198 89
all 17199
imp 17200 89
imp 108 17201
imp 17197 17202
all 17203
spec 125 17075 2150
spec 17204 571 17205
spec 17191 572 17206
* 563 168
+ 17208 1
= 17209 1020
imp 17210 89
all 17211
imp 17212 89
= 17054 17208
imp 17214 89
all 17215
imp 17216 89
* 829 283
= 17068 17218
imp 17219 89
all 17220
imp 17221 89
+ 17218 1
= 17223 5
imp 17224 89
all 17225
imp 17226 89
imp 17227 17072
imp 17222 17228
* 561 6
spec 17204 17230 17205
spec 17229 571 17231
= 17075 17230
= 17053 1
imp 17234 17072
spec 110 17075 2150
spec 17235 17230 17236
= 1 17208
mulS 561 5
law 17239
refl 17230
law 17241
subst 17238 17230 17075 17240 17242
mp 17233 17237 17243
mp 17217 17232 17244
= 17223 1283
imp 17246 89
all 17247
imp 17248 89
imp 3122 17249
imp 8994 17250
* 1047 17
+ 17252 1
= 17253 3569
imp 17254 89
all 17255
imp 17256 89
imp 108 17257
imp 8998 17258
all 17259
= 3774 112
imp 17261 89
all 17262
imp 17263 89
* 1376 17
+ 17265 1
= 17266 148
imp 17267 89
all 17268
imp 17269 89
imp 108 17270
imp 17264 17271
all 17272
all 17273
spec 157 561 2150
spec 17274 561 17275
spec 17260 6 17276
spec 17251 1 17277
mp 10953 17278 10986
mp 186 17279 2150
mp 17213 17245 17280
mp 17180 17207 17281
= 572 572
spec 17174 17 2150
mp 17283 17284 16939
intro 17285
mp 17176 17282 17286
mp 17058 17171 17287
mp 17014 17052 17288
= 572 569
= 16834 1
imp 17291 17027
spec 110 572 2150
spec 17292 569 17293
= 1 16817
refl 569
law 17296
subst 17295 569 364 2150 17297
subst 17291 364 569 17298 2150
mp 17290 17294 17299
mp 17010 17289 17300
mp 17004 17005 17301
intro 17302
imp 204 89
spec 559 1 2150
spec 558 5 17305
mp 17304 17306 2150
mp 186 17303 17307
intro 17308
dne 17309
intro 17310
intro 17311
intro 17312
gen 17313
gen 17314
gen 17315
gen 17316
gen 17317
gen 17318
mp 582 16998 17319
intro 17320
imp 2047 89
spec 210 1 2150
spec 209 5 17323
imp 272 264
spec 206 5 2150
spec 17325 1 17326
mp 200 17327 2150
mp 204 17324 17328
imp 2095 121
spec 110 5 2150
spec 17330 1 17331
subst 2047 1 5 2150 2250
mp 104 17332 17333
mp 108 2150 17334
intro 17335
mp 17322 17329 17336
intro 17337
gen 17338
gen 17339
mp 560 17321 17340
intro 17341
+ 5 317
= 17343 127
spec 16235 317 2150
* 5 428
+ 17 17346
= 17347 1
= 25 42
spec 15 5 2150
spec 17349 317 17350
subst 17348 318 127 16783 17351
mp 17344 17345 17352
intro 17353
mp 16237 2150 17354
intro 17355
gen 17356
mp 321 16778 17357
intro 17358
dne 17359
intro 17360
gen 17361
gen 17362
gen 17363
gen 17364
mp 557 17342 17365
intro 17366
* 13410 1
* 13024 17
s 17369
= 17368 17370
imp 17371 89
all 17372
imp 17373 89
imp 1980 17374
all 17375
imp 17376 89
all 17377
imp 204 368
imp 229 17379
all 17380
* 6 512
s 17382
* 17383 1
* 12920 17
s 17385
= 17384 17386
imp 17387 89
all 17388
imp 17389 89
imp 423 17390
all 17391
imp 17392 89
all 17393
imp 17394 89
imp 17381 17395
imp 359 17396
spec 442 17 2150
spec 17397 5 17398
mp 493 17399 2150
mp 500 17400 2150
+ 13029 112
= 5 17402
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
imp 16653 17407
imp 17408 89
imp 699 15762
imp 683 17410
all 17411
all 17412
imp 17413 89
imp 17409 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
s 16780
* 427 364
+ 17421 17
* 17420 17422
+ 364 17423
= 17424 462
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
imp 460 17429
imp 17430 89
* 16108 112
s 17432
* 16107 519
+ 17434 127
* 17433 17435
+ 519 17436
= 17437 521
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
imp 518 17442
imp 17443 89
imp 528 17444
imp 511 17445
all 17446
all 17447
imp 17448 89
imp 17431 17449
imp 17450 89
s 308
* 302 127
+ 17453 5
* 17452 17454
+ 127 17455
spec 17417 17456 2150
= 25 427
imp 17458 89
all 17459
imp 17460 89
imp 121 13207
spec 175 5 2150
spec 17462 302 17463
= 128 427
imp 17465 89
all 17466
imp 17467 89
= 25 127
imp 17469 89
all 17470
imp 17471 89
imp 15568 121
imp 2944 17473
= 128 17
imp 17475 89
all 17476
imp 17477 89
imp 108 635
imp 17478 17479
all 17480
spec 125 5 2150
spec 17481 112 17482
spec 17474 302 17483
mp 17472 17484 2150
+ 6785 1
= 17486 427
imp 17487 89
all 17488
imp 17489 89
= 128 6785
imp 17491 89
all 17492
imp 17493 89
= 2945 4229
imp 17495 89
all 17496
imp 17497 89
+ 4229 1
= 17499 5
imp 17500 89
all 17501
imp 17502 89
imp 17503 15568
imp 17498 17504
= 2950 17
imp 17506 89
all 17507
imp 17508 89
imp 108 2954
imp 17509 17510
all 17511
spec 125 112 2150
spec 17512 6484 17513
spec 17505 302 17514
= 112 6484
imp 10572 15568
spec 110 112 2150
spec 17517 6484 17518
= 1 6785
refl 6484
law 17521
subst 17520 6484 112 6828 17522
mp 17516 17519 17523
mp 17494 17515 17524
= 128 127
imp 17526 89
all 17527
imp 17528 89
= 17499 568
imp 17530 89
all 17531
imp 17532 89
imp 15568 17533
imp 2896 17534
= 216 563
imp 17536 89
all 17537
imp 17538 89
+ 2381 1
= 17540 1020
imp 17541 89
all 17542
imp 17543 89
imp 108 17544
imp 17539 17545
all 17546
= 17540 148
imp 17548 89
all 17549
imp 17550 89
imp 108 17551
imp 493 17552
all 17553
all 17554
spec 157 51 2150
spec 17555 168 17556
spec 17547 112 17557
spec 17535 112 17558
spec 220 17 2150
mp 2892 17559 17560
spec 92 112 2150
mp 17529 17561 17562
mp 17490 17525 17563
mp 17468 17485 17564
mp 17461 17464 17565
mp 460 2150 17566
* 1 17454
+ 17568 127
* 17569 303
+ 17570 5
= 17456 17571
spec 17426 17569 2150
s 470
* 17574 17422
+ 364 17575
* 1 17422
+ 17577 364
* 17578 428
+ 17579 17
= 17576 17580
s 16654
* 13023 512
+ 17583 5
* 17582 17584
+ 512 17585
* 1 17584
+ 17587 512
* 17588 13024
+ 17589 5
= 17586 17590
all 17591
s 16673
* 16107 17
+ 17594 5
* 17593 17595
+ 17 17596
* 1 17595
+ 17598 17
* 17599 16108
+ 17600 5
= 17597 17601
all 17602
all 17603
spec 455 302 2150
spec 17604 127 17605
spec 17592 5 17606
spec 17581 1 17607
mp 17572 17573 17608
intro 17609
mp 17428 17567 17610
intro 17611
mp 17431 2150 17612
= 16720 17436
imp 17614 89
all 17615
imp 17616 89
* 13309 1
= 17618 5
imp 17619 89
all 17620
imp 17621 89
= 10054 13315
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
imp 13313 17627
imp 17628 89
imp 17622 17629
imp 13322 17630
+ 17583 112
* 17370 17632
= 169 15294
imp 17634 89
all 17635
imp 17636 89
+ 15299 17
= 779 17638
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
imp 17637 17643
imp 17644 89
* 15294 1
= 17646 5
imp 17647 89
all 17648
imp 17649 89
= 6528 17638
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
imp 17637 17655
imp 17656 89
imp 17650 17657
imp 17645 17658
all 17659
= 169 15878
imp 17661 89
all 17662
imp 17663 89
+ 15883 17
= 2781 17665
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
imp 17664 17670
imp 17671 89
* 15878 1
= 17673 5
imp 17674 89
all 17675
imp 17676 89
+ 2781 5
= 17678 17665
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
imp 17664 17683
imp 17684 89
imp 17677 17685
imp 17672 17686
all 17687
all 17688
= 3009 462
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
imp 460 17694
imp 17695 89
+ 3009 5
= 17697 462
imp 17698 89
all 17699
imp 17700 89
imp 17701 89
imp 460 17702
imp 17703 89
imp 474 17704
imp 17696 17705
all 17706
all 17707
all 17708
spec 488 512 2150
spec 17709 364 17710
spec 17689 5 17711
spec 17660 1 17712
spec 17631 17633 17713
mp 528 17714 2150
= 16720 17433
imp 17716 89
all 17717
imp 17718 89
* 829 519
s 17720
* 17721 127
s 17722
= 17618 17723
imp 17724 89
all 17725
imp 17726 89
* 17723 5
= 17618 17728
imp 17729 89
all 17730
imp 17731 89
imp 17727 17732
= 17646 17
imp 17734 89
all 17735
imp 17736 89
= 17646 69
imp 17738 89
all 17739
imp 17740 89
imp 17737 17741
all 17742
spec 249 13410 2150
spec 17743 17370 17744
spec 17733 17632 17745
* 6 519
s 17747
* 17748 1
= 17749 17723
imp 17750 89
all 17751
imp 17752 89
imp 2507 17753
spec 17754 5 2150
mp 511 17755 2150
mp 17719 17746 17756
mp 17617 17715 17757
intro 17758
intro 17759
gen 17760
gen 17761
mp 17448 17613 17762
intro 17763
mp 17451 17457 17764
intro 17765
mp 17419 2150 17766
intro 17767
gen 17768
mp 17378 17401 17769
intro 17770
dne 17771
intro 17772
intro 17773
intro 17774
gen 17775
gen 17776
gen 17777
gen 17778
mp 552 17367 17779
intro 17780
mp 460 2150 2150
intro 17782
intro 17783
mp 468 2150 17784
intro 17785
dne 17786
mp 460 2150 17787
mp 466 2150 2150
intro 17789
intro 17790
mp 468 2150 17791
intro 17792
dne 17793
+ 512 17
= 17795 17402
imp 17796 89
all 17797
imp 17798 89
= 16654 17
imp 17800 89
all 17801
+ 519 112
+ 16113 127
= 17803 17804
imp 17805 89
all 17806
imp 17807 89
* 8 13024
+ 17809 112
= 17795 17810
spec 17806 8 2150
* 18 16108
+ 17813 127
= 15816 17814
* 5 13024
+ 17816 112
subst 5218 512 17817 2150 5464
* 17 16108
+ 17819 127
+ 17820 1
= 17821 17814
* 16108 5
= 1 17823
refl 16654
law 17825
subst 17824 16654 17 2150 17826
subst 2008 17 16654 17827 3322
+ 17820 17823
= 17829 1
* 1 5869
* 5 5869
+ 875 112
+ 17832 17833
+ 5 17834
+ 3151 17835
+ 17831 17836
+ 1 17837
= 1 17814
= 17814 1
+ 17832 875
+ 5 17841
+ 3151 17842
+ 17831 17843
+ 1 17844
+ 17845 112
* 5 12603
* 17 12603
+ 17848 3989
+ 17 17849
+ 1206 17850
+ 17847 17851
+ 5 17852
+ 17853 127
= 17854 1
+ 17844 112
+ 1 17856
+ 17852 127
+ 5 17858
= 17859 8
= 17858 1
+ 17843 112
+ 17831 17862
+ 17851 127
+ 17847 17864
+ 17847 1
= 17865 17866
= 17864 1
+ 17842 112
+ 3151 17869
+ 17850 127
+ 1206 17871
+ 1206 1
= 17872 17873
= 17871 1
+ 17841 112
+ 5 17876
+ 17849 127
+ 17 17878
= 17879 25
+ 17849 1
+ 17848 4125
= 17881 17882
* 112 12694
+ 17884 5
+ 17885 1
+ 17884 8
= 17886 17887
all 17888
spec 23 17832 2150
spec 17889 875 17890
spec 17883 112 17891
refl 17877
law 17893
subst 17880 17876 17834 17892 17894
+ 17850 1
+ 17 17881
= 17896 17897
+ 112 8
= 159 17899
all 17900
spec 23 5 2150
spec 17901 17841 17902
spec 17898 112 17903
subst 17875 17877 17835 17895 17904
refl 17870
law 17906
subst 17874 17869 17835 17905 17907
+ 17851 1
+ 1206 17896
= 17909 17910
+ 5707 5
+ 17912 1
+ 5707 8
= 17913 17914
all 17915
spec 23 3151 2150
spec 17916 17842 17917
spec 17911 112 17918
subst 17868 17870 17836 17908 17919
refl 17863
law 17921
subst 17867 17862 17836 17920 17922
+ 17852 1
+ 17847 17909
= 17924 17925
* 17 12694
+ 17927 5
+ 17928 1
+ 17927 8
= 17929 17930
all 17931
spec 23 17831 2150
spec 17932 17843 17933
spec 17926 112 17934
subst 17861 17863 17837 17923 17935
refl 17857
law 17937
subst 17860 17856 17837 17936 17938
+ 17853 1
+ 5 17924
= 17940 17941
spec 23 1 2150
spec 22 17844 17943
spec 17942 112 17944
subst 17855 17857 17838 17939 17945
= 17814 3076
= 17813 1
+ 5869 364
+ 51 17949
* 13 17950
+ 5 17
+ 12603 512
+ 51 17953
* 17952 17954
= 17955 1
+ 17831 3151
+ 1 17957
+ 17958 17842
+ 17847 1206
+ 5 17960
+ 17961 17850
= 17962 1
+ 17957 17842
+ 1 17964
+ 17960 17850
+ 5 17966
= 17967 8
+ 17960 1
+ 17847 17873
= 17969 17970
spec 17932 3151 17933
spec 17971 17842 17972
refl 17965
law 17974
subst 17968 17964 17844 17973 17975
+ 17961 1
+ 5 17969
= 17977 17978
spec 22 17957 17943
spec 17979 17842 17980
subst 17963 17965 17845 17976 17981
* 1 17950
* 5 17950
+ 17983 17984
* 5 17954
* 17 17954
+ 17986 17987
= 17988 1
+ 17958 17984
+ 17961 17987
= 17991 17977
= 17987 1
* 5 17949
+ 9946 17994
* 17 17953
+ 9948 17996
= 17997 1
+ 5 17994
+ 17 17996
= 18000 25
+ 12603 1
* 17 18002
+ 17848 70
= 18003 18004
spec 9859 5869 9860
spec 18005 364 18006
refl 17999
law 18008
subst 18001 17994 17841 18007 18009
+ 1 17996
= 17997 18011
refl 17995
law 18013
subst 18012 9946 5 9954 18014
subst 17998 17999 17842 18010 18015
spec 9966 17949 9967
subst 17993 17995 17842 18016 18017
refl 17990
law 18019
subst 17992 17984 17842 18018 18020
+ 1 17987
= 17988 18022
= 17986 1
* 1 17949
+ 52 18025
* 5 17953
+ 9946 18027
= 18028 1
+ 1 18025
+ 5 18027
= 18031 8
* 5 18002
+ 17847 59
= 18033 18034
spec 74 1 2150
spec 73 5869 18036
spec 18035 364 18037
refl 18030
law 18039
subst 18032 18025 17957 18038 18040
+ 1 18027
= 18028 18042
spec 53 1 2150
refl 18026
law 18045
subst 18043 52 1 18044 18046
subst 18029 18030 17958 18041 18047
* 5 216
+ 9946 59
= 18049 18050
spec 73 51 18036
spec 18051 17949 18052
subst 18024 18026 17958 18048 18053
refl 17985
law 18055
subst 18023 17983 17958 18054 18056
subst 17989 17990 17959 18021 18057
* 17952 1
+ 59 70
= 18059 18060
spec 80 1 2150
spec 79 5 18062
spec 18061 17950 18063
subst 17956 17985 17959 18058 18064
subst 17956 17959 17845 17982 18065
* 13 13024
* 17952 16108
= 18068 18059
= 16108 1
+ 17949 51
+ 17953 51
= 18072 1
+ 5869 4182
+ 12603 216
+ 51 18002
= 18075 18076
+ 12694 8
+ 12694 1
+ 5 18079
= 18078 18080
all 18081
spec 34 5869 2150
spec 18082 51 18083
spec 18077 364 18084
+ 5869 4275
+ 12603 4280
= 18087 18002
refl 18086
law 18089
subst 18088 4275 4182 4279 18090
+ 17953 1
+ 12603 2950
= 18092 18093
+ 12694 5
+ 18095 1
= 18096 18078
all 18097
spec 23 5869 2150
spec 18098 364 18099
spec 18094 51 18100
subst 18073 18086 18074 18091 18101
subst 18073 18074 17950 18085 18102
s 17949
= 1 18072
+ 17949 0
s 18106
+ 17953 0
s 18108
= 18109 193
add0 17949
law 18111
refl 18107
law 18113
subst 18110 18106 17949 18112 18114
addS 17949 0
law 18116
subst 18073 18107 18104 18115 18117
refl 18071
law 18119
subst 18105 18071 18104 18118 18120
= 16108 193
= 16107 1
+ 51 127
* 18124 364
* 4182 512
= 18126 1
+ 364 5869
spec 4277 5869 4278
+ 4229 5869
+ 4231 12603
+ 1 12603
= 18131 18132
refl 18130
law 18134
subst 18133 4229 364 4237 18135
* 4182 1
+ 55 2522
= 18137 18138
spec 2404 127 2405
spec 18139 364 18140
subst 18127 18130 18128 18136 18141
subst 18127 18128 17949 18129 18142
= 16107 4026
= 563 1
+ 127 51
= 2945 3079
spec 15 127 2150
spec 18147 51 18148
= 1 4275
= 4275 1
+ 127 0
s 18152
= 4284 193
add0 127
law 18155
refl 18153
law 18157
subst 18154 18152 127 18156 18158
addS 127 0
law 18160
subst 18151 18153 561 18159 18161
refl 18146
law 18163
subst 18150 18146 561 18162 18164
subst 18145 18146 18124 18149 18165
refl 13023
law 18167
subst 18144 561 18124 18166 18168
subst 18123 18125 17949 18143 18169
refl 13024
law 18171
subst 18122 13023 17949 18170 18172
subst 18070 18104 18071 18121 18173
subst 18070 18071 17950 18103 18174
refl 18067
law 18176
subst 18069 13024 17950 18175 18177
= 17813 16113
spec 17349 1 17350
refl 17809
law 18181
subst 18179 8 13 18180 18182
subst 17948 18067 17951 18178 18183
subst 17948 17951 17845 18066 18184
refl 17810
law 18186
subst 17947 17809 17845 18185 18187
subst 17840 17846 17838 17946 18188
subst 17839 17810 17838 18189 18187
+ 17835 17958
+ 3989 127
+ 17848 18192
+ 17 18193
+ 18194 17961
= 18195 1
+ 3151 17834
+ 17831 18197
+ 1 18198
+ 5 18199
+ 1206 18193
+ 17847 18201
+ 5 18202
+ 17 18203
= 18204 1
+ 5 18198
+ 1 18206
+ 17 18202
+ 5 18208
= 18209 8
= 18208 1
+ 5 18197
+ 17831 18212
+ 17 18201
+ 17847 18214
= 18215 17866
+ 17 17873
+ 1206 25
= 18217 18218
+ 5 113
= 17899 18220
all 18221
spec 34 5 2150
spec 18222 3151 18223
spec 18219 17834 18224
refl 18213
law 18226
subst 18216 18212 17836 18225 18227
+ 17 17866
+ 17847 25
= 18229 18230
spec 18222 17831 18223
spec 18231 18197 18232
subst 18211 18213 17837 18228 18233
refl 18207
law 18235
subst 18210 18206 17837 18234 18236
spec 18222 1 18223
spec 32 18198 18238
subst 18205 18207 17838 18237 18239
+ 17834 17958
+ 5 18241
+ 18193 17961
+ 17 18243
= 18244 25
= 18243 1
+ 3151 17833
+ 17831 18247
+ 1 18248
+ 17832 18249
+ 1206 18192
+ 17847 18251
+ 5 18252
+ 17848 18253
= 18254 1
+ 17832 18248
+ 1 18256
+ 17848 18252
+ 5 18258
= 18259 8
= 18258 1
+ 17832 18247
+ 17831 18262
+ 17848 18251
+ 17847 18264
= 18265 17866
+ 17848 17873
+ 17848 1
+ 1206 18268
= 18267 18269
+ 17884 1
+ 5 18271
= 17887 18272
all 18273
spec 34 17832 2150
spec 18274 3151 18275
spec 18270 17833 18276
refl 18263
law 18278
subst 18266 18262 18197 18277 18279
+ 17848 17866
+ 17847 18268
= 18281 18282
spec 18274 17831 18275
spec 18283 18247 18284
subst 18261 18263 18198 18280 18285
refl 18257
law 18287
subst 18260 18256 18198 18286 18288
+ 17848 8
+ 5 18268
= 18290 18291
spec 18274 1 18275
spec 18292 18248 18293
subst 18255 18257 18199 18289 18294
+ 17833 17958
+ 17832 18296
+ 18192 17961
+ 17848 18298
= 18299 18268
= 18298 1
+ 3151 112
+ 17831 18302
+ 1 18303
+ 875 18304
+ 1206 127
+ 17847 18306
+ 5 18307
+ 3989 18308
= 18309 1
+ 875 18303
+ 1 18311
+ 3989 18307
+ 5 18313
= 18314 8
= 18313 1
+ 875 18302
+ 17831 18317
+ 3989 18306
+ 17847 18319
= 18320 17866
+ 3989 17873
+ 1206 4125
= 18322 18323
+ 4056 8
+ 4056 1
+ 5 18326
= 18325 18327
all 18328
spec 34 875 2150
spec 18329 3151 18330
spec 18324 112 18331
refl 18318
law 18333
subst 18321 18317 18247 18332 18334
+ 3989 17866
+ 17847 4125
= 18336 18337
spec 18329 17831 18330
spec 18338 18302 18339
subst 18316 18318 18248 18335 18340
refl 18312
law 18342
subst 18315 18311 18248 18341 18343
+ 3989 8
+ 5 4125
= 18345 18346
spec 18329 1 18330
spec 18347 18303 18348
subst 18310 18312 18249 18344 18349
+ 112 17958
+ 875 18351
+ 127 17961
+ 3989 18353
= 18354 4125
= 18353 1
+ 112 17957
+ 1 18357
+ 127 17960
+ 5 18359
= 18360 8
= 18359 1
+ 112 3151
+ 17831 18363
+ 127 1206
+ 17847 18365
= 18366 17866
= 128 3076
spec 15 112 2150
spec 18368 3151 18369
refl 18364
law 18371
subst 18367 18363 18302 18370 18372
+ 127 17866
+ 17847 128
= 18374 18375
+ 364 8
+ 5 2945
= 18377 18378
all 18379
spec 34 112 2150
spec 18380 17831 18381
spec 18376 3151 18382
subst 18362 18364 18303 18373 18383
refl 18358
law 18385
subst 18361 18357 18303 18384 18386
+ 127 8
+ 5 128
= 18388 18389
spec 18380 1 18381
spec 18390 17957 18391
subst 18356 18358 18304 18387 18392
refl 18352
law 18394
subst 18355 18351 18304 18393 18395
+ 18192 1
+ 3989 128
= 18397 18398
+ 4057 1
= 18400 18325
all 18401
spec 23 875 2150
spec 18402 112 18403
spec 18399 17958 18404
subst 18301 18352 18305 18396 18405
subst 18301 18305 18249 18350 18406
refl 18297
law 18408
subst 18300 18296 18249 18407 18409
+ 18193 1
+ 17848 18397
= 18411 18412
spec 17889 17833 17890
spec 18413 17958 18414
subst 18246 18297 18250 18410 18415
subst 18246 18250 18199 18295 18416
refl 18242
law 18418
subst 18245 18241 18199 18417 18419
+ 18194 1
+ 17 18411
= 18421 18422
spec 17901 17834 17902
spec 18423 17958 18424
subst 18196 18242 18200 18420 18425
subst 18196 18200 17838 18240 18426
+ 17835 16654
+ 18194 17823
= 18429 18421
= 17823 1
* 17950 1
* 17954 5
= 18433 1
* 17949 1
+ 55 18435
* 17953 5
+ 719 18437
= 18438 1
+ 1 18435
+ 5 18437
= 18441 8
= 18437 1
* 5869 1
+ 18444 2522
* 12603 5
+ 18446 2716
= 18447 1
+ 17831 2522
+ 17847 2716
= 18450 17866
spec 4027 1 4028
refl 18449
law 18453
subst 18451 2522 3151 18452 18454
+ 1 2716
= 18447 18456
= 18446 1
* 127 3151
* 364 1206
= 18460 1
* 3655 364
* 875 1
* 5 2522
= 18463 18464
spec 85 127 9828
spec 18465 364 18466
* 2482 364
* 2691 512
= 18469 4026
= 2522 3151
spec 66 127 2150
spec 18471 1 18472
refl 18468
law 18474
subst 18470 2482 3655 18473 18475
= 1 18469
* 2716 1
* 512 59
= 18478 18479
all 18480
spec 86 127 2150
spec 18481 1 18482
spec 6174 364 18483
subst 18477 18468 18459 18484 18475
subst 18461 18468 18462 18476 18485
subst 18461 18462 17831 18467 18486
* 127 2522
* 364 2716
= 18489 2522
refl 18488
law 18491
subst 18490 2522 3151 18452 18492
* 12603 1
* 364 4025
= 18494 18495
spec 18481 364 18482
spec 18496 1 18497
subst 18458 18488 18459 18493 18498
subst 18458 18459 17831 18487 18499
refl 18445
law 18501
subst 18457 18444 17831 18500 18502
subst 18448 18449 17957 18455 18503
* 17953 1
+ 18494 4025
= 18505 18506
* 18095 1
* 12694 1
+ 18509 59
= 18508 18510
all 18511
spec 80 5869 2150
spec 18512 364 18513
spec 18507 1 18514
subst 18443 18445 17957 18504 18515
refl 18440
law 18517
subst 18442 18435 17957 18516 18518
+ 1 18437
= 18438 18520
refl 18436
law 18522
subst 18521 55 1 9901 18523
subst 18439 18440 17958 18519 18524
* 17954 1
+ 55 18505
= 18526 18527
spec 2404 17949 2405
spec 18528 1 18529
subst 18434 18436 17958 18525 18530
= 17823 64
subst 18532 13024 17950 18175 17826
subst 18431 18432 17958 18531 18533
refl 18428
law 18535
subst 18430 16654 17958 18534 18536
+ 1 17823
= 17829 18538
= 17820 1
= 17820 3076
= 17819 1
= 17819 70
refl 17816
law 18544
subst 18543 13024 17950 18175 18545
subst 18542 17984 17842 18018 18546
refl 17817
law 18548
subst 18541 17816 17842 18547 18549
subst 18540 17869 17835 17905 18550
+ 17817 16654
refl 18552
law 18553
subst 18539 17817 17835 18551 18554
subst 17830 18428 18191 18537 18555
subst 17830 18191 17838 18427 18556
subst 17830 17838 17810 18190 18557
subst 17822 16654 17 17828 18558
subst 17815 17817 512 17818 18559
mp 17811 17812 18560
intro 18561
mp 17808 2150 18562
intro 18563
gen 18564
mp 17802 2150 18565
intro 18566
dne 18567
mp 17799 2150 18568
intro 18569
gen 18570
mp 465 17794 18571
intro 18572
dne 18573
mp 479 17788 18574
intro 18575
intro 18576
intro 18577
gen 18578
gen 18579
gen 18580
gen 18581
gen 18582
mp 489 17781 18583
intro 18584
* 666 2079
+ 112 18586
= 18587 1
* 1 1533
* 1 5678
* 112 112
* 17 18591
* 1 18592
+ 17 5678
+ 5 18594
+ 18593 18595
+ 18590 18596
+ 18589 18597
+ 64 18598
* 5 2079
+ 18600 112
* 18601 561
+ 18602 17
= 1 18603
= 18603 1
+ 18593 18594
+ 18590 18606
+ 18589 18607
+ 64 18608
+ 18609 5
* 5 3648
* 5 1055
* 127 127
* 112 18613
* 5 18614
+ 112 1055
+ 18615 18616
+ 18612 18617
+ 18611 18618
+ 977 18619
+ 18620 17
= 18621 1
+ 18608 5
+ 64 18623
+ 18619 17
+ 977 18625
= 18626 9777
= 18625 1
+ 18607 5
+ 18589 18629
+ 18618 17
+ 18611 18631
+ 18611 1
= 18632 18633
= 18631 1
+ 18606 5
+ 18590 18636
+ 18617 17
+ 18612 18638
+ 18612 1
= 18639 18640
= 18638 1
+ 18594 5
+ 18593 18643
+ 18616 17
+ 18615 18645
+ 18615 1
= 18646 18647
= 18645 1
+ 5 5678
+ 17 18650
+ 112 25
+ 17 113
= 18652 18653
all 18390
spec 34 17 2150
spec 18655 5 18656
spec 18654 5678 18657
+ 17 9797
+ 1055 17
+ 112 18660
= 18661 113
+ 1 1055
= 5760 18663
spec 15 5678 2150
spec 18664 5 18665
refl 18659
law 18667
subst 18662 9797 18650 18666 18668
+ 18616 1
+ 112 5760
= 18670 18671
+ 15636 1
= 18673 18388
all 18674
spec 23 17 2150
spec 18675 5678 18676
spec 18672 5 18677
subst 18649 18659 18651 18669 18678
subst 18649 18651 18595 18658 18679
refl 18644
law 18681
subst 18648 18643 18595 18680 18682
+ 18617 1
+ 18615 18670
= 18684 18685
* 364 364
* 127 18687
* 17 18688
+ 18689 5
+ 18690 1
+ 18689 8
= 18691 18692
all 18693
spec 23 18593 2150
spec 18694 18594 18695
spec 18686 5 18696
subst 18642 18644 18596 18683 18697
refl 18637
law 18699
subst 18641 18636 18596 18698 18700
+ 18618 1
+ 18612 18684
= 18702 18703
* 17 5869
+ 18705 5
+ 18706 1
+ 18705 8
= 18707 18708
all 18709
spec 23 18590 2150
spec 18710 18606 18711
spec 18704 5 18712
subst 18635 18637 18597 18701 18713
refl 18630
law 18715
subst 18634 18629 18597 18714 18716
+ 18619 1
+ 18611 18702
= 18718 18719
* 17 939
+ 18721 5
+ 18722 1
+ 18721 8
= 18723 18724
all 18725
spec 23 18589 2150
spec 18726 18607 18727
spec 18720 5 18728
subst 18628 18630 18598 18717 18729
refl 18624
law 18731
subst 18627 18623 18598 18730 18732
+ 18620 1
+ 977 18718
= 18734 18735
spec 9801 18608 9802
spec 18736 5 18737
subst 18622 18624 18599 18733 18738
= 18603 42
= 18602 1
+ 18590 17
+ 64 18742
+ 51 112
* 18743 18744
+ 18612 112
+ 977 18746
* 18747 18124
= 18748 1
+ 64 18589
+ 18750 18607
+ 977 18611
+ 18752 1
+ 977 18633
= 18753 18754
spec 9801 18589 9802
spec 18755 18607 18756
* 64 18744
* 18742 18744
+ 18758 18759
* 977 18124
* 18746 18124
+ 18761 18762
= 18763 1
+ 18750 18759
+ 18752 18762
= 18766 18753
= 18762 1
+ 18590 18593
+ 18769 18594
+ 18612 18615
+ 18771 1
+ 18612 18647
= 18772 18773
spec 18710 18593 18711
spec 18774 18594 18775
* 18590 18744
* 17 18744
+ 18777 18778
* 18612 18124
* 112 18124
+ 18780 18781
= 18782 1
+ 18769 18778
+ 18771 18781
= 18785 18772
= 18781 1
+ 9948 5678
* 112 51
+ 18789 1055
= 18790 18663
spec 53 17 2150
refl 18788
law 18793
subst 18791 9948 17 18792 18794
* 112 216
+ 18789 238
= 18796 18797
* 127 8
+ 2088 2482
= 18799 18800
all 18801
spec 74 17 2150
spec 18802 51 18803
spec 18798 112 18804
subst 18787 18788 18594 18795 18805
refl 18784
law 18807
subst 18786 18778 18594 18806 18808
+ 1 18781
= 18782 18810
= 18780 1
* 18590 51
* 18590 112
+ 18813 18814
* 18612 51
* 18612 127
+ 18816 18817
= 18818 1
+ 18590 18814
+ 18612 18817
= 18821 18640
= 18817 1
* 5678 112
* 1 18824
* 1055 127
* 5 18826
= 18827 59
spec 6150 112 6156
refl 18825
law 18830
subst 18828 18824 18592 18829 18831
* 18612 1
* 5 6148
= 18833 18834
spec 85 5678 9828
spec 18835 112 18836
subst 18823 18825 18593 18832 18837
refl 18820
law 18839
subst 18822 18814 18593 18838 18840
+ 1 18817
= 18818 18842
spec 53 18590 2150
refl 18815
law 18845
subst 18843 18813 18590 18844 18846
subst 18819 18820 18769 18841 18847
* 18612 216
+ 18816 18833
= 18849 18850
* 18705 8
* 18705 5
* 18705 1
+ 18853 18854
= 18852 18855
all 18856
spec 74 18590 2150
spec 18857 51 18858
spec 18851 112 18859
subst 18812 18815 18769 18848 18860
refl 18779
law 18862
subst 18811 18777 18769 18861 18863
subst 18783 18784 18770 18809 18864
* 18746 1
+ 18833 238
= 18866 18867
* 18706 1
+ 18854 59
= 18869 18870
all 18871
spec 80 18590 2150
spec 18872 17 18873
spec 18868 18744 18874
subst 18768 18779 18770 18865 18875
subst 18768 18770 18607 18776 18876
refl 18765
law 18878
subst 18767 18759 18607 18877 18879
+ 1 18762
= 18763 18881
= 18761 1
* 64 51
* 64 112
+ 18884 18885
* 977 51
* 977 127
+ 18887 18888
= 18889 1
+ 64 18885
+ 977 18888
= 18892 9777
spec 9827 112 9829
refl 18891
law 18895
subst 18893 18885 18589 18894 18896
+ 1 18888
= 18889 18898
spec 53 64 2150
refl 18886
law 18901
subst 18899 18884 64 18900 18902
subst 18890 18891 18750 18897 18903
* 977 216
+ 18887 9825
= 18905 18906
* 5678 8
* 5678 5
* 5678 1
+ 18909 18910
= 18908 18911
all 18912
spec 74 64 2150
spec 18913 51 18914
spec 18907 112 18915
subst 18883 18886 18750 18904 18916
refl 18760
law 18918
subst 18882 18758 18750 18917 18919
subst 18764 18765 18751 18880 18920
* 18747 1
+ 9825 18866
= 18922 18923
* 9797 1
+ 18910 59
= 18925 18926
all 18927
spec 80 64 2150
spec 18928 18742 18929
spec 18924 18744 18930
subst 18749 18760 18751 18921 18931
subst 18749 18751 18609 18757 18932
* 18743 283
* 18747 561
= 18935 18922
= 561 1
+ 112 51
spec 18368 51 18369
= 1 18146
= 18146 1
+ 112 0
s 18942
= 18153 193
add0 112
law 18945
refl 18943
law 18947
subst 18944 18942 112 18946 18948
addS 112 0
law 18950
subst 18941 18943 283 18949 18951
refl 18938
law 18953
subst 18940 18938 283 18952 18954
subst 18937 18938 18744 18939 18955
refl 18934
law 18957
subst 18936 283 18744 18956 18958
* 1 561
= 18602 18960
= 18601 1
+ 64 18590
+ 18963 17
+ 977 18612
+ 18965 1
+ 977 18640
= 18966 18967
spec 9801 18590 9802
spec 18968 17 18969
= 18601 15816
= 18600 1
* 1 18650
* 5 25
+ 977 59
= 18974 18975
spec 73 5 18036
spec 18976 5678 18977
= 18600 59
= 2079 1
= 2079 42
refl 445
law 18982
subst 18981 348 5678 6164 18983
subst 18980 9797 18650 18666 18984
refl 448
law 18986
subst 18979 445 18650 18985 18987
subst 18972 18973 18963 18978 18988
refl 449
law 18990
subst 18971 448 18963 18989 18991
subst 18962 18964 18743 18970 18992
refl 450
law 18994
subst 18961 449 18743 18993 18995
subst 18741 18934 18745 18959 18996
subst 18741 18745 18609 18933 18997
refl 451
law 18999
subst 18740 450 18609 18998 19000
subst 18605 18610 18599 18739 19001
subst 18604 451 18599 19002 19000
+ 18593 18650
+ 18590 19004
+ 18589 19005
+ 64 19006
+ 17 19007
+ 17 1055
+ 18615 19009
+ 18612 19010
+ 18611 19011
+ 977 19012
+ 112 19013
= 19014 1
+ 17 19006
+ 64 19016
+ 112 19012
+ 977 19018
= 19019 9777
= 19018 1
+ 17 19005
+ 18589 19022
+ 112 19011
+ 18611 19024
= 19025 18633
= 19024 1
+ 17 19004
+ 18590 19028
+ 112 19010
+ 18612 19030
= 19031 18640
= 19030 1
+ 18593 18651
+ 112 19009
+ 18615 19035
= 19036 18647
refl 19034
law 19038
subst 19037 18651 18595 18658 19039
+ 112 18647
+ 18615 113
= 19041 19042
spec 18655 18593 18656
spec 19043 18650 19044
subst 19033 19034 18596 19040 19045
refl 19029
law 19047
subst 19032 19028 18596 19046 19048
+ 112 18640
+ 18612 113
= 19050 19051
spec 18655 18590 18656
spec 19052 19004 19053
subst 19027 19029 18597 19049 19054
refl 19023
law 19056
subst 19026 19022 18597 19055 19057
+ 112 18633
+ 18611 113
= 19059 19060
spec 18655 18589 18656
spec 19061 19005 19062
subst 19021 19023 18598 19058 19063
refl 19017
law 19065
subst 19020 19016 18598 19064 19066
+ 112 9777
+ 977 113
= 19068 19069
spec 18655 64 18656
spec 19070 19006 19071
subst 19015 19017 18599 19067 19072
= 18587 113
= 18586 1
+ 1 1477
+ 51 19076
* 19077 18650
+ 5 14854
+ 51 19079
* 19080 19009
= 19081 1
+ 18589 18769
+ 64 19083
+ 18650 19084
+ 18611 18771
+ 977 19086
+ 19009 19087
= 19088 1
+ 18593 5678
+ 18590 19090
+ 18589 19091
+ 64 19092
+ 5 19093
+ 18615 1055
+ 18612 19095
+ 18611 19096
+ 977 19097
+ 17 19098
= 19099 1
+ 5 19092
+ 64 19101
+ 17 19097
+ 977 19103
= 19104 9777
= 19103 1
+ 5 19091
+ 18589 19107
+ 17 19096
+ 18611 19109
= 19110 18633
= 19109 1
+ 5 19090
+ 18590 19113
+ 17 19095
+ 18612 19115
= 19116 18640
+ 17 18647
+ 18615 25
= 19118 19119
spec 18222 18593 18223
spec 19120 5678 19121
refl 19114
law 19123
subst 19117 19113 19004 19122 19124
+ 17 18640
+ 18612 25
= 19126 19127
spec 18222 18590 18223
spec 19128 19090 19129
subst 19112 19114 19005 19125 19130
refl 19108
law 19132
subst 19111 19107 19005 19131 19133
+ 17 18633
+ 18611 25
= 19135 19136
spec 18222 18589 18223
spec 19137 19091 19138
subst 19106 19108 19006 19134 19139
refl 19102
law 19141
subst 19105 19101 19006 19140 19142
+ 17 9777
+ 977 25
= 19144 19145
spec 18222 64 18223
spec 19146 19092 19147
subst 19100 19102 19007 19143 19148
+ 5678 19084
+ 5 19150
+ 1055 19087
+ 17 19152
= 19153 25
= 19152 1
+ 5678 19083
+ 64 19156
+ 1055 19086
+ 977 19158
= 19159 9777
= 19158 1
+ 5678 18769
+ 18589 19162
+ 1055 18771
+ 18611 19164
= 19165 18633
= 19164 1
+ 5678 18593
+ 18590 19168
+ 1055 18615
+ 18612 19170
= 19171 18640
spec 18664 18593 18665
refl 19169
law 19174
subst 19172 19168 19090 19173 19175
+ 1055 18640
+ 18612 5760
= 19177 19178
+ 5869 1
+ 5 19180
= 5872 19181
all 19182
spec 34 5678 2150
spec 19183 18590 19184
spec 19179 18593 19185
subst 19167 19169 19091 19176 19186
refl 19163
law 19188
subst 19166 19162 19091 19187 19189
+ 1055 18633
+ 18611 5760
= 19191 19192
spec 19183 18589 19184
spec 19193 18769 19194
subst 19161 19163 19092 19190 19195
refl 19157
law 19197
subst 19160 19156 19092 19196 19198
+ 1055 9777
+ 977 5760
= 19200 19201
spec 19183 64 19184
spec 19202 19083 19203
subst 19155 19157 19093 19199 19204
refl 19151
law 19206
subst 19154 19150 19093 19205 19207
+ 19009 1
+ 17 5760
= 19209 19210
spec 17901 5678 17902
spec 19211 19084 19212
subst 19089 19151 19094 19208 19213
subst 19089 19094 19007 19149 19214
* 51 18650
* 19076 18650
+ 19216 19217
* 51 19009
* 19079 19009
+ 19219 19220
= 19221 1
+ 18650 19217
+ 19009 19220
= 19224 19209
= 19220 1
+ 18589 18593
+ 18963 19227
+ 18611 18615
+ 18965 19229
= 19230 1
+ 18590 19227
+ 64 19232
+ 18612 19229
+ 977 19234
= 19235 9777
+ 18612 18633
+ 18611 18640
= 19237 19238
+ 18705 1
+ 5 19240
= 18708 19241
all 19242
spec 34 18590 2150
spec 19243 18589 19244
spec 19239 18593 19245
refl 19233
law 19247
subst 19236 19232 19083 19246 19248
spec 18968 19227 18969
subst 19231 19233 19084 19249 19250
* 1477 18650
+ 18973 19252
* 5 19009
* 14854 19009
+ 19254 19255
= 19256 1
+ 18963 19252
+ 18965 19255
= 19259 18966
= 19255 1
* 1477 5
* 1477 5678
+ 19262 19263
* 14854 17
* 14854 1055
+ 19265 19266
= 19267 1
+ 18589 19263
+ 18611 19266
= 19270 18633
= 19266 1
* 112 5678
* 1 19273
* 127 1055
* 5 19275
= 19276 59
= 19275 1
* 348 112
* 2078 127
= 19280 3655
refl 19279
law 19282
subst 19281 348 5678 6164 19283
= 1 19280
spec 6171 112 6177
subst 19285 19279 19273 19286 19283
subst 19278 19279 18824 19284 19287
subst 19278 18824 18592 18829 19288
refl 19274
law 19290
subst 19277 19273 18592 19289 19291
* 14854 1
* 5 2482
= 19293 19294
spec 85 112 9828
spec 19295 5678 19296
subst 19272 19274 18593 19292 19297
refl 19269
law 19299
subst 19271 19263 18593 19298 19300
+ 1 19266
= 19267 19302
= 19265 1
* 1 148
* 5 146
= 19306 59
spec 6162 5 6163
refl 19305
law 19309
subst 19307 148 1533 19308 19310
spec 19295 5 19296
subst 19304 19305 18589 19311 19312
refl 19264
law 19314
subst 19303 19262 18589 19313 19315
subst 19268 19269 19227 19301 19316
* 14854 25
+ 19265 19293
= 19318 19319
* 17 364
* 19321 8
* 19321 5
* 19321 1
+ 19323 19324
= 19322 19325
all 19326
spec 74 1477 2150
spec 19327 5 19328
spec 19320 5678 19329
subst 19261 19264 19227 19317 19330
refl 19258
law 19332
subst 19260 19252 19227 19331 19333
+ 1 19255
= 19256 19335
refl 19253
law 19337
subst 19336 18973 18963 18978 19338
subst 19257 19258 19228 19334 19339
* 19079 1
+ 59 19293
= 19341 19342
spec 79 1477 18062
spec 19343 18650 19344
subst 19226 19253 19228 19340 19345
subst 19226 19228 19084 19251 19346
refl 19223
law 19348
subst 19225 19217 19084 19347 19349
+ 1 19220
= 19221 19351
= 19219 1
+ 719 7240
+ 2381 7243
= 19355 1
+ 5 7240
+ 17 7243
= 19358 25
refl 19357
law 19360
subst 19359 7240 5678 7289 19361
+ 1 7243
= 19355 19363
refl 19354
law 19365
subst 19364 719 5 2387 19366
subst 19356 19357 18650 19362 19367
* 51 25
+ 2381 55
= 19369 19370
spec 4254 5 4255
spec 19371 5678 19372
subst 19353 19354 18650 19368 19373
refl 19218
law 19375
subst 19352 19216 18650 19374 19376
subst 19222 19223 19085 19350 19377
* 19080 1
+ 55 19341
= 19379 19380
spec 2404 19076 2405
spec 19381 18650 19382
subst 19082 19218 19085 19378 19383
subst 19082 19085 19007 19215 19384
* 19077 445
* 19080 2079
= 19387 19379
refl 19386
law 19389
subst 19388 445 18650 18985 19390
* 1 2079
= 18586 19392
= 666 1
+ 19076 51
+ 19079 51
= 19396 1
+ 51 1477
+ 1 19398
+ 5 216
= 19400 4212
spec 34 1 2150
spec 33 51 19402
spec 19401 1477 19403
+ 1477 51
+ 1 19405
+ 14854 51
+ 5 19407
= 19408 8
+ 14854 1
+ 1 14854
= 19410 19411
spec 15 1477 2150
spec 19412 51 19413
refl 19406
law 19415
subst 19409 19405 19398 19414 19416
+ 19079 1
+ 5 19410
= 19418 19419
spec 22 1477 17943
spec 19420 51 19421
subst 19397 19406 19399 19417 19422
subst 19397 19399 19077 19404 19423
s 19076
= 1 19396
+ 19076 0
s 19427
+ 19079 0
s 19429
= 19430 193
add0 19076
law 19432
refl 19428
law 19434
subst 19431 19427 19076 19433 19435
addS 19076 0
law 19437
subst 19397 19428 19425 19436 19438
refl 19395
law 19440
subst 19426 19395 19425 19439 19441
= 666 193
= 568 1
* 18744 1
* 18124 5
= 19446 1
+ 55 238
+ 719 2088
= 19449 1
+ 1 238
+ 5 2088
= 19452 8
spec 6162 1 6163
refl 19451
law 19455
subst 19453 238 1477 19454 19456
+ 1 2088
= 19449 19458
refl 19448
law 19460
subst 19459 55 1 9901 19461
subst 19450 19451 19076 19457 19462
* 18124 1
+ 55 2482
= 19464 19465
spec 2404 112 2405
spec 19466 1 19467
subst 19447 19448 19076 19463 19468
= 568 64
refl 288
law 19471
subst 19470 283 18744 18956 19472
subst 19444 19445 19076 19469 19473
refl 444
law 19475
subst 19443 288 19076 19474 19476
subst 19394 19425 19395 19442 19477
subst 19394 19395 19077 19424 19478
refl 446
law 19480
subst 19393 444 19077 19479 19481
subst 19075 19386 19078 19391 19482
subst 19075 19078 19007 19385 19483
refl 447
law 19485
subst 19074 446 19007 19484 19486
subst 18588 19008 18599 19073 19487
subst 18588 18599 451 19003 19488
gen 19489
gen 19490
gen 19491
gen 19492
mp 456 18585 19493
intro 19494
imp 423 17374
all 19496
imp 19497 89
all 19498
imp 19499 89
imp 204 19500
all 19501
spec 19501 1 2150
spec 92 1 2150
mp 92 19503 19504
intro 19505
imp 287 17374
all 19507
imp 19508 89
all 19509
imp 19510 89
imp 379 19511
imp 19501 19512
all 19513
= 7 0
imp 19515 89
all 19516
imp 19517 89
imp 19518 434
all 19519
imp 19520 89
all 19521
imp 19522 89
imp 97 19523
ind 19501
s 2968
* 19526 1
* 303 0
s 19528
= 19527 19529
imp 19530 89
all 19531
imp 19532 89
imp 19518 19533
all 19534
spec 19521 0 2150
spec 181 1 2150
imp 97 186
imp 737 19538
= 665 17
imp 19540 89
all 19541
imp 19542 89
imp 108 3122
imp 19543 19544
all 19545
spec 125 193 2150
spec 19546 0 19547
spec 19539 1 19548
mp 19518 19549 2150
mp 97 19550 3200
mp 180 19537 19551
intro 19552
dne 19553
intro 19554
gen 19555
mp 19535 19536 19556
intro 19557
intro 19558
mp 19524 19525 19559
spec 16613 5 16614
mp 102 19561 16616
mp 379 19562 2150
mp 204 2150 19563
* 16108 17
s 19565
= 17384 19566
imp 19567 89
all 19568
imp 19569 89
imp 3482 19570
all 19571
imp 19572 89
all 19573
imp 19574 89
* 384 5
= 19576 17582
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
all 19581
= 113 112
imp 19583 89
all 19584
imp 19585 89
* 514 5
= 19587 17593
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 1980 19594
imp 17529 19595
imp 16106 19596
imp 2501 19597
imp 2958 16156
imp 229 19599
all 19600
* 685 5
s 17618
= 19602 19603
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 379 19610
imp 16237 19611
imp 19601 19612
imp 16152 19613
all 19614
= 216 519
imp 19616 89
all 19617
imp 19618 89
= 59 690
imp 19620 89
all 19621
imp 19622 89
imp 363 19623
imp 229 19624
all 19625
* 774 5
* 15368 1
s 19628
= 19627 19629
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
imp 379 19636
imp 375 19637
imp 19626 19638
imp 19619 19639
all 19640
all 19641
spec 400 112 2150
spec 19642 17 19643
spec 19615 17 19644
spec 19598 5 19645
mp 359 19646 2150
mp 371 19647 2150
spec 92 17 2150
mp 19586 19648 19649
mp 796 19650 2150
* 17721 17
s 19652
= 17749 19653
imp 19654 89
all 19655
imp 19656 89
imp 3497 19657
all 19658
imp 19659 89
all 19660
imp 19661 89
= 7 829
imp 19663 89
all 19664
imp 19665 89
* 16366 1
* 16397 17
s 19668
= 19667 19669
imp 19670 89
all 19671
imp 19672 89
imp 19666 19673
all 19674
imp 19675 89
all 19676
imp 19677 89
* 127 19653
+ 19679 17
* 17721 19680
s 19681
= 17749 19682
imp 19683 89
all 19684
imp 19685 89
imp 3497 19686
all 19687
* 17 17582
+ 19689 1
spec 19676 19690 2150
* 774 1
= 19692 5
imp 19693 89
all 19694
imp 19695 89
s 17823
* 17433 19697
* 112 19697
+ 19699 5
* 16108 19700
s 19701
= 1 19682
* 17721 1
s 19704
* 127 19705
+ 19706 1
* 17721 19707
s 19708
* 17723 19705
= 19709 19710
* 16397 1
s 19712
* 5 19713
+ 19714 1
* 16397 19715
s 19716
* 16397 5
s 19718
* 19719 19713
= 19717 19720
all 19721
spec 411 16108 2150
spec 19722 112 19723
spec 19711 5 19724
refl 19702
law 19726
subst 19703 19702 19698 19725 19727
imp 2308 89
* 17723 19653
= 17749 19730
imp 19731 89
all 19732
imp 19733 89
* 16397 364
s 19735
= 19692 19736
imp 19737 89
all 19738
imp 19739 89
* 19736 5
= 19692 19741
imp 19742 89
all 19743
imp 19744 89
imp 19740 19745
= 17673 17
imp 19747 89
all 19748
imp 19749 89
= 17673 69
imp 19751 89
all 19752
imp 19753 89
imp 19750 19754
all 19755
* 193 512
s 19757
spec 249 19758 2150
spec 19756 17433 19759
spec 19746 19697 19760
= 19667 19736
imp 19762 89
all 19763
imp 19764 89
imp 2507 19765
spec 19766 1 2150
spec 209 127 17323
spec 251 127 3181
mp 3497 19769 2150
mp 15572 19768 19770
mp 19729 19771 2150
mp 2087 19767 19772
mp 17753 19761 19773
mp 19734 2150 19774
intro 19775
* 16397 112
s 19777
* 19736 19778
= 19667 19779
imp 19780 89
all 19781
imp 19782 89
subst 2047 1 127 2150 2250
* 829 690
s 19785
* 19786 1
= 19787 5
imp 19788 89
all 19789
imp 19790 89
* 19697 17433
= 1 19730
* 17723 1
* 1 17723
= 19794 19795
spec 66 17433 2150
spec 19796 19697 19797
refl 19698
law 19799
subst 19793 19698 19792 19798 19800
* 15338 1
= 19802 19653
imp 19803 89
all 19804
imp 19805 89
= 19787 19778
imp 19807 89
all 19808
imp 19809 89
* 19778 5
= 19787 19811
imp 19812 89
all 19813
imp 19814 89
imp 19810 19815
* 1047 779
s 19817
* 19818 1
= 19819 17
imp 19820 89
all 19821
imp 19822 89
= 19819 69
imp 19824 89
all 19825
imp 19826 89
imp 19823 19827
all 19828
spec 249 15309 2150
spec 19829 19697 19830
spec 19816 17433 19831
* 15309 17
= 19833 19697
spec 19804 17 2150
mp 19834 19835 2150
intro 19836
mp 19806 19832 19837
subst 19791 19792 19698 19801 19838
subst 19783 127 1 19784 19839
mp 19734 2150 19840
intro 19841
mp 19729 19776 19842
intro 19843
dne 19844
subst 19696 19698 19702 19728 19845
intro 19846
gen 19847
mp 19688 19691 19848
intro 19849
mp 19678 2150 19850
intro 19851
gen 19852
mp 19579 2150 19853
intro 19854
dne 19855
mp 19662 2150 19856
intro 19857
gen 19858
mp 19582 19651 19859
intro 19860
dne 19861
mp 19575 2150 19862
intro 19863
gen 19864
mp 19499 19564 19865
intro 19866
dne 19867
intro 19868
intro 19869
gen 19870
mp 19514 19560 19871
mp 19502 19506 19872
intro 19873
intro 19874
gen 19875
gen 19876
mp 443 19495 19877
intro 19878
s 148
* 17 19880
+ 19881 5
* 112 19882
s 19883
= 19884 1
* 17 17
* 5 19886
* 1 19887
+ 1414 977
+ 19888 19889
+ 51 19890
s 348
* 19892 19880
= 1 19893
= 19893 1
+ 51 977
+ 51 1414
* 19896 19897
+ 51 5678
+ 51 1533
* 19899 19900
= 19901 1
+ 19888 977
+ 19897 19903
* 5 18592
+ 19905 5678
+ 19900 19906
= 19907 1
+ 1414 19903
+ 51 19909
+ 1533 19906
+ 51 19911
= 19912 216
+ 19905 1
+ 1533 19914
+ 1533 1
+ 19905 19916
= 19915 19917
+ 3648 8
+ 5 3999
= 19919 19920
all 19921
spec 34 1414 2150
spec 19922 19888 19923
spec 19918 977 19924
refl 19910
law 19926
subst 19913 19909 19890 19925 19927
+ 19900 1
+ 51 19916
= 19929 19930
spec 4214 1414 4215
spec 19931 19903 19932
subst 19908 19910 19891 19928 19933
* 51 19897
* 977 19897
+ 19935 19936
* 51 19900
* 5678 19900
+ 19938 19939
= 19940 1
+ 19897 19936
+ 19900 19939
= 19943 19929
= 19939 1
+ 977 19888
+ 5678 1
+ 1 5678
= 19947 19948
spec 15 977 2150
spec 19949 19888 19950
* 977 1414
+ 18887 19952
* 5678 51
* 5678 1533
+ 19954 19955
= 19956 1
+ 977 19952
+ 5678 19955
= 19959 19947
= 19955 1
* 1 19886
* 5 19962
* 5 18591
* 17 19964
= 19965 1
* 64 19886
spec 9827 19886 9829
* 59 19886
* 69 18591
* 1 18591
= 19970 19971
refl 19969
law 19973
subst 19972 59 64 9837 19974
= 1 19970
spec 84 19886 9842
subst 19976 19969 19963 19977 19974
subst 19966 19969 19967 19975 19978
subst 19966 19967 19888 19968 19979
* 17 1414
* 5 19981
* 112 1533
* 17 19983
= 19984 70
= 19983 1
* 1414 17
* 1533 1
* 5 238
= 19988 19989
spec 85 17 9828
spec 19990 17 19991
* 70 17
* 148 112
= 19994 1477
= 238 1477
spec 66 17 2150
spec 19996 1 19997
refl 19993
law 19999
subst 19995 70 1414 19998 20000
= 1 19994
spec 6154 1 6155
spec 4038 17 20003
subst 20002 19993 19981 20004 20000
subst 19986 19993 19987 20001 20005
subst 19986 19987 19962 19992 20006
refl 19982
law 20008
subst 19985 19981 19962 20007 20009
* 17 238
= 18910 20011
spec 4039 17 4040
spec 20012 1414 20013
subst 19961 19982 19963 20010 20014
subst 19961 19963 19888 19980 20015
refl 19958
law 20017
subst 19960 19952 19888 20016 20018
+ 1 19955
= 19956 20020
spec 53 977 2150
refl 19953
law 20023
subst 20021 18887 977 20022 20024
subst 19957 19958 19946 20019 20025
* 5678 216
+ 19954 18910
= 20027 20028
* 1055 8
* 1055 5
+ 20031 6148
= 20030 20032
all 20033
spec 74 977 2150
spec 20034 51 20035
spec 20029 1414 20036
subst 19945 19953 19946 20026 20037
subst 19945 19946 19903 19951 20038
refl 19942
law 20040
subst 19944 19936 19903 20039 20041
+ 1 19939
= 19940 20043
= 19938 1
* 51 1414
+ 4228 20046
+ 4228 4318
= 20048 1
+ 51 20046
+ 51 4318
= 20051 216
spec 56 1414 2150
refl 20050
law 20054
subst 20052 20046 1414 20053 20055
+ 1 4318
= 20048 20057
refl 20047
law 20059
subst 20058 4228 51 4243 20060
subst 20049 20050 19897 20056 20061
spec 4250 1414 4256
subst 20045 20047 19897 20062 20063
refl 19937
law 20065
subst 20044 19935 19897 20064 20066
subst 19941 19942 19904 20042 20067
* 19899 1
+ 55 18910
= 20069 20070
spec 2404 977 2405
spec 20071 19897 20072
subst 19902 19937 19904 20068 20073
subst 19902 19904 19891 19934 20074
* 19896 402
* 19899 19880
= 20077 20069
= 19880 1
+ 1414 51
+ 1 1533
= 19916 20081
spec 15 1414 2150
spec 20082 51 20083
s 1414
+ 1533 51
= 1 20086
= 20086 1
+ 1414 0
s 20089
+ 1533 0
s 20091
= 20092 193
add0 1414
law 20094
refl 20090
law 20096
subst 20093 20089 1414 20095 20097
addS 1414 0
law 20099
subst 20088 20090 20085 20098 20100
refl 20080
law 20102
subst 20087 20080 20085 20101 20103
= 19880 193
refl 402
law 20106
subst 20105 70 1414 19998 20107
subst 20079 20085 20080 20104 20108
subst 20079 20080 19897 20084 20109
refl 20076
law 20111
subst 20078 402 19897 20110 20112
* 1 19880
= 19893 20114
= 19892 1
+ 977 51
spec 19949 51 19950
+ 5678 51
= 1 20119
= 20119 1
+ 977 0
s 20122
+ 5678 0
s 20124
= 20125 193
add0 977
law 20127
refl 20123
law 20129
subst 20126 20122 977 20128 20130
addS 977 0
law 20132
subst 20121 20123 978 20131 20133
refl 20117
law 20135
subst 20120 20117 978 20134 20136
= 19892 193
spec 19996 5 19997
refl 407
law 20140
subst 20138 69 977 20139 20141
subst 20116 978 20117 20137 20142
subst 20116 20117 19896 20118 20143
refl 408
law 20145
subst 20115 407 19896 20144 20146
subst 19895 20076 19898 20113 20147
subst 19895 19898 19891 20075 20148
subst 19894 408 19891 20149 20146
+ 19890 51
+ 1533 5678
+ 19905 20152
+ 20153 51
= 20154 1
+ 51 19889
+ 19888 20156
+ 19905 216
+ 51 19914
= 20158 20159
* 17 18614
+ 20161 8
+ 20161 1
+ 5 20163
= 20162 20164
all 20165
spec 34 19888 2150
spec 20166 51 20167
spec 20160 19889 20168
+ 19889 51
+ 19888 20170
+ 20152 51
+ 19905 20172
= 20173 19914
= 20172 1
+ 1414 19896
+ 1533 216
= 20177 19930
spec 19922 51 19923
spec 20178 977 20179
+ 1414 20117
+ 1533 20119
= 20182 19916
refl 20181
law 20184
subst 20183 20117 19896 20118 20185
+ 20152 1
+ 1533 19947
= 20187 20188
+ 3648 5
+ 20190 1
= 20191 19919
all 20192
spec 23 1414 2150
spec 20193 977 20194
spec 20189 51 20195
subst 20175 20181 20176 20186 20196
subst 20175 20176 20156 20180 20197
refl 20171
law 20199
subst 20174 20170 20156 20198 20200
+ 20153 1
+ 19905 20187
= 20202 20203
+ 20161 5
+ 20205 1
= 20206 20162
all 20207
spec 23 19888 2150
spec 20208 19889 20209
spec 20204 51 20210
subst 20155 20171 20157 20201 20211
subst 20155 20157 19891 20169 20212
s 19890
= 1 20154
+ 19890 0
s 20216
+ 20153 0
s 20218
= 20219 193
add0 19890
law 20221
refl 20217
law 20223
subst 20220 20216 19890 20222 20224
addS 19890 0
law 20226
subst 20155 20217 20214 20225 20227
refl 20151
law 20229
subst 20215 20151 20214 20228 20230
= 19884 193
= 19883 1
* 1 977
+ 20234 5
+ 1 20235
* 17 20236
* 5 5678
+ 20238 17
+ 5 20239
* 112 20240
= 20241 1
* 17 20235
+ 70 20243
* 112 20239
+ 148 20245
= 20246 1
+ 1414 20243
+ 1533 20245
= 20249 19916
= 20245 1
* 17 20234
+ 20252 69
* 112 20238
+ 20254 348
= 20255 1
+ 19888 69
+ 19905 348
= 20258 19914
refl 20257
law 20260
subst 20259 69 977 20139 20261
+ 1 348
= 20255 20263
= 20254 1
* 17 977
* 1 20266
* 5 19273
= 20268 59
= 19273 1
* 977 17
spec 20012 17 20013
* 69 17
= 19279 1477
refl 20273
law 20275
subst 20274 69 977 20139 20276
= 1 19279
* 348 1
* 112 70
= 20279 20280
spec 6154 5 6155
spec 20281 17 20282
subst 20278 20273 20266 20283 20276
subst 20270 20273 20271 20277 20284
subst 20270 20271 19887 20272 20285
refl 20267
law 20287
subst 20269 20266 19887 20286 20288
* 1414 977
spec 19990 977 19991
* 70 977
* 148 5678
= 20293 18590
refl 20292
law 20295
subst 20294 70 1414 19998 20296
= 1 20293
spec 4038 977 20003
subst 20298 20292 20252 20299 20296
subst 20265 20292 20290 20297 20300
subst 20265 20290 20267 20291 20301
subst 20265 20267 19888 20289 20302
refl 20253
law 20304
subst 20264 20252 19888 20303 20305
subst 20256 20257 19903 20262 20306
+ 20238 1
* 112 20308
+ 20254 238
= 20309 20310
spec 18802 20234 18803
spec 20311 5 20312
subst 20251 20253 19903 20307 20313
refl 20248
law 20315
subst 20250 20243 19903 20314 20316
+ 1 20245
= 20246 20318
refl 20244
law 20320
subst 20319 70 1414 19998 20321
subst 20247 20248 19909 20317 20322
spec 18802 1 18803
spec 9858 20235 20324
subst 20242 20244 19909 20323 20325
subst 20242 19909 19890 19925 20326
= 19883 238
= 19882 1
+ 20235 1
+ 20239 5
= 20331 1
+ 20234 13
+ 20238 8
+ 5 20308
= 20334 20335
* 17 1055
+ 20337 8
+ 20337 1
+ 5 20339
= 20338 20340
all 20341
spec 34 20234 2150
spec 20342 1 20343
spec 20336 5 20344
+ 20234 8
+ 20238 18
= 20347 20308
refl 20346
law 20349
subst 20348 8 13 18180 20350
+ 20239 1
+ 20238 25
= 20352 20353
+ 20337 5
+ 20355 1
= 20356 20338
all 20357
spec 23 20234 2150
spec 20358 5 20359
spec 20354 1 20360
subst 20332 20346 20333 20351 20361
subst 20332 20333 20236 20345 20362
= 19882 13
= 19881 1
* 5 19897
* 17 19900
= 20367 1
+ 5 20234
spec 17349 20234 17350
* 5 1414
+ 9946 20371
* 17 1533
+ 9948 20373
= 20374 1
+ 5 20371
+ 17 20373
= 20377 25
= 20373 1
* 64 17
spec 9827 17 9829
* 59 17
* 69 112
= 20383 1477
refl 20382
law 20385
subst 20384 59 64 9837 20386
= 1 20383
spec 84 17 9842
subst 20388 20382 20371 20389 20386
subst 20379 20382 20380 20387 20390
subst 20379 20380 20234 20381 20391
refl 20376
law 20393
subst 20378 20371 20234 20392 20394
+ 1 20373
= 20374 20396
refl 20372
law 20398
subst 20397 9946 5 9954 20399
subst 20375 20376 20369 20395 20400
spec 9966 1414 9967
subst 20368 20372 20369 20401 20402
subst 20368 20369 20235 20370 20403
= 19881 70
refl 403
law 20406
subst 20405 402 19897 20110 20407
subst 20365 20366 20235 20404 20408
refl 404
law 20410
subst 20364 403 20235 20409 20411
subst 20329 20330 20236 20363 20412
refl 405
law 20414
subst 20328 404 20236 20413 20415
subst 20233 20237 19890 20327 20416
refl 406
law 20418
subst 20232 405 19890 20417 20419
subst 19885 20214 20151 20231 20420
subst 19885 20151 19891 20213 20421
subst 19885 19891 408 20150 20422
gen 20423
gen 20424
gen 20425
mp 412 19879 20426
intro 20427
* 12920 5
* 15309 1
s 20430
= 20429 20431
imp 20432 89
all 20433
imp 20434 89
imp 20435 89
all 20436
imp 20437 89
= 58 364
imp 20439 89
all 20440
spec 16105 193 2150
spec 220 1 2150
mp 220 20442 20443
= 113 127
imp 20445 89
all 20446
imp 20447 89
imp 635 186
imp 2653 20449
spec 19546 17 19547
spec 20450 112 20451
+ 193 5
= 20453 17
spec 421 5 2150
+ 6 17
= 20456 1
+ 51 13
+ 168 5
= 1 20459
= 20459 1
+ 51 17
+ 20462 5
= 20463 1
+ 51 18
= 20465 216
refl 4212
law 20467
subst 20466 8 13 18180 20468
+ 20462 1
+ 51 25
= 20470 20471
spec 4214 5 4215
spec 20472 1 20473
subst 20464 4212 20458 20469 20474
= 20459 13
= 168 1
+ 5 51
spec 17349 51 17350
+ 17 51
= 1 20480
= 20480 1
+ 5 0
s 20483
+ 17 0
s 20485
= 20486 193
add0 5
law 20488
refl 20484
law 20490
subst 20487 20483 5 20489 20491
addS 5 0
law 20493
subst 20482 20484 6 20492 20494
refl 20478
law 20496
subst 20481 20478 6 20495 20497
subst 20477 20478 2400 20479 20498
refl 7
law 20500
subst 20476 6 2400 20499 20501
subst 20461 4211 20458 20475 20502
subst 20460 7 20458 20503 20501
+ 216 5
spec 4214 1 4215
spec 4213 5 20506
= 20456 42
= 6 1
spec 15 1 2150
spec 14 51 20510
= 1 20478
= 20478 1
s 2434
= 20484 193
add0 1
law 20516
refl 20514
law 20518
subst 20515 2434 1 20517 20519
addS 1 0
law 20521
subst 20513 20514 193 20520 20522
refl 13697
law 20524
subst 20512 13697 193 20523 20525
subst 20509 13697 216 20511 20526
refl 20453
law 20528
subst 20508 193 216 20527 20529
subst 20457 20505 20458 20507 20530
subst 20457 20458 7 20504 20531
subst 20457 7 17 2150 20532
mp 20454 20455 20533
intro 20534
mp 423 20452 20535
mp 20448 20536 2150
mp 1980 20444 20537
* 12939 5
s 19802
= 20539 20540
imp 20541 89
all 20542
imp 20543 89
imp 20544 89
all 20545
imp 20546 89
* 12920 1
* 12919 12919
* 12919 20549
s 20550
= 20548 20551
imp 20552 89
all 20553
= 216 12919
imp 20555 89
all 20556
imp 20557 89
spec 346 380 2150
= 216 568
imp 20560 89
all 20561
imp 20562 89
imp 229 20563
imp 2896 20564
spec 236 168 2150
spec 20565 364 20566
mp 2892 20567 17560
mp 16152 20568 2150
mp 20558 20559 20569
* 563 690
s 20571
* 20572 5
s 19787
= 20573 20574
imp 20575 89
all 20576
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
* 561 17
* 561 12938
* 20582 20583
+ 20584 5
* 12939 20585
= 20586 20540
imp 20587 89
all 20588
imp 20589 89
* 283 12919
* 2992 20591
+ 20592 1
spec 20579 20593 2150
* 12920 20593
* 15309 20592
s 20596
= 20595 20597
spec 20588 20592 2150
= 20586 1
* 12920 20592
+ 20601 20548
* 12939 20584
+ 20603 20539
= 20604 1
+ 20601 20551
* 12938 12938
* 12938 20607
s 20608
+ 20603 20609
= 20610 1
* 513 20592
s 20612
+ 20601 20613
* 13308 20584
s 20615
+ 20603 20616
= 20617 1
+ 12920 513
* 20619 20592
s 20620
+ 12939 13308
* 20622 20584
s 20623
* 1 20584
s 20625
= 20624 20626
= 1 15338
= 15338 1
+ 283 168
* 20630 512
s 20631
+ 561 283
* 20633 519
s 20634
= 20635 1
+ 12919 513
s 20637
= 1 20622
+ 12939 1
+ 12938 1
s 20641
= 20640 20642
spec 11 12919 2150
spec 20643 513 20644
refl 20619
law 20646
subst 20639 20619 20638 20645 20647
= 20635 193
* 20633 1
+ 571 288
= 20650 20651
+ 563 5
* 20653 1
+ 10560 59
= 20654 20655
all 20656
spec 80 283 2150
spec 20657 168 20658
spec 20652 512 20659
refl 20632
law 20661
subst 20649 20631 20637 20660 20662
subst 20636 20638 20619 20648 20663
s 9833
= 15338 20665
+ 283 17
s 20667
= 1 20633
addS 283 17
law 20670
refl 20630
law 20672
subst 20669 20630 20668 20671 20673
= 563 193
+ 561 112
= 1 20676
refl 20667
law 20678
subst 20677 20667 127 2150 20679
refl 561
law 20681
subst 20675 127 20667 20680 20682
subst 18145 20668 20630 20674 20683
refl 15309
law 20685
subst 20666 561 20630 20684 20686
subst 20629 20632 20619 20664 20687
subst 20628 15309 20619 20688 20686
refl 20621
law 20690
subst 20627 20619 15309 20689 20691
+ 20601 20612
s 20693
+ 20603 20615
s 20695
= 20696 193
= 1 20623
* 20622 1
* 12939 1
* 13308 1
+ 20700 20701
= 20699 20702
+ 20572 5
* 20704 1
* 20572 1
+ 20706 59
= 20705 20707
all 20708
spec 80 12920 2150
spec 20709 513 20710
spec 20703 20592 20711
refl 20620
law 20713
subst 20698 20620 20693 20712 20714
refl 20694
law 20716
subst 20697 20693 20620 20715 20717
addS 20601 20612
law 20719
subst 20618 20694 20621 20718 20720
subst 20618 20621 20597 20692 20721
+ 20603 193
= 20610 20723
= 1 20615
= 20615 1
* 168 2992
* 512 20591
* 20727 20728
* 519 20583
* 1 20730
= 20731 20608
* 283 20582
= 1 20733
= 20733 1
* 283 738
* 561 15014
= 20737 571
refl 20736
law 20739
subst 20738 738 512 2150 20740
+ 20238 1533
+ 977 20742
+ 5 20743
= 1 20737
= 20737 1
+ 5 977
* 18744 20747
* 18124 18594
= 20749 1
+ 20747 20742
+ 18594 1
+ 17 19947
= 20752 20753
spec 17901 977 17902
spec 20754 20742 20755
* 51 20747
* 112 20747
+ 20757 20758
* 51 18594
* 127 18594
+ 20760 20761
= 20762 1
+ 20747 20758
+ 18594 20761
= 20765 20752
= 20761 1
+ 1533 20238
+ 1 3648
= 3999 20769
spec 15 1533 2150
spec 20770 20238 20771
* 112 977
+ 148 20773
* 127 5678
+ 146 20775
= 20776 1
+ 1533 20773
+ 3648 20775
= 20779 3999
= 20775 1
* 5 348
* 17 2078
= 20783 70
refl 20782
law 20785
subst 20784 348 5678 6164 20786
* 1533 17
* 3648 1
* 17 2482
= 20789 20790
spec 4039 112 4040
spec 20791 17 20792
* 148 17
* 146 112
= 20795 1477
refl 20794
law 20797
subst 20796 148 1533 19308 20798
= 1 20795
* 146 1
* 127 70
= 20801 20802
spec 6175 5 6176
spec 20803 17 20804
subst 20800 20794 20773 20805 20798
subst 20781 20794 20788 20799 20806
subst 20781 20788 20782 20793 20807
subst 20781 20782 20238 20787 20808
refl 20778
law 20810
subst 20780 20773 20238 20809 20811
+ 1 20775
= 20776 20813
refl 20774
law 20815
subst 20814 148 1533 19308 20816
subst 20777 20778 20768 20812 20817
* 127 25
+ 146 2482
= 20819 20820
spec 6393 5 6394
spec 20821 977 20822
subst 20767 20774 20768 20818 20823
subst 20767 20768 20742 20772 20824
refl 20764
law 20826
subst 20766 20758 20742 20825 20827
+ 1 20761
= 20762 20829
= 20760 1
+ 719 9985
+ 2381 7240
= 20833 1
+ 5 9985
+ 17 7240
= 20836 25
spec 56 977 2150
refl 20835
law 20839
subst 20837 9985 977 20838 20840
+ 1 7240
= 20833 20842
refl 20832
law 20844
subst 20843 719 5 2387 20845
subst 20834 20835 20747 20841 20846
spec 19371 977 19372
subst 20831 20832 20747 20847 20848
refl 20759
law 20850
subst 20830 20757 20747 20849 20851
subst 20763 20764 20751 20828 20852
spec 19466 20747 19467
subst 20750 20759 20751 20853 20854
subst 20750 20751 20744 20756 20855
* 18744 738
* 18124 15014
= 20858 19464
= 15014 1
* 20462 5
* 18744 17
= 20862 1
+ 719 69
+ 2381 348
= 20865 1
+ 5 69
+ 17 348
= 20868 25
refl 20867
law 20870
subst 20869 69 977 20139 20871
= 20865 20263
refl 20864
law 20874
subst 20873 719 5 2387 20875
subst 20866 20867 20747 20872 20876
= 19445 19448
spec 2404 17 2405
spec 20878 5 20879
subst 20863 20864 20747 20877 20880
= 15014 1414
= 283 1
spec 15817 51 15818
= 1 18938
= 18938 1
= 18943 193
add0 17
law 20888
refl 20486
law 20890
subst 20887 20485 17 20889 20891
addS 17 0
law 20893
subst 20886 20486 168 20892 20894
refl 20480
law 20896
subst 20885 20480 168 20895 20897
subst 20883 20480 20462 20884 20898
refl 738
law 20900
subst 20882 168 20462 20899 20901
subst 20860 20861 20747 20881 20902
refl 20857
law 20904
subst 20859 738 20747 20903 20905
* 1 15014
= 20737 20907
subst 20908 283 18744 18956 20740
subst 20746 20857 20748 20906 20909
subst 20746 20748 20744 20856 20910
subst 20745 20736 20744 20911 20740
+ 5 1533
* 20462 20913
+ 17 3648
* 18744 20915
= 20916 1
+ 977 20238
+ 20913 20918
+ 5678 20337
+ 20915 20920
= 20921 1
+ 1533 20918
+ 5 20923
+ 3648 20920
+ 17 20925
= 20926 25
= 20925 1
+ 977 20768
+ 3648 20337
+ 5678 20930
= 20931 19947
refl 20929
law 20933
subst 20932 20768 20742 20772 20934
+ 3648 19947
+ 5678 3999
= 20936 20937
+ 939 8
+ 939 1
+ 5 20940
= 20939 20941
all 20942
spec 34 1533 2150
spec 20943 977 20944
spec 20938 20238 20945
subst 20928 20929 20743 20935 20946
refl 20924
law 20948
subst 20927 20923 20743 20947 20949
+ 20915 1
+ 17 3999
= 20951 20952
spec 17901 1533 17902
spec 20953 20918 20954
subst 20922 20924 20744 20950 20955
* 51 20913
* 17 20913
+ 20957 20958
* 51 20915
* 112 20915
+ 20960 20961
= 20962 1
+ 20913 20958
+ 20915 20961
= 20965 20951
= 20961 1
+ 69 20373
* 112 3648
+ 348 20969
= 20970 1
+ 977 20373
+ 5678 20969
= 20973 19947
= 20969 1
* 977 112
spec 20012 112 20013
* 348 127
= 20978 3655
refl 20383
law 20980
subst 20979 69 977 20139 20981
= 1 20978
spec 20281 112 20282
subst 20983 20383 20373 20984 20981
subst 20975 20383 20976 20982 20985
subst 20975 20976 20238 20977 20986
refl 20972
law 20988
subst 20974 20373 20238 20987 20989
+ 1 20969
= 20970 20991
refl 20968
law 20993
subst 20992 69 977 20139 20994
subst 20971 20972 20918 20990 20995
* 112 25
+ 348 238
= 20997 20998
spec 18802 5 18803
spec 20999 1533 21000
subst 20967 20968 20918 20996 21001
refl 20964
law 21003
subst 20966 20958 20918 21002 21004
+ 1 20961
= 20962 21006
= 20960 1
+ 719 4318
+ 2381 4321
= 21010 1
+ 5 4318
+ 17 4321
= 21013 25
refl 21012
law 21015
subst 21014 4318 1533 4384 21016
+ 1 4321
= 21010 21018
refl 21009
law 21020
subst 21019 719 5 2387 21021
subst 21011 21012 20913 21017 21022
spec 19371 1533 19372
subst 21008 21009 20913 21023 21024
refl 20959
law 21026
subst 21007 20957 20913 21025 21027
subst 20963 20964 20919 21005 21028
spec 20878 20913 20879
subst 20917 20959 20919 21029 21030
subst 20917 20919 20744 20956 21031
* 20462 2992
* 18744 20582
= 21034 19445
= 20582 1
* 18744 5
* 18124 17
= 21038 1
+ 719 148
+ 2381 146
= 21041 1
+ 5 148
+ 17 146
= 21044 25
refl 21043
law 21046
subst 21045 148 1533 19308 21047
+ 1 146
= 21041 21049
refl 21040
law 21051
subst 21050 719 5 2387 21052
subst 21042 21043 20913 21048 21053
spec 19466 5 19467
subst 21039 21040 20913 21054 21055
= 20582 1414
refl 2992
law 21058
subst 21057 283 18744 18956 21059
subst 21036 21037 20913 21056 21060
refl 21033
law 21062
subst 21035 2992 20913 21061 21063
* 1 20582
= 20733 21065
refl 20727
law 21067
subst 21066 168 20462 20899 21068
subst 20735 21033 20914 21064 21069
subst 20735 20914 20744 21032 21070
subst 20735 20744 20736 20912 21071
subst 20735 20736 12919 20741 21072
subst 20734 20727 12919 21073 21068
* 12938 1
= 21075 20608
= 1 20730
= 20730 1
* 512 283
* 21079 12919
* 519 561
* 21081 12938
* 1 12938
= 21082 21083
spec 9893 283 9894
refl 21080
law 21086
subst 21084 21079 12919 21085 21087
= 1 21082
* 21081 1
* 519 571
= 21090 21091
spec 10034 283 10035
spec 21092 12919 21093
subst 21089 21080 20728 21094 21087
subst 21078 21080 20549 21088 21095
refl 20728
law 21097
subst 21077 20728 20549 21096 21098
refl 20550
law 21100
subst 21076 20549 20728 21099 21101
subst 20732 12919 20727 21074 21102
* 20582 1
* 13308 21104
* 20733 4142
= 21105 21106
* 15293 59
* 568 6190
= 21108 21109
all 21110
* 10573 59
* 1020 70
= 21112 21113
all 21114
all 21115
spec 354 168 2150
spec 21116 512 21117
spec 21111 2992 21118
spec 21107 20591 21119
subst 20726 20729 20550 21103 21120
refl 20612
law 21122
subst 20725 20612 20550 21121 21123
refl 20606
law 21125
subst 20724 20550 20612 21124 21126
subst 20611 20614 20597 20722 21127
+ 20603 1
= 20604 21129
refl 20602
law 21131
subst 21130 20548 20551 2150 21132
subst 20605 20606 20597 21128 21133
+ 20584 1
* 12939 21135
+ 20603 20700
= 21136 21137
* 20572 8
+ 20573 20706
= 21139 21140
all 21141
spec 74 12920 2150
spec 21142 20592 21143
spec 21138 1 21144
subst 20600 20602 20597 21134 21145
mp 20598 20599 21146
intro 21147
mp 20590 20594 21148
intro 21149
mp 20581 2150 21150
intro 21151
gen 21152
mp 20554 20570 21153
intro 21154
dne 21155
mp 20547 2150 21156
intro 21157
gen 21158
mp 20441 20538 21159
intro 21160
dne 21161
mp 20438 2150 21162
intro 21163
gen 21164
mp 378 2150 21165
intro 21166
dne 21167
intro 21168
intro 21169
intro 21170
intro 21171
gen 21172
gen 21173
gen 21174
gen 21175
mp 401 20428 21176
intro 21177
* 2078 69
= 21179 1
* 112 83
* 112 69
* 127 21182
= 21183 1
* 112 9826
* 146 148
= 1 21186
spec 20803 70 20804
refl 350
law 21189
subst 21187 350 21185 21188 21190
= 21183 2482
= 21182 1
* 17 148
= 1 21194
= 21194 1
= 21194 70
refl 9826
law 21198
subst 21197 70 1414 19998 21199
subst 21196 20371 20234 20392 21200
subst 21195 9826 20234 21201 21199
* 17 64
= 20773 1
= 20782 59
refl 10100
law 21206
subst 21205 69 977 20139 21207
* 1414 5
spec 19990 5 19991
* 70 5
= 20794 1414
refl 21211
law 21213
subst 21212 70 1414 19998 21214
= 1 20794
spec 4038 5 20003
subst 21216 21211 21203 21217 21214
subst 21204 21211 21209 21215 21218
subst 21204 21209 10100 21210 21219
subst 21204 10100 20234 21208 21220
= 21182 238
refl 83
law 21223
subst 21222 59 64 9837 21224
subst 21193 21203 20234 21221 21225
subst 21193 20234 9826 21202 21226
refl 21181
law 21228
subst 21192 83 9826 21227 21229
subst 21184 21185 350 21191 21230
spec 6171 59 6177
subst 21180 21181 350 21231 21232
gen 21233
gen 21234
gen 21235
gen 21236
mp 355 21178 21237
intro 21238
* 17 19886
s 21240
= 1566 21241
imp 21242 89
all 21243
imp 21244 89
s 59
* 6 21246
= 21247 341
spec 21243 21246 2150
s 64
* 193 21250
* 1 1
* 1 21252
s 21253
= 21251 21254
* 6 5
s 21256
* 13452 21257
= 21258 1
+ 21252 21253
+ 21252 21260
+ 21252 21261
+ 1 21262
+ 1 21263
+ 1 21264
+ 51 21265
+ 51 21266
* 193 193
* 193 21268
s 21269
* 6 6
* 6 21271
s 21272
= 1 21273
= 21273 1
+ 21266 51
+ 339 340
+ 339 21277
+ 339 21278
+ 5 21279
+ 5 21280
+ 5 21281
+ 51 21282
+ 21283 51
= 21284 1
+ 21265 51
+ 51 21286
+ 21282 51
+ 51 21288
= 21289 216
= 21288 1
+ 51 21264
+ 1 21292
spec 19401 21264 19403
+ 21264 51
+ 1 21295
+ 21281 51
+ 5 21297
= 21298 8
= 21297 1
+ 51 21263
+ 1 21301
spec 19401 21263 19403
+ 21263 51
+ 1 21304
+ 21280 51
+ 5 21306
= 21307 8
= 21306 1
+ 51 21262
+ 1 21310
spec 19401 21262 19403
+ 21262 51
+ 1 21313
+ 21279 51
+ 5 21315
= 21316 8
= 21315 1
+ 51 21261
+ 21252 21319
+ 339 216
+ 339 1
+ 51 21322
= 21321 21323
+ 19886 8
+ 19886 1
+ 5 21326
= 21325 21327
all 21328
spec 34 21252 2150
spec 21329 51 21330
spec 21324 21261 21331
+ 21261 51
+ 21252 21333
+ 21278 51
+ 339 21335
= 21336 21322
= 21335 1
+ 51 21260
+ 21252 21339
spec 21324 21260 21331
+ 21260 51
+ 21252 21342
+ 21277 51
+ 339 21344
= 21345 21322
= 21344 1
+ 51 21253
+ 21252 21348
spec 21324 21253 21331
+ 21253 51
+ 21252 21351
+ 340 51
+ 339 21353
= 21354 21322
+ 340 1
+ 1 340
= 21356 21357
spec 15 21253 2150
spec 21358 51 21359
refl 21352
law 21361
subst 21355 21351 21348 21360 21362
+ 21277 1
+ 339 21356
= 21364 21365
+ 19886 5
+ 21367 1
= 21368 21325
all 21369
spec 23 21252 2150
spec 21370 21253 21371
spec 21366 51 21372
subst 21347 21352 21349 21363 21373
subst 21347 21349 21339 21350 21374
refl 21343
law 21376
subst 21346 21342 21339 21375 21377
+ 21278 1
+ 339 21364
= 21379 21380
spec 21370 21260 21371
spec 21381 51 21382
subst 21338 21343 21340 21378 21383
subst 21338 21340 21319 21341 21384
refl 21334
law 21386
subst 21337 21333 21319 21385 21387
+ 21279 1
+ 339 21379
= 21389 21390
spec 21370 21261 21371
spec 21391 51 21392
subst 21318 21334 21320 21388 21393
subst 21318 21320 21310 21332 21394
refl 21314
law 21396
subst 21317 21313 21310 21395 21397
+ 21280 1
+ 5 21389
= 21399 21400
spec 22 21262 17943
spec 21401 51 21402
subst 21309 21314 21311 21398 21403
subst 21309 21311 21301 21312 21404
refl 21305
law 21406
subst 21308 21304 21301 21405 21407
+ 21281 1
+ 5 21399
= 21409 21410
spec 22 21263 17943
spec 21411 51 21412
subst 21300 21305 21302 21408 21413
subst 21300 21302 21292 21303 21414
refl 21296
law 21416
subst 21299 21295 21292 21415 21417
+ 21282 1
+ 5 21409
= 21419 21420
spec 22 21264 17943
spec 21421 51 21422
subst 21291 21296 21293 21418 21423
subst 21291 21293 21266 21294 21424
refl 21287
law 21426
subst 21290 21286 21266 21425 21427
+ 21283 1
+ 51 21419
= 21429 21430
spec 4214 21265 4215
spec 21431 51 21432
subst 21285 21287 21267 21428 21433
s 21266
= 1 21284
+ 21266 0
s 21437
+ 21283 0
s 21439
= 21440 193
add0 21266
law 21442
refl 21438
law 21444
subst 21441 21437 21266 21443 21445
addS 21266 0
law 21447
subst 21285 21438 21435 21446 21448
refl 21276
law 21450
subst 21436 21276 21435 21449 21451
= 21273 193
= 21272 1
+ 1 21252
+ 1 21455
+ 51 21456
* 216 21457
+ 5 339
+ 5 21459
+ 51 21460
* 2400 21461
= 21462 1
+ 1 21261
+ 21457 21464
+ 5 21278
+ 21461 21466
= 21467 1
+ 21456 21464
+ 51 21469
+ 21460 21466
+ 51 21471
= 21472 216
= 21471 1
+ 21455 21464
+ 1 21475
+ 21459 21466
+ 5 21477
= 21478 8
= 21477 1
+ 21252 21464
+ 1 21481
+ 339 21466
+ 5 21483
= 21484 8
+ 339 8
+ 5 21322
= 21486 21487
spec 21329 1 21330
spec 21488 21261 21489
refl 21482
law 21491
subst 21485 21481 21263 21490 21492
+ 21459 1
= 21494 21487
spec 22 21252 17943
spec 21495 21464 21496
subst 21480 21482 21264 21493 21497
refl 21476
law 21499
subst 21479 21475 21264 21498 21500
+ 21460 1
+ 5 21494
= 21502 21503
spec 22 21455 17943
spec 21504 21464 21505
subst 21474 21476 21265 21501 21506
refl 21470
law 21508
subst 21473 21469 21265 21507 21509
+ 21461 1
+ 51 21502
= 21511 21512
spec 4214 21456 4215
spec 21513 21464 21514
subst 21468 21470 21266 21510 21515
* 51 21457
* 1 21457
+ 21517 21518
* 51 21461
* 5 21461
+ 21520 21521
= 21522 1
+ 21457 21518
+ 21461 21521
= 21525 21511
= 21521 1
* 1 21456
+ 52 21528
* 5 21460
+ 9946 21530
= 21531 1
+ 1 21528
+ 5 21530
= 21534 8
= 21530 1
* 1 21455
+ 21252 21537
* 5 21459
+ 339 21539
= 21540 21322
* 5 8
+ 339 59
= 21542 21543
spec 73 1 18036
spec 21544 21252 21545
refl 21538
law 21547
subst 21541 21537 21260 21546 21548
spec 21544 21455 21545
subst 21536 21538 21261 21549 21550
refl 21533
law 21552
subst 21535 21528 21261 21551 21553
+ 1 21530
= 21531 21555
refl 21529
law 21557
subst 21556 52 1 18044 21558
subst 21532 21533 21464 21554 21559
spec 18051 21456 18052
subst 21527 21529 21464 21560 21561
refl 21524
law 21563
subst 21526 21518 21464 21562 21564
+ 1 21521
= 21522 21566
= 21520 1
* 51 21456
+ 4228 21569
* 51 21460
+ 4228 21571
= 21572 1
+ 51 21569
+ 51 21571
= 21575 216
= 21571 1
* 51 21455
+ 55 21578
* 51 21459
+ 719 21580
= 21581 1
+ 1 21578
+ 5 21580
= 21584 8
= 21580 1
* 51 21252
+ 55 21587
* 51 339
+ 719 21589
= 21590 1
+ 1 21587
+ 5 21589
= 21593 8
spec 56 21252 2150
refl 21592
law 21596
subst 21594 21587 21252 21595 21597
+ 1 21589
= 21590 21599
refl 21588
law 21601
subst 21600 55 1 9901 21602
subst 21591 21592 21455 21598 21603
spec 4254 1 4255
spec 4253 21252 21605
subst 21586 21588 21455 21604 21606
refl 21583
law 21608
subst 21585 21578 21455 21607 21609
+ 1 21580
= 21581 21611
refl 21579
law 21613
subst 21612 55 1 9901 21614
subst 21582 21583 21456 21610 21615
spec 4253 21455 21605
subst 21577 21579 21456 21616 21617
refl 21574
law 21619
subst 21576 21569 21456 21618 21620
+ 1 21571
= 21572 21622
refl 21570
law 21624
subst 21623 4228 51 4243 21625
subst 21573 21574 21457 21621 21626
spec 4250 21456 4256
subst 21568 21570 21457 21627 21628
refl 21519
law 21630
subst 21567 21517 21457 21629 21631
subst 21523 21524 21465 21565 21632
spec 2404 1 2405
spec 2403 21457 21634
subst 21463 21519 21465 21633 21635
subst 21463 21465 21266 21516 21636
* 216 21268
* 2400 21271
= 21639 2401
= 21271 1
* 216 216
* 2400 2400
= 21643 1
+ 216 21455
spec 4213 21455 20506
* 1 216
+ 4248 21647
* 51 2400
* 5 2400
+ 21649 21650
= 21651 1
+ 216 21647
+ 2400 21650
= 21654 4211
= 21650 1
+ 52 21252
+ 9946 339
+ 1 339
= 21658 21659
refl 21657
law 21661
subst 21660 52 1 18044 21662
spec 18051 1 18052
subst 21656 21657 21455 21663 21664
refl 21653
law 21666
subst 21655 21647 21455 21665 21667
+ 1 21650
= 21651 21669
= 21649 1
+ 4228 719
= 21672 1
+ 51 55
+ 51 719
= 21675 216
refl 21674
law 21677
subst 21676 55 1 9901 21678
+ 1 719
= 21672 21680
refl 4249
law 21682
subst 21681 4228 51 4243 21683
subst 21673 21674 216 21679 21684
spec 4250 1 4256
subst 21671 4249 216 21685 21686
refl 21648
law 21688
subst 21670 4248 216 21687 21689
subst 21652 21653 21645 21668 21690
spec 2403 216 21634
subst 21644 21648 21645 21691 21692
subst 21644 21645 21457 21646 21693
* 216 193
* 2400 6
= 21696 2401
refl 21695
law 21698
subst 21697 193 216 20527 21699
* 1 6
= 21271 21701
refl 21268
law 21703
subst 21702 193 216 20527 21704
subst 21641 21695 21642 21700 21705
subst 21641 21642 21457 21694 21706
refl 21638
law 21708
subst 21640 21268 21457 21707 21709
* 1 21271
= 21272 21711
refl 21269
law 21713
subst 21712 193 216 20527 21714
subst 21454 21638 21458 21710 21715
subst 21454 21458 21266 21637 21716
refl 21270
law 21718
subst 21453 21269 21266 21717 21719
subst 21275 21435 21276 21452 21720
subst 21275 21276 21267 21434 21721
subst 21274 21270 21267 21722 21719
+ 51 216
+ 51 21455
* 21724 21725
+ 51 2400
+ 51 21459
* 21727 21728
= 21729 1
+ 1 21464
+ 51 21731
+ 21725 21732
+ 5 21466
+ 51 21734
+ 21728 21735
= 21736 1
+ 21455 21732
+ 51 21738
+ 21459 21735
+ 51 21740
= 21741 216
= 21740 1
+ 21252 21732
+ 1 21744
+ 339 21735
+ 5 21746
= 21747 8
= 21746 1
+ 21252 21731
+ 51 21750
+ 339 21734
+ 51 21752
= 21753 216
= 21752 1
spec 21488 21464 21489
subst 21755 21482 21264 21493 21756
refl 21751
law 21758
subst 21754 21750 21264 21757 21759
spec 21324 21731 21331
subst 21749 21751 21292 21760 21761
refl 21745
law 21763
subst 21748 21744 21292 21762 21764
spec 21495 21732 21496
subst 21743 21745 21293 21765 21766
subst 21743 21293 21266 21294 21767
refl 21739
law 21769
subst 21742 21738 21266 21768 21770
+ 21728 1
+ 51 21494
= 21772 21773
spec 4214 21455 4215
spec 21774 21732 21775
subst 21737 21739 21267 21771 21776
* 51 21725
* 216 21725
+ 21778 21779
* 51 21728
* 2400 21728
+ 21781 21782
= 21783 1
+ 21725 21779
+ 21728 21782
= 21786 21772
= 21782 1
+ 1 21260
+ 21725 21789
+ 5 21277
+ 21728 21791
= 21792 1
+ 21455 21789
+ 51 21794
+ 21459 21791
+ 51 21796
= 21797 216
= 21796 1
+ 21252 21789
+ 1 21800
+ 339 21791
+ 5 21802
= 21803 8
spec 21488 21260 21489
refl 21801
law 21806
subst 21804 21800 21464 21805 21807
spec 21495 21789 21496
subst 21799 21801 21731 21808 21809
refl 21795
law 21811
subst 21798 21794 21731 21810 21812
spec 21774 21789 21775
subst 21793 21795 21732 21813 21814
* 1 21725
+ 21778 21816
* 5 21728
+ 21781 21818
= 21819 1
+ 21725 21816
+ 21728 21818
= 21822 21772
= 21818 1
+ 52 21537
+ 9946 21539
= 21826 1
+ 1 21537
+ 5 21539
= 21829 8
refl 21828
law 21831
subst 21830 21537 21260 21546 21832
+ 1 21539
= 21826 21834
refl 21825
law 21836
subst 21835 52 1 18044 21837
subst 21827 21828 21789 21833 21838
spec 18051 21455 18052
subst 21824 21825 21789 21839 21840
refl 21821
law 21842
subst 21823 21816 21789 21841 21843
+ 1 21818
= 21819 21845
= 21781 1
+ 4228 21578
+ 4228 21580
= 21849 1
+ 51 21578
+ 51 21580
= 21852 216
refl 21851
law 21854
subst 21853 21578 21455 21607 21855
= 21849 21611
refl 21848
law 21858
subst 21857 4228 51 4243 21859
subst 21850 21851 21725 21856 21860
spec 4250 21455 4256
subst 21847 21848 21725 21861 21862
refl 21817
law 21864
subst 21846 21778 21725 21863 21865
subst 21820 21821 21790 21844 21866
spec 2403 21725 21634
subst 21788 21817 21790 21867 21868
subst 21788 21790 21732 21815 21869
refl 21785
law 21871
subst 21787 21779 21732 21870 21872
+ 1 21782
= 21783 21874
refl 21780
law 21876
subst 21875 21778 21725 21863 21877
subst 21784 21785 21733 21873 21878
* 21727 1
+ 55 2401
= 21880 21881
spec 2404 216 2405
spec 21882 21725 21883
subst 21730 21780 21733 21879 21884
subst 21730 21733 21267 21777 21885
* 193 1
s 21887
* 21724 21888
* 21727 21257
= 21890 21880
= 21257 1
+ 21455 51
+ 21459 51
= 21894 1
+ 51 21252
+ 1 21896
spec 19401 21252 19403
+ 21252 51
+ 1 21899
+ 339 51
+ 5 21901
= 21902 8
= 21322 21659
spec 15 21252 2150
spec 21904 51 21905
refl 21900
law 21907
subst 21903 21899 21896 21906 21908
spec 21495 51 21496
subst 21895 21900 21897 21909 21910
subst 21895 21897 21725 21898 21911
s 21455
= 1 21894
+ 21455 0
s 21915
+ 21459 0
s 21917
= 21918 193
add0 21455
law 21920
refl 21916
law 21922
subst 21919 21915 21455 21921 21923
addS 21455 0
law 21925
subst 21895 21916 21913 21924 21926
refl 21893
law 21928
subst 21914 21893 21913 21927 21929
= 21257 193
= 21256 1
* 216 1
* 2400 5
= 21934 1
+ 55 21252
+ 719 339
= 21937 21659
refl 21936
law 21939
subst 21938 55 1 9901 21940
spec 2403 1 21634
subst 21935 21936 21455 21941 21942
= 21256 64
refl 21887
law 21945
subst 21944 193 216 20527 21946
subst 21932 21933 21455 21943 21947
refl 21888
law 21949
subst 21931 21887 21455 21948 21950
subst 21892 21913 21893 21930 21951
subst 21892 21893 21725 21912 21952
refl 21889
law 21954
subst 21891 21888 21725 21953 21955
* 1 21257
= 21258 21957
s 193
= 13452 1
+ 216 51
+ 2400 51
= 21962 1
+ 51 13697
+ 51 20478
= 21965 216
refl 21964
law 21967
subst 21966 13697 216 20511 21968
spec 4213 51 20506
subst 21963 21964 21724 21969 21970
s 216
= 1 21962
+ 216 0
s 21974
+ 2400 0
s 21976
= 21977 193
add0 216
law 21979
refl 21975
law 21981
subst 21978 21974 216 21980 21982
addS 216 0
law 21984
subst 21963 21975 21972 21983 21985
refl 21961
law 21987
subst 21973 21961 21972 21986 21988
= 13452 193
refl 21959
law 21991
subst 21990 193 216 20527 21992
subst 21960 21972 21961 21989 21993
subst 21960 21961 21724 21971 21994
* 21959 21888
refl 21996
law 21997
subst 21958 21959 21724 21995 21998
subst 21259 21889 21726 21956 21999
subst 21259 21726 21267 21886 22000
subst 21259 21267 21270 21723 22001
subst 21255 193 5 3462 22002
mp 21248 21249 22003
intro 22004
mp 21245 2150 22005
intro 22006
gen 22007
mp 196 3449 22008
intro 22009
dne 22010
intro 22011
gen 22012
mp 347 21239 22013
intro 22014
spec 198 1 2150
mp 192 22016 3285
intro 22017
gen 22018
mp 338 22015 22019
intro 22020
imp 316 89
all 22022
= 16634 17
imp 22024 89
all 22025
imp 22026 89
imp 22027 89
imp 616 22028
imp 22029 89
imp 22030 89
all 22031
imp 22032 89
* 193 5
spec 300 22034 2150
spec 22033 17 22035
imp 624 89
all 22037
imp 22038 89
spec 22037 1 2150
imp 16641 624
* 381 1
+ 22042 5
= 22043 512
imp 22044 89
all 22045
imp 22046 89
imp 22047 89
imp 12633 22048
imp 22049 89
imp 22050 12642
all 22051
= 309 519
imp 22053 89
all 22054
imp 22055 89
imp 22056 89
imp 307 22057
imp 22058 89
= 519 318
imp 22060 89
all 22061
imp 22062 89
imp 22063 89
imp 307 22064
imp 22065 89
imp 22059 22066
all 22067
all 22068
spec 329 112 2150
spec 22069 17 22070
spec 22052 5 22071
spec 22041 1 22072
mp 316 22073 2150
mp 325 22040 22074
intro 22075
mp 22039 2150 22076
intro 22077
gen 22078
mp 22023 22036 22079
intro 22080
dne 22081
gen 22082
gen 22083
gen 22084
mp 336 22021 22085
intro 22086
mp 315 2150 16768
intro 22088
dne 22089
mp 307 2150 22090
mp 313 2150 2150
intro 22092
intro 22093
mp 315 2150 22094
intro 22095
dne 22096
spec 464 1 2150
= 1 16781
subst 22099 309 127 2150 16789
subst 2959 309 318 16790 22100
mp 319 22098 22101
intro 22102
mp 466 2150 22103
intro 22104
gen 22105
mp 312 22097 22106
intro 22107
dne 22108
mp 322 22091 22109
intro 22110
intro 22111
gen 22112
gen 22113
gen 22114
gen 22115
mp 330 22087 22116
intro 22117
= 289 168
imp 22119 89
all 22120
imp 22121 89
imp 22122 89
imp 287 22123
imp 22124 89
imp 22125 89
all 22126
imp 22127 89
imp 299 22128
all 22129
= 3467 0
imp 22131 89
all 22132
imp 22133 89
imp 22134 89
imp 3466 22135
imp 22136 89
imp 22137 89
all 22138
imp 22139 89
ind 299
+ 58 0
= 22142 0
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
imp 220 22147
imp 22148 89
spec 22138 0 2150
mp 220 2150 20443
* 193 0
+ 22152 0
= 22153 0
spec 22144 0 2150
* 6 0
+ 22156 0
= 22157 1
mul0 193
law 22159
add0 22152
law 22161
subst 22158 22152 0 22160 22162
mp 22154 22155 22163
intro 22164
mp 22146 22151 22165
intro 22166
mp 22149 22150 22167
intro 22168
mp 22140 22141 22169
+ 571 5
= 22171 283
imp 22172 89
all 22173
imp 22174 89
imp 22175 89
imp 3482 22176
imp 22177 89
imp 22178 89
all 22179
imp 22180 89
mp 293 2150 2150
intro 22182
intro 22183
mp 295 2150 22184
intro 22185
dne 22186
+ 10560 5
= 22188 561
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
imp 3497 22193
imp 22194 89
imp 22195 89
all 22196
imp 22197 89
= 6 283
imp 22199 89
= 14343 561
imp 22201 89
all 22202
imp 22203 89
+ 571 168
= 22205 283
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
imp 22204 22210
imp 22211 89
spec 22196 6 2150
imp 20477 89
= 12845 5
imp 22215 89
all 22216
imp 22217 89
imp 22214 22218
imp 3122 22219
spec 210 6 2150
spec 22220 283 22221
mp 16007 22222 2150
mp 22200 22223 2150
mp 22204 2150 22224
+ 288 6
= 22226 168
spec 22207 1 2150
+ 568 168
= 22229 1
s 289
s 16811
= 22232 193
refl 22231
law 22234
subst 22233 289 17 2150 22235
addS 288 5
law 22237
subst 22230 22231 168 22236 22238
mp 22227 22228 22239
intro 22240
mp 22209 22225 22241
intro 22242
mp 22212 22213 22243
intro 22244
mp 22198 2150 22245
intro 22246
+ 571 0
= 22248 283
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
imp 2896 22253
imp 22254 89
spec 22196 0 2150
spec 220 112 2150
mp 2896 2150 22257
* 283 193
+ 22259 0
= 22260 168
spec 22250 193 2150
+ 17230 0
= 22263 1
+ 288 283
= 17075 1
+ 64 1
+ 64 168
= 22267 22268
= 1 561
= 1 168
refl 6
law 22272
subst 22271 6 283 2150 22273
refl 283
law 22275
subst 22270 283 6 22274 22276
+ 58 6
refl 22278
law 22279
subst 22269 6 283 22277 22280
subst 22266 22226 168 22239 22281
mulS 283 1
law 22283
add0 22259
law 22285
subst 22264 22259 22265 22284 22286
subst 22264 22265 168 22282 22287
mp 22261 22262 22288
intro 22289
mp 22252 22258 22290
intro 22291
mp 22255 22256 22292
intro 22293
mp 22198 2150 22294
intro 22295
mp 22200 22247 22296
intro 22297
dne 22298
mp 22198 2150 22299
intro 22300
gen 22301
mp 292 22187 22302
intro 22303
dne 22304
intro 22305
mp 295 2150 16967
intro 22307
dne 22308
mp 287 22306 22309
mp 22181 2150 22310
intro 22311
gen 22312
mp 298 2150 22313
intro 22314
dne 22315
intro 22316
gen 22317
mp 22130 22170 22318
gen 22319
mp 301 22118 22320
intro 22321
= 8 283
imp 22323 89
all 22324
imp 22325 89
imp 22326 268
imp 229 22327
all 22328
imp 22329 272
imp 22330 89
imp 22331 89
imp 229 22332
imp 22333 89
imp 22334 89
all 22335
imp 22336 89
imp 280 22337
all 22338
= 8 0
imp 22340 89
all 22341
imp 22342 89
imp 22343 268
imp 229 22344
all 22345
imp 22346 200
imp 22347 89
imp 22348 89
imp 229 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
ind 280
= 59 168
imp 22356 89
all 22357
imp 22358 89
imp 22343 22359
imp 229 22360
all 22361
imp 102 89
imp 22362 22363
imp 22364 89
imp 22365 89
imp 220 22366
imp 22367 89
spec 22352 193 2150
= 216 0
imp 22370 89
all 22371
imp 22372 89
spec 181 0 2150
spec 2905 1 2906
spec 2904 0 22375
mp 229 22376 2150
mp 22343 22377 2150
mp 22373 22374 22378
intro 22379
dne 22380
intro 22381
intro 22382
gen 22383
mp 22362 2150 22384
mp 102 22385 16616
intro 22386
mp 22365 22151 22387
intro 22388
mp 22368 22369 22389
intro 22390
mp 22354 22355 22391
= 8 561
imp 22393 89
all 22394
imp 22395 89
imp 22396 268
imp 229 22397
all 22398
imp 635 89
imp 22399 22400
imp 22401 89
imp 22402 89
imp 229 22403
imp 22404 89
imp 22405 89
all 22406
imp 22407 89
* 5 168
= 216 22409
imp 22410 89
all 22411
imp 22412 89
* 17 283
= 59 22414
imp 22415 89
all 22416
imp 22417 89
imp 22326 22418
imp 229 22419
all 22420
= 113 22409
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
imp 22421 22426
imp 22427 89
imp 22428 89
imp 22413 22429
imp 22430 89
spec 22406 21701 2150
spec 236 1 2150
spec 235 6 22433
mp 229 22434 2150
spec 220 5 2150
mp 3305 22435 22436
mp 22413 2150 22437
imp 22271 89
= 70 112
imp 22440 89
all 22441
imp 22442 89
= 70 148
imp 22444 89
all 22445
imp 22446 89
imp 22443 22447
spec 249 1 2150
spec 248 5 22449
spec 22448 168 22450
imp 363 416
imp 229 22452
spec 22453 1 2150
mp 229 22454 2150
spec 251 17 3181
spec 209 168 17323
mp 22326 22457 2150
mp 22439 22458 2150
mp 287 22456 22459
mp 264 22455 22460
mp 268 22451 22461
mp 22418 2150 22462
intro 22463
= 64 22409
spec 22416 5 2150
= 1414 22414
subst 2047 1 168 2150 2250
* 1 283
= 288 22469
spec 66 168 2150
spec 22470 5 22471
subst 22467 168 1 22468 22472
mp 22465 22466 22473
intro 22474
mp 22418 2150 22475
intro 22476
mp 22439 22464 22477
intro 22478
dne 22479
intro 22480
intro 22481
gen 22482
mp 22421 2150 22483
= 8 22409
imp 22485 89
all 22486
imp 22487 89
spec 15809 1 15810
spec 17480 21701 22489
mp 121 22490 2150
spec 259 1 2150
spec 258 6 22492
mp 3305 22493 22436
mp 22488 22491 22494
mp 22425 22484 22495
intro 22496
mp 22428 22438 22497
intro 22498
mp 22431 22432 22499
intro 22500
intro 22501
mp 121 2150 2150
intro 22503
intro 22504
mp 273 2150 22505
intro 22506
dne 22507
mp 121 22502 22508
intro 22509
mp 271 2150 2150
intro 22511
intro 22512
mp 273 2150 22513
intro 22514
dne 22515
mp 271 22510 22516
intro 22517
mp 274 2150 2150
intro 22519
intro 22520
mp 276 2150 22521
intro 22522
dne 22523
mp 274 22518 22524
intro 22525
mp 276 2150 15968
intro 22527
dne 22528
mp 229 22526 22529
intro 22530
mp 277 22531 2150
mp 22408 2150 22532
intro 22533
gen 22534
mp 279 2150 22535
intro 22536
dne 22537
intro 22538
gen 22539
mp 22339 22392 22540
gen 22541
mp 282 22322 22542
intro 22543
+ 9948 1
= 22545 69
imp 22546 89
all 22547
imp 22548 89
= 25 9948
imp 22550 89
all 22551
imp 22552 89
= 113 18789
imp 22554 89
all 22555
imp 22556 89
+ 18789 1
= 22558 5
imp 22559 89
all 22560
imp 22561 89
imp 22562 121
imp 22557 22563
spec 17481 9946 17482
spec 22564 59 22565
= 5 9946
spec 17330 9946 17331
= 1 9948
refl 9946
law 22570
subst 22569 9946 5 9954 22571
mp 22567 22568 22572
mp 22553 22566 22573
= 22558 148
imp 22575 89
all 22576
imp 22577 89
imp 229 22578
imp 19586 22579
= 147 2088
imp 22581 89
all 22582
imp 22583 89
imp 108 22584
imp 17529 22585
all 22586
= 2509 148
imp 22588 89
all 22589
imp 22590 89
imp 108 22591
imp 2949 22592
all 22593
all 22594
spec 157 5 2150
spec 22595 5 22596
spec 22587 51 22597
spec 22580 1 22598
mp 15999 22599 16001
mp 229 22600 2150
mp 22549 22574 22601
intro 22602
gen 22603
gen 22604
mp 260 22544 22605
intro 22606
+ 20480 1
= 22608 20478
imp 22609 89
all 22610
imp 22611 89
= 18673 18
imp 22613 89
all 22614
imp 22615 89
imp 22616 17478
all 22617
spec 166 5 2150
spec 22618 1 22619
spec 164 51 22620
= 169 20478
imp 22622 89
all 22623
imp 22624 89
= 22608 168
imp 22626 89
all 22627
imp 22628 89
+ 18938 1
= 22630 283
imp 22631 89
all 22632
imp 22633 89
= 22630 5
imp 22635 89
all 22636
imp 22637 89
imp 3122 22638
imp 22634 22639
+ 18146 1
= 22641 17
imp 22642 89
all 22643
imp 22644 89
= 22641 5
imp 22646 89
all 22647
imp 22648 89
imp 108 22649
imp 22645 22650
all 22651
spec 125 20478 2150
spec 22652 6 22653
spec 22640 13697 22654
= 20478 6
imp 20482 22638
spec 110 20478 2150
spec 22657 6 22658
subst 22271 6 2400 20499 22273
subst 20482 2400 6 22660 20479
mp 22656 22659 22661
mp 22629 22655 22662
= 7 20478
imp 22664 89
all 22665
imp 22666 89
imp 186 3122
imp 2967 22668
spec 8825 193 8826
spec 22669 13697 22670
mp 173 22671 2150
= 193 13697
imp 20509 186
spec 110 193 2150
spec 22674 13697 22675
subst 20512 13697 216 20511 20525
subst 20509 216 13697 22677 20527
mp 22673 22676 22678
mp 22667 22672 22679
mp 22625 22663 22680
mp 22612 22621 22681
intro 22682
gen 22683
gen 22684
mp 253 22607 22685
intro 22686
= 2482 348
imp 22688 89
all 22689
imp 22690 89
* 112 64
= 22692 69
spec 22689 64 2150
* 127 977
= 22695 1
* 238 5
* 2088 17
= 22698 1414
refl 22697
law 22700
subst 22699 238 17 2150 22701
= 1 22698
spec 6175 1 6176
spec 6153 5 22704
subst 22703 22697 22692 22705 22701
subst 22696 22697 69 22702 22706
mp 22693 22694 22707
intro 22708
mp 22691 2150 22709
intro 22710
gen 22711
mp 241 2150 22712
intro 22713
dne 22714
intro 22715
gen 22716
gen 22717
gen 22718
mp 250 22687 22719
intro 22720
+ 4228 1
= 22722 69
imp 22723 89
all 22724
imp 22725 89
= 216 4228
imp 22727 89
all 22728
imp 22729 89
= 22722 5
imp 22731 89
all 22732
imp 22733 89
imp 22734 229
imp 22730 22735
spec 2905 4228 2906
spec 22736 59 22737
= 51 4228
= 51 1
imp 22740 229
spec 110 51 2150
spec 22741 4228 22742
= 1 4228
refl 4228
law 22745
subst 22744 4228 51 4243 22746
mp 22739 22743 22747
mp 22730 22738 22748
= 22722 148
imp 22750 89
all 22751
imp 22752 89
imp 229 22753
imp 493 22754
= 17540 2088
imp 22756 89
all 22757
imp 22758 89
imp 108 22759
imp 359 22760
all 22761
spec 17555 5 17556
spec 22762 51 22763
spec 22755 1 22764
mp 225 22765 2150
mp 229 22766 2150
mp 22726 22749 22767
intro 22768
intro 22769
gen 22770
gen 22771
mp 237 22721 22772
intro 22773
gen 3311
mp 221 22774 22775
intro 22776
spec 8825 1 8826
spec 19545 5 22778
spec 13201 1 13202
mp 108 22780 2150
mp 187 22781 2150
mp 186 22779 22782
mp 204 22783 2150
mp 13720 13721 22784
intro 22785
dne 22786
intro 22787
intro 22788
gen 22789
gen 22790
mp 215 22777 22791
intro 22792
mp 192 22016 2150
= 562 112
imp 22795 89
all 22796
imp 22797 89
spec 22796 1 2150
+ 561 5
= 22800 1
= 1 133
refl 135
law 22803
subst 22802 135 17 2150 22804
subst 2008 17 135 22805 3322
= 22800 128
+ 51 15816
+ 112 193
+ 127 6
= 1 22810
= 22810 1
+ 112 216
+ 127 2400
= 22814 1
+ 51 113
+ 51 15636
= 22817 216
spec 18368 1 18369
refl 22816
law 22820
subst 22818 113 15816 22819 22821
+ 127 216
+ 51 128
= 22823 22824
spec 18380 51 18381
spec 22825 1 22826
subst 22815 22816 22808 22822 22827
= 22810 128
refl 22809
law 22830
subst 22829 193 216 20527 22831
subst 22812 22813 22808 22828 22832
subst 22811 22809 22808 22833 22831
+ 18744 1
+ 18124 5
= 22836 1
+ 18124 1
= 22838 22824
spec 4214 112 4215
spec 22839 1 22840
subst 22837 22816 22808 22822 22841
= 22800 13
refl 665
law 22844
subst 22843 283 18744 18956 22845
subst 22801 22835 22808 22842 22846
subst 22801 22808 22809 22834 22847
subst 22807 193 5 3462 22848
subst 22801 135 17 22806 22849
mp 19540 22799 22850
intro 22851
mp 22798 2150 22852
intro 22853
gen 22854
mp 196 22794 22855
intro 22856
dne 22857
mp 19543 2150 22858
intro 22859
= 112 113
= 1 18942
refl 20485
law 22863
subst 22862 20485 17 20889 22864
subst 22861 0 1 2370 22865
subst 2244 25 5 2150 22866
mp 37 2150 22867
intro 22868
dne 22869
mp 19543 2150 22870
intro 22871
mp 192 22860 22872
intro 22873
dne 22874
mp 19543 2150 22875
intro 22876
gen 22877
mp 107 2150 22878
intro 22879
dne 22880
intro 22881
intro 22882
gen 22883
gen 22884
mp 211 22793 22885
intro 22886
imp 186 89
= 8 168
imp 22889 89
all 22890
imp 22891 89
imp 22888 22892
all 22893
imp 206 22894
all 22895
imp 97 89
imp 22897 22343
all 22898
ind 206
mp 97 2150 3200
intro 22901
dne 22902
intro 22903
gen 22904
mp 22899 22900 22905
= 25 283
imp 22907 89
all 22908
imp 22909 89
spec 175 1 2150
spec 174 17 22911
imp 22400 363
spec 22913 1 2150
imp 635 2928
spec 175 17 2150
spec 22915 1 22916
mp 121 22917 2150
subst 2900 193 5 3462 22918
mp 19543 2150 22919
intro 22920
mp 272 22914 22921
mp 264 22912 22922
subst 22396 193 5 3462 22923
mp 22910 2150 22924
intro 22925
gen 22926
mp 196 22794 22927
intro 22928
dne 22929
mp 22892 2150 22930
intro 22931
spec 97 6 2150
subst 22326 0 1 2370 22933
mp 22892 2150 22934
intro 22935
mp 192 22932 22936
intro 22937
dne 22938
intro 22939
gen 22940
intro 22941
gen 22942
mp 22896 22906 22943
mp 207 22887 22944
intro 22945
= 193 0
imp 22947 89
= 6 193
imp 22949 89
all 22950
imp 22951 89
imp 22948 22952
imp 198 22953
all 22954
imp 3403 89
= 0 193
imp 22957 89
all 22958
imp 22959 89
imp 22956 22960
ind 198
mp 3403 2150 2591
intro 22963
dne 22964
intro 22965
mp 22961 22962 22966
= 193 193
spec 22950 1 2150
refl 193
law 22970
mp 22968 22969 22971
intro 22972
intro 22973
intro 22974
gen 22975
mp 22955 22967 22976
mp 199 22946 22977
intro 22978
mp 186 22779 2150
spec 110 1 2150
spec 109 5 22981
subst 2027 5 1 2150 3277
mp 2047 22982 22983
mp 204 22980 22984
mp 13720 13721 22985
intro 22986
intro 22987
gen 22988
gen 22989
mp 190 22979 22990
intro 22991
nz 1
law 22993
+ 5 193
= 22995 20483
+ 1 6
= 22997 2434
= 6 0
imp 22998 22999
+ 1 168
= 23001 13
= 168 5
imp 23002 23003
all 23004
spec 46 193 2150
spec 23005 0 23006
spec 23000 5 23007
+ 17 6
= 23009 1
= 1 20485
refl 20483
law 23012
subst 23011 20483 5 20489 23013
subst 20461 5 20483 23014 2150
+ 17 2400
= 23016 1
+ 17 216
= 23018 20471
spec 18222 51 18223
spec 23019 1 23020
subst 23017 4212 20458 20469 23021
= 23009 25
refl 22995
law 23024
subst 23023 193 216 20527 23025
subst 23010 19400 20458 23022 23026
subst 23010 20458 7 20504 23027
subst 23010 7 20483 23015 23028
mp 22996 23008 23029
mp 22947 22994 23030
mp 89 2150 23031
intro 23032
gen 23033
mp 179 2150 23034
intro 23035
dne 23036
intro 23037
gen 23038
mp 182 22992 23039
intro 23040
spec 2965 1 2150
+ 283 5
= 23043 193
= 1 135
refl 25
law 23046
subst 23045 25 5 2150 23047
subst 2027 5 25 23048 3277
= 23043 1
+ 51 42
s 25
s 135
= 1 23053
= 23053 1
+ 42 51
+ 5 112
+ 23057 51
= 23058 1
+ 1 20462
spec 19401 17 19403
+ 1 20480
+ 5 18938
= 23063 8
refl 23062
law 23065
subst 23064 20480 20462 20884 23066
+ 23057 1
= 23068 18220
spec 22 17 17943
spec 23069 51 23070
subst 23059 23062 23060 23067 23071
subst 23059 23060 23051 23061 23072
s 42
= 1 23058
+ 42 0
s 23076
+ 23057 0
s 23078
= 23079 193
add0 42
law 23081
refl 23077
law 23083
subst 23080 23076 42 23082 23084
addS 42 0
law 23086
subst 23059 23077 23074 23085 23087
refl 23056
law 23089
subst 23075 23056 23074 23088 23090
= 23053 193
spec 15817 1 15818
refl 23052
law 23094
subst 23092 25 42 23093 23095
subst 23055 23074 23056 23091 23096
subst 23055 23056 23051 23073 23097
subst 23054 23052 23051 23098 23095
+ 18744 5
= 23100 1
+ 51 135
= 23102 216
refl 20471
law 23104
subst 23103 25 42 23093 23105
= 22835 22816
spec 4214 17 4215
spec 23107 1 23108
subst 23101 20471 23051 23106 23109
= 23043 13
refl 169
law 23112
subst 23111 168 20462 20899 23113
subst 23050 20470 23051 23110 23114
subst 23050 23051 23052 23099 23115
subst 23044 25 5 23049 23116
mp 170 23042 23117
intro 23118
mp 2967 2150 23119
intro 23120
gen 23121
mp 107 2150 23122
intro 23123
dne 23124
intro 23125
gen 23126
gen 23127
mp 176 23041 23128
intro 23129
spec 130 1 2150
+ 113 5
= 23132 18
= 18673 113
= 15636 112
imp 23134 23135
= 15516 8
= 15515 5
imp 23137 23138
all 23139
spec 40 113 2150
spec 23140 17 23141
spec 23136 5 23142
+ 15636 17
= 23144 1
+ 1 23057
+ 133 5
= 1 23147
= 23147 1
+ 17 127
+ 23150 5
= 23151 1
+ 5 15816
spec 32 112 18238
+ 17 15636
= 23155 25
refl 18220
law 23157
subst 23156 113 15816 22819 23158
+ 23150 1
+ 17 128
= 23160 23161
spec 17901 112 17902
spec 23162 1 23163
subst 23152 18220 23153 23159 23164
subst 23152 23153 23146 23154 23165
= 23147 13
spec 18368 5 18369
refl 159
law 23169
subst 23167 135 23057 23168 23170
subst 23149 23068 23146 23166 23171
subst 23148 159 23146 23172 23170
+ 15816 5
+ 5 127
+ 23175 17
= 23176 1
+ 1 135
+ 5 133
= 23179 8
refl 23178
law 23181
subst 23180 135 23057 23168 23182
+ 23175 1
= 23184 18389
spec 22 112 17943
spec 23185 5 23186
subst 23177 23178 23146 23183 23187
= 23144 42
refl 23132
law 23190
subst 23189 113 15816 22819 23191
subst 23145 23174 23146 23188 23192
subst 23145 23146 159 23173 23193
subst 23145 159 18 2150 23194
mp 23133 23143 23195
mp 114 23131 23196
intro 23197
mp 132 2150 23198
intro 23199
gen 23200
mp 162 2150 23201
intro 23202
dne 23203
intro 23204
gen 23205
gen 23206
gen 23207
mp 167 23130 23208
intro 23209
+ 4020 1
= 23211 146
imp 23212 89
all 23213
imp 23214 89
+ 4022 1
= 23216 4020
imp 23217 89
all 23218
imp 23219 89
+ 1533 2482
+ 4020 23221
= 23222 146
spec 23218 23221 2150
+ 3648 64
+ 4022 23225
= 23226 1477
= 1 17795
refl 475
law 23229
subst 23228 475 127 2150 23230
subst 2336 127 475 23231 3090
* 17795 5
+ 3648 23233
+ 4022 23234
* 17795 1
= 23235 23236
= 1 15636
refl 113
law 23239
subst 23238 113 17 2150 23240
subst 2008 17 113 23241 3322
= 23235 1
+ 1533 939
+ 3151 23244
+ 64 23245
* 475 113
* 17795 15636
= 1 23248
= 23248 1
+ 5 364
* 23251 15816
+ 17 512
* 23253 23175
= 23254 1
+ 64 1533
+ 3151 939
+ 23256 23257
+ 977 3648
+ 1206 4014
+ 23259 23260
= 23261 1
+ 1533 23257
+ 64 23263
+ 3648 23260
+ 977 23265
= 23266 9777
+ 3648 17873
+ 1206 3999
= 23268 23269
spec 20943 3151 20944
spec 23270 939 23271
refl 23264
law 23273
subst 23267 23263 23245 23272 23274
+ 23259 1
+ 977 3999
= 23276 23277
spec 9801 1533 9802
spec 23278 23257 23279
subst 23262 23264 23246 23275 23280
* 5 15816
* 364 15816
+ 23282 23283
* 17 23175
* 512 23175
+ 23285 23286
= 23287 1
+ 23256 23283
+ 23259 23286
= 23290 23276
= 23286 1
+ 2522 4020
+ 2716 4022
= 23294 1
+ 3151 4020
+ 1206 4022
= 23297 17873
refl 23296
law 23299
subst 23298 4020 939 4029 23300
+ 1 4022
= 23294 23302
refl 23293
law 23304
subst 23303 2522 3151 18452 23305
subst 23295 23296 23257 23301 23306
* 512 8
+ 2716 4025
= 23308 23309
* 519 8
+ 2743 4142
= 23311 23312
all 23313
spec 74 364 2150
spec 23314 1 23315
spec 23310 112 23316
subst 23292 23293 23257 23307 23317
refl 23289
law 23319
subst 23291 23283 23257 23318 23320
+ 1 23286
= 23287 23322
= 23285 1
+ 59 1533
+ 69 3648
= 23326 20769
refl 23325
law 23328
subst 23327 59 64 9837 23329
spec 72 112 9861
subst 23324 23325 23256 23330 23331
refl 23284
law 23333
subst 23323 23282 23256 23332 23334
subst 23288 23289 23258 23321 23335
* 23253 1
+ 70 4025
= 23337 23338
spec 4076 364 4077
spec 23339 15816 23340
subst 23255 23284 23258 23336 23341
subst 23255 23258 23246 23281 23342
* 23251 113
* 23253 15636
= 23345 23337
refl 23344
law 23347
subst 23346 113 15816 22819 23348
* 1 15636
= 23248 23350
spec 4277 5 4278
refl 23247
law 23353
subst 23351 475 23251 23352 23354
subst 23250 23344 23252 23349 23355
subst 23250 23252 23246 23343 23356
subst 23249 23247 23246 23357 23354
+ 3151 1533
+ 64 23359
+ 939 23360
+ 1206 3648
+ 977 23362
+ 4014 23363
= 23364 1
+ 939 23359
+ 64 23366
+ 4014 23362
+ 977 23368
= 23369 9777
= 23368 1
+ 939 1533
+ 3151 23372
+ 4014 3648
+ 1206 23374
= 23375 17873
+ 4014 1
+ 1 4014
= 23377 23378
spec 15 939 2150
spec 23379 1533 23380
refl 23373
law 23382
subst 23376 23372 23244 23381 23383
+ 4014 17873
+ 1206 23377
= 23385 23386
+ 14177 8
+ 14177 1
+ 5 23389
= 23388 23390
all 23391
spec 34 939 2150
spec 23392 3151 23393
spec 23387 1533 23394
subst 23371 23373 23245 23384 23395
refl 23367
law 23397
subst 23370 23366 23245 23396 23398
+ 4014 9777
+ 977 23377
= 23400 23401
spec 23392 64 23393
spec 23402 23359 23403
subst 23365 23367 23246 23399 23404
+ 1533 6442
+ 939 23406
+ 4014 23234
= 23408 23377
= 23234 1
+ 64 3151
+ 1533 23411
+ 977 1206
+ 3648 23413
= 23414 1
+ 1533 3151
+ 64 23416
+ 3648 1206
+ 977 23418
= 23419 9777
spec 20770 3151 20771
refl 23417
law 23422
subst 23420 23416 23359 23421 23423
+ 3648 9777
= 23425 23277
spec 20943 64 20944
spec 23426 3151 23427
subst 23415 23417 23360 23424 23428
= 23234 3999
= 23233 1
* 23251 1
* 23253 5
= 23433 1
+ 59 2522
+ 69 2716
= 23436 1
+ 64 2522
+ 977 2716
= 23439 9777
refl 23438
law 23441
subst 23440 2522 3151 18452 23442
= 23436 18456
refl 23435
law 23445
subst 23444 59 64 9837 23446
subst 23437 23438 23411 23443 23447
spec 23339 1 23340
subst 23434 23435 23411 23448 23449
= 23233 64
refl 6442
law 23452
subst 23451 475 23251 23352 23453
subst 23431 23432 23411 23450 23454
refl 23406
law 23456
subst 23430 6442 23411 23455 23457
subst 23410 23412 23360 23429 23458
refl 23407
law 23460
subst 23409 23406 23360 23459 23461
+ 1 23234
= 23235 23463
+ 4020 23406
refl 23465
law 23466
subst 23464 4020 939 4029 23467
subst 23243 23407 23361 23462 23468
subst 23243 23361 23246 23405 23469
subst 23243 23246 23247 23358 23470
subst 23237 113 17 23242 23471
subst 23227 475 127 23232 23472
mp 23223 23224 23473
intro 23474
mp 23220 2150 23475
intro 23476
gen 23477
mp 116 2150 23478
intro 23479
dne 23480
mp 23215 2150 23481
intro 23482
gen 23483
mp 131 2150 23484
intro 23485
dne 23486
intro 23487
intro 23488
gen 23489
gen 23490
gen 23491
gen 23492
mp 158 23210 23493
intro 23494
+ 364 112
+ 23496 1
= 23497 133
imp 23498 89
all 23499
imp 23500 89
+ 512 127
+ 23502 1
= 23503 23496
imp 23504 89
all 23505
imp 23506 89
+ 23496 8
= 23508 133
spec 23505 8 2150
+ 23502 18
= 23511 15816
+ 17795 1
= 23511 23513
= 23511 1
+ 112 364
+ 5 23516
+ 1 23517
+ 475 113
+ 17795 15636
= 1 23520
= 23520 1
+ 23251 15816
+ 23253 23175
= 23524 1
+ 1 23516
+ 5 23526
spec 32 23516 18238
+ 364 15816
+ 5 23529
+ 512 23175
+ 17 23531
= 23532 25
= 23531 1
+ 1 23496
+ 5 23502
= 23536 8
spec 4277 112 4278
refl 23535
law 23539
subst 23537 23496 23516 23538 23540
+ 512 8
+ 5 2950
= 23542 23543
spec 4202 1 4203
spec 23544 112 23545
subst 23534 23535 23526 23541 23546
refl 23530
law 23548
subst 23533 23529 23526 23547 23549
+ 23253 1
+ 17 2950
= 23551 23552
spec 17901 364 17902
spec 23553 15816 23554
subst 23525 23530 23527 23550 23555
subst 23525 23527 23518 23528 23556
+ 23251 113
+ 23253 15636
= 23559 23551
refl 23558
law 23561
subst 23560 113 15816 22819 23562
+ 1 15636
= 23520 23564
refl 23519
law 23566
subst 23565 475 23251 23352 23567
subst 23522 23558 23523 23563 23568
subst 23522 23523 23518 23557 23569
subst 23521 23519 23518 23570 23567
+ 23516 13
+ 127 512
+ 23573 17952
= 23574 1
+ 1 23251
+ 112 23576
+ 5 23253
+ 127 23578
= 23579 1
+ 112 23251
+ 1 23581
+ 127 23253
+ 5 23583
= 23584 8
+ 127 25
= 23586 23161
spec 18380 5 18381
spec 23587 364 23588
refl 23582
law 23590
subst 23585 23581 23517 23589 23591
spec 18390 23251 18391
subst 23580 23582 23518 23592 23593
+ 364 13
+ 112 23595
+ 512 17952
+ 127 23597
= 23598 128
= 23597 1
+ 1 475
+ 5 17795
= 23602 8
refl 23601
law 23604
subst 23603 475 23251 23352 23605
spec 23544 5 23545
subst 23600 23601 23576 23606 23607
refl 23596
law 23609
subst 23599 23595 23576 23608 23610
+ 23573 1
+ 127 2950
= 23612 23613
+ 475 1
= 23615 18377
all 23616
spec 23 112 2150
spec 23617 364 23618
spec 23614 13 23619
subst 23575 23596 23577 23611 23620
subst 23575 23577 23518 23594 23621
+ 23516 8
+ 23573 18
= 23624 23612
refl 23623
law 23626
subst 23625 8 13 18180 23627
+ 1 18
= 23511 23629
refl 23508
law 23631
subst 23630 23496 23516 23538 23632
subst 23515 23623 23572 23628 23633
subst 23515 23572 23518 23622 23634
subst 23515 23518 23519 23571 23635
subst 23514 113 17 23242 23636
subst 23512 475 127 23232 23637
mp 23509 23510 23638
intro 23639
mp 23507 2150 23640
intro 23641
gen 23642
mp 116 2150 23643
intro 23644
dne 23645
mp 23501 2150 23646
intro 23647
gen 23648
mp 131 2150 23649
intro 23650
dne 23651
intro 23652
intro 23653
gen 23654
gen 23655
gen 23656
gen 23657
mp 145 23495 23658
intro 23659
= 18388 17
spec 2947 8 2150
+ 364 18
= 23663 1
= 23663 13
= 1 15515
subst 23666 15636 112 2150 15643
subst 2308 112 15636 23667 8535
+ 1 23175
+ 15515 5
= 1 23670
= 23670 1
+ 15813 5
= 23673 1
+ 5 3076
spec 32 127 18238
+ 17 475
= 23677 25
spec 18147 1 18148
refl 18389
law 23680
subst 23678 128 3076 23679 23681
+ 15813 1
+ 17 2945
= 23683 23684
spec 17901 127 17902
spec 23685 1 23686
subst 23674 18389 23675 23682 23687
subst 23674 23675 23669 23676 23688
= 23670 13
spec 18147 5 18148
refl 18673
law 23692
subst 23690 15636 23175 23691 23693
subst 23672 23184 23669 23689 23694
subst 23671 18673 23669 23695 23693
+ 127 13
+ 364 17952
= 23698 1
+ 5 15515
= 23700 8
refl 23564
law 23702
subst 23701 15636 23175 23691 23703
all 23544
spec 34 127 2150
spec 23705 1 23706
spec 18379 5 23707
subst 23699 23564 23669 23704 23708
= 23663 2945
refl 18388
law 23711
subst 23710 8 13 18180 23712
subst 23664 23697 23669 23709 23713
subst 23664 23669 18673 23696 23714
subst 23665 15636 112 23668 23715
subst 23664 113 17 23242 23716
mp 23661 23662 23717
intro 23718
mp 2949 2150 23719
intro 23720
gen 23721
mp 116 2150 23722
intro 23723
dne 23724
mp 17478 2150 23725
intro 23726
gen 23727
mp 116 2150 23728
intro 23729
dne 23730
intro 23731
intro 23732
gen 23733
gen 23734
gen 23735
mp 126 23660 23736
intro 23737
= 20483 1
spec 106 0 2150
= 20485 1
subst 23741 5 1 2150 20489
mp 23739 23740 23742
intro 23743
intro 23744
gen 23745
gen 23746
mp 111 23738 23747
intro 23748
= 13697 193
spec 100 51 2150
= 1 6
subst 23752 193 216 20527 22971
subst 20513 216 193 23753 20511
mp 23750 23751 23754
intro 23755
gen 23756
mp 103 23749 23757
intro 23758
spec 95 1 2150
mp 3 23760 2615
intro 23761
gen 23762
mp 98 23759 23763
intro 23764
= 2434 1
spec 90 0 2150
mp 23766 23767 20517
intro 23768
gen 23769
mp 93 23765 23770
intro 23771
* 69 193
* 5 193
* 17 23774
= 23773 23775
imp 84 23776
all 23777
* 59 0
* 5 5143
= 23779 23780
ind 84
* 69 0
= 23783 1
* 17 0
= 23785 70
= 1 3405
mul0 1
law 23788
refl 5143
law 23790
subst 23787 5143 0 23789 23791
refl 3405
law 23793
subst 23786 0 5143 23792 23794
= 1 23785
mul0 5
law 23797
subst 23796 3405 0 23798 23794
subst 2582 3405 23780 23795 23799
mul0 59
law 23801
subst 23784 0 23780 23800 23802
mp 23781 23782 23803
* 348 6
= 23805 1
+ 82 69
* 348 5
+ 23808 348
= 23809 1
+ 83 69
+ 21182 348
= 23812 1
+ 59 5
* 17 23814
+ 69 17
* 112 23816
= 23817 238
* 17 6
= 1 23819
mulS 5 1
law 23821
refl 23774
law 23823
subst 23820 23774 23814 23822 23824
refl 23815
law 23826
subst 23818 23814 23774 23825 23827
= 1 23817
* 112 1960
+ 21182 238
= 23830 23831
spec 18802 59 18803
spec 23832 5 23833
subst 23829 23815 23811 23834 23827
subst 23813 23815 23775 23828 23835
= 23809 20263
refl 23807
law 23838
subst 23837 82 83 2150 23839
subst 23810 23811 23775 23836 23840
mulS 69 1
law 23842
subst 23806 23807 23775 23841 23843
intro 23844
gen 23845
mp 23778 23804 23846
gen 23847
gen 23848
mp 87 23772 23849
intro 23850
+ 112 17
* 23852 5
= 23853 1
* 1 18
* 5 23852
= 23856 1
+ 1414 64
+ 1533 977
= 23859 1
+ 70 64
+ 148 977
= 23862 3349
spec 66 1 2150
spec 65 5 23864
refl 23861
law 23866
subst 23863 64 59 23865 23867
+ 1 977
= 23859 23869
spec 65 17 23864
refl 23858
law 23872
subst 23870 1414 70 23871 23873
subst 23860 23861 77 23868 23874
* 5 113
+ 1533 59
= 23876 23877
spec 73 17 18036
spec 23878 5 23879
subst 23857 23858 77 23875 23880
* 23852 1
* 1 23852
= 23882 23883
spec 66 18 2150
spec 23884 1 23885
subst 23854 23855 77 23881 23886
gen 23887
gen 23888
gen 23889
mp 81 23851 23890
intro 23891
* 17 22995
* 17 193
+ 69 23894
= 23893 23895
imp 72 23896
all 23897
* 5 2434
+ 59 3405
= 23899 23900
ind 72
* 17 20483
= 23903 1
= 69 1
+ 59 0
+ 69 0
= 23907 1960
refl 23906
law 23909
subst 23908 0 3405 23799 23910
= 1 23907
add0 59
law 23913
subst 23912 23906 59 23914 23910
subst 23905 23906 23900 23911 23915
= 23903 70
refl 23899
law 23918
subst 23917 2434 1 20517 23919
subst 23904 59 23900 23916 23920
mp 23901 23902 23921
* 112 23009
= 23923 1
* 17 9
s 18
* 112 23926
= 23927 1
+ 68 17
* 112 18
+ 23930 112
= 23931 1
+ 71 17
+ 348 148
+ 23934 112
= 23935 1
+ 70 17
+ 69 23937
+ 148 112
+ 348 23939
= 23940 1981
* 112 6
= 1 23942
mulS 17 1
law 23944
refl 23894
law 23946
subst 23943 23894 23937 23945 23947
refl 23938
law 23949
subst 23941 23937 23894 23948 23950
+ 23934 1
+ 348 3349
= 23952 23953
+ 2677 1
+ 2078 8
= 23955 23956
all 23957
spec 23 69 2150
spec 23958 70 23959
spec 23954 17 23960
subst 23936 23938 23895 23951 23961
= 23931 15816
refl 23929
law 23964
subst 23963 68 71 2150 23965
subst 23932 23933 23895 23962 23966
mulS 17 8
law 23968
subst 23928 23929 23895 23967 23969
= 23923 238
addS 5 1
law 23972
refl 23893
law 23974
subst 23971 22995 9 23973 23975
subst 23924 23925 23895 23970 23976
intro 23977
gen 23978
mp 23898 23922 23979
gen 23980
gen 23981
mp 75 23892 23982
intro 23983
= 23774 22034
imp 65 23985
all 23986
= 5143 48
ind 65
= 3405 1
= 1 2618
spec 49 1 2150
refl 48
law 23993
subst 23991 48 0 23992 23994
subst 23990 0 48 23995 23789
mp 23988 23989 23996
= 23819 1
= 23816 1
+ 64 5
= 1 15154
spec 62 1 2150
spec 61 5 24002
refl 22034
law 24004
subst 24001 22034 24000 24003 24005
= 23816 42
refl 23814
law 24008
subst 24007 59 64 2150 24009
subst 23999 24000 22034 24006 24010
subst 23998 23814 22034 24011 23822
intro 24012
gen 24013
mp 23987 23997 24014
gen 24015
mp 67 23984 24016
intro 24017
* 6 193
+ 23774 193
= 24019 24020
imp 61 24021
all 24022
+ 5143 0
= 22152 24024
ind 61
= 22156 1
+ 3405 0
= 1 24028
add0 5143
law 24030
refl 24024
law 24032
subst 24029 24024 5143 24031 24033
subst 2582 5143 24024 24034 23792
subst 24027 0 24024 24035 22160
mp 24025 24026 24036
* 168 6
= 24038 1
+ 738 168
= 24040 1
+ 60 6
+ 69 5
+ 24043 168
= 24044 1
+ 60 5
s 24046
+ 24043 17
s 24048
= 24049 1
+ 23814 1
s 24051
+ 23816 5
s 24053
= 24054 1
+ 23814 193
+ 23816 6
= 24057 22997
refl 24056
law 24059
subst 24058 23814 23774 23825 24060
= 1 24057
addS 23814 1
law 24063
subst 24062 24056 24052 24064 24060
subst 24055 24056 24020 24061 24065
= 24049 193
+ 24043 1
+ 1960 5
= 24068 24069
+ 445 1
+ 1981 5
= 24071 24072
all 24073
spec 29 59 2150
spec 24074 1 24075
spec 24070 5 24076
refl 24047
law 24078
subst 24067 24046 24051 24077 24079
subst 24050 24052 24020 24066 24080
addS 60 5
law 24082
subst 24045 24047 24020 24081 24083
= 24040 23001
subst 24085 58 60 2150 22280
subst 24041 24042 24020 24084 24086
mulS 6 1
law 24088
subst 24039 22278 24020 24087 24089
intro 24090
gen 24091
mp 24023 24037 24092
gen 24093
mp 63 24018 24094
intro 24095
* 51 193
= 24097 193
imp 56 24098
all 24099
* 51 0
= 24101 0
ind 56
mul0 51
law 24104
mp 24102 24103 24105
* 51 6
= 24107 1
+ 55 51
+ 719 51
= 24110 1
+ 55 0
s 24112
+ 719 0
s 24114
= 24115 1
s 55
= 720 193
refl 24117
law 24119
subst 24118 55 1 2150 24120
= 24115 193
add0 55
law 24123
refl 24113
law 24125
subst 24122 24112 55 24124 24126
subst 24116 24117 193 24121 24127
addS 55 0
law 24129
subst 24111 24113 193 24128 24130
mulS 51 1
law 24132
subst 24108 24109 193 24131 24133
intro 24134
gen 24135
mp 24100 24106 24136
mp 57 24096 24137
intro 24138
= 9946 1
+ 5143 1
+ 3405 5
= 24142 1
= 24142 13
refl 24141
law 24145
subst 24144 5143 0 23789 24146
subst 24143 2 1 2615 24147
mulS 1 0
law 24149
subst 24140 24141 1 24148 24150
gen 24151
mp 54 24139 24152
intro 24153
* 0 193
= 24155 0
imp 49 24156
all 24157
* 0 0
= 24159 0
ind 49
mul0 0
law 24162
mp 24160 24161 24163
* 0 6
= 24165 1
+ 48 0
+ 2618 0
= 24168 1
add0 48
law 24170
subst 24169 48 0 2150 24171
mulS 0 1
law 24173
subst 24166 24167 0 24172 24174
intro 24175
gen 24176
mp 24158 24164 24177
mp 50 24154 24178
intro 24179
= 113 25
imp 24181 8423
= 128 8
imp 24183 2697
all 24184
spec 40 17 2150
spec 24185 5 24186
spec 24182 1 24187
= 135 1
= 23057 1
spec 14 5 20510
subst 24190 13 8 24191 2150
subst 24189 42 8 24192 23093
mp 36 24188 24193
intro 24194
gen 24195
gen 24196
gen 24197
mp 47 24180 24198
intro 24199
+ 17 193
= 24201 22995
imp 24202 37
imp 38 24203
all 24204
= 20483 2434
imp 24206 104
ind 38
subst 23741 2434 1 20517 2150
subst 2095 20483 1 24209 23014
intro 24210
mp 24207 24208 24211
= 23052 9
inj 25 8
law 24214
+ 112 6
= 24216 1
subst 24217 22995 9 23973 2150
= 1 24216
addS 17 1
law 24220
refl 24201
law 24222
subst 24219 24201 23052 24221 24223
subst 23055 24201 9 24218 24224
mp 24213 24215 24225
mp 36 2150 24226
intro 24227
intro 24228
gen 24229
mp 24205 24212 24230
gen 24231
gen 24232
mp 41 24200 24233
intro 24234
+ 112 18
= 24236 1
+ 23852 5
= 24238 1
+ 17952 1
+ 17 112
+ 24241 1
= 24242 18653
spec 17901 17 17902
spec 24243 1 24244
= 24238 13
spec 15817 5 15818
refl 19
law 24248
subst 24246 18 17952 24247 24249
subst 24239 24240 31 24245 24250
= 1 24238
+ 23852 1
= 24253 18652
spec 18675 5 18676
spec 24254 1 24255
subst 24252 19 20 24256 24249
subst 24237 19 31 24251 24257
gen 24258
gen 24259
gen 24260
mp 35 24235 24261
intro 24262
+ 17 13
+ 135 17
= 1 24265
spec 18675 1 18676
spec 17900 5 24267
refl 26
law 24269
subst 24266 26 24264 24268 24270
= 24236 113
refl 20
law 24273
subst 24272 8 13 18180 24274
subst 24237 24264 26 24271 24275
subst 24239 20 26 24276 24256
gen 24277
gen 24278
gen 24279
mp 30 24263 24280
intro 24281
+ 18 193
+ 17 22995
= 24283 24284
imp 21 24285
all 24286
+ 8 0
+ 5 2434
= 24288 24289
ind 21
+ 18 0
= 24292 1
= 18 25
= 1 20483
refl 2434
law 24296
subst 24295 2434 1 20517 24297
refl 8
law 24299
subst 24294 1 2434 24298 24300
add0 8
law 24302
subst 24293 8 24289 24301 24303
mp 24290 24291 24304
+ 23852 6
= 24306 1
s 19
s 24238
= 24309 1
s 20
s 24236
= 24312 1
+ 17 9
+ 112 23926
= 24315 113
= 1 23009
subst 24317 22995 9 23973 23025
refl 24314
law 24319
subst 24316 9 22995 24318 24320
= 1 24315
addS 17 8
law 24323
subst 24322 24314 24311 24324 24320
subst 24313 24314 24284 24321 24325
= 24309 193
refl 24308
law 24328
subst 24327 19 20 2150 24329
subst 24310 24311 24284 24326 24330
addS 18 1
law 24332
subst 24307 24308 24284 24331 24333
intro 24334
gen 24335
mp 24287 24305 24336
gen 24337
gen 24338
mp 24 24282 24339
intro 24340
= 22995 20453
imp 14 24342
all 24343
= 2434 2
ind 14
+ 0 5
= 1 24347
refl 2
law 24349
subst 24348 2 1 2615 24350
subst 23739 1 2 24351 20517
mp 24345 24346 24352
= 23926 1
s 13
= 1 20456
spec 11 1 2150
spec 10 5 24357
subst 24356 20453 24355 24358 20529
= 23926 193
refl 9
law 24361
subst 24360 8 13 2150 24362
subst 24354 24355 20453 24359 24363
subst 23010 9 20453 24364 23973
intro 24365
gen 24366
mp 24344 24353 24367
gen 24368
mp 16 24341 24369
intro 24370
+ 6 193
s 22995
= 24372 24373
imp 10 24374
all 24375
+ 193 0
= 24377 20514
ind 10
+ 6 0
= 24380 1
subst 22949 1 2434 24298 22971
add0 193
law 24383
subst 24381 193 20514 24382 24384
mp 24378 24379 24385
+ 168 6
= 24387 1
s 7
s 20459
= 24390 1
s 9
s 23926
= 24393 193
refl 24392
law 24395
subst 24394 9 22995 24318 24396
= 24390 193
refl 24389
law 24399
subst 24398 7 9 2150 24400
subst 24391 24392 24373 24397 24401
addS 6 1
law 24403
subst 24388 24389 24373 24402 24404
intro 24405
gen 24406
mp 24376 24386 24407
gen 24408
mp 12 24371 24409
intro 24410
+ 0 193
= 24412 193
imp 3 24413
all 24414
+ 0 0
= 24416 0
ind 3
add0 0
law 24419
mp 24417 24418 24420
+ 0 6
= 24422 1
s 2
s 24347
= 24425 193
refl 24424
law 24427
subst 24426 2 1 2150 24428
addS 0 1
law 24430
subst 24423 24424 193 24429 24431
intro 24432
gen 24433
mp 24415 24421 24434
mp 4 24411 24435"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 4 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (∀ n6 : Nat, ((n6 = ((Nat.succ (Nat.succ 0)) * (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n5)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n6 * n5))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (∀ n6 : Nat, ((n6 = (Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n4)))) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n5)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n6 * n5))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (∀ n8 : Nat, ((n8 = ((Nat.succ (Nat.succ 0)) * (Nat.succ n6))) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (n2 * n3))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (∀ n8 : Nat, ((n8 = ((Nat.succ (Nat.succ 0)) * (Nat.succ n6))) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (∀ n8 : Nat, ((n8 = (Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n6)))) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n1 * n2))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (∀ n8 : Nat, ((n8 = ((Nat.succ (Nat.succ 0)) * (Nat.succ n6))) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (∀ n8 : Nat, ((n8 = (Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n6)))) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n1 * n2))))))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, ((((n0 = ((Nat.succ (Nat.succ 0)) * n1)) → False) → (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∀ n6 : Nat, ((n6 = ((Nat.succ (Nat.succ 0)) * (Nat.succ n4))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n5)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n6 * n5))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∀ n6 : Nat, ((n6 = (Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n4)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n5)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n6 * n5))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (∀ n8 : Nat, ((n8 = ((Nat.succ (Nat.succ 0)) * (Nat.succ n6))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (n1 = (n2 * n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (∀ n8 : Nat, ((n8 = ((Nat.succ (Nat.succ 0)) * (Nat.succ n6))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (∀ n8 : Nat, ((n8 = (Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n6)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5))) + n3)))))))) → (n3 = (n1 * n2))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (∀ n8 : Nat, ((n8 = ((Nat.succ (Nat.succ 0)) * (Nat.succ n6))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n1)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (∀ n8 : Nat, ((n8 = (Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n6)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n8 * n7))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n5))) + n3)))))))) → (n3 = (n1 * n2))))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (((n0 = ((Nat.succ (Nat.succ 0)) * n1)) → False) → (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))))))))))) :=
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
