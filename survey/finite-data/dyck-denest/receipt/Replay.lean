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
* 83 26
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 33 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
* 83 4
s 100
= 84 101
imp 102 10
all 103
imp 104 10
v n5
* 2 101
+ 107 82
= 106 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 105 113
imp 114 10
= 25 106
imp 116 10
all 117
imp 118 10
v n10
* 24 120
s 121
= 32 122
imp 123 10
all 124
imp 125 10
v n11
* 2 122
+ 128 6
= 127 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 126 134
imp 135 10
+ 6 2
= 137 83
imp 138 10
all 139
imp 140 10
imp 136 141
imp 119 142
all 143
all 144
= 3 26
imp 146 10
all 147
imp 148 10
* 1 127
s 150
= 84 151
imp 152 10
all 153
imp 154 10
v n12
* 2 151
+ 157 82
= 156 158
imp 159 10
all 160
imp 161 10
imp 162 10
imp 155 163
imp 164 10
v n9
* 1 166
s 167
= 25 168
imp 169 10
all 170
imp 171 10
* 2 168
+ 173 14
= 120 174
imp 175 10
all 176
imp 177 10
imp 178 10
imp 172 179
imp 180 10
* 1 33
s 182
= 32 183
imp 184 10
all 185
imp 186 10
* 2 183
+ 188 6
= 40 189
imp 190 10
all 191
imp 192 10
imp 193 10
imp 187 194
imp 195 10
s 1
* 197 166
s 198
= 25 199
imp 200 10
all 201
imp 202 10
* 2 199
+ 204 14
= 120 205
imp 206 10
all 207
imp 208 10
imp 209 10
imp 203 210
imp 211 10
s 31
+ 213 2
* 197 33
s 215
= 214 216
imp 217 10
all 218
imp 219 10
* 2 216
+ 221 31
= 40 222
imp 223 10
all 224
imp 225 10
imp 226 10
imp 220 227
imp 228 10
imp 229 10
imp 212 230
imp 231 10
imp 196 232
imp 181 233
imp 165 234
imp 149 235
all 236
all 237
all 238
s 83
+ 240 2
= 241 151
imp 242 10
all 243
imp 244 10
+ 157 83
= 156 246
imp 247 10
all 248
imp 249 10
imp 250 10
imp 245 251
imp 252 10
s 24
+ 254 2
= 255 199
imp 256 10
all 257
imp 258 10
+ 204 24
= 120 260
imp 261 10
all 262
imp 263 10
imp 264 10
imp 259 265
imp 266 10
= 32 216
imp 268 10
all 269
imp 270 10
+ 221 6
= 40 272
imp 273 10
all 274
imp 275 10
imp 276 10
imp 271 277
imp 278 10
imp 279 10
imp 267 280
imp 281 10
imp 196 282
imp 181 283
imp 253 284
imp 149 285
all 286
all 287
all 288
s 106
* 290 40
s 291
= 25 292
imp 293 10
all 294
imp 295 10
* 2 292
+ 297 14
= 166 298
imp 299 10
all 300
imp 301 10
imp 302 10
imp 296 303
imp 304 10
* 290 26
s 306
= 32 307
imp 308 10
all 309
imp 310 10
* 2 307
+ 312 6
= 33 313
imp 314 10
all 315
imp 316 10
imp 317 10
imp 311 318
imp 319 10
= 6 2
imp 320 321
imp 305 322
all 323
all 324
* 1 26
s 326
= 25 327
imp 328 10
all 329
imp 330 10
* 2 327
+ 332 14
= 33 333
imp 334 10
all 335
imp 336 10
imp 337 10
imp 331 338
imp 339 10
* 1 4
s 341
= 32 342
imp 343 10
all 344
imp 345 10
* 2 342
+ 347 6
= 106 348
imp 349 10
all 350
imp 351 10
imp 352 10
imp 346 353
imp 354 10
* 240 6
= 356 14
imp 355 357
imp 340 358
imp 325 359
imp 289 360
imp 239 361
imp 145 362
imp 115 363
imp 99 364
all 365
all 366
all 367
all 368
all 369
all 370
all 371
all 372
all 373
imp 355 321
imp 340 375
imp 325 376
all 377
all 378
all 379
all 380
all 381
all 382
all 383
* 83 106
s 385
= 84 386
imp 387 10
all 388
imp 389 10
* 2 386
+ 391 82
= 26 392
imp 393 10
all 394
imp 395 10
imp 396 10
imp 390 397
imp 398 10
* 83 0
s 400
= 84 401
imp 402 10
all 403
imp 404 10
* 2 401
+ 406 82
= 4 407
imp 408 10
all 409
imp 410 10
imp 411 10
imp 405 412
imp 413 10
= 25 4
imp 415 10
all 416
imp 417 10
* 24 166
s 419
= 32 420
imp 421 10
all 422
imp 423 10
* 2 420
+ 425 6
= 120 426
imp 427 10
all 428
imp 429 10
imp 430 10
imp 424 431
imp 432 10
imp 433 141
imp 418 434
all 435
all 436
= 3 106
imp 438 10
all 439
imp 440 10
* 1 120
s 442
= 84 443
imp 444 10
all 445
imp 446 10
* 2 443
+ 448 82
= 127 449
imp 450 10
all 451
imp 452 10
imp 453 10
imp 447 454
imp 455 10
* 1 40
s 457
= 25 458
imp 459 10
all 460
imp 461 10
* 2 458
+ 463 14
= 166 464
imp 465 10
all 466
imp 467 10
imp 468 10
imp 462 469
imp 470 10
= 32 327
imp 472 10
all 473
imp 474 10
+ 332 6
= 33 476
imp 477 10
all 478
imp 479 10
imp 480 10
imp 475 481
imp 482 10
* 197 40
s 484
= 25 485
imp 486 10
all 487
imp 488 10
* 2 485
+ 490 14
= 166 491
imp 492 10
all 493
imp 494 10
imp 495 10
imp 489 496
imp 497 10
* 197 26
s 499
= 214 500
imp 501 10
all 502
imp 503 10
* 2 500
+ 505 31
= 33 506
imp 507 10
all 508
imp 509 10
imp 510 10
imp 504 511
imp 512 10
imp 513 10
imp 498 514
imp 515 10
imp 483 516
imp 471 517
imp 456 518
imp 441 519
all 520
all 521
all 522
= 241 443
imp 524 10
all 525
imp 526 10
+ 448 83
= 127 528
imp 529 10
all 530
imp 531 10
imp 532 10
imp 527 533
imp 534 10
= 255 485
imp 536 10
all 537
imp 538 10
+ 490 24
= 166 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 539 545
imp 546 10
= 32 500
imp 548 10
all 549
imp 550 10
+ 505 6
= 33 552
imp 553 10
all 554
imp 555 10
imp 556 10
imp 551 557
imp 558 10
imp 559 10
imp 547 560
imp 561 10
imp 483 562
imp 471 563
imp 535 564
imp 441 565
all 566
all 567
all 568
+ 0 2
= 570 106
imp 571 10
all 572
imp 573 10
= 137 14
imp 575 10
all 576
imp 577 10
imp 483 578
imp 471 579
imp 574 580
all 581
all 582
all 583
= 84 14
imp 585 10
all 586
imp 587 10
* 83 33
s 589
= 32 590
imp 591 10
all 592
imp 593 10
* 2 590
+ 595 6
= 40 596
imp 597 10
all 598
imp 599 10
imp 600 10
imp 594 601
imp 602 10
= 2 83
imp 603 604
imp 588 605
imp 584 606
imp 569 607
imp 523 608
imp 437 609
imp 414 610
imp 399 611
all 612
all 613
all 614
all 615
all 616
all 617
all 618
all 619
= 570 26
imp 621 10
all 622
imp 623 10
imp 196 578
imp 181 625
imp 624 626
all 627
all 628
all 629
= 31 14
* 24 40
s 632
= 32 633
imp 634 10
all 635
imp 636 10
* 2 633
+ 638 6
= 166 639
imp 640 10
all 641
imp 642 10
imp 643 10
imp 637 644
imp 645 10
= 2 82
imp 646 647
imp 631 648
imp 325 649
imp 630 650
imp 289 651
imp 239 652
imp 145 653
imp 115 654
imp 99 655
all 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
all 664
imp 647 10
imp 666 604
imp 141 667
all 668
imp 669 10
imp 665 670
imp 671 10
imp 672 10
imp 620 673
imp 674 10
imp 675 10
imp 384 676
imp 677 10
imp 678 10
imp 374 679
imp 680 10
imp 681 10
imp 81 682
imp 683 10"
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
* 51 127
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 364 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 51 17
s 732
= 216 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 0
= 112 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
= 169 112
imp 747 89
all 748
imp 749 89
* 168 690
s 751
= 7 752
imp 753 89
all 754
imp 755 89
v n9
* 1 752
+ 758 5
= 757 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 756 764
imp 765 89
= 8 51
imp 767 89
all 768
imp 769 89
imp 766 770
imp 750 771
all 772
all 773
= 665 127
imp 775 89
all 776
imp 777 89
* 283 757
s 779
= 216 780
imp 781 89
all 782
imp 783 89
v n10
* 1 780
+ 786 0
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
* 283 519
s 795
= 169 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 17
= 690 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
= 7 384
imp 810 89
all 811
imp 812 89
* 1 384
+ 814 5
= 512 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
s 283
* 823 519
s 824
= 169 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 17
= 690 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
s 6
+ 839 1
* 823 364
s 841
= 840 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 6
= 512 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 838 856
imp 857 89
imp 822 858
imp 809 859
imp 794 860
imp 778 861
all 862
all 863
all 864
s 51
+ 866 1
= 867 780
imp 868 89
all 869
imp 870 89
+ 786 51
= 785 872
imp 873 89
all 874
imp 875 89
imp 876 89
imp 871 877
imp 878 89
s 168
+ 880 1
= 881 825
imp 882 89
all 883
imp 884 89
+ 830 168
= 690 886
imp 887 89
all 888
imp 889 89
imp 890 89
imp 885 891
imp 892 89
= 7 842
imp 894 89
all 895
imp 896 89
+ 847 5
= 512 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 893 906
imp 907 89
imp 822 908
imp 809 909
imp 879 910
imp 778 911
all 912
all 913
all 914
imp 822 201
imp 809 916
all 917
all 918
imp 204 919
all 920
imp 915 921
imp 865 922
imp 774 923
imp 746 924
imp 731 925
all 926
all 927
all 928
all 929
all 930
all 931
all 932
* 51 512
s 934
= 216 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 0
= 519 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
* 168 785
s 949
= 7 950
imp 951 89
all 952
imp 953 89
v n11
* 1 950
+ 956 5
= 955 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 954 962
imp 963 89
imp 964 770
imp 511 965
all 966
all 967
= 665 512
imp 969 89
all 970
imp 971 89
* 283 955
s 973
= 216 974
imp 975 89
all 976
imp 977 89
v n12
* 1 974
+ 980 0
= 979 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 978 986
imp 987 89
= 169 780
imp 989 89
all 990
imp 991 89
+ 786 17
= 785 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
= 7 796
imp 1001 89
all 1002
imp 1003 89
+ 801 5
= 690 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1004 1010
imp 1011 89
* 823 757
s 1013
= 169 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 17
= 785 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
= 840 825
imp 1028 89
all 1029
imp 1030 89
+ 830 6
= 690 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1031 1037
imp 1038 89
imp 1039 89
imp 1027 1040
imp 1041 89
imp 1012 1042
imp 1000 1043
imp 988 1044
imp 972 1045
all 1046
all 1047
all 1048
= 867 974
imp 1050 89
all 1051
imp 1052 89
+ 980 51
= 979 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1053 1059
imp 1060 89
= 881 1014
imp 1062 89
all 1063
imp 1064 89
+ 1019 168
= 785 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1065 1071
imp 1072 89
= 7 825
imp 1074 89
all 1075
imp 1076 89
+ 830 5
= 690 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1077 1083
imp 1084 89
imp 1085 89
imp 1073 1086
imp 1087 89
imp 1012 1088
imp 1000 1089
imp 1061 1090
imp 972 1091
all 1092
all 1093
all 1094
* 563 690
s 1096
= 169 1097
imp 1098 89
all 1099
imp 1100 89
* 1 1097
+ 1102 17
= 757 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1101 1108
imp 1109 89
* 563 512
s 1111
= 7 1112
imp 1113 89
all 1114
imp 1115 89
* 1 1112
+ 1117 5
= 519 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1116 1123
imp 1124 89
imp 1125 104
imp 1110 1126
all 1127
all 1128
* 283 512
s 1130
= 169 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 17
= 519 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
* 866 5
= 1145 17
imp 624 1146
imp 1144 1147
imp 1129 1148
imp 1095 1149
imp 1049 1150
imp 968 1151
imp 731 1152
imp 948 1153
all 1154
all 1155
all 1156
all 1157
all 1158
all 1159
all 1160
all 1161
all 1162
imp 1144 625
imp 1129 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
all 1171
* 51 364
s 1173
= 216 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 0
= 512 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
* 51 112
s 1188
= 216 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 0
= 127 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
= 169 127
imp 1203 89
all 1204
imp 1205 89
* 168 757
s 1207
= 7 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 5
= 785 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
imp 1221 770
imp 1206 1222
all 1223
all 1224
= 665 364
imp 1226 89
all 1227
imp 1228 89
* 283 785
s 1230
= 216 1231
imp 1232 89
all 1233
imp 1234 89
* 1 1231
+ 1236 0
= 955 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1235 1242
imp 1243 89
* 283 690
s 1245
= 169 1246
imp 1247 89
all 1248
imp 1249 89
* 1 1246
+ 1251 17
= 757 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1250 1257
imp 1258 89
= 7 1131
imp 1260 89
all 1261
imp 1262 89
+ 1136 5
= 519 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1263 1269
imp 1270 89
* 823 690
s 1272
= 169 1273
imp 1274 89
all 1275
imp 1276 89
* 1 1273
+ 1278 17
= 757 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 1277 1284
imp 1285 89
* 823 512
s 1287
= 840 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 6
= 519 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1286 1302
imp 1303 89
imp 1271 1304
imp 1259 1305
imp 1244 1306
imp 1229 1307
all 1308
all 1309
all 1310
= 867 1231
imp 1312 89
all 1313
imp 1314 89
+ 1236 51
= 955 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1315 1321
imp 1322 89
= 881 1273
imp 1324 89
all 1325
imp 1326 89
+ 1278 168
= 757 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
= 7 1288
imp 1336 89
all 1337
imp 1338 89
+ 1293 5
= 519 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1339 1345
imp 1346 89
imp 1347 89
imp 1335 1348
imp 1349 89
imp 1271 1350
imp 1259 1351
imp 1323 1352
imp 1229 1353
all 1354
all 1355
all 1356
= 113 364
imp 1358 89
all 1359
imp 1360 89
imp 1271 204
imp 1259 1362
imp 1361 1363
all 1364
all 1365
all 1366
* 51 519
s 1368
= 7 1369
imp 1370 89
all 1371
imp 1372 89
* 1 1369
+ 1374 5
= 690 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1373 1380
imp 1381 89
= 1 51
imp 1382 1383
imp 225 1384
imp 1367 1385
imp 1357 1386
imp 1311 1387
imp 1225 1388
imp 1202 1389
imp 1187 1390
all 1391
all 1392
all 1393
all 1394
all 1395
all 1396
all 1397
all 1398
= 113 512
imp 1400 89
all 1401
imp 1402 89
imp 1012 204
imp 1000 1404
imp 1403 1405
all 1406
all 1407
all 1408
= 6 17
imp 766 191
imp 1410 1411
imp 1129 1412
imp 1409 1413
imp 1095 1414
imp 1049 1415
imp 968 1416
imp 731 1417
imp 948 1418
all 1419
all 1420
all 1421
all 1422
all 1423
all 1424
all 1425
all 1426
all 1427
imp 192 1383
imp 770 1429
all 1430
imp 1431 89
imp 1428 1432
imp 1433 89
imp 1434 89
imp 1399 1435
imp 1436 89
imp 1437 89
imp 1172 1438
imp 1439 89
imp 1440 89
imp 1163 1441
imp 1442 89
hyp
mp 716 1444 1444
mp 1163 1444 1444
mp 1172 1444 1444
mp 1399 1444 1444
mp 1428 1444 1444
mp 1431 1449 1444
intro 1450
mp 1434 1448 1451
intro 1452
mp 1437 1447 1453
intro 1454
mp 1440 1446 1455
intro 1456
mp 1443 1445 1457
intro 1458
intro 1459
spec 214 1 1444
spec 213 51 1461
mp 770 1462 1444
= 0 1
imp 1464 89
imp 1465 229
imp 97 1466
spec 210 0 1444
spec 1467 1 1468
spec 97 1 1444
mp 97 1469 1470
refl 0
law 1472
subst 191 0 1 1444 1473
mp 191 1444 1474
intro 1475
mp 1465 1471 1476
mp 229 1463 1477
intro 1478
intro 1479
gen 1480
mp 1431 1460 1481
intro 1482
imp 1012 89
all 1484
imp 766 89
all 1486
imp 1487 89
= 785 318
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 307 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
all 1498
spec 335 512 1444
spec 1499 364 1500
spec 1488 5 1501
* 561 512
s 1503
= 7 1504
imp 1505 89
all 1506
imp 1507 89
* 1 1504
+ 1509 5
= 519 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1508 1515
imp 1516 89
imp 1517 89
all 1518
imp 699 89
all 1520
imp 1521 89
= 757 318
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 307 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
all 1532
spec 335 364 1444
spec 1533 127 1534
spec 1522 17 1535
= 169 17
imp 1537 89
all 1538
imp 1539 89
spec 181 5 1444
= 665 17
imp 1542 89
all 1543
imp 1544 89
= 665 5
imp 1546 89
all 1547
imp 1548 89
imp 108 1549
imp 1545 1550
= 562 17
imp 1552 89
all 1553
imp 1554 89
= 562 5
imp 1556 89
all 1557
imp 1558 89
imp 108 1559
imp 1555 1560
all 1561
spec 125 6 1444
spec 1562 1 1563
spec 1551 5 1564
= 881 1097
imp 1566 89
all 1567
imp 1568 89
+ 1102 168
= 757 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1569 1575
imp 1576 89
+ 823 1
s 512
* 1579 757
s 1580
= 1578 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 283
= 785 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
* 1579 519
s 1595
= 7 1596
imp 1597 89
all 1598
imp 1599 89
* 1 1596
+ 1601 5
= 690 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1600 1607
imp 1608 89
= 168 1
imp 1609 1610
imp 1594 1611
s 519
* 1613 785
s 1614
= 169 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 17
= 955 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
* 1613 690
s 1629
= 7 1630
imp 1631 89
all 1632
imp 1633 89
* 1 1630
+ 1635 5
= 757 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1634 1641
imp 1642 89
imp 1643 104
imp 1628 1644
all 1645
spec 1646 6 1444
spec 1612 1 1647
* 6 757
s 1649
= 1578 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 283
= 785 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
s 561
* 1664 690
s 1665
= 881 1666
imp 1667 89
all 1668
imp 1669 89
* 1 1666
+ 1671 168
= 757 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1670 1677
imp 1678 89
* 1664 512
s 1680
= 7 1681
imp 1682 89
all 1683
imp 1684 89
* 1 1681
+ 1686 5
= 519 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1685 1692
imp 1693 89
imp 1694 89
imp 1679 1695
* 561 690
s 1697
= 169 1698
imp 1699 89
all 1700
imp 1701 89
* 1 1698
+ 1703 17
= 757 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1702 1709
imp 1710 89
* 561 785
s 1712
= 867 1713
imp 1714 89
all 1715
imp 1716 89
* 1 1713
+ 1718 51
= 955 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1717 1724
imp 1725 89
= 562 364
imp 1727 89
all 1728
imp 1729 89
+ 563 1
= 1731 512
imp 1732 89
all 1733
imp 1734 89
* 563 955
s 1736
= 867 1737
imp 1738 89
all 1739
imp 1740 89
* 1 1737
+ 1742 51
= 979 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1741 1748
imp 1749 89
* 563 757
s 1751
= 665 1752
imp 1753 89
all 1754
imp 1755 89
* 1 1752
+ 1757 112
= 785 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1756 1763
imp 1764 89
* 563 519
s 1766
= 7 1767
imp 1768 89
all 1769
imp 1770 89
* 1 1767
+ 1772 5
= 690 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
s 563
* 1781 757
s 1782
= 1578 1783
imp 1784 89
all 1785
imp 1786 89
* 1 1783
+ 1788 283
= 785 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1787 1794
imp 1795 89
* 1781 519
s 1797
= 7 1798
imp 1799 89
all 1800
imp 1801 89
* 1 1798
+ 1803 5
= 690 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1802 1809
imp 1810 89
imp 1811 89
imp 1796 1812
imp 1813 89
imp 1780 1814
imp 1765 1815
imp 1750 1816
imp 1735 1817
+ 1579 1
= 1819 519
imp 1820 89
all 1821
imp 1822 89
* 1579 979
s 1824
= 867 1825
imp 1826 89
all 1827
imp 1828 89
v n13
* 1 1825
+ 1831 51
= 1830 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1829 1837
imp 1838 89
* 1579 785
s 1840
= 169 1841
imp 1842 89
all 1843
imp 1844 89
* 1 1841
+ 1846 17
= 955 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1845 1852
imp 1853 89
* 1579 690
s 1855
= 7 1856
imp 1857 89
all 1858
imp 1859 89
* 1 1856
+ 1861 5
= 757 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1860 1867
imp 1868 89
s 1579
* 1870 785
s 1871
= 881 1872
imp 1873 89
all 1874
imp 1875 89
* 1 1872
+ 1877 168
= 955 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1876 1883
imp 1884 89
* 1870 690
s 1886
= 7 1887
imp 1888 89
all 1889
imp 1890 89
* 1 1887
+ 1892 5
= 757 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1891 1898
imp 1899 89
imp 1900 89
imp 1885 1901
imp 1902 89
imp 1869 1903
imp 1854 1904
imp 1839 1905
imp 1823 1906
all 1907
= 665 690
imp 1909 89
all 1910
imp 1911 89
* 283 1830
s 1913
= 867 1914
imp 1915 89
all 1916
imp 1917 89
v n14
* 1 1914
+ 1920 51
= 1919 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1918 1926
imp 1927 89
= 169 974
imp 1929 89
all 1930
imp 1931 89
+ 980 17
= 979 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1932 1938
imp 1939 89
= 7 780
imp 1941 89
all 1942
imp 1943 89
+ 786 5
= 785 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1944 1950
imp 1951 89
* 823 955
s 1953
= 881 1954
imp 1955 89
all 1956
imp 1957 89
* 1 1954
+ 1959 168
= 979 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
= 7 1014
imp 1968 89
all 1969
imp 1970 89
+ 1019 5
= 785 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1971 1977
imp 1978 89
imp 1979 89
imp 1967 1980
imp 1981 89
imp 1952 1982
imp 1940 1983
imp 1928 1984
imp 1912 1985
all 1986
all 1987
spec 1988 112 1444
spec 1908 5 1989
spec 1818 1 1990
= 1731 5
imp 1992 89
all 1993
imp 1994 89
spec 92 283 1444
subst 1995 283 127 1444 1996
mp 1730 1991 1997
= 7 1737
imp 1999 89
all 2000
imp 2001 89
+ 1742 5
= 979 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
= 113 51
imp 2011 89
all 2012
imp 2013 89
= 112 1
imp 363 2015
imp 635 2016
spec 214 17 1444
spec 2017 51 2018
= 665 1713
imp 2020 89
all 2021
imp 2022 89
+ 1718 112
= 955 2024
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 2023 2029
imp 2030 89
imp 2010 770
imp 1735 2032
= 169 519
imp 2034 89
all 2035
imp 2036 89
* 168 979
s 2038
= 7 2039
imp 2040 89
all 2041
imp 2042 89
* 1 2039
+ 2044 5
= 1830 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2043 2050
imp 2051 89
imp 2052 770
imp 2037 2053
all 2054
spec 2055 112 1444
spec 2033 17 2056
mp 1730 2057 1997
mp 2031 2058 1444
mp 2014 2019 2059
= 0 17
imp 2061 89
= 2 112
imp 2063 89
all 2064
imp 2065 89
spec 1467 17 1468
spec 97 17 1444
mp 2066 2067 2068
= 17 0
subst 191 0 17 1444 1473
mp 2070 1444 2071
intro 2072
mp 2062 2069 2073
mp 493 2060 2074
subst 2010 17 51 2075 1444
mp 1726 1998 2076
mp 1711 2077 1444
mp 1517 2078 1444
mp 1679 1444 1444
intro 2080
intro 2081
mp 1696 2079 2082
intro 2083
dne 2084
subst 1663 283 127 1444 2085
mp 1577 1648 2086
* 6 519
s 2088
= 169 2089
imp 2090 89
all 2091
imp 2092 89
* 1 2089
+ 2094 17
= 690 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
mp 1694 1444 1444
intro 2103
intro 2104
mp 1696 2079 2105
intro 2106
dne 2107
subst 2102 283 127 1444 2108
mp 1125 2087 2109
spec 92 6 1444
subst 1549 6 1 2110 2111
mp 186 1565 2112
= 128 364
imp 2114 89
all 2115
imp 2116 89
+ 364 1
= 2118 512
imp 2119 89
all 2120
imp 2121 89
imp 1780 264
imp 1765 2123
imp 2122 2124
+ 512 1
= 2126 519
imp 2127 89
all 2128
imp 2129 89
imp 1869 204
imp 1854 2131
imp 2130 2132
all 2133
= 113 690
imp 2135 89
all 2136
imp 2137 89
imp 1952 204
imp 1940 2139
imp 2138 2140
all 2141
all 2142
spec 2143 112 1444
spec 2134 5 2144
spec 2125 1 2145
= 128 561
imp 2147 89
all 2148
imp 2149 89
= 2118 563
imp 2151 89
all 2152
imp 2153 89
= 2118 5
imp 2155 89
all 2156
imp 2157 89
imp 1995 2158
imp 2154 2159
= 2126 17
imp 2161 89
all 2162
imp 2163 89
= 2126 5
imp 2165 89
all 2166
imp 2167 89
imp 108 2168
imp 2164 2169
all 2170
spec 125 112 1444
spec 2171 283 2172
spec 2160 127 2173
spec 102 112 1444
mp 2150 2174 2175
mp 1730 2176 1997
mp 2117 2146 2177
mp 1711 2178 1444
mp 1517 2179 1444
mp 204 2113 2180
mp 1540 1541 2181
mp 89 1444 2182
intro 2183
gen 2184
mp 1519 1536 2185
intro 2186
dne 2187
mp 89 1444 2188
intro 2189
gen 2190
mp 1485 1502 2191
intro 2192
dne 2193
intro 2194
dne 2195
mp 191 1444 2196
intro 2197
mp 191 1444 1444
intro 2199
mp 192 2198 2200
intro 2201
dne 2202
intro 2203
intro 2204
intro 2205
intro 2206
intro 2207
intro 2208
intro 2209
intro 2210
intro 2211
gen 2212
gen 2213
gen 2214
gen 2215
gen 2216
gen 2217
gen 2218
gen 2219
gen 2220
mp 1428 1483 2221
intro 2222
* 51 690
s 2224
= 7 2225
imp 2226 89
all 2227
imp 2228 89
* 1 2225
+ 2230 5
= 757 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2229 2236
imp 2237 89
imp 2238 770
imp 493 2239
spec 1224 0 1444
spec 2240 1 2241
mp 225 2242 1444
mp 1382 2243 1444
mp 770 1462 2244
mp 229 2245 1477
mp 1383 1444 2246
intro 2247
= 216 0
imp 2249 89
all 2250
imp 2251 89
spec 181 0 1444
= 216 51
imp 2254 89
all 2255
imp 2256 89
imp 229 229
imp 2257 2258
imp 108 229
imp 225 2260
all 2261
spec 125 51 1444
spec 2262 51 2263
spec 2259 0 2264
spec 220 0 1444
mp 2257 2265 2266
* 866 112
s 2268
= 867 2269
imp 2270 89
all 2271
imp 2272 89
* 1 2269
+ 2274 51
= 127 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
* 866 364
s 2283
= 216 2284
imp 2285 89
all 2286
imp 2287 89
* 1 2284
+ 2289 0
= 512 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2288 2295
imp 2296 89
* 866 512
s 2298
= 216 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 0
= 519 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
* 866 127
s 2313
= 7 2314
imp 2315 89
all 2316
imp 2317 89
* 1 2314
+ 2319 5
= 364 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2318 2325
imp 2326 89
= 8 0
imp 2328 89
all 2329
imp 2330 89
imp 2327 2331
imp 2312 2332
imp 493 2333
* 866 519
s 2335
= 169 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 17
= 690 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
= 7 2284
imp 2350 89
all 2351
imp 2352 89
+ 2289 5
= 512 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2353 2359
imp 2360 89
imp 2361 204
imp 2349 2362
imp 359 2363
all 2364
spec 1366 51 1444
spec 2365 0 2366
spec 2334 51 2367
mp 225 2368 1444
imp 2282 89
imp 2297 2370
= 216 1369
imp 2372 89
all 2373
imp 2374 89
+ 1374 0
= 690 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2375 2381
imp 2382 89
= 216 2225
imp 2384 89
all 2385
imp 2386 89
+ 2230 0
= 757 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2387 2393
imp 2394 89
= 7 718
imp 2396 89
all 2397
imp 2398 89
+ 723 5
= 364 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2399 2405
imp 2406 89
= 840 2314
imp 2408 89
all 2409
imp 2410 89
+ 2319 6
= 364 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
imp 2419 89
imp 2312 2420
imp 2421 89
imp 2407 2422
imp 948 2423
imp 2395 2424
imp 493 2425
* 51 757
s 2427
= 216 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 0
= 785 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
= 169 1369
imp 2442 89
all 2443
imp 2444 89
+ 1374 17
= 690 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2445 2451
imp 2452 89
= 7 1174
imp 2454 89
all 2455
imp 2456 89
+ 1179 5
= 512 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2457 2463
imp 2464 89
= 840 2284
imp 2466 89
all 2467
imp 2468 89
+ 2289 6
= 512 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
imp 2477 89
imp 2349 2478
imp 2479 89
imp 2465 2480
imp 2453 2481
imp 2441 2482
imp 359 2483
all 2484
spec 1310 0 1444
spec 2485 0 2486
spec 2426 0 2487
mp 225 2488 1444
subst 2238 1 0 1444 1444
mp 2383 2489 2490
mp 1187 2491 1444
mp 1202 2492 1444
mp 2297 1444 1444
intro 2494
intro 2495
mp 2371 2493 2496
intro 2497
dne 2498
mp 2297 2369 2499
mp 2282 1444 1444
intro 2501
intro 2502
mp 2371 2493 2503
intro 2504
dne 2505
mp 2282 2500 2506
mp 2252 2267 2507
mp 2252 2253 2508
intro 2509
dne 2510
mp 1383 1444 2511
intro 2512
mp 192 2248 2513
intro 2514
dne 2515
intro 2516
intro 2517
intro 2518
intro 2519
intro 2520
intro 2521
intro 2522
intro 2523
gen 2524
gen 2525
gen 2526
gen 2527
gen 2528
gen 2529
gen 2530
gen 2531
mp 1399 2223 2532
intro 2533
* 561 519
s 2535
= 665 2536
imp 2537 89
all 2538
imp 2539 89
* 1 2536
+ 2541 112
= 690 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2540 2547
imp 2548 89
* 561 364
s 2550
= 7 2551
imp 2552 89
all 2553
imp 2554 89
* 1 2551
+ 2556 5
= 512 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2555 2562
imp 2563 89
= 17 1
imp 2564 2565
imp 2549 2566
spec 1128 5 1444
spec 2567 1 2568
mp 1144 2569 1444
mp 624 2570 1444
intro 2571
intro 2572
intro 2573
gen 2574
gen 2575
gen 2576
gen 2577
gen 2578
gen 2579
gen 2580
mp 1172 2534 2581
intro 2582
* 866 17
= 2584 1
+ 5 5
+ 17 17
= 2587 1
imp 2564 372
imp 2549 2589
imp 1125 360
imp 1110 2591
all 2592
= 113 112
imp 2594 89
all 2595
imp 2596 89
imp 1012 201
imp 1000 2598
all 2599
all 2600
imp 363 2601
* 168 955
s 2603
= 7 2604
imp 2605 89
all 2606
imp 2607 89
* 1 2604
+ 2609 5
= 979 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2608 2615
imp 2616 89
imp 2617 770
imp 750 2618
all 2619
all 2620
* 283 979
s 2622
= 216 2623
imp 2624 89
all 2625
imp 2626 89
* 1 2623
+ 2628 0
= 1830 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2627 2634
imp 2635 89
= 169 1231
imp 2637 89
all 2638
imp 2639 89
+ 1236 17
= 955 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
= 7 1246
imp 2649 89
all 2650
imp 2651 89
+ 1251 5
= 757 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2652 2658
imp 2659 89
* 823 785
s 2661
= 169 2662
imp 2663 89
all 2664
imp 2665 89
* 1 2662
+ 2667 17
= 955 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2666 2673
imp 2674 89
= 840 1273
imp 2676 89
all 2677
imp 2678 89
+ 1278 6
= 757 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2679 2685
imp 2686 89
imp 2687 89
imp 2675 2688
imp 2689 89
imp 2660 2690
imp 2648 2691
imp 2636 2692
imp 778 2693
all 2694
all 2695
all 2696
= 867 2623
imp 2698 89
all 2699
imp 2700 89
+ 2628 51
= 1830 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
= 881 2662
imp 2710 89
all 2711
imp 2712 89
+ 2667 168
= 955 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2713 2719
imp 2720 89
= 7 1273
imp 2722 89
all 2723
imp 2724 89
+ 1278 5
= 757 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
imp 2733 89
imp 2721 2734
imp 2735 89
imp 2660 2736
imp 2648 2737
imp 2709 2738
imp 778 2739
all 2740
all 2741
all 2742
imp 2660 201
imp 2648 2744
all 2745
all 2746
imp 204 2747
all 2748
imp 2743 2749
imp 2697 2750
imp 2621 2751
imp 1187 2752
imp 2383 2753
= 519 739
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 737 2759
imp 2760 89
imp 750 2053
all 2762
all 2763
= 216 1914
imp 2765 89
all 2766
imp 2767 89
+ 1920 0
= 1919 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
= 785 815
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 813 2781
imp 2782 89
= 169 1954
imp 2784 89
all 2785
imp 2786 89
+ 1959 17
= 979 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2787 2793
imp 2794 89
= 785 848
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 846 2800
imp 2801 89
imp 2802 89
imp 2795 2803
imp 2804 89
imp 2783 2805
imp 1940 2806
imp 2776 2807
imp 778 2808
all 2809
all 2810
all 2811
= 785 898
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 897 2817
imp 2818 89
imp 2819 89
imp 1967 2820
imp 2821 89
imp 2783 2822
imp 1940 2823
imp 1928 2824
imp 778 2825
all 2826
all 2827
all 2828
imp 2783 201
imp 1940 2830
all 2831
all 2832
imp 204 2833
all 2834
imp 2829 2835
imp 2812 2836
imp 2764 2837
imp 2761 2838
imp 2395 2839
all 2840
* 168 1830
s 2842
= 7 2843
imp 2844 89
all 2845
imp 2846 89
* 1 2843
+ 2848 5
= 1919 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 2847 2854
imp 2855 89
imp 2856 770
imp 750 2857
all 2858
all 2859
* 283 1919
s 2861
= 216 2862
imp 2863 89
all 2864
imp 2865 89
v n15
* 1 2862
+ 2868 0
= 2867 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2866 2874
imp 2875 89
= 169 2623
imp 2877 89
all 2878
imp 2879 89
+ 2628 17
= 1830 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2880 2886
imp 2887 89
* 823 979
s 2889
= 169 2890
imp 2891 89
all 2892
imp 2893 89
* 1 2890
+ 2895 17
= 1830 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2894 2901
imp 2902 89
imp 2903 856
imp 2904 89
imp 822 2905
imp 2888 2906
imp 2876 2907
imp 778 2908
all 2909
all 2910
all 2911
= 867 2862
imp 2913 89
all 2914
imp 2915 89
+ 2868 51
= 2867 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2916 2922
imp 2923 89
= 881 2890
imp 2925 89
all 2926
imp 2927 89
+ 2895 168
= 1830 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2928 2934
imp 2935 89
imp 2936 906
imp 2937 89
imp 822 2938
imp 2888 2939
imp 2924 2940
imp 778 2941
all 2942
all 2943
all 2944
imp 2888 916
all 2946
all 2947
imp 204 2948
all 2949
imp 2945 2950
imp 2912 2951
imp 2860 2952
imp 746 2953
imp 2441 2954
all 2955
all 2956
= 955 724
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 722 2962
imp 2963 89
* 168 1919
s 2965
= 7 2966
imp 2967 89
all 2968
imp 2969 89
* 1 2966
+ 2971 5
= 2867 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2970 2977
imp 2978 89
imp 2979 770
imp 750 2980
all 2981
all 2982
* 283 2867
s 2984
= 216 2985
imp 2986 89
all 2987
imp 2988 89
v n16
* 1 2985
+ 2991 0
= 2990 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2989 2997
imp 2998 89
= 1919 802
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 800 3004
imp 3005 89
= 1919 831
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 829 3011
imp 3012 89
imp 3013 856
imp 3014 89
imp 822 3015
imp 3006 3016
imp 2999 3017
imp 778 3018
all 3019
all 3020
all 3021
= 867 2985
imp 3023 89
all 3024
imp 3025 89
+ 2991 51
= 2990 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3026 3032
imp 3033 89
= 1919 886
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 885 3039
imp 3040 89
imp 3041 906
imp 3042 89
imp 822 3043
imp 3006 3044
imp 3034 3045
imp 778 3046
all 3047
all 3048
all 3049
imp 3006 916
all 3051
all 3052
imp 204 3053
all 3054
imp 3050 3055
imp 3022 3056
imp 2983 3057
imp 746 3058
imp 2964 3059
all 3060
all 3061
all 3062
* 168 2867
s 3064
= 7 3065
imp 3066 89
all 3067
imp 3068 89
* 1 3065
+ 3070 5
= 2990 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
imp 3078 770
imp 750 3079
all 3080
all 3081
* 283 2990
s 3083
= 216 3084
imp 3085 89
all 3086
imp 3087 89
v n17
* 1 3084
+ 3090 0
= 3089 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3088 3096
imp 3097 89
imp 3098 860
imp 778 3099
all 3100
all 3101
all 3102
= 867 3084
imp 3104 89
all 3105
imp 3106 89
+ 3090 51
= 3089 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 3115 910
imp 778 3116
all 3117
all 3118
all 3119
imp 3120 921
imp 3103 3121
imp 3082 3122
imp 746 3123
imp 731 3124
all 3125
all 3126
all 3127
all 3128
= 3089 759
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 756 3134
imp 3135 89
imp 3136 770
imp 750 3137
all 3138
all 3139
v n18
= 3141 787
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 784 3146
imp 3147 89
imp 3148 860
imp 778 3149
all 3150
all 3151
all 3152
= 3141 872
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 871 3158
imp 3159 89
imp 3160 910
imp 778 3161
all 3162
all 3163
all 3164
imp 3165 921
imp 3153 3166
imp 3140 3167
imp 746 3168
imp 731 3169
all 3170
all 3171
all 3172
all 3173
all 3174
spec 932 690 1444
spec 3175 519 3176
spec 3129 512 3177
spec 3063 364 3178
spec 2957 127 3179
spec 2841 112 3180
spec 2754 17 3181
mp 948 3182 1444
mp 731 3183 1444
mp 968 3184 1444
mp 1049 3185 1444
mp 1095 3186 1444
spec 2602 17 3187
spec 92 17 1444
mp 2597 3188 3189
spec 2593 5 3190
spec 2590 1 3191
mp 1144 3192 1444
mp 624 3193 1444
+ 1 1
= 3195 13
= 1 17
refl 5
law 3198
subst 3197 5 1 2571 3199
refl 3195
law 3201
subst 3196 1 5 3200 3202
subst 2588 8 17 3194 3203
+ 51 51
* 3205 5
* 3205 17
= 3207 1
* 51 5
+ 3209 3209
+ 732 732
= 3211 1
+ 5 3209
+ 17 732
= 3214 25
spec 56 5 1444
refl 3213
law 3217
subst 3215 3209 5 3216 3218
+ 1 732
= 3211 3220
refl 3210
law 3222
subst 3221 3209 5 3216 3223
subst 3212 3213 2586 3219 3224
* 3205 1
+ 55 55
= 3226 3227
+ 51 5
* 3229 1
+ 55 59
= 3230 3231
all 3232
spec 80 51 1444
spec 3233 51 3234
spec 3228 5 3235
subst 3208 3210 2586 3225 3236
* 1 17
= 2584 3238
= 1 3205
= 3205 1
+ 51 0
s 3242
= 3243 193
add0 51
law 3245
refl 3243
law 3247
subst 3244 3242 51 3246 3248
addS 51 0
law 3250
subst 3241 3243 866 3249 3251
refl 3205
law 3253
subst 3240 3205 866 3252 3254
refl 1145
law 3256
subst 3239 866 3205 3255 3257
subst 2585 3206 2586 3237 3258
subst 2585 2586 17 3204 3259
intro 3260
intro 3261
intro 3262
intro 3263
intro 3264
intro 3265
intro 3266
intro 3267
gen 3268
gen 3269
gen 3270
gen 3271
gen 3272
gen 3273
gen 3274
gen 3275
gen 3276
mp 1163 2583 3277
intro 3278
= 8 168
imp 905 3280
imp 838 3281
all 3282
all 3283
imp 379 3284
imp 920 3285
all 3286
= 169 935
imp 3288 89
all 3289
imp 3290 89
+ 940 17
= 519 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3291 3297
imp 3298 89
imp 2407 2328
imp 3299 3300
all 3301
all 3302
imp 97 3303
ind 920
= 13 0
= 665 1369
imp 3307 89
all 3308
imp 3309 89
+ 1374 112
= 690 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3310 3316
imp 3317 89
imp 1382 2565
imp 3318 3319
= 169 2225
imp 3321 89
all 3322
imp 3323 89
+ 2230 17
= 757 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 2238 104
imp 3332 3333
all 3334
imp 1952 104
imp 1000 3336
all 3337
all 3338
= 955 462
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 460 3344
imp 3345 89
= 955 617
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 616 3351
imp 3352 89
imp 3353 104
imp 3346 3354
all 3355
all 3356
all 3357
spec 630 512 1444
spec 3358 364 3359
spec 3339 0 3360
spec 3335 5 3361
spec 3320 0 3362
mp 3299 3363 1444
mp 948 3364 1444
subst 3197 5 0 3365 3199
= 2 0
= 1 5
= 169 1174
imp 3369 89
all 3370
imp 3371 89
+ 1179 17
= 512 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3372 3378
imp 3379 89
imp 2465 104
imp 3380 3381
= 7 935
imp 3383 89
all 3384
imp 3385 89
+ 940 5
= 519 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 3394 104
imp 3299 3395
all 3396
imp 1012 104
imp 809 3398
all 3399
all 3400
= 757 462
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 460 3406
imp 3407 89
= 757 617
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 616 3413
imp 3414 89
imp 3415 104
imp 3408 3416
all 3417
all 3418
all 3419
spec 630 127 1444
spec 3420 112 3421
spec 3401 0 3422
spec 3397 1 3423
spec 3382 0 3424
mp 2407 3425 1444
mp 731 3426 1444
refl 1
law 3428
subst 3368 1 0 3427 3429
add0 0
law 3431
subst 3367 0 1 3430 3432
subst 3306 0 5 3366 3433
intro 3434
intro 3435
gen 3436
gen 3437
intro 3438
mp 3304 3305 3439
= 7 1713
imp 3441 89
all 3442
imp 3443 89
+ 1718 5
= 955 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3444 3450
imp 3451 89
imp 3452 89
all 3453
imp 2617 89
all 3455
imp 3456 89
= 1830 318
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 307 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
all 3467
spec 335 757 1444
spec 3468 690 3469
spec 3457 17 3470
= 18 283
= 7 1752
imp 3473 89
all 3474
imp 3475 89
+ 1757 5
= 785 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3476 3482
imp 3483 89
imp 3484 89
all 3485
imp 964 89
all 3487
imp 3488 89
= 979 318
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 307 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
all 3499
spec 335 690 1444
spec 3500 519 3501
spec 3489 112 3502
+ 112 17
= 3504 561
imp 1869 89
all 3506
imp 1221 89
all 3508
imp 3509 89
= 955 318
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 307 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
all 3520
spec 335 519 1444
spec 3521 512 3522
spec 3510 127 3523
+ 127 112
= 3525 563
imp 2070 89
+ 1 127
= 3528 1579
= 1 364
= 1731 1872
imp 3531 89
all 3532
imp 3533 89
+ 1877 364
= 955 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3534 3540
imp 3541 89
s 1613
* 3543 955
s 3544
= 1819 3545
imp 3546 89
all 3547
imp 3548 89
* 1 3545
+ 3550 512
= 979 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3549 3556
imp 3557 89
= 7 3545
imp 3559 89
all 3560
imp 3561 89
+ 3550 5
= 979 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3562 3568
imp 3569 89
= 364 1
imp 3570 3571
imp 3558 3572
s 690
s 3574
* 3575 979
s 3576
= 169 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 17
= 1830 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
= 7 3577
imp 3591 89
all 3592
imp 3593 89
+ 3582 5
= 1830 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3594 3600
imp 3601 89
imp 3602 104
imp 3590 3603
all 3604
= 169 1914
imp 3606 89
all 3607
imp 3608 89
+ 1920 17
= 1919 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
= 7 1914
imp 3618 89
all 3619
imp 3620 89
+ 1920 5
= 1919 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3621 3627
imp 3628 89
imp 3629 104
imp 3617 3630
all 3631
all 3632
= 2867 462
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 460 3638
imp 3639 89
= 2867 617
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 616 3645
imp 3646 89
imp 3647 104
imp 3640 3648
all 3649
all 3650
all 3651
spec 630 785 1444
spec 3652 757 3653
spec 3633 563 3654
spec 3605 127 3655
spec 3573 6 3656
mp 3542 3657 1444
+ 1613 1
= 3659 690
imp 3660 89
all 3661
imp 3662 89
* 1613 1830
s 3664
= 867 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 51
= 1919 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
* 1613 955
s 3679
= 665 3680
imp 3681 89
all 3682
imp 3683 89
* 1 3680
+ 3685 112
= 979 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3684 3691
imp 3692 89
* 1613 757
s 3694
= 7 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 5
= 785 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
= 1578 3545
imp 3709 89
all 3710
imp 3711 89
+ 3550 283
= 979 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3712 3718
imp 3719 89
* 3543 757
s 3721
= 7 3722
imp 3723 89
all 3724
imp 3725 89
* 1 3722
+ 3727 5
= 785 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3726 3733
imp 3734 89
imp 3735 89
imp 3720 3736
imp 3737 89
imp 3708 3738
imp 3693 3739
imp 3678 3740
imp 3663 3741
+ 3574 1
= 3743 757
imp 3744 89
all 3745
imp 3746 89
* 3574 1919
s 3748
= 867 3749
imp 3750 89
all 3751
imp 3752 89
* 1 3749
+ 3754 51
= 2867 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3753 3760
imp 3761 89
* 3574 979
s 3763
= 169 3764
imp 3765 89
all 3766
imp 3767 89
* 1 3764
+ 3769 17
= 1830 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3768 3775
imp 3776 89
* 3574 785
s 3778
= 7 3779
imp 3780 89
all 3781
imp 3782 89
* 1 3779
+ 3784 5
= 955 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3783 3790
imp 3791 89
= 881 3577
imp 3793 89
all 3794
imp 3795 89
+ 3582 168
= 1830 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3796 3802
imp 3803 89
* 3575 785
s 3805
= 7 3806
imp 3807 89
all 3808
imp 3809 89
* 1 3806
+ 3811 5
= 955 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3810 3817
imp 3818 89
imp 3819 89
imp 3804 3820
imp 3821 89
imp 3792 3822
imp 3777 3823
imp 3762 3824
imp 3747 3825
all 3826
= 665 785
imp 3828 89
all 3829
imp 3830 89
= 7 974
imp 3832 89
all 3833
imp 3834 89
+ 980 5
= 979 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3835 3841
imp 3842 89
* 823 1830
s 3844
= 881 3845
imp 3846 89
all 3847
imp 3848 89
* 1 3845
+ 3850 168
= 1919 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3849 3856
imp 3857 89
= 7 1954
imp 3859 89
all 3860
imp 3861 89
+ 1959 5
= 979 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3862 3868
imp 3869 89
imp 3870 89
imp 3858 3871
imp 3872 89
imp 3843 3873
imp 3617 3874
imp 3034 3875
imp 3831 3876
all 3877
all 3878
spec 3879 364 1444
spec 3827 5 3880
spec 3742 1 3881
mp 1823 3882 1444
= 7 3665
imp 3884 89
all 3885
imp 3886 89
+ 3670 5
= 1919 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3887 3893
imp 3894 89
= 665 1825
imp 3896 89
all 3897
imp 3898 89
+ 1831 112
= 1830 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3899 3905
imp 3906 89
imp 3895 770
imp 3663 3908
= 169 757
imp 3910 89
all 3911
imp 3912 89
imp 3913 2980
all 3914
spec 3915 364 1444
spec 3909 17 3916
mp 1823 3917 1444
mp 3907 3918 1444
mp 2014 2019 3919
mp 493 3920 2074
subst 3895 17 51 3921 1444
mp 1839 3883 3922
mp 1854 3923 1444
mp 1869 3924 1444
mp 1885 1444 1444
intro 3926
intro 3927
mp 1902 3925 3928
intro 3929
dne 3930
mp 1885 3658 3931
refl 127
law 3933
subst 3530 127 6 3932 3934
= 169 1579
= 1 127
= 562 1887
imp 3938 89
all 3939
imp 3940 89
+ 1892 127
= 757 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3941 3947
imp 3948 89
= 1731 3722
imp 3950 89
all 3951
imp 3952 89
+ 3727 364
= 785 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3953 3959
imp 3960 89
= 127 1
imp 3735 3962
imp 3961 3963
= 169 3806
imp 3965 89
all 3966
imp 3967 89
+ 3811 17
= 955 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3968 3974
imp 3975 89
imp 3819 104
imp 3976 3977
all 3978
imp 3843 104
imp 1940 3980
all 3981
all 3982
= 1830 462
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 460 3988
imp 3989 89
= 1830 617
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 616 3995
imp 3996 89
imp 3997 104
imp 3990 3998
all 3999
all 4000
all 4001
spec 630 690 1444
spec 4002 519 4003
spec 3983 563 4004
spec 3979 112 4005
spec 3964 1 4006
mp 3949 4007 1444
mp 1900 1444 1444
intro 4009
intro 4010
mp 1902 3925 4011
intro 4012
dne 4013
mp 1900 4008 4014
refl 112
law 4016
subst 3937 112 1 4015 4017
+ 168 5
= 4019 1
= 193 1579
= 1 18
= 25 512
imp 3708 4023
imp 3693 4024
= 8 519
imp 3792 4026
imp 3777 4027
all 4028
= 2126 1579
imp 4030 89
all 4031
imp 4032 89
+ 519 1
= 4034 1613
imp 4035 89
all 4036
imp 4037 89
= 3659 5
imp 4039 89
all 4040
imp 4041 89
= 4034 5
imp 4043 89
all 4044
imp 4045 89
imp 4042 4046
imp 4038 4047
+ 690 1
= 4049 17
imp 4050 89
all 4051
imp 4052 89
= 4049 5
imp 4054 89
all 4055
imp 4056 89
imp 108 4057
imp 4053 4058
all 4059
spec 125 364 1444
spec 4060 563 4061
spec 4048 512 4062
spec 102 364 1444
mp 4033 4063 4064
mp 1823 4065 1444
mp 2130 1444 4066
spec 4029 5 4067
spec 4025 1 4068
mp 1854 4069 1444
mp 1869 4070 1444
refl 8
law 4072
subst 4022 8 364 4071 4073
refl 563
law 4075
subst 4021 364 8 4074 4076
+ 51 13
s 18
= 1 4079
= 4079 1
+ 13 51
+ 5 17
+ 4083 51
= 4084 1
+ 1 3229
+ 5 216
+ 51 8
= 4087 4088
spec 34 1 1444
spec 33 51 4090
spec 4089 5 4091
+ 5 51
+ 1 4093
+ 17 51
+ 5 4095
= 4096 8
= 25 42
spec 15 5 1444
spec 4098 51 4099
refl 4094
law 4101
subst 4097 4093 3229 4100 4102
+ 4083 1
= 4104 31
spec 23 1 1444
spec 22 5 4106
spec 4105 51 4107
subst 4085 4094 4086 4103 4108
subst 4085 4086 4078 4092 4109
s 13
= 1 4084
+ 13 0
s 4113
+ 4083 0
s 4115
= 4116 193
add0 13
law 4118
refl 4114
law 4120
subst 4117 4113 13 4119 4121
addS 13 0
law 4123
subst 4085 4114 4111 4122 4124
refl 4082
law 4126
subst 4112 4082 4111 4125 4127
= 4079 193
spec 4098 1 4099
refl 9
law 4131
subst 4129 8 13 4130 4132
subst 4081 4111 4082 4128 4133
subst 4081 4082 4078 4110 4134
subst 4080 9 4078 4135 4132
+ 3229 1
+ 51 17
+ 4138 5
= 4139 1
+ 51 18
= 4141 216
refl 4088
law 4143
subst 4142 8 13 4130 4144
+ 4138 1
+ 51 25
= 4146 4147
= 4137 4088
all 4149
spec 23 51 1444
spec 4150 5 4151
spec 4148 1 4152
subst 4140 4088 4078 4145 4153
= 4019 13
= 1 4095
= 4095 1
+ 5 0
s 4158
+ 17 0
s 4160
= 4161 193
add0 5
law 4163
refl 4159
law 4165
subst 4162 4158 5 4164 4166
addS 5 0
law 4168
subst 4157 4159 6 4167 4169
refl 4093
law 4171
subst 4156 4093 6 4170 4172
subst 1610 4093 3229 4100 4173
refl 7
law 4175
subst 4155 6 3229 4174 4176
subst 4020 4137 4078 4154 4177
subst 4020 4078 9 4136 4178
subst 4020 9 563 4077 4179
subst 3936 1 112 4018 4180
subst 3529 6 127 3935 4181
mp 3526 1444 4182
intro 4183
= 169 1872
imp 4185 89
all 4186
imp 4187 89
+ 1877 17
= 955 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4188 4194
imp 4195 89
spec 3573 5 3656
mp 3542 4197 1444
= 840 1887
imp 4199 89
all 4200
imp 4201 89
+ 1892 6
= 757 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4202 4208
imp 4209 89
imp 4210 89
imp 4196 4211
= 216 1825
imp 4213 89
all 4214
imp 4215 89
+ 1831 0
= 1830 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
= 216 3665
imp 4225 89
all 4226
imp 4227 89
+ 3670 0
= 1919 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4228 4234
imp 4235 89
= 665 3545
imp 4237 89
all 4238
imp 4239 89
+ 3550 112
= 979 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4240 4246
imp 4247 89
= 840 3722
imp 4249 89
all 4250
imp 4251 89
+ 3727 6
= 785 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4252 4258
imp 4259 89
imp 4260 89
imp 4248 4261
imp 4262 89
imp 3708 4263
imp 3693 4264
imp 4236 4265
imp 3663 4266
= 216 3749
imp 4268 89
all 4269
imp 4270 89
+ 3754 0
= 2867 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4271 4277
imp 4278 89
= 840 3806
imp 4280 89
all 4281
imp 4282 89
+ 3811 6
= 955 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4283 4289
imp 4290 89
imp 4291 89
imp 3590 4292
imp 4293 89
imp 3792 4294
imp 3777 4295
imp 4279 4296
imp 3747 4297
all 4298
= 169 3845
imp 4300 89
all 4301
imp 4302 89
+ 3850 17
= 1919 4304
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 4303 4309
imp 4310 89
= 840 1954
imp 4312 89
all 4313
imp 4314 89
+ 1959 6
= 979 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4315 4321
imp 4322 89
imp 4323 89
imp 4311 4324
imp 4325 89
imp 3843 4326
imp 3617 4327
imp 2999 4328
imp 3831 4329
all 4330
all 4331
spec 4332 364 1444
spec 4299 5 4333
spec 4267 1 4334
mp 1823 4335 1444
subst 3895 17 0 1444 1444
mp 4224 4336 4337
mp 1854 4338 1444
mp 1869 4339 1444
mp 4196 1444 1444
intro 4341
intro 4342
mp 4212 4340 4343
intro 4344
dne 4345
mp 4196 4198 4346
subst 3530 127 5 4347 3934
= 25 1579
spec 3964 193 4006
mp 3949 4350 1444
mp 4210 1444 1444
intro 4352
intro 4353
mp 4212 4340 4354
intro 4355
dne 4356
mp 4210 4351 4357
subst 3937 112 193 4358 4017
+ 17 6
= 4360 1
+ 17 3229
= 4362 1
+ 17 216
= 4364 4147
+ 112 8
+ 5 113
= 4366 4367
all 4368
spec 34 5 1444
spec 4369 51 4370
spec 4365 1 4371
subst 4363 4088 4078 4145 4372
= 4360 25
= 6 1
+ 1 51
spec 15 1 1444
spec 14 51 4377
= 1 4093
= 4093 1
+ 1 0
s 4381
= 4159 193
add0 1
law 4384
refl 4382
law 4386
subst 4383 4381 1 4385 4387
addS 1 0
law 4389
subst 4380 4382 193 4388 4390
refl 4376
law 4392
subst 4379 4376 193 4391 4393
subst 4375 4376 216 4378 4394
+ 5 193
refl 4396
law 4397
subst 4374 193 216 4395 4398
subst 4361 4087 4078 4373 4399
subst 4361 4078 9 4136 4400
subst 4361 9 563 4077 4401
subst 4349 193 112 4359 4402
subst 3529 5 127 4348 4403
mp 3526 1444 4404
intro 4405
mp 3527 4184 4406
intro 4407
dne 4408
mp 3526 1444 4409
intro 4410
gen 4411
mp 3507 3524 4412
intro 4413
dne 4414
mp 3505 1444 4415
intro 4416
gen 4417
mp 3486 3503 4418
intro 4419
dne 4420
mp 3472 1444 4421
intro 4422
gen 4423
mp 3454 3471 4424
intro 4425
dne 4426
intro 4427
intro 4428
gen 4429
gen 4430
intro 4431
intro 4432
gen 4433
mp 3287 3440 4434
intro 4435
intro 4436
intro 4437
intro 4438
intro 4439
gen 4440
gen 4441
gen 4442
gen 4443
gen 4444
gen 4445
gen 4446
mp 933 3279 4447
intro 4448
imp 363 268
imp 229 4450
all 4451
+ 364 17
+ 4453 1
= 4454 5
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
imp 4461 89
imp 229 4462
imp 4463 89
imp 4464 89
all 4465
+ 512 112
+ 4467 1
= 4468 5
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 271 4473
imp 4474 89
imp 4475 89
imp 229 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
spec 281 113 1444
spec 4481 5 4482
* 563 5
s 4484
= 562 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 127
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
imp 766 325
imp 2037 4499
all 4500
all 4501
imp 4502 89
imp 4498 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 699 650
imp 683 4512
all 4513
all 4514
imp 4515 89
all 4516
= 8 364
imp 4518 89
all 4519
imp 4520 89
imp 4521 268
imp 229 4522
all 4523
imp 766 650
imp 2037 4525
all 4526
all 4527
imp 4528 89
all 4529
imp 4530 89
imp 2168 4531
imp 4524 4532
imp 229 4533
imp 1221 650
imp 511 4535
all 4536
all 4537
imp 4538 89
all 4539
imp 4540 89
imp 4046 4541
imp 271 4542
imp 229 4543
all 4544
= 955 521
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 518 4550
imp 4551 89
imp 4552 650
imp 511 4553
all 4554
all 4555
imp 4556 89
all 4557
imp 4558 89
imp 4057 4559
imp 271 4560
imp 229 4561
all 4562
all 4563
spec 663 127 1444
spec 4564 112 4565
spec 4545 17 4566
spec 4534 1 4567
mp 229 4568 1444
mp 4452 4569 1444
= 2118 4453
imp 4571 89
all 4572
imp 4573 89
= 2126 4467
imp 4575 89
all 4576
imp 4577 89
imp 4472 2168
imp 4578 4579
= 4034 17
imp 4581 89
all 4582
imp 4583 89
imp 108 4046
imp 4584 4585
all 4586
+ 127 5
spec 125 127 1444
spec 4587 4588 4589
spec 4580 1 4590
= 4588 4588
spec 4572 5 1444
refl 4588
law 4594
mp 4592 4593 4595
intro 4596
mp 4574 4591 4597
mp 4458 4598 1444
mp 2158 4570 4599
* 1579 5
s 4601
= 1731 4602
imp 4603 89
all 4604
imp 4605 89
* 1 4602
+ 4607 364
= 17 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4606 4613
imp 4614 89
= 169 690
imp 4616 89
all 4617
imp 4618 89
imp 1221 325
imp 4619 4620
all 4621
all 4622
imp 4623 89
imp 4615 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
* 563 112
s 4633
= 562 4634
imp 4635 89
all 4636
imp 4637 89
* 1 4634
+ 4639 127
= 5 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4638 4645
imp 4646 89
= 7 381
imp 4648 89
all 4649
imp 4650 89
* 1 381
+ 4652 5
= 127 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4651 4658
imp 4659 89
= 112 4653
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4651 4665
imp 4666 89
imp 4660 4667
imp 2037 4668
all 4669
all 4670
imp 4671 89
imp 4647 4672
imp 4673 89
imp 4674 89
all 4675
imp 4521 416
imp 229 4677
all 4678
= 8 512
imp 4680 89
all 4681
imp 4682 89
imp 4683 497
imp 229 4684
all 4685
* 1579 127
s 4687
= 169 4688
imp 4689 89
all 4690
imp 4691 89
* 1 4688
+ 4693 17
= 5 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4692 4699
imp 4700 89
= 364 521
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 518 4706
imp 4707 89
imp 4708 535
imp 4619 4709
all 4710
all 4711
imp 4712 89
imp 4701 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 264 4718
imp 4686 4719
imp 493 4720
imp 264 368
imp 229 4722
all 4723
= 169 384
imp 4725 89
all 4726
imp 4727 89
+ 814 17
= 5 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4728 4734
imp 4735 89
= 512 692
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 689 4741
imp 4742 89
= 112 692
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 689 4748
imp 4749 89
imp 4743 4750
imp 511 4751
all 4752
all 4753
imp 4754 89
imp 4736 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 363 4760
imp 4724 4761
imp 359 4762
all 4763
spec 551 1 1444
spec 550 5 4765
spec 4764 112 4766
spec 4721 17 4767
mp 225 4768 1444
mp 4679 4769 1444
= 4468 17
imp 4771 89
all 4772
imp 4773 89
= 113 4467
imp 4775 89
all 4776
imp 4777 89
+ 519 127
= 128 4779
imp 4780 89
all 4781
imp 4782 89
+ 4779 1
= 4784 5
imp 4785 89
all 4786
imp 4787 89
imp 4788 635
imp 4783 4789
= 2118 17
imp 4791 89
all 4792
imp 4793 89
imp 108 2158
imp 4794 4795
all 4796
spec 125 17 1444
spec 4797 4453 4798
spec 4790 5 4799
+ 17 364
= 4801 4453
spec 4776 364 1444
+ 1 112
= 113 4804
spec 15 17 1444
spec 4805 364 4806
mp 4802 4803 4807
intro 4808
mp 4778 4800 4809
mp 4774 4810 1444
mp 117 4770 4811
* 1613 5
s 4813
= 1819 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 512
= 17 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
imp 964 325
imp 3913 4828
all 4829
all 4830
imp 4831 89
imp 4827 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
spec 4838 1 1444
imp 766 4667
imp 2037 4842
all 4843
all 4844
imp 4845 89
imp 4647 4846
imp 4847 89
spec 4627 17 1444
mp 4647 1444 1444
= 364 1264
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 1263 4855
imp 4856 89
= 127 1264
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 1263 4862
imp 4863 89
imp 4857 4864
imp 1912 4865
= 364 692
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 689 4871
imp 4872 89
imp 4743 4873
imp 3913 4874
all 4875
spec 4876 5 1444
spec 4866 1 4877
mp 2037 4878 1444
imp 1952 4857
imp 1912 4880
imp 964 4743
imp 3913 4882
all 4883
spec 4884 5 1444
spec 4881 1 4885
mp 2037 4886 1444
mp 766 4887 1444
mp 4660 4879 4888
intro 4889
intro 4890
gen 4891
gen 4892
mp 4845 4850 4893
intro 4894
mp 4848 4849 4895
intro 4896
mp 4629 4841 4897
intro 4898
intro 4899
mp 4671 1444 1444
intro 4901
intro 4902
mp 4673 1444 4903
intro 4904
dne 4905
mp 4671 4900 4906
intro 4907
intro 4850
intro 4909
mp 4673 1444 4910
intro 4911
dne 4912
mp 4647 4908 4913
intro 4914
mp 4674 4915 1444
mp 4840 1444 4916
intro 4917
gen 4918
mp 4676 4812 4919
intro 4920
dne 4921
mp 4632 1444 4922
intro 4923
gen 4924
mp 4517 4600 4925
intro 4926
dne 4927
intro 4928
mp 4458 1444 1444
intro 4930
intro 4931
mp 4460 1444 4932
intro 4933
dne 4934
mp 4458 4929 4935
intro 4936
mp 4452 1444 1444
intro 4938
intro 4939
mp 4460 1444 4940
intro 4941
dne 4942
mp 4452 4937 4943
intro 4944
mp 4461 1444 1444
intro 4946
intro 4947
mp 4463 1444 4948
intro 4949
dne 4950
mp 4461 4945 4951
intro 4952
mp 229 1444 1444
intro 4954
intro 4955
mp 4463 1444 4956
intro 4957
dne 4958
mp 229 4953 4959
intro 4960
mp 4464 4961 1444
mp 4511 1444 4962
intro 4963
gen 4964
mp 4466 4483 4965
intro 4966
dne 4967
gen 4968
gen 4969
gen 4970
gen 4971
mp 716 4449 4972
intro 4973
imp 699 4667
imp 1206 4975
all 4976
all 4977
imp 4978 89
all 4979
imp 4980 89
imp 264 4981
all 4982
= 25 17
imp 4984 89
all 4985
imp 4986 89
spec 4982 5 1444
spec 92 5 1444
mp 4987 4988 4989
intro 4990
= 169 561
imp 4992 89
all 4993
imp 4994 89
imp 4995 4975
all 4996
all 4997
imp 4998 89
all 4999
imp 5000 89
imp 423 5001
imp 4982 5002
all 5003
= 2 17
imp 5005 89
all 5006
imp 5007 89
= 169 0
imp 5009 89
all 5010
imp 5011 89
imp 5012 651
all 5013
all 5014
imp 5015 89
all 5016
imp 5017 89
imp 5008 5018
ind 4982
= 512 4653
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 4651 5025
imp 5026 89
= 0 318
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 307 5032
imp 5033 89
imp 5027 5034
imp 5012 5035
all 5036
all 5037
spec 5016 0 1444
= 665 0
imp 5040 89
all 5041
imp 5042 89
imp 97 1549
imp 5043 5044
spec 1562 0 1563
spec 5045 5 5046
mp 5012 5047 1444
spec 97 5 1444
mp 5008 5048 5049
mp 1540 1541 5050
intro 5051
dne 5052
intro 5053
intro 5054
gen 5055
gen 5056
mp 5038 5039 5057
intro 5058
intro 5059
mp 5019 5020 5060
mp 264 1444 1444
= 169 563
imp 5063 89
all 5064
imp 5065 89
imp 766 535
imp 5066 5067
all 5068
all 5069
imp 5070 89
all 5071
imp 5072 89
imp 1271 89
all 5074
spec 1522 5 1535
imp 3936 89
all 5077
imp 5078 89
imp 1221 4750
imp 5079 5080
all 5081
all 5082
imp 5083 89
all 5084
imp 5085 89
= 169 2551
imp 5087 89
all 5088
imp 5089 89
+ 2556 17
= 5 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5090 5096
imp 5097 89
imp 4873 4750
imp 683 5099
all 5100
all 5101
imp 5102 89
imp 5098 5103
imp 5104 89
imp 5105 89
all 5106
= 216 364
imp 5108 89
all 5109
imp 5110 89
= 59 512
imp 5112 89
all 5113
imp 5114 89
imp 4521 5115
imp 229 5116
all 5117
= 169 1112
imp 5119 89
all 5120
imp 5121 89
+ 1117 17
= 5 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 5122 5128
imp 5129 89
= 512 759
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 756 5135
imp 5136 89
= 112 759
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 756 5142
imp 5143 89
imp 5137 5144
imp 2037 5145
all 5146
all 5147
imp 5148 89
imp 5130 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 4521 5154
imp 5118 5155
imp 5111 5156
= 216 512
imp 5158 89
all 5159
imp 5160 89
= 59 519
imp 5162 89
all 5163
imp 5164 89
imp 264 5165
imp 229 5166
all 5167
= 5 802
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 800 5173
imp 5174 89
= 519 1214
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 1212 5180
imp 5181 89
= 112 1214
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 1212 5187
imp 5188 89
imp 5182 5189
imp 511 5190
all 5191
all 5192
imp 5193 89
imp 5175 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 4683 5199
imp 5168 5200
imp 5161 5201
all 5202
= 690 521
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 518 5208
imp 5209 89
imp 5210 535
imp 511 5211
all 5212
all 5213
imp 5214 89
imp 507 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 264 5220
imp 500 5221
imp 493 5222
all 5223
all 5224
spec 551 5 1444
spec 5225 112 5226
spec 5203 17 5227
spec 5157 1 5228
mp 359 5229 1444
imp 4026 89
all 5231
imp 5232 89
imp 5233 5115
imp 229 5234
spec 5235 1 1444
mp 229 5236 1444
= 128 512
imp 5238 89
all 5239
imp 5240 89
= 25 364
imp 5242 89
all 5243
imp 5244 89
imp 2158 108
imp 5245 5246
spec 125 1 1444
spec 124 112 5248
spec 5247 364 5249
mp 363 5250 1444
mp 5241 5251 1444
mp 4683 5237 5252
intro 5253
intro 5254
gen 5255
mp 371 5230 5256
= 4034 127
imp 5258 89
all 5259
imp 5260 89
= 25 690
imp 5262 89
all 5263
imp 5264 89
imp 4057 108
imp 5265 5266
spec 124 512 5248
spec 5267 112 5268
= 7 2536
imp 5270 89
all 5271
imp 5272 89
+ 2541 5
= 690 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
= 8 690
imp 5282 89
all 5283
imp 5284 89
imp 5281 5285
= 8 757
imp 5287 89
all 5288
imp 5289 89
imp 766 5290
all 5291
= 8 785
imp 5293 89
all 5294
imp 5295 89
imp 1495 5296
all 5297
all 5298
spec 556 512 1444
spec 5299 364 5300
spec 5292 17 5301
spec 5286 1 5302
mp 1271 5303 1444
mp 5233 5269 5304
mp 5261 5305 1444
mp 363 5257 5306
= 169 1613
imp 5308 89
all 5309
imp 5310 89
imp 964 5144
imp 5311 5312
all 5313
all 5314
imp 5315 89
all 5316
imp 5317 89
spec 5316 1 1444
= 5 364
imp 5320 89
= 665 519
imp 5322 89
all 5323
imp 5324 89
= 512 2653
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 2652 5330
imp 5331 89
= 127 2653
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 2652 5337
imp 5338 89
imp 5332 5339
imp 5325 5340
= 364 1214
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 1212 5346
imp 5347 89
imp 5182 5348
imp 4619 5349
all 5350
spec 5351 5 1444
spec 5341 1 5352
mp 683 5353 1444
= 7 1231
imp 5355 89
all 5356
imp 5357 89
+ 1236 5
= 955 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5358 5364
imp 5365 89
imp 5366 5332
imp 5325 5367
imp 2617 5182
imp 4619 5369
all 5370
spec 5371 5 1444
spec 5368 1 5372
mp 683 5373 1444
mp 1221 5374 1444
mp 4873 5354 5375
intro 5376
imp 4023 89
all 5378
imp 5379 89
imp 2565 89
imp 5381 1549
imp 121 5382
spec 210 5 1444
spec 5383 364 5384
= 665 6
imp 5386 89
all 5387
imp 5388 89
imp 5389 121
spec 252 5 1444
spec 5390 364 5391
mp 5079 5392 1444
mp 5380 5385 5393
mp 5321 5394 1444
mp 683 5377 5395
mp 4750 1444 5396
intro 5397
* 6 690
s 5399
= 169 5400
imp 5401 89
all 5402
imp 5403 89
* 1 5400
+ 5405 17
= 127 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5404 5411
imp 5412 89
subst 3197 5 364 1444 3199
= 7 1581
imp 5415 89
all 5416
imp 5417 89
+ 1586 5
= 785 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5418 5424
imp 5425 89
= 127 1636
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 1634 5431
imp 5432 89
= 562 1581
imp 5434 89
all 5435
imp 5436 89
+ 1586 127
= 785 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5437 5443
imp 5444 89
= 1731 1615
imp 5446 89
all 5447
imp 5448 89
+ 1620 364
= 955 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5449 5455
imp 5456 89
= 7 1615
imp 5458 89
all 5459
imp 5460 89
+ 1620 5
= 955 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5461 5467
imp 5468 89
imp 5469 3962
imp 5457 5470
* 3574 955
s 5472
= 169 5473
imp 5474 89
all 5475
imp 5476 89
* 1 5473
+ 5478 17
= 979 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 5477 5484
imp 5485 89
= 7 5473
imp 5487 89
all 5488
imp 5489 89
+ 5478 5
= 979 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5490 5496
imp 5497 89
imp 5498 104
imp 5486 5499
all 5500
= 7 2623
imp 5502 89
all 5503
imp 5504 89
+ 2628 5
= 1830 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5505 5511
imp 5512 89
imp 5513 104
imp 2888 5514
all 5515
all 5516
= 1919 462
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
imp 460 5522
imp 5523 89
= 1919 617
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 616 5529
imp 5530 89
imp 5531 104
imp 5524 5532
all 5533
all 5534
all 5535
spec 630 757 1444
spec 5536 690 5537
spec 5517 364 5538
spec 5501 112 5539
spec 5471 1 5540
mp 5445 5541 1444
mp 5426 5542 1444
subst 5433 112 1 5543 1444
intro 5544
* 6 785
s 5546
= 169 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 17
= 955 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
= 1 512
refl 364
law 5562
subst 5561 364 5 5414 5563
subst 5560 5 364 5564 1444
mp 5426 5545 5565
subst 5413 364 5 5414 5566
mp 4750 1444 5567
intro 5568
mp 5321 5398 5569
intro 5570
dne 5571
intro 5572
intro 5573
gen 5574
gen 5575
mp 5083 5319 5576
intro 5577
intro 5578
mp 5102 1444 1444
intro 5580
intro 5581
mp 5104 1444 5582
intro 5583
dne 5584
mp 5102 5579 5585
intro 5586
mp 5098 1444 1444
intro 5588
intro 5589
mp 5104 1444 5590
intro 5591
dne 5592
mp 5098 5587 5593
intro 5594
mp 5105 5595 1444
mp 5318 1444 5596
intro 5597
gen 5598
mp 5107 5307 5599
intro 5600
dne 5601
mp 5086 1444 5602
intro 5603
gen 5604
mp 5075 5076 5605
intro 5606
dne 5607
mp 5073 1444 5608
intro 5609
gen 5610
mp 4980 5062 5611
intro 5612
dne 5613
intro 5614
= 25 168
imp 5616 89
all 5617
imp 5618 89
imp 186 108
imp 5619 5620
spec 124 193 5248
spec 5621 17 5622
spec 102 1 1444
mp 102 5623 5624
mp 423 5625 1444
mp 264 5615 5626
intro 5627
intro 5628
gen 5629
mp 5004 5061 5630
mp 4983 4991 5631
intro 5632
intro 5633
intro 5634
gen 5635
gen 5636
gen 5637
gen 5638
mp 664 4974 5639
intro 5640
+ 470 5
= 5642 364
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 616 5647
imp 5648 89
+ 470 17
= 5650 364
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 460 5655
imp 5656 89
= 665 2551
imp 5658 89
all 5659
imp 5660 89
* 2551 1
+ 5662 112
= 5663 512
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5661 5668
imp 5669 89
+ 5662 5
= 5671 512
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 2555 5676
imp 5677 89
imp 5678 2565
imp 5670 5679
* 1112 1
+ 5681 17
= 5682 519
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5122 5687
imp 5688 89
+ 5681 5
= 5690 519
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 1116 5695
imp 5696 89
imp 5697 104
imp 5689 5698
all 5699
= 587 690
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 586 5705
imp 5706 89
= 289 690
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 287 5712
imp 5713 89
imp 5714 104
imp 5707 5715
all 5716
all 5717
spec 606 127 1444
spec 5718 302 5719
spec 5700 5 5720
spec 5680 1 5721
imp 2564 5678
* 514 1
+ 5724 5
= 5725 519
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 518 5730
imp 5731 89
imp 528 5732
all 5733
= 690 318
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 307 5739
imp 5740 89
= 309 690
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 307 5746
imp 5747 89
imp 5741 5748
all 5749
all 5750
spec 611 127 1444
spec 5751 112 5752
spec 5734 17 5753
spec 5723 5 5754
mp 469 5755 1444
mp 5657 5722 5756
spec 5723 1 5754
mp 624 5758 1444
mp 5649 5757 5759
intro 5760
intro 5761
gen 5762
gen 5763
gen 5764
gen 5765
gen 5766
mp 631 5641 5767
intro 5768
mp 307 1444 1444
intro 5770
intro 5771
mp 324 1444 5772
intro 5773
dne 5774
mp 307 1444 5775
mp 322 1444 1444
intro 5777
intro 5778
mp 324 1444 5779
intro 5780
dne 5781
spec 5652 1 1444
* 428 5
+ 5784 17
= 5785 1
subst 3530 127 318 1444 3934
= 5785 42
= 470 461
spec 66 303 1444
spec 5789 1 5790
refl 309
law 5792
subst 5788 308 317 5791 5793
subst 5786 318 127 5787 5794
mp 310 5783 5795
intro 5796
mp 5654 1444 5797
intro 5798
gen 5799
mp 321 5782 5800
intro 5801
dne 5802
mp 313 5776 5803
intro 5804
intro 5805
gen 5806
gen 5807
gen 5808
gen 5809
mp 612 5769 5810
intro 5811
imp 573 89
all 5813
= 112 17
+ 568 17
= 569 5816
= 3528 4804
= 127 112
imp 5818 5819
+ 1 364
= 5821 13
= 364 5
imp 5822 5823
all 5824
spec 46 112 1444
spec 5825 17 5826
spec 5820 568 5827
* 563 17
+ 5829 127
= 5830 1
= 512 1
* 563 1
+ 5833 112
+ 5829 112
= 5834 5835
imp 264 2565
imp 121 5837
spec 214 5 1444
spec 5838 1 5839
= 665 563
imp 5841 89
all 5842
imp 5843 89
= 562 1579
imp 5845 89
all 5846
imp 5847 89
+ 4484 112
= 5849 512
+ 5833 127
= 5851 512
imp 5852 204
imp 5850 5853
imp 5848 5854
= 1731 1613
imp 5856 89
all 5857
imp 5858 89
+ 4601 127
= 5860 519
* 1579 1
+ 5862 364
= 5863 519
imp 5864 204
imp 5861 5865
imp 5859 5866
all 5867
= 1819 3574
imp 5869 89
all 5870
imp 5871 89
+ 4813 364
= 5873 690
* 1613 1
+ 5875 17
= 5876 690
imp 5877 204
imp 5874 5878
imp 5872 5879
all 5880
all 5881
s 757
= 562 5883
imp 5884 89
all 5885
imp 5886 89
* 3574 5
+ 5888 112
= 5889 757
* 3574 1
+ 5891 17
= 5892 757
imp 5893 204
imp 5890 5894
imp 5887 5895
all 5896
all 5897
all 5898
= 569 785
= 572 785
imp 5901 204
imp 5900 5902
imp 567 5903
all 5904
all 5905
all 5906
all 5907
spec 581 364 1444
spec 5908 127 5909
spec 5899 17 5910
spec 5882 112 5911
spec 5868 1 5912
spec 5855 5 5913
mp 5844 5914 1444
mp 573 5915 1444
mp 570 5916 1444
mp 108 5840 5917
= 1731 1579
imp 5919 89
all 5920
imp 5921 89
= 5830 512
= 5834 512
imp 5924 264
imp 5923 5925
imp 5922 5926
= 1819 1613
imp 5928 89
all 5929
imp 5930 89
+ 4601 364
= 5932 519
+ 5862 127
= 5934 519
imp 5935 204
imp 5933 5936
imp 5931 5937
all 5938
= 3659 3574
imp 5940 89
all 5941
imp 5942 89
+ 4813 512
= 5944 690
imp 5945 5878
imp 5943 5946
all 5947
all 5948
spec 5899 112 5910
spec 5949 17 5950
spec 5939 5 5951
spec 5927 1 5952
mp 567 5953 1444
mp 570 5954 1444
mp 573 5955 1444
mp 204 5918 5956
subst 3197 5 1 5957 3199
subst 3368 1 5 5958 3429
refl 5816
law 5960
subst 5836 5 1 5959 5961
= 1 5849
refl 572
law 5964
subst 5963 572 364 1444 5965
subst 5832 572 5816 5962 5966
subst 5831 364 5816 5967 1444
mp 5817 5828 5968
mp 5815 1444 5969
intro 5970
gen 5971
mp 5814 1444 5972
intro 5973
dne 5974
mp 37 1444 5975
intro 5976
gen 5977
mp 590 1444 5978
intro 5979
dne 5980
intro 5981
mp 598 1444 1444
intro 5983
intro 5984
mp 600 1444 5985
intro 5986
dne 5987
mp 598 5982 5988
intro 5989
mp 287 1444 1444
intro 5991
intro 5992
mp 600 1444 5993
intro 5994
dne 5995
mp 287 5990 5996
intro 5997
mp 601 5998 1444
intro 5999
mp 591 1444 1444
intro 6001
intro 6002
mp 593 1444 6003
intro 6004
dne 6005
mp 591 6000 6006
intro 6007
mp 586 1444 1444
intro 6009
intro 6010
mp 593 1444 6011
intro 6012
dne 6013
mp 586 6008 6014
intro 6015
mp 594 6016 1444
intro 6017
intro 6018
gen 6019
gen 6020
gen 6021
gen 6022
mp 607 5812 6023
intro 6024
s 5830
+ 6026 1
= 6027 5830
imp 6028 89
all 6029
imp 6030 89
spec 181 569 1444
+ 5849 1
= 6033 5830
imp 6034 89
all 6035
imp 6036 89
= 6027 5849
imp 6038 89
all 6039
imp 6040 89
* 1579 112
+ 6042 364
s 6043
+ 6044 1
* 1579 17
+ 6046 127
= 6045 6047
imp 6048 89
all 6049
imp 6050 89
+ 6047 1
= 6052 5
imp 6053 89
all 6054
imp 6055 89
= 6045 5
imp 6057 89
all 6058
imp 6059 89
imp 6056 6060
imp 6051 6061
* 1613 127
+ 6063 512
s 6064
+ 6065 1
= 6066 17
imp 6067 89
all 6068
imp 6069 89
= 6066 5
imp 6071 89
all 6072
imp 6073 89
imp 108 6074
imp 6070 6075
all 6076
s 569
spec 125 6078 1444
spec 6077 572 6079
spec 6062 569 6080
+ 5829 563
+ 6082 1
= 6083 5849
imp 6084 89
all 6085
imp 6086 89
= 6027 6082
imp 6088 89
all 6089
imp 6090 89
+ 6042 1579
= 6045 6092
imp 6093 89
all 6094
imp 6095 89
+ 6092 1
= 6097 5
imp 6098 89
all 6099
imp 6100 89
imp 6101 6060
imp 6096 6102
+ 568 561
spec 6077 6104 6079
spec 6103 572 6105
+ 5829 561
+ 6107 1
= 6108 6082
imp 6109 89
all 6110
imp 6111 89
= 6027 6107
imp 6113 89
all 6114
imp 6115 89
+ 6042 563
= 6045 6117
imp 6118 89
all 6119
imp 6120 89
+ 6117 1
= 6122 5
imp 6123 89
all 6124
imp 6125 89
imp 6126 6060
imp 6121 6127
+ 568 283
spec 6077 6129 6079
spec 6128 6104 6130
= 6078 6129
= 6026 1
imp 6133 6060
spec 110 6078 1444
spec 6134 6129 6135
= 1 6107
addS 568 112
law 6138
refl 6129
law 6140
subst 6137 6129 6078 6139 6141
mp 6132 6136 6142
mp 6116 6131 6143
+ 5829 1
= 6145 5829
imp 6146 89
all 6147
imp 6148 89
+ 6042 1
= 6150 6042
imp 6151 89
all 6152
imp 6153 89
+ 6042 5
= 6122 6155
imp 6156 89
all 6157
imp 6158 89
imp 1995 6159
imp 6154 6160
+ 6063 1
= 6162 6063
imp 6163 89
all 6164
imp 6165 89
+ 6063 17
+ 6167 1
+ 6063 5
= 6168 6169
imp 6170 89
all 6171
imp 6172 89
imp 108 6173
imp 6166 6174
all 6175
* 3574 364
+ 6177 1
= 6178 112
imp 6179 89
all 6180
imp 6181 89
+ 6177 17
+ 6183 1
= 6184 135
imp 6185 89
all 6186
imp 6187 89
imp 108 6188
imp 6182 6189
all 6190
all 6191
spec 144 568 1444
spec 6192 568 6193
spec 6176 283 6194
spec 6161 561 6195
spec 92 568 1444
mp 6149 6196 6197
mp 567 6198 1444
mp 6112 6144 6199
mp 6091 6106 6200
+ 4484 1
= 6202 5849
imp 6203 89
all 6204
imp 6205 89
= 6083 4484
imp 6207 89
all 6208
imp 6209 89
= 6097 6046
imp 6211 89
all 6212
imp 6213 89
+ 6046 1
= 6215 5
imp 6216 89
all 6217
imp 6218 89
imp 6219 6101
imp 6214 6220
+ 6063 1613
+ 6222 1
= 6223 17
imp 6224 89
all 6225
imp 6226 89
= 6223 5
imp 6228 89
all 6229
imp 6230 89
imp 108 6231
imp 6227 6232
all 6233
spec 125 6104 1444
spec 6234 571 6235
spec 6221 572 6236
* 563 168
+ 6238 1
= 6239 4484
imp 6240 89
all 6241
imp 6242 89
= 6083 6238
imp 6244 89
all 6245
imp 6246 89
* 1579 283
= 6097 6248
imp 6249 89
all 6250
imp 6251 89
+ 6248 1
= 6253 5
imp 6254 89
all 6255
imp 6256 89
imp 6257 6101
imp 6252 6258
* 561 6
spec 6234 6260 6235
spec 6259 571 6261
= 6104 6260
= 6082 1
imp 6264 6101
spec 110 6104 1444
spec 6265 6260 6266
= 1 6238
mulS 561 5
law 6269
refl 6260
law 6271
subst 6268 6260 6104 6270 6272
mp 6263 6267 6273
mp 6247 6262 6274
= 1731 563
imp 6276 89
all 6277
imp 6278 89
= 1819 1579
imp 6280 89
all 6281
imp 6282 89
= 6253 4601
imp 6284 89
all 6285
imp 6286 89
imp 1549 6287
imp 6283 6288
= 3659 1613
imp 6290 89
all 6291
imp 6292 89
* 1613 17
+ 6294 1
= 6295 4813
imp 6296 89
all 6297
imp 6298 89
imp 108 6299
imp 6293 6300
all 6301
= 3743 112
imp 6303 89
all 6304
imp 6305 89
* 3574 17
+ 6307 1
= 6308 148
imp 6309 89
all 6310
imp 6311 89
imp 108 6312
imp 6306 6313
all 6314
all 6315
spec 157 561 1444
spec 6316 561 6317
spec 6302 6 6318
spec 6289 1 6319
spec 92 561 1444
mp 6279 6320 6321
mp 186 6322 1444
mp 6243 6275 6323
mp 6210 6237 6324
= 572 572
spec 6204 17 1444
mp 6326 6327 5965
intro 6328
mp 6206 6325 6329
mp 6087 6201 6330
mp 6041 6081 6331
= 572 569
= 5849 1
imp 6334 6056
spec 110 572 1444
spec 6335 569 6336
= 1 5830
refl 569
law 6339
subst 6338 569 364 1444 6340
subst 6334 364 569 6341 1444
mp 6333 6337 6342
mp 6037 6332 6343
mp 6031 6032 6344
intro 6345
imp 204 89
spec 559 1 1444
spec 558 5 6348
mp 6347 6349 1444
mp 186 6346 6350
intro 6351
dne 6352
intro 6353
intro 6354
intro 6355
gen 6356
gen 6357
gen 6358
gen 6359
gen 6360
gen 6361
mp 582 6025 6362
intro 6363
imp 3368 89
spec 210 1 1444
spec 209 5 6366
imp 272 264
spec 206 5 1444
spec 6368 1 6369
mp 200 6370 1444
mp 204 6367 6371
imp 2565 121
spec 110 5 1444
spec 6373 1 6374
subst 3368 1 5 1444 3429
mp 104 6375 6376
mp 108 1444 6377
intro 6378
mp 6365 6372 6379
intro 6380
gen 6381
gen 6382
mp 560 6364 6383
intro 6384
+ 5 317
= 6386 127
spec 5243 317 1444
* 5 428
+ 17 6389
= 6390 1
spec 4098 317 4099
subst 6391 318 127 5787 6392
mp 6387 6388 6393
intro 6394
mp 5245 1444 6395
intro 6396
gen 6397
mp 321 5782 6398
intro 6399
dne 6400
intro 6401
gen 6402
gen 6403
gen 6404
gen 6405
mp 557 6385 6406
intro 6407
= 7 127
imp 6409 89
all 6410
imp 6411 89
* 6 364
s 6413
* 6414 1
* 2551 17
s 6416
= 6415 6417
imp 6418 89
all 6419
imp 6420 89
imp 6412 6421
all 6422
imp 6423 89
all 6424
imp 204 368
imp 229 6426
all 6427
* 6 512
s 6429
* 6430 1
* 1131 17
s 6432
= 6431 6433
imp 6434 89
all 6435
imp 6436 89
imp 423 6437
all 6438
imp 6439 89
all 6440
imp 6441 89
imp 6428 6442
imp 359 6443
spec 442 17 1444
spec 6444 5 6445
mp 493 6446 1444
mp 500 6447 1444
+ 2556 112
= 5 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 5661 6454
imp 6455 89
imp 699 4750
imp 683 6457
all 6458
all 6459
imp 6460 89
imp 6456 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
s 5784
* 427 364
+ 6468 17
* 6467 6469
+ 364 6470
= 6471 462
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 460 6476
imp 6477 89
* 1112 112
s 6479
* 1111 519
+ 6481 127
* 6480 6482
+ 519 6483
= 6484 521
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 518 6489
imp 6490 89
imp 528 6491
imp 511 6492
all 6493
all 6494
imp 6495 89
imp 6478 6496
imp 6497 89
s 308
* 302 127
+ 6500 5
* 6499 6501
+ 127 6502
spec 6464 6503 1444
= 25 427
imp 6505 89
all 6506
imp 6507 89
imp 121 5389
spec 175 5 1444
spec 6509 302 6510
= 128 427
imp 6512 89
all 6513
imp 6514 89
= 25 127
imp 6516 89
all 6517
imp 6518 89
imp 2158 121
imp 1361 6520
= 128 17
imp 6522 89
all 6523
imp 6524 89
imp 108 635
imp 6525 6526
all 6527
spec 125 5 1444
spec 6528 112 6529
spec 6521 302 6530
mp 6519 6531 1444
+ 717 1
= 6533 427
imp 6534 89
all 6535
imp 6536 89
= 128 717
imp 6538 89
all 6539
imp 6540 89
= 2118 1173
imp 6542 89
all 6543
imp 6544 89
+ 1173 1
= 6546 5
imp 6547 89
all 6548
imp 6549 89
imp 6550 2158
imp 6545 6551
spec 2171 1188 2172
spec 6552 302 6553
= 112 1188
imp 3962 2158
spec 110 112 1444
spec 6556 1188 6557
= 1 717
spec 56 112 1444
refl 1188
law 6561
subst 6559 1188 112 6560 6562
mp 6555 6558 6563
mp 6541 6554 6564
= 128 127
imp 6566 89
all 6567
imp 6568 89
= 216 283
imp 6570 89
all 6571
imp 6572 89
= 216 561
imp 6574 89
all 6575
imp 6576 89
= 6546 568
imp 6578 89
all 6579
imp 6580 89
imp 2158 6581
imp 6577 6582
= 216 563
imp 6584 89
all 6585
imp 6586 89
+ 732 1
= 6588 4484
imp 6589 89
all 6590
imp 6591 89
imp 108 6592
imp 6587 6593
all 6594
= 6588 148
imp 6596 89
all 6597
imp 6598 89
imp 108 6599
imp 493 6600
all 6601
all 6602
spec 157 51 1444
spec 6603 168 6604
spec 6595 112 6605
spec 6583 112 6606
spec 220 17 1444
mp 6573 6607 6608
spec 92 112 1444
mp 6569 6609 6610
mp 6537 6565 6611
mp 6515 6532 6612
mp 6508 6511 6613
mp 460 1444 6614
* 1 6501
+ 6616 127
* 6617 303
+ 6618 5
= 6503 6619
spec 6473 6617 1444
s 470
* 6622 6469
+ 364 6623
* 1 6469
+ 6625 364
* 6626 428
+ 6627 17
= 6624 6628
s 5662
* 2550 512
+ 6631 5
* 6630 6632
+ 512 6633
* 1 6632
+ 6635 512
* 6636 2551
+ 6637 5
= 6634 6638
all 6639
s 5681
* 1111 17
+ 6642 5
* 6641 6643
+ 17 6644
* 1 6643
+ 6646 17
* 6647 1112
+ 6648 5
= 6645 6649
all 6650
all 6651
spec 455 302 1444
spec 6652 127 6653
spec 6640 5 6654
spec 6629 1 6655
mp 6620 6621 6656
intro 6657
mp 6475 6615 6658
intro 6659
mp 6478 1444 6660
= 5724 6483
imp 6662 89
all 6663
imp 6664 89
* 796 1
= 6666 5
imp 6667 89
all 6668
imp 6669 89
+ 690 5
= 6671 802
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 800 6676
imp 6677 89
imp 6670 6678
imp 809 6679
+ 6631 112
* 6417 6681
* 1698 1
= 6683 5
imp 6684 89
all 6685
imp 6686 89
+ 757 5
= 6688 1704
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 1702 6693
imp 6694 89
imp 6687 6695
imp 1711 6696
all 6697
* 780 1
= 6699 5
imp 6700 89
all 6701
imp 6702 89
+ 785 5
= 6704 993
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 992 6709
imp 6710 89
imp 6703 6711
imp 1000 6712
all 6713
all 6714
+ 955 5
= 6716 462
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 460 6721
imp 6722 89
imp 474 6723
imp 3346 6724
all 6725
all 6726
all 6727
spec 488 512 1444
spec 6728 364 6729
spec 6715 5 6730
spec 6698 1 6731
spec 6680 6682 6732
mp 528 6733 1444
= 5724 6480
imp 6735 89
all 6736
imp 6737 89
* 1596 127
s 6739
= 6666 6740
imp 6741 89
all 6742
imp 6743 89
* 6740 5
= 6666 6745
imp 6746 89
all 6747
imp 6748 89
imp 6744 6749
= 6683 17
imp 6751 89
all 6752
imp 6753 89
= 6683 69
imp 6755 89
all 6756
imp 6757 89
imp 6754 6758
all 6759
spec 249 6414 1444
spec 6760 6417 6761
spec 6750 6681 6762
= 7 512
imp 6764 89
all 6765
imp 6766 89
* 2089 1
= 6768 6740
imp 6769 89
all 6770
imp 6771 89
imp 6767 6772
spec 6773 5 1444
mp 511 6774 1444
mp 6738 6763 6775
mp 6665 6734 6776
intro 6777
intro 6778
gen 6779
gen 6780
mp 6495 6661 6781
intro 6782
mp 6498 6504 6783
intro 6784
mp 6466 1444 6785
intro 6786
gen 6787
mp 6425 6448 6788
intro 6789
dne 6790
intro 6791
intro 6792
intro 6793
gen 6794
gen 6795
gen 6796
gen 6797
mp 552 6408 6798
intro 6799
mp 460 1444 1444
intro 6801
intro 6802
mp 468 1444 6803
intro 6804
dne 6805
mp 460 1444 6806
mp 466 1444 1444
intro 6808
intro 6809
mp 468 1444 6810
intro 6811
dne 6812
+ 512 17
= 6814 6449
imp 6815 89
all 6816
imp 6817 89
= 5662 17
imp 6819 89
all 6820
+ 519 112
+ 1117 127
= 6822 6823
imp 6824 89
all 6825
imp 6826 89
* 8 2551
+ 6828 112
= 6814 6829
spec 6825 8 1444
* 18 1112
+ 6832 127
= 4804 6833
* 5 2551
+ 6835 112
= 1 519
refl 512
law 6838
subst 6837 512 6836 1444 6839
* 17 1112
+ 6841 127
+ 6842 1
= 6843 6833
= 1 112
* 1112 5
= 1 6846
refl 5662
law 6848
subst 6847 5662 17 1444 6849
refl 17
law 6851
subst 6845 17 5662 6850 6852
+ 6842 6846
= 6854 1
* 127 364
* 1 6856
* 1 364
* 5 6856
* 5 364
+ 6860 112
+ 6859 6861
+ 5 6862
+ 6858 6863
+ 6857 6864
+ 1 6865
= 1 6833
= 6833 1
+ 6859 6860
+ 5 6869
+ 6858 6870
+ 6857 6871
+ 1 6872
+ 6873 112
* 364 512
* 5 6875
* 5 512
* 17 6875
* 17 512
+ 6878 6879
+ 17 6880
+ 6877 6881
+ 6876 6882
+ 5 6883
+ 6884 127
= 6885 1
+ 6872 112
+ 1 6887
+ 6883 127
+ 5 6889
= 6890 8
= 6889 1
+ 6871 112
+ 6857 6893
+ 6882 127
+ 6876 6895
+ 6876 1
= 6896 6897
= 6895 1
+ 6870 112
+ 6858 6900
+ 6881 127
+ 6877 6902
+ 6877 1
= 6903 6904
= 6902 1
+ 6869 112
+ 5 6907
+ 6880 127
+ 17 6909
= 6910 25
+ 6880 1
+ 6879 1
+ 6878 6913
= 6912 6914
* 512 519
* 112 6916
+ 6917 5
+ 6918 1
+ 6917 8
= 6919 6920
all 6921
spec 23 6859 1444
spec 6922 6860 6923
spec 6915 112 6924
refl 6908
law 6926
subst 6911 6907 6862 6925 6927
+ 6881 1
+ 17 6912
= 6929 6930
= 159 4366
all 6932
spec 23 5 1444
spec 6933 6869 6934
spec 6931 112 6935
subst 6906 6908 6863 6928 6936
refl 6901
law 6938
subst 6905 6900 6863 6937 6939
+ 6882 1
+ 6877 6929
= 6941 6942
* 17 519
+ 6944 5
+ 6945 1
+ 6944 8
= 6946 6947
all 6948
spec 23 6858 1444
spec 6949 6870 6950
spec 6943 112 6951
subst 6899 6901 6864 6940 6952
refl 6894
law 6954
subst 6898 6893 6864 6953 6955
+ 6883 1
+ 6876 6941
= 6957 6958
* 17 6916
+ 6960 5
+ 6961 1
+ 6960 8
= 6962 6963
all 6964
spec 23 6857 1444
spec 6965 6871 6966
spec 6959 112 6967
subst 6892 6894 6865 6956 6968
refl 6888
law 6970
subst 6891 6887 6865 6969 6971
+ 6884 1
+ 5 6957
= 6973 6974
spec 22 6872 4106
spec 6975 112 6976
subst 6886 6888 6866 6972 6977
= 6833 3528
= 6832 1
+ 6856 364
+ 51 6981
* 13 6982
+ 6875 512
+ 51 6984
* 4083 6985
= 6986 1
+ 6857 6858
+ 1 6988
+ 6989 6870
+ 6876 6877
+ 5 6991
+ 6992 6881
= 6993 1
+ 6988 6870
+ 1 6995
+ 6991 6881
+ 5 6997
= 6998 8
+ 6991 1
+ 6876 6904
= 7000 7001
spec 6965 6858 6966
spec 7002 6870 7003
refl 6996
law 7005
subst 6999 6995 6872 7004 7006
+ 6992 1
+ 5 7000
= 7008 7009
spec 22 6988 4106
spec 7010 6870 7011
subst 6994 6996 6873 7007 7012
* 1 6982
* 5 6982
+ 7014 7015
* 5 6985
* 17 6985
+ 7017 7018
= 7019 1
+ 6989 7015
+ 6992 7018
= 7022 7008
= 7018 1
* 5 51
* 5 6981
+ 7025 7026
* 17 51
* 17 6984
+ 7028 7029
= 7030 1
+ 5 7026
+ 17 7029
= 7033 25
+ 6875 1
* 17 7035
+ 6878 70
= 7036 7037
* 112 8
+ 148 238
= 7039 7040
all 7041
spec 74 5 1444
spec 7042 6856 7043
spec 7038 364 7044
refl 7032
law 7046
subst 7034 7026 6869 7045 7047
+ 1 7029
= 7030 7049
spec 53 5 1444
refl 7027
law 7052
subst 7050 7025 5 7051 7053
subst 7031 7032 6870 7048 7054
* 17 216
+ 7028 70
= 7056 7057
spec 7042 51 7043
spec 7058 6981 7059
subst 7024 7027 6870 7055 7060
refl 7021
law 7062
subst 7023 7015 6870 7061 7063
+ 1 7018
= 7019 7065
= 7017 1
* 1 6981
+ 52 7068
* 5 6984
+ 7025 7070
= 7071 1
+ 1 7068
+ 5 7070
= 7074 8
* 5 7035
+ 6876 59
= 7076 7077
spec 74 1 1444
spec 73 6856 7079
spec 7078 364 7080
refl 7073
law 7082
subst 7075 7068 6988 7081 7083
+ 1 7070
= 7071 7085
spec 53 1 1444
refl 7069
law 7088
subst 7086 52 1 7087 7089
subst 7072 7073 6989 7084 7090
* 5 216
+ 7025 59
= 7092 7093
spec 73 51 7079
spec 7094 6981 7095
subst 7067 7069 6989 7091 7096
refl 7016
law 7098
subst 7066 7014 6989 7097 7099
subst 7020 7021 6990 7064 7100
* 4083 1
+ 59 70
= 7102 7103
spec 80 1 1444
spec 79 5 7105
spec 7104 6982 7106
subst 6987 7016 6990 7101 7107
subst 6987 6990 6873 7013 7108
* 13 2551
* 4083 1112
= 7111 7102
= 1112 1
+ 6981 51
+ 6984 51
= 7115 1
+ 51 364
+ 6856 7117
+ 6875 216
+ 51 7035
= 7119 7120
+ 6916 8
+ 6916 1
+ 5 7123
= 7122 7124
all 7125
spec 34 6856 1444
spec 7126 51 7127
spec 7121 364 7128
+ 364 51
+ 6856 7130
+ 512 51
+ 6875 7132
= 7133 7035
+ 1 512
= 2126 7135
spec 15 364 1444
spec 7136 51 7137
refl 7131
law 7139
subst 7134 7130 7117 7138 7140
+ 6984 1
+ 6875 2126
= 7142 7143
+ 6916 5
+ 7145 1
= 7146 7122
all 7147
spec 23 6856 1444
spec 7148 364 7149
spec 7144 51 7150
subst 7116 7131 7118 7141 7151
subst 7116 7118 6982 7129 7152
s 6981
= 1 7115
+ 6981 0
s 7156
+ 6984 0
s 7158
= 7159 193
add0 6981
law 7161
refl 7157
law 7163
subst 7160 7156 6981 7162 7164
addS 6981 0
law 7166
subst 7116 7157 7154 7165 7167
refl 7114
law 7169
subst 7155 7114 7154 7168 7170
= 1112 193
= 1111 1
+ 51 127
* 7174 364
* 7117 512
= 7176 1
+ 364 6856
spec 7136 6856 7137
+ 1173 6856
+ 934 6875
+ 1 6875
= 7181 7182
spec 56 364 1444
refl 7180
law 7185
subst 7183 1173 364 7184 7186
* 7117 1
* 364 1
+ 55 7189
= 7188 7190
spec 3233 127 3234
spec 7191 364 7192
subst 7177 7180 7178 7187 7193
subst 7177 7178 6981 7179 7194
* 1 512
= 1111 7196
= 563 1
+ 127 51
= 2118 5821
spec 15 127 1444
spec 7200 51 7201
= 1 7130
= 7130 1
+ 127 0
s 7205
+ 364 0
s 7207
= 7208 193
add0 127
law 7210
refl 7206
law 7212
subst 7209 7205 127 7211 7213
addS 127 0
law 7215
subst 7204 7206 561 7214 7216
refl 7199
law 7218
subst 7203 7199 561 7217 7219
subst 7198 7199 7174 7202 7220
refl 2550
law 7222
subst 7197 561 7174 7221 7223
subst 7173 7175 6981 7195 7224
refl 2551
law 7226
subst 7172 2550 6981 7225 7227
subst 7113 7154 7114 7171 7228
subst 7113 7114 6982 7153 7229
refl 7110
law 7231
subst 7112 2551 6982 7230 7232
= 6832 1117
refl 6828
law 7235
subst 7234 8 13 4130 7236
subst 6980 7110 6983 7233 7237
subst 6980 6983 6873 7109 7238
refl 6829
law 7240
subst 6979 6828 6873 7239 7241
subst 6868 6874 6866 6978 7242
subst 6867 6829 6866 7243 7241
+ 6863 6989
+ 6879 127
+ 6878 7246
+ 17 7247
+ 7248 6992
= 7249 1
+ 6858 6862
+ 6857 7251
+ 1 7252
+ 5 7253
+ 6877 7247
+ 6876 7255
+ 5 7256
+ 17 7257
= 7258 1
+ 5 7252
+ 1 7260
+ 17 7256
+ 5 7262
= 7263 8
= 7262 1
+ 5 7251
+ 6857 7266
+ 17 7255
+ 6876 7268
= 7269 6897
+ 17 6904
+ 6877 25
= 7271 7272
spec 4369 6858 4370
spec 7273 6862 7274
refl 7267
law 7276
subst 7270 7266 6864 7275 7277
+ 17 6897
+ 6876 25
= 7279 7280
spec 4369 6857 4370
spec 7281 7251 7282
subst 7265 7267 6865 7278 7283
refl 7261
law 7285
subst 7264 7260 6865 7284 7286
spec 4369 1 4370
spec 32 7252 7288
subst 7259 7261 6866 7287 7289
+ 6862 6989
+ 5 7291
+ 7247 6992
+ 17 7293
= 7294 25
= 7293 1
+ 6858 6861
+ 6857 7297
+ 1 7298
+ 6859 7299
+ 6877 7246
+ 6876 7301
+ 5 7302
+ 6878 7303
= 7304 1
+ 6859 7298
+ 1 7306
+ 6878 7302
+ 5 7308
= 7309 8
= 7308 1
+ 6859 7297
+ 6857 7312
+ 6878 7301
+ 6876 7314
= 7315 6897
+ 6878 6904
+ 6878 1
+ 6877 7318
= 7317 7319
+ 6917 1
+ 5 7321
= 6920 7322
all 7323
spec 34 6859 1444
spec 7324 6858 7325
spec 7320 6861 7326
refl 7313
law 7328
subst 7316 7312 7251 7327 7329
+ 6878 6897
+ 6876 7318
= 7331 7332
spec 7324 6857 7325
spec 7333 7297 7334
subst 7311 7313 7252 7330 7335
refl 7307
law 7337
subst 7310 7306 7252 7336 7338
+ 6878 8
+ 5 7318
= 7340 7341
spec 7324 1 7325
spec 7342 7298 7343
subst 7305 7307 7253 7339 7344
+ 6861 6989
+ 6859 7346
+ 7246 6992
+ 6878 7348
= 7349 7318
= 7348 1
+ 6858 112
+ 6857 7352
+ 1 7353
+ 6860 7354
+ 6877 127
+ 6876 7356
+ 5 7357
+ 6879 7358
= 7359 1
+ 6860 7353
+ 1 7361
+ 6879 7357
+ 5 7363
= 7364 8
= 7363 1
+ 6860 7352
+ 6857 7367
+ 6879 7356
+ 6876 7369
= 7370 6897
+ 6879 6904
+ 6877 6913
= 7372 7373
* 112 519
+ 7375 8
+ 7375 1
+ 5 7377
= 7376 7378
all 7379
spec 34 6860 1444
spec 7380 6858 7381
spec 7374 112 7382
refl 7368
law 7384
subst 7371 7367 7297 7383 7385
+ 6879 6897
+ 6876 6913
= 7387 7388
spec 7380 6857 7381
spec 7389 7352 7390
subst 7366 7368 7298 7386 7391
refl 7362
law 7393
subst 7365 7361 7298 7392 7394
+ 6879 8
+ 5 6913
= 7396 7397
spec 7380 1 7381
spec 7398 7353 7399
subst 7360 7362 7299 7395 7400
+ 112 6989
+ 6860 7402
+ 127 6992
+ 6879 7404
= 7405 6913
= 7404 1
+ 112 6988
+ 1 7408
+ 127 6991
+ 5 7410
= 7411 8
= 7410 1
+ 112 6858
+ 6857 7414
+ 127 6877
+ 6876 7416
= 7417 6897
= 128 3528
spec 15 112 1444
spec 7419 6858 7420
refl 7415
law 7422
subst 7418 7414 7352 7421 7423
+ 127 6897
+ 6876 128
= 7425 7426
+ 364 8
+ 5 2118
= 7428 7429
all 7430
spec 34 112 1444
spec 7431 6857 7432
spec 7427 6858 7433
subst 7413 7415 7353 7424 7434
refl 7409
law 7436
subst 7412 7408 7353 7435 7437
+ 127 8
+ 5 128
= 7439 7440
spec 7431 1 7432
spec 7441 6988 7442
subst 7407 7409 7354 7438 7443
refl 7403
law 7445
subst 7406 7402 7354 7444 7446
+ 7246 1
+ 6879 128
= 7448 7449
+ 7375 5
+ 7451 1
= 7452 7376
all 7453
spec 23 6860 1444
spec 7454 112 7455
spec 7450 6989 7456
subst 7351 7403 7355 7447 7457
subst 7351 7355 7299 7401 7458
refl 7347
law 7460
subst 7350 7346 7299 7459 7461
+ 7247 1
+ 6878 7448
= 7463 7464
spec 6922 6861 6923
spec 7465 6989 7466
subst 7296 7347 7300 7462 7467
subst 7296 7300 7253 7345 7468
refl 7292
law 7470
subst 7295 7291 7253 7469 7471
+ 7248 1
+ 17 7463
= 7473 7474
spec 6933 6862 6934
spec 7475 6989 7476
subst 7250 7292 7254 7472 7477
subst 7250 7254 6866 7290 7478
+ 6863 5662
+ 7248 6846
= 7481 7473
= 6846 1
* 6982 1
* 6985 5
= 7485 1
* 6981 1
+ 55 7487
* 6984 5
+ 3209 7489
= 7490 1
+ 1 7487
+ 5 7489
= 7493 8
= 7489 1
* 6856 1
+ 7496 7189
* 6875 5
* 512 5
+ 7498 7499
= 7500 1
+ 6857 7189
+ 6876 7499
= 7503 6897
* 512 1
= 7505 7196
spec 66 364 1444
spec 7506 1 7507
refl 7502
law 7509
subst 7504 7189 6858 7508 7510
+ 1 7499
= 7500 7512
= 7498 1
* 127 6858
* 364 6877
= 7516 1
* 1 127
* 7518 364
* 6860 1
* 5 7189
= 7520 7521
spec 86 1 1444
spec 85 127 7523
spec 7522 364 7524
* 127 1
* 7526 364
* 364 5
* 7528 512
= 7529 7196
= 7189 6858
spec 66 127 1444
spec 7531 1 7532
refl 7527
law 7534
subst 7530 7526 7518 7533 7535
= 1 7529
* 7528 1
* 364 59
= 7538 7539
* 7499 1
* 512 59
= 7541 7542
all 7543
spec 86 127 1444
spec 7544 1 7545
spec 7540 364 7546
subst 7537 7527 7515 7547 7535
subst 7517 7527 7519 7536 7548
subst 7517 7519 6857 7525 7549
* 127 7189
* 364 7499
= 7552 7189
refl 7551
law 7554
subst 7553 7189 6858 7508 7555
* 6875 1
* 364 7505
= 7557 7558
spec 7544 364 7545
spec 7559 1 7560
subst 7514 7551 7515 7556 7561
subst 7514 7515 6857 7550 7562
refl 7497
law 7564
subst 7513 7496 6857 7563 7565
subst 7501 7502 6988 7511 7566
* 6984 1
+ 7557 7505
= 7568 7569
* 7145 1
* 6916 1
+ 7572 59
= 7571 7573
all 7574
spec 80 6856 1444
spec 7575 364 7576
spec 7570 1 7577
subst 7495 7497 6988 7567 7578
refl 7492
law 7580
subst 7494 7487 6988 7579 7581
+ 1 7489
= 7490 7583
spec 56 1 1444
refl 7488
law 7586
subst 7584 55 1 7585 7587
subst 7491 7492 6989 7582 7588
* 6985 1
+ 55 7568
= 7590 7591
spec 3233 6981 3234
spec 7592 1 7593
subst 7486 7488 6989 7589 7594
= 6846 64
subst 7596 2551 6982 7230 6849
subst 7483 7484 6989 7595 7597
refl 7480
law 7599
subst 7482 5662 6989 7598 7600
+ 1 6846
= 6854 7602
= 6842 1
= 6842 3528
= 6841 1
= 6841 70
refl 6835
law 7608
subst 7607 2551 6982 7230 7609
subst 7606 7015 6870 7061 7610
refl 6836
law 7612
subst 7605 6835 6870 7611 7613
subst 7604 6900 6863 6937 7614
+ 6836 5662
refl 7616
law 7617
subst 7603 6836 6863 7615 7618
subst 6855 7480 7245 7601 7619
subst 6855 7245 6866 7479 7620
subst 6855 6866 6829 7244 7621
subst 6844 5662 17 6853 7622
subst 6834 6836 512 6840 7623
mp 6830 6831 7624
intro 7625
mp 6827 1444 7626
intro 7627
gen 7628
mp 6821 1444 7629
intro 7630
dne 7631
mp 6818 1444 7632
intro 7633
gen 7634
mp 465 6813 7635
intro 7636
dne 7637
mp 479 6807 7638
intro 7639
intro 7640
intro 7641
gen 7642
gen 7643
gen 7644
gen 7645
gen 7646
mp 489 6800 7647
intro 7648
* 127 112
+ 7650 17
* 666 7651
+ 112 7652
= 7653 1
* 5 112
* 1 7655
* 17 112
* 1 7657
* 112 112
* 17 7659
* 1 7660
+ 17 7657
+ 5 7662
+ 7661 7663
+ 7658 7664
+ 7656 7665
+ 64 7666
* 5 7651
+ 7668 112
* 7669 561
+ 7670 17
= 1 7671
= 7671 1
+ 7661 7662
+ 7658 7674
+ 7656 7675
+ 64 7676
+ 7677 5
* 5 17
* 17 127
* 5 7680
* 112 127
* 5 7682
* 127 127
* 112 7684
* 5 7685
+ 112 7682
+ 7686 7687
+ 7683 7688
+ 7681 7689
+ 7679 7690
+ 7691 17
= 7692 1
+ 7676 5
+ 64 7694
+ 7690 17
+ 7679 7696
+ 7679 1
= 7697 7698
= 7696 1
+ 7675 5
+ 7656 7701
+ 7689 17
+ 7681 7703
+ 7681 1
= 7704 7705
= 7703 1
+ 7674 5
+ 7658 7708
+ 7688 17
+ 7683 7710
+ 7683 1
= 7711 7712
= 7710 1
+ 7662 5
+ 7661 7715
+ 7687 17
+ 7686 7717
+ 7686 1
= 7718 7719
= 7717 1
+ 5 7657
+ 17 7722
+ 112 25
+ 17 113
= 7724 7725
all 7441
spec 34 17 1444
spec 7727 5 7728
spec 7726 7657 7729
+ 7657 5
+ 17 7731
+ 7682 17
+ 112 7733
= 7734 113
+ 7682 1
+ 1 7682
= 7736 7737
spec 15 7657 1444
spec 7738 5 7739
refl 7732
law 7741
subst 7735 7731 7722 7740 7742
+ 7687 1
+ 112 7736
= 7744 7745
+ 4588 1
= 7747 7439
all 7748
spec 23 17 1444
spec 7749 7657 7750
spec 7746 5 7751
subst 7721 7732 7723 7743 7752
subst 7721 7723 7663 7730 7753
refl 7716
law 7755
subst 7720 7715 7663 7754 7756
+ 7688 1
+ 7686 7744
= 7758 7759
* 364 364
* 127 7761
* 17 7762
+ 7763 5
+ 7764 1
+ 7763 8
= 7765 7766
all 7767
spec 23 7661 1444
spec 7768 7662 7769
spec 7760 5 7770
subst 7714 7716 7664 7757 7771
refl 7709
law 7773
subst 7713 7708 7664 7772 7774
+ 7689 1
+ 7683 7758
= 7776 7777
* 17 6856
+ 7779 5
+ 7780 1
+ 7779 8
= 7781 7782
all 7783
spec 23 7658 1444
spec 7784 7674 7785
spec 7778 5 7786
subst 7707 7709 7665 7775 7787
refl 7702
law 7789
subst 7706 7701 7665 7788 7790
+ 7690 1
+ 7681 7776
= 7792 7793
* 112 364
* 17 7795
+ 7796 5
+ 7797 1
+ 7796 8
= 7798 7799
all 7800
spec 23 7656 1444
spec 7801 7675 7802
spec 7794 5 7803
subst 7700 7702 7666 7791 7804
refl 7695
law 7806
subst 7699 7694 7666 7805 7807
+ 7691 1
+ 7679 7792
= 7809 7810
+ 7731 1
+ 7657 8
= 7812 7813
all 7814
spec 23 64 1444
spec 7815 7676 7816
spec 7811 5 7817
subst 7693 7695 7667 7808 7818
= 7671 42
= 7670 1
+ 7658 17
+ 64 7822
+ 51 112
* 7823 7824
+ 7683 112
+ 7679 7826
* 7827 7174
= 7828 1
+ 64 7656
+ 7830 7675
+ 7679 7681
+ 7832 1
+ 7679 7705
= 7833 7834
spec 7815 7656 7816
spec 7835 7675 7836
* 64 7824
* 7822 7824
+ 7838 7839
* 7679 7174
* 7826 7174
+ 7841 7842
= 7843 1
+ 7830 7839
+ 7832 7842
= 7846 7833
= 7842 1
+ 7658 7661
+ 7849 7662
+ 7683 7686
+ 7851 1
+ 7683 7719
= 7852 7853
spec 7784 7661 7785
spec 7854 7662 7855
* 7658 7824
* 17 7824
+ 7857 7858
* 7683 7174
* 112 7174
+ 7860 7861
= 7862 1
+ 7849 7858
+ 7851 7861
= 7865 7852
= 7861 1
+ 7028 7657
* 112 51
+ 7869 7682
= 7870 7737
spec 53 17 1444
refl 7868
law 7873
subst 7871 7028 17 7872 7874
* 112 216
+ 7869 238
= 7876 7877
* 127 8
* 127 5
+ 7880 7526
= 7879 7881
all 7882
spec 74 17 1444
spec 7883 51 7884
spec 7878 112 7885
subst 7867 7868 7662 7875 7886
refl 7864
law 7888
subst 7866 7858 7662 7887 7889
+ 1 7861
= 7862 7891
= 7860 1
* 7658 51
* 7658 112
+ 7894 7895
* 7683 51
* 7683 127
+ 7897 7898
= 7899 1
+ 7658 7895
+ 7683 7898
= 7902 7712
= 7898 1
* 7657 112
* 1 7905
* 7682 127
* 5 7907
= 7908 59
* 7682 1
* 112 7526
= 7910 7911
* 7880 1
* 127 59
= 7913 7914
all 7915
spec 86 17 1444
spec 7916 112 7917
spec 7912 112 7918
refl 7906
law 7920
subst 7909 7905 7660 7919 7921
* 7683 1
* 5 7910
= 7923 7924
spec 85 7657 7523
spec 7925 112 7926
subst 7904 7906 7661 7922 7927
refl 7901
law 7929
subst 7903 7895 7661 7928 7930
+ 1 7898
= 7899 7932
spec 53 7658 1444
refl 7896
law 7935
subst 7933 7894 7658 7934 7936
subst 7900 7901 7849 7931 7937
* 7683 216
+ 7897 7923
= 7939 7940
* 7779 8
* 7779 5
* 7779 1
+ 7943 7944
= 7942 7945
all 7946
spec 74 7658 1444
spec 7947 51 7948
spec 7941 112 7949
subst 7893 7896 7849 7938 7950
refl 7859
law 7952
subst 7892 7857 7849 7951 7953
subst 7863 7864 7850 7890 7954
* 7826 1
+ 7923 238
= 7956 7957
* 7780 1
+ 7944 59
= 7959 7960
all 7961
spec 80 7658 1444
spec 7962 17 7963
spec 7958 7824 7964
subst 7848 7859 7850 7955 7965
subst 7848 7850 7675 7856 7966
refl 7845
law 7968
subst 7847 7839 7675 7967 7969
+ 1 7842
= 7843 7971
= 7841 1
* 64 51
* 64 112
+ 7974 7975
* 7679 51
* 7679 127
+ 7977 7978
= 7979 1
+ 64 7975
+ 7679 7978
= 7982 7698
* 7679 1
* 5 70
= 7984 7985
spec 85 5 7523
spec 7986 112 7987
refl 7981
law 7989
subst 7983 7975 7656 7988 7990
+ 1 7978
= 7979 7992
spec 53 64 1444
refl 7976
law 7995
subst 7993 7974 64 7994 7996
subst 7980 7981 7830 7991 7997
* 7679 216
+ 7977 7984
= 7999 8000
* 7657 8
* 7657 5
* 7657 1
+ 8003 8004
= 8002 8005
all 8006
spec 74 64 1444
spec 8007 51 8008
spec 8001 112 8009
subst 7973 7976 7830 7998 8010
refl 7840
law 8012
subst 7972 7838 7830 8011 8013
subst 7844 7845 7831 7970 8014
* 7827 1
+ 7984 7956
= 8016 8017
* 7731 1
+ 8004 59
= 8019 8020
all 8021
spec 80 64 1444
spec 8022 7822 8023
spec 8018 7824 8024
subst 7829 7840 7831 8015 8025
subst 7829 7831 7677 7837 8026
* 7823 283
* 7827 561
= 8029 8016
= 561 1
+ 112 51
spec 7419 51 7420
= 1 7199
= 7199 1
+ 112 0
s 8036
= 7206 193
add0 112
law 8039
refl 8037
law 8041
subst 8038 8036 112 8040 8042
addS 112 0
law 8044
subst 8035 8037 283 8043 8045
refl 8032
law 8047
subst 8034 8032 283 8046 8048
subst 8031 8032 7824 8033 8049
refl 8028
law 8051
subst 8030 283 7824 8050 8052
* 1 561
= 7670 8054
= 7669 1
+ 64 7658
+ 8057 17
+ 7679 7683
+ 8059 1
+ 7679 7712
= 8060 8061
spec 7815 7658 7816
spec 8062 17 8063
= 7669 4804
= 7668 1
* 1 7722
* 5 25
+ 7679 59
= 8068 8069
spec 73 5 7079
spec 8070 7657 8071
= 7668 59
= 7651 1
= 7651 42
= 7526 7518
spec 66 112 1444
spec 8076 17 8077
refl 445
law 8079
subst 8075 348 7657 8078 8080
subst 8074 7731 7722 7740 8081
refl 448
law 8083
subst 8073 445 7722 8082 8084
subst 8066 8067 8057 8072 8085
refl 449
law 8087
subst 8065 448 8057 8086 8088
subst 8056 8058 7823 8064 8089
refl 450
law 8091
subst 8055 449 7823 8090 8092
subst 7821 8028 7825 8053 8093
subst 7821 7825 7677 8027 8094
refl 451
law 8096
subst 7820 450 7677 8095 8097
subst 7673 7678 7667 7819 8098
subst 7672 451 7667 8099 8097
+ 7661 7722
+ 7658 8101
+ 7656 8102
+ 64 8103
+ 17 8104
+ 17 7682
+ 7686 8106
+ 7683 8107
+ 7681 8108
+ 7679 8109
+ 112 8110
= 8111 1
+ 17 8103
+ 64 8113
+ 112 8109
+ 7679 8115
= 8116 7698
= 8115 1
+ 17 8102
+ 7656 8119
+ 112 8108
+ 7681 8121
= 8122 7705
= 8121 1
+ 17 8101
+ 7658 8125
+ 112 8107
+ 7683 8127
= 8128 7712
= 8127 1
+ 7661 7723
+ 112 8106
+ 7686 8132
= 8133 7719
refl 8131
law 8135
subst 8134 7723 7663 7730 8136
+ 112 7719
+ 7686 113
= 8138 8139
spec 7727 7661 7728
spec 8140 7722 8141
subst 8130 8131 7664 8137 8142
refl 8126
law 8144
subst 8129 8125 7664 8143 8145
+ 112 7712
+ 7683 113
= 8147 8148
spec 7727 7658 7728
spec 8149 8101 8150
subst 8124 8126 7665 8146 8151
refl 8120
law 8153
subst 8123 8119 7665 8152 8154
+ 112 7705
+ 7681 113
= 8156 8157
spec 7727 7656 7728
spec 8158 8102 8159
subst 8118 8120 7666 8155 8160
refl 8114
law 8162
subst 8117 8113 7666 8161 8163
+ 112 7698
+ 7679 113
= 8165 8166
spec 7727 64 7728
spec 8167 8103 8168
subst 8112 8114 7667 8164 8169
= 7653 113
= 7652 1
* 1 112
+ 1 8173
+ 51 8174
* 8175 7722
* 5 127
+ 5 8177
+ 51 8178
* 8179 8106
= 8180 1
+ 7656 7849
+ 64 8182
+ 7722 8183
+ 7681 7851
+ 7679 8185
+ 8106 8186
= 8187 1
+ 7661 7657
+ 7658 8189
+ 7656 8190
+ 64 8191
+ 5 8192
+ 7686 7682
+ 7683 8194
+ 7681 8195
+ 7679 8196
+ 17 8197
= 8198 1
+ 5 8191
+ 64 8200
+ 17 8196
+ 7679 8202
= 8203 7698
= 8202 1
+ 5 8190
+ 7656 8206
+ 17 8195
+ 7681 8208
= 8209 7705
= 8208 1
+ 5 8189
+ 7658 8212
+ 17 8194
+ 7683 8214
= 8215 7712
+ 17 7719
+ 7686 25
= 8217 8218
spec 4369 7661 4370
spec 8219 7657 8220
refl 8213
law 8222
subst 8216 8212 8101 8221 8223
+ 17 7712
+ 7683 25
= 8225 8226
spec 4369 7658 4370
spec 8227 8189 8228
subst 8211 8213 8102 8224 8229
refl 8207
law 8231
subst 8210 8206 8102 8230 8232
+ 17 7705
+ 7681 25
= 8234 8235
spec 4369 7656 4370
spec 8236 8190 8237
subst 8205 8207 8103 8233 8238
refl 8201
law 8240
subst 8204 8200 8103 8239 8241
+ 17 7698
+ 7679 25
= 8243 8244
spec 4369 64 4370
spec 8245 8191 8246
subst 8199 8201 8104 8242 8247
+ 7657 8183
+ 5 8249
+ 7682 8186
+ 17 8251
= 8252 25
= 8251 1
+ 7657 8182
+ 64 8255
+ 7682 8185
+ 7679 8257
= 8258 7698
= 8257 1
+ 7657 7849
+ 7656 8261
+ 7682 7851
+ 7681 8263
= 8264 7705
= 8263 1
+ 7657 7661
+ 7658 8267
+ 7682 7686
+ 7683 8269
= 8270 7712
spec 7738 7661 7739
refl 8268
law 8273
subst 8271 8267 8189 8272 8274
+ 7682 7712
+ 7683 7736
= 8276 8277
+ 6856 8
+ 6856 1
+ 5 8280
= 8279 8281
all 8282
spec 34 7657 1444
spec 8283 7658 8284
spec 8278 7661 8285
subst 8266 8268 8190 8275 8286
refl 8262
law 8288
subst 8265 8261 8190 8287 8289
+ 7682 7705
+ 7681 7736
= 8291 8292
spec 8283 7656 8284
spec 8293 7849 8294
subst 8260 8262 8191 8290 8295
refl 8256
law 8297
subst 8259 8255 8191 8296 8298
+ 7682 7698
+ 7679 7736
= 8300 8301
spec 8283 64 8284
spec 8302 8182 8303
subst 8254 8256 8192 8299 8304
refl 8250
law 8306
subst 8253 8249 8192 8305 8307
+ 8106 1
+ 17 7736
= 8309 8310
spec 6933 7657 6934
spec 8311 8183 8312
subst 8188 8250 8193 8308 8313
subst 8188 8193 8104 8248 8314
* 51 7722
* 8174 7722
+ 8316 8317
* 51 8106
* 8178 8106
+ 8319 8320
= 8321 1
+ 7722 8317
+ 8106 8320
= 8324 8309
= 8320 1
+ 7656 7661
+ 8057 8327
+ 7681 7686
+ 8059 8329
= 8330 1
+ 7658 8327
+ 64 8332
+ 7683 8329
+ 7679 8334
= 8335 7698
+ 7683 7705
+ 7681 7712
= 8337 8338
+ 7779 1
+ 5 8340
= 7782 8341
all 8342
spec 34 7658 1444
spec 8343 7656 8344
spec 8339 7661 8345
refl 8333
law 8347
subst 8336 8332 8182 8346 8348
spec 8062 8327 8063
subst 8331 8333 8183 8349 8350
* 8173 7722
+ 8067 8352
* 5 8106
* 8177 8106
+ 8354 8355
= 8356 1
+ 8057 8352
+ 8059 8355
= 8359 8060
= 8355 1
* 8173 5
* 8173 7657
+ 8362 8363
* 8177 17
* 8177 7682
+ 8365 8366
= 8367 1
+ 7656 8363
+ 7681 8366
= 8370 7705
= 8366 1
* 112 7657
* 1 8373
* 127 7682
* 5 8375
= 8376 59
= 8375 1
* 348 112
* 7650 127
= 8380 7518
refl 8379
law 8382
subst 8381 348 7657 8078 8383
= 1 8380
* 7650 1
* 127 238
= 8386 8387
all 7540
spec 86 112 1444
spec 8389 17 8390
spec 8388 112 8391
subst 8385 8379 8373 8392 8383
subst 8378 8379 7905 8384 8393
subst 8378 7905 7660 7919 8394
refl 8374
law 8396
subst 8377 8373 7660 8395 8397
* 8177 1
* 5 7526
= 8399 8400
spec 85 112 7523
spec 8401 7657 8402
subst 8372 8374 7661 8398 8403
refl 8369
law 8405
subst 8371 8363 7661 8404 8406
+ 1 8366
= 8367 8408
= 8365 1
* 1 148
* 5 146
= 8412 59
spec 8076 5 8077
refl 8411
law 8415
subst 8413 148 7655 8414 8416
spec 8401 5 8402
subst 8410 8411 7656 8417 8418
refl 8364
law 8420
subst 8409 8362 7656 8419 8421
subst 8368 8369 8327 8407 8422
* 8177 25
+ 8365 8399
= 8424 8425
* 17 364
* 8427 8
* 8427 5
* 8427 1
+ 8429 8430
= 8428 8431
all 8432
spec 74 8173 1444
spec 8433 5 8434
spec 8426 7657 8435
subst 8361 8364 8327 8423 8436
refl 8358
law 8438
subst 8360 8352 8327 8437 8439
+ 1 8355
= 8356 8441
refl 8353
law 8443
subst 8442 8067 8057 8072 8444
subst 8357 8358 8328 8440 8445
* 8178 1
+ 59 8399
= 8447 8448
spec 79 8173 7105
spec 8449 7722 8450
subst 8326 8353 8328 8446 8451
subst 8326 8328 8183 8351 8452
refl 8323
law 8454
subst 8325 8317 8183 8453 8455
+ 1 8320
= 8321 8457
= 8319 1
* 51 7657
+ 3209 8460
* 51 7682
+ 732 8462
= 8463 1
+ 5 8460
+ 17 8462
= 8466 25
spec 56 7657 1444
refl 8465
law 8469
subst 8467 8460 7657 8468 8470
+ 1 8462
= 8463 8472
refl 8461
law 8474
subst 8473 3209 5 3216 8475
subst 8464 8465 7722 8471 8476
* 51 25
+ 732 55
= 8478 8479
* 51 8
+ 3209 55
= 8481 8482
all 8483
spec 74 51 1444
spec 8484 5 8485
spec 8480 7657 8486
subst 8459 8461 7722 8477 8487
refl 8318
law 8489
subst 8458 8316 7722 8488 8490
subst 8322 8323 8184 8456 8491
* 8179 1
+ 55 8447
= 8493 8494
spec 3233 8174 3234
spec 8495 7722 8496
subst 8181 8318 8184 8492 8497
subst 8181 8184 8104 8315 8498
* 8175 445
* 8179 7651
= 8501 8493
refl 8500
law 8503
subst 8502 445 7722 8082 8504
* 1 7651
= 7652 8506
= 666 1
+ 8174 51
+ 8178 51
= 8510 1
+ 51 8173
+ 1 8512
spec 4089 8173 4091
+ 8173 51
+ 1 8515
+ 8177 51
+ 5 8517
= 8518 8
+ 8177 1
+ 1 8177
= 8520 8521
spec 15 8173 1444
spec 8522 51 8523
refl 8516
law 8525
subst 8519 8515 8512 8524 8526
+ 8178 1
+ 5 8520
= 8528 8529
spec 22 8173 4106
spec 8530 51 8531
subst 8511 8516 8513 8527 8532
subst 8511 8513 8175 8514 8533
s 8174
= 1 8510
+ 8174 0
s 8537
+ 8178 0
s 8539
= 8540 193
add0 8174
law 8542
refl 8538
law 8544
subst 8541 8537 8174 8543 8545
addS 8174 0
law 8547
subst 8511 8538 8535 8546 8548
refl 8509
law 8550
subst 8536 8509 8535 8549 8551
= 666 193
= 568 1
* 7824 1
* 7174 5
= 8556 1
+ 55 238
+ 3209 7880
= 8559 1
+ 1 238
+ 5 7880
= 8562 8
spec 8076 1 8077
refl 8561
law 8565
subst 8563 238 8173 8564 8566
+ 1 7880
= 8559 8568
refl 8558
law 8570
subst 8569 55 1 7585 8571
subst 8560 8561 8174 8567 8572
* 7174 1
+ 55 7526
= 8574 8575
spec 3233 112 3234
spec 8576 1 8577
subst 8557 8558 8174 8573 8578
= 568 64
refl 288
law 8581
subst 8580 283 7824 8050 8582
subst 8554 8555 8174 8579 8583
refl 444
law 8585
subst 8553 288 8174 8584 8586
subst 8508 8535 8509 8552 8587
subst 8508 8509 8175 8534 8588
refl 446
law 8590
subst 8507 444 8175 8589 8591
subst 8172 8500 8176 8505 8592
subst 8172 8176 8104 8499 8593
refl 447
law 8595
subst 8171 446 8104 8594 8596
subst 7654 8105 7667 8170 8597
subst 7654 7667 451 8100 8598
gen 8599
gen 8600
gen 8601
gen 8602
mp 456 7649 8603
intro 8604
imp 423 6421
all 8606
imp 8607 89
all 8608
imp 8609 89
imp 204 8610
all 8611
spec 8611 1 1444
spec 92 1 1444
mp 92 8613 8614
intro 8615
imp 287 6421
all 8617
imp 8618 89
all 8619
imp 8620 89
imp 379 8621
imp 8611 8622
all 8623
= 7 0
imp 8625 89
all 8626
imp 8627 89
imp 8628 434
all 8629
imp 8630 89
all 8631
imp 8632 89
imp 97 8633
ind 8611
* 6 112
s 8636
* 8637 1
* 303 0
s 8639
= 8638 8640
imp 8641 89
all 8642
imp 8643 89
imp 8628 8644
all 8645
spec 8631 0 1444
spec 181 1 1444
imp 97 186
imp 5012 8649
all 1551
spec 125 193 1444
spec 8651 0 8652
spec 8650 1 8653
mp 8628 8654 1444
mp 97 8655 1470
mp 180 8648 8656
intro 8657
dne 8658
intro 8659
gen 8660
mp 8646 8647 8661
intro 8662
intro 8663
mp 8634 8635 8664
spec 5621 5 5622
mp 102 8666 5624
mp 379 8667 1444
mp 204 1444 8668
= 7 561
imp 8670 89
all 8671
imp 8672 89
* 1112 17
s 8674
= 6431 8675
imp 8676 89
all 8677
imp 8678 89
imp 8673 8679
all 8680
imp 8681 89
all 8682
imp 8683 89
* 384 5
= 8685 6630
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
* 514 5
= 8692 6641
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 6412 8699
imp 6569 8700
imp 5118 8701
imp 5111 8702
imp 4683 5165
imp 229 8704
all 8705
* 685 5
s 6666
= 8707 8708
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 379 8715
imp 5245 8716
imp 8706 8717
imp 5161 8718
all 8719
= 216 519
imp 8721 89
all 8722
imp 8723 89
= 59 690
imp 8725 89
all 8726
imp 8727 89
imp 363 8728
imp 229 8729
all 8730
* 752 5
* 1246 1
s 8733
= 8732 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 379 8741
imp 375 8742
imp 8731 8743
imp 8724 8744
all 8745
all 8746
spec 400 112 1444
spec 8747 17 8748
spec 8720 17 8749
spec 8703 5 8750
mp 359 8751 1444
mp 371 8752 1444
mp 2597 8753 3189
mp 750 8754 1444
= 7 563
imp 8756 89
all 8757
imp 8758 89
* 1596 17
s 8760
= 6768 8761
imp 8762 89
all 8763
imp 8764 89
imp 8759 8765
all 8766
imp 8767 89
all 8768
imp 8769 89
= 7 1579
imp 8771 89
all 8772
imp 8773 89
* 5400 1
* 1630 17
s 8776
= 8775 8777
imp 8778 89
all 8779
imp 8780 89
imp 8774 8781
all 8782
imp 8783 89
all 8784
imp 8785 89
* 127 8761
+ 8787 17
* 1596 8788
s 8789
= 6768 8790
imp 8791 89
all 8792
imp 8793 89
imp 8759 8794
all 8795
* 17 6630
+ 8797 1
spec 8784 8798 1444
* 752 1
= 8800 5
imp 8801 89
all 8802
imp 8803 89
s 6846
* 6480 8805
* 112 8805
+ 8807 5
* 1112 8808
s 8809
= 1 8790
* 1596 1
s 8812
* 127 8813
+ 8814 1
* 1596 8815
s 8816
* 6740 8813
= 8817 8818
* 1630 1
s 8820
* 5 8821
+ 8822 1
* 1630 8823
s 8824
* 1630 5
s 8826
* 8827 8821
= 8825 8828
all 8829
spec 411 1112 1444
spec 8830 112 8831
spec 8819 5 8832
refl 8810
law 8834
subst 8811 8810 8806 8833 8835
imp 3937 89
* 6740 8761
= 6768 8838
imp 8839 89
all 8840
imp 8841 89
* 1630 364
s 8843
= 8800 8844
imp 8845 89
all 8846
imp 8847 89
* 8844 5
= 8800 8849
imp 8850 89
all 8851
imp 8852 89
imp 8848 8853
= 6699 17
imp 8855 89
all 8856
imp 8857 89
= 6699 69
imp 8859 89
all 8860
imp 8861 89
imp 8858 8862
all 8863
* 193 512
s 8865
spec 249 8866 1444
spec 8864 6480 8867
spec 8854 8805 8868
= 7 364
imp 8870 89
all 8871
imp 8872 89
= 8775 8844
imp 8874 89
all 8875
imp 8876 89
imp 6767 8877
spec 8878 1 1444
spec 209 127 6366
spec 252 1 1444
spec 251 127 8881
mp 8759 8882 1444
mp 4521 8880 8883
mp 8837 8884 1444
mp 8873 8879 8885
mp 6772 8869 8886
mp 8842 1444 8887
intro 8888
* 1630 112
s 8890
* 8844 8891
= 8775 8892
imp 8893 89
all 8894
imp 8895 89
subst 3368 1 127 1444 3429
* 1856 1
= 8898 5
imp 8899 89
all 8900
imp 8901 89
* 8805 6480
= 1 8838
* 6740 1
* 1 6740
= 8905 8906
spec 66 6480 1444
spec 8907 8805 8908
refl 8806
law 8910
subst 8904 8806 8903 8909 8911
* 1767 1
= 8913 8761
imp 8914 89
all 8915
imp 8916 89
= 8898 8891
imp 8918 89
all 8919
imp 8920 89
* 8891 5
= 8898 8922
imp 8923 89
all 8924
imp 8925 89
imp 8921 8926
* 3695 1
= 8928 17
imp 8929 89
all 8930
imp 8931 89
= 8928 69
imp 8933 89
all 8934
imp 8935 89
imp 8932 8936
all 8937
spec 249 1504 1444
spec 8938 8805 8939
spec 8927 6480 8940
* 1504 17
= 8942 8805
spec 8915 17 1444
mp 8943 8944 1444
intro 8945
mp 8917 8941 8946
subst 8902 8903 8806 8912 8947
subst 8896 127 1 8897 8948
mp 8842 1444 8949
intro 8950
mp 8837 8889 8951
intro 8952
dne 8953
subst 8804 8806 8810 8836 8954
intro 8955
gen 8956
mp 8796 8799 8957
intro 8958
mp 8786 1444 8959
intro 8960
gen 8961
mp 8688 1444 8962
intro 8963
dne 8964
mp 8770 1444 8965
intro 8966
gen 8967
mp 8691 8755 8968
intro 8969
dne 8970
mp 8684 1444 8971
intro 8972
gen 8973
mp 8609 8669 8974
intro 8975
dne 8976
intro 8977
intro 8978
gen 8979
mp 8624 8665 8980
mp 8612 8616 8981
intro 8982
intro 8983
gen 8984
gen 8985
mp 443 8605 8986
intro 8987
s 148
* 17 8989
+ 8990 5
* 112 8991
s 8992
= 8993 1
* 17 17
* 5 8995
* 1 8996
+ 3238 7679
+ 8997 8998
+ 51 8999
s 348
* 9001 8989
= 1 9002
= 9002 1
+ 51 7679
+ 51 3238
* 9005 9006
+ 51 7657
+ 51 7655
* 9008 9009
= 9010 1
+ 8997 7679
+ 9006 9012
* 5 7660
+ 9014 7657
+ 9009 9015
= 9016 1
+ 3238 9012
+ 51 9018
+ 7655 9015
+ 51 9020
= 9021 216
+ 9014 1
+ 7655 9023
+ 7655 1
+ 9014 9025
= 9024 9026
+ 7680 8
+ 7680 1
+ 5 9029
= 9028 9030
all 9031
spec 34 3238 1444
spec 9032 8997 9033
spec 9027 7679 9034
refl 9019
law 9036
subst 9022 9018 8999 9035 9037
+ 9009 1
+ 51 9025
= 9039 9040
spec 4150 3238 4151
spec 9041 9012 9042
subst 9017 9019 9000 9038 9043
* 51 9006
* 7679 9006
+ 9045 9046
* 51 9009
* 7657 9009
+ 9048 9049
= 9050 1
+ 9006 9046
+ 9009 9049
= 9053 9039
= 9049 1
+ 7679 8997
+ 7657 1
+ 1 7657
= 9057 9058
spec 15 7679 1444
spec 9059 8997 9060
* 7679 3238
+ 7977 9062
* 7657 51
* 7657 7655
+ 9064 9065
= 9066 1
+ 7679 9062
+ 7657 9065
= 9069 9057
= 9065 1
* 1 8995
* 5 9072
* 5 7659
* 17 9074
= 9075 1
* 64 8995
spec 7986 8995 7987
* 59 8995
* 69 7659
* 1 7659
= 9080 9081
= 70 3238
spec 66 5 1444
spec 9083 1 9084
refl 9079
law 9086
subst 9082 59 64 9085 9087
= 1 9080
* 148 1
* 112 59
= 9090 9091
all 9092
spec 86 5 1444
spec 9093 1 9094
spec 84 8995 9095
subst 9089 9079 9073 9096 9087
subst 9076 9079 9077 9088 9097
subst 9076 9077 8997 9078 9098
* 17 3238
* 5 9100
* 112 7655
* 17 9102
= 9103 70
= 9102 1
* 3238 17
* 7655 1
* 5 238
= 9107 9108
spec 85 17 7523
spec 9109 17 9110
* 70 17
* 148 112
= 9113 8173
= 238 8173
spec 66 17 1444
spec 9115 1 9116
refl 9112
law 9118
subst 9114 70 3238 9117 9119
= 1 9113
spec 7916 1 7917
spec 9092 17 9122
subst 9121 9112 9100 9123 9119
subst 9105 9112 9106 9120 9124
subst 9105 9106 9072 9111 9125
refl 9101
law 9127
subst 9104 9100 9072 9126 9128
* 17 238
= 8004 9130
spec 9093 17 9094
spec 9131 3238 9132
subst 9071 9101 9073 9129 9133
subst 9071 9073 8997 9099 9134
refl 9068
law 9136
subst 9070 9062 8997 9135 9137
+ 1 9065
= 9066 9139
spec 53 7679 1444
refl 9063
law 9142
subst 9140 7977 7679 9141 9143
subst 9067 9068 9056 9138 9144
* 7657 216
+ 9064 8004
= 9146 9147
* 7682 8
* 7682 5
+ 9150 7910
= 9149 9151
all 9152
spec 74 7679 1444
spec 9153 51 9154
spec 9148 3238 9155
subst 9055 9063 9056 9145 9156
subst 9055 9056 9012 9061 9157
refl 9052
law 9159
subst 9054 9046 9012 9158 9160
+ 1 9049
= 9050 9162
= 9048 1
* 51 51
* 51 3238
+ 9165 9166
* 51 7655
+ 9165 9168
= 9169 1
+ 51 9166
+ 51 9168
= 9172 216
spec 56 3238 1444
refl 9171
law 9175
subst 9173 9166 3238 9174 9176
+ 1 9168
= 9169 9178
spec 56 51 1444
refl 9167
law 9181
subst 9179 9165 51 9180 9182
subst 9170 9171 9006 9177 9183
* 51 216
+ 9165 55
= 9185 9186
spec 8484 51 8485
spec 9187 3238 9188
subst 9164 9167 9006 9184 9189
refl 9047
law 9191
subst 9163 9045 9006 9190 9192
subst 9051 9052 9013 9161 9193
* 9008 1
+ 55 8004
= 9195 9196
spec 3233 7679 3234
spec 9197 9006 9198
subst 9011 9047 9013 9194 9199
subst 9011 9013 9000 9044 9200
* 9005 402
* 9008 8989
= 9203 9195
= 8989 1
+ 3238 51
+ 1 7655
= 9025 9207
spec 15 3238 1444
spec 9208 51 9209
s 3238
+ 7655 51
= 1 9212
= 9212 1
+ 3238 0
s 9215
+ 7655 0
s 9217
= 9218 193
add0 3238
law 9220
refl 9216
law 9222
subst 9219 9215 3238 9221 9223
addS 3238 0
law 9225
subst 9214 9216 9211 9224 9226
refl 9206
law 9228
subst 9213 9206 9211 9227 9229
= 8989 193
refl 402
law 9232
subst 9231 70 3238 9117 9233
subst 9205 9211 9206 9230 9234
subst 9205 9206 9006 9210 9235
refl 9202
law 9237
subst 9204 402 9006 9236 9238
* 1 8989
= 9002 9240
= 9001 1
+ 7679 51
spec 9059 51 9060
s 7679
+ 7657 51
= 1 9246
= 9246 1
+ 7679 0
s 9249
+ 7657 0
s 9251
= 9252 193
add0 7679
law 9254
refl 9250
law 9256
subst 9253 9249 7679 9255 9257
addS 7679 0
law 9259
subst 9248 9250 9245 9258 9260
refl 9243
law 9262
subst 9247 9243 9245 9261 9263
= 9001 193
spec 9115 5 9116
refl 407
law 9267
subst 9265 69 7679 9266 9268
subst 9242 9245 9243 9264 9269
subst 9242 9243 9005 9244 9270
refl 408
law 9272
subst 9241 407 9005 9271 9273
subst 9004 9202 9007 9239 9274
subst 9004 9007 9000 9201 9275
subst 9003 408 9000 9276 9273
+ 8999 51
+ 7655 7657
+ 9014 9279
+ 9280 51
= 9281 1
+ 51 8998
+ 8997 9283
+ 9014 216
+ 51 9023
= 9285 9286
* 17 7685
+ 9288 8
+ 9288 1
+ 5 9290
= 9289 9291
all 9292
spec 34 8997 1444
spec 9293 51 9294
spec 9287 8998 9295
+ 8998 51
+ 8997 9297
+ 9279 51
+ 9014 9299
= 9300 9023
= 9299 1
+ 3238 9005
+ 7655 216
= 9304 9040
spec 9032 51 9033
spec 9305 7679 9306
+ 3238 9243
+ 7655 9246
= 9309 9025
refl 9308
law 9311
subst 9310 9243 9005 9244 9312
+ 9279 1
+ 7655 9057
= 9314 9315
+ 7680 5
+ 9317 1
= 9318 9028
all 9319
spec 23 3238 1444
spec 9320 7679 9321
spec 9316 51 9322
subst 9302 9308 9303 9313 9323
subst 9302 9303 9283 9307 9324
refl 9298
law 9326
subst 9301 9297 9283 9325 9327
+ 9280 1
+ 9014 9314
= 9329 9330
+ 9288 5
+ 9332 1
= 9333 9289
all 9334
spec 23 8997 1444
spec 9335 8998 9336
spec 9331 51 9337
subst 9282 9298 9284 9328 9338
subst 9282 9284 9000 9296 9339
s 8999
= 1 9281
+ 8999 0
s 9343
+ 9280 0
s 9345
= 9346 193
add0 8999
law 9348
refl 9344
law 9350
subst 9347 9343 8999 9349 9351
addS 8999 0
law 9353
subst 9282 9344 9341 9352 9354
refl 9278
law 9356
subst 9342 9278 9341 9355 9357
= 8993 193
= 8992 1
* 1 7679
+ 9361 5
+ 1 9362
* 17 9363
* 5 7657
+ 9365 17
+ 5 9366
* 112 9367
= 9368 1
* 17 9362
+ 70 9370
* 112 9366
+ 148 9372
= 9373 1
+ 3238 9370
+ 7655 9372
= 9376 9025
= 9372 1
* 17 9361
+ 9379 69
* 112 9365
+ 9381 348
= 9382 1
+ 8997 69
+ 9014 348
= 9385 9023
refl 9384
law 9387
subst 9386 69 7679 9266 9388
+ 1 348
= 9382 9390
= 9381 1
* 17 7679
* 1 9393
* 5 8373
= 9395 59
= 8373 1
* 7679 17
spec 9131 17 9132
* 69 17
= 8379 8173
refl 9400
law 9402
subst 9401 69 7679 9266 9403
= 1 8379
* 348 1
* 112 70
= 9406 9407
spec 7916 5 7917
spec 9408 17 9409
subst 9405 9400 9393 9410 9403
subst 9397 9400 9398 9404 9411
subst 9397 9398 8996 9399 9412
refl 9394
law 9414
subst 9396 9393 8996 9413 9415
* 3238 7679
spec 9109 7679 9110
* 70 7679
* 148 7657
= 9420 7658
refl 9419
law 9422
subst 9421 70 3238 9117 9423
= 1 9420
spec 9092 7679 9122
subst 9425 9419 9379 9426 9423
subst 9392 9419 9417 9424 9427
subst 9392 9417 9394 9418 9428
subst 9392 9394 8997 9416 9429
refl 9380
law 9431
subst 9391 9379 8997 9430 9432
subst 9383 9384 9012 9389 9433
+ 9365 1
* 112 9435
+ 9381 238
= 9436 9437
spec 7883 9361 7884
spec 9438 5 9439
subst 9378 9380 9012 9434 9440
refl 9375
law 9442
subst 9377 9370 9012 9441 9443
+ 1 9372
= 9373 9445
refl 9371
law 9447
subst 9446 70 3238 9117 9448
subst 9374 9375 9018 9444 9449
spec 7883 1 7884
spec 7041 9362 9451
subst 9369 9371 9018 9450 9452
subst 9369 9018 8999 9035 9453
= 8992 238
= 8991 1
+ 9362 1
+ 9366 5
= 9458 1
+ 9361 13
+ 9365 8
+ 5 9435
= 9461 9462
* 17 7682
+ 9464 8
+ 9464 1
+ 5 9466
= 9465 9467
all 9468
spec 34 9361 1444
spec 9469 1 9470
spec 9463 5 9471
+ 9361 8
+ 9365 18
= 9474 9435
refl 9473
law 9476
subst 9475 8 13 4130 9477
+ 9366 1
+ 9365 25
= 9479 9480
+ 9464 5
+ 9482 1
= 9483 9465
all 9484
spec 23 9361 1444
spec 9485 5 9486
spec 9481 1 9487
subst 9459 9473 9460 9478 9488
subst 9459 9460 9363 9472 9489
= 8991 13
= 8990 1
* 5 9006
* 17 9009
= 9494 1
+ 5 9361
spec 4098 9361 4099
* 5 3238
+ 7025 9498
* 17 7655
+ 7028 9500
= 9501 1
+ 5 9498
+ 17 9500
= 9504 25
= 9500 1
* 64 17
spec 7986 17 7987
* 59 17
* 69 112
= 9510 8173
refl 9509
law 9512
subst 9511 59 64 9085 9513
= 1 9510
spec 84 17 9095
subst 9515 9509 9498 9516 9513
subst 9506 9509 9507 9514 9517
subst 9506 9507 9361 9508 9518
refl 9503
law 9520
subst 9505 9498 9361 9519 9521
+ 1 9500
= 9501 9523
refl 9499
law 9525
subst 9524 7025 5 7051 9526
subst 9502 9503 9496 9522 9527
spec 7058 3238 7059
subst 9495 9499 9496 9528 9529
subst 9495 9496 9362 9497 9530
= 8990 70
refl 403
law 9533
subst 9532 402 9006 9236 9534
subst 9492 9493 9362 9531 9535
refl 404
law 9537
subst 9491 403 9362 9536 9538
subst 9456 9457 9363 9490 9539
refl 405
law 9541
subst 9455 404 9363 9540 9542
subst 9360 9364 8999 9454 9543
refl 406
law 9545
subst 9359 405 8999 9544 9546
subst 8994 9341 9278 9358 9547
subst 8994 9278 9000 9340 9548
subst 8994 9000 408 9277 9549
gen 9550
gen 9551
gen 9552
mp 412 8988 9553
intro 9554
* 1131 5
* 1504 1
s 9557
= 9556 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
= 58 364
imp 9566 89
all 9567
spec 5117 193 1444
spec 220 1 1444
mp 220 9569 9570
= 113 127
imp 9572 89
all 9573
imp 9574 89
imp 635 186
imp 1206 9576
spec 8651 17 8652
spec 9577 112 9578
+ 193 5
= 9580 17
spec 421 5 1444
+ 6 17
= 9583 1
= 1 4019
subst 9585 7 4078 4178 4176
+ 216 5
spec 4150 1 4151
spec 4149 5 9588
= 9583 42
refl 9580
law 9591
subst 9590 193 216 4395 9592
subst 9584 9587 4078 9589 9593
subst 9584 4078 7 9586 9594
subst 9584 7 17 1444 9595
mp 9581 9582 9596
intro 9597
mp 423 9579 9598
mp 9575 9599 1444
mp 6412 9571 9600
* 2536 5
s 8913
= 9602 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
* 1131 1
* 1130 1130
* 1130 9612
s 9613
= 9611 9614
imp 9615 89
all 9616
= 216 1130
imp 9618 89
all 9619
imp 9620 89
spec 346 380 1444
= 216 568
imp 9623 89
all 9624
imp 9625 89
imp 229 9626
imp 6577 9627
spec 236 168 1444
spec 9628 364 9629
mp 6573 9630 6608
mp 5161 9631 1444
mp 9621 9622 9632
* 1097 5
s 8898
= 9634 9635
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
* 561 17
* 561 2535
* 9643 9644
+ 9645 5
* 2536 9646
= 9647 9603
imp 9648 89
all 9649
imp 9650 89
* 283 5
* 283 1130
* 9652 9653
+ 9654 1
spec 9640 9655 1444
* 1131 9655
* 1504 9654
s 9658
= 9657 9659
spec 9649 9654 1444
= 9647 1
* 1131 9654
+ 9663 9611
* 2536 9645
+ 9665 9602
= 9666 1
+ 9663 9614
* 2535 2535
* 2535 9669
s 9670
+ 9665 9671
= 9672 1
* 513 9654
s 9674
+ 9663 9675
* 795 9645
s 9677
+ 9665 9678
= 9679 1
+ 1131 513
* 9681 9654
s 9682
+ 2536 795
* 9684 9645
s 9685
* 1 9645
s 9687
= 9686 9688
= 1 1767
= 1767 1
+ 283 168
* 9692 512
s 9693
+ 561 283
* 9695 519
s 9696
= 9697 1
+ 1130 513
s 9699
= 1 9684
+ 2536 1
+ 2535 1
s 9703
= 9702 9704
spec 11 1130 1444
spec 9705 513 9706
refl 9681
law 9708
subst 9701 9681 9700 9707 9709
= 9697 193
* 9695 1
+ 571 288
= 9712 9713
+ 563 5
* 9715 1
+ 5833 59
= 9716 9717
all 9718
spec 80 283 1444
spec 9719 168 9720
spec 9714 512 9721
refl 9694
law 9723
subst 9711 9693 9699 9722 9724
subst 9698 9700 9681 9710 9725
* 1 519
s 9727
= 1767 9728
+ 283 17
s 9730
= 1 9695
addS 283 17
law 9733
refl 9692
law 9735
subst 9732 9692 9731 9734 9736
= 563 193
+ 561 112
= 1 9739
refl 9730
law 9741
subst 9740 9730 127 1444 9742
refl 561
law 9744
subst 9738 127 9730 9743 9745
subst 7198 9731 9692 9737 9746
refl 1504
law 9748
subst 9729 561 9692 9747 9749
subst 9691 9694 9681 9726 9750
subst 9690 1504 9681 9751 9749
refl 9683
law 9753
subst 9689 9681 1504 9752 9754
+ 9663 9674
s 9756
+ 9665 9677
s 9758
= 9759 193
= 1 9685
* 9684 1
* 2536 1
* 795 1
+ 9763 9764
= 9762 9765
+ 1097 5
* 9767 1
* 1097 1
+ 9769 59
= 9768 9770
all 9771
spec 80 1131 1444
spec 9772 513 9773
spec 9766 9654 9774
refl 9682
law 9776
subst 9761 9682 9756 9775 9777
refl 9757
law 9779
subst 9760 9756 9682 9778 9780
addS 9663 9674
law 9782
subst 9680 9757 9683 9781 9783
subst 9680 9683 9659 9755 9784
+ 9665 193
= 9672 9786
= 1 9677
= 9677 1
* 168 9652
* 512 9653
* 9790 9791
* 519 9644
* 1 9793
= 9794 9670
* 283 9643
= 1 9796
= 9796 1
* 168 5
* 283 9799
* 283 17
* 561 9801
= 9802 571
refl 9800
law 9804
subst 9803 9799 512 1444 9805
+ 9365 7655
+ 7679 9807
+ 5 9808
= 1 9802
= 9802 1
+ 5 7679
* 7824 9812
* 7174 7662
= 9814 1
+ 9812 9807
+ 7662 1
+ 17 9057
= 9817 9818
spec 6933 7679 6934
spec 9819 9807 9820
* 51 9812
* 112 9812
+ 9822 9823
* 51 7662
* 127 7662
+ 9825 9826
= 9827 1
+ 9812 9823
+ 7662 9826
= 9830 9817
= 9826 1
+ 7655 9365
+ 1 7680
= 9029 9834
spec 15 7655 1444
spec 9835 9365 9836
* 112 7679
+ 148 9838
* 127 7657
+ 146 9840
= 9841 1
+ 7655 9838
+ 7680 9840
= 9844 9029
= 9840 1
* 5 348
* 17 7650
= 9848 70
refl 9847
law 9850
subst 9849 348 7657 8078 9851
* 7655 17
* 7680 1
* 17 7526
= 9854 9855
spec 9093 112 9094
spec 9856 17 9857
* 148 17
* 146 112
= 9860 8173
refl 9859
law 9862
subst 9861 148 7655 8414 9863
= 1 9860
* 146 1
* 127 70
= 9866 9867
spec 8389 5 8390
spec 9868 17 9869
subst 9865 9859 9838 9870 9863
subst 9846 9859 9853 9864 9871
subst 9846 9853 9847 9858 9872
subst 9846 9847 9365 9852 9873
refl 9843
law 9875
subst 9845 9838 9365 9874 9876
+ 1 9840
= 9841 9878
refl 9839
law 9880
subst 9879 148 7655 8414 9881
subst 9842 9843 9833 9877 9882
* 127 25
+ 146 7526
= 9884 9885
* 364 8
+ 7528 7189
= 9887 9888
all 9889
spec 74 112 1444
spec 9890 5 9891
spec 9886 7679 9892
subst 9832 9839 9833 9883 9893
subst 9832 9833 9807 9837 9894
refl 9829
law 9896
subst 9831 9823 9807 9895 9897
+ 1 9826
= 9827 9899
= 9825 1
* 51 7679
+ 3209 9902
+ 732 8460
= 9904 1
+ 5 9902
+ 17 8460
= 9907 25
spec 56 7679 1444
refl 9906
law 9910
subst 9908 9902 7679 9909 9911
+ 1 8460
= 9904 9913
refl 9903
law 9915
subst 9914 3209 5 3216 9916
subst 9905 9906 9812 9912 9917
spec 8480 7679 8486
subst 9901 9903 9812 9918 9919
refl 9824
law 9921
subst 9900 9822 9812 9920 9922
subst 9828 9829 9816 9898 9923
spec 8576 9812 8577
subst 9815 9824 9816 9924 9925
subst 9815 9816 9809 9821 9926
* 7824 9799
* 7174 9801
= 9929 8574
= 9801 1
* 4138 5
* 7824 17
= 9933 1
+ 3209 69
+ 732 348
= 9936 1
+ 5 69
+ 17 348
= 9939 25
refl 9938
law 9941
subst 9940 69 7679 9266 9942
= 9936 9390
refl 9935
law 9945
subst 9944 3209 5 3216 9946
subst 9937 9938 9812 9943 9947
= 8555 8558
spec 3233 17 3234
spec 9949 5 9950
subst 9934 9935 9812 9948 9951
= 9801 3238
= 283 1
spec 4805 51 4806
= 1 8032
= 8032 1
= 8037 193
add0 17
law 9959
refl 4161
law 9961
subst 9958 4160 17 9960 9962
addS 17 0
law 9964
subst 9957 4161 168 9963 9965
refl 4095
law 9967
subst 9956 4095 168 9966 9968
subst 9954 4095 4138 9955 9969
refl 9799
law 9971
subst 9953 168 4138 9970 9972
subst 9931 9932 9812 9952 9973
refl 9928
law 9975
subst 9930 9799 9812 9974 9976
* 1 9801
= 9802 9978
subst 9979 283 7824 8050 9805
subst 9811 9928 9813 9977 9980
subst 9811 9813 9809 9927 9981
subst 9810 9800 9809 9982 9805
+ 5 7655
* 4138 9984
+ 17 7680
* 7824 9986
= 9987 1
+ 7679 9365
+ 9984 9989
+ 7657 9464
+ 9986 9991
= 9992 1
+ 7655 9989
+ 5 9994
+ 7680 9991
+ 17 9996
= 9997 25
= 9996 1
+ 7679 9833
+ 7680 9464
+ 7657 10001
= 10002 9057
refl 10000
law 10004
subst 10003 9833 9807 9837 10005
+ 7680 9057
+ 7657 9029
= 10007 10008
+ 7795 8
+ 7795 1
+ 5 10011
= 10010 10012
all 10013
spec 34 7655 1444
spec 10014 7679 10015
spec 10009 9365 10016
subst 9999 10000 9808 10006 10017
refl 9995
law 10019
subst 9998 9994 9808 10018 10020
+ 9986 1
+ 17 9029
= 10022 10023
spec 6933 7655 6934
spec 10024 9989 10025
subst 9993 9995 9809 10021 10026
* 51 9984
* 17 9984
+ 10028 10029
* 51 9986
* 112 9986
+ 10031 10032
= 10033 1
+ 9984 10029
+ 9986 10032
= 10036 10022
= 10032 1
+ 69 9500
* 112 7680
+ 348 10040
= 10041 1
+ 7679 9500
+ 7657 10040
= 10044 9057
= 10040 1
* 7679 112
spec 9131 112 9132
* 348 127
= 10049 7518
refl 9510
law 10051
subst 10050 69 7679 9266 10052
= 1 10049
spec 9408 112 9409
subst 10054 9510 9500 10055 10052
subst 10046 9510 10047 10053 10056
subst 10046 10047 9365 10048 10057
refl 10043
law 10059
subst 10045 9500 9365 10058 10060
+ 1 10040
= 10041 10062
refl 10039
law 10064
subst 10063 69 7679 9266 10065
subst 10042 10043 9989 10061 10066
* 112 25
+ 348 238
= 10068 10069
spec 7883 5 7884
spec 10070 7655 10071
subst 10038 10039 9989 10067 10072
refl 10035
law 10074
subst 10037 10029 9989 10073 10075
+ 1 10032
= 10033 10077
= 10031 1
+ 3209 9168
* 51 7680
+ 732 10081
= 10082 1
+ 5 9168
+ 17 10081
= 10085 25
spec 56 7655 1444
refl 10084
law 10088
subst 10086 9168 7655 10087 10089
+ 1 10081
= 10082 10091
refl 10080
law 10093
subst 10092 3209 5 3216 10094
subst 10083 10084 9984 10090 10095
spec 8480 7655 8486
subst 10079 10080 9984 10096 10097
refl 10030
law 10099
subst 10078 10028 9984 10098 10100
subst 10034 10035 9990 10076 10101
spec 9949 9984 9950
subst 9988 10030 9990 10102 10103
subst 9988 9990 9809 10027 10104
* 4138 9652
* 7824 9643
= 10107 8555
= 9643 1
* 7824 5
* 7174 17
= 10111 1
+ 3209 148
+ 732 146
= 10114 1
+ 5 148
+ 17 146
= 10117 25
refl 10116
law 10119
subst 10118 148 7655 8414 10120
+ 1 146
= 10114 10122
refl 10113
law 10124
subst 10123 3209 5 3216 10125
subst 10115 10116 9984 10121 10126
spec 8576 5 8577
subst 10112 10113 9984 10127 10128
= 9643 3238
refl 9652
law 10131
subst 10130 283 7824 8050 10132
subst 10109 10110 9984 10129 10133
refl 10106
law 10135
subst 10108 9652 9984 10134 10136
* 1 9643
= 9796 10138
refl 9790
law 10140
subst 10139 168 4138 9970 10141
subst 9798 10106 9985 10137 10142
subst 9798 9985 9809 10105 10143
subst 9798 9809 9800 9983 10144
subst 9798 9800 1130 9806 10145
subst 9797 9790 1130 10146 10141
* 2535 1
= 10148 9670
= 1 9793
= 9793 1
* 512 283
* 10152 1130
* 519 561
* 10154 2535
* 1 2535
= 10155 10156
* 519 1
= 10158 9727
spec 66 512 1444
spec 10159 283 10160
refl 10153
law 10162
subst 10157 10152 1130 10161 10163
= 1 10155
* 10154 1
* 519 571
= 10166 10167
* 690 5
* 10169 1
* 690 59
= 10170 10171
all 10172
spec 86 512 1444
spec 10173 283 10174
spec 10168 1130 10175
subst 10165 10153 9791 10176 10163
subst 10151 10153 9612 10164 10177
refl 9791
law 10179
subst 10150 9791 9612 10178 10180
refl 9613
law 10182
subst 10149 9612 9791 10181 10183
subst 9795 1130 9790 10147 10184
* 9643 1
* 795 10186
* 9796 10158
= 10187 10188
* 1697 59
* 690 1
* 568 10191
= 10190 10192
all 10193
* 5829 59
* 4484 70
= 10195 10196
all 10197
all 10198
spec 354 168 1444
spec 10199 512 10200
spec 10194 9652 10201
spec 10189 9653 10202
subst 9789 9792 9613 10185 10203
refl 9674
law 10205
subst 9788 9674 9613 10204 10206
refl 9668
law 10208
subst 9787 9613 9674 10207 10209
subst 9673 9676 9659 9785 10210
+ 9665 1
= 9666 10212
refl 9664
law 10214
subst 10213 9611 9614 1444 10215
subst 9667 9668 9659 10211 10216
+ 9645 1
* 2536 10218
+ 9665 9763
= 10219 10220
* 1097 8
+ 9634 9769
= 10222 10223
all 10224
spec 74 1131 1444
spec 10225 9654 10226
spec 10221 1 10227
subst 9662 9664 9659 10217 10228
mp 9660 9661 10229
intro 10230
mp 9651 9656 10231
intro 10232
mp 9642 1444 10233
intro 10234
gen 10235
mp 9617 9633 10236
intro 10237
dne 10238
mp 9610 1444 10239
intro 10240
gen 10241
mp 9568 9601 10242
intro 10243
dne 10244
mp 9565 1444 10245
intro 10246
gen 10247
mp 378 1444 10248
intro 10249
dne 10250
intro 10251
intro 10252
intro 10253
intro 10254
gen 10255
gen 10256
gen 10257
gen 10258
mp 401 9555 10259
intro 10260
* 7650 69
= 10262 1
* 112 83
* 112 69
* 127 10265
= 10266 1
* 112 7985
* 146 148
= 1 10269
spec 9868 70 9869
refl 350
law 10272
subst 10270 350 10268 10271 10273
= 10266 7526
= 10265 1
* 17 148
= 1 10277
= 10277 1
= 10277 70
refl 7985
law 10281
subst 10280 70 3238 9117 10282
subst 10279 9498 9361 9519 10283
subst 10278 7985 9361 10284 10282
* 17 64
= 9838 1
* 1 69
= 9847 59
refl 10288
law 10290
subst 10289 69 7679 9266 10291
* 3238 5
spec 9109 5 9110
* 70 5
= 9859 3238
refl 10295
law 10297
subst 10296 70 3238 9117 10298
= 1 9859
spec 9092 5 9122
subst 10300 10295 10286 10301 10298
subst 10287 10295 10293 10299 10302
subst 10287 10293 10288 10294 10303
subst 10287 10288 9361 10292 10304
= 10265 238
refl 83
law 10307
subst 10306 59 64 9085 10308
subst 10276 10286 9361 10305 10309
subst 10276 9361 7985 10285 10310
refl 10264
law 10312
subst 10275 83 7985 10311 10313
subst 10267 10268 350 10274 10314
spec 8388 59 8391
subst 10263 10264 350 10315 10316
gen 10317
gen 10318
gen 10319
gen 10320
mp 355 10261 10321
intro 10322
spec 337 1 1444
mp 229 10324 1444
* 168 1
* 17 8995
s 10327
= 10326 10328
imp 10329 89
all 10330
imp 10331 89
s 59
* 6 10333
= 10334 341
spec 10330 10333 1444
s 64
* 193 10337
* 1 1
* 1 10339
s 10340
= 10338 10341
subst 3197 5 193 1444 3199
* 6 5
s 10344
* 839 10345
= 10346 1
+ 10339 10340
+ 10339 10348
+ 10339 10349
+ 1 10350
+ 1 10351
+ 1 10352
+ 51 10353
+ 51 10354
* 193 193
* 193 10356
s 10357
* 6 6
* 6 10359
s 10360
= 1 10361
= 10361 1
+ 10354 51
+ 339 340
+ 339 10365
+ 339 10366
+ 5 10367
+ 5 10368
+ 5 10369
+ 51 10370
+ 10371 51
= 10372 1
+ 10353 51
+ 51 10374
+ 10370 51
+ 51 10376
= 10377 216
= 10376 1
+ 51 10352
+ 1 10380
spec 4089 10352 4091
+ 10352 51
+ 1 10383
+ 10369 51
+ 5 10385
= 10386 8
= 10385 1
+ 51 10351
+ 1 10389
spec 4089 10351 4091
+ 10351 51
+ 1 10392
+ 10368 51
+ 5 10394
= 10395 8
= 10394 1
+ 51 10350
+ 1 10398
spec 4089 10350 4091
+ 10350 51
+ 1 10401
+ 10367 51
+ 5 10403
= 10404 8
= 10403 1
+ 51 10349
+ 10339 10407
+ 339 216
+ 339 1
+ 51 10410
= 10409 10411
+ 8995 8
+ 8995 1
+ 5 10414
= 10413 10415
all 10416
spec 34 10339 1444
spec 10417 51 10418
spec 10412 10349 10419
+ 10349 51
+ 10339 10421
+ 10366 51
+ 339 10423
= 10424 10410
= 10423 1
+ 51 10348
+ 10339 10427
spec 10412 10348 10419
+ 10348 51
+ 10339 10430
+ 10365 51
+ 339 10432
= 10433 10410
= 10432 1
+ 51 10340
+ 10339 10436
spec 10412 10340 10419
+ 10340 51
+ 10339 10439
+ 340 51
+ 339 10441
= 10442 10410
+ 340 1
+ 1 340
= 10444 10445
spec 15 10340 1444
spec 10446 51 10447
refl 10440
law 10449
subst 10443 10439 10436 10448 10450
+ 10365 1
+ 339 10444
= 10452 10453
+ 8995 5
+ 10455 1
= 10456 10413
all 10457
spec 23 10339 1444
spec 10458 10340 10459
spec 10454 51 10460
subst 10435 10440 10437 10451 10461
subst 10435 10437 10427 10438 10462
refl 10431
law 10464
subst 10434 10430 10427 10463 10465
+ 10366 1
+ 339 10452
= 10467 10468
spec 10458 10348 10459
spec 10469 51 10470
subst 10426 10431 10428 10466 10471
subst 10426 10428 10407 10429 10472
refl 10422
law 10474
subst 10425 10421 10407 10473 10475
+ 10367 1
+ 339 10467
= 10477 10478
spec 10458 10349 10459
spec 10479 51 10480
subst 10406 10422 10408 10476 10481
subst 10406 10408 10398 10420 10482
refl 10402
law 10484
subst 10405 10401 10398 10483 10485
+ 10368 1
+ 5 10477
= 10487 10488
spec 22 10350 4106
spec 10489 51 10490
subst 10397 10402 10399 10486 10491
subst 10397 10399 10389 10400 10492
refl 10393
law 10494
subst 10396 10392 10389 10493 10495
+ 10369 1
+ 5 10487
= 10497 10498
spec 22 10351 4106
spec 10499 51 10500
subst 10388 10393 10390 10496 10501
subst 10388 10390 10380 10391 10502
refl 10384
law 10504
subst 10387 10383 10380 10503 10505
+ 10370 1
+ 5 10497
= 10507 10508
spec 22 10352 4106
spec 10509 51 10510
subst 10379 10384 10381 10506 10511
subst 10379 10381 10354 10382 10512
refl 10375
law 10514
subst 10378 10374 10354 10513 10515
+ 10371 1
+ 51 10507
= 10517 10518
spec 4150 10353 4151
spec 10519 51 10520
subst 10373 10375 10355 10516 10521
s 10354
= 1 10372
+ 10354 0
s 10525
+ 10371 0
s 10527
= 10528 193
add0 10354
law 10530
refl 10526
law 10532
subst 10529 10525 10354 10531 10533
addS 10354 0
law 10535
subst 10373 10526 10523 10534 10536
refl 10364
law 10538
subst 10524 10364 10523 10537 10539
= 10361 193
= 10360 1
+ 1 10339
+ 1 10543
+ 51 10544
* 216 10545
+ 5 339
+ 5 10547
+ 51 10548
* 3229 10549
= 10550 1
+ 1 10349
+ 10545 10552
+ 5 10366
+ 10549 10554
= 10555 1
+ 10544 10552
+ 51 10557
+ 10548 10554
+ 51 10559
= 10560 216
= 10559 1
+ 10543 10552
+ 1 10563
+ 10547 10554
+ 5 10565
= 10566 8
= 10565 1
+ 10339 10552
+ 1 10569
+ 339 10554
+ 5 10571
= 10572 8
+ 339 8
+ 5 10410
= 10574 10575
spec 10417 1 10418
spec 10576 10349 10577
refl 10570
law 10579
subst 10573 10569 10351 10578 10580
+ 10547 1
= 10582 10575
spec 22 10339 4106
spec 10583 10552 10584
subst 10568 10570 10352 10581 10585
refl 10564
law 10587
subst 10567 10563 10352 10586 10588
+ 10548 1
+ 5 10582
= 10590 10591
spec 22 10543 4106
spec 10592 10552 10593
subst 10562 10564 10353 10589 10594
refl 10558
law 10596
subst 10561 10557 10353 10595 10597
+ 10549 1
+ 51 10590
= 10599 10600
spec 4150 10544 4151
spec 10601 10552 10602
subst 10556 10558 10354 10598 10603
* 51 10545
* 1 10545
+ 10605 10606
* 51 10549
* 5 10549
+ 10608 10609
= 10610 1
+ 10545 10606
+ 10549 10609
= 10613 10599
= 10609 1
* 1 10544
+ 52 10616
* 5 10548
+ 7025 10618
= 10619 1
+ 1 10616
+ 5 10618
= 10622 8
= 10618 1
* 1 10543
+ 10339 10625
* 5 10547
+ 339 10627
= 10628 10410
* 5 8
+ 339 59
= 10630 10631
spec 73 1 7079
spec 10632 10339 10633
refl 10626
law 10635
subst 10629 10625 10348 10634 10636
spec 10632 10543 10633
subst 10624 10626 10349 10637 10638
refl 10621
law 10640
subst 10623 10616 10349 10639 10641
+ 1 10618
= 10619 10643
refl 10617
law 10645
subst 10644 52 1 7087 10646
subst 10620 10621 10552 10642 10647
spec 7094 10544 7095
subst 10615 10617 10552 10648 10649
refl 10612
law 10651
subst 10614 10606 10552 10650 10652
+ 1 10609
= 10610 10654
= 10608 1
* 51 10544
+ 9165 10657
* 51 10548
+ 9165 10659
= 10660 1
+ 51 10657
+ 51 10659
= 10663 216
= 10659 1
* 51 10543
+ 55 10666
* 51 10547
+ 3209 10668
= 10669 1
+ 1 10666
+ 5 10668
= 10672 8
= 10668 1
* 51 10339
+ 55 10675
* 51 339
+ 3209 10677
= 10678 1
+ 1 10675
+ 5 10677
= 10681 8
spec 56 10339 1444
refl 10680
law 10684
subst 10682 10675 10339 10683 10685
+ 1 10677
= 10678 10687
refl 10676
law 10689
subst 10688 55 1 7585 10690
subst 10679 10680 10543 10686 10691
spec 8484 1 8485
spec 8483 10339 10693
subst 10674 10676 10543 10692 10694
refl 10671
law 10696
subst 10673 10666 10543 10695 10697
+ 1 10668
= 10669 10699
refl 10667
law 10701
subst 10700 55 1 7585 10702
subst 10670 10671 10544 10698 10703
spec 8483 10543 10693
subst 10665 10667 10544 10704 10705
refl 10662
law 10707
subst 10664 10657 10544 10706 10708
+ 1 10659
= 10660 10710
refl 10658
law 10712
subst 10711 9165 51 9180 10713
subst 10661 10662 10545 10709 10714
spec 9187 10544 9188
subst 10656 10658 10545 10715 10716
refl 10607
law 10718
subst 10655 10605 10545 10717 10719
subst 10611 10612 10553 10653 10720
spec 3233 1 3234
spec 3232 10545 10722
subst 10551 10607 10553 10721 10723
subst 10551 10553 10354 10604 10724
* 216 10356
* 3229 10359
= 10727 3230
= 10359 1
* 216 216
* 3229 3229
= 10731 1
+ 216 10543
spec 4149 10543 9588
* 1 216
+ 9185 10735
* 51 3229
* 5 3229
+ 10737 10738
= 10739 1
+ 216 10735
+ 3229 10738
= 10742 4137
= 10738 1
+ 52 10339
+ 7025 339
+ 1 339
= 10746 10747
refl 10745
law 10749
subst 10748 52 1 7087 10750
spec 7094 1 7095
subst 10744 10745 10543 10751 10752
refl 10741
law 10754
subst 10743 10735 10543 10753 10755
+ 1 10738
= 10739 10757
= 10737 1
+ 9165 3209
= 10760 1
+ 51 55
+ 51 3209
= 10763 216
refl 10762
law 10765
subst 10764 55 1 7585 10766
+ 1 3209
= 10760 10768
refl 9186
law 10770
subst 10769 9165 51 9180 10771
subst 10761 10762 216 10767 10772
spec 9187 1 9188
subst 10759 9186 216 10773 10774
refl 10736
law 10776
subst 10758 9185 216 10775 10777
subst 10740 10741 10733 10756 10778
spec 3232 216 10722
subst 10732 10736 10733 10779 10780
subst 10732 10733 10545 10734 10781
* 216 193
* 3229 6
= 10784 3230
refl 10783
law 10786
subst 10785 193 216 4395 10787
* 1 6
= 10359 10789
refl 10356
law 10791
subst 10790 193 216 4395 10792
subst 10729 10783 10730 10788 10793
subst 10729 10730 10545 10782 10794
refl 10726
law 10796
subst 10728 10356 10545 10795 10797
* 1 10359
= 10360 10799
refl 10357
law 10801
subst 10800 193 216 4395 10802
subst 10542 10726 10546 10798 10803
subst 10542 10546 10354 10725 10804
refl 10358
law 10806
subst 10541 10357 10354 10805 10807
subst 10363 10523 10364 10540 10808
subst 10363 10364 10355 10522 10809
subst 10362 10358 10355 10810 10807
+ 51 216
+ 51 10543
* 10812 10813
+ 51 3229
+ 51 10547
* 10815 10816
= 10817 1
+ 1 10552
+ 51 10819
+ 10813 10820
+ 5 10554
+ 51 10822
+ 10816 10823
= 10824 1
+ 10543 10820
+ 51 10826
+ 10547 10823
+ 51 10828
= 10829 216
= 10828 1
+ 10339 10820
+ 1 10832
+ 339 10823
+ 5 10834
= 10835 8
= 10834 1
+ 10339 10819
+ 51 10838
+ 339 10822
+ 51 10840
= 10841 216
= 10840 1
spec 10576 10552 10577
subst 10843 10570 10352 10581 10844
refl 10839
law 10846
subst 10842 10838 10352 10845 10847
spec 10412 10819 10419
subst 10837 10839 10380 10848 10849
refl 10833
law 10851
subst 10836 10832 10380 10850 10852
spec 10583 10820 10584
subst 10831 10833 10381 10853 10854
subst 10831 10381 10354 10382 10855
refl 10827
law 10857
subst 10830 10826 10354 10856 10858
+ 10816 1
+ 51 10582
= 10860 10861
spec 4150 10543 4151
spec 10862 10820 10863
subst 10825 10827 10355 10859 10864
* 51 10813
* 216 10813
+ 10866 10867
* 51 10816
* 3229 10816
+ 10869 10870
= 10871 1
+ 10813 10867
+ 10816 10870
= 10874 10860
= 10870 1
+ 1 10348
+ 10813 10877
+ 5 10365
+ 10816 10879
= 10880 1
+ 10543 10877
+ 51 10882
+ 10547 10879
+ 51 10884
= 10885 216
= 10884 1
+ 10339 10877
+ 1 10888
+ 339 10879
+ 5 10890
= 10891 8
spec 10576 10348 10577
refl 10889
law 10894
subst 10892 10888 10552 10893 10895
spec 10583 10877 10584
subst 10887 10889 10819 10896 10897
refl 10883
law 10899
subst 10886 10882 10819 10898 10900
spec 10862 10877 10863
subst 10881 10883 10820 10901 10902
* 1 10813
+ 10866 10904
* 5 10816
+ 10869 10906
= 10907 1
+ 10813 10904
+ 10816 10906
= 10910 10860
= 10906 1
+ 52 10625
+ 7025 10627
= 10914 1
+ 1 10625
+ 5 10627
= 10917 8
refl 10916
law 10919
subst 10918 10625 10348 10634 10920
+ 1 10627
= 10914 10922
refl 10913
law 10924
subst 10923 52 1 7087 10925
subst 10915 10916 10877 10921 10926
spec 7094 10543 7095
subst 10912 10913 10877 10927 10928
refl 10909
law 10930
subst 10911 10904 10877 10929 10931
+ 1 10906
= 10907 10933
= 10869 1
+ 9165 10666
+ 9165 10668
= 10937 1
+ 51 10666
+ 51 10668
= 10940 216
refl 10939
law 10942
subst 10941 10666 10543 10695 10943
= 10937 10699
refl 10936
law 10946
subst 10945 9165 51 9180 10947
subst 10938 10939 10813 10944 10948
spec 9187 10543 9188
subst 10935 10936 10813 10949 10950
refl 10905
law 10952
subst 10934 10866 10813 10951 10953
subst 10908 10909 10878 10932 10954
spec 3232 10813 10722
subst 10876 10905 10878 10955 10956
subst 10876 10878 10820 10903 10957
refl 10873
law 10959
subst 10875 10867 10820 10958 10960
+ 1 10870
= 10871 10962
refl 10868
law 10964
subst 10963 10866 10813 10951 10965
subst 10872 10873 10821 10961 10966
* 10815 1
+ 55 3230
= 10968 10969
spec 3233 216 3234
spec 10970 10813 10971
subst 10818 10868 10821 10967 10972
subst 10818 10821 10355 10865 10973
* 193 1
s 10975
* 10812 10976
* 10815 10345
= 10978 10968
= 10345 1
+ 10543 51
+ 10547 51
= 10982 1
+ 51 10339
+ 1 10984
spec 4089 10339 4091
+ 10339 51
+ 1 10987
+ 339 51
+ 5 10989
= 10990 8
= 10410 10747
spec 15 10339 1444
spec 10992 51 10993
refl 10988
law 10995
subst 10991 10987 10984 10994 10996
spec 10583 51 10584
subst 10983 10988 10985 10997 10998
subst 10983 10985 10813 10986 10999
s 10543
= 1 10982
+ 10543 0
s 11003
+ 10547 0
s 11005
= 11006 193
add0 10543
law 11008
refl 11004
law 11010
subst 11007 11003 10543 11009 11011
addS 10543 0
law 11013
subst 10983 11004 11001 11012 11014
refl 10981
law 11016
subst 11002 10981 11001 11015 11017
= 10345 193
= 10344 1
* 216 1
* 3229 5
= 11022 1
+ 55 10339
+ 3209 339
= 11025 10747
refl 11024
law 11027
subst 11026 55 1 7585 11028
spec 3232 1 10722
subst 11023 11024 10543 11029 11030
= 10344 64
refl 10975
law 11033
subst 11032 193 216 4395 11034
subst 11020 11021 10543 11031 11035
refl 10976
law 11037
subst 11019 10975 10543 11036 11038
subst 10980 11001 10981 11018 11039
subst 10980 10981 10813 11000 11040
refl 10977
law 11042
subst 10979 10976 10813 11041 11043
* 1 10345
= 10346 11045
s 193
= 839 1
+ 216 51
+ 3229 51
= 11050 1
+ 51 4376
+ 51 4093
= 11053 216
refl 11052
law 11055
subst 11054 4376 216 4378 11056
spec 4149 51 9588
subst 11051 11052 10812 11057 11058
s 216
= 1 11050
+ 216 0
s 11062
+ 3229 0
s 11064
= 11065 193
add0 216
law 11067
refl 11063
law 11069
subst 11066 11062 216 11068 11070
addS 216 0
law 11072
subst 11051 11063 11060 11071 11073
refl 11049
law 11075
subst 11061 11049 11060 11074 11076
= 839 193
refl 11047
law 11079
subst 11078 193 216 4395 11080
subst 11048 11060 11049 11077 11081
subst 11048 11049 10812 11059 11082
* 11047 10976
refl 11084
law 11085
subst 11046 11047 10812 11083 11086
subst 10347 10977 10814 11044 11087
subst 10347 10814 10355 10974 11088
subst 10347 10355 10358 10811 11089
subst 10342 193 5 10343 11090
mp 10335 10336 11091
intro 11092
mp 10332 1444 11093
intro 11094
gen 11095
mp 196 10325 11096
intro 11097
dne 11098
intro 11099
gen 11100
mp 347 10323 11101
intro 11102
spec 198 1 1444
imp 229 1465
spec 189 0 1444
spec 11105 1 11106
mp 229 11107 1444
subst 3368 1 0 1444 3429
mp 1464 11108 11109
intro 11110
mp 192 11104 11111
intro 11112
gen 11113
mp 338 11103 11114
intro 11115
imp 316 89
all 11117
= 5642 17
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
imp 616 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
* 193 5
spec 300 11129 1444
spec 11128 17 11130
imp 624 89
all 11132
imp 11133 89
spec 11132 1 1444
imp 5649 624
* 381 1
+ 11137 5
= 11138 512
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
imp 4651 11143
imp 11144 89
imp 11145 5027
all 11146
= 309 519
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 307 11152
imp 11153 89
= 519 318
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 307 11159
imp 11160 89
imp 11154 11161
all 11162
all 11163
spec 329 112 1444
spec 11164 17 11165
spec 11147 5 11166
spec 11136 1 11167
mp 316 11168 1444
mp 325 11135 11169
intro 11170
mp 11134 1444 11171
intro 11172
gen 11173
mp 11118 11131 11174
intro 11175
dne 11176
gen 11177
gen 11178
gen 11179
mp 336 11116 11180
intro 11181
mp 315 1444 5772
intro 11183
dne 11184
mp 307 1444 11185
mp 313 1444 1444
intro 11187
intro 11188
mp 315 1444 11189
intro 11190
dne 11191
spec 464 1 1444
= 1 5785
subst 11194 309 127 1444 5793
subst 3571 309 318 5794 11195
mp 319 11193 11196
intro 11197
mp 466 1444 11198
intro 11199
gen 11200
mp 312 11192 11201
intro 11202
dne 11203
mp 322 11186 11204
intro 11205
intro 11206
gen 11207
gen 11208
gen 11209
gen 11210
mp 330 11182 11211
intro 11212
= 289 168
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 287 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 299 11223
all 11224
= 7 168
imp 11226 89
all 11227
imp 11228 89
+ 10326 5
= 11230 0
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 11229 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
ind 299
+ 58 0
= 11242 0
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 220 11247
imp 11248 89
spec 11238 0 1444
mp 220 1444 9570
* 193 0
+ 11252 0
= 11253 0
spec 11244 0 1444
* 6 0
+ 11256 0
= 11257 1
mul0 193
law 11259
add0 11252
law 11261
subst 11258 11252 0 11260 11262
mp 11254 11255 11263
intro 11264
mp 11246 11251 11265
intro 11266
mp 11249 11250 11267
intro 11268
mp 11240 11241 11269
+ 571 5
= 11271 283
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
imp 8673 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
mp 293 1444 1444
intro 11282
intro 11283
mp 295 1444 11284
intro 11285
dne 11286
+ 5833 5
= 11288 561
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
imp 8759 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
= 6 283
imp 11299 89
= 881 561
imp 11301 89
all 11302
imp 11303 89
+ 571 168
= 11305 283
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11304 11310
imp 11311 89
spec 11296 6 1444
imp 1610 89
= 1578 5
imp 11315 89
all 11316
imp 11317 89
imp 11314 11318
imp 1549 11319
spec 210 6 1444
spec 11320 283 11321
mp 4995 11322 1444
mp 11300 11323 1444
mp 11304 1444 11324
+ 288 6
= 11326 168
spec 11307 1 1444
+ 568 168
= 11329 1
s 289
s 5816
= 11332 193
refl 11331
law 11334
subst 11333 289 17 1444 11335
addS 288 5
law 11337
subst 11330 11331 168 11336 11338
mp 11327 11328 11339
intro 11340
mp 11309 11325 11341
intro 11342
mp 11312 11313 11343
intro 11344
mp 11298 1444 11345
intro 11346
+ 571 0
= 11348 283
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 6577 11353
imp 11354 89
spec 11296 0 1444
spec 220 112 1444
mp 6577 1444 11357
* 283 193
+ 11359 0
= 11360 168
spec 11350 193 1444
+ 6260 0
= 11363 1
+ 288 283
= 6104 1
+ 64 1
+ 64 168
= 11367 11368
= 1 561
= 1 168
refl 6
law 11372
subst 11371 6 283 1444 11373
refl 283
law 11375
subst 11370 283 6 11374 11376
+ 58 6
refl 11378
law 11379
subst 11369 6 283 11377 11380
subst 11366 11326 168 11339 11381
mulS 283 1
law 11383
add0 11359
law 11385
subst 11364 11359 11365 11384 11386
subst 11364 11365 168 11382 11387
mp 11361 11362 11388
intro 11389
mp 11352 11358 11390
intro 11391
mp 11355 11356 11392
intro 11393
mp 11298 1444 11394
intro 11395
mp 11300 11347 11396
intro 11397
dne 11398
mp 11298 1444 11399
intro 11400
gen 11401
mp 292 11287 11402
intro 11403
dne 11404
intro 11405
mp 295 1444 5993
intro 11407
dne 11408
mp 287 11406 11409
mp 11281 1444 11410
intro 11411
gen 11412
mp 298 1444 11413
intro 11414
dne 11415
intro 11416
gen 11417
mp 11225 11270 11418
gen 11419
mp 301 11213 11420
intro 11421
= 8 283
imp 11423 89
all 11424
imp 11425 89
imp 11426 268
imp 229 11427
all 11428
imp 11429 272
imp 11430 89
imp 11431 89
imp 229 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 280 11437
all 11438
imp 2331 268
imp 229 11440
all 11441
imp 11442 200
imp 11443 89
imp 11444 89
imp 229 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
ind 280
= 59 168
imp 11452 89
all 11453
imp 11454 89
imp 2331 11455
imp 229 11456
all 11457
imp 102 89
imp 11458 11459
imp 11460 89
imp 11461 89
imp 220 11462
imp 11463 89
spec 11448 193 1444
spec 2262 1 2263
spec 2261 0 11466
mp 229 11467 1444
mp 2331 11468 1444
mp 2252 2253 11469
intro 11470
dne 11471
intro 11472
intro 11473
gen 11474
mp 11458 1444 11475
mp 102 11476 5624
intro 11477
mp 11461 11251 11478
intro 11479
mp 11464 11465 11480
intro 11481
mp 11450 11451 11482
= 8 561
imp 11484 89
all 11485
imp 11486 89
imp 11487 268
imp 229 11488
all 11489
imp 635 89
imp 11490 11491
imp 11492 89
imp 11493 89
imp 229 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
* 5 168
= 216 11500
imp 11501 89
all 11502
imp 11503 89
* 17 283
= 59 11505
imp 11506 89
all 11507
imp 11508 89
imp 11426 11509
imp 229 11510
all 11511
= 113 11500
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11512 11517
imp 11518 89
imp 11519 89
imp 11504 11520
imp 11521 89
spec 11497 10789 1444
= 216 168
imp 11524 89
all 11525
imp 11526 89
spec 236 1 1444
spec 235 6 11528
mp 229 11529 1444
spec 220 5 1444
mp 11527 11530 11531
mp 11504 1444 11532
imp 11371 89
= 70 112
imp 11535 89
all 11536
imp 11537 89
= 70 148
imp 11539 89
all 11540
imp 11541 89
imp 11538 11542
spec 249 1 1444
spec 248 5 11544
spec 11543 168 11545
imp 363 416
imp 229 11547
spec 11548 1 1444
mp 229 11549 1444
spec 251 17 8881
spec 209 168 6366
mp 11426 11552 1444
mp 11534 11553 1444
mp 287 11551 11554
mp 264 11550 11555
mp 268 11546 11556
mp 11509 1444 11557
intro 11558
= 64 11500
spec 11507 5 1444
= 3238 11505
subst 3368 1 168 1444 3429
* 1 283
= 288 11564
spec 66 168 1444
spec 11565 5 11566
subst 11562 168 1 11563 11567
mp 11560 11561 11568
intro 11569
mp 11509 1444 11570
intro 11571
mp 11534 11559 11572
intro 11573
dne 11574
intro 11575
intro 11576
gen 11577
mp 11512 1444 11578
= 8 11500
imp 11580 89
all 11581
imp 11582 89
spec 4797 1 4798
spec 6527 10789 11584
mp 121 11585 1444
spec 259 1 1444
spec 258 6 11587
mp 11527 11588 11531
mp 11583 11586 11589
mp 11516 11579 11590
intro 11591
mp 11519 11533 11592
intro 11593
mp 11522 11523 11594
intro 11595
intro 11596
mp 121 1444 1444
intro 11598
intro 11599
mp 273 1444 11600
intro 11601
dne 11602
mp 121 11597 11603
intro 11604
mp 271 1444 1444
intro 11606
intro 11607
mp 273 1444 11608
intro 11609
dne 11610
mp 271 11605 11611
intro 11612
mp 274 1444 1444
intro 11614
intro 11615
mp 276 1444 11616
intro 11617
dne 11618
mp 274 11613 11619
intro 11620
mp 276 1444 4956
intro 11622
dne 11623
mp 229 11621 11624
intro 11625
mp 277 11626 1444
mp 11499 1444 11627
intro 11628
gen 11629
mp 279 1444 11630
intro 11631
dne 11632
intro 11633
gen 11634
mp 11439 11483 11635
gen 11636
mp 282 11422 11637
intro 11638
+ 7028 1
= 11640 69
imp 11641 89
all 11642
imp 11643 89
= 25 7028
imp 11645 89
all 11646
imp 11647 89
= 113 7869
imp 11649 89
all 11650
imp 11651 89
+ 7869 1
= 11653 5
imp 11654 89
all 11655
imp 11656 89
imp 11657 121
imp 11652 11658
spec 6528 7025 6529
spec 11659 59 11660
= 5 7025
spec 6373 7025 6374
= 1 7028
refl 7025
law 11665
subst 11664 7025 5 7051 11666
mp 11662 11663 11667
mp 11648 11661 11668
= 11653 148
imp 11670 89
all 11671
imp 11672 89
imp 229 11673
imp 2597 11674
= 147 7880
imp 11676 89
all 11677
imp 11678 89
imp 108 11679
imp 6569 11680
all 11681
= 2118 112
imp 11683 89
all 11684
imp 11685 89
* 364 17
+ 11687 1
= 11688 148
imp 11689 89
all 11690
imp 11691 89
imp 108 11692
imp 11686 11693
all 11694
all 11695
spec 157 5 1444
spec 11696 5 11697
spec 11682 51 11698
spec 11675 1 11699
mp 4987 11700 4989
mp 229 11701 1444
mp 11644 11669 11702
intro 11703
gen 11704
gen 11705
mp 260 11639 11706
intro 11707
+ 4095 1
= 11709 4093
imp 11710 89
all 11711
imp 11712 89
= 7747 18
imp 11714 89
all 11715
imp 11716 89
imp 11717 6525
all 11718
spec 166 5 1444
spec 11719 1 11720
spec 164 51 11721
= 169 4093
imp 11723 89
all 11724
imp 11725 89
= 11709 168
imp 11727 89
all 11728
imp 11729 89
+ 8032 1
= 11731 283
imp 11732 89
all 11733
imp 11734 89
= 11731 5
imp 11736 89
all 11737
imp 11738 89
imp 1549 11739
imp 11735 11740
+ 7199 1
= 11742 17
imp 11743 89
all 11744
imp 11745 89
= 11742 5
imp 11747 89
all 11748
imp 11749 89
imp 108 11750
imp 11746 11751
all 11752
spec 125 4093 1444
spec 11753 6 11754
spec 11741 4376 11755
= 4093 6
imp 4157 11739
spec 110 4093 1444
spec 11758 6 11759
subst 11371 6 3229 4174 11373
subst 4157 3229 6 11761 4100
mp 11757 11760 11762
mp 11730 11756 11763
= 7 4093
imp 11765 89
all 11766
imp 11767 89
= 665 168
imp 11769 89
all 11770
imp 11771 89
imp 186 1549
imp 11772 11773
spec 1562 193 1563
spec 11774 4376 11775
mp 173 11776 1444
= 193 4376
imp 4375 186
spec 110 193 1444
spec 11779 4376 11780
subst 4379 4376 216 4378 4393
subst 4375 216 4376 11782 4395
mp 11778 11781 11783
mp 11768 11777 11784
mp 11726 11764 11785
mp 11713 11722 11786
intro 11787
gen 11788
gen 11789
mp 253 11708 11790
intro 11791
= 7526 348
imp 11793 89
all 11794
imp 11795 89
* 112 64
= 11797 69
spec 11794 64 1444
* 127 7679
= 11800 1
* 238 5
* 7880 17
= 11803 3238
refl 11802
law 11805
subst 11804 238 17 1444 11806
= 1 11803
spec 8389 1 8390
spec 7915 5 11809
subst 11808 11802 11797 11810 11806
subst 11801 11802 69 11807 11811
mp 11798 11799 11812
intro 11813
mp 11796 1444 11814
intro 11815
gen 11816
mp 241 1444 11817
intro 11818
dne 11819
intro 11820
gen 11821
gen 11822
gen 11823
mp 250 11792 11824
intro 11825
+ 9165 1
= 11827 69
imp 11828 89
all 11829
imp 11830 89
= 216 9165
imp 11832 89
all 11833
imp 11834 89
= 11827 5
imp 11836 89
all 11837
imp 11838 89
imp 11839 229
imp 11835 11840
spec 2262 9165 2263
spec 11841 59 11842
= 51 9165
= 51 1
imp 11845 229
spec 110 51 1444
spec 11846 9165 11847
= 1 9165
refl 9165
law 11850
subst 11849 9165 51 9180 11851
mp 11844 11848 11852
mp 11835 11843 11853
= 11827 148
imp 11855 89
all 11856
imp 11857 89
imp 229 11858
imp 493 11859
= 6588 7880
imp 11861 89
all 11862
imp 11863 89
imp 108 11864
imp 359 11865
all 11866
spec 6603 5 6604
spec 11867 51 11868
spec 11860 1 11869
mp 225 11870 1444
mp 229 11871 1444
mp 11831 11854 11872
intro 11873
intro 11874
gen 11875
gen 11876
mp 237 11826 11877
intro 11878
imp 97 220
spec 175 0 1444
spec 11880 1 11881
mp 97 11882 1470
gen 11883
mp 221 11879 11884
intro 11885
spec 5383 1 5384
mp 108 11887 1444
mp 187 11888 1444
mp 186 1565 11889
mp 204 11890 1444
mp 1540 1541 11891
intro 11892
dne 11893
intro 11894
intro 11895
gen 11896
gen 11897
mp 215 11886 11898
intro 11899
mp 192 11104 1444
= 562 112
imp 11902 89
all 11903
imp 11904 89
spec 11903 1 1444
+ 561 5
= 11907 1
= 1 133
refl 135
law 11910
subst 11909 135 17 1444 11911
subst 6845 17 135 11912 6852
= 11907 128
+ 51 4804
+ 112 193
+ 127 6
= 1 11917
= 11917 1
+ 112 216
+ 127 3229
= 11921 1
+ 51 113
+ 51 4588
= 11924 216
spec 7419 1 7420
refl 11923
law 11927
subst 11925 113 4804 11926 11928
+ 127 216
+ 51 128
= 11930 11931
spec 7431 51 7432
spec 11932 1 11933
subst 11922 11923 11915 11929 11934
= 11917 128
refl 11916
law 11937
subst 11936 193 216 4395 11938
subst 11919 11920 11915 11935 11939
subst 11918 11916 11915 11940 11938
+ 7824 1
+ 7174 5
= 11943 1
+ 7174 1
= 11945 11931
spec 4150 112 4151
spec 11946 1 11947
subst 11944 11923 11915 11929 11948
= 11907 13
refl 665
law 11951
subst 11950 283 7824 8050 11952
subst 11908 11942 11915 11949 11953
subst 11908 11915 11916 11941 11954
subst 11914 193 5 10343 11955
subst 11908 135 17 11913 11956
mp 1542 11906 11957
intro 11958
mp 11905 1444 11959
intro 11960
gen 11961
mp 196 11901 11962
intro 11963
dne 11964
mp 1545 1444 11965
intro 11966
= 112 113
= 1 8036
refl 4160
law 11970
subst 11969 4160 17 9960 11971
subst 11968 0 1 11109 11972
subst 2015 25 5 1444 11973
mp 37 1444 11974
intro 11975
dne 11976
mp 1545 1444 11977
intro 11978
mp 192 11967 11979
intro 11980
dne 11981
mp 1545 1444 11982
intro 11983
gen 11984
mp 107 1444 11985
intro 11986
dne 11987
intro 11988
intro 11989
gen 11990
gen 11991
mp 211 11900 11992
intro 11993
imp 186 89
imp 3280 89
all 11996
imp 11997 89
imp 11995 11998
all 11999
imp 206 12000
all 12001
imp 97 89
imp 12003 2331
all 12004
ind 206
mp 97 1444 1470
intro 12007
dne 12008
intro 12009
gen 12010
mp 12005 12006 12011
= 25 283
imp 12013 89
all 12014
imp 12015 89
spec 175 1 1444
spec 174 17 12017
imp 11491 363
spec 12019 1 1444
= 562 6
imp 12021 89
all 12022
imp 12023 89
imp 635 12024
spec 175 17 1444
spec 12025 1 12026
mp 121 12027 1444
subst 1559 193 5 10343 12028
mp 1545 1444 12029
intro 12030
mp 272 12020 12031
mp 264 12018 12032
subst 11487 193 5 10343 12033
mp 12016 1444 12034
intro 12035
gen 12036
mp 196 11901 12037
intro 12038
dne 12039
mp 11998 1444 12040
intro 12041
spec 97 6 1444
subst 11426 0 1 11109 12043
mp 11998 1444 12044
intro 12045
mp 192 12042 12046
intro 12047
dne 12048
intro 12049
gen 12050
intro 12051
gen 12052
mp 12002 12012 12053
mp 207 11994 12054
intro 12055
= 193 0
imp 12057 89
= 6 193
imp 12059 89
all 12060
imp 12061 89
imp 12058 12062
imp 198 12063
all 12064
= 0 0
imp 12066 89
= 0 193
imp 12068 89
all 12069
imp 12070 89
imp 12067 12071
ind 198
mp 12066 1444 1473
intro 12074
dne 12075
intro 12076
mp 12072 12073 12077
= 193 193
spec 12060 1 1444
refl 193
law 12081
mp 12079 12080 12082
intro 12083
intro 12084
intro 12085
gen 12086
mp 12065 12078 12087
mp 199 12056 12088
intro 12089
mp 186 1565 1444
spec 110 1 1444
spec 109 5 12092
subst 3197 5 1 1444 3199
mp 3368 12093 12094
mp 204 12091 12095
mp 1540 1541 12096
intro 12097
intro 12098
gen 12099
gen 12100
mp 190 12090 12101
intro 12102
nz 1
law 12104
= 4396 4158
+ 1 6
= 12107 4381
= 6 0
imp 12108 12109
+ 1 168
= 12111 13
= 168 5
imp 12112 12113
all 12114
spec 46 193 1444
spec 12115 0 12116
spec 12110 5 12117
= 1 4160
refl 4158
law 12120
subst 12119 4158 5 4164 12121
subst 4020 5 4158 12122 1444
subst 4361 4078 7 9586 4400
subst 4361 7 4158 12123 12124
mp 12106 12118 12125
mp 12057 12105 12126
mp 89 1444 12127
intro 12128
gen 12129
mp 179 1444 12130
intro 12131
dne 12132
intro 12133
gen 12134
mp 182 12103 12135
intro 12136
spec 11770 1 1444
+ 283 5
= 12139 193
= 1 135
refl 25
law 12142
subst 12141 25 5 1444 12143
subst 3197 5 25 12144 3199
= 12139 1
+ 51 42
s 25
s 135
= 1 12149
= 12149 1
+ 42 51
+ 5 112
+ 12153 51
= 12154 1
+ 1 4138
spec 4089 17 4091
+ 1 4095
+ 5 8032
= 12159 8
refl 12158
law 12161
subst 12160 4095 4138 9955 12162
+ 12153 1
= 12164 4367
spec 22 17 4106
spec 12165 51 12166
subst 12155 12158 12156 12163 12167
subst 12155 12156 12147 12157 12168
s 42
= 1 12154
+ 42 0
s 12172
+ 12153 0
s 12174
= 12175 193
add0 42
law 12177
refl 12173
law 12179
subst 12176 12172 42 12178 12180
addS 42 0
law 12182
subst 12155 12173 12170 12181 12183
refl 12152
law 12185
subst 12171 12152 12170 12184 12186
= 12149 193
spec 4805 1 4806
refl 12148
law 12190
subst 12188 25 42 12189 12191
subst 12151 12170 12152 12187 12192
subst 12151 12152 12147 12169 12193
subst 12150 12148 12147 12194 12191
+ 7824 5
= 12196 1
+ 51 135
= 12198 216
refl 4147
law 12200
subst 12199 25 42 12189 12201
= 11942 11923
spec 4150 17 4151
spec 12203 1 12204
subst 12197 4147 12147 12202 12205
= 12139 13
refl 169
law 12208
subst 12207 168 4138 9970 12209
subst 12146 4146 12147 12206 12210
subst 12146 12147 12148 12195 12211
subst 12140 25 5 12145 12212
mp 170 12138 12213
intro 12214
mp 11772 1444 12215
intro 12216
gen 12217
mp 107 1444 12218
intro 12219
dne 12220
intro 12221
gen 12222
gen 12223
mp 176 12137 12224
intro 12225
spec 130 1 1444
+ 113 5
= 12228 18
= 7747 113
= 4588 112
imp 12230 12231
= 4454 8
= 4453 5
imp 12233 12234
all 12235
spec 40 113 1444
spec 12236 17 12237
spec 12232 5 12238
+ 4588 17
= 12240 1
+ 1 12153
+ 133 5
= 1 12243
= 12243 1
+ 17 127
+ 12246 5
= 12247 1
+ 5 4804
spec 32 112 7288
+ 17 4588
= 12251 25
refl 4367
law 12253
subst 12252 113 4804 11926 12254
+ 12246 1
+ 17 128
= 12256 12257
spec 6933 112 6934
spec 12258 1 12259
subst 12248 4367 12249 12255 12260
subst 12248 12249 12242 12250 12261
= 12243 13
spec 7419 5 7420
refl 159
law 12265
subst 12263 135 12153 12264 12266
subst 12245 12164 12242 12262 12267
subst 12244 159 12242 12268 12266
+ 4804 5
+ 5 127
+ 12271 17
= 12272 1
+ 1 135
+ 5 133
= 12275 8
refl 12274
law 12277
subst 12276 135 12153 12264 12278
+ 12271 1
= 12280 7440
spec 22 112 4106
spec 12281 5 12282
subst 12273 12274 12242 12279 12283
= 12240 42
refl 12228
law 12286
subst 12285 113 4804 11926 12287
subst 12241 12270 12242 12284 12288
subst 12241 12242 159 12269 12289
subst 12241 159 18 1444 12290
mp 12229 12239 12291
mp 114 12227 12292
intro 12293
mp 132 1444 12294
intro 12295
gen 12296
mp 162 1444 12297
intro 12298
dne 12299
intro 12300
gen 12301
gen 12302
gen 12303
mp 167 12226 12304
intro 12305
* 364 112
+ 12307 1
= 12308 146
imp 12309 89
all 12310
imp 12311 89
* 512 127
+ 12313 1
= 12314 12307
imp 12315 89
all 12316
imp 12317 89
+ 7655 7526
+ 12307 12319
= 12320 146
spec 12316 12319 1444
+ 7680 64
+ 12313 12323
= 12324 8173
= 1 6814
refl 475
law 12327
subst 12326 475 127 1444 12328
subst 3530 127 475 12329 3934
* 6814 5
+ 7680 12331
+ 12313 12332
* 6814 1
= 12333 12334
= 1 4588
refl 113
law 12337
subst 12336 113 17 1444 12338
subst 6845 17 113 12339 6852
= 12333 1
+ 7655 7795
+ 6858 12342
+ 64 12343
* 475 113
* 6814 4588
= 1 12346
= 12346 1
+ 5 364
* 12349 4804
+ 17 512
* 12351 12271
= 12352 1
+ 64 7655
+ 6858 7795
+ 12354 12355
+ 7679 7680
* 127 512
+ 6877 12358
+ 12357 12359
= 12360 1
+ 7655 12355
+ 64 12362
+ 7680 12359
+ 7679 12364
= 12365 7698
+ 7680 6904
+ 6877 9029
= 12367 12368
spec 10014 6858 10015
spec 12369 7795 12370
refl 12363
law 12372
subst 12366 12362 12343 12371 12373
+ 12357 1
+ 7679 9029
= 12375 12376
spec 7815 7655 7816
spec 12377 12355 12378
subst 12361 12363 12344 12374 12379
* 5 4804
* 364 4804
+ 12381 12382
* 17 12271
* 512 12271
+ 12384 12385
= 12386 1
+ 12354 12382
+ 12357 12385
= 12389 12375
= 12385 1
+ 7189 12307
+ 7499 12313
= 12393 1
+ 6858 12307
+ 6877 12313
= 12396 6904
spec 7506 112 7507
refl 12395
law 12399
subst 12397 12307 7795 12398 12400
+ 1 12313
= 12393 12402
refl 12392
law 12404
subst 12403 7189 6858 7508 12405
subst 12394 12395 12355 12401 12406
* 512 8
+ 7499 7505
= 12408 12409
* 519 8
* 519 5
+ 12412 10158
= 12411 12413
all 12414
spec 74 364 1444
spec 12415 1 12416
spec 12410 112 12417
subst 12391 12392 12355 12407 12418
refl 12388
law 12420
subst 12390 12382 12355 12419 12421
+ 1 12385
= 12386 12423
= 12384 1
+ 59 7655
+ 69 7680
= 12427 9834
refl 12426
law 12429
subst 12428 59 64 9085 12430
spec 7042 1 7043
spec 72 112 12432
subst 12425 12426 12354 12431 12433
refl 12383
law 12435
subst 12424 12381 12354 12434 12436
subst 12387 12388 12356 12422 12437
* 12351 1
+ 70 7505
= 12439 12440
* 135 1
+ 238 59
= 12442 12443
all 12444
spec 80 5 1444
spec 12445 364 12446
spec 12441 4804 12447
subst 12353 12383 12356 12438 12448
subst 12353 12356 12344 12380 12449
* 12349 113
* 12351 4588
= 12452 12439
refl 12451
law 12454
subst 12453 113 4804 11926 12455
* 1 4588
= 12346 12457
spec 7136 5 7137
refl 12345
law 12460
subst 12458 475 12349 12459 12461
subst 12348 12451 12350 12456 12462
subst 12348 12350 12344 12450 12463
subst 12347 12345 12344 12464 12461
+ 6858 7655
+ 64 12466
+ 7795 12467
+ 6877 7680
+ 7679 12469
+ 12358 12470
= 12471 1
+ 7795 12466
+ 64 12473
+ 12358 12469
+ 7679 12475
= 12476 7698
= 12475 1
+ 7795 7655
+ 6858 12479
+ 12358 7680
+ 6877 12481
= 12482 6904
+ 12358 1
+ 1 12358
= 12484 12485
spec 15 7795 1444
spec 12486 7655 12487
refl 12480
law 12489
subst 12483 12479 12342 12488 12490
+ 12358 6904
+ 6877 12484
= 12492 12493
* 364 519
+ 12495 8
+ 12495 1
+ 5 12497
= 12496 12498
all 12499
spec 34 7795 1444
spec 12500 6858 12501
spec 12494 7655 12502
subst 12478 12480 12343 12491 12503
refl 12474
law 12505
subst 12477 12473 12343 12504 12506
+ 12358 7698
+ 7679 12484
= 12508 12509
spec 12500 64 12501
spec 12510 12466 12511
subst 12472 12474 12344 12507 12512
* 475 1
+ 7655 12514
+ 7795 12515
+ 12358 12332
= 12517 12484
= 12332 1
+ 64 6858
+ 7655 12520
+ 7679 6877
+ 7680 12522
= 12523 1
+ 7655 6858
+ 64 12525
+ 7680 6877
+ 7679 12527
= 12528 7698
spec 9835 6858 9836
refl 12526
law 12531
subst 12529 12525 12466 12530 12532
+ 7680 7698
= 12534 12376
spec 10014 64 10015
spec 12535 6858 12536
subst 12524 12526 12467 12533 12537
= 12332 9029
= 12331 1
* 12349 1
* 12351 5
= 12542 1
+ 59 7189
+ 69 7499
= 12545 1
+ 64 7189
+ 7679 7499
= 12548 7698
refl 12547
law 12550
subst 12549 7189 6858 7508 12551
= 12545 7512
refl 12544
law 12554
subst 12553 59 64 9085 12555
subst 12546 12547 12520 12552 12556
spec 12441 1 12447
subst 12543 12544 12520 12557 12558
= 12331 64
refl 12514
law 12561
subst 12560 475 12349 12459 12562
subst 12540 12541 12520 12559 12563
refl 12515
law 12565
subst 12539 12514 12520 12564 12566
subst 12519 12521 12467 12538 12567
refl 12516
law 12569
subst 12518 12515 12467 12568 12570
+ 1 12332
= 12333 12572
+ 12307 12515
refl 12574
law 12575
subst 12573 12307 7795 12398 12576
subst 12341 12516 12468 12571 12577
subst 12341 12468 12344 12513 12578
subst 12341 12344 12345 12465 12579
subst 12335 113 17 12340 12580
subst 12325 475 127 12330 12581
mp 12321 12322 12582
intro 12583
mp 12318 1444 12584
intro 12585
gen 12586
mp 116 1444 12587
intro 12588
dne 12589
mp 12312 1444 12590
intro 12591
gen 12592
mp 131 1444 12593
intro 12594
dne 12595
intro 12596
intro 12597
gen 12598
gen 12599
gen 12600
gen 12601
mp 158 12306 12602
intro 12603
+ 364 112
+ 12605 1
= 12606 133
imp 12607 89
all 12608
imp 12609 89
+ 512 127
+ 12611 1
= 12612 12605
imp 12613 89
all 12614
imp 12615 89
+ 12605 8
= 12617 133
spec 12614 8 1444
+ 12611 18
= 12620 4804
+ 6814 1
= 12620 12622
= 12620 1
+ 112 364
+ 5 12625
+ 1 12626
+ 475 113
+ 6814 4588
= 1 12629
= 12629 1
+ 12349 4804
+ 12351 12271
= 12633 1
+ 1 12625
+ 5 12635
spec 32 12625 7288
+ 364 4804
+ 5 12638
+ 512 12271
+ 17 12640
= 12641 25
= 12640 1
+ 1 12605
+ 5 12611
= 12645 8
spec 7136 112 7137
refl 12644
law 12648
subst 12646 12605 12625 12647 12649
+ 512 8
+ 5 2126
= 12651 12652
+ 519 8
+ 5 4034
= 12654 12655
all 12656
spec 34 364 1444
spec 12657 1 12658
spec 12653 112 12659
subst 12643 12644 12635 12650 12660
refl 12639
law 12662
subst 12642 12638 12635 12661 12663
+ 12351 1
+ 17 2126
= 12665 12666
spec 6933 364 6934
spec 12667 4804 12668
subst 12634 12639 12636 12664 12669
subst 12634 12636 12627 12637 12670
+ 12349 113
+ 12351 4588
= 12673 12665
refl 12672
law 12675
subst 12674 113 4804 11926 12676
+ 1 4588
= 12629 12678
refl 12628
law 12680
subst 12679 475 12349 12459 12681
subst 12631 12672 12632 12677 12682
subst 12631 12632 12627 12671 12683
subst 12630 12628 12627 12684 12681
+ 12625 13
+ 127 512
+ 12687 4083
= 12688 1
+ 1 12349
+ 112 12690
+ 5 12351
+ 127 12692
= 12693 1
+ 112 12349
+ 1 12695
+ 127 12351
+ 5 12697
= 12698 8
+ 127 25
= 12700 12257
spec 7431 5 7432
spec 12701 364 12702
refl 12696
law 12704
subst 12699 12695 12626 12703 12705
spec 7441 12349 7442
subst 12694 12696 12627 12706 12707
+ 364 13
+ 112 12709
+ 512 4083
+ 127 12711
= 12712 128
= 12711 1
+ 1 475
+ 5 6814
= 12716 8
refl 12715
law 12718
subst 12717 475 12349 12459 12719
spec 12653 5 12659
subst 12714 12715 12690 12720 12721
refl 12710
law 12723
subst 12713 12709 12690 12722 12724
+ 12687 1
+ 127 2126
= 12726 12727
+ 475 1
= 12729 7428
all 12730
spec 23 112 1444
spec 12731 364 12732
spec 12728 13 12733
subst 12689 12710 12691 12725 12734
subst 12689 12691 12627 12708 12735
+ 12625 8
+ 12687 18
= 12738 12726
refl 12737
law 12740
subst 12739 8 13 4130 12741
+ 1 18
= 12620 12743
refl 12617
law 12745
subst 12744 12605 12625 12647 12746
subst 12624 12737 12686 12742 12747
subst 12624 12686 12627 12736 12748
subst 12624 12627 12628 12685 12749
subst 12623 113 17 12340 12750
subst 12621 475 127 12330 12751
mp 12618 12619 12752
intro 12753
mp 12616 1444 12754
intro 12755
gen 12756
mp 116 1444 12757
intro 12758
dne 12759
mp 12610 1444 12760
intro 12761
gen 12762
mp 131 1444 12763
intro 12764
dne 12765
intro 12766
intro 12767
gen 12768
gen 12769
gen 12770
gen 12771
mp 145 12604 12772
intro 12773
= 7439 17
spec 11684 8 1444
+ 364 18
= 12777 1
= 12777 13
= 1 4453
subst 12780 4588 112 1444 4595
subst 3937 112 4588 12781 4017
+ 1 12271
+ 4453 5
= 1 12784
= 12784 1
+ 4801 5
= 12787 1
+ 5 3528
spec 32 127 7288
+ 17 475
= 12791 25
spec 7200 1 7201
refl 7440
law 12794
subst 12792 128 3528 12793 12795
+ 4801 1
+ 17 2118
= 12797 12798
spec 6933 127 6934
spec 12799 1 12800
subst 12788 7440 12789 12796 12801
subst 12788 12789 12783 12790 12802
= 12784 13
spec 7200 5 7201
refl 7747
law 12806
subst 12804 4588 12271 12805 12807
subst 12786 12280 12783 12803 12808
subst 12785 7747 12783 12809 12807
+ 127 13
+ 364 4083
= 12812 1
+ 5 4453
= 12814 8
refl 12678
law 12816
subst 12815 4588 12271 12805 12817
all 12653
spec 34 127 1444
spec 12819 1 12820
spec 7430 5 12821
subst 12813 12678 12783 12818 12822
= 12777 2118
refl 7439
law 12825
subst 12824 8 13 4130 12826
subst 12778 12811 12783 12823 12827
subst 12778 12783 7747 12810 12828
subst 12779 4588 112 12782 12829
subst 12778 113 17 12340 12830
mp 12775 12776 12831
intro 12832
mp 11686 1444 12833
intro 12834
gen 12835
mp 116 1444 12836
intro 12837
dne 12838
mp 6525 1444 12839
intro 12840
gen 12841
mp 116 1444 12842
intro 12843
dne 12844
intro 12845
intro 12846
gen 12847
gen 12848
gen 12849
mp 126 12774 12850
intro 12851
= 4158 1
spec 106 0 1444
= 4160 1
subst 12855 5 1 1444 4164
mp 12853 12854 12856
intro 12857
intro 12858
gen 12859
gen 12860
mp 111 12852 12861
intro 12862
= 4376 193
spec 100 51 1444
= 1 6
subst 12866 193 216 4395 12082
subst 4380 216 193 12867 4378
mp 12864 12865 12868
intro 12869
gen 12870
mp 103 12863 12871
intro 12872
spec 95 1 1444
spec 3 1 1444
mp 3 12874 12875
intro 12876
gen 12877
mp 98 12873 12878
intro 12879
= 4381 1
spec 90 0 1444
mp 12881 12882 4385
intro 12883
gen 12884
mp 93 12880 12885
intro 12886
* 69 193
* 5 193
* 17 12889
= 12888 12890
imp 84 12891
all 12892
* 59 0
* 1 0
* 5 12895
= 12894 12896
ind 84
* 69 0
= 12899 1
* 5 0
* 17 0
= 12902 70
= 1 12901
mul0 1
law 12905
refl 12895
law 12907
subst 12904 12895 0 12906 12908
refl 12901
law 12910
subst 12903 0 12895 12909 12911
= 1 12902
mul0 5
law 12914
subst 12913 12901 0 12915 12911
subst 1464 12901 12896 12912 12916
mul0 59
law 12918
subst 12900 0 12896 12917 12919
mp 12897 12898 12920
* 348 6
= 12922 1
+ 82 69
* 348 5
+ 12925 348
= 12926 1
+ 83 69
+ 10265 348
= 12929 1
+ 59 5
* 17 12931
+ 69 17
* 112 12933
= 12934 238
* 17 6
= 1 12936
mulS 5 1
law 12938
refl 12889
law 12940
subst 12937 12889 12931 12939 12941
refl 12932
law 12943
subst 12935 12931 12889 12942 12944
= 1 12934
+ 69 1
* 112 12947
+ 10265 238
= 12948 12949
spec 7883 59 7884
spec 12950 5 12951
subst 12946 12932 12928 12952 12944
subst 12930 12932 12890 12945 12953
= 12926 9390
refl 12924
law 12956
subst 12955 82 83 1444 12957
subst 12927 12928 12890 12954 12958
mulS 69 1
law 12960
subst 12923 12924 12890 12959 12961
intro 12962
gen 12963
mp 12893 12921 12964
gen 12965
gen 12966
mp 87 12887 12967
intro 12968
* 3504 5
= 12970 1
* 1 18
* 5 3504
= 12973 1
+ 3238 64
+ 7655 7679
= 12976 1
+ 70 64
+ 148 7679
+ 148 1
= 12979 12980
spec 66 1 1444
spec 65 5 12982
refl 12978
law 12984
subst 12981 64 59 12983 12985
+ 1 7679
= 12976 12987
spec 65 17 12982
refl 12975
law 12990
subst 12988 3238 70 12989 12991
subst 12977 12978 77 12986 12992
* 5 113
+ 7655 59
= 12994 12995
spec 73 17 7079
spec 12996 5 12997
subst 12974 12975 77 12993 12998
* 3504 1
* 1 3504
= 13000 13001
spec 66 18 1444
spec 13002 1 13003
subst 12971 12972 77 12999 13004
gen 13005
gen 13006
gen 13007
mp 81 12969 13008
intro 13009
* 17 4396
* 17 193
+ 69 13012
= 13011 13013
imp 72 13014
all 13015
* 5 4381
+ 59 12901
= 13017 13018
ind 72
* 17 4158
= 13021 1
= 69 1
+ 59 0
+ 69 0
= 13025 12947
refl 13024
law 13027
subst 13026 0 12901 12916 13028
= 1 13025
add0 59
law 13031
subst 13030 13024 59 13032 13028
subst 13023 13024 13018 13029 13033
= 13021 70
refl 13017
law 13036
subst 13035 4381 1 4385 13037
subst 13022 59 13018 13034 13038
mp 13019 13020 13039
* 112 4360
= 13041 1
* 17 9
* 112 4079
= 13044 1
+ 68 17
* 112 18
+ 13047 112
= 13048 1
+ 71 17
+ 348 148
+ 13051 112
= 13052 1
+ 70 17
+ 69 13054
+ 148 112
+ 348 13056
+ 348 1
= 13057 13058
* 112 6
= 1 13060
mulS 17 1
law 13062
refl 13012
law 13064
subst 13061 13012 13054 13063 13065
refl 13055
law 13067
subst 13059 13054 13012 13066 13068
+ 13051 1
+ 348 12980
= 13070 13071
+ 7650 5
+ 13073 1
+ 7650 8
= 13074 13075
all 13076
spec 23 69 1444
spec 13077 70 13078
spec 13072 17 13079
subst 13053 13055 13013 13069 13080
= 13048 4804
refl 13046
law 13083
subst 13082 68 71 1444 13084
subst 13049 13050 13013 13081 13085
mulS 17 8
law 13087
subst 13045 13046 13013 13086 13088
= 13041 238
addS 5 1
law 13091
refl 13011
law 13093
subst 13090 4396 9 13092 13094
subst 13042 13043 13013 13089 13095
intro 13096
gen 13097
mp 13016 13040 13098
gen 13099
gen 13100
mp 75 13010 13101
intro 13102
= 12889 11129
imp 65 13104
all 13105
= 12895 48
ind 65
= 12901 1
* 0 5
= 1 13110
spec 49 1 1444
refl 48
law 13113
subst 13111 48 0 13112 13114
subst 13109 0 48 13115 12906
mp 13107 13108 13116
= 12936 1
= 12933 1
+ 64 5
* 6 17
= 1 13121
spec 62 1 1444
spec 61 5 13123
refl 11129
law 13125
subst 13122 11129 13120 13124 13126
= 12933 42
refl 12931
law 13129
subst 13128 59 64 1444 13130
subst 13119 13120 11129 13127 13131
subst 13118 12931 11129 13132 12939
intro 13133
gen 13134
mp 13106 13117 13135
gen 13136
mp 67 13103 13137
intro 13138
* 6 193
+ 12889 193
= 13140 13141
imp 61 13142
all 13143
+ 12895 0
= 11252 13145
ind 61
= 11256 1
+ 12901 0
= 1 13149
add0 12895
law 13151
refl 13145
law 13153
subst 13150 13145 12895 13152 13154
subst 1464 12895 13145 13155 12909
subst 13148 0 13145 13156 11260
mp 13146 13147 13157
* 168 6
= 13159 1
+ 9799 168
= 13161 1
+ 60 6
+ 69 5
+ 13164 168
= 13165 1
+ 60 5
s 13167
+ 13164 17
s 13169
= 13170 1
+ 12931 1
s 13172
+ 12933 5
s 13174
= 13175 1
+ 12931 193
+ 12933 6
= 13178 12107
refl 13177
law 13180
subst 13179 12931 12889 12942 13181
= 1 13178
addS 12931 1
law 13184
subst 13183 13177 13173 13185 13181
subst 13176 13177 13141 13182 13186
= 13170 193
+ 13164 1
+ 12947 5
= 13189 13190
+ 445 1
+ 13058 5
= 13192 13193
all 13194
spec 29 59 1444
spec 13195 1 13196
spec 13191 5 13197
refl 13168
law 13199
subst 13188 13167 13172 13198 13200
subst 13171 13173 13141 13187 13201
addS 60 5
law 13203
subst 13166 13168 13141 13202 13204
= 13161 12111
subst 13206 58 60 1444 11380
subst 13162 13163 13141 13205 13207
mulS 6 1
law 13209
subst 13160 11378 13141 13208 13210
intro 13211
gen 13212
mp 13144 13158 13213
gen 13214
mp 63 13139 13215
intro 13216
* 51 193
= 13218 193
imp 56 13219
all 13220
* 51 0
= 13222 0
ind 56
mul0 51
law 13225
mp 13223 13224 13226
* 51 6
= 13228 1
+ 55 51
+ 3209 51
= 13231 1
+ 55 0
s 13233
+ 3209 0
s 13235
= 13236 1
s 55
s 3209
= 13239 193
refl 13238
law 13241
subst 13240 55 1 1444 13242
= 13236 193
add0 55
law 13245
refl 13234
law 13247
subst 13244 13233 55 13246 13248
subst 13237 13238 193 13243 13249
addS 55 0
law 13251
subst 13232 13234 193 13250 13252
mulS 51 1
law 13254
subst 13229 13230 193 13253 13255
intro 13256
gen 13257
mp 13221 13227 13258
mp 57 13217 13259
intro 13260
= 7025 1
+ 12895 1
+ 12901 5
= 13264 1
= 13264 13
refl 13263
law 13267
subst 13266 12895 0 12906 13268
subst 13265 2 1 12875 13269
mulS 1 0
law 13271
subst 13262 13263 1 13270 13272
gen 13273
mp 54 13261 13274
intro 13275
* 0 193
= 13277 0
imp 49 13278
all 13279
* 0 0
= 13281 0
ind 49
mul0 0
law 13284
mp 13282 13283 13285
* 0 6
= 13287 1
+ 48 0
+ 13110 0
= 13290 1
add0 48
law 13292
subst 13291 48 0 1444 13293
mulS 0 1
law 13295
subst 13288 13289 0 13294 13296
intro 13297
gen 13298
mp 13280 13286 13299
mp 50 13276 13300
intro 13301
= 113 25
imp 13303 5815
= 128 8
= 127 5
imp 13305 13306
all 13307
spec 40 17 1444
spec 13308 5 13309
spec 13304 1 13310
= 135 1
= 12153 1
spec 14 5 4377
subst 13313 13 8 13314 1444
subst 13312 42 8 13315 12189
mp 36 13311 13316
intro 13317
gen 13318
gen 13319
gen 13320
mp 47 13302 13321
intro 13322
+ 17 193
= 13324 4396
imp 13325 37
imp 38 13326
all 13327
= 4158 4381
imp 13329 104
ind 38
subst 12855 4381 1 4385 1444
subst 2565 4158 1 13332 12122
intro 13333
mp 13330 13331 13334
= 12148 9
inj 25 8
law 13337
+ 112 6
= 13339 1
subst 13340 4396 9 13092 1444
= 1 13339
addS 17 1
law 13343
refl 13324
law 13345
subst 13342 13324 12148 13344 13346
subst 12151 13324 9 13341 13347
mp 13336 13338 13348
mp 36 1444 13349
intro 13350
intro 13351
gen 13352
mp 13328 13335 13353
gen 13354
gen 13355
mp 41 13323 13356
intro 13357
+ 112 18
= 13359 1
+ 3504 5
= 13361 1
+ 17 112
+ 13363 1
= 13364 7725
spec 6933 17 6934
spec 13365 1 13366
= 13361 13
spec 4805 5 4806
refl 19
law 13370
subst 13368 18 4083 13369 13371
subst 13362 4104 31 13367 13372
= 1 13361
+ 3504 1
= 13375 7724
spec 7749 5 7750
spec 13376 1 13377
subst 13374 19 20 13378 13371
subst 13360 19 31 13373 13379
gen 13380
gen 13381
gen 13382
mp 35 13358 13383
intro 13384
+ 17 13
+ 135 17
= 1 13387
spec 7749 1 7750
spec 6932 5 13389
refl 26
law 13391
subst 13388 26 13386 13390 13392
= 13359 113
refl 20
law 13395
subst 13394 8 13 4130 13396
subst 13360 13386 26 13393 13397
subst 13362 20 26 13398 13378
gen 13399
gen 13400
gen 13401
mp 30 13385 13402
intro 13403
+ 18 193
+ 17 4396
= 13405 13406
imp 21 13407
all 13408
+ 8 0
+ 5 4381
= 13410 13411
ind 21
+ 18 0
= 13414 1
= 18 25
= 1 4158
refl 4381
law 13418
subst 13417 4381 1 4385 13419
subst 13416 1 4381 13420 4073
add0 8
law 13422
subst 13415 8 13411 13421 13423
mp 13412 13413 13424
+ 3504 6
= 13426 1
s 19
s 13361
= 13429 1
s 20
s 13359
= 13432 1
+ 17 9
+ 112 4079
= 13435 113
= 1 4360
subst 13437 4396 9 13092 4398
refl 13434
law 13439
subst 13436 9 4396 13438 13440
= 1 13435
addS 17 8
law 13443
subst 13442 13434 13431 13444 13440
subst 13433 13434 13406 13441 13445
= 13429 193
refl 13428
law 13448
subst 13447 19 20 1444 13449
subst 13430 13431 13406 13446 13450
addS 18 1
law 13452
subst 13427 13428 13406 13451 13453
intro 13454
gen 13455
mp 13409 13425 13456
gen 13457
gen 13458
mp 24 13404 13459
intro 13460
= 4396 9580
imp 14 13462
all 13463
= 4381 2
ind 14
+ 0 5
= 1 13467
refl 2
law 13469
subst 13468 2 1 12875 13470
subst 12853 1 2 13471 4385
mp 13465 13466 13472
= 1 9583
spec 11 1 1444
spec 10 5 13475
subst 13474 9580 4111 13476 9592
subst 4129 8 13 1444 4132
subst 4081 4111 9580 13477 13478
subst 4361 9 9580 13479 13092
intro 13480
gen 13481
mp 13464 13473 13482
gen 13483
mp 16 13461 13484
intro 13485
+ 6 193
s 4396
= 13487 13488
imp 10 13489
all 13490
+ 193 0
= 13492 4382
ind 10
+ 6 0
= 13495 1
subst 12059 1 4381 13420 12082
add0 193
law 13498
subst 13496 193 4382 13497 13499
mp 13493 13494 13500
+ 168 6
= 13502 1
s 7
s 4019
= 13505 1
s 9
s 4079
= 13508 193
refl 13507
law 13510
subst 13509 9 4396 13438 13511
= 13505 193
refl 13504
law 13514
subst 13513 7 9 1444 13515
subst 13506 13507 13488 13512 13516
addS 6 1
law 13518
subst 13503 13504 13488 13517 13519
intro 13520
gen 13521
mp 13491 13501 13522
gen 13523
mp 12 13486 13524
intro 13525
+ 0 193
= 13527 193
imp 3 13528
all 13529
+ 0 0
= 13531 0
ind 3
mp 13532 13533 3432
+ 0 6
= 13535 1
s 2
s 13467
= 13538 193
refl 13537
law 13540
subst 13539 2 1 1444 13541
addS 0 1
law 13543
subst 13536 13537 193 13542 13544
intro 13545
gen 13546
mp 13530 13534 13547
mp 4 13526 13548"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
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
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → (n9 = n10))))) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n7) = n6)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8))))) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (n5 = n6))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n9 + n10) = (Nat.succ 0)) → False)) → False))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n7)) → False)) → False) → False)) → False) → (n7 = (Nat.succ 0)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → (n9 = n10))))) → (((Nat.succ n7) = n6) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (n8 = 0))))))))))))))))))) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → (n9 = n10))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → (((Nat.succ (Nat.succ 0)) * n7) = n6)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)))) → (n7 = n8))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (n5 = n6))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, ((n9 + n10) = (Nat.succ 0))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n7)))) → (n7 = (Nat.succ 0)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = n10)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → (n9 = n10))))) → (((Nat.succ n7) = n6) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (n8 = 0))))))))))))))))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))))))))) :=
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
