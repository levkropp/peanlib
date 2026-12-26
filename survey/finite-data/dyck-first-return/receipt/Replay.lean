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
+ 6 2
z
= 82 83
imp 84 10
all 85
imp 86 10
= 2 83
imp 87 88
all 89
s 83
+ 91 2
v n5
* 91 93
s 94
= 92 95
imp 96 10
all 97
imp 98 10
* 2 95
+ 100 83
= 26 101
imp 102 10
all 103
imp 104 10
imp 105 10
imp 99 106
imp 107 10
* 91 0
s 109
= 92 110
imp 111 10
all 112
imp 113 10
* 2 110
+ 115 83
= 4 116
imp 117 10
all 118
imp 119 10
imp 120 10
imp 114 121
imp 122 10
= 25 4
imp 124 10
all 125
imp 126 10
v n9
* 24 128
s 129
= 32 130
imp 131 10
all 132
imp 133 10
v n10
* 2 130
+ 136 6
= 135 137
imp 138 10
all 139
imp 140 10
imp 141 10
imp 134 142
imp 143 10
= 82 91
imp 145 10
all 146
imp 147 10
imp 144 148
imp 127 149
all 150
all 151
= 3 93
imp 153 10
all 154
imp 155 10
* 1 135
s 157
= 92 158
imp 159 10
all 160
imp 161 10
v n11
* 2 158
+ 164 83
= 163 165
imp 166 10
all 167
imp 168 10
imp 169 10
imp 162 170
imp 171 10
* 1 40
s 173
= 25 174
imp 175 10
all 176
imp 177 10
* 2 174
+ 179 14
= 128 180
imp 181 10
all 182
imp 183 10
imp 184 10
imp 178 185
imp 186 10
* 1 26
s 188
= 32 189
imp 190 10
all 191
imp 192 10
* 2 189
+ 194 6
= 33 195
imp 196 10
all 197
imp 198 10
imp 199 10
imp 193 200
imp 201 10
s 1
* 203 40
s 204
= 25 205
imp 206 10
all 207
imp 208 10
* 2 205
+ 210 14
= 128 211
imp 212 10
all 213
imp 214 10
imp 215 10
imp 209 216
imp 217 10
s 31
+ 219 2
* 203 26
s 221
= 220 222
imp 223 10
all 224
imp 225 10
* 2 222
+ 227 31
= 33 228
imp 229 10
all 230
imp 231 10
imp 232 10
imp 226 233
imp 234 10
imp 235 10
imp 218 236
imp 237 10
imp 202 238
imp 187 239
imp 172 240
imp 156 241
all 242
all 243
all 244
s 91
+ 246 2
= 247 158
imp 248 10
all 249
imp 250 10
+ 164 91
= 163 252
imp 253 10
all 254
imp 255 10
imp 256 10
imp 251 257
imp 258 10
s 24
+ 260 2
= 261 205
imp 262 10
all 263
imp 264 10
+ 210 24
= 128 266
imp 267 10
all 268
imp 269 10
imp 270 10
imp 265 271
imp 272 10
= 32 222
imp 274 10
all 275
imp 276 10
+ 227 6
= 33 278
imp 279 10
all 280
imp 281 10
imp 282 10
imp 277 283
imp 284 10
imp 285 10
imp 273 286
imp 287 10
imp 202 288
imp 187 289
imp 259 290
imp 156 291
all 292
all 293
all 294
+ 0 2
= 296 93
imp 297 10
all 298
imp 299 10
= 82 14
imp 301 10
all 302
imp 303 10
imp 202 304
imp 187 305
imp 300 306
all 307
all 308
all 309
= 3 4
imp 311 10
all 312
imp 313 10
= 6 2
imp 315 10
imp 285 316
imp 218 317
imp 314 318
all 319
all 320
all 321
* 203 33
s 323
= 25 324
imp 325 10
all 326
imp 327 10
* 2 324
+ 329 14
= 40 330
imp 331 10
all 332
imp 333 10
imp 334 10
imp 328 335
imp 336 10
* 203 93
s 338
= 32 339
imp 340 10
all 341
imp 342 10
* 2 339
+ 344 6
= 26 345
imp 346 10
all 347
imp 348 10
imp 349 10
imp 343 350
imp 351 10
imp 352 315
imp 337 353
imp 314 354
all 355
all 356
= 92 14
imp 358 10
all 359
imp 360 10
= 92 6
imp 362 10
all 363
imp 364 10
imp 361 365
imp 357 366
imp 322 367
imp 304 368
imp 310 369
imp 295 370
imp 245 371
imp 152 372
imp 123 373
imp 108 374
all 375
all 376
all 377
all 378
all 379
all 380
all 381
all 382
* 5 33
s 384
= 25 385
imp 386 10
all 387
imp 388 10
* 2 385
+ 390 14
= 40 391
imp 392 10
all 393
imp 394 10
imp 395 10
imp 389 396
imp 397 10
* 5 93
s 399
= 32 400
imp 401 10
all 402
imp 403 10
* 2 400
+ 405 6
= 26 406
imp 407 10
all 408
imp 409 10
imp 410 10
imp 404 411
imp 412 10
imp 413 315
imp 398 414
all 415
all 416
= 32 14
imp 418 10
all 419
imp 420 10
imp 361 421
imp 357 422
imp 322 423
imp 304 424
imp 417 425
all 426
all 427
all 428
all 429
all 430
all 431
s 26
* 433 128
s 434
= 25 435
imp 436 10
all 437
imp 438 10
* 2 435
+ 440 14
= 135 441
imp 442 10
all 443
imp 444 10
imp 445 10
imp 439 446
imp 447 10
* 433 33
s 449
= 32 450
imp 451 10
all 452
imp 453 10
* 2 450
+ 455 6
= 40 456
imp 457 10
all 458
imp 459 10
imp 460 10
imp 454 461
imp 462 10
imp 463 315
imp 448 464
all 465
all 466
= 296 4
imp 468 10
all 469
imp 470 10
= 3 26
imp 472 10
all 473
imp 474 10
* 203 135
s 476
= 25 477
imp 478 10
all 479
imp 480 10
* 2 477
+ 482 14
= 163 483
imp 484 10
all 485
imp 486 10
imp 487 10
imp 481 488
imp 489 10
= 32 205
imp 491 10
all 492
imp 493 10
+ 210 6
= 128 495
imp 496 10
all 497
imp 498 10
imp 499 10
imp 494 500
imp 501 10
imp 502 316
imp 490 503
imp 475 504
all 505
all 506
all 507
s 93
+ 509 2
= 510 26
imp 511 10
all 512
imp 513 10
s 509
* 515 128
s 516
= 25 517
imp 518 10
all 519
imp 520 10
* 2 517
+ 522 14
= 135 523
imp 524 10
all 525
imp 526 10
imp 527 10
imp 521 528
imp 529 10
* 515 33
s 531
= 32 532
imp 533 10
all 534
imp 535 10
* 2 532
+ 537 6
= 40 538
imp 539 10
all 540
imp 541 10
imp 542 10
imp 536 543
imp 544 10
imp 545 315
imp 530 546
imp 514 547
all 548
all 549
= 92 4
imp 551 10
all 552
imp 553 10
imp 554 354
imp 550 555
imp 508 556
imp 471 557
imp 467 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
all 566
= 296 40
imp 568 10
all 569
imp 570 10
* 1 163
s 572
= 25 573
imp 574 10
all 575
imp 576 10
v n12
* 2 573
+ 579 14
= 578 580
imp 581 10
all 582
imp 583 10
imp 584 10
imp 577 585
imp 586 10
* 1 128
s 588
= 32 589
imp 590 10
all 591
imp 592 10
* 2 589
+ 594 6
= 135 595
imp 596 10
all 597
imp 598 10
imp 599 10
imp 593 600
imp 601 10
imp 602 304
imp 587 603
imp 571 604
all 605
all 606
all 607
+ 4 2
= 609 93
imp 610 10
all 611
imp 612 10
= 3 33
imp 614 10
all 615
imp 616 10
* 203 163
s 618
= 25 619
imp 620 10
all 621
imp 622 10
* 2 619
+ 624 14
= 578 625
imp 626 10
all 627
imp 628 10
imp 629 10
imp 623 630
imp 631 10
* 203 128
s 633
= 32 634
imp 635 10
all 636
imp 637 10
* 2 634
+ 639 6
= 135 640
imp 641 10
all 642
imp 643 10
imp 644 10
imp 638 645
imp 646 10
imp 647 316
imp 632 648
imp 617 649
all 650
all 651
all 652
imp 285 421
imp 218 654
imp 314 655
imp 653 656
imp 613 657
imp 608 658
all 659
all 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
imp 668 10
imp 567 669
imp 670 10
imp 671 10
imp 432 672
imp 673 10
imp 674 10
imp 383 675
imp 676 10
imp 677 10
imp 90 678
imp 679 10
imp 680 10
imp 81 681
imp 682 10"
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
= 8 0
imp 717 89
all 718
imp 719 89
imp 720 191
all 721
* 51 364
s 723
= 216 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 0
= 512 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
* 51 112
s 738
= 216 739
imp 740 89
all 741
imp 742 89
* 1 739
+ 744 0
= 127 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 743 750
imp 751 89
= 169 127
imp 753 89
all 754
imp 755 89
v n9
* 168 757
s 758
= 7 759
imp 760 89
all 761
imp 762 89
v n10
* 1 759
+ 765 5
= 764 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 763 771
imp 772 89
= 8 51
imp 774 89
all 775
imp 776 89
imp 773 777
imp 756 778
all 779
all 780
= 665 364
imp 782 89
all 783
imp 784 89
* 283 764
s 786
= 216 787
imp 788 89
all 789
imp 790 89
v n11
* 1 787
+ 793 0
= 792 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 791 799
imp 800 89
* 283 690
s 802
= 169 803
imp 804 89
all 805
imp 806 89
* 1 803
+ 808 17
= 757 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 807 814
imp 815 89
* 283 512
s 817
= 7 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 5
= 519 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
s 283
* 832 690
s 833
= 169 834
imp 835 89
all 836
imp 837 89
* 1 834
+ 839 17
= 757 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 838 845
imp 846 89
s 6
+ 848 1
* 832 512
s 850
= 849 851
imp 852 89
all 853
imp 854 89
* 1 851
+ 856 6
= 519 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 855 862
imp 863 89
imp 864 89
imp 847 865
imp 866 89
imp 831 867
imp 816 868
imp 801 869
imp 785 870
all 871
all 872
all 873
s 51
+ 875 1
= 876 787
imp 877 89
all 878
imp 879 89
+ 793 51
= 792 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 880 886
imp 887 89
s 168
+ 889 1
= 890 834
imp 891 89
all 892
imp 893 89
+ 839 168
= 757 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 894 900
imp 901 89
= 7 851
imp 903 89
all 904
imp 905 89
+ 856 5
= 519 907
imp 908 89
all 909
imp 910 89
imp 911 89
imp 906 912
imp 913 89
imp 914 89
imp 902 915
imp 916 89
imp 831 917
imp 816 918
imp 888 919
imp 785 920
all 921
all 922
all 923
= 113 364
imp 925 89
all 926
imp 927 89
imp 831 204
imp 816 929
imp 928 930
all 931
all 932
all 933
* 51 519
s 935
= 7 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 5
= 690 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
= 1 51
imp 949 950
imp 225 951
imp 934 952
imp 924 953
imp 874 954
imp 781 955
imp 752 956
imp 737 957
all 958
all 959
all 960
all 961
all 962
all 963
all 964
all 965
= 665 127
imp 967 89
all 968
imp 969 89
imp 914 187
imp 847 971
imp 970 972
all 973
all 974
all 975
* 832 519
s 977
= 169 978
imp 979 89
all 980
imp 981 89
* 1 978
+ 983 17
= 690 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
* 832 364
s 992
= 7 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 5
= 512 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
imp 1006 104
imp 991 1007
imp 970 1008
all 1009
all 1010
imp 225 229
imp 1011 1012
imp 976 1013
imp 204 1014
imp 934 1015
imp 924 1016
imp 874 1017
imp 781 1018
imp 752 1019
imp 737 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
* 561 519
s 1030
= 169 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 17
= 690 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
* 561 364
s 1045
= 7 1046
imp 1047 89
all 1048
imp 1049 89
* 1 1046
+ 1051 5
= 512 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
imp 1059 104
imp 1044 1060
all 1061
all 1062
imp 225 379
imp 1011 1064
imp 976 1065
imp 204 1066
imp 1063 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
s 512
* 1075 757
s 1076
= 169 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 17
= 764 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
* 1075 519
s 1091
= 7 1092
imp 1093 89
all 1094
imp 1095 89
* 1 1092
+ 1097 5
= 690 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1096 1103
imp 1104 89
imp 1105 104
imp 1090 1106
all 1107
all 1108
= 113 127
imp 1110 89
all 1111
imp 1112 89
= 665 512
imp 1114 89
all 1115
imp 1116 89
* 832 764
s 1118
= 169 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 17
= 792 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
= 7 834
imp 1133 89
all 1134
imp 1135 89
+ 839 5
= 757 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1136 1142
imp 1143 89
imp 1144 187
imp 1132 1145
imp 1117 1146
all 1147
all 1148
all 1149
+ 563 1
= 1151 512
imp 1152 89
all 1153
imp 1154 89
s 563
* 1156 757
s 1157
= 169 1158
imp 1159 89
all 1160
imp 1161 89
* 1 1158
+ 1163 17
= 764 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1162 1169
imp 1170 89
* 1156 519
s 1172
= 7 1173
imp 1174 89
all 1175
imp 1176 89
* 1 1173
+ 1178 5
= 690 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
imp 1177 1184
imp 1185 89
imp 1186 104
imp 1171 1187
imp 1155 1188
all 1189
all 1190
imp 359 1008
imp 1191 1192
imp 1150 1193
imp 1113 1194
imp 1109 1195
all 1196
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
all 1203
= 113 690
imp 1205 89
all 1206
imp 1207 89
* 283 792
s 1209
= 169 1210
imp 1211 89
all 1212
imp 1213 89
v n12
* 1 1210
+ 1216 17
= 1215 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1214 1222
imp 1223 89
* 283 757
s 1225
= 7 1226
imp 1227 89
all 1228
imp 1229 89
* 1 1226
+ 1231 5
= 764 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1230 1237
imp 1238 89
imp 1239 204
imp 1224 1240
imp 1208 1241
all 1242
all 1243
all 1244
= 128 364
imp 1246 89
all 1247
imp 1248 89
= 665 519
imp 1250 89
all 1251
imp 1252 89
* 832 792
s 1254
= 169 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 17
= 1215 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
* 832 757
s 1269
= 7 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 5
= 764 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 187
imp 1268 1284
imp 1253 1285
all 1286
all 1287
all 1288
imp 914 379
imp 847 1290
imp 970 1291
imp 1289 1292
imp 1249 1293
imp 1245 1294
all 1295
all 1296
all 1297
all 1298
all 1299
all 1300
all 1301
all 1302
all 1303
imp 1304 89
imp 1204 1305
imp 1306 89
imp 1307 89
imp 1074 1308
imp 1309 89
imp 1310 89
imp 1029 1311
imp 1312 89
imp 1313 89
imp 722 1314
imp 1315 89
hyp
mp 716 1317 1317
mp 722 1317 1317
mp 1029 1317 1317
mp 1074 1317 1317
mp 1204 1317 1317
mp 1304 1322 1317
intro 1323
mp 1307 1321 1324
intro 1325
mp 1310 1320 1326
intro 1327
mp 1313 1319 1328
intro 1329
mp 1316 1318 1330
intro 1331
intro 1332
= 1 5
imp 1334 89
spec 210 1 1317
spec 209 5 1336
= 562 512
imp 1338 89
all 1339
imp 1340 89
s 561
* 1342 757
s 1343
= 665 1344
imp 1345 89
all 1346
imp 1347 89
* 1 1344
+ 1349 112
= 764 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1348 1355
imp 1356 89
* 1342 519
s 1358
= 7 1359
imp 1360 89
all 1361
imp 1362 89
* 1 1359
+ 1364 5
= 690 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1363 1370
imp 1371 89
imp 1372 264
imp 1357 1373
imp 1341 1374
= 1151 519
imp 1376 89
all 1377
imp 1378 89
* 1156 764
s 1380
= 169 1381
imp 1382 89
all 1383
imp 1384 89
* 1 1381
+ 1386 17
= 792 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1385 1392
imp 1393 89
* 1156 690
s 1395
= 7 1396
imp 1397 89
all 1398
imp 1399 89
* 1 1396
+ 1401 5
= 757 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1400 1407
imp 1408 89
imp 1409 204
imp 1394 1410
imp 1379 1411
all 1412
spec 1244 168 1317
spec 1413 5 1414
spec 1375 1 1415
= 562 364
imp 1417 89
all 1418
imp 1419 89
+ 364 1
= 1421 5
imp 1422 89
all 1423
imp 1424 89
= 562 5
imp 1426 89
all 1427
imp 1428 89
imp 1425 1429
imp 1420 1430
= 1151 17
imp 1432 89
all 1433
imp 1434 89
= 1151 5
imp 1436 89
all 1437
imp 1438 89
imp 108 1439
imp 1435 1440
all 1441
spec 125 168 1317
spec 1442 112 1443
spec 1431 127 1444
mp 970 1445 1317
mp 1249 1446 1317
mp 785 1416 1447
mp 847 1448 1317
mp 914 1449 1317
mp 204 1337 1450
= 17 1
imp 1452 89
imp 1372 1453
imp 1357 1454
imp 1420 1455
imp 1409 187
imp 1394 1457
imp 1155 1458
all 1459
spec 1288 17 1317
spec 1460 5 1461
spec 1456 1 1462
mp 970 1463 1317
mp 847 1464 1317
mp 914 1465 1317
refl 1
law 1467
subst 1334 1 5 1317 1468
mp 104 1466 1469
intro 1470
mp 1335 1451 1471
intro 1472
intro 1473
intro 1474
intro 1475
intro 1476
intro 1477
gen 1478
gen 1479
gen 1480
gen 1481
gen 1482
gen 1483
gen 1484
gen 1485
gen 1486
mp 1304 1333 1487
intro 1488
* 1342 690
s 1490
= 665 1491
imp 1492 89
all 1493
imp 1494 89
* 1 1491
+ 1496 112
= 757 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1495 1502
imp 1503 89
* 1342 512
s 1505
= 7 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 5
= 519 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
imp 1519 1452
imp 1504 1520
imp 1420 1521
spec 1190 5 1317
spec 1522 1 1523
s 519
* 1525 764
s 1526
= 169 1527
imp 1528 89
all 1529
imp 1530 89
* 1 1527
+ 1532 17
= 792 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1531 1538
imp 1539 89
* 1525 690
s 1541
= 7 1542
imp 1543 89
all 1544
imp 1545 89
* 1 1542
+ 1547 5
= 757 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1546 1553
imp 1554 89
imp 1555 104
imp 1540 1556
all 1557
all 1558
= 8 364
imp 1560 89
all 1561
imp 1562 89
imp 970 1285
all 1564
all 1565
all 1566
imp 1144 104
imp 1132 1568
imp 1253 1569
all 1570
all 1571
= 216 364
imp 1573 89
all 1574
imp 1575 89
= 7 364
imp 1577 89
all 1578
imp 1579 89
imp 1576 1580
imp 1572 1581
imp 1567 1582
imp 1563 1583
imp 1559 1584
* 561 792
s 1586
= 169 1587
imp 1588 89
all 1589
imp 1590 89
* 1 1587
+ 1592 17
= 1215 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1591 1598
imp 1599 89
* 561 757
s 1601
= 7 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 5
= 764 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1615 104
imp 1600 1616
all 1617
all 1618
* 832 1215
s 1620
= 169 1621
imp 1622 89
all 1623
imp 1624 89
v n13
* 1 1621
+ 1627 17
= 1626 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1625 1633
imp 1634 89
= 7 1119
imp 1636 89
all 1637
imp 1638 89
+ 1124 5
= 792 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1639 1645
imp 1646 89
imp 1647 187
imp 1635 1648
imp 970 1649
all 1650
all 1651
all 1652
imp 1283 104
imp 1268 1654
imp 970 1655
all 1656
all 1657
imp 1658 1064
imp 1653 1659
imp 204 1660
imp 1619 1661
all 1662
* 561 1215
s 1664
= 169 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 17
= 1626 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
= 792 1052
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1050 1683
imp 1684 89
imp 1685 104
imp 1678 1686
all 1687
all 1688
* 832 1626
s 1690
= 169 1691
imp 1692 89
all 1693
imp 1694 89
v n14
* 1 1691
+ 1697 17
= 1696 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1695 1703
imp 1704 89
= 1215 907
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 906 1710
imp 1711 89
imp 1712 187
imp 1705 1713
imp 970 1714
all 1715
all 1716
all 1717
= 792 999
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 997 1723
imp 1724 89
imp 1725 104
imp 1635 1726
imp 970 1727
all 1728
all 1729
imp 1730 1064
imp 1718 1731
imp 204 1732
imp 1689 1733
all 1734
all 1735
* 561 1626
s 1737
= 169 1738
imp 1739 89
all 1740
imp 1741 89
* 1 1738
+ 1743 17
= 1696 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1742 1749
imp 1750 89
imp 1751 1060
all 1752
all 1753
* 832 1696
s 1755
= 169 1756
imp 1757 89
all 1758
imp 1759 89
v n15
* 1 1756
+ 1762 17
= 1761 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1760 1768
imp 1769 89
imp 1770 971
imp 970 1771
all 1772
all 1773
all 1774
imp 1705 1007
imp 970 1776
all 1777
all 1778
imp 1779 1064
imp 1775 1780
imp 204 1781
imp 1754 1782
all 1783
all 1784
all 1785
= 1761 1037
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1035 1791
imp 1792 89
imp 1793 1060
all 1794
all 1795
v n16
= 1797 840
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 838 1802
imp 1803 89
imp 1804 971
imp 970 1805
all 1806
all 1807
all 1808
= 1761 984
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 982 1814
imp 1815 89
imp 1816 1007
imp 970 1817
all 1818
all 1819
imp 1820 1064
imp 1809 1821
imp 204 1822
imp 1796 1823
all 1824
all 1825
all 1826
all 1827
spec 1073 519 1317
spec 1828 512 1829
spec 1786 364 1830
spec 1736 127 1831
spec 1663 112 1832
spec 1585 17 1833
mp 1109 1834 1317
mp 1113 1835 1317
mp 1150 1836 1317
mp 1191 1837 1317
mp 359 1838 1317
mp 970 1524 1839
mp 991 1840 1317
mp 1006 1841 1317
intro 1842
intro 1843
intro 1844
intro 1845
intro 1846
intro 1847
intro 1848
gen 1849
gen 1850
gen 1851
gen 1852
gen 1853
gen 1854
gen 1855
gen 1856
mp 1204 1489 1857
intro 1858
mp 204 1337 1317
= 17 193
imp 1861 89
all 1862
= 5 0
imp 1864 89
spec 198 5 1317
= 0 5
= 0 1
imp 1868 89
imp 229 1869
spec 189 0 1317
spec 1870 5 1871
mp 225 1872 1317
= 1 17
refl 5
law 1875
subst 1874 5 0 1317 1876
mp 1867 1873 1877
intro 1878
mp 1865 1866 1879
= 7 1031
imp 1881 89
all 1882
imp 1883 89
+ 1036 5
= 690 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
imp 1892 89
all 1893
* 168 690
s 1895
= 7 1896
imp 1897 89
all 1898
imp 1899 89
* 1 1896
+ 1901 5
= 757 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1900 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
= 764 318
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 307 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
all 1922
spec 335 512 1317
spec 1923 364 1924
spec 1912 17 1925
* 563 512
s 1927
= 7 1928
imp 1929 89
all 1930
imp 1931 89
* 1 1928
+ 1933 5
= 519 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1932 1939
imp 1940 89
imp 1941 89
all 1942
imp 699 89
all 1944
imp 1945 89
= 757 318
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 307 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
all 1956
spec 335 364 1317
spec 1957 127 1958
spec 1946 112 1959
= 283 1
= 1 127
refl 112
law 1963
subst 1962 112 127 1317 1964
= 1 364
refl 127
law 1967
subst 1966 127 168 1317 1968
subst 1961 127 112 1965 1969
spec 92 168 1317
subst 1429 168 112 1970 1971
mp 970 1463 1972
* 6 757
s 1974
= 665 1975
imp 1976 89
all 1977
imp 1978 89
* 1 1975
+ 1980 112
= 764 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1979 1986
imp 1987 89
subst 1988 127 168 1317 1317
mp 847 1973 1989
* 6 519
s 1991
= 169 1992
imp 1993 89
all 1994
imp 1995 89
* 1 1992
+ 1997 17
= 690 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1996 2003
imp 2004 89
subst 2005 127 168 1317 1317
mp 914 1990 2006
* 563 690
s 2008
= 169 2009
imp 2010 89
all 2011
imp 2012 89
* 1 2009
+ 2014 17
= 757 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2013 2020
imp 2021 89
= 665 1077
imp 2023 89
all 2024
imp 2025 89
+ 1082 112
= 764 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2026 2032
imp 2033 89
imp 1105 1452
imp 2034 2035
spec 1558 5 1317
spec 2036 1 2037
mp 2022 2038 1317
mp 1941 2039 1317
mp 104 2007 2040
mp 89 1317 2041
intro 2042
gen 2043
mp 1943 1960 2044
intro 2045
dne 2046
mp 89 1317 2047
intro 2048
gen 2049
mp 1894 1926 2050
intro 2051
dne 2052
mp 89 1317 2053
intro 2054
gen 2055
mp 1863 1880 2056
intro 2057
dne 2058
intro 2059
mp 1335 1860 2060
intro 2061
intro 2062
intro 2063
intro 2064
intro 2065
gen 2066
gen 2067
gen 2068
gen 2069
gen 2070
gen 2071
mp 1074 1859 2072
intro 2073
imp 1869 229
imp 97 2075
spec 210 0 1317
spec 2076 1 2077
spec 97 1 1317
mp 97 2078 2079
* 51 690
s 2081
= 7 2082
imp 2083 89
all 2084
imp 2085 89
* 1 2082
+ 2087 5
= 757 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2086 2093
imp 2094 89
imp 2095 89
all 2096
imp 773 89
all 2098
imp 2099 89
= 792 318
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 307 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
all 2110
spec 335 519 1317
spec 2111 512 2112
spec 2100 0 2113
= 216 0
imp 2115 89
all 2116
imp 2117 89
spec 181 0 1317
= 216 51
imp 2120 89
all 2121
imp 2122 89
imp 229 229
imp 2123 2124
imp 108 229
imp 225 2126
all 2127
spec 125 51 1317
spec 2128 51 2129
spec 2125 0 2130
spec 220 0 1317
mp 2123 2131 2132
* 889 127
s 2134
= 216 2135
imp 2136 89
all 2137
imp 2138 89
* 1 2135
+ 2140 0
= 364 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2139 2146
imp 2147 89
* 889 512
s 2149
= 876 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 51
= 519 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
= 169 112
imp 2164 89
all 2165
imp 2166 89
= 876 978
imp 2168 89
all 2169
imp 2170 89
+ 983 51
= 690 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2171 2177
imp 2178 89
= 51 1
imp 1006 2180
imp 2179 2181
imp 970 2182
= 169 1491
imp 2184 89
all 2185
imp 2186 89
+ 1496 17
= 757 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2187 2193
imp 2194 89
imp 1519 104
imp 2195 2196
imp 1420 2197
all 2198
spec 2199 51 1317
spec 2183 0 2200
= 7 127
imp 2202 89
all 2203
imp 2204 89
subst 2205 0 5 1877 1317
mp 2167 2201 2206
* 848 519
s 2208
= 876 2209
imp 2210 89
all 2211
imp 2212 89
* 1 2209
+ 2214 51
= 690 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2213 2220
imp 2221 89
* 875 512
s 2223
= 876 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 51
= 519 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
* 875 127
s 2238
= 216 2239
imp 2240 89
all 2241
imp 2242 89
* 1 2239
+ 2244 0
= 364 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2243 2250
imp 2251 89
imp 2252 89
imp 2237 2253
* 51 127
s 2255
= 216 2256
imp 2257 89
all 2258
imp 2259 89
* 1 2256
+ 2261 0
= 364 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2260 2267
imp 2268 89
* 51 512
s 2270
= 216 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 0
= 519 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
= 876 2082
imp 2285 89
all 2286
imp 2287 89
+ 2087 51
= 757 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2288 2294
imp 2295 89
* 51 757
s 2297
= 876 2298
imp 2299 89
all 2300
imp 2301 89
* 1 2298
+ 2303 51
= 764 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
= 216 936
imp 2312 89
all 2313
imp 2314 89
+ 941 0
= 690 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2315 2321
imp 2322 89
= 7 724
imp 2324 89
all 2325
imp 2326 89
+ 729 5
= 512 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2334 89
* 875 519
s 2336
= 876 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 51
= 690 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
* 875 364
s 2351
= 7 2352
imp 2353 89
all 2354
imp 2355 89
* 1 2352
+ 2357 5
= 512 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2356 2363
imp 2364 89
imp 2365 89
imp 2350 2366
imp 2367 89
imp 2335 2368
imp 2323 2369
imp 2311 2370
imp 359 2371
* 51 764
s 2373
= 876 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 51
= 792 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
= 169 2082
imp 2388 89
all 2389
imp 2390 89
+ 2087 17
= 757 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2391 2397
imp 2398 89
= 7 2271
imp 2400 89
all 2401
imp 2402 89
+ 2276 5
= 519 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
* 875 690
s 2412
= 890 2413
imp 2414 89
all 2415
imp 2416 89
* 1 2413
+ 2418 168
= 757 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2417 2424
imp 2425 89
= 7 2224
imp 2427 89
all 2428
imp 2429 89
+ 2229 5
= 519 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 2438 89
imp 2426 2439
imp 2440 89
imp 2411 2441
imp 2399 2442
imp 2387 2443
imp 1576 2444
all 2445
= 876 1210
imp 2447 89
all 2448
imp 2449 89
+ 1216 51
= 1215 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2450 2456
imp 2457 89
= 169 1226
imp 2459 89
all 2460
imp 2461 89
+ 1231 17
= 764 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
* 283 519
s 2471
= 7 2472
imp 2473 89
all 2474
imp 2475 89
* 1 2472
+ 2477 5
= 690 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2476 2483
imp 2484 89
= 890 1270
imp 2486 89
all 2487
imp 2488 89
+ 1275 168
= 764 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2489 2495
imp 2496 89
= 7 978
imp 2498 89
all 2499
imp 2500 89
+ 983 5
= 690 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2501 2507
imp 2508 89
imp 2509 89
imp 2497 2510
imp 2511 89
imp 2485 2512
imp 2470 2513
imp 2458 2514
imp 1117 2515
all 2516
all 2517
spec 2518 0 1317
spec 2446 0 2519
spec 2372 0 2520
mp 493 2521 1317
= 7 2298
imp 2523 89
all 2524
imp 2525 89
+ 2303 5
= 764 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2526 2532
imp 2533 89
= 113 512
imp 2535 89
all 2536
imp 2537 89
imp 2485 204
imp 2470 2539
imp 2538 2540
all 2541
all 2542
all 2543
all 2518
= 216 1210
imp 2546 89
all 2547
imp 2548 89
+ 1216 0
= 1215 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
= 169 1270
imp 2558 89
all 2559
imp 2560 89
+ 1275 17
= 764 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
= 849 978
imp 2570 89
all 2571
imp 2572 89
+ 983 6
= 690 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
imp 2581 89
imp 2569 2582
imp 2583 89
imp 2485 2584
imp 2470 2585
imp 2557 2586
imp 1117 2587
all 2588
all 2589
all 2590
* 168 764
s 2592
= 7 2593
imp 2594 89
all 2595
imp 2596 89
* 1 2593
+ 2598 5
= 792 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2597 2604
imp 2605 89
imp 2606 777
imp 511 2607
all 2608
all 2609
* 168 792
s 2611
= 7 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 5
= 1215 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
imp 2625 777
imp 683 2626
all 2627
all 2628
* 283 1215
s 2630
= 216 2631
imp 2632 89
all 2633
imp 2634 89
* 1 2631
+ 2636 0
= 1626 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2635 2642
imp 2643 89
= 169 787
imp 2645 89
all 2646
imp 2647 89
+ 793 17
= 792 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2648 2654
imp 2655 89
= 7 803
imp 2657 89
all 2658
imp 2659 89
+ 808 5
= 757 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2660 2666
imp 2667 89
= 849 834
imp 2669 89
all 2670
imp 2671 89
+ 839 6
= 757 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 2672 2678
imp 2679 89
imp 2680 89
imp 1132 2681
imp 2682 89
imp 2668 2683
imp 2656 2684
imp 2644 2685
imp 1253 2686
all 2687
all 2688
all 2689
= 876 2631
imp 2691 89
all 2692
imp 2693 89
+ 2636 51
= 1626 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2694 2700
imp 2701 89
= 890 1119
imp 2703 89
all 2704
imp 2705 89
+ 1124 168
= 792 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 2706 2712
imp 2713 89
imp 1144 89
imp 2714 2715
imp 2716 89
imp 2668 2717
imp 2656 2718
imp 2702 2719
imp 1253 2720
all 2721
all 2722
all 2723
= 113 519
imp 2725 89
all 2726
imp 2727 89
imp 2668 204
imp 2656 2729
imp 2728 2730
all 2731
all 2732
all 2733
imp 2534 950
imp 359 2735
imp 2734 2736
imp 2724 2737
imp 2690 2738
imp 2629 2739
imp 737 2740
imp 2323 2741
= 216 2082
imp 2743 89
all 2744
imp 2745 89
+ 2087 0
= 757 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2746 2752
imp 2753 89
* 168 1215
s 2755
= 7 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 5
= 1626 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
imp 2769 777
imp 756 2770
all 2771
all 2772
* 283 1626
s 2774
= 216 2775
imp 2776 89
all 2777
imp 2778 89
* 1 2775
+ 2780 0
= 1696 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2779 2786
imp 2787 89
= 849 1270
imp 2789 89
all 2790
imp 2791 89
+ 1275 6
= 764 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2792 2798
imp 2799 89
imp 2800 89
imp 1268 2801
imp 2802 89
imp 1239 2803
imp 1224 2804
imp 2788 2805
imp 785 2806
all 2807
all 2808
all 2809
= 876 2775
imp 2811 89
all 2812
imp 2813 89
+ 2780 51
= 1696 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2814 2820
imp 2821 89
= 890 1255
imp 2823 89
all 2824
imp 2825 89
+ 1260 168
= 1215 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
imp 1283 89
imp 2834 2835
imp 2836 89
imp 1239 2837
imp 1224 2838
imp 2822 2839
imp 785 2840
all 2841
all 2842
all 2843
imp 928 1241
all 2845
all 2846
all 2847
= 7 2374
imp 2849 89
all 2850
imp 2851 89
+ 2379 5
= 792 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2852 2858
imp 2859 89
imp 2860 950
imp 225 2861
imp 2848 2862
imp 2844 2863
imp 2810 2864
imp 2773 2865
imp 2284 2866
imp 2754 2867
all 2868
= 216 2298
imp 2870 89
all 2871
imp 2872 89
+ 2303 0
= 764 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
= 690 745
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 743 2886
imp 2887 89
* 168 1626
s 2889
= 7 2890
imp 2891 89
all 2892
imp 2893 89
* 1 2890
+ 2895 5
= 1696 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2894 2901
imp 2902 89
imp 2903 777
imp 756 2904
all 2905
all 2906
* 283 1696
s 2908
= 216 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 0
= 1761 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
= 169 2631
imp 2923 89
all 2924
imp 2925 89
+ 2636 17
= 1626 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
= 792 824
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 822 2939
imp 2940 89
= 792 857
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 855 2946
imp 2947 89
imp 2948 89
imp 1635 2949
imp 2950 89
imp 2941 2951
imp 2934 2952
imp 2922 2953
imp 785 2954
all 2955
all 2956
all 2957
= 876 2909
imp 2959 89
all 2960
imp 2961 89
+ 2914 51
= 1761 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2962 2968
imp 2969 89
= 890 1621
imp 2971 89
all 2972
imp 2973 89
+ 1627 168
= 1626 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2974 2980
imp 2981 89
= 792 907
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 906 2987
imp 2988 89
imp 2989 89
imp 2982 2990
imp 2991 89
imp 2941 2992
imp 2934 2993
imp 2970 2994
imp 785 2995
all 2996
all 2997
all 2998
imp 2941 204
imp 2934 3000
imp 928 3001
all 3002
all 3003
all 3004
* 51 792
s 3006
= 7 3007
imp 3008 89
all 3009
imp 3010 89
* 1 3007
+ 3012 5
= 1215 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3011 3018
imp 3019 89
imp 3020 950
imp 225 3021
imp 3005 3022
imp 2999 3023
imp 2958 3024
imp 2907 3025
imp 2888 3026
imp 2881 3027
all 3028
all 3029
= 216 2374
imp 3031 89
all 3032
imp 3033 89
+ 2379 0
= 792 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
* 168 1696
s 3043
= 7 3044
imp 3045 89
all 3046
imp 3047 89
* 1 3044
+ 3049 5
= 1761 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3048 3055
imp 3056 89
imp 3057 777
imp 756 3058
all 3059
all 3060
* 283 1761
s 3062
= 216 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 0
= 1797 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
= 169 2775
imp 3077 89
all 3078
imp 3079 89
+ 2780 17
= 1696 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3080 3086
imp 3087 89
imp 1705 865
imp 3089 89
imp 831 3090
imp 3088 3091
imp 3076 3092
imp 785 3093
all 3094
all 3095
all 3096
= 876 3063
imp 3098 89
all 3099
imp 3100 89
+ 3068 51
= 1797 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3101 3107
imp 3108 89
= 890 1691
imp 3110 89
all 3111
imp 3112 89
+ 1697 168
= 1696 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3113 3119
imp 3120 89
imp 3121 915
imp 3122 89
imp 831 3123
imp 3088 3124
imp 3109 3125
imp 785 3126
all 3127
all 3128
all 3129
imp 3088 929
imp 928 3131
all 3132
all 3133
all 3134
* 51 1215
s 3136
= 7 3137
imp 3138 89
all 3139
imp 3140 89
* 1 3137
+ 3142 5
= 1626 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3141 3148
imp 3149 89
imp 3150 950
imp 225 3151
imp 3135 3152
imp 3130 3153
imp 3097 3154
imp 3061 3155
imp 752 3156
imp 3042 3157
all 3158
all 3159
all 3160
= 1215 730
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 728 3166
imp 3167 89
* 168 1761
s 3169
= 7 3170
imp 3171 89
all 3172
imp 3173 89
* 1 3170
+ 3175 5
= 1797 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3174 3181
imp 3182 89
imp 3183 777
imp 756 3184
all 3185
all 3186
* 283 1797
s 3188
= 216 3189
imp 3190 89
all 3191
imp 3192 89
v n17
* 1 3189
+ 3195 0
= 3194 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3193 3201
imp 3202 89
= 1761 809
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 807 3208
imp 3209 89
= 1761 840
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 838 3215
imp 3216 89
imp 3217 865
imp 3218 89
imp 831 3219
imp 3210 3220
imp 3203 3221
imp 785 3222
all 3223
all 3224
all 3225
= 876 3189
imp 3227 89
all 3228
imp 3229 89
+ 3195 51
= 3194 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3230 3236
imp 3237 89
= 1761 895
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 894 3243
imp 3244 89
imp 3245 915
imp 3246 89
imp 831 3247
imp 3210 3248
imp 3238 3249
imp 785 3250
all 3251
all 3252
all 3253
imp 3210 929
imp 928 3255
all 3256
all 3257
all 3258
* 51 1626
s 3260
= 7 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 5
= 1696 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 950
imp 225 3275
imp 3259 3276
imp 3254 3277
imp 3226 3278
imp 3187 3279
imp 752 3280
imp 3168 3281
all 3282
all 3283
all 3284
all 3285
* 168 1797
s 3287
= 7 3288
imp 3289 89
all 3290
imp 3291 89
* 1 3288
+ 3293 5
= 3194 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3292 3299
imp 3300 89
imp 3301 777
imp 756 3302
all 3303
all 3304
* 283 3194
s 3306
= 216 3307
imp 3308 89
all 3309
imp 3310 89
v n18
* 1 3307
+ 3313 0
= 3312 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3311 3319
imp 3320 89
imp 3321 869
imp 785 3322
all 3323
all 3324
all 3325
= 876 3307
imp 3327 89
all 3328
imp 3329 89
+ 3313 51
= 3312 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3330 3336
imp 3337 89
imp 3338 919
imp 785 3339
all 3340
all 3341
all 3342
* 51 1696
s 3344
= 7 3345
imp 3346 89
all 3347
imp 3348 89
* 1 3345
+ 3350 5
= 1761 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3349 3356
imp 3357 89
imp 3358 950
imp 225 3359
imp 934 3360
imp 3343 3361
imp 3326 3362
imp 3305 3363
imp 752 3364
imp 737 3365
all 3366
all 3367
all 3368
all 3369
all 3370
= 3312 766
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 763 3376
imp 3377 89
imp 3378 777
imp 756 3379
all 3380
all 3381
v n19
= 3383 794
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 791 3388
imp 3389 89
imp 3390 869
imp 785 3391
all 3392
all 3393
all 3394
= 3383 881
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 880 3400
imp 3401 89
imp 3402 919
imp 785 3403
all 3404
all 3405
all 3406
= 1797 942
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 940 3412
imp 3413 89
imp 3414 950
imp 225 3415
imp 934 3416
imp 3407 3417
imp 3395 3418
imp 3382 3419
imp 752 3420
imp 737 3421
all 3422
all 3423
all 3424
all 3425
all 3426
all 3427
spec 965 690 1317
spec 3428 519 3429
spec 3371 512 3430
spec 3286 364 3431
spec 3161 127 3432
spec 3030 112 3433
spec 2869 17 3434
spec 2742 1 3435
mp 2284 3436 1317
mp 2269 3437 1317
mp 2610 3438 1317
mp 2591 3439 1317
mp 2545 3440 1317
mp 2544 3441 1317
mp 493 3442 1317
mp 2095 3443 1317
subst 2534 1 51 3444 1317
mp 2296 2522 3445
mp 2284 3446 1317
mp 2269 3447 1317
mp 2237 1317 1317
intro 3449
intro 3450
mp 2254 3448 3451
intro 3452
dne 3453
subst 2222 0 5 1877 3454
mp 2163 2207 3455
* 848 364
s 3457
= 216 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 0
= 512 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
mp 2252 1317 1317
intro 3472
intro 3473
mp 2254 3448 3474
intro 3475
dne 3476
subst 3471 0 5 1877 3477
mp 2148 3456 3478
spec 92 51 1317
subst 229 51 0 3479 3480
mp 2118 2133 3481
mp 2118 2119 3482
mp 89 1317 3483
intro 3484
gen 3485
mp 2097 2114 3486
intro 3487
dne 3488
intro 3489
refl 0
law 3491
subst 191 0 1 1317 3492
mp 191 3490 3493
intro 3494
mp 1869 2080 3495
intro 3496
intro 3497
intro 3498
intro 3499
intro 3500
intro 3501
intro 3502
intro 3503
intro 3504
intro 3505
gen 3506
gen 3507
gen 3508
gen 3509
gen 3510
gen 3511
gen 3512
gen 3513
mp 1029 2074 3514
intro 3515
spec 214 1 1317
spec 213 51 3517
imp 2095 777
imp 493 3519
spec 780 0 1317
spec 3520 1 3521
mp 225 3522 1317
mp 949 3523 1317
mp 777 3518 3524
mp 191 1317 3493
intro 3526
mp 1869 2080 3527
mp 229 3525 3528
mp 950 1317 3529
intro 3530
* 875 112
s 3532
= 876 3533
imp 3534 89
all 3535
imp 3536 89
* 1 3533
+ 3538 51
= 127 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3537 3544
imp 3545 89
= 216 2352
imp 3547 89
all 3548
imp 3549 89
+ 2357 0
= 512 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3550 3556
imp 3557 89
= 216 2224
imp 3559 89
all 3560
imp 3561 89
+ 2229 0
= 519 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3562 3568
imp 3569 89
= 7 2239
imp 3571 89
all 3572
imp 3573 89
+ 2244 5
= 364 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3574 3580
imp 3581 89
imp 3582 720
imp 3570 3583
imp 493 3584
= 169 2337
imp 3586 89
all 3587
imp 3588 89
+ 2342 17
= 690 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3589 3595
imp 3596 89
imp 2365 204
imp 3597 3598
imp 359 3599
all 3600
spec 933 51 1317
spec 3601 0 3602
spec 3585 51 3603
mp 225 3604 1317
imp 3546 89
imp 3558 3606
= 7 2256
imp 3608 89
all 3609
imp 3610 89
+ 2261 5
= 364 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3611 3617
imp 3618 89
= 849 2239
imp 3620 89
all 3621
imp 3622 89
+ 2244 6
= 364 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3623 3629
imp 3630 89
imp 3631 89
imp 3570 3632
imp 3633 89
imp 3619 3634
imp 2284 3635
imp 2754 3636
imp 493 3637
= 169 936
imp 3639 89
all 3640
imp 3641 89
+ 941 17
= 690 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3642 3648
imp 3649 89
= 849 2352
imp 3651 89
all 3652
imp 3653 89
+ 2357 6
= 512 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3654 3660
imp 3661 89
imp 3662 89
imp 3597 3663
imp 3664 89
imp 2335 3665
imp 3650 3666
imp 2881 3667
imp 359 3668
all 3669
spec 873 0 1317
spec 3670 0 3671
spec 3638 0 3672
mp 225 3673 1317
subst 2095 1 0 1317 1317
mp 2323 3674 3675
mp 737 3676 1317
mp 752 3677 1317
mp 3558 1317 1317
intro 3679
intro 3680
mp 3607 3678 3681
intro 3682
dne 3683
mp 3558 3605 3684
mp 3546 1317 1317
intro 3686
intro 3687
mp 3607 3678 3688
intro 3689
dne 3690
mp 3546 3685 3691
mp 2118 2133 3692
mp 2118 2119 3693
intro 3694
dne 3695
mp 950 1317 3696
intro 3697
mp 192 3531 3698
intro 3699
dne 3700
intro 3701
intro 3702
intro 3703
intro 3704
intro 3705
intro 3706
intro 3707
intro 3708
gen 3709
gen 3710
gen 3711
gen 3712
gen 3713
gen 3714
gen 3715
gen 3716
mp 966 3516 3717
intro 3718
spec 213 0 3517
mp 720 3720 1317
mp 97 3721 2079
intro 3722
gen 3723
mp 722 3719 3724
intro 3725
imp 363 268
imp 229 3727
all 3728
+ 364 17
+ 3730 1
= 3731 5
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3729 3736
imp 3737 89
imp 3738 89
imp 229 3739
imp 3740 89
imp 3741 89
all 3742
+ 512 112
+ 3744 1
= 3745 5
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 271 3750
imp 3751 89
imp 3752 89
imp 229 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
spec 281 113 1317
spec 3758 5 3759
* 563 5
s 3761
= 562 3762
imp 3763 89
all 3764
imp 3765 89
* 1 3762
+ 3767 127
= 17 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3766 3773
imp 3774 89
= 169 519
imp 3776 89
all 3777
imp 3778 89
imp 1909 325
imp 3779 3780
all 3781
all 3782
imp 3783 89
imp 3775 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 699 650
imp 683 3793
all 3794
all 3795
imp 3796 89
all 3797
imp 1563 268
imp 229 3799
all 3800
+ 512 1
= 3802 5
imp 3803 89
all 3804
imp 3805 89
imp 1909 650
imp 3779 3807
all 3808
all 3809
imp 3810 89
all 3811
imp 3812 89
imp 3806 3813
imp 3801 3814
imp 229 3815
+ 519 1
= 3817 5
imp 3818 89
all 3819
imp 3820 89
imp 773 650
imp 511 3822
all 3823
all 3824
imp 3825 89
all 3826
imp 3827 89
imp 3821 3828
imp 271 3829
imp 229 3830
all 3831
+ 690 1
= 3833 5
imp 3834 89
all 3835
imp 3836 89
= 792 521
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 518 3842
imp 3843 89
imp 3844 650
imp 511 3845
all 3846
all 3847
imp 3848 89
all 3849
imp 3850 89
imp 3837 3851
imp 271 3852
imp 229 3853
all 3854
all 3855
spec 663 127 1317
spec 3856 112 3857
spec 3832 17 3858
spec 3816 1 3859
mp 229 3860 1317
mp 3729 3861 1317
= 1421 3730
imp 3863 89
all 3864
imp 3865 89
= 3802 3744
imp 3867 89
all 3868
imp 3869 89
imp 3749 3806
imp 3870 3871
= 3817 17
imp 3873 89
all 3874
imp 3875 89
imp 108 3821
imp 3876 3877
all 3878
+ 127 5
spec 125 127 1317
spec 3879 3880 3881
spec 3872 1 3882
= 3880 3880
spec 3864 5 1317
refl 3880
law 3886
mp 3884 3885 3887
intro 3888
mp 3866 3883 3889
mp 3735 3890 1317
mp 1425 3862 3891
* 1075 5
s 3893
= 1151 3894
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
= 169 690
imp 3908 89
all 3909
imp 3910 89
imp 773 325
imp 3911 3912
all 3913
all 3914
imp 3915 89
imp 3907 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
* 563 112
s 3925
= 562 3926
imp 3927 89
all 3928
imp 3929 89
* 1 3926
+ 3931 127
= 5 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3930 3937
imp 3938 89
= 7 381
imp 3940 89
all 3941
imp 3942 89
* 1 381
+ 3944 5
= 127 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3943 3950
imp 3951 89
= 112 3945
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3943 3957
imp 3958 89
imp 3952 3959
imp 3779 3960
all 3961
all 3962
imp 3963 89
imp 3939 3964
imp 3965 89
imp 3966 89
all 3967
imp 1563 416
imp 229 3969
all 3970
= 8 512
imp 3972 89
all 3973
imp 3974 89
imp 3975 497
imp 229 3976
all 3977
* 1075 127
s 3979
= 169 3980
imp 3981 89
all 3982
imp 3983 89
* 1 3980
+ 3985 17
= 5 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3984 3991
imp 3992 89
= 364 521
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 518 3998
imp 3999 89
imp 4000 535
imp 3911 4001
all 4002
all 4003
imp 4004 89
imp 3993 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 264 4010
imp 3978 4011
imp 493 4012
imp 264 368
imp 229 4014
all 4015
= 169 384
imp 4017 89
all 4018
imp 4019 89
* 1 384
+ 4021 17
= 5 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 4020 4027
imp 4028 89
= 512 692
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 689 4034
imp 4035 89
= 112 692
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 689 4041
imp 4042 89
imp 4036 4043
imp 511 4044
all 4045
all 4046
imp 4047 89
imp 4029 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 363 4053
imp 4016 4054
imp 359 4055
all 4056
spec 551 1 1317
spec 550 5 4058
spec 4057 112 4059
spec 4013 17 4060
mp 225 4061 1317
mp 3971 4062 1317
= 3745 17
imp 4064 89
all 4065
imp 4066 89
= 113 3744
imp 4068 89
all 4069
imp 4070 89
+ 519 127
= 128 4072
imp 4073 89
all 4074
imp 4075 89
+ 4072 1
= 4077 5
imp 4078 89
all 4079
imp 4080 89
imp 4081 635
imp 4076 4082
= 1421 17
imp 4084 89
all 4085
imp 4086 89
imp 108 1425
imp 4087 4088
all 4089
spec 125 17 1317
spec 4090 3730 4091
spec 4083 5 4092
+ 17 364
= 4094 3730
spec 4069 364 1317
+ 1 112
= 113 4097
spec 15 17 1317
spec 4098 364 4099
mp 4095 4096 4100
intro 4101
mp 4071 4093 4102
mp 4067 4103 1317
mp 117 4063 4104
+ 1075 1
* 1525 5
s 4107
= 4106 4108
imp 4109 89
all 4110
imp 4111 89
* 1 4108
+ 4113 512
= 17 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4112 4119
imp 4120 89
= 169 757
imp 4122 89
all 4123
imp 4124 89
imp 2606 325
imp 4125 4126
all 4127
all 4128
imp 4129 89
imp 4121 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
spec 4136 1 1317
imp 1909 3959
imp 3779 4140
all 4141
all 4142
imp 4143 89
imp 3939 4144
imp 4145 89
spec 3919 17 1317
mp 3939 1317 1317
= 665 690
imp 4149 89
all 4150
imp 4151 89
= 364 824
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 822 4157
imp 4158 89
= 127 824
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 822 4164
imp 4165 89
imp 4159 4166
imp 4152 4167
= 364 692
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 689 4173
imp 4174 89
imp 4036 4175
imp 4125 4176
all 4177
spec 4178 5 1317
spec 4168 1 4179
mp 3779 4180 1317
imp 1239 4159
imp 4152 4182
imp 2606 4036
imp 4125 4184
all 4185
spec 4186 5 1317
spec 4183 1 4187
mp 3779 4188 1317
mp 1909 4189 1317
mp 3952 4181 4190
intro 4191
intro 4192
gen 4193
gen 4194
mp 4143 4148 4195
intro 4196
mp 4146 4147 4197
intro 4198
mp 3921 4139 4199
intro 4200
intro 4201
mp 3963 1317 1317
intro 4203
intro 4204
mp 3965 1317 4205
intro 4206
dne 4207
mp 3963 4202 4208
intro 4209
intro 4148
intro 4211
mp 3965 1317 4212
intro 4213
dne 4214
mp 3939 4210 4215
intro 4216
mp 3966 4217 1317
mp 4138 1317 4218
intro 4219
gen 4220
mp 3968 4105 4221
intro 4222
dne 4223
mp 3924 1317 4224
intro 4225
gen 4226
mp 3798 3892 4227
intro 4228
dne 4229
intro 4230
mp 3735 1317 1317
intro 4232
intro 4233
mp 3737 1317 4234
intro 4235
dne 4236
mp 3735 4231 4237
intro 4238
mp 3729 1317 1317
intro 4240
intro 4241
mp 3737 1317 4242
intro 4243
dne 4244
mp 3729 4239 4245
intro 4246
mp 3738 1317 1317
intro 4248
intro 4249
mp 3740 1317 4250
intro 4251
dne 4252
mp 3738 4247 4253
intro 4254
mp 229 1317 1317
intro 4256
intro 4257
mp 3740 1317 4258
intro 4259
dne 4260
mp 229 4255 4261
intro 4262
mp 3741 4263 1317
mp 3792 1317 4264
intro 4265
gen 4266
mp 3743 3760 4267
intro 4268
dne 4269
gen 4270
gen 4271
gen 4272
gen 4273
mp 716 3726 4274
intro 4275
imp 699 3959
imp 756 4277
all 4278
all 4279
imp 4280 89
all 4281
imp 4282 89
imp 264 4283
all 4284
= 25 17
imp 4286 89
all 4287
imp 4288 89
spec 4284 5 1317
spec 92 5 1317
mp 4289 4290 4291
intro 4292
= 169 561
imp 4294 89
all 4295
imp 4296 89
imp 4297 4277
all 4298
all 4299
imp 4300 89
all 4301
imp 4302 89
imp 423 4303
imp 4284 4304
all 4305
= 2 17
imp 4307 89
all 4308
imp 4309 89
= 169 0
imp 4311 89
all 4312
imp 4313 89
imp 4314 651
all 4315
all 4316
imp 4317 89
all 4318
imp 4319 89
imp 4310 4320
ind 4284
= 512 3945
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 3943 4327
imp 4328 89
= 0 318
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 307 4334
imp 4335 89
imp 4329 4336
imp 4314 4337
all 4338
all 4339
spec 4318 0 1317
= 169 17
imp 4342 89
all 4343
imp 4344 89
spec 181 5 1317
= 665 0
imp 4347 89
all 4348
imp 4349 89
= 665 5
imp 4351 89
all 4352
imp 4353 89
imp 97 4354
imp 4350 4355
= 562 17
imp 4357 89
all 4358
imp 4359 89
imp 108 1429
imp 4360 4361
all 4362
spec 125 6 1317
spec 4363 0 4364
spec 4356 5 4365
mp 4314 4366 1317
spec 97 5 1317
mp 4310 4367 4368
mp 4345 4346 4369
intro 4370
dne 4371
intro 4372
intro 4373
gen 4374
gen 4375
mp 4340 4341 4376
intro 4377
intro 4378
mp 4321 4322 4379
mp 264 1317 1317
= 169 563
imp 4382 89
all 4383
imp 4384 89
imp 1909 535
imp 4385 4386
all 4387
all 4388
imp 4389 89
all 4390
imp 4391 89
imp 831 89
all 4393
spec 1946 5 1959
= 169 1075
imp 4396 89
all 4397
imp 4398 89
imp 773 4043
imp 4399 4400
all 4401
all 4402
imp 4403 89
all 4404
imp 4405 89
= 169 1046
imp 4407 89
all 4408
imp 4409 89
+ 1051 17
= 5 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 4410 4416
imp 4417 89
imp 4175 4043
imp 683 4419
all 4420
all 4421
imp 4422 89
imp 4418 4423
imp 4424 89
imp 4425 89
all 4426
= 59 512
imp 4428 89
all 4429
imp 4430 89
imp 1563 4431
imp 229 4432
all 4433
= 169 1928
imp 4435 89
all 4436
imp 4437 89
+ 1933 17
= 5 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4438 4444
imp 4445 89
= 512 1902
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 1900 4451
imp 4452 89
= 112 1902
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 1900 4458
imp 4459 89
imp 4453 4460
imp 3779 4461
all 4462
all 4463
imp 4464 89
imp 4446 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 1563 4470
imp 4434 4471
imp 1576 4472
= 216 512
imp 4474 89
all 4475
imp 4476 89
= 59 519
imp 4478 89
all 4479
imp 4480 89
imp 264 4481
imp 229 4482
all 4483
= 169 2472
imp 4485 89
all 4486
imp 4487 89
+ 2477 17
= 5 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4488 4494
imp 4495 89
= 519 766
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 763 4501
imp 4502 89
= 112 766
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 763 4508
imp 4509 89
imp 4503 4510
imp 511 4511
all 4512
all 4513
imp 4514 89
imp 4496 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 3975 4520
imp 4484 4521
imp 4477 4522
all 4523
= 690 521
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 518 4529
imp 4530 89
imp 4531 535
imp 511 4532
all 4533
all 4534
imp 4535 89
imp 507 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 264 4541
imp 500 4542
imp 493 4543
all 4544
all 4545
spec 551 5 1317
spec 4546 112 4547
spec 4524 17 4548
spec 4473 1 4549
mp 359 4550 1317
= 8 519
imp 4552 89
all 4553
imp 4554 89
imp 4555 4431
imp 229 4556
spec 4557 1 1317
mp 229 4558 1317
= 128 512
imp 4560 89
all 4561
imp 4562 89
= 25 364
imp 4564 89
all 4565
imp 4566 89
imp 1425 108
imp 4567 4568
spec 125 1 1317
spec 124 112 4570
spec 4569 364 4571
mp 363 4572 1317
mp 4563 4573 1317
mp 3975 4559 4574
intro 4575
intro 4576
gen 4577
mp 371 4551 4578
= 3817 127
imp 4580 89
all 4581
imp 4582 89
= 25 690
imp 4584 89
all 4585
imp 4586 89
imp 3837 108
imp 4587 4588
spec 124 512 4570
spec 4589 112 4590
= 8 690
imp 4592 89
all 4593
imp 4594 89
imp 1892 4595
= 8 757
imp 4597 89
all 4598
imp 4599 89
imp 1909 4600
all 4601
= 8 764
imp 4603 89
all 4604
imp 4605 89
imp 1919 4606
all 4607
all 4608
spec 556 512 1317
spec 4609 364 4610
spec 4602 17 4611
spec 4596 1 4612
mp 831 4613 1317
mp 4555 4591 4614
mp 4583 4615 1317
mp 363 4579 4616
= 169 1525
imp 4618 89
all 4619
imp 4620 89
imp 2606 4460
imp 4621 4622
all 4623
all 4624
imp 4625 89
all 4626
imp 4627 89
spec 4626 1 1317
= 5 364
imp 4630 89
= 512 2661
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 2660 4636
imp 4637 89
= 127 2661
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 2660 4643
imp 4644 89
imp 4638 4645
imp 1253 4646
= 364 766
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 763 4652
imp 4653 89
imp 4503 4654
imp 3911 4655
all 4656
spec 4657 5 1317
spec 4647 1 4658
mp 683 4659 1317
= 7 787
imp 4661 89
all 4662
imp 4663 89
+ 793 5
= 792 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4664 4670
imp 4671 89
imp 4672 4638
imp 1253 4673
imp 2625 4503
imp 3911 4675
all 4676
spec 4677 5 1317
spec 4674 1 4678
mp 683 4679 1317
mp 773 4680 1317
mp 4175 4660 4681
intro 4682
= 25 512
imp 4684 89
all 4685
imp 4686 89
imp 1453 4354
imp 121 4688
spec 210 5 1317
spec 4689 364 4690
= 665 6
imp 4692 89
all 4693
imp 4694 89
imp 4695 121
spec 252 5 1317
spec 4696 364 4697
mp 4399 4698 1317
mp 4687 4691 4699
mp 4631 4700 1317
mp 683 4683 4701
mp 4043 1317 4702
intro 4703
* 6 690
s 4705
= 169 4706
imp 4707 89
all 4708
imp 4709 89
* 1 4706
+ 4711 17
= 127 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4710 4717
imp 4718 89
subst 1874 5 364 1317 1876
= 7 1077
imp 4721 89
all 4722
imp 4723 89
+ 1082 5
= 764 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4724 4730
imp 4731 89
= 127 1548
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 1546 4737
imp 4738 89
= 562 1077
imp 4740 89
all 4741
imp 4742 89
+ 1082 127
= 764 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
= 1151 1527
imp 4752 89
all 4753
imp 4754 89
+ 1532 364
= 792 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4755 4761
imp 4762 89
= 7 1527
imp 4764 89
all 4765
imp 4766 89
+ 1532 5
= 792 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4767 4773
imp 4774 89
= 127 1
imp 4775 4776
imp 4763 4777
s 690
* 4779 792
s 4780
= 169 4781
imp 4782 89
all 4783
imp 4784 89
* 1 4781
+ 4786 17
= 1215 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4785 4792
imp 4793 89
= 7 4781
imp 4795 89
all 4796
imp 4797 89
+ 4786 5
= 1215 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4798 4804
imp 4805 89
imp 4806 104
imp 4794 4807
all 4808
= 7 2631
imp 4810 89
all 4811
imp 4812 89
+ 2636 5
= 1626 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4813 4819
imp 4820 89
imp 4821 104
imp 2934 4822
all 4823
all 4824
= 1696 462
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 460 4830
imp 4831 89
= 1696 617
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 616 4837
imp 4838 89
imp 4839 104
imp 4832 4840
all 4841
all 4842
all 4843
spec 630 757 1317
spec 4844 690 4845
spec 4825 364 4846
spec 4809 112 4847
spec 4778 1 4848
mp 4751 4849 1317
mp 4732 4850 1317
subst 4739 112 1 4851 1317
intro 4852
* 6 764
s 4854
= 169 4855
imp 4856 89
all 4857
imp 4858 89
* 1 4855
+ 4860 17
= 792 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4859 4866
imp 4867 89
= 1 512
refl 364
law 4870
subst 4869 364 5 4720 4871
subst 4868 5 364 4872 1317
mp 4732 4853 4873
subst 4719 364 5 4720 4874
mp 4043 1317 4875
intro 4876
mp 4631 4704 4877
intro 4878
dne 4879
intro 4880
intro 4881
gen 4882
gen 4883
mp 4403 4629 4884
intro 4885
intro 4886
mp 4422 1317 1317
intro 4888
intro 4889
mp 4424 1317 4890
intro 4891
dne 4892
mp 4422 4887 4893
intro 4894
mp 4418 1317 1317
intro 4896
intro 4897
mp 4424 1317 4898
intro 4899
dne 4900
mp 4418 4895 4901
intro 4902
mp 4425 4903 1317
mp 4628 1317 4904
intro 4905
gen 4906
mp 4427 4617 4907
intro 4908
dne 4909
mp 4406 1317 4910
intro 4911
gen 4912
mp 4394 4395 4913
intro 4914
dne 4915
mp 4392 1317 4916
intro 4917
gen 4918
mp 4282 4381 4919
intro 4920
dne 4921
intro 4922
= 25 168
imp 4924 89
all 4925
imp 4926 89
imp 186 108
imp 4927 4928
spec 124 193 4570
spec 4929 17 4930
spec 102 1 1317
mp 102 4931 4932
mp 423 4933 1317
mp 264 4923 4934
intro 4935
intro 4936
gen 4937
mp 4306 4380 4938
mp 4285 4293 4939
intro 4940
intro 4941
intro 4942
gen 4943
gen 4944
gen 4945
gen 4946
mp 664 4276 4947
intro 4948
+ 470 5
= 4950 364
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 616 4955
imp 4956 89
+ 470 17
= 4958 364
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 460 4963
imp 4964 89
= 665 1046
imp 4966 89
all 4967
imp 4968 89
* 1046 1
+ 4970 112
= 4971 512
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4969 4976
imp 4977 89
+ 4970 5
= 4979 512
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 1050 4984
imp 4985 89
imp 4986 1452
imp 4978 4987
* 1928 1
+ 4989 17
= 4990 519
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4438 4995
imp 4996 89
+ 4989 5
= 4998 519
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 1932 5003
imp 5004 89
imp 5005 104
imp 4997 5006
all 5007
= 587 690
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 586 5013
imp 5014 89
= 289 690
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 287 5020
imp 5021 89
imp 5022 104
imp 5015 5023
all 5024
all 5025
spec 606 127 1317
spec 5026 302 5027
spec 5008 5 5028
spec 4988 1 5029
imp 1059 4986
* 514 1
+ 5032 5
= 5033 519
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 518 5038
imp 5039 89
imp 528 5040
all 5041
= 690 318
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 307 5047
imp 5048 89
= 309 690
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 307 5054
imp 5055 89
imp 5049 5056
all 5057
all 5058
spec 611 127 1317
spec 5059 112 5060
spec 5042 17 5061
spec 5031 5 5062
mp 469 5063 1317
mp 4965 5030 5064
spec 5031 1 5062
mp 624 5066 1317
mp 4957 5065 5067
intro 5068
intro 5069
gen 5070
gen 5071
gen 5072
gen 5073
gen 5074
mp 631 4949 5075
intro 5076
mp 307 1317 1317
intro 5078
intro 5079
mp 324 1317 5080
intro 5081
dne 5082
mp 307 1317 5083
mp 322 1317 1317
intro 5085
intro 5086
mp 324 1317 5087
intro 5088
dne 5089
spec 4960 1 1317
* 428 5
+ 5092 17
= 5093 1
subst 1966 127 318 1317 1968
= 5093 42
= 470 461
spec 66 303 1317
spec 5097 1 5098
refl 309
law 5100
subst 5096 308 317 5099 5101
subst 5094 318 127 5095 5102
mp 310 5091 5103
intro 5104
mp 4962 1317 5105
intro 5106
gen 5107
mp 321 5090 5108
intro 5109
dne 5110
mp 313 5084 5111
intro 5112
intro 5113
gen 5114
gen 5115
gen 5116
gen 5117
mp 612 5077 5118
intro 5119
imp 573 89
all 5121
= 112 17
+ 568 17
= 569 5124
+ 1 127
= 5126 4097
= 127 112
imp 5127 5128
+ 1 364
= 5130 13
= 364 5
imp 5131 5132
all 5133
spec 46 112 1317
spec 5134 17 5135
spec 5129 568 5136
* 563 17
+ 5138 127
= 5139 1
= 512 1
* 563 1
+ 5142 112
+ 5138 112
= 5143 5144
imp 264 1452
imp 121 5146
spec 214 5 1317
spec 5147 1 5148
= 665 563
imp 5150 89
all 5151
imp 5152 89
= 562 1075
imp 5154 89
all 5155
imp 5156 89
+ 3761 112
= 5158 512
+ 5142 127
= 5160 512
imp 5161 204
imp 5159 5162
imp 5157 5163
= 1151 1525
imp 5165 89
all 5166
imp 5167 89
+ 3893 127
= 5169 519
* 1075 1
+ 5171 364
= 5172 519
imp 5173 204
imp 5170 5174
imp 5168 5175
all 5176
= 4106 4779
imp 5178 89
all 5179
imp 5180 89
+ 4107 364
= 5182 690
* 1525 1
+ 5184 17
= 5185 690
imp 5186 204
imp 5183 5187
imp 5181 5188
all 5189
all 5190
s 757
= 562 5192
imp 5193 89
all 5194
imp 5195 89
* 4779 5
+ 5197 112
= 5198 757
* 4779 1
+ 5200 17
= 5201 757
imp 5202 204
imp 5199 5203
imp 5196 5204
all 5205
all 5206
all 5207
= 569 764
= 572 764
imp 5210 204
imp 5209 5211
imp 567 5212
all 5213
all 5214
all 5215
all 5216
spec 581 364 1317
spec 5217 127 5218
spec 5208 17 5219
spec 5191 112 5220
spec 5177 1 5221
spec 5164 5 5222
mp 5153 5223 1317
mp 573 5224 1317
mp 570 5225 1317
mp 108 5149 5226
= 1151 1075
imp 5228 89
all 5229
imp 5230 89
= 5139 512
= 5143 512
imp 5233 264
imp 5232 5234
imp 5231 5235
= 4106 1525
imp 5237 89
all 5238
imp 5239 89
+ 3893 364
= 5241 519
+ 5171 127
= 5243 519
imp 5244 204
imp 5242 5245
imp 5240 5246
all 5247
+ 1525 1
= 5249 4779
imp 5250 89
all 5251
imp 5252 89
+ 4107 512
= 5254 690
imp 5255 5187
imp 5253 5256
all 5257
all 5258
spec 5208 112 5219
spec 5259 17 5260
spec 5248 5 5261
spec 5236 1 5262
mp 567 5263 1317
mp 570 5264 1317
mp 573 5265 1317
mp 204 5227 5266
subst 1874 5 1 5267 1876
subst 1334 1 5 5268 1468
refl 5124
law 5270
subst 5145 5 1 5269 5271
= 1 5158
refl 572
law 5274
subst 5273 572 364 1317 5275
subst 5141 572 5124 5272 5276
subst 5140 364 5124 5277 1317
mp 5125 5137 5278
mp 5123 1317 5279
intro 5280
gen 5281
mp 5122 1317 5282
intro 5283
dne 5284
mp 37 1317 5285
intro 5286
gen 5287
mp 590 1317 5288
intro 5289
dne 5290
intro 5291
mp 598 1317 1317
intro 5293
intro 5294
mp 600 1317 5295
intro 5296
dne 5297
mp 598 5292 5298
intro 5299
mp 287 1317 1317
intro 5301
intro 5302
mp 600 1317 5303
intro 5304
dne 5305
mp 287 5300 5306
intro 5307
mp 601 5308 1317
intro 5309
mp 591 1317 1317
intro 5311
intro 5312
mp 593 1317 5313
intro 5314
dne 5315
mp 591 5310 5316
intro 5317
mp 586 1317 1317
intro 5319
intro 5320
mp 593 1317 5321
intro 5322
dne 5323
mp 586 5318 5324
intro 5325
mp 594 5326 1317
intro 5327
intro 5328
gen 5329
gen 5330
gen 5331
gen 5332
mp 607 5120 5333
intro 5334
s 5139
+ 5336 1
= 5337 5139
imp 5338 89
all 5339
imp 5340 89
spec 181 569 1317
+ 5158 1
= 5343 5139
imp 5344 89
all 5345
imp 5346 89
= 5337 5158
imp 5348 89
all 5349
imp 5350 89
* 1075 112
+ 5352 364
s 5353
+ 5354 1
* 1075 17
+ 5356 127
= 5355 5357
imp 5358 89
all 5359
imp 5360 89
+ 5357 1
= 5362 5
imp 5363 89
all 5364
imp 5365 89
= 5355 5
imp 5367 89
all 5368
imp 5369 89
imp 5366 5370
imp 5361 5371
* 1525 127
+ 5373 512
s 5374
+ 5375 1
= 5376 17
imp 5377 89
all 5378
imp 5379 89
= 5376 5
imp 5381 89
all 5382
imp 5383 89
imp 108 5384
imp 5380 5385
all 5386
s 569
spec 125 5388 1317
spec 5387 572 5389
spec 5372 569 5390
+ 5138 563
+ 5392 1
= 5393 5158
imp 5394 89
all 5395
imp 5396 89
= 5337 5392
imp 5398 89
all 5399
imp 5400 89
+ 5352 1075
= 5355 5402
imp 5403 89
all 5404
imp 5405 89
+ 5402 1
= 5407 5
imp 5408 89
all 5409
imp 5410 89
imp 5411 5370
imp 5406 5412
+ 568 561
spec 5387 5414 5389
spec 5413 572 5415
+ 5138 561
+ 5417 1
= 5418 5392
imp 5419 89
all 5420
imp 5421 89
= 5337 5417
imp 5423 89
all 5424
imp 5425 89
+ 5352 563
= 5355 5427
imp 5428 89
all 5429
imp 5430 89
+ 5427 1
= 5432 5
imp 5433 89
all 5434
imp 5435 89
imp 5436 5370
imp 5431 5437
+ 568 283
spec 5387 5439 5389
spec 5438 5414 5440
= 5388 5439
= 5336 1
imp 5443 5370
spec 110 5388 1317
spec 5444 5439 5445
= 1 5417
addS 568 112
law 5448
refl 5439
law 5450
subst 5447 5439 5388 5449 5451
mp 5442 5446 5452
mp 5426 5441 5453
+ 5138 1
= 5455 5138
imp 5456 89
all 5457
imp 5458 89
+ 5352 1
= 5460 5352
imp 5461 89
all 5462
imp 5463 89
+ 5352 5
= 5432 5465
imp 5466 89
all 5467
imp 5468 89
imp 1439 5469
imp 5464 5470
+ 5373 1
= 5472 5373
imp 5473 89
all 5474
imp 5475 89
+ 5373 17
+ 5477 1
+ 5373 5
= 5478 5479
imp 5480 89
all 5481
imp 5482 89
imp 108 5483
imp 5476 5484
all 5485
* 4779 364
+ 5487 1
= 5488 112
imp 5489 89
all 5490
imp 5491 89
+ 5487 17
+ 5493 1
= 5494 135
imp 5495 89
all 5496
imp 5497 89
imp 108 5498
imp 5492 5499
all 5500
all 5501
spec 144 568 1317
spec 5502 568 5503
spec 5486 283 5504
spec 5471 561 5505
spec 92 568 1317
mp 5459 5506 5507
mp 567 5508 1317
mp 5422 5454 5509
mp 5401 5416 5510
+ 3761 1
= 5512 5158
imp 5513 89
all 5514
imp 5515 89
= 5393 3761
imp 5517 89
all 5518
imp 5519 89
= 5407 5356
imp 5521 89
all 5522
imp 5523 89
+ 5356 1
= 5525 5
imp 5526 89
all 5527
imp 5528 89
imp 5529 5411
imp 5524 5530
+ 5373 1525
+ 5532 1
= 5533 17
imp 5534 89
all 5535
imp 5536 89
= 5533 5
imp 5538 89
all 5539
imp 5540 89
imp 108 5541
imp 5537 5542
all 5543
spec 125 5414 1317
spec 5544 571 5545
spec 5531 572 5546
* 563 168
+ 5548 1
= 5549 3761
imp 5550 89
all 5551
imp 5552 89
= 5393 5548
imp 5554 89
all 5555
imp 5556 89
* 1075 283
= 5407 5558
imp 5559 89
all 5560
imp 5561 89
+ 5558 1
= 5563 5
imp 5564 89
all 5565
imp 5566 89
imp 5567 5411
imp 5562 5568
* 561 6
spec 5544 5570 5545
spec 5569 571 5571
= 5414 5570
= 5392 1
imp 5574 5411
spec 110 5414 1317
spec 5575 5570 5576
= 1 5548
mulS 561 5
law 5579
refl 5570
law 5581
subst 5578 5570 5414 5580 5582
mp 5573 5577 5583
mp 5557 5572 5584
= 1151 563
imp 5586 89
all 5587
imp 5588 89
= 4106 1075
imp 5590 89
all 5591
imp 5592 89
= 5563 3893
imp 5594 89
all 5595
imp 5596 89
imp 4354 5597
imp 5593 5598
= 5249 1525
imp 5600 89
all 5601
imp 5602 89
* 1525 17
+ 5604 1
= 5605 4107
imp 5606 89
all 5607
imp 5608 89
imp 108 5609
imp 5603 5610
all 5611
+ 4779 1
= 5613 112
imp 5614 89
all 5615
imp 5616 89
* 4779 17
+ 5618 1
= 5619 148
imp 5620 89
all 5621
imp 5622 89
imp 108 5623
imp 5617 5624
all 5625
all 5626
spec 157 561 1317
spec 5627 561 5628
spec 5612 6 5629
spec 5599 1 5630
spec 92 561 1317
mp 5589 5631 5632
mp 186 5633 1317
mp 5553 5585 5634
mp 5520 5547 5635
= 572 572
spec 5514 17 1317
mp 5637 5638 5275
intro 5639
mp 5516 5636 5640
mp 5397 5511 5641
mp 5351 5391 5642
= 572 569
= 5158 1
imp 5645 5366
spec 110 572 1317
spec 5646 569 5647
= 1 5139
refl 569
law 5650
subst 5649 569 364 1317 5651
subst 5645 364 569 5652 1317
mp 5644 5648 5653
mp 5347 5643 5654
mp 5341 5342 5655
intro 5656
imp 204 89
spec 559 1 1317
spec 558 5 5659
mp 5658 5660 1317
mp 186 5657 5661
intro 5662
dne 5663
intro 5664
intro 5665
intro 5666
gen 5667
gen 5668
gen 5669
gen 5670
gen 5671
gen 5672
mp 582 5335 5673
intro 5674
imp 272 264
spec 206 5 1317
spec 5676 1 5677
mp 200 5678 1317
mp 204 1337 5679
imp 1452 121
spec 110 5 1317
spec 5681 1 5682
mp 104 5683 1469
mp 108 1317 5684
intro 5685
mp 1335 5680 5686
intro 5687
gen 5688
gen 5689
mp 560 5675 5690
intro 5691
+ 5 317
= 5693 127
spec 4565 317 1317
* 5 428
+ 17 5696
= 5697 1
= 25 42
spec 15 5 1317
spec 5699 317 5700
subst 5698 318 127 5095 5701
mp 5694 5695 5702
intro 5703
mp 4567 1317 5704
intro 5705
gen 5706
mp 321 5090 5707
intro 5708
dne 5709
intro 5710
gen 5711
gen 5712
gen 5713
gen 5714
mp 557 5692 5715
intro 5716
* 6 364
s 5718
* 5719 1
* 1046 17
s 5721
= 5720 5722
imp 5723 89
all 5724
imp 5725 89
imp 2205 5726
all 5727
imp 5728 89
all 5729
imp 204 368
imp 229 5731
all 5732
* 6 512
s 5734
* 5735 1
* 818 17
s 5737
= 5736 5738
imp 5739 89
all 5740
imp 5741 89
imp 423 5742
all 5743
imp 5744 89
all 5745
imp 5746 89
imp 5733 5747
imp 359 5748
spec 442 17 1317
spec 5749 5 5750
mp 493 5751 1317
mp 500 5752 1317
+ 1051 112
= 5 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 4969 5759
imp 5760 89
imp 699 4043
imp 683 5762
all 5763
all 5764
imp 5765 89
imp 5761 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
s 5092
* 427 364
+ 5773 17
* 5772 5774
+ 364 5775
= 5776 462
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 460 5781
imp 5782 89
* 1928 112
s 5784
* 1927 519
+ 5786 127
* 5785 5787
+ 519 5788
= 5789 521
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 518 5794
imp 5795 89
imp 528 5796
imp 511 5797
all 5798
all 5799
imp 5800 89
imp 5783 5801
imp 5802 89
s 308
* 302 127
+ 5805 5
* 5804 5806
+ 127 5807
spec 5769 5808 1317
= 25 427
imp 5810 89
all 5811
imp 5812 89
imp 121 4695
spec 175 5 1317
spec 5814 302 5815
= 128 427
imp 5817 89
all 5818
imp 5819 89
= 25 127
imp 5821 89
all 5822
imp 5823 89
imp 1425 121
imp 928 5825
= 128 17
imp 5827 89
all 5828
imp 5829 89
imp 108 635
imp 5830 5831
all 5832
spec 125 5 1317
spec 5833 112 5834
spec 5826 302 5835
mp 5824 5836 1317
+ 2255 1
= 5838 427
imp 5839 89
all 5840
imp 5841 89
= 128 2255
imp 5843 89
all 5844
imp 5845 89
= 1421 723
imp 5847 89
all 5848
imp 5849 89
+ 723 1
= 5851 5
imp 5852 89
all 5853
imp 5854 89
imp 5855 1425
imp 5850 5856
= 3802 17
imp 5858 89
all 5859
imp 5860 89
imp 108 3806
imp 5861 5862
all 5863
spec 125 112 1317
spec 5864 738 5865
spec 5857 302 5866
= 112 738
imp 4776 1425
spec 110 112 1317
spec 5869 738 5870
= 1 2255
spec 56 112 1317
refl 738
law 5874
subst 5872 738 112 5873 5875
mp 5868 5871 5876
mp 5846 5867 5877
= 128 127
imp 5879 89
all 5880
imp 5881 89
= 216 283
imp 5883 89
all 5884
imp 5885 89
= 216 561
imp 5887 89
all 5888
imp 5889 89
= 5851 568
imp 5891 89
all 5892
imp 5893 89
imp 1425 5894
imp 5890 5895
= 216 563
imp 5897 89
all 5898
imp 5899 89
* 51 17
+ 5901 1
= 5902 3761
imp 5903 89
all 5904
imp 5905 89
imp 108 5906
imp 5900 5907
all 5908
= 5902 148
imp 5910 89
all 5911
imp 5912 89
imp 108 5913
imp 493 5914
all 5915
all 5916
spec 157 51 1317
spec 5917 168 5918
spec 5909 112 5919
spec 5896 112 5920
spec 220 17 1317
mp 5886 5921 5922
spec 92 112 1317
mp 5882 5923 5924
mp 5842 5878 5925
mp 5820 5837 5926
mp 5813 5816 5927
mp 460 1317 5928
* 1 5806
+ 5930 127
* 5931 303
+ 5932 5
= 5808 5933
spec 5778 5931 1317
s 470
* 5936 5774
+ 364 5937
* 1 5774
+ 5939 364
* 5940 428
+ 5941 17
= 5938 5942
s 4970
* 1045 512
+ 5945 5
* 5944 5946
+ 512 5947
* 1 5946
+ 5949 512
* 5950 1046
+ 5951 5
= 5948 5952
all 5953
s 4989
* 1927 17
+ 5956 5
* 5955 5957
+ 17 5958
* 1 5957
+ 5960 17
* 5961 1928
+ 5962 5
= 5959 5963
all 5964
all 5965
spec 455 302 1317
spec 5966 127 5967
spec 5954 5 5968
spec 5943 1 5969
mp 5934 5935 5970
intro 5971
mp 5780 5929 5972
intro 5973
mp 5783 1317 5974
= 5032 5788
imp 5976 89
all 5977
imp 5978 89
= 690 4489
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 4488 5984
imp 5985 89
* 2472 1
= 5987 5
imp 5988 89
all 5989
imp 5990 89
+ 690 5
= 5992 4489
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 4488 5997
imp 5998 89
imp 5991 5999
imp 5986 6000
+ 5945 112
* 5722 6002
* 561 690
s 6004
= 169 6005
imp 6006 89
all 6007
imp 6008 89
* 1 6005
+ 6010 17
= 757 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6009 6016
imp 6017 89
* 6005 1
= 6019 5
imp 6020 89
all 6021
imp 6022 89
+ 757 5
= 6024 6011
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6009 6029
imp 6030 89
imp 6023 6031
imp 6018 6032
all 6033
* 1226 1
= 6035 5
imp 6036 89
all 6037
imp 6038 89
+ 764 5
= 6040 2463
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 2462 6045
imp 6046 89
imp 6039 6047
imp 2470 6048
all 6049
all 6050
= 792 462
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 460 6056
imp 6057 89
+ 792 5
= 6059 462
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 460 6064
imp 6065 89
imp 474 6066
imp 6058 6067
all 6068
all 6069
all 6070
spec 488 512 1317
spec 6071 364 6072
spec 6051 5 6073
spec 6034 1 6074
spec 6001 6003 6075
mp 528 6076 1317
= 5032 5785
imp 6078 89
all 6079
imp 6080 89
* 1092 127
s 6082
= 5987 6083
imp 6084 89
all 6085
imp 6086 89
* 6083 5
= 5987 6088
imp 6089 89
all 6090
imp 6091 89
imp 6087 6092
= 6019 17
imp 6094 89
all 6095
imp 6096 89
= 6019 69
imp 6098 89
all 6099
imp 6100 89
imp 6097 6101
all 6102
spec 249 5719 1317
spec 6103 5722 6104
spec 6093 6002 6105
= 7 512
imp 6107 89
all 6108
imp 6109 89
* 1992 1
= 6111 6083
imp 6112 89
all 6113
imp 6114 89
imp 6110 6115
spec 6116 5 1317
mp 511 6117 1317
mp 6081 6106 6118
mp 5979 6077 6119
intro 6120
intro 6121
gen 6122
gen 6123
mp 5800 5975 6124
intro 6125
mp 5803 5809 6126
intro 6127
mp 5771 1317 6128
intro 6129
gen 6130
mp 5730 5753 6131
intro 6132
dne 6133
intro 6134
intro 6135
intro 6136
gen 6137
gen 6138
gen 6139
gen 6140
mp 552 5717 6141
intro 6142
mp 460 1317 1317
intro 6144
intro 6145
mp 468 1317 6146
intro 6147
dne 6148
mp 460 1317 6149
mp 466 1317 1317
intro 6151
intro 6152
mp 468 1317 6153
intro 6154
dne 6155
+ 512 17
= 6157 5754
imp 6158 89
all 6159
imp 6160 89
= 4970 17
imp 6162 89
all 6163
+ 519 112
+ 1933 127
= 6165 6166
imp 6167 89
all 6168
imp 6169 89
* 8 1046
+ 6171 112
= 6157 6172
spec 6168 8 1317
* 18 1928
+ 6175 127
= 4097 6176
* 5 1046
+ 6178 112
= 1 519
refl 512
law 6181
subst 6180 512 6179 1317 6182
* 17 1928
+ 6184 127
+ 6185 1
= 6186 6176
= 1 112
* 1928 5
= 1 6189
refl 4970
law 6191
subst 6190 4970 17 1317 6192
refl 17
law 6194
subst 6188 17 4970 6193 6195
+ 6185 6189
= 6197 1
* 127 364
* 1 6199
* 1 364
* 5 6199
* 5 364
+ 6203 112
+ 6202 6204
+ 5 6205
+ 6201 6206
+ 6200 6207
+ 1 6208
= 1 6176
= 6176 1
+ 6202 6203
+ 5 6212
+ 6201 6213
+ 6200 6214
+ 1 6215
+ 6216 112
* 364 512
* 5 6218
* 5 512
* 17 6218
* 17 512
+ 6221 6222
+ 17 6223
+ 6220 6224
+ 6219 6225
+ 5 6226
+ 6227 127
= 6228 1
+ 6215 112
+ 1 6230
+ 6226 127
+ 5 6232
= 6233 8
= 6232 1
+ 6214 112
+ 6200 6236
+ 6225 127
+ 6219 6238
+ 6219 1
= 6239 6240
= 6238 1
+ 6213 112
+ 6201 6243
+ 6224 127
+ 6220 6245
+ 6220 1
= 6246 6247
= 6245 1
+ 6212 112
+ 5 6250
+ 6223 127
+ 17 6252
= 6253 25
+ 6223 1
+ 6222 1
+ 6221 6256
= 6255 6257
* 512 519
* 112 6259
+ 6260 5
+ 6261 1
+ 6260 8
= 6262 6263
all 6264
spec 23 6202 1317
spec 6265 6203 6266
spec 6258 112 6267
refl 6251
law 6269
subst 6254 6250 6205 6268 6270
+ 6224 1
+ 17 6255
= 6272 6273
+ 112 8
= 159 6275
all 6276
spec 23 5 1317
spec 6277 6212 6278
spec 6274 112 6279
subst 6249 6251 6206 6271 6280
refl 6244
law 6282
subst 6248 6243 6206 6281 6283
+ 6225 1
+ 6220 6272
= 6285 6286
* 17 519
+ 6288 5
+ 6289 1
+ 6288 8
= 6290 6291
all 6292
spec 23 6201 1317
spec 6293 6213 6294
spec 6287 112 6295
subst 6242 6244 6207 6284 6296
refl 6237
law 6298
subst 6241 6236 6207 6297 6299
+ 6226 1
+ 6219 6285
= 6301 6302
* 17 6259
+ 6304 5
+ 6305 1
+ 6304 8
= 6306 6307
all 6308
spec 23 6200 1317
spec 6309 6214 6310
spec 6303 112 6311
subst 6235 6237 6208 6300 6312
refl 6231
law 6314
subst 6234 6230 6208 6313 6315
+ 6227 1
+ 5 6301
= 6317 6318
spec 23 1 1317
spec 22 6215 6320
spec 6319 112 6321
subst 6229 6231 6209 6316 6322
= 6176 5126
= 6175 1
+ 6199 364
+ 51 6326
* 13 6327
+ 5 17
+ 6218 512
+ 51 6330
* 6329 6331
= 6332 1
+ 6200 6201
+ 1 6334
+ 6335 6213
+ 6219 6220
+ 5 6337
+ 6338 6224
= 6339 1
+ 6334 6213
+ 1 6341
+ 6337 6224
+ 5 6343
= 6344 8
+ 6337 1
+ 6219 6247
= 6346 6347
spec 6309 6201 6310
spec 6348 6213 6349
refl 6342
law 6351
subst 6345 6341 6215 6350 6352
+ 6338 1
+ 5 6346
= 6354 6355
spec 22 6334 6320
spec 6356 6213 6357
subst 6340 6342 6216 6353 6358
* 1 6327
* 5 6327
+ 6360 6361
* 5 6331
* 17 6331
+ 6363 6364
= 6365 1
+ 6335 6361
+ 6338 6364
= 6368 6354
= 6364 1
* 5 51
* 5 6326
+ 6371 6372
* 17 51
* 17 6330
+ 6374 6375
= 6376 1
+ 5 6372
+ 17 6375
= 6379 25
+ 6218 1
* 17 6381
+ 6221 70
= 6382 6383
* 112 8
+ 148 238
= 6385 6386
all 6387
spec 74 5 1317
spec 6388 6199 6389
spec 6384 364 6390
refl 6378
law 6392
subst 6380 6372 6212 6391 6393
+ 1 6375
= 6376 6395
spec 53 5 1317
refl 6373
law 6398
subst 6396 6371 5 6397 6399
subst 6377 6378 6213 6394 6400
* 17 216
+ 6374 70
= 6402 6403
spec 6388 51 6389
spec 6404 6326 6405
subst 6370 6373 6213 6401 6406
refl 6367
law 6408
subst 6369 6361 6213 6407 6409
+ 1 6364
= 6365 6411
= 6363 1
* 1 6326
+ 52 6414
* 5 6330
+ 6371 6416
= 6417 1
+ 1 6414
+ 5 6416
= 6420 8
* 5 6381
+ 6219 59
= 6422 6423
spec 74 1 1317
spec 73 6199 6425
spec 6424 364 6426
refl 6419
law 6428
subst 6421 6414 6334 6427 6429
+ 1 6416
= 6417 6431
spec 53 1 1317
refl 6415
law 6434
subst 6432 52 1 6433 6435
subst 6418 6419 6335 6430 6436
* 5 216
+ 6371 59
= 6438 6439
spec 73 51 6425
spec 6440 6326 6441
subst 6413 6415 6335 6437 6442
refl 6362
law 6444
subst 6412 6360 6335 6443 6445
subst 6366 6367 6336 6410 6446
* 6329 1
+ 59 70
= 6448 6449
spec 80 1 1317
spec 79 5 6451
spec 6450 6327 6452
subst 6333 6362 6336 6447 6453
subst 6333 6336 6216 6359 6454
* 13 1046
* 6329 1928
= 6457 6448
= 1928 1
+ 6326 51
+ 6330 51
= 6461 1
+ 51 364
+ 6199 6463
+ 6218 216
+ 51 6381
= 6465 6466
+ 6259 8
+ 6259 1
+ 5 6469
= 6468 6470
all 6471
spec 34 6199 1317
spec 6472 51 6473
spec 6467 364 6474
+ 364 51
+ 6199 6476
+ 512 51
+ 6218 6478
= 6479 6381
+ 1 512
= 3802 6481
spec 15 364 1317
spec 6482 51 6483
refl 6477
law 6485
subst 6480 6476 6463 6484 6486
+ 6330 1
+ 6218 3802
= 6488 6489
+ 6259 5
+ 6491 1
= 6492 6468
all 6493
spec 23 6199 1317
spec 6494 364 6495
spec 6490 51 6496
subst 6462 6477 6464 6487 6497
subst 6462 6464 6327 6475 6498
s 6326
= 1 6461
+ 6326 0
s 6502
+ 6330 0
s 6504
= 6505 193
add0 6326
law 6507
refl 6503
law 6509
subst 6506 6502 6326 6508 6510
addS 6326 0
law 6512
subst 6462 6503 6500 6511 6513
refl 6460
law 6515
subst 6501 6460 6500 6514 6516
= 1928 193
= 1927 1
+ 51 127
* 6520 364
* 6463 512
= 6522 1
+ 364 6199
spec 6482 6199 6483
+ 723 6199
+ 2270 6218
+ 1 6218
= 6527 6528
spec 56 364 1317
refl 6526
law 6531
subst 6529 723 364 6530 6532
* 6463 1
* 364 1
+ 55 6535
= 6534 6536
+ 51 5
* 6538 1
+ 55 59
= 6539 6540
all 6541
spec 80 51 1317
spec 6542 127 6543
spec 6537 364 6544
subst 6523 6526 6524 6533 6545
subst 6523 6524 6326 6525 6546
* 1 512
= 1927 6548
= 563 1
+ 127 51
= 1421 5130
spec 15 127 1317
spec 6552 51 6553
= 1 6476
= 6476 1
+ 127 0
s 6557
+ 364 0
s 6559
= 6560 193
add0 127
law 6562
refl 6558
law 6564
subst 6561 6557 127 6563 6565
addS 127 0
law 6567
subst 6556 6558 561 6566 6568
refl 6551
law 6570
subst 6555 6551 561 6569 6571
subst 6550 6551 6520 6554 6572
refl 1045
law 6574
subst 6549 561 6520 6573 6575
subst 6519 6521 6326 6547 6576
refl 1046
law 6578
subst 6518 1045 6326 6577 6579
subst 6459 6500 6460 6517 6580
subst 6459 6460 6327 6499 6581
refl 6456
law 6583
subst 6458 1046 6327 6582 6584
= 6175 1933
spec 5699 1 5700
refl 6171
law 6588
subst 6586 8 13 6587 6589
subst 6325 6456 6328 6585 6590
subst 6325 6328 6216 6455 6591
refl 6172
law 6593
subst 6324 6171 6216 6592 6594
subst 6211 6217 6209 6323 6595
subst 6210 6172 6209 6596 6594
+ 6206 6335
+ 6222 127
+ 6221 6599
+ 17 6600
+ 6601 6338
= 6602 1
+ 6201 6205
+ 6200 6604
+ 1 6605
+ 5 6606
+ 6220 6600
+ 6219 6608
+ 5 6609
+ 17 6610
= 6611 1
+ 5 6605
+ 1 6613
+ 17 6609
+ 5 6615
= 6616 8
= 6615 1
+ 5 6604
+ 6200 6619
+ 17 6608
+ 6219 6621
= 6622 6240
+ 17 6247
+ 6220 25
= 6624 6625
+ 5 113
= 6275 6627
all 6628
spec 34 5 1317
spec 6629 6201 6630
spec 6626 6205 6631
refl 6620
law 6633
subst 6623 6619 6207 6632 6634
+ 17 6240
+ 6219 25
= 6636 6637
spec 6629 6200 6630
spec 6638 6604 6639
subst 6618 6620 6208 6635 6640
refl 6614
law 6642
subst 6617 6613 6208 6641 6643
spec 6629 1 6630
spec 32 6605 6645
subst 6612 6614 6209 6644 6646
+ 6205 6335
+ 5 6648
+ 6600 6338
+ 17 6650
= 6651 25
= 6650 1
+ 6201 6204
+ 6200 6654
+ 1 6655
+ 6202 6656
+ 6220 6599
+ 6219 6658
+ 5 6659
+ 6221 6660
= 6661 1
+ 6202 6655
+ 1 6663
+ 6221 6659
+ 5 6665
= 6666 8
= 6665 1
+ 6202 6654
+ 6200 6669
+ 6221 6658
+ 6219 6671
= 6672 6240
+ 6221 6247
+ 6221 1
+ 6220 6675
= 6674 6676
+ 6260 1
+ 5 6678
= 6263 6679
all 6680
spec 34 6202 1317
spec 6681 6201 6682
spec 6677 6204 6683
refl 6670
law 6685
subst 6673 6669 6604 6684 6686
+ 6221 6240
+ 6219 6675
= 6688 6689
spec 6681 6200 6682
spec 6690 6654 6691
subst 6668 6670 6605 6687 6692
refl 6664
law 6694
subst 6667 6663 6605 6693 6695
+ 6221 8
+ 5 6675
= 6697 6698
spec 6681 1 6682
spec 6699 6655 6700
subst 6662 6664 6606 6696 6701
+ 6204 6335
+ 6202 6703
+ 6599 6338
+ 6221 6705
= 6706 6675
= 6705 1
+ 6201 112
+ 6200 6709
+ 1 6710
+ 6203 6711
+ 6220 127
+ 6219 6713
+ 5 6714
+ 6222 6715
= 6716 1
+ 6203 6710
+ 1 6718
+ 6222 6714
+ 5 6720
= 6721 8
= 6720 1
+ 6203 6709
+ 6200 6724
+ 6222 6713
+ 6219 6726
= 6727 6240
+ 6222 6247
+ 6220 6256
= 6729 6730
* 112 519
+ 6732 8
+ 6732 1
+ 5 6734
= 6733 6735
all 6736
spec 34 6203 1317
spec 6737 6201 6738
spec 6731 112 6739
refl 6725
law 6741
subst 6728 6724 6654 6740 6742
+ 6222 6240
+ 6219 6256
= 6744 6745
spec 6737 6200 6738
spec 6746 6709 6747
subst 6723 6725 6655 6743 6748
refl 6719
law 6750
subst 6722 6718 6655 6749 6751
+ 6222 8
+ 5 6256
= 6753 6754
spec 6737 1 6738
spec 6755 6710 6756
subst 6717 6719 6656 6752 6757
+ 112 6335
+ 6203 6759
+ 127 6338
+ 6222 6761
= 6762 6256
= 6761 1
+ 112 6334
+ 1 6765
+ 127 6337
+ 5 6767
= 6768 8
= 6767 1
+ 112 6201
+ 6200 6771
+ 127 6220
+ 6219 6773
= 6774 6240
= 128 5126
spec 15 112 1317
spec 6776 6201 6777
refl 6772
law 6779
subst 6775 6771 6709 6778 6780
+ 127 6240
+ 6219 128
= 6782 6783
+ 364 8
+ 5 1421
= 6785 6786
all 6787
spec 34 112 1317
spec 6788 6200 6789
spec 6784 6201 6790
subst 6770 6772 6710 6781 6791
refl 6766
law 6793
subst 6769 6765 6710 6792 6794
+ 127 8
+ 5 128
= 6796 6797
spec 6788 1 6789
spec 6798 6334 6799
subst 6764 6766 6711 6795 6800
refl 6760
law 6802
subst 6763 6759 6711 6801 6803
+ 6599 1
+ 6222 128
= 6805 6806
+ 6732 5
+ 6808 1
= 6809 6733
all 6810
spec 23 6203 1317
spec 6811 112 6812
spec 6807 6335 6813
subst 6708 6760 6712 6804 6814
subst 6708 6712 6656 6758 6815
refl 6704
law 6817
subst 6707 6703 6656 6816 6818
+ 6600 1
+ 6221 6805
= 6820 6821
spec 6265 6204 6266
spec 6822 6335 6823
subst 6653 6704 6657 6819 6824
subst 6653 6657 6606 6702 6825
refl 6649
law 6827
subst 6652 6648 6606 6826 6828
+ 6601 1
+ 17 6820
= 6830 6831
spec 6277 6205 6278
spec 6832 6335 6833
subst 6603 6649 6607 6829 6834
subst 6603 6607 6209 6647 6835
+ 6206 4970
+ 6601 6189
= 6838 6830
= 6189 1
* 6327 1
* 6331 5
= 6842 1
* 6326 1
+ 55 6844
* 51 5
* 6330 5
+ 6846 6847
= 6848 1
+ 1 6844
+ 5 6847
= 6851 8
= 6847 1
* 6199 1
+ 6854 6535
* 6218 5
* 512 5
+ 6856 6857
= 6858 1
+ 6200 6535
+ 6219 6857
= 6861 6240
* 512 1
= 6863 6548
spec 66 364 1317
spec 6864 1 6865
refl 6860
law 6867
subst 6862 6535 6201 6866 6868
+ 1 6857
= 6858 6870
= 6856 1
* 127 6201
* 364 6220
= 6874 1
* 1 127
* 6876 364
* 6203 1
* 5 6535
= 6878 6879
spec 86 1 1317
spec 85 127 6881
spec 6880 364 6882
* 127 1
* 6884 364
* 364 5
* 6886 512
= 6887 6548
= 6535 6201
spec 66 127 1317
spec 6889 1 6890
refl 6885
law 6892
subst 6888 6884 6876 6891 6893
= 1 6887
* 6886 1
* 364 59
= 6896 6897
* 6857 1
* 512 59
= 6899 6900
all 6901
spec 86 127 1317
spec 6902 1 6903
spec 6898 364 6904
subst 6895 6885 6873 6905 6893
subst 6875 6885 6877 6894 6906
subst 6875 6877 6200 6883 6907
* 127 6535
* 364 6857
= 6910 6535
refl 6909
law 6912
subst 6911 6535 6201 6866 6913
* 6218 1
* 364 6863
= 6915 6916
spec 6902 364 6903
spec 6917 1 6918
subst 6872 6909 6873 6914 6919
subst 6872 6873 6200 6908 6920
refl 6855
law 6922
subst 6871 6854 6200 6921 6923
subst 6859 6860 6334 6869 6924
* 6330 1
+ 6915 6863
= 6926 6927
* 6491 1
* 6259 1
+ 6930 59
= 6929 6931
all 6932
spec 80 6199 1317
spec 6933 364 6934
spec 6928 1 6935
subst 6853 6855 6334 6925 6936
refl 6850
law 6938
subst 6852 6844 6334 6937 6939
+ 1 6847
= 6848 6941
spec 56 1 1317
refl 6845
law 6944
subst 6942 55 1 6943 6945
subst 6849 6850 6335 6940 6946
* 6331 1
+ 55 6926
= 6948 6949
spec 6542 6326 6543
spec 6950 1 6951
subst 6843 6845 6335 6947 6952
= 6189 64
subst 6954 1046 6327 6582 6192
subst 6840 6841 6335 6953 6955
refl 6837
law 6957
subst 6839 4970 6335 6956 6958
+ 1 6189
= 6197 6960
= 6185 1
= 6185 5126
= 6184 1
= 6184 70
refl 6178
law 6966
subst 6965 1046 6327 6582 6967
subst 6964 6361 6213 6407 6968
refl 6179
law 6970
subst 6963 6178 6213 6969 6971
subst 6962 6243 6206 6281 6972
+ 6179 4970
refl 6974
law 6975
subst 6961 6179 6206 6973 6976
subst 6198 6837 6598 6959 6977
subst 6198 6598 6209 6836 6978
subst 6198 6209 6172 6597 6979
subst 6187 4970 17 6196 6980
subst 6177 6179 512 6183 6981
mp 6173 6174 6982
intro 6983
mp 6170 1317 6984
intro 6985
gen 6986
mp 6164 1317 6987
intro 6988
dne 6989
mp 6161 1317 6990
intro 6991
gen 6992
mp 465 6156 6993
intro 6994
dne 6995
mp 479 6150 6996
intro 6997
intro 6998
intro 6999
gen 7000
gen 7001
gen 7002
gen 7003
gen 7004
mp 489 6143 7005
intro 7006
* 127 112
+ 7008 17
* 666 7009
+ 112 7010
= 7011 1
* 5 112
* 1 7013
* 17 112
* 1 7015
* 112 112
* 17 7017
* 1 7018
+ 17 7015
+ 5 7020
+ 7019 7021
+ 7016 7022
+ 7014 7023
+ 64 7024
* 5 7009
+ 7026 112
* 7027 561
+ 7028 17
= 1 7029
= 7029 1
+ 7019 7020
+ 7016 7032
+ 7014 7033
+ 64 7034
+ 7035 5
* 5 17
* 17 127
* 5 7038
* 112 127
* 5 7040
* 127 127
* 112 7042
* 5 7043
+ 112 7040
+ 7044 7045
+ 7041 7046
+ 7039 7047
+ 7037 7048
+ 7049 17
= 7050 1
+ 7034 5
+ 64 7052
+ 7048 17
+ 7037 7054
+ 7037 1
= 7055 7056
= 7054 1
+ 7033 5
+ 7014 7059
+ 7047 17
+ 7039 7061
+ 7039 1
= 7062 7063
= 7061 1
+ 7032 5
+ 7016 7066
+ 7046 17
+ 7041 7068
+ 7041 1
= 7069 7070
= 7068 1
+ 7020 5
+ 7019 7073
+ 7045 17
+ 7044 7075
+ 7044 1
= 7076 7077
= 7075 1
+ 5 7015
+ 17 7080
+ 112 25
+ 17 113
= 7082 7083
all 6798
spec 34 17 1317
spec 7085 5 7086
spec 7084 7015 7087
+ 7015 5
+ 17 7089
+ 7040 17
+ 112 7091
= 7092 113
+ 7040 1
+ 1 7040
= 7094 7095
spec 15 7015 1317
spec 7096 5 7097
refl 7090
law 7099
subst 7093 7089 7080 7098 7100
+ 7045 1
+ 112 7094
= 7102 7103
+ 3880 1
= 7105 6796
all 7106
spec 23 17 1317
spec 7107 7015 7108
spec 7104 5 7109
subst 7079 7090 7081 7101 7110
subst 7079 7081 7021 7088 7111
refl 7074
law 7113
subst 7078 7073 7021 7112 7114
+ 7046 1
+ 7044 7102
= 7116 7117
* 364 364
* 127 7119
* 17 7120
+ 7121 5
+ 7122 1
+ 7121 8
= 7123 7124
all 7125
spec 23 7019 1317
spec 7126 7020 7127
spec 7118 5 7128
subst 7072 7074 7022 7115 7129
refl 7067
law 7131
subst 7071 7066 7022 7130 7132
+ 7047 1
+ 7041 7116
= 7134 7135
* 17 6199
+ 7137 5
+ 7138 1
+ 7137 8
= 7139 7140
all 7141
spec 23 7016 1317
spec 7142 7032 7143
spec 7136 5 7144
subst 7065 7067 7023 7133 7145
refl 7060
law 7147
subst 7064 7059 7023 7146 7148
+ 7048 1
+ 7039 7134
= 7150 7151
* 112 364
* 17 7153
+ 7154 5
+ 7155 1
+ 7154 8
= 7156 7157
all 7158
spec 23 7014 1317
spec 7159 7033 7160
spec 7152 5 7161
subst 7058 7060 7024 7149 7162
refl 7053
law 7164
subst 7057 7052 7024 7163 7165
+ 7049 1
+ 7037 7150
= 7167 7168
+ 7089 1
+ 7015 8
= 7170 7171
all 7172
spec 23 64 1317
spec 7173 7034 7174
spec 7169 5 7175
subst 7051 7053 7025 7166 7176
= 7029 42
= 7028 1
+ 7016 17
+ 64 7180
+ 51 112
* 7181 7182
+ 7041 112
+ 7037 7184
* 7185 6520
= 7186 1
+ 64 7014
+ 7188 7033
+ 7037 7039
+ 7190 1
+ 7037 7063
= 7191 7192
spec 7173 7014 7174
spec 7193 7033 7194
* 64 7182
* 7180 7182
+ 7196 7197
* 7037 6520
* 7184 6520
+ 7199 7200
= 7201 1
+ 7188 7197
+ 7190 7200
= 7204 7191
= 7200 1
+ 7016 7019
+ 7207 7020
+ 7041 7044
+ 7209 1
+ 7041 7077
= 7210 7211
spec 7142 7019 7143
spec 7212 7020 7213
* 7016 7182
* 17 7182
+ 7215 7216
* 7041 6520
* 112 6520
+ 7218 7219
= 7220 1
+ 7207 7216
+ 7209 7219
= 7223 7210
= 7219 1
+ 6374 7015
* 112 51
+ 7227 7040
= 7228 7095
spec 53 17 1317
refl 7226
law 7231
subst 7229 6374 17 7230 7232
* 112 216
+ 7227 238
= 7234 7235
* 127 8
* 127 5
+ 7238 6884
= 7237 7239
all 7240
spec 74 17 1317
spec 7241 51 7242
spec 7236 112 7243
subst 7225 7226 7020 7233 7244
refl 7222
law 7246
subst 7224 7216 7020 7245 7247
+ 1 7219
= 7220 7249
= 7218 1
* 7016 51
* 7016 112
+ 7252 7253
* 7041 51
* 7041 127
+ 7255 7256
= 7257 1
+ 7016 7253
+ 7041 7256
= 7260 7070
= 7256 1
* 7015 112
* 1 7263
* 7040 127
* 5 7265
= 7266 59
* 7040 1
* 112 6884
= 7268 7269
* 7238 1
* 127 59
= 7271 7272
all 7273
spec 86 17 1317
spec 7274 112 7275
spec 7270 112 7276
refl 7264
law 7278
subst 7267 7263 7018 7277 7279
* 7041 1
* 5 7268
= 7281 7282
spec 85 7015 6881
spec 7283 112 7284
subst 7262 7264 7019 7280 7285
refl 7259
law 7287
subst 7261 7253 7019 7286 7288
+ 1 7256
= 7257 7290
spec 53 7016 1317
refl 7254
law 7293
subst 7291 7252 7016 7292 7294
subst 7258 7259 7207 7289 7295
* 7041 216
+ 7255 7281
= 7297 7298
* 7137 8
* 7137 5
* 7137 1
+ 7301 7302
= 7300 7303
all 7304
spec 74 7016 1317
spec 7305 51 7306
spec 7299 112 7307
subst 7251 7254 7207 7296 7308
refl 7217
law 7310
subst 7250 7215 7207 7309 7311
subst 7221 7222 7208 7248 7312
* 7184 1
+ 7281 238
= 7314 7315
* 7138 1
+ 7302 59
= 7317 7318
all 7319
spec 80 7016 1317
spec 7320 17 7321
spec 7316 7182 7322
subst 7206 7217 7208 7313 7323
subst 7206 7208 7033 7214 7324
refl 7203
law 7326
subst 7205 7197 7033 7325 7327
+ 1 7200
= 7201 7329
= 7199 1
* 64 51
* 64 112
+ 7332 7333
* 7037 51
* 7037 127
+ 7335 7336
= 7337 1
+ 64 7333
+ 7037 7336
= 7340 7056
* 7037 1
* 5 70
= 7342 7343
spec 85 5 6881
spec 7344 112 7345
refl 7339
law 7347
subst 7341 7333 7014 7346 7348
+ 1 7336
= 7337 7350
spec 53 64 1317
refl 7334
law 7353
subst 7351 7332 64 7352 7354
subst 7338 7339 7188 7349 7355
* 7037 216
+ 7335 7342
= 7357 7358
* 7015 8
* 7015 5
* 7015 1
+ 7361 7362
= 7360 7363
all 7364
spec 74 64 1317
spec 7365 51 7366
spec 7359 112 7367
subst 7331 7334 7188 7356 7368
refl 7198
law 7370
subst 7330 7196 7188 7369 7371
subst 7202 7203 7189 7328 7372
* 7185 1
+ 7342 7314
= 7374 7375
* 7089 1
+ 7362 59
= 7377 7378
all 7379
spec 80 64 1317
spec 7380 7180 7381
spec 7376 7182 7382
subst 7187 7198 7189 7373 7383
subst 7187 7189 7035 7195 7384
* 7181 283
* 7185 561
= 7387 7374
= 561 1
+ 112 51
spec 6776 51 6777
= 1 6551
= 6551 1
+ 112 0
s 7394
= 6558 193
add0 112
law 7397
refl 7395
law 7399
subst 7396 7394 112 7398 7400
addS 112 0
law 7402
subst 7393 7395 283 7401 7403
refl 7390
law 7405
subst 7392 7390 283 7404 7406
subst 7389 7390 7182 7391 7407
refl 7386
law 7409
subst 7388 283 7182 7408 7410
* 1 561
= 7028 7412
= 7027 1
+ 64 7016
+ 7415 17
+ 7037 7041
+ 7417 1
+ 7037 7070
= 7418 7419
spec 7173 7016 7174
spec 7420 17 7421
= 7027 4097
= 7026 1
* 1 7080
* 5 25
+ 7037 59
= 7426 7427
spec 73 5 6425
spec 7428 7015 7429
= 7026 59
= 7009 1
= 7009 42
= 6884 6876
spec 66 112 1317
spec 7434 17 7435
refl 445
law 7437
subst 7433 348 7015 7436 7438
subst 7432 7089 7080 7098 7439
refl 448
law 7441
subst 7431 445 7080 7440 7442
subst 7424 7425 7415 7430 7443
refl 449
law 7445
subst 7423 448 7415 7444 7446
subst 7414 7416 7181 7422 7447
refl 450
law 7449
subst 7413 449 7181 7448 7450
subst 7179 7386 7183 7411 7451
subst 7179 7183 7035 7385 7452
refl 451
law 7454
subst 7178 450 7035 7453 7455
subst 7031 7036 7025 7177 7456
subst 7030 451 7025 7457 7455
+ 7019 7080
+ 7016 7459
+ 7014 7460
+ 64 7461
+ 17 7462
+ 17 7040
+ 7044 7464
+ 7041 7465
+ 7039 7466
+ 7037 7467
+ 112 7468
= 7469 1
+ 17 7461
+ 64 7471
+ 112 7467
+ 7037 7473
= 7474 7056
= 7473 1
+ 17 7460
+ 7014 7477
+ 112 7466
+ 7039 7479
= 7480 7063
= 7479 1
+ 17 7459
+ 7016 7483
+ 112 7465
+ 7041 7485
= 7486 7070
= 7485 1
+ 7019 7081
+ 112 7464
+ 7044 7490
= 7491 7077
refl 7489
law 7493
subst 7492 7081 7021 7088 7494
+ 112 7077
+ 7044 113
= 7496 7497
spec 7085 7019 7086
spec 7498 7080 7499
subst 7488 7489 7022 7495 7500
refl 7484
law 7502
subst 7487 7483 7022 7501 7503
+ 112 7070
+ 7041 113
= 7505 7506
spec 7085 7016 7086
spec 7507 7459 7508
subst 7482 7484 7023 7504 7509
refl 7478
law 7511
subst 7481 7477 7023 7510 7512
+ 112 7063
+ 7039 113
= 7514 7515
spec 7085 7014 7086
spec 7516 7460 7517
subst 7476 7478 7024 7513 7518
refl 7472
law 7520
subst 7475 7471 7024 7519 7521
+ 112 7056
+ 7037 113
= 7523 7524
spec 7085 64 7086
spec 7525 7461 7526
subst 7470 7472 7025 7522 7527
= 7011 113
= 7010 1
* 1 112
+ 1 7531
+ 51 7532
* 7533 7080
* 5 127
+ 5 7535
+ 51 7536
* 7537 7464
= 7538 1
+ 7014 7207
+ 64 7540
+ 7080 7541
+ 7039 7209
+ 7037 7543
+ 7464 7544
= 7545 1
+ 7019 7015
+ 7016 7547
+ 7014 7548
+ 64 7549
+ 5 7550
+ 7044 7040
+ 7041 7552
+ 7039 7553
+ 7037 7554
+ 17 7555
= 7556 1
+ 5 7549
+ 64 7558
+ 17 7554
+ 7037 7560
= 7561 7056
= 7560 1
+ 5 7548
+ 7014 7564
+ 17 7553
+ 7039 7566
= 7567 7063
= 7566 1
+ 5 7547
+ 7016 7570
+ 17 7552
+ 7041 7572
= 7573 7070
+ 17 7077
+ 7044 25
= 7575 7576
spec 6629 7019 6630
spec 7577 7015 7578
refl 7571
law 7580
subst 7574 7570 7459 7579 7581
+ 17 7070
+ 7041 25
= 7583 7584
spec 6629 7016 6630
spec 7585 7547 7586
subst 7569 7571 7460 7582 7587
refl 7565
law 7589
subst 7568 7564 7460 7588 7590
+ 17 7063
+ 7039 25
= 7592 7593
spec 6629 7014 6630
spec 7594 7548 7595
subst 7563 7565 7461 7591 7596
refl 7559
law 7598
subst 7562 7558 7461 7597 7599
+ 17 7056
+ 7037 25
= 7601 7602
spec 6629 64 6630
spec 7603 7549 7604
subst 7557 7559 7462 7600 7605
+ 7015 7541
+ 5 7607
+ 7040 7544
+ 17 7609
= 7610 25
= 7609 1
+ 7015 7540
+ 64 7613
+ 7040 7543
+ 7037 7615
= 7616 7056
= 7615 1
+ 7015 7207
+ 7014 7619
+ 7040 7209
+ 7039 7621
= 7622 7063
= 7621 1
+ 7015 7019
+ 7016 7625
+ 7040 7044
+ 7041 7627
= 7628 7070
spec 7096 7019 7097
refl 7626
law 7631
subst 7629 7625 7547 7630 7632
+ 7040 7070
+ 7041 7094
= 7634 7635
+ 6199 8
+ 6199 1
+ 5 7638
= 7637 7639
all 7640
spec 34 7015 1317
spec 7641 7016 7642
spec 7636 7019 7643
subst 7624 7626 7548 7633 7644
refl 7620
law 7646
subst 7623 7619 7548 7645 7647
+ 7040 7063
+ 7039 7094
= 7649 7650
spec 7641 7014 7642
spec 7651 7207 7652
subst 7618 7620 7549 7648 7653
refl 7614
law 7655
subst 7617 7613 7549 7654 7656
+ 7040 7056
+ 7037 7094
= 7658 7659
spec 7641 64 7642
spec 7660 7540 7661
subst 7612 7614 7550 7657 7662
refl 7608
law 7664
subst 7611 7607 7550 7663 7665
+ 7464 1
+ 17 7094
= 7667 7668
spec 6277 7015 6278
spec 7669 7541 7670
subst 7546 7608 7551 7666 7671
subst 7546 7551 7462 7606 7672
* 51 7080
* 7532 7080
+ 7674 7675
* 51 7464
* 7536 7464
+ 7677 7678
= 7679 1
+ 7080 7675
+ 7464 7678
= 7682 7667
= 7678 1
+ 7014 7019
+ 7415 7685
+ 7039 7044
+ 7417 7687
= 7688 1
+ 7016 7685
+ 64 7690
+ 7041 7687
+ 7037 7692
= 7693 7056
+ 7041 7063
+ 7039 7070
= 7695 7696
+ 7137 1
+ 5 7698
= 7140 7699
all 7700
spec 34 7016 1317
spec 7701 7014 7702
spec 7697 7019 7703
refl 7691
law 7705
subst 7694 7690 7540 7704 7706
spec 7420 7685 7421
subst 7689 7691 7541 7707 7708
* 7531 7080
+ 7425 7710
* 5 7464
* 7535 7464
+ 7712 7713
= 7714 1
+ 7415 7710
+ 7417 7713
= 7717 7418
= 7713 1
* 7531 5
* 7531 7015
+ 7720 7721
* 7535 17
* 7535 7040
+ 7723 7724
= 7725 1
+ 7014 7721
+ 7039 7724
= 7728 7063
= 7724 1
* 112 7015
* 1 7731
* 127 7040
* 5 7733
= 7734 59
= 7733 1
* 348 112
* 7008 127
= 7738 6876
refl 7737
law 7740
subst 7739 348 7015 7436 7741
= 1 7738
* 7008 1
* 127 238
= 7744 7745
all 6898
spec 86 112 1317
spec 7747 17 7748
spec 7746 112 7749
subst 7743 7737 7731 7750 7741
subst 7736 7737 7263 7742 7751
subst 7736 7263 7018 7277 7752
refl 7732
law 7754
subst 7735 7731 7018 7753 7755
* 7535 1
* 5 6884
= 7757 7758
spec 85 112 6881
spec 7759 7015 7760
subst 7730 7732 7019 7756 7761
refl 7727
law 7763
subst 7729 7721 7019 7762 7764
+ 1 7724
= 7725 7766
= 7723 1
* 1 148
* 5 146
= 7770 59
spec 7434 5 7435
refl 7769
law 7773
subst 7771 148 7013 7772 7774
spec 7759 5 7760
subst 7768 7769 7014 7775 7776
refl 7722
law 7778
subst 7767 7720 7014 7777 7779
subst 7726 7727 7685 7765 7780
* 7535 25
+ 7723 7757
= 7782 7783
* 17 364
* 7785 8
* 7785 5
* 7785 1
+ 7787 7788
= 7786 7789
all 7790
spec 74 7531 1317
spec 7791 5 7792
spec 7784 7015 7793
subst 7719 7722 7685 7781 7794
refl 7716
law 7796
subst 7718 7710 7685 7795 7797
+ 1 7713
= 7714 7799
refl 7711
law 7801
subst 7800 7425 7415 7430 7802
subst 7715 7716 7686 7798 7803
* 7536 1
+ 59 7757
= 7805 7806
spec 79 7531 6451
spec 7807 7080 7808
subst 7684 7711 7686 7804 7809
subst 7684 7686 7541 7709 7810
refl 7681
law 7812
subst 7683 7675 7541 7811 7813
+ 1 7678
= 7679 7815
= 7677 1
* 51 7015
+ 6846 7818
* 51 7040
+ 5901 7820
= 7821 1
+ 5 7818
+ 17 7820
= 7824 25
spec 56 7015 1317
refl 7823
law 7827
subst 7825 7818 7015 7826 7828
+ 1 7820
= 7821 7830
spec 56 5 1317
refl 7819
law 7833
subst 7831 6846 5 7832 7834
subst 7822 7823 7080 7829 7835
* 51 25
+ 5901 55
= 7837 7838
* 51 8
+ 6846 55
= 7840 7841
all 7842
spec 74 51 1317
spec 7843 5 7844
spec 7839 7015 7845
subst 7817 7819 7080 7836 7846
refl 7676
law 7848
subst 7816 7674 7080 7847 7849
subst 7680 7681 7542 7814 7850
* 7537 1
+ 55 7805
= 7852 7853
spec 6542 7532 6543
spec 7854 7080 7855
subst 7539 7676 7542 7851 7856
subst 7539 7542 7462 7673 7857
* 7533 445
* 7537 7009
= 7860 7852
refl 7859
law 7862
subst 7861 445 7080 7440 7863
* 1 7009
= 7010 7865
= 666 1
+ 7532 51
+ 7536 51
= 7869 1
+ 51 7531
+ 1 7871
+ 5 216
+ 51 8
= 7873 7874
spec 34 1 1317
spec 33 51 7876
spec 7875 7531 7877
+ 7531 51
+ 1 7879
+ 7535 51
+ 5 7881
= 7882 8
+ 7535 1
+ 1 7535
= 7884 7885
spec 15 7531 1317
spec 7886 51 7887
refl 7880
law 7889
subst 7883 7879 7871 7888 7890
+ 7536 1
+ 5 7884
= 7892 7893
spec 22 7531 6320
spec 7894 51 7895
subst 7870 7880 7872 7891 7896
subst 7870 7872 7533 7878 7897
s 7532
= 1 7869
+ 7532 0
s 7901
+ 7536 0
s 7903
= 7904 193
add0 7532
law 7906
refl 7902
law 7908
subst 7905 7901 7532 7907 7909
addS 7532 0
law 7911
subst 7870 7902 7899 7910 7912
refl 7868
law 7914
subst 7900 7868 7899 7913 7915
= 666 193
= 568 1
* 7182 1
* 6520 5
= 7920 1
+ 55 238
+ 6846 7238
= 7923 1
+ 1 238
+ 5 7238
= 7926 8
spec 7434 1 7435
refl 7925
law 7929
subst 7927 238 7531 7928 7930
+ 1 7238
= 7923 7932
refl 7922
law 7934
subst 7933 55 1 6943 7935
subst 7924 7925 7532 7931 7936
* 6520 1
+ 55 6884
= 7938 7939
spec 6542 112 6543
spec 7940 1 7941
subst 7921 7922 7532 7937 7942
= 568 64
refl 288
law 7945
subst 7944 283 7182 7408 7946
subst 7918 7919 7532 7943 7947
refl 444
law 7949
subst 7917 288 7532 7948 7950
subst 7867 7899 7868 7916 7951
subst 7867 7868 7533 7898 7952
refl 446
law 7954
subst 7866 444 7533 7953 7955
subst 7530 7859 7534 7864 7956
subst 7530 7534 7462 7858 7957
refl 447
law 7959
subst 7529 446 7462 7958 7960
subst 7012 7463 7025 7528 7961
subst 7012 7025 451 7458 7962
gen 7963
gen 7964
gen 7965
gen 7966
mp 456 7007 7967
intro 7968
imp 423 5726
all 7970
imp 7971 89
all 7972
imp 7973 89
imp 204 7974
all 7975
spec 7975 1 1317
spec 92 1 1317
mp 92 7977 7978
intro 7979
imp 287 5726
all 7981
imp 7982 89
all 7983
imp 7984 89
imp 379 7985
imp 7975 7986
all 7987
= 7 0
imp 7989 89
all 7990
imp 7991 89
imp 7992 434
all 7993
imp 7994 89
all 7995
imp 7996 89
imp 97 7997
ind 7975
* 6 112
s 8000
* 8001 1
* 303 0
s 8003
= 8002 8004
imp 8005 89
all 8006
imp 8007 89
imp 7992 8008
all 8009
spec 7995 0 1317
spec 181 1 1317
imp 97 186
imp 4314 8013
= 665 17
imp 8015 89
all 8016
imp 8017 89
imp 108 4354
imp 8018 8019
all 8020
spec 125 193 1317
spec 8021 0 8022
spec 8014 1 8023
mp 7992 8024 1317
mp 97 8025 2079
mp 180 8012 8026
intro 8027
dne 8028
intro 8029
gen 8030
mp 8010 8011 8031
intro 8032
intro 8033
mp 7998 7999 8034
spec 4929 5 4930
mp 102 8036 4932
mp 379 8037 1317
mp 204 1317 8038
= 7 561
imp 8040 89
all 8041
imp 8042 89
* 1928 17
s 8044
= 5736 8045
imp 8046 89
all 8047
imp 8048 89
imp 8043 8049
all 8050
imp 8051 89
all 8052
imp 8053 89
* 384 5
= 8055 5944
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
= 113 112
imp 8062 89
all 8063
imp 8064 89
* 514 5
= 8066 5955
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 2205 8073
imp 5882 8074
imp 4434 8075
imp 1576 8076
imp 3975 4481
imp 229 8078
all 8079
* 685 5
s 5987
= 8081 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 379 8089
imp 4567 8090
imp 8080 8091
imp 4477 8092
all 8093
= 216 519
imp 8095 89
all 8096
imp 8097 89
= 59 690
imp 8099 89
all 8100
imp 8101 89
imp 363 8102
imp 229 8103
all 8104
* 1896 5
* 803 1
s 8107
= 8106 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 379 8115
imp 375 8116
imp 8105 8117
imp 8098 8118
all 8119
all 8120
spec 400 112 1317
spec 8121 17 8122
spec 8094 17 8123
spec 8077 5 8124
mp 359 8125 1317
mp 371 8126 1317
spec 92 17 1317
mp 8065 8127 8128
mp 2167 8129 1317
= 7 563
imp 8131 89
all 8132
imp 8133 89
* 1092 17
s 8135
= 6111 8136
imp 8137 89
all 8138
imp 8139 89
imp 8134 8140
all 8141
imp 8142 89
all 8143
imp 8144 89
= 7 1075
imp 8146 89
all 8147
imp 8148 89
* 4706 1
* 1542 17
s 8151
= 8150 8152
imp 8153 89
all 8154
imp 8155 89
imp 8149 8156
all 8157
imp 8158 89
all 8159
imp 8160 89
* 127 8136
+ 8162 17
* 1092 8163
s 8164
= 6111 8165
imp 8166 89
all 8167
imp 8168 89
imp 8134 8169
all 8170
* 17 5944
+ 8172 1
spec 8159 8173 1317
* 1896 1
= 8175 5
imp 8176 89
all 8177
imp 8178 89
s 6189
* 5785 8180
* 112 8180
+ 8182 5
* 1928 8183
s 8184
= 1 8165
* 1092 1
s 8187
* 127 8188
+ 8189 1
* 1092 8190
s 8191
* 6083 8188
= 8192 8193
* 1542 1
s 8195
* 5 8196
+ 8197 1
* 1542 8198
s 8199
* 1542 5
s 8201
* 8202 8196
= 8200 8203
all 8204
spec 411 1928 1317
spec 8205 112 8206
spec 8194 5 8207
refl 8185
law 8209
subst 8186 8185 8181 8208 8210
imp 1962 89
* 6083 8136
= 6111 8213
imp 8214 89
all 8215
imp 8216 89
* 1542 364
s 8218
= 8175 8219
imp 8220 89
all 8221
imp 8222 89
* 8219 5
= 8175 8224
imp 8225 89
all 8226
imp 8227 89
imp 8223 8228
= 6035 17
imp 8230 89
all 8231
imp 8232 89
= 6035 69
imp 8234 89
all 8235
imp 8236 89
imp 8233 8237
all 8238
* 193 512
s 8240
spec 249 8241 1317
spec 8239 5785 8242
spec 8229 8180 8243
= 8150 8219
imp 8245 89
all 8246
imp 8247 89
imp 6110 8248
spec 8249 1 1317
spec 209 127 1336
spec 252 1 1317
spec 251 127 8252
mp 8134 8253 1317
mp 1563 8251 8254
mp 8212 8255 1317
mp 1580 8250 8256
mp 6115 8244 8257
mp 8217 1317 8258
intro 8259
* 1542 112
s 8261
* 8219 8262
= 8150 8263
imp 8264 89
all 8265
imp 8266 89
subst 1334 1 127 1317 1468
* 1075 690
s 8269
* 8270 1
= 8271 5
imp 8272 89
all 8273
imp 8274 89
* 8180 5785
= 1 8213
* 6083 1
* 1 6083
= 8278 8279
spec 66 5785 1317
spec 8280 8180 8281
refl 8181
law 8283
subst 8277 8181 8276 8282 8284
* 563 519
s 8286
* 8287 1
= 8288 8136
imp 8289 89
all 8290
imp 8291 89
= 8271 8262
imp 8293 89
all 8294
imp 8295 89
* 8262 5
= 8271 8297
imp 8298 89
all 8299
imp 8300 89
imp 8296 8301
* 1525 757
s 8303
* 8304 1
= 8305 17
imp 8306 89
all 8307
imp 8308 89
= 8305 69
imp 8310 89
all 8311
imp 8312 89
imp 8309 8313
all 8314
* 561 512
s 8316
spec 249 8317 1317
spec 8315 8180 8318
spec 8302 5785 8319
* 8317 17
= 8321 8180
spec 8290 17 1317
mp 8322 8323 1317
intro 8324
mp 8292 8320 8325
subst 8275 8276 8181 8285 8326
subst 8267 127 1 8268 8327
mp 8217 1317 8328
intro 8329
mp 8212 8260 8330
intro 8331
dne 8332
subst 8179 8181 8185 8211 8333
intro 8334
gen 8335
mp 8171 8174 8336
intro 8337
mp 8161 1317 8338
intro 8339
gen 8340
mp 8058 1317 8341
intro 8342
dne 8343
mp 8145 1317 8344
intro 8345
gen 8346
mp 8061 8130 8347
intro 8348
dne 8349
mp 8054 1317 8350
intro 8351
gen 8352
mp 7973 8039 8353
intro 8354
dne 8355
intro 8356
intro 8357
gen 8358
mp 7988 8035 8359
mp 7976 7980 8360
intro 8361
intro 8362
gen 8363
gen 8364
mp 443 7969 8365
intro 8366
s 148
* 17 8368
+ 8369 5
* 112 8370
s 8371
= 8372 1
* 17 17
* 5 8374
* 1 8375
* 1 17
+ 8377 7037
+ 8376 8378
+ 51 8379
s 348
* 8381 8368
= 1 8382
= 8382 1
+ 51 7037
+ 51 8377
* 8385 8386
+ 51 7015
+ 51 7013
* 8388 8389
= 8390 1
+ 8376 7037
+ 8386 8392
* 5 7018
+ 8394 7015
+ 8389 8395
= 8396 1
+ 8377 8392
+ 51 8398
+ 7013 8395
+ 51 8400
= 8401 216
+ 8394 1
+ 7013 8403
+ 7013 1
+ 8394 8405
= 8404 8406
+ 7038 8
+ 7038 1
+ 5 8409
= 8408 8410
all 8411
spec 34 8377 1317
spec 8412 8376 8413
spec 8407 7037 8414
refl 8399
law 8416
subst 8402 8398 8379 8415 8417
+ 8389 1
+ 51 8405
= 8419 8420
+ 6538 1
= 8422 7874
all 8423
spec 23 51 1317
spec 8424 8377 8425
spec 8421 8392 8426
subst 8397 8399 8380 8418 8427
* 51 8386
* 7037 8386
+ 8429 8430
* 51 8389
* 7015 8389
+ 8432 8433
= 8434 1
+ 8386 8430
+ 8389 8433
= 8437 8419
= 8433 1
+ 7037 8376
+ 7015 1
+ 1 7015
= 8441 8442
spec 15 7037 1317
spec 8443 8376 8444
* 7037 8377
+ 7335 8446
* 7015 51
* 7015 7013
+ 8448 8449
= 8450 1
+ 7037 8446
+ 7015 8449
= 8453 8441
= 8449 1
* 1 8374
* 5 8456
* 5 7017
* 17 8458
= 8459 1
* 64 8374
spec 7344 8374 7345
* 59 8374
* 69 7017
* 1 7017
= 8464 8465
= 70 8377
spec 66 5 1317
spec 8467 1 8468
refl 8463
law 8470
subst 8466 59 64 8469 8471
= 1 8464
* 148 1
* 112 59
= 8474 8475
all 8476
spec 86 5 1317
spec 8477 1 8478
spec 84 8374 8479
subst 8473 8463 8457 8480 8471
subst 8460 8463 8461 8472 8481
subst 8460 8461 8376 8462 8482
* 17 8377
* 5 8484
* 112 7013
* 17 8486
= 8487 70
= 8486 1
* 8377 17
* 7013 1
* 5 238
= 8491 8492
spec 85 17 6881
spec 8493 17 8494
* 70 17
* 148 112
= 8497 7531
= 238 7531
spec 66 17 1317
spec 8499 1 8500
refl 8496
law 8502
subst 8498 70 8377 8501 8503
= 1 8497
spec 7274 1 7275
spec 8476 17 8506
subst 8505 8496 8484 8507 8503
subst 8489 8496 8490 8504 8508
subst 8489 8490 8456 8495 8509
refl 8485
law 8511
subst 8488 8484 8456 8510 8512
* 17 238
= 7362 8514
spec 8477 17 8478
spec 8515 8377 8516
subst 8455 8485 8457 8513 8517
subst 8455 8457 8376 8483 8518
refl 8452
law 8520
subst 8454 8446 8376 8519 8521
+ 1 8449
= 8450 8523
spec 53 7037 1317
refl 8447
law 8526
subst 8524 7335 7037 8525 8527
subst 8451 8452 8440 8522 8528
* 7015 216
+ 8448 7362
= 8530 8531
* 7040 8
* 7040 5
+ 8534 7268
= 8533 8535
all 8536
spec 74 7037 1317
spec 8537 51 8538
spec 8532 8377 8539
subst 8439 8447 8440 8529 8540
subst 8439 8440 8392 8445 8541
refl 8436
law 8543
subst 8438 8430 8392 8542 8544
+ 1 8433
= 8434 8546
= 8432 1
* 51 51
* 51 8377
+ 8549 8550
* 51 7013
+ 8549 8552
= 8553 1
+ 51 8550
+ 51 8552
= 8556 216
spec 56 8377 1317
refl 8555
law 8559
subst 8557 8550 8377 8558 8560
+ 1 8552
= 8553 8562
spec 56 51 1317
refl 8551
law 8565
subst 8563 8549 51 8564 8566
subst 8554 8555 8386 8561 8567
* 51 216
+ 8549 55
= 8569 8570
spec 7843 51 7844
spec 8571 8377 8572
subst 8548 8551 8386 8568 8573
refl 8431
law 8575
subst 8547 8429 8386 8574 8576
subst 8435 8436 8393 8545 8577
* 8388 1
+ 55 7362
= 8579 8580
spec 6542 7037 6543
spec 8581 8386 8582
subst 8391 8431 8393 8578 8583
subst 8391 8393 8380 8428 8584
* 8385 402
* 8388 8368
= 8587 8579
= 8368 1
+ 8377 51
+ 1 7013
= 8405 8591
spec 15 8377 1317
spec 8592 51 8593
s 8377
+ 7013 51
= 1 8596
= 8596 1
+ 8377 0
s 8599
+ 7013 0
s 8601
= 8602 193
add0 8377
law 8604
refl 8600
law 8606
subst 8603 8599 8377 8605 8607
addS 8377 0
law 8609
subst 8598 8600 8595 8608 8610
refl 8590
law 8612
subst 8597 8590 8595 8611 8613
= 8368 193
refl 402
law 8616
subst 8615 70 8377 8501 8617
subst 8589 8595 8590 8614 8618
subst 8589 8590 8386 8594 8619
refl 8586
law 8621
subst 8588 402 8386 8620 8622
* 1 8368
= 8382 8624
= 8381 1
+ 7037 51
spec 8443 51 8444
s 7037
+ 7015 51
= 1 8630
= 8630 1
+ 7037 0
s 8633
+ 7015 0
s 8635
= 8636 193
add0 7037
law 8638
refl 8634
law 8640
subst 8637 8633 7037 8639 8641
addS 7037 0
law 8643
subst 8632 8634 8629 8642 8644
refl 8627
law 8646
subst 8631 8627 8629 8645 8647
= 8381 193
spec 8499 5 8500
refl 407
law 8651
subst 8649 69 7037 8650 8652
subst 8626 8629 8627 8648 8653
subst 8626 8627 8385 8628 8654
refl 408
law 8656
subst 8625 407 8385 8655 8657
subst 8384 8586 8387 8623 8658
subst 8384 8387 8380 8585 8659
subst 8383 408 8380 8660 8657
+ 8379 51
+ 7013 7015
+ 8394 8663
+ 8664 51
= 8665 1
+ 51 8378
+ 8376 8667
+ 8394 216
+ 51 8403
= 8669 8670
* 17 7043
+ 8672 8
+ 8672 1
+ 5 8674
= 8673 8675
all 8676
spec 34 8376 1317
spec 8677 51 8678
spec 8671 8378 8679
+ 8378 51
+ 8376 8681
+ 8663 51
+ 8394 8683
= 8684 8403
= 8683 1
+ 8377 8385
+ 7013 216
= 8688 8420
spec 8412 51 8413
spec 8689 7037 8690
+ 8377 8627
+ 7013 8630
= 8693 8405
refl 8692
law 8695
subst 8694 8627 8385 8628 8696
+ 8663 1
+ 7013 8441
= 8698 8699
+ 7038 5
+ 8701 1
= 8702 8408
all 8703
spec 23 8377 1317
spec 8704 7037 8705
spec 8700 51 8706
subst 8686 8692 8687 8697 8707
subst 8686 8687 8667 8691 8708
refl 8682
law 8710
subst 8685 8681 8667 8709 8711
+ 8664 1
+ 8394 8698
= 8713 8714
+ 8672 5
+ 8716 1
= 8717 8673
all 8718
spec 23 8376 1317
spec 8719 8378 8720
spec 8715 51 8721
subst 8666 8682 8668 8712 8722
subst 8666 8668 8380 8680 8723
s 8379
= 1 8665
+ 8379 0
s 8727
+ 8664 0
s 8729
= 8730 193
add0 8379
law 8732
refl 8728
law 8734
subst 8731 8727 8379 8733 8735
addS 8379 0
law 8737
subst 8666 8728 8725 8736 8738
refl 8662
law 8740
subst 8726 8662 8725 8739 8741
= 8372 193
= 8371 1
* 1 7037
+ 8745 5
+ 1 8746
* 17 8747
* 5 7015
+ 8749 17
+ 5 8750
* 112 8751
= 8752 1
* 17 8746
+ 70 8754
* 112 8750
+ 148 8756
= 8757 1
+ 8377 8754
+ 7013 8756
= 8760 8405
= 8756 1
* 17 8745
+ 8763 69
* 112 8749
+ 8765 348
= 8766 1
+ 8376 69
+ 8394 348
= 8769 8403
refl 8768
law 8771
subst 8770 69 7037 8650 8772
+ 1 348
= 8766 8774
= 8765 1
* 17 7037
* 1 8777
* 5 7731
= 8779 59
= 7731 1
* 7037 17
spec 8515 17 8516
* 69 17
= 7737 7531
refl 8784
law 8786
subst 8785 69 7037 8650 8787
= 1 7737
* 348 1
* 112 70
= 8790 8791
spec 7274 5 7275
spec 8792 17 8793
subst 8789 8784 8777 8794 8787
subst 8781 8784 8782 8788 8795
subst 8781 8782 8375 8783 8796
refl 8778
law 8798
subst 8780 8777 8375 8797 8799
* 8377 7037
spec 8493 7037 8494
* 70 7037
* 148 7015
= 8804 7016
refl 8803
law 8806
subst 8805 70 8377 8501 8807
= 1 8804
spec 8476 7037 8506
subst 8809 8803 8763 8810 8807
subst 8776 8803 8801 8808 8811
subst 8776 8801 8778 8802 8812
subst 8776 8778 8376 8800 8813
refl 8764
law 8815
subst 8775 8763 8376 8814 8816
subst 8767 8768 8392 8773 8817
+ 8749 1
* 112 8819
+ 8765 238
= 8820 8821
spec 7241 8745 7242
spec 8822 5 8823
subst 8762 8764 8392 8818 8824
refl 8759
law 8826
subst 8761 8754 8392 8825 8827
+ 1 8756
= 8757 8829
refl 8755
law 8831
subst 8830 70 8377 8501 8832
subst 8758 8759 8398 8828 8833
spec 7241 1 7242
spec 6387 8746 8835
subst 8753 8755 8398 8834 8836
subst 8753 8398 8379 8415 8837
= 8371 238
= 8370 1
+ 8746 1
+ 8750 5
= 8842 1
+ 8745 13
+ 8749 8
+ 5 8819
= 8845 8846
* 17 7040
+ 8848 8
+ 8848 1
+ 5 8850
= 8849 8851
all 8852
spec 34 8745 1317
spec 8853 1 8854
spec 8847 5 8855
+ 8745 8
+ 8749 18
= 8858 8819
refl 8857
law 8860
subst 8859 8 13 6587 8861
+ 8750 1
+ 8749 25
= 8863 8864
+ 8848 5
+ 8866 1
= 8867 8849
all 8868
spec 23 8745 1317
spec 8869 5 8870
spec 8865 1 8871
subst 8843 8857 8844 8862 8872
subst 8843 8844 8747 8856 8873
= 8370 13
= 8369 1
* 5 8386
* 17 8389
= 8878 1
+ 5 8745
spec 5699 8745 5700
* 5 8377
+ 6371 8882
* 17 7013
+ 6374 8884
= 8885 1
+ 5 8882
+ 17 8884
= 8888 25
= 8884 1
* 64 17
spec 7344 17 7345
* 59 17
* 69 112
= 8894 7531
refl 8893
law 8896
subst 8895 59 64 8469 8897
= 1 8894
spec 84 17 8479
subst 8899 8893 8882 8900 8897
subst 8890 8893 8891 8898 8901
subst 8890 8891 8745 8892 8902
refl 8887
law 8904
subst 8889 8882 8745 8903 8905
+ 1 8884
= 8885 8907
refl 8883
law 8909
subst 8908 6371 5 6397 8910
subst 8886 8887 8880 8906 8911
spec 6404 8377 6405
subst 8879 8883 8880 8912 8913
subst 8879 8880 8746 8881 8914
= 8369 70
refl 403
law 8917
subst 8916 402 8386 8620 8918
subst 8876 8877 8746 8915 8919
refl 404
law 8921
subst 8875 403 8746 8920 8922
subst 8840 8841 8747 8874 8923
refl 405
law 8925
subst 8839 404 8747 8924 8926
subst 8744 8748 8379 8838 8927
refl 406
law 8929
subst 8743 405 8379 8928 8930
subst 8373 8725 8662 8742 8931
subst 8373 8662 8380 8724 8932
subst 8373 8380 408 8661 8933
gen 8934
gen 8935
gen 8936
mp 412 8367 8937
intro 8938
* 818 5
* 8317 1
s 8941
= 8940 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
= 58 364
imp 8950 89
all 8951
spec 4433 193 1317
spec 220 1 1317
mp 220 8953 8954
imp 635 186
imp 756 8956
spec 8021 17 8022
spec 8957 112 8958
+ 193 5
= 8960 17
spec 421 5 1317
+ 6 17
= 8963 1
+ 51 13
+ 168 5
= 1 8966
= 8966 1
+ 51 17
+ 8969 5
= 8970 1
+ 51 18
= 8972 216
refl 7874
law 8974
subst 8973 8 13 6587 8975
+ 8969 1
+ 51 25
= 8977 8978
spec 8424 5 8425
spec 8979 1 8980
subst 8971 7874 8965 8976 8981
= 8966 13
= 168 1
+ 5 51
spec 5699 51 5700
+ 17 51
= 1 8987
= 8987 1
+ 5 0
s 8990
+ 17 0
s 8992
= 8993 193
add0 5
law 8995
refl 8991
law 8997
subst 8994 8990 5 8996 8998
addS 5 0
law 9000
subst 8989 8991 6 8999 9001
refl 8985
law 9003
subst 8988 8985 6 9002 9004
subst 8984 8985 6538 8986 9005
refl 7
law 9007
subst 8983 6 6538 9006 9008
subst 8968 8422 8965 8982 9009
subst 8967 7 8965 9010 9008
+ 216 5
spec 8424 1 8425
spec 8423 5 9013
= 8963 42
= 6 1
+ 1 51
spec 15 1 1317
spec 14 51 9018
= 1 8985
= 8985 1
+ 1 0
s 9022
= 8991 193
add0 1
law 9025
refl 9023
law 9027
subst 9024 9022 1 9026 9028
addS 1 0
law 9030
subst 9021 9023 193 9029 9031
refl 9017
law 9033
subst 9020 9017 193 9032 9034
subst 9016 9017 216 9019 9035
refl 8960
law 9037
subst 9015 193 216 9036 9038
subst 8964 9012 8965 9014 9039
subst 8964 8965 7 9011 9040
subst 8964 7 17 1317 9041
mp 8961 8962 9042
intro 9043
mp 423 8959 9044
mp 1113 9045 1317
mp 2205 8955 9046
* 1031 5
s 8288
= 9048 9049
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
* 818 1
* 817 817
* 817 9058
s 9059
= 9057 9060
imp 9061 89
all 9062
= 216 817
imp 9064 89
all 9065
imp 9066 89
spec 346 380 1317
= 216 568
imp 9069 89
all 9070
imp 9071 89
imp 229 9072
imp 5890 9073
spec 236 168 1317
spec 9074 364 9075
mp 5886 9076 5922
mp 4477 9077 1317
mp 9067 9068 9078
* 2009 5
s 8271
= 9080 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
* 561 17
* 561 1030
* 9089 9090
+ 9091 5
* 1031 9092
= 9093 9049
imp 9094 89
all 9095
imp 9096 89
* 283 5
* 283 817
* 9098 9099
+ 9100 1
spec 9086 9101 1317
* 818 9101
* 8317 9100
s 9104
= 9103 9105
spec 9095 9100 1317
= 9093 1
* 818 9100
+ 9109 9057
* 1031 9091
+ 9111 9048
= 9112 1
+ 9109 9060
* 1030 1030
* 1030 9115
s 9116
+ 9111 9117
= 9118 1
* 513 9100
s 9120
+ 9109 9121
* 2471 9091
s 9123
+ 9111 9124
= 9125 1
+ 818 513
* 9127 9100
s 9128
+ 1031 2471
* 9130 9091
s 9131
* 1 9091
s 9133
= 9132 9134
= 1 8287
= 8287 1
+ 283 168
* 9138 512
s 9139
+ 561 283
* 9141 519
s 9142
= 9143 1
+ 817 513
s 9145
= 1 9130
+ 1031 1
+ 1030 1
s 9149
= 9148 9150
spec 11 817 1317
spec 9151 513 9152
refl 9127
law 9154
subst 9147 9127 9146 9153 9155
= 9143 193
* 9141 1
+ 571 288
= 9158 9159
+ 563 5
* 9161 1
+ 5142 59
= 9162 9163
all 9164
spec 80 283 1317
spec 9165 168 9166
spec 9160 512 9167
refl 9140
law 9169
subst 9157 9139 9145 9168 9170
subst 9144 9146 9127 9156 9171
* 1 519
s 9173
= 8287 9174
+ 283 17
s 9176
= 1 9141
addS 283 17
law 9179
refl 9138
law 9181
subst 9178 9138 9177 9180 9182
= 563 193
+ 561 112
= 1 9185
refl 9176
law 9187
subst 9186 9176 127 1317 9188
refl 561
law 9190
subst 9184 127 9176 9189 9191
subst 6550 9177 9138 9183 9192
refl 8317
law 9194
subst 9175 561 9138 9193 9195
subst 9137 9140 9127 9172 9196
subst 9136 8317 9127 9197 9195
refl 9129
law 9199
subst 9135 9127 8317 9198 9200
+ 9109 9120
s 9202
+ 9111 9123
s 9204
= 9205 193
= 1 9131
* 9130 1
* 1031 1
* 2471 1
+ 9209 9210
= 9208 9211
+ 2009 5
* 9213 1
* 2009 1
+ 9215 59
= 9214 9216
all 9217
spec 80 818 1317
spec 9218 513 9219
spec 9212 9100 9220
refl 9128
law 9222
subst 9207 9128 9202 9221 9223
refl 9203
law 9225
subst 9206 9202 9128 9224 9226
addS 9109 9120
law 9228
subst 9126 9203 9129 9227 9229
subst 9126 9129 9105 9201 9230
+ 9111 193
= 9118 9232
= 1 9123
= 9123 1
* 168 9098
* 512 9099
* 9236 9237
* 519 9090
* 1 9239
= 9240 9116
* 283 9089
= 1 9242
= 9242 1
* 168 5
* 283 9245
* 283 17
* 561 9247
= 9248 571
refl 9246
law 9250
subst 9249 9245 512 1317 9251
+ 8749 7013
+ 7037 9253
+ 5 9254
= 1 9248
= 9248 1
+ 5 7037
* 7182 9258
* 6520 7020
= 9260 1
+ 9258 9253
+ 7020 1
+ 17 8441
= 9263 9264
spec 6277 7037 6278
spec 9265 9253 9266
* 51 9258
* 112 9258
+ 9268 9269
* 51 7020
* 127 7020
+ 9271 9272
= 9273 1
+ 9258 9269
+ 7020 9272
= 9276 9263
= 9272 1
+ 7013 8749
+ 1 7038
= 8409 9280
spec 15 7013 1317
spec 9281 8749 9282
* 112 7037
+ 148 9284
* 127 7015
+ 146 9286
= 9287 1
+ 7013 9284
+ 7038 9286
= 9290 8409
= 9286 1
* 5 348
* 17 7008
= 9294 70
refl 9293
law 9296
subst 9295 348 7015 7436 9297
* 7013 17
* 7038 1
* 17 6884
= 9300 9301
spec 8477 112 8478
spec 9302 17 9303
* 148 17
* 146 112
= 9306 7531
refl 9305
law 9308
subst 9307 148 7013 7772 9309
= 1 9306
* 146 1
* 127 70
= 9312 9313
spec 7747 5 7748
spec 9314 17 9315
subst 9311 9305 9284 9316 9309
subst 9292 9305 9299 9310 9317
subst 9292 9299 9293 9304 9318
subst 9292 9293 8749 9298 9319
refl 9289
law 9321
subst 9291 9284 8749 9320 9322
+ 1 9286
= 9287 9324
refl 9285
law 9326
subst 9325 148 7013 7772 9327
subst 9288 9289 9279 9323 9328
* 127 25
+ 146 6884
= 9330 9331
* 364 8
+ 6886 6535
= 9333 9334
all 9335
spec 74 112 1317
spec 9336 5 9337
spec 9332 7037 9338
subst 9278 9285 9279 9329 9339
subst 9278 9279 9253 9283 9340
refl 9275
law 9342
subst 9277 9269 9253 9341 9343
+ 1 9272
= 9273 9345
= 9271 1
* 51 7037
+ 6846 9348
+ 5901 7818
= 9350 1
+ 5 9348
+ 17 7818
= 9353 25
spec 56 7037 1317
refl 9352
law 9356
subst 9354 9348 7037 9355 9357
+ 1 7818
= 9350 9359
refl 9349
law 9361
subst 9360 6846 5 7832 9362
subst 9351 9352 9258 9358 9363
spec 7839 7037 7845
subst 9347 9349 9258 9364 9365
refl 9270
law 9367
subst 9346 9268 9258 9366 9368
subst 9274 9275 9262 9344 9369
spec 7940 9258 7941
subst 9261 9270 9262 9370 9371
subst 9261 9262 9255 9267 9372
* 7182 9245
* 6520 9247
= 9375 7938
= 9247 1
* 8969 5
* 7182 17
= 9379 1
+ 6846 69
+ 5901 348
= 9382 1
+ 5 69
+ 17 348
= 9385 25
refl 9384
law 9387
subst 9386 69 7037 8650 9388
= 9382 8774
refl 9381
law 9391
subst 9390 6846 5 7832 9392
subst 9383 9384 9258 9389 9393
= 7919 7922
spec 6542 17 6543
spec 9395 5 9396
subst 9380 9381 9258 9394 9397
= 9247 8377
spec 4098 51 4099
= 1 7390
= 7390 1
= 7395 193
add0 17
law 9404
refl 8993
law 9406
subst 9403 8992 17 9405 9407
addS 17 0
law 9409
subst 9402 8993 168 9408 9410
refl 8987
law 9412
subst 9401 8987 168 9411 9413
subst 1961 8987 8969 9400 9414
refl 9245
law 9416
subst 9399 168 8969 9415 9417
subst 9377 9378 9258 9398 9418
refl 9374
law 9420
subst 9376 9245 9258 9419 9421
* 1 9247
= 9248 9423
subst 9424 283 7182 7408 9251
subst 9257 9374 9259 9422 9425
subst 9257 9259 9255 9373 9426
subst 9256 9246 9255 9427 9251
+ 5 7013
* 8969 9429
+ 17 7038
* 7182 9431
= 9432 1
+ 7037 8749
+ 9429 9434
+ 7015 8848
+ 9431 9436
= 9437 1
+ 7013 9434
+ 5 9439
+ 7038 9436
+ 17 9441
= 9442 25
= 9441 1
+ 7037 9279
+ 7038 8848
+ 7015 9446
= 9447 8441
refl 9445
law 9449
subst 9448 9279 9253 9283 9450
+ 7038 8441
+ 7015 8409
= 9452 9453
+ 7153 8
+ 7153 1
+ 5 9456
= 9455 9457
all 9458
spec 34 7013 1317
spec 9459 7037 9460
spec 9454 8749 9461
subst 9444 9445 9254 9451 9462
refl 9440
law 9464
subst 9443 9439 9254 9463 9465
+ 9431 1
+ 17 8409
= 9467 9468
spec 6277 7013 6278
spec 9469 9434 9470
subst 9438 9440 9255 9466 9471
* 51 9429
* 17 9429
+ 9473 9474
* 51 9431
* 112 9431
+ 9476 9477
= 9478 1
+ 9429 9474
+ 9431 9477
= 9481 9467
= 9477 1
+ 69 8884
* 112 7038
+ 348 9485
= 9486 1
+ 7037 8884
+ 7015 9485
= 9489 8441
= 9485 1
* 7037 112
spec 8515 112 8516
* 348 127
= 9494 6876
refl 8894
law 9496
subst 9495 69 7037 8650 9497
= 1 9494
spec 8792 112 8793
subst 9499 8894 8884 9500 9497
subst 9491 8894 9492 9498 9501
subst 9491 9492 8749 9493 9502
refl 9488
law 9504
subst 9490 8884 8749 9503 9505
+ 1 9485
= 9486 9507
refl 9484
law 9509
subst 9508 69 7037 8650 9510
subst 9487 9488 9434 9506 9511
* 112 25
+ 348 238
= 9513 9514
spec 7241 5 7242
spec 9515 7013 9516
subst 9483 9484 9434 9512 9517
refl 9480
law 9519
subst 9482 9474 9434 9518 9520
+ 1 9477
= 9478 9522
= 9476 1
+ 6846 8552
* 51 7038
+ 5901 9526
= 9527 1
+ 5 8552
+ 17 9526
= 9530 25
spec 56 7013 1317
refl 9529
law 9533
subst 9531 8552 7013 9532 9534
+ 1 9526
= 9527 9536
refl 9525
law 9538
subst 9537 6846 5 7832 9539
subst 9528 9529 9429 9535 9540
spec 7839 7013 7845
subst 9524 9525 9429 9541 9542
refl 9475
law 9544
subst 9523 9473 9429 9543 9545
subst 9479 9480 9435 9521 9546
spec 9395 9429 9396
subst 9433 9475 9435 9547 9548
subst 9433 9435 9255 9472 9549
* 8969 9098
* 7182 9089
= 9552 7919
= 9089 1
* 7182 5
* 6520 17
= 9556 1
+ 6846 148
+ 5901 146
= 9559 1
+ 5 148
+ 17 146
= 9562 25
refl 9561
law 9564
subst 9563 148 7013 7772 9565
+ 1 146
= 9559 9567
refl 9558
law 9569
subst 9568 6846 5 7832 9570
subst 9560 9561 9429 9566 9571
spec 7940 5 7941
subst 9557 9558 9429 9572 9573
= 9089 8377
refl 9098
law 9576
subst 9575 283 7182 7408 9577
subst 9554 9555 9429 9574 9578
refl 9551
law 9580
subst 9553 9098 9429 9579 9581
* 1 9089
= 9242 9583
refl 9236
law 9585
subst 9584 168 8969 9415 9586
subst 9244 9551 9430 9582 9587
subst 9244 9430 9255 9550 9588
subst 9244 9255 9246 9428 9589
subst 9244 9246 817 9252 9590
subst 9243 9236 817 9591 9586
* 1030 1
= 9593 9116
= 1 9239
= 9239 1
* 512 283
* 9597 817
* 519 561
* 9599 1030
* 1 1030
= 9600 9601
* 519 1
= 9603 9173
spec 66 512 1317
spec 9604 283 9605
refl 9598
law 9607
subst 9602 9597 817 9606 9608
= 1 9600
* 9599 1
* 519 571
= 9611 9612
* 690 5
* 9614 1
* 690 59
= 9615 9616
all 9617
spec 86 512 1317
spec 9618 283 9619
spec 9613 817 9620
subst 9610 9598 9237 9621 9608
subst 9596 9598 9058 9609 9622
refl 9237
law 9624
subst 9595 9237 9058 9623 9625
refl 9059
law 9627
subst 9594 9058 9237 9626 9628
subst 9241 817 9236 9592 9629
* 9089 1
* 2471 9631
* 9242 9603
= 9632 9633
* 6004 59
* 690 1
* 568 9636
= 9635 9637
all 9638
* 5138 59
* 3761 70
= 9640 9641
all 9642
all 9643
spec 354 168 1317
spec 9644 512 9645
spec 9639 9098 9646
spec 9634 9099 9647
subst 9235 9238 9059 9630 9648
refl 9120
law 9650
subst 9234 9120 9059 9649 9651
refl 9114
law 9653
subst 9233 9059 9120 9652 9654
subst 9119 9122 9105 9231 9655
+ 9111 1
= 9112 9657
refl 9110
law 9659
subst 9658 9057 9060 1317 9660
subst 9113 9114 9105 9656 9661
+ 9091 1
* 1031 9663
+ 9111 9209
= 9664 9665
* 2009 8
+ 9080 9215
= 9667 9668
all 9669
spec 74 818 1317
spec 9670 9100 9671
spec 9666 1 9672
subst 9108 9110 9105 9662 9673
mp 9106 9107 9674
intro 9675
mp 9097 9102 9676
intro 9677
mp 9088 1317 9678
intro 9679
gen 9680
mp 9063 9079 9681
intro 9682
dne 9683
mp 9056 1317 9684
intro 9685
gen 9686
mp 8952 9047 9687
intro 9688
dne 9689
mp 8949 1317 9690
intro 9691
gen 9692
mp 378 1317 9693
intro 9694
dne 9695
intro 9696
intro 9697
intro 9698
intro 9699
gen 9700
gen 9701
gen 9702
gen 9703
mp 401 8939 9704
intro 9705
* 7008 69
= 9707 1
* 112 83
* 112 69
* 127 9710
= 9711 1
* 112 7343
* 146 148
= 1 9714
spec 9314 70 9315
refl 350
law 9717
subst 9715 350 9713 9716 9718
= 9711 6884
= 9710 1
* 17 148
= 1 9722
= 9722 1
= 9722 70
refl 7343
law 9726
subst 9725 70 8377 8501 9727
subst 9724 8882 8745 8903 9728
subst 9723 7343 8745 9729 9727
* 17 64
= 9284 1
* 1 69
= 9293 59
refl 9733
law 9735
subst 9734 69 7037 8650 9736
* 8377 5
spec 8493 5 8494
* 70 5
= 9305 8377
refl 9740
law 9742
subst 9741 70 8377 8501 9743
= 1 9305
spec 8476 5 8506
subst 9745 9740 9731 9746 9743
subst 9732 9740 9738 9744 9747
subst 9732 9738 9733 9739 9748
subst 9732 9733 8745 9737 9749
= 9710 238
refl 83
law 9752
subst 9751 59 64 8469 9753
subst 9721 9731 8745 9750 9754
subst 9721 8745 7343 9730 9755
refl 9709
law 9757
subst 9720 83 7343 9756 9758
subst 9712 9713 350 9719 9759
spec 7746 59 7749
subst 9708 9709 350 9760 9761
gen 9762
gen 9763
gen 9764
gen 9765
mp 355 9706 9766
intro 9767
spec 337 1 1317
mp 229 9769 1317
* 168 1
* 17 8374
s 9772
= 9771 9773
imp 9774 89
all 9775
imp 9776 89
s 59
* 6 9778
= 9779 341
spec 9775 9778 1317
s 64
* 193 9782
* 1 1
* 1 9784
s 9785
= 9783 9786
subst 1874 5 193 1317 1876
* 6 5
s 9789
* 848 9790
= 9791 1
+ 9784 9785
+ 9784 9793
+ 9784 9794
+ 1 9795
+ 1 9796
+ 1 9797
+ 51 9798
+ 51 9799
* 193 193
* 193 9801
s 9802
* 6 6
* 6 9804
s 9805
= 1 9806
= 9806 1
+ 9799 51
+ 339 340
+ 339 9810
+ 339 9811
+ 5 9812
+ 5 9813
+ 5 9814
+ 51 9815
+ 9816 51
= 9817 1
+ 9798 51
+ 51 9819
+ 9815 51
+ 51 9821
= 9822 216
= 9821 1
+ 51 9797
+ 1 9825
spec 7875 9797 7877
+ 9797 51
+ 1 9828
+ 9814 51
+ 5 9830
= 9831 8
= 9830 1
+ 51 9796
+ 1 9834
spec 7875 9796 7877
+ 9796 51
+ 1 9837
+ 9813 51
+ 5 9839
= 9840 8
= 9839 1
+ 51 9795
+ 1 9843
spec 7875 9795 7877
+ 9795 51
+ 1 9846
+ 9812 51
+ 5 9848
= 9849 8
= 9848 1
+ 51 9794
+ 9784 9852
+ 339 216
+ 339 1
+ 51 9855
= 9854 9856
+ 8374 8
+ 8374 1
+ 5 9859
= 9858 9860
all 9861
spec 34 9784 1317
spec 9862 51 9863
spec 9857 9794 9864
+ 9794 51
+ 9784 9866
+ 9811 51
+ 339 9868
= 9869 9855
= 9868 1
+ 51 9793
+ 9784 9872
spec 9857 9793 9864
+ 9793 51
+ 9784 9875
+ 9810 51
+ 339 9877
= 9878 9855
= 9877 1
+ 51 9785
+ 9784 9881
spec 9857 9785 9864
+ 9785 51
+ 9784 9884
+ 340 51
+ 339 9886
= 9887 9855
+ 340 1
+ 1 340
= 9889 9890
spec 15 9785 1317
spec 9891 51 9892
refl 9885
law 9894
subst 9888 9884 9881 9893 9895
+ 9810 1
+ 339 9889
= 9897 9898
+ 8374 5
+ 9900 1
= 9901 9858
all 9902
spec 23 9784 1317
spec 9903 9785 9904
spec 9899 51 9905
subst 9880 9885 9882 9896 9906
subst 9880 9882 9872 9883 9907
refl 9876
law 9909
subst 9879 9875 9872 9908 9910
+ 9811 1
+ 339 9897
= 9912 9913
spec 9903 9793 9904
spec 9914 51 9915
subst 9871 9876 9873 9911 9916
subst 9871 9873 9852 9874 9917
refl 9867
law 9919
subst 9870 9866 9852 9918 9920
+ 9812 1
+ 339 9912
= 9922 9923
spec 9903 9794 9904
spec 9924 51 9925
subst 9851 9867 9853 9921 9926
subst 9851 9853 9843 9865 9927
refl 9847
law 9929
subst 9850 9846 9843 9928 9930
+ 9813 1
+ 5 9922
= 9932 9933
spec 22 9795 6320
spec 9934 51 9935
subst 9842 9847 9844 9931 9936
subst 9842 9844 9834 9845 9937
refl 9838
law 9939
subst 9841 9837 9834 9938 9940
+ 9814 1
+ 5 9932
= 9942 9943
spec 22 9796 6320
spec 9944 51 9945
subst 9833 9838 9835 9941 9946
subst 9833 9835 9825 9836 9947
refl 9829
law 9949
subst 9832 9828 9825 9948 9950
+ 9815 1
+ 5 9942
= 9952 9953
spec 22 9797 6320
spec 9954 51 9955
subst 9824 9829 9826 9951 9956
subst 9824 9826 9799 9827 9957
refl 9820
law 9959
subst 9823 9819 9799 9958 9960
+ 9816 1
+ 51 9952
= 9962 9963
spec 8424 9798 8425
spec 9964 51 9965
subst 9818 9820 9800 9961 9966
s 9799
= 1 9817
+ 9799 0
s 9970
+ 9816 0
s 9972
= 9973 193
add0 9799
law 9975
refl 9971
law 9977
subst 9974 9970 9799 9976 9978
addS 9799 0
law 9980
subst 9818 9971 9968 9979 9981
refl 9809
law 9983
subst 9969 9809 9968 9982 9984
= 9806 193
= 9805 1
+ 1 9784
+ 1 9988
+ 51 9989
* 216 9990
+ 5 339
+ 5 9992
+ 51 9993
* 6538 9994
= 9995 1
+ 1 9794
+ 9990 9997
+ 5 9811
+ 9994 9999
= 10000 1
+ 9989 9997
+ 51 10002
+ 9993 9999
+ 51 10004
= 10005 216
= 10004 1
+ 9988 9997
+ 1 10008
+ 9992 9999
+ 5 10010
= 10011 8
= 10010 1
+ 9784 9997
+ 1 10014
+ 339 9999
+ 5 10016
= 10017 8
+ 339 8
+ 5 9855
= 10019 10020
spec 9862 1 9863
spec 10021 9794 10022
refl 10015
law 10024
subst 10018 10014 9796 10023 10025
+ 9992 1
= 10027 10020
spec 22 9784 6320
spec 10028 9997 10029
subst 10013 10015 9797 10026 10030
refl 10009
law 10032
subst 10012 10008 9797 10031 10033
+ 9993 1
+ 5 10027
= 10035 10036
spec 22 9988 6320
spec 10037 9997 10038
subst 10007 10009 9798 10034 10039
refl 10003
law 10041
subst 10006 10002 9798 10040 10042
+ 9994 1
+ 51 10035
= 10044 10045
spec 8424 9989 8425
spec 10046 9997 10047
subst 10001 10003 9799 10043 10048
* 51 9990
* 1 9990
+ 10050 10051
* 51 9994
* 5 9994
+ 10053 10054
= 10055 1
+ 9990 10051
+ 9994 10054
= 10058 10044
= 10054 1
* 1 9989
+ 52 10061
* 5 9993
+ 6371 10063
= 10064 1
+ 1 10061
+ 5 10063
= 10067 8
= 10063 1
* 1 9988
+ 9784 10070
* 5 9992
+ 339 10072
= 10073 9855
* 5 8
+ 339 59
= 10075 10076
spec 73 1 6425
spec 10077 9784 10078
refl 10071
law 10080
subst 10074 10070 9793 10079 10081
spec 10077 9988 10078
subst 10069 10071 9794 10082 10083
refl 10066
law 10085
subst 10068 10061 9794 10084 10086
+ 1 10063
= 10064 10088
refl 10062
law 10090
subst 10089 52 1 6433 10091
subst 10065 10066 9997 10087 10092
spec 6440 9989 6441
subst 10060 10062 9997 10093 10094
refl 10057
law 10096
subst 10059 10051 9997 10095 10097
+ 1 10054
= 10055 10099
= 10053 1
* 51 9989
+ 8549 10102
* 51 9993
+ 8549 10104
= 10105 1
+ 51 10102
+ 51 10104
= 10108 216
= 10104 1
* 51 9988
+ 55 10111
* 51 9992
+ 6846 10113
= 10114 1
+ 1 10111
+ 5 10113
= 10117 8
= 10113 1
* 51 9784
+ 55 10120
* 51 339
+ 6846 10122
= 10123 1
+ 1 10120
+ 5 10122
= 10126 8
spec 56 9784 1317
refl 10125
law 10129
subst 10127 10120 9784 10128 10130
+ 1 10122
= 10123 10132
refl 10121
law 10134
subst 10133 55 1 6943 10135
subst 10124 10125 9988 10131 10136
spec 7843 1 7844
spec 7842 9784 10138
subst 10119 10121 9988 10137 10139
refl 10116
law 10141
subst 10118 10111 9988 10140 10142
+ 1 10113
= 10114 10144
refl 10112
law 10146
subst 10145 55 1 6943 10147
subst 10115 10116 9989 10143 10148
spec 7842 9988 10138
subst 10110 10112 9989 10149 10150
refl 10107
law 10152
subst 10109 10102 9989 10151 10153
+ 1 10104
= 10105 10155
refl 10103
law 10157
subst 10156 8549 51 8564 10158
subst 10106 10107 9990 10154 10159
spec 8571 9989 8572
subst 10101 10103 9990 10160 10161
refl 10052
law 10163
subst 10100 10050 9990 10162 10164
subst 10056 10057 9998 10098 10165
spec 6542 1 6543
spec 6541 9990 10167
subst 9996 10052 9998 10166 10168
subst 9996 9998 9799 10049 10169
* 216 9801
* 6538 9804
= 10172 6539
= 9804 1
* 216 216
* 6538 6538
= 10176 1
+ 216 9988
spec 8423 9988 9013
* 1 216
+ 8569 10180
* 51 6538
* 5 6538
+ 10182 10183
= 10184 1
+ 216 10180
+ 6538 10183
= 10187 8422
= 10183 1
+ 52 9784
+ 6371 339
+ 1 339
= 10191 10192
refl 10190
law 10194
subst 10193 52 1 6433 10195
spec 6440 1 6441
subst 10189 10190 9988 10196 10197
refl 10186
law 10199
subst 10188 10180 9988 10198 10200
+ 1 10183
= 10184 10202
= 10182 1
+ 8549 6846
= 10205 1
+ 51 55
+ 51 6846
= 10208 216
refl 10207
law 10210
subst 10209 55 1 6943 10211
+ 1 6846
= 10205 10213
refl 8570
law 10215
subst 10214 8549 51 8564 10216
subst 10206 10207 216 10212 10217
spec 8571 1 8572
subst 10204 8570 216 10218 10219
refl 10181
law 10221
subst 10203 8569 216 10220 10222
subst 10185 10186 10178 10201 10223
spec 6541 216 10167
subst 10177 10181 10178 10224 10225
subst 10177 10178 9990 10179 10226
* 216 193
* 6538 6
= 10229 6539
refl 10228
law 10231
subst 10230 193 216 9036 10232
* 1 6
= 9804 10234
refl 9801
law 10236
subst 10235 193 216 9036 10237
subst 10174 10228 10175 10233 10238
subst 10174 10175 9990 10227 10239
refl 10171
law 10241
subst 10173 9801 9990 10240 10242
* 1 9804
= 9805 10244
refl 9802
law 10246
subst 10245 193 216 9036 10247
subst 9987 10171 9991 10243 10248
subst 9987 9991 9799 10170 10249
refl 9803
law 10251
subst 9986 9802 9799 10250 10252
subst 9808 9968 9809 9985 10253
subst 9808 9809 9800 9967 10254
subst 9807 9803 9800 10255 10252
+ 51 216
+ 51 9988
* 10257 10258
+ 51 6538
+ 51 9992
* 10260 10261
= 10262 1
+ 1 9997
+ 51 10264
+ 10258 10265
+ 5 9999
+ 51 10267
+ 10261 10268
= 10269 1
+ 9988 10265
+ 51 10271
+ 9992 10268
+ 51 10273
= 10274 216
= 10273 1
+ 9784 10265
+ 1 10277
+ 339 10268
+ 5 10279
= 10280 8
= 10279 1
+ 9784 10264
+ 51 10283
+ 339 10267
+ 51 10285
= 10286 216
= 10285 1
spec 10021 9997 10022
subst 10288 10015 9797 10026 10289
refl 10284
law 10291
subst 10287 10283 9797 10290 10292
spec 9857 10264 9864
subst 10282 10284 9825 10293 10294
refl 10278
law 10296
subst 10281 10277 9825 10295 10297
spec 10028 10265 10029
subst 10276 10278 9826 10298 10299
subst 10276 9826 9799 9827 10300
refl 10272
law 10302
subst 10275 10271 9799 10301 10303
+ 10261 1
+ 51 10027
= 10305 10306
spec 8424 9988 8425
spec 10307 10265 10308
subst 10270 10272 9800 10304 10309
* 51 10258
* 216 10258
+ 10311 10312
* 51 10261
* 6538 10261
+ 10314 10315
= 10316 1
+ 10258 10312
+ 10261 10315
= 10319 10305
= 10315 1
+ 1 9793
+ 10258 10322
+ 5 9810
+ 10261 10324
= 10325 1
+ 9988 10322
+ 51 10327
+ 9992 10324
+ 51 10329
= 10330 216
= 10329 1
+ 9784 10322
+ 1 10333
+ 339 10324
+ 5 10335
= 10336 8
spec 10021 9793 10022
refl 10334
law 10339
subst 10337 10333 9997 10338 10340
spec 10028 10322 10029
subst 10332 10334 10264 10341 10342
refl 10328
law 10344
subst 10331 10327 10264 10343 10345
spec 10307 10322 10308
subst 10326 10328 10265 10346 10347
* 1 10258
+ 10311 10349
* 5 10261
+ 10314 10351
= 10352 1
+ 10258 10349
+ 10261 10351
= 10355 10305
= 10351 1
+ 52 10070
+ 6371 10072
= 10359 1
+ 1 10070
+ 5 10072
= 10362 8
refl 10361
law 10364
subst 10363 10070 9793 10079 10365
+ 1 10072
= 10359 10367
refl 10358
law 10369
subst 10368 52 1 6433 10370
subst 10360 10361 10322 10366 10371
spec 6440 9988 6441
subst 10357 10358 10322 10372 10373
refl 10354
law 10375
subst 10356 10349 10322 10374 10376
+ 1 10351
= 10352 10378
= 10314 1
+ 8549 10111
+ 8549 10113
= 10382 1
+ 51 10111
+ 51 10113
= 10385 216
refl 10384
law 10387
subst 10386 10111 9988 10140 10388
= 10382 10144
refl 10381
law 10391
subst 10390 8549 51 8564 10392
subst 10383 10384 10258 10389 10393
spec 8571 9988 8572
subst 10380 10381 10258 10394 10395
refl 10350
law 10397
subst 10379 10311 10258 10396 10398
subst 10353 10354 10323 10377 10399
spec 6541 10258 10167
subst 10321 10350 10323 10400 10401
subst 10321 10323 10265 10348 10402
refl 10318
law 10404
subst 10320 10312 10265 10403 10405
+ 1 10315
= 10316 10407
refl 10313
law 10409
subst 10408 10311 10258 10396 10410
subst 10317 10318 10266 10406 10411
* 10260 1
+ 55 6539
= 10413 10414
spec 6542 216 6543
spec 10415 10258 10416
subst 10263 10313 10266 10412 10417
subst 10263 10266 9800 10310 10418
* 193 1
s 10420
* 10257 10421
* 10260 9790
= 10423 10413
= 9790 1
+ 9988 51
+ 9992 51
= 10427 1
+ 51 9784
+ 1 10429
spec 7875 9784 7877
+ 9784 51
+ 1 10432
+ 339 51
+ 5 10434
= 10435 8
= 9855 10192
spec 15 9784 1317
spec 10437 51 10438
refl 10433
law 10440
subst 10436 10432 10429 10439 10441
spec 10028 51 10029
subst 10428 10433 10430 10442 10443
subst 10428 10430 10258 10431 10444
s 9988
= 1 10427
+ 9988 0
s 10448
+ 9992 0
s 10450
= 10451 193
add0 9988
law 10453
refl 10449
law 10455
subst 10452 10448 9988 10454 10456
addS 9988 0
law 10458
subst 10428 10449 10446 10457 10459
refl 10426
law 10461
subst 10447 10426 10446 10460 10462
= 9790 193
= 9789 1
* 216 1
* 6538 5
= 10467 1
+ 55 9784
+ 6846 339
= 10470 10192
refl 10469
law 10472
subst 10471 55 1 6943 10473
spec 6541 1 10167
subst 10468 10469 9988 10474 10475
= 9789 64
refl 10420
law 10478
subst 10477 193 216 9036 10479
subst 10465 10466 9988 10476 10480
refl 10421
law 10482
subst 10464 10420 9988 10481 10483
subst 10425 10446 10426 10463 10484
subst 10425 10426 10258 10445 10485
refl 10422
law 10487
subst 10424 10421 10258 10486 10488
* 1 9790
= 9791 10490
s 193
= 848 1
+ 216 51
+ 6538 51
= 10495 1
+ 51 9017
+ 51 8985
= 10498 216
refl 10497
law 10500
subst 10499 9017 216 9019 10501
spec 8423 51 9013
subst 10496 10497 10257 10502 10503
s 216
= 1 10495
+ 216 0
s 10507
+ 6538 0
s 10509
= 10510 193
add0 216
law 10512
refl 10508
law 10514
subst 10511 10507 216 10513 10515
addS 216 0
law 10517
subst 10496 10508 10505 10516 10518
refl 10494
law 10520
subst 10506 10494 10505 10519 10521
= 848 193
refl 10492
law 10524
subst 10523 193 216 9036 10525
subst 10493 10505 10494 10522 10526
subst 10493 10494 10257 10504 10527
* 10492 10421
refl 10529
law 10530
subst 10491 10492 10257 10528 10531
subst 9792 10422 10259 10489 10532
subst 9792 10259 9800 10419 10533
subst 9792 9800 9803 10256 10534
subst 9787 193 5 9788 10535
mp 9780 9781 10536
intro 10537
mp 9777 1317 10538
intro 10539
gen 10540
mp 196 9770 10541
intro 10542
dne 10543
intro 10544
gen 10545
mp 347 9768 10546
intro 10547
spec 198 1 1317
spec 1870 1 1871
mp 229 10550 1317
subst 1334 1 0 1317 1468
mp 1868 10551 10552
intro 10553
mp 192 10549 10554
intro 10555
gen 10556
mp 338 10548 10557
intro 10558
imp 316 89
all 10560
= 4950 17
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 616 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
* 193 5
spec 300 10572 1317
spec 10571 17 10573
imp 624 89
all 10575
imp 10576 89
spec 10575 1 1317
imp 4957 624
* 381 1
+ 10580 5
= 10581 512
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
imp 3943 10586
imp 10587 89
imp 10588 4329
all 10589
= 309 519
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 307 10595
imp 10596 89
= 519 318
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 307 10602
imp 10603 89
imp 10597 10604
all 10605
all 10606
spec 329 112 1317
spec 10607 17 10608
spec 10590 5 10609
spec 10579 1 10610
mp 316 10611 1317
mp 325 10578 10612
intro 10613
mp 10577 1317 10614
intro 10615
gen 10616
mp 10561 10574 10617
intro 10618
dne 10619
gen 10620
gen 10621
gen 10622
mp 336 10559 10623
intro 10624
mp 315 1317 5080
intro 10626
dne 10627
mp 307 1317 10628
mp 313 1317 1317
intro 10630
intro 10631
mp 315 1317 10632
intro 10633
dne 10634
spec 464 1 1317
= 364 1
= 1 5093
subst 10638 309 127 1317 5101
subst 10637 309 318 5102 10639
mp 319 10636 10640
intro 10641
mp 466 1317 10642
intro 10643
gen 10644
mp 312 10635 10645
intro 10646
dne 10647
mp 322 10629 10648
intro 10649
intro 10650
gen 10651
gen 10652
gen 10653
gen 10654
mp 330 10625 10655
intro 10656
= 289 168
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
imp 287 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 299 10667
all 10668
= 7 168
imp 10670 89
all 10671
imp 10672 89
+ 9771 5
= 10674 0
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 10673 10679
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
ind 299
+ 58 0
= 10686 0
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
imp 220 10691
imp 10692 89
spec 10682 0 1317
mp 220 1317 8954
* 193 0
+ 10696 0
= 10697 0
spec 10688 0 1317
* 6 0
+ 10700 0
= 10701 1
mul0 193
law 10703
add0 10696
law 10705
subst 10702 10696 0 10704 10706
mp 10698 10699 10707
intro 10708
mp 10690 10695 10709
intro 10710
mp 10693 10694 10711
intro 10712
mp 10684 10685 10713
+ 571 5
= 10715 283
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 8043 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
mp 293 1317 1317
intro 10726
intro 10727
mp 295 1317 10728
intro 10729
dne 10730
+ 5142 5
= 10732 561
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 8134 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
= 6 283
imp 10743 89
= 890 561
imp 10745 89
all 10746
imp 10747 89
+ 571 168
= 10749 283
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 10748 10754
imp 10755 89
spec 10740 6 1317
imp 8984 89
+ 832 1
= 10759 5
imp 10760 89
all 10761
imp 10762 89
imp 10758 10763
imp 4354 10764
spec 210 6 1317
spec 10765 283 10766
mp 4297 10767 1317
mp 10744 10768 1317
mp 10748 1317 10769
+ 288 6
= 10771 168
spec 10751 1 1317
+ 568 168
= 10774 1
s 289
s 5124
= 10777 193
refl 10776
law 10779
subst 10778 289 17 1317 10780
addS 288 5
law 10782
subst 10775 10776 168 10781 10783
mp 10772 10773 10784
intro 10785
mp 10753 10770 10786
intro 10787
mp 10756 10757 10788
intro 10789
mp 10742 1317 10790
intro 10791
+ 571 0
= 10793 283
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 5890 10798
imp 10799 89
spec 10740 0 1317
spec 220 112 1317
mp 5890 1317 10802
* 283 193
+ 10804 0
= 10805 168
spec 10795 193 1317
+ 5570 0
= 10808 1
+ 288 283
= 5414 1
+ 64 1
+ 64 168
= 10812 10813
= 1 561
= 1 168
refl 6
law 10817
subst 10816 6 283 1317 10818
refl 283
law 10820
subst 10815 283 6 10819 10821
+ 58 6
refl 10823
law 10824
subst 10814 6 283 10822 10825
subst 10811 10771 168 10784 10826
mulS 283 1
law 10828
add0 10804
law 10830
subst 10809 10804 10810 10829 10831
subst 10809 10810 168 10827 10832
mp 10806 10807 10833
intro 10834
mp 10797 10803 10835
intro 10836
mp 10800 10801 10837
intro 10838
mp 10742 1317 10839
intro 10840
mp 10744 10792 10841
intro 10842
dne 10843
mp 10742 1317 10844
intro 10845
gen 10846
mp 292 10731 10847
intro 10848
dne 10849
intro 10850
mp 295 1317 5303
intro 10852
dne 10853
mp 287 10851 10854
mp 10725 1317 10855
intro 10856
gen 10857
mp 298 1317 10858
intro 10859
dne 10860
intro 10861
gen 10862
mp 10669 10714 10863
gen 10864
mp 301 10657 10865
intro 10866
= 8 283
imp 10868 89
all 10869
imp 10870 89
imp 10871 268
imp 229 10872
all 10873
imp 10874 272
imp 10875 89
imp 10876 89
imp 229 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 280 10882
all 10883
imp 720 268
imp 229 10885
all 10886
imp 10887 200
imp 10888 89
imp 10889 89
imp 229 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
ind 280
= 59 168
imp 10897 89
all 10898
imp 10899 89
imp 720 10900
imp 229 10901
all 10902
imp 102 89
imp 10903 10904
imp 10905 89
imp 10906 89
imp 220 10907
imp 10908 89
spec 10893 193 1317
spec 2128 1 2129
spec 2127 0 10911
mp 229 10912 1317
mp 720 10913 1317
mp 2118 2119 10914
intro 10915
dne 10916
intro 10917
intro 10918
gen 10919
mp 10903 1317 10920
mp 102 10921 4932
intro 10922
mp 10906 10695 10923
intro 10924
mp 10909 10910 10925
intro 10926
mp 10895 10896 10927
= 8 561
imp 10929 89
all 10930
imp 10931 89
imp 10932 268
imp 229 10933
all 10934
imp 635 89
imp 10935 10936
imp 10937 89
imp 10938 89
imp 229 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
* 5 168
= 216 10945
imp 10946 89
all 10947
imp 10948 89
* 17 283
= 59 10950
imp 10951 89
all 10952
imp 10953 89
imp 10871 10954
imp 229 10955
all 10956
= 113 10945
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 10957 10962
imp 10963 89
imp 10964 89
imp 10949 10965
imp 10966 89
spec 10942 10234 1317
= 216 168
imp 10969 89
all 10970
imp 10971 89
spec 236 1 1317
spec 235 6 10973
mp 229 10974 1317
spec 220 5 1317
mp 10972 10975 10976
mp 10949 1317 10977
imp 10816 89
= 70 112
imp 10980 89
all 10981
imp 10982 89
= 70 148
imp 10984 89
all 10985
imp 10986 89
imp 10983 10987
spec 249 1 1317
spec 248 5 10989
spec 10988 168 10990
imp 363 416
imp 229 10992
spec 10993 1 1317
mp 229 10994 1317
spec 251 17 8252
spec 209 168 1336
mp 10871 10997 1317
mp 10979 10998 1317
mp 287 10996 10999
mp 264 10995 11000
mp 268 10991 11001
mp 10954 1317 11002
intro 11003
= 64 10945
spec 10952 5 1317
= 8377 10950
subst 1334 1 168 1317 1468
* 1 283
= 288 11009
spec 66 168 1317
spec 11010 5 11011
subst 11007 168 1 11008 11012
mp 11005 11006 11013
intro 11014
mp 10954 1317 11015
intro 11016
mp 10979 11004 11017
intro 11018
dne 11019
intro 11020
intro 11021
gen 11022
mp 10957 1317 11023
= 8 10945
imp 11025 89
all 11026
imp 11027 89
spec 4090 1 4091
spec 5832 10234 11029
mp 121 11030 1317
spec 259 1 1317
spec 258 6 11032
mp 10972 11033 10976
mp 11028 11031 11034
mp 10961 11024 11035
intro 11036
mp 10964 10978 11037
intro 11038
mp 10967 10968 11039
intro 11040
intro 11041
mp 121 1317 1317
intro 11043
intro 11044
mp 273 1317 11045
intro 11046
dne 11047
mp 121 11042 11048
intro 11049
mp 271 1317 1317
intro 11051
intro 11052
mp 273 1317 11053
intro 11054
dne 11055
mp 271 11050 11056
intro 11057
mp 274 1317 1317
intro 11059
intro 11060
mp 276 1317 11061
intro 11062
dne 11063
mp 274 11058 11064
intro 11065
mp 276 1317 4258
intro 11067
dne 11068
mp 229 11066 11069
intro 11070
mp 277 11071 1317
mp 10944 1317 11072
intro 11073
gen 11074
mp 279 1317 11075
intro 11076
dne 11077
intro 11078
gen 11079
mp 10884 10928 11080
gen 11081
mp 282 10867 11082
intro 11083
+ 6374 1
= 11085 69
imp 11086 89
all 11087
imp 11088 89
= 25 6374
imp 11090 89
all 11091
imp 11092 89
= 113 7227
imp 11094 89
all 11095
imp 11096 89
+ 7227 1
= 11098 5
imp 11099 89
all 11100
imp 11101 89
imp 11102 121
imp 11097 11103
spec 5833 6371 5834
spec 11104 59 11105
= 5 6371
spec 5681 6371 5682
= 1 6374
refl 6371
law 11110
subst 11109 6371 5 6397 11111
mp 11107 11108 11112
mp 11093 11106 11113
= 11098 148
imp 11115 89
all 11116
imp 11117 89
imp 229 11118
imp 8065 11119
= 147 7238
imp 11121 89
all 11122
imp 11123 89
imp 108 11124
imp 5882 11125
all 11126
= 1421 112
imp 11128 89
all 11129
imp 11130 89
* 364 17
+ 11132 1
= 11133 148
imp 11134 89
all 11135
imp 11136 89
imp 108 11137
imp 11131 11138
all 11139
all 11140
spec 157 5 1317
spec 11141 5 11142
spec 11127 51 11143
spec 11120 1 11144
mp 4289 11145 4291
mp 229 11146 1317
mp 11089 11114 11147
intro 11148
gen 11149
gen 11150
mp 260 11084 11151
intro 11152
+ 8987 1
= 11154 8985
imp 11155 89
all 11156
imp 11157 89
= 7105 18
imp 11159 89
all 11160
imp 11161 89
imp 11162 5830
all 11163
spec 166 5 1317
spec 11164 1 11165
spec 164 51 11166
= 169 8985
imp 11168 89
all 11169
imp 11170 89
= 11154 168
imp 11172 89
all 11173
imp 11174 89
+ 7390 1
= 11176 283
imp 11177 89
all 11178
imp 11179 89
= 11176 5
imp 11181 89
all 11182
imp 11183 89
imp 4354 11184
imp 11180 11185
+ 6551 1
= 11187 17
imp 11188 89
all 11189
imp 11190 89
= 11187 5
imp 11192 89
all 11193
imp 11194 89
imp 108 11195
imp 11191 11196
all 11197
spec 125 8985 1317
spec 11198 6 11199
spec 11186 9017 11200
= 8985 6
imp 8989 11184
spec 110 8985 1317
spec 11203 6 11204
subst 10816 6 6538 9006 10818
subst 8989 6538 6 11206 8986
mp 11202 11205 11207
mp 11175 11201 11208
= 7 8985
imp 11210 89
all 11211
imp 11212 89
= 665 168
imp 11214 89
all 11215
imp 11216 89
imp 186 4354
imp 11217 11218
spec 4363 193 4364
spec 11219 9017 11220
mp 173 11221 1317
= 193 9017
imp 9016 186
spec 110 193 1317
spec 11224 9017 11225
subst 9020 9017 216 9019 9034
subst 9016 216 9017 11227 9036
mp 11223 11226 11228
mp 11213 11222 11229
mp 11171 11209 11230
mp 11158 11167 11231
intro 11232
gen 11233
gen 11234
mp 253 11153 11235
intro 11236
= 6884 348
imp 11238 89
all 11239
imp 11240 89
* 112 64
= 11242 69
spec 11239 64 1317
* 127 7037
= 11245 1
* 238 5
* 7238 17
= 11248 8377
refl 11247
law 11250
subst 11249 238 17 1317 11251
= 1 11248
spec 7747 1 7748
spec 7273 5 11254
subst 11253 11247 11242 11255 11251
subst 11246 11247 69 11252 11256
mp 11243 11244 11257
intro 11258
mp 11241 1317 11259
intro 11260
gen 11261
mp 241 1317 11262
intro 11263
dne 11264
intro 11265
gen 11266
gen 11267
gen 11268
mp 250 11237 11269
intro 11270
+ 8549 1
= 11272 69
imp 11273 89
all 11274
imp 11275 89
= 216 8549
imp 11277 89
all 11278
imp 11279 89
= 11272 5
imp 11281 89
all 11282
imp 11283 89
imp 11284 229
imp 11280 11285
spec 2128 8549 2129
spec 11286 59 11287
= 51 8549
imp 2180 229
spec 110 51 1317
spec 11290 8549 11291
= 1 8549
refl 8549
law 11294
subst 11293 8549 51 8564 11295
mp 11289 11292 11296
mp 11280 11288 11297
= 11272 148
imp 11299 89
all 11300
imp 11301 89
imp 229 11302
imp 493 11303
= 5902 7238
imp 11305 89
all 11306
imp 11307 89
imp 108 11308
imp 359 11309
all 11310
spec 5917 5 5918
spec 11311 51 11312
spec 11304 1 11313
mp 225 11314 1317
mp 229 11315 1317
mp 11276 11298 11316
intro 11317
intro 11318
gen 11319
gen 11320
mp 237 11271 11321
intro 11322
imp 97 220
spec 175 0 1317
spec 11324 1 11325
mp 97 11326 2079
gen 11327
mp 221 11323 11328
intro 11329
spec 4363 1 4364
spec 8020 5 11331
spec 4689 1 4690
mp 108 11333 1317
mp 187 11334 1317
mp 186 11332 11335
mp 204 11336 1317
mp 4345 4346 11337
intro 11338
dne 11339
intro 11340
intro 11341
gen 11342
gen 11343
mp 215 11330 11344
intro 11345
mp 192 10549 1317
= 562 112
imp 11348 89
all 11349
imp 11350 89
spec 11349 1 1317
+ 561 5
= 11353 1
= 1 133
refl 135
law 11356
subst 11355 135 17 1317 11357
subst 6188 17 135 11358 6195
= 11353 128
+ 51 4097
+ 112 193
+ 127 6
= 1 11363
= 11363 1
+ 112 216
+ 127 6538
= 11367 1
+ 51 113
+ 51 3880
= 11370 216
spec 6776 1 6777
refl 11369
law 11373
subst 11371 113 4097 11372 11374
+ 127 216
+ 51 128
= 11376 11377
spec 6788 51 6789
spec 11378 1 11379
subst 11368 11369 11361 11375 11380
= 11363 128
refl 11362
law 11383
subst 11382 193 216 9036 11384
subst 11365 11366 11361 11381 11385
subst 11364 11362 11361 11386 11384
+ 7182 1
+ 6520 5
= 11389 1
+ 6520 1
= 11391 11377
spec 8424 112 8425
spec 11392 1 11393
subst 11390 11369 11361 11375 11394
= 11353 13
refl 665
law 11397
subst 11396 283 7182 7408 11398
subst 11354 11388 11361 11395 11399
subst 11354 11361 11362 11387 11400
subst 11360 193 5 9788 11401
subst 11354 135 17 11359 11402
mp 8015 11352 11403
intro 11404
mp 11351 1317 11405
intro 11406
gen 11407
mp 196 11347 11408
intro 11409
dne 11410
mp 8018 1317 11411
intro 11412
= 112 1
= 112 113
= 1 7394
refl 8992
law 11417
subst 11416 8992 17 9405 11418
subst 11415 0 1 10552 11419
subst 11414 25 5 1317 11420
mp 37 1317 11421
intro 11422
dne 11423
mp 8018 1317 11424
intro 11425
mp 192 11413 11426
intro 11427
dne 11428
mp 8018 1317 11429
intro 11430
gen 11431
mp 107 1317 11432
intro 11433
dne 11434
intro 11435
intro 11436
gen 11437
gen 11438
mp 211 11346 11439
intro 11440
imp 186 89
= 8 168
imp 11443 89
all 11444
imp 11445 89
imp 11442 11446
all 11447
imp 206 11448
all 11449
imp 97 89
imp 11451 720
all 11452
ind 206
mp 97 1317 2079
intro 11455
dne 11456
intro 11457
gen 11458
mp 11453 11454 11459
= 25 283
imp 11461 89
all 11462
imp 11463 89
spec 175 1 1317
spec 174 17 11465
imp 10936 363
spec 11467 1 1317
= 562 6
imp 11469 89
all 11470
imp 11471 89
imp 635 11472
spec 175 17 1317
spec 11473 1 11474
mp 121 11475 1317
subst 1429 193 5 9788 11476
mp 8018 1317 11477
intro 11478
mp 272 11468 11479
mp 264 11466 11480
subst 10932 193 5 9788 11481
mp 11464 1317 11482
intro 11483
gen 11484
mp 196 11347 11485
intro 11486
dne 11487
mp 11446 1317 11488
intro 11489
spec 97 6 1317
subst 10871 0 1 10552 11491
mp 11446 1317 11492
intro 11493
mp 192 11490 11494
intro 11495
dne 11496
intro 11497
gen 11498
intro 11499
gen 11500
mp 11450 11460 11501
mp 207 11441 11502
intro 11503
= 193 0
imp 11505 89
= 6 193
imp 11507 89
all 11508
imp 11509 89
imp 11506 11510
imp 198 11511
all 11512
= 0 0
imp 11514 89
= 0 193
imp 11516 89
all 11517
imp 11518 89
imp 11515 11519
ind 198
mp 11514 1317 3492
intro 11522
dne 11523
intro 11524
mp 11520 11521 11525
= 193 193
spec 11508 1 1317
refl 193
law 11529
mp 11527 11528 11530
intro 11531
intro 11532
intro 11533
gen 11534
mp 11513 11526 11535
mp 199 11504 11536
intro 11537
mp 186 11332 1317
spec 110 1 1317
spec 109 5 11540
subst 1874 5 1 1317 1876
mp 1334 11541 11542
mp 204 11539 11543
mp 4345 4346 11544
intro 11545
intro 11546
gen 11547
gen 11548
mp 190 11538 11549
intro 11550
nz 1
law 11552
+ 5 193
= 11554 8990
+ 1 6
= 11556 9022
= 6 0
imp 11557 11558
+ 1 168
= 11560 13
= 168 5
imp 11561 11562
all 11563
spec 46 193 1317
spec 11564 0 11565
spec 11559 5 11566
+ 17 6
= 11568 1
= 1 8992
refl 8990
law 11571
subst 11570 8990 5 8996 11572
subst 8968 5 8990 11573 1317
+ 17 6538
= 11575 1
+ 17 216
= 11577 8978
spec 6629 51 6630
spec 11578 1 11579
subst 11576 7874 8965 8976 11580
= 11568 25
refl 11554
law 11583
subst 11582 193 216 9036 11584
subst 11569 7873 8965 11581 11585
subst 11569 8965 7 9011 11586
subst 11569 7 8990 11574 11587
mp 11555 11567 11588
mp 11505 11553 11589
mp 89 1317 11590
intro 11591
gen 11592
mp 179 1317 11593
intro 11594
dne 11595
intro 11596
gen 11597
mp 182 11551 11598
intro 11599
spec 11215 1 1317
+ 283 5
= 11602 193
= 1 135
refl 25
law 11605
subst 11604 25 5 1317 11606
subst 1874 5 25 11607 1876
= 11602 1
+ 51 42
s 25
s 135
= 1 11612
= 11612 1
+ 42 51
+ 5 112
+ 11616 51
= 11617 1
+ 1 8969
spec 7875 17 7877
+ 1 8987
+ 5 7390
= 11622 8
refl 11621
law 11624
subst 11623 8987 8969 9400 11625
+ 11616 1
= 11627 6627
spec 22 17 6320
spec 11628 51 11629
subst 11618 11621 11619 11626 11630
subst 11618 11619 11610 11620 11631
s 42
= 1 11617
+ 42 0
s 11635
+ 11616 0
s 11637
= 11638 193
add0 42
law 11640
refl 11636
law 11642
subst 11639 11635 42 11641 11643
addS 42 0
law 11645
subst 11618 11636 11633 11644 11646
refl 11615
law 11648
subst 11634 11615 11633 11647 11649
= 11612 193
spec 4098 1 4099
refl 11611
law 11653
subst 11651 25 42 11652 11654
subst 11614 11633 11615 11650 11655
subst 11614 11615 11610 11632 11656
subst 11613 11611 11610 11657 11654
+ 7182 5
= 11659 1
+ 51 135
= 11661 216
refl 8978
law 11663
subst 11662 25 42 11652 11664
= 11388 11369
spec 8424 17 8425
spec 11666 1 11667
subst 11660 8978 11610 11665 11668
= 11602 13
refl 169
law 11671
subst 11670 168 8969 9415 11672
subst 11609 8977 11610 11669 11673
subst 11609 11610 11611 11658 11674
subst 11603 25 5 11608 11675
mp 170 11601 11676
intro 11677
mp 11217 1317 11678
intro 11679
gen 11680
mp 107 1317 11681
intro 11682
dne 11683
intro 11684
gen 11685
gen 11686
mp 176 11600 11687
intro 11688
spec 130 1 1317
+ 113 5
= 11691 18
= 7105 113
= 3880 112
imp 11693 11694
= 3731 8
= 3730 5
imp 11696 11697
all 11698
spec 40 113 1317
spec 11699 17 11700
spec 11695 5 11701
+ 3880 17
= 11703 1
+ 1 11616
+ 133 5
= 1 11706
= 11706 1
+ 17 127
+ 11709 5
= 11710 1
+ 5 4097
spec 32 112 6645
+ 17 3880
= 11714 25
refl 6627
law 11716
subst 11715 113 4097 11372 11717
+ 11709 1
+ 17 128
= 11719 11720
spec 6277 112 6278
spec 11721 1 11722
subst 11711 6627 11712 11718 11723
subst 11711 11712 11705 11713 11724
= 11706 13
spec 6776 5 6777
refl 159
law 11728
subst 11726 135 11616 11727 11729
subst 11708 11627 11705 11725 11730
subst 11707 159 11705 11731 11729
+ 4097 5
+ 5 127
+ 11734 17
= 11735 1
+ 1 135
+ 5 133
= 11738 8
refl 11737
law 11740
subst 11739 135 11616 11727 11741
+ 11734 1
= 11743 6797
spec 22 112 6320
spec 11744 5 11745
subst 11736 11737 11705 11742 11746
= 11703 42
refl 11691
law 11749
subst 11748 113 4097 11372 11750
subst 11704 11733 11705 11747 11751
subst 11704 11705 159 11732 11752
subst 11704 159 18 1317 11753
mp 11692 11702 11754
mp 114 11690 11755
intro 11756
mp 132 1317 11757
intro 11758
gen 11759
mp 162 1317 11760
intro 11761
dne 11762
intro 11763
gen 11764
gen 11765
gen 11766
mp 167 11689 11767
intro 11768
* 364 112
+ 11770 1
= 11771 146
imp 11772 89
all 11773
imp 11774 89
* 512 127
+ 11776 1
= 11777 11770
imp 11778 89
all 11779
imp 11780 89
+ 7013 6884
+ 11770 11782
= 11783 146
spec 11779 11782 1317
+ 7038 64
+ 11776 11786
= 11787 7531
= 1 6157
refl 475
law 11790
subst 11789 475 127 1317 11791
subst 1966 127 475 11792 1968
* 6157 5
+ 7038 11794
+ 11776 11795
* 6157 1
= 11796 11797
= 1 3880
refl 113
law 11800
subst 11799 113 17 1317 11801
subst 6188 17 113 11802 6195
= 11796 1
+ 7013 7153
+ 6201 11805
+ 64 11806
* 475 113
* 6157 3880
= 1 11809
= 11809 1
+ 5 364
* 11812 4097
+ 17 512
* 11814 11734
= 11815 1
+ 64 7013
+ 6201 7153
+ 11817 11818
+ 7037 7038
* 127 512
+ 6220 11821
+ 11820 11822
= 11823 1
+ 7013 11818
+ 64 11825
+ 7038 11822
+ 7037 11827
= 11828 7056
+ 7038 6247
+ 6220 8409
= 11830 11831
spec 9459 6201 9460
spec 11832 7153 11833
refl 11826
law 11835
subst 11829 11825 11806 11834 11836
+ 11820 1
+ 7037 8409
= 11838 11839
spec 7173 7013 7174
spec 11840 11818 11841
subst 11824 11826 11807 11837 11842
* 5 4097
* 364 4097
+ 11844 11845
* 17 11734
* 512 11734
+ 11847 11848
= 11849 1
+ 11817 11845
+ 11820 11848
= 11852 11838
= 11848 1
+ 6535 11770
+ 6857 11776
= 11856 1
+ 6201 11770
+ 6220 11776
= 11859 6247
spec 6864 112 6865
refl 11858
law 11862
subst 11860 11770 7153 11861 11863
+ 1 11776
= 11856 11865
refl 11855
law 11867
subst 11866 6535 6201 6866 11868
subst 11857 11858 11818 11864 11869
* 512 8
+ 6857 6863
= 11871 11872
* 519 8
* 519 5
+ 11875 9603
= 11874 11876
all 11877
spec 74 364 1317
spec 11878 1 11879
spec 11873 112 11880
subst 11854 11855 11818 11870 11881
refl 11851
law 11883
subst 11853 11845 11818 11882 11884
+ 1 11848
= 11849 11886
= 11847 1
+ 59 7013
+ 69 7038
= 11890 9280
refl 11889
law 11892
subst 11891 59 64 8469 11893
spec 6388 1 6389
spec 72 112 11895
subst 11888 11889 11817 11894 11896
refl 11846
law 11898
subst 11887 11844 11817 11897 11899
subst 11850 11851 11819 11885 11900
* 11814 1
+ 70 6863
= 11902 11903
* 135 1
+ 238 59
= 11905 11906
all 11907
spec 80 5 1317
spec 11908 364 11909
spec 11904 4097 11910
subst 11816 11846 11819 11901 11911
subst 11816 11819 11807 11843 11912
* 11812 113
* 11814 3880
= 11915 11902
refl 11914
law 11917
subst 11916 113 4097 11372 11918
* 1 3880
= 11809 11920
spec 6482 5 6483
refl 11808
law 11923
subst 11921 475 11812 11922 11924
subst 11811 11914 11813 11919 11925
subst 11811 11813 11807 11913 11926
subst 11810 11808 11807 11927 11924
+ 6201 7013
+ 64 11929
+ 7153 11930
+ 6220 7038
+ 7037 11932
+ 11821 11933
= 11934 1
+ 7153 11929
+ 64 11936
+ 11821 11932
+ 7037 11938
= 11939 7056
= 11938 1
+ 7153 7013
+ 6201 11942
+ 11821 7038
+ 6220 11944
= 11945 6247
+ 11821 1
+ 1 11821
= 11947 11948
spec 15 7153 1317
spec 11949 7013 11950
refl 11943
law 11952
subst 11946 11942 11805 11951 11953
+ 11821 6247
+ 6220 11947
= 11955 11956
* 364 519
+ 11958 8
+ 11958 1
+ 5 11960
= 11959 11961
all 11962
spec 34 7153 1317
spec 11963 6201 11964
spec 11957 7013 11965
subst 11941 11943 11806 11954 11966
refl 11937
law 11968
subst 11940 11936 11806 11967 11969
+ 11821 7056
+ 7037 11947
= 11971 11972
spec 11963 64 11964
spec 11973 11929 11974
subst 11935 11937 11807 11970 11975
* 475 1
+ 7013 11977
+ 7153 11978
+ 11821 11795
= 11980 11947
= 11795 1
+ 64 6201
+ 7013 11983
+ 7037 6220
+ 7038 11985
= 11986 1
+ 7013 6201
+ 64 11988
+ 7038 6220
+ 7037 11990
= 11991 7056
spec 9281 6201 9282
refl 11989
law 11994
subst 11992 11988 11929 11993 11995
+ 7038 7056
= 11997 11839
spec 9459 64 9460
spec 11998 6201 11999
subst 11987 11989 11930 11996 12000
= 11795 8409
= 11794 1
* 11812 1
* 11814 5
= 12005 1
+ 59 6535
+ 69 6857
= 12008 1
+ 64 6535
+ 7037 6857
= 12011 7056
refl 12010
law 12013
subst 12012 6535 6201 6866 12014
= 12008 6870
refl 12007
law 12017
subst 12016 59 64 8469 12018
subst 12009 12010 11983 12015 12019
spec 11904 1 11910
subst 12006 12007 11983 12020 12021
= 11794 64
refl 11977
law 12024
subst 12023 475 11812 11922 12025
subst 12003 12004 11983 12022 12026
refl 11978
law 12028
subst 12002 11977 11983 12027 12029
subst 11982 11984 11930 12001 12030
refl 11979
law 12032
subst 11981 11978 11930 12031 12033
+ 1 11795
= 11796 12035
+ 11770 11978
refl 12037
law 12038
subst 12036 11770 7153 11861 12039
subst 11804 11979 11931 12034 12040
subst 11804 11931 11807 11976 12041
subst 11804 11807 11808 11928 12042
subst 11798 113 17 11803 12043
subst 11788 475 127 11793 12044
mp 11784 11785 12045
intro 12046
mp 11781 1317 12047
intro 12048
gen 12049
mp 116 1317 12050
intro 12051
dne 12052
mp 11775 1317 12053
intro 12054
gen 12055
mp 131 1317 12056
intro 12057
dne 12058
intro 12059
intro 12060
gen 12061
gen 12062
gen 12063
gen 12064
mp 158 11769 12065
intro 12066
+ 364 112
+ 12068 1
= 12069 133
imp 12070 89
all 12071
imp 12072 89
+ 512 127
+ 12074 1
= 12075 12068
imp 12076 89
all 12077
imp 12078 89
+ 12068 8
= 12080 133
spec 12077 8 1317
+ 12074 18
= 12083 4097
+ 6157 1
= 12083 12085
= 12083 1
+ 112 364
+ 5 12088
+ 1 12089
+ 475 113
+ 6157 3880
= 1 12092
= 12092 1
+ 11812 4097
+ 11814 11734
= 12096 1
+ 1 12088
+ 5 12098
spec 32 12088 6645
+ 364 4097
+ 5 12101
+ 512 11734
+ 17 12103
= 12104 25
= 12103 1
+ 1 12068
+ 5 12074
= 12108 8
spec 6482 112 6483
refl 12107
law 12111
subst 12109 12068 12088 12110 12112
+ 512 8
+ 5 3802
= 12114 12115
+ 519 8
+ 5 3817
= 12117 12118
all 12119
spec 34 364 1317
spec 12120 1 12121
spec 12116 112 12122
subst 12106 12107 12098 12113 12123
refl 12102
law 12125
subst 12105 12101 12098 12124 12126
+ 11814 1
+ 17 3802
= 12128 12129
spec 6277 364 6278
spec 12130 4097 12131
subst 12097 12102 12099 12127 12132
subst 12097 12099 12090 12100 12133
+ 11812 113
+ 11814 3880
= 12136 12128
refl 12135
law 12138
subst 12137 113 4097 11372 12139
+ 1 3880
= 12092 12141
refl 12091
law 12143
subst 12142 475 11812 11922 12144
subst 12094 12135 12095 12140 12145
subst 12094 12095 12090 12134 12146
subst 12093 12091 12090 12147 12144
+ 12088 13
+ 127 512
+ 12150 6329
= 12151 1
+ 1 11812
+ 112 12153
+ 5 11814
+ 127 12155
= 12156 1
+ 112 11812
+ 1 12158
+ 127 11814
+ 5 12160
= 12161 8
+ 127 25
= 12163 11720
spec 6788 5 6789
spec 12164 364 12165
refl 12159
law 12167
subst 12162 12158 12089 12166 12168
spec 6798 11812 6799
subst 12157 12159 12090 12169 12170
+ 364 13
+ 112 12172
+ 512 6329
+ 127 12174
= 12175 128
= 12174 1
+ 1 475
+ 5 6157
= 12179 8
refl 12178
law 12181
subst 12180 475 11812 11922 12182
spec 12116 5 12122
subst 12177 12178 12153 12183 12184
refl 12173
law 12186
subst 12176 12172 12153 12185 12187
+ 12150 1
+ 127 3802
= 12189 12190
+ 475 1
= 12192 6785
all 12193
spec 23 112 1317
spec 12194 364 12195
spec 12191 13 12196
subst 12152 12173 12154 12188 12197
subst 12152 12154 12090 12171 12198
+ 12088 8
+ 12150 18
= 12201 12189
refl 12200
law 12203
subst 12202 8 13 6587 12204
+ 1 18
= 12083 12206
refl 12080
law 12208
subst 12207 12068 12088 12110 12209
subst 12087 12200 12149 12205 12210
subst 12087 12149 12090 12199 12211
subst 12087 12090 12091 12148 12212
subst 12086 113 17 11803 12213
subst 12084 475 127 11793 12214
mp 12081 12082 12215
intro 12216
mp 12079 1317 12217
intro 12218
gen 12219
mp 116 1317 12220
intro 12221
dne 12222
mp 12073 1317 12223
intro 12224
gen 12225
mp 131 1317 12226
intro 12227
dne 12228
intro 12229
intro 12230
gen 12231
gen 12232
gen 12233
gen 12234
mp 145 12067 12235
intro 12236
= 6796 17
spec 11129 8 1317
+ 364 18
= 12240 1
= 12240 13
= 1 3730
subst 12243 3880 112 1317 3887
subst 1962 112 3880 12244 1964
+ 1 11734
+ 3730 5
= 1 12247
= 12247 1
+ 4094 5
= 12250 1
+ 5 5126
spec 32 127 6645
+ 17 475
= 12254 25
spec 6552 1 6553
refl 6797
law 12257
subst 12255 128 5126 12256 12258
+ 4094 1
+ 17 1421
= 12260 12261
spec 6277 127 6278
spec 12262 1 12263
subst 12251 6797 12252 12259 12264
subst 12251 12252 12246 12253 12265
= 12247 13
spec 6552 5 6553
refl 7105
law 12269
subst 12267 3880 11734 12268 12270
subst 12249 11743 12246 12266 12271
subst 12248 7105 12246 12272 12270
+ 127 13
+ 364 6329
= 12275 1
+ 5 3730
= 12277 8
refl 12141
law 12279
subst 12278 3880 11734 12268 12280
all 12116
spec 34 127 1317
spec 12282 1 12283
spec 6787 5 12284
subst 12276 12141 12246 12281 12285
= 12240 1421
refl 6796
law 12288
subst 12287 8 13 6587 12289
subst 12241 12274 12246 12286 12290
subst 12241 12246 7105 12273 12291
subst 12242 3880 112 12245 12292
subst 12241 113 17 11803 12293
mp 12238 12239 12294
intro 12295
mp 11131 1317 12296
intro 12297
gen 12298
mp 116 1317 12299
intro 12300
dne 12301
mp 5830 1317 12302
intro 12303
gen 12304
mp 116 1317 12305
intro 12306
dne 12307
intro 12308
intro 12309
gen 12310
gen 12311
gen 12312
mp 126 12237 12313
intro 12314
= 8990 1
spec 106 0 1317
= 8992 1
subst 12318 5 1 1317 8996
mp 12316 12317 12319
intro 12320
intro 12321
gen 12322
gen 12323
mp 111 12315 12324
intro 12325
= 9017 193
spec 100 51 1317
= 1 6
subst 12329 193 216 9036 11530
subst 9021 216 193 12330 9019
mp 12327 12328 12331
intro 12332
gen 12333
mp 103 12326 12334
intro 12335
spec 95 1 1317
spec 3 1 1317
mp 3 12337 12338
intro 12339
gen 12340
mp 98 12336 12341
intro 12342
= 9022 1
spec 90 0 1317
mp 12344 12345 9026
intro 12346
gen 12347
mp 93 12343 12348
intro 12349
* 69 193
* 5 193
* 17 12352
= 12351 12353
imp 84 12354
all 12355
* 59 0
* 1 0
* 5 12358
= 12357 12359
ind 84
* 69 0
= 12362 1
* 5 0
* 17 0
= 12365 70
= 1 12364
mul0 1
law 12368
refl 12358
law 12370
subst 12367 12358 0 12369 12371
refl 12364
law 12373
subst 12366 0 12358 12372 12374
= 1 12365
mul0 5
law 12377
subst 12376 12364 0 12378 12374
subst 1868 12364 12359 12375 12379
mul0 59
law 12381
subst 12363 0 12359 12380 12382
mp 12360 12361 12383
* 348 6
= 12385 1
+ 82 69
* 348 5
+ 12388 348
= 12389 1
+ 83 69
+ 9710 348
= 12392 1
+ 59 5
* 17 12394
+ 69 17
* 112 12396
= 12397 238
* 17 6
= 1 12399
mulS 5 1
law 12401
refl 12352
law 12403
subst 12400 12352 12394 12402 12404
refl 12395
law 12406
subst 12398 12394 12352 12405 12407
= 1 12397
+ 69 1
* 112 12410
+ 9710 238
= 12411 12412
spec 7241 59 7242
spec 12413 5 12414
subst 12409 12395 12391 12415 12407
subst 12393 12395 12353 12408 12416
= 12389 8774
refl 12387
law 12419
subst 12418 82 83 1317 12420
subst 12390 12391 12353 12417 12421
mulS 69 1
law 12423
subst 12386 12387 12353 12422 12424
intro 12425
gen 12426
mp 12356 12384 12427
gen 12428
gen 12429
mp 87 12350 12430
intro 12431
+ 112 17
* 12433 5
= 12434 1
* 1 18
* 5 12433
= 12437 1
+ 8377 64
+ 7013 7037
= 12440 1
+ 70 64
+ 148 7037
+ 148 1
= 12443 12444
spec 66 1 1317
spec 65 5 12446
refl 12442
law 12448
subst 12445 64 59 12447 12449
+ 1 7037
= 12440 12451
spec 65 17 12446
refl 12439
law 12454
subst 12452 8377 70 12453 12455
subst 12441 12442 77 12450 12456
* 5 113
+ 7013 59
= 12458 12459
spec 73 17 6425
spec 12460 5 12461
subst 12438 12439 77 12457 12462
* 12433 1
* 1 12433
= 12464 12465
spec 66 18 1317
spec 12466 1 12467
subst 12435 12436 77 12463 12468
gen 12469
gen 12470
gen 12471
mp 81 12432 12472
intro 12473
* 17 11554
* 17 193
+ 69 12476
= 12475 12477
imp 72 12478
all 12479
* 5 9022
+ 59 12364
= 12481 12482
ind 72
* 17 8990
= 12485 1
= 69 1
+ 59 0
+ 69 0
= 12489 12410
refl 12488
law 12491
subst 12490 0 12364 12379 12492
= 1 12489
add0 59
law 12495
subst 12494 12488 59 12496 12492
subst 12487 12488 12482 12493 12497
= 12485 70
refl 12481
law 12500
subst 12499 9022 1 9026 12501
subst 12486 59 12482 12498 12502
mp 12483 12484 12503
* 112 11568
= 12505 1
* 17 9
s 18
* 112 12508
= 12509 1
+ 68 17
* 112 18
+ 12512 112
= 12513 1
+ 71 17
+ 348 148
+ 12516 112
= 12517 1
+ 70 17
+ 69 12519
+ 148 112
+ 348 12521
+ 348 1
= 12522 12523
* 112 6
= 1 12525
mulS 17 1
law 12527
refl 12476
law 12529
subst 12526 12476 12519 12528 12530
refl 12520
law 12532
subst 12524 12519 12476 12531 12533
+ 12516 1
+ 348 12444
= 12535 12536
+ 7008 5
+ 12538 1
+ 7008 8
= 12539 12540
all 12541
spec 23 69 1317
spec 12542 70 12543
spec 12537 17 12544
subst 12518 12520 12477 12534 12545
= 12513 4097
refl 12511
law 12548
subst 12547 68 71 1317 12549
subst 12514 12515 12477 12546 12550
mulS 17 8
law 12552
subst 12510 12511 12477 12551 12553
= 12505 238
addS 5 1
law 12556
refl 12475
law 12558
subst 12555 11554 9 12557 12559
subst 12506 12507 12477 12554 12560
intro 12561
gen 12562
mp 12480 12504 12563
gen 12564
gen 12565
mp 75 12474 12566
intro 12567
= 12352 10572
imp 65 12569
all 12570
= 12358 48
ind 65
= 12364 1
* 0 5
= 1 12575
spec 49 1 1317
refl 48
law 12578
subst 12576 48 0 12577 12579
subst 12574 0 48 12580 12369
mp 12572 12573 12581
= 12399 1
= 12396 1
+ 64 5
* 6 17
= 1 12586
spec 62 1 1317
spec 61 5 12588
refl 10572
law 12590
subst 12587 10572 12585 12589 12591
= 12396 42
refl 12394
law 12594
subst 12593 59 64 1317 12595
subst 12584 12585 10572 12592 12596
subst 12583 12394 10572 12597 12402
intro 12598
gen 12599
mp 12571 12582 12600
gen 12601
mp 67 12568 12602
intro 12603
* 6 193
+ 12352 193
= 12605 12606
imp 61 12607
all 12608
+ 12358 0
= 10696 12610
ind 61
= 10700 1
+ 12364 0
= 1 12614
add0 12358
law 12616
refl 12610
law 12618
subst 12615 12610 12358 12617 12619
subst 1868 12358 12610 12620 12372
subst 12613 0 12610 12621 10704
mp 12611 12612 12622
* 168 6
= 12624 1
+ 9245 168
= 12626 1
+ 60 6
+ 69 5
+ 12629 168
= 12630 1
+ 60 5
s 12632
+ 12629 17
s 12634
= 12635 1
+ 12394 1
s 12637
+ 12396 5
s 12639
= 12640 1
+ 12394 193
+ 12396 6
= 12643 11556
refl 12642
law 12645
subst 12644 12394 12352 12405 12646
= 1 12643
addS 12394 1
law 12649
subst 12648 12642 12638 12650 12646
subst 12641 12642 12606 12647 12651
= 12635 193
+ 12629 1
+ 12410 5
= 12654 12655
+ 445 1
+ 12523 5
= 12657 12658
all 12659
spec 29 59 1317
spec 12660 1 12661
spec 12656 5 12662
refl 12633
law 12664
subst 12653 12632 12637 12663 12665
subst 12636 12638 12606 12652 12666
addS 60 5
law 12668
subst 12631 12633 12606 12667 12669
= 12626 11560
subst 12671 58 60 1317 10825
subst 12627 12628 12606 12670 12672
mulS 6 1
law 12674
subst 12625 10823 12606 12673 12675
intro 12676
gen 12677
mp 12609 12623 12678
gen 12679
mp 63 12604 12680
intro 12681
* 51 193
= 12683 193
imp 56 12684
all 12685
* 51 0
= 12687 0
ind 56
mul0 51
law 12690
mp 12688 12689 12691
* 51 6
= 12693 1
+ 55 51
+ 6846 51
= 12696 1
+ 55 0
s 12698
+ 6846 0
s 12700
= 12701 1
s 55
s 6846
= 12704 193
refl 12703
law 12706
subst 12705 55 1 1317 12707
= 12701 193
add0 55
law 12710
refl 12699
law 12712
subst 12709 12698 55 12711 12713
subst 12702 12703 193 12708 12714
addS 55 0
law 12716
subst 12697 12699 193 12715 12717
mulS 51 1
law 12719
subst 12694 12695 193 12718 12720
intro 12721
gen 12722
mp 12686 12692 12723
mp 57 12682 12724
intro 12725
= 6371 1
+ 12358 1
+ 12364 5
= 12729 1
= 12729 13
refl 12728
law 12732
subst 12731 12358 0 12369 12733
subst 12730 2 1 12338 12734
mulS 1 0
law 12736
subst 12727 12728 1 12735 12737
gen 12738
mp 54 12726 12739
intro 12740
* 0 193
= 12742 0
imp 49 12743
all 12744
* 0 0
= 12746 0
ind 49
mul0 0
law 12749
mp 12747 12748 12750
* 0 6
= 12752 1
+ 48 0
+ 12575 0
= 12755 1
add0 48
law 12757
subst 12756 48 0 1317 12758
mulS 0 1
law 12760
subst 12753 12754 0 12759 12761
intro 12762
gen 12763
mp 12745 12751 12764
mp 50 12741 12765
intro 12766
= 113 25
imp 12768 5123
= 128 8
= 127 5
imp 12770 12771
all 12772
spec 40 17 1317
spec 12773 5 12774
spec 12769 1 12775
= 135 1
= 11616 1
spec 14 5 9018
subst 12778 13 8 12779 1317
subst 12777 42 8 12780 11652
mp 36 12776 12781
intro 12782
gen 12783
gen 12784
gen 12785
mp 47 12767 12786
intro 12787
+ 17 193
= 12789 11554
imp 12790 37
imp 38 12791
all 12792
= 8990 9022
imp 12794 104
ind 38
subst 12318 9022 1 9026 1317
subst 1452 8990 1 12797 11573
intro 12798
mp 12795 12796 12799
= 11611 9
inj 25 8
law 12802
+ 112 6
= 12804 1
subst 12805 11554 9 12557 1317
= 1 12804
addS 17 1
law 12808
refl 12789
law 12810
subst 12807 12789 11611 12809 12811
subst 11614 12789 9 12806 12812
mp 12801 12803 12813
mp 36 1317 12814
intro 12815
intro 12816
gen 12817
mp 12793 12800 12818
gen 12819
gen 12820
mp 41 12788 12821
intro 12822
+ 112 18
= 12824 1
+ 12433 5
= 12826 1
+ 6329 1
+ 17 112
+ 12829 1
= 12830 7083
spec 6277 17 6278
spec 12831 1 12832
= 12826 13
spec 4098 5 4099
refl 19
law 12836
subst 12834 18 6329 12835 12837
subst 12827 12828 31 12833 12838
= 1 12826
+ 12433 1
= 12841 7082
spec 7107 5 7108
spec 12842 1 12843
subst 12840 19 20 12844 12837
subst 12825 19 31 12839 12845
gen 12846
gen 12847
gen 12848
mp 35 12823 12849
intro 12850
+ 17 13
+ 135 17
= 1 12853
spec 7107 1 7108
spec 6276 5 12855
refl 26
law 12857
subst 12854 26 12852 12856 12858
= 12824 113
refl 20
law 12861
subst 12860 8 13 6587 12862
subst 12825 12852 26 12859 12863
subst 12827 20 26 12864 12844
gen 12865
gen 12866
gen 12867
mp 30 12851 12868
intro 12869
+ 18 193
+ 17 11554
= 12871 12872
imp 21 12873
all 12874
+ 8 0
+ 5 9022
= 12876 12877
ind 21
+ 18 0
= 12880 1
= 18 25
= 1 8990
refl 9022
law 12884
subst 12883 9022 1 9026 12885
refl 8
law 12887
subst 12882 1 9022 12886 12888
add0 8
law 12890
subst 12881 8 12877 12889 12891
mp 12878 12879 12892
+ 12433 6
= 12894 1
s 19
s 12826
= 12897 1
s 20
s 12824
= 12900 1
+ 17 9
+ 112 12508
= 12903 113
= 1 11568
subst 12905 11554 9 12557 11584
refl 12902
law 12907
subst 12904 9 11554 12906 12908
= 1 12903
addS 17 8
law 12911
subst 12910 12902 12899 12912 12908
subst 12901 12902 12872 12909 12913
= 12897 193
refl 12896
law 12916
subst 12915 19 20 1317 12917
subst 12898 12899 12872 12914 12918
addS 18 1
law 12920
subst 12895 12896 12872 12919 12921
intro 12922
gen 12923
mp 12875 12893 12924
gen 12925
gen 12926
mp 24 12870 12927
intro 12928
= 11554 8960
imp 14 12930
all 12931
= 9022 2
ind 14
+ 0 5
= 1 12935
refl 2
law 12937
subst 12936 2 1 12338 12938
subst 12316 1 2 12939 9026
mp 12933 12934 12940
= 12508 1
s 13
= 1 8963
spec 11 1 1317
spec 10 5 12945
subst 12944 8960 12943 12946 9038
= 12508 193
refl 9
law 12949
subst 12948 8 13 1317 12950
subst 12942 12943 8960 12947 12951
subst 11569 9 8960 12952 12557
intro 12953
gen 12954
mp 12932 12941 12955
gen 12956
mp 16 12929 12957
intro 12958
+ 6 193
s 11554
= 12960 12961
imp 10 12962
all 12963
+ 193 0
= 12965 9023
ind 10
+ 6 0
= 12968 1
subst 11507 1 9022 12886 11530
add0 193
law 12971
subst 12969 193 9023 12970 12972
mp 12966 12967 12973
+ 168 6
= 12975 1
s 7
s 8966
= 12978 1
s 9
s 12508
= 12981 193
refl 12980
law 12983
subst 12982 9 11554 12906 12984
= 12978 193
refl 12977
law 12987
subst 12986 7 9 1317 12988
subst 12979 12980 12961 12985 12989
addS 6 1
law 12991
subst 12976 12977 12961 12990 12992
intro 12993
gen 12994
mp 12964 12974 12995
gen 12996
mp 12 12959 12997
intro 12998
+ 0 193
= 13000 193
imp 3 13001
all 13002
+ 0 0
= 13004 0
ind 3
add0 0
law 13007
mp 13005 13006 13008
+ 0 6
= 13010 1
s 2
s 12935
= 13013 193
refl 13012
law 13015
subst 13014 2 1 1317 13016
addS 0 1
law 13018
subst 13011 13012 193 13017 13019
intro 13020
gen 13021
mp 13003 13009 13022
mp 4 12999 13023"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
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
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n9 + n10) = (Nat.succ 0)) → False)) → False))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))) → (((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n7) → False)) → False))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7))))) → (((∀ n6 : Nat, (((n5 + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → ((n7 = n8) → False))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7)))))) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9))))) → (((∀ n8 : Nat, (((n5 + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n10)) → False)) → False) → False)) → False) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False))))))) → (((∀ n9 : Nat, (((n5 + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)) → False)) → False) → False)) → False) → ((n10 = n11) → False))))))) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n7) → False)) → False)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = 0)) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, ((n9 + n10) = (Nat.succ 0))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))) → ((∃ n8 : Nat, ((n7 + n8) = n6)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n7)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)))) → (n8 = n9)))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (∃ n8 : Nat, (((Nat.succ 0) + n8) = n7)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → (n6 = n7))))) → ((∃ n6 : Nat, ((n5 + n6) = n4)) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n5)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → ((n7 = n8) → False))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)))) → (n6 = n7)))))) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n4))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)))) → (n8 = n9))))) → ((∃ n8 : Nat, ((n5 + n8) = n4)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n10)))) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n9)))) → (n8 = n9)))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)))) → (n6 = n7)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = n10)))))))) → ((∃ n9 : Nat, ((n5 + n9) = n4)) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)))) → ((n10 = n11) → False))))))) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n5)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n7)))))))))))))))))))))) :=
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
