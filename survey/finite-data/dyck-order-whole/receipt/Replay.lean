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
= 3 590
imp 670 10
all 671
imp 672 10
+ 595 0
= 40 674
imp 675 10
all 676
imp 677 10
imp 678 10
imp 673 679
imp 680 10
* 5 33
s 682
= 25 683
imp 684 10
all 685
imp 686 10
* 2 683
+ 688 14
= 40 689
imp 690 10
all 691
imp 692 10
imp 693 10
imp 687 694
imp 695 10
* 5 106
s 697
= 32 698
imp 699 10
all 700
imp 701 10
* 2 698
+ 703 6
= 26 704
imp 705 10
all 706
imp 707 10
imp 708 10
imp 702 709
imp 710 10
= 3 33
imp 712 10
all 713
imp 714 10
= 25 443
imp 716 10
all 717
imp 718 10
+ 448 14
= 127 720
imp 721 10
all 722
imp 723 10
imp 724 10
imp 719 725
imp 726 10
= 32 458
imp 728 10
all 729
imp 730 10
+ 463 6
= 166 732
imp 733 10
all 734
imp 735 10
imp 736 10
imp 731 737
imp 738 10
+ 0 6
s 740
+ 741 2
s 5
* 743 127
s 744
= 742 745
imp 746 10
all 747
imp 748 10
* 2 745
+ 750 740
= 156 751
imp 752 10
all 753
imp 754 10
imp 755 10
imp 749 756
imp 757 10
+ 14 6
s 759
+ 760 2
* 743 166
s 762
= 761 763
imp 764 10
all 765
imp 766 10
* 2 763
+ 768 759
= 120 769
imp 770 10
all 771
imp 772 10
imp 773 10
imp 767 774
imp 775 10
imp 776 10
imp 758 777
imp 778 10
imp 779 10
all 780
imp 781 10
imp 739 782
imp 727 783
imp 715 784
all 785
all 786
all 787
+ 14 2
= 6 789
imp 788 790
imp 711 791
imp 696 792
imp 399 793
imp 681 794
all 795
all 796
all 797
all 798
all 799
all 800
all 801
all 802
+ 759 83
= 804 2
= 3 6
imp 806 10
all 807
imp 808 10
= 25 6
imp 810 10
all 811
imp 812 10
imp 813 10
imp 809 814
imp 815 10
imp 805 816
all 817
all 818
all 819
= 25 101
imp 821 10
all 822
imp 823 10
+ 107 14
= 106 825
imp 826 10
all 827
imp 828 10
imp 829 10
imp 824 830
imp 831 10
= 25 183
imp 833 10
all 834
imp 835 10
+ 188 14
= 40 837
imp 838 10
all 839
imp 840 10
imp 841 10
imp 836 842
imp 843 10
imp 279 578
imp 844 845
imp 149 846
all 847
all 848
all 849
imp 850 578
imp 355 851
imp 832 852
all 853
all 854
all 855
all 856
all 857
= 137 82
imp 859 10
all 860
imp 861 10
imp 862 647
all 863
= 3 4
imp 865 10
all 866
imp 867 10
imp 321 10
imp 559 869
imp 498 870
imp 868 871
all 872
all 873
all 874
= 25 216
imp 876 10
all 877
imp 878 10
+ 221 14
= 40 880
imp 881 10
all 882
imp 883 10
imp 884 10
imp 879 885
imp 886 10
* 197 106
s 888
= 32 889
imp 890 10
all 891
imp 892 10
* 2 889
+ 894 6
= 26 895
imp 896 10
all 897
imp 898 10
imp 899 10
imp 893 900
imp 901 10
imp 902 321
imp 887 903
imp 868 904
all 905
all 906
= 84 6
imp 908 10
all 909
imp 910 10
imp 588 911
imp 907 912
imp 875 913
imp 578 914
imp 584 915
imp 569 916
imp 523 917
imp 437 918
imp 414 919
imp 399 920
all 921
all 922
all 923
all 924
all 925
all 926
all 927
all 928
imp 711 321
imp 696 930
all 931
all 932
= 32 14
imp 934 10
all 935
imp 936 10
imp 588 937
imp 907 938
imp 875 939
imp 578 940
imp 933 941
all 942
all 943
all 944
all 945
all 946
all 947
s 26
* 949 166
s 950
= 25 951
imp 952 10
all 953
imp 954 10
* 2 951
+ 956 14
= 120 957
imp 958 10
all 959
imp 960 10
imp 961 10
imp 955 962
imp 963 10
* 949 33
s 965
= 32 966
imp 967 10
all 968
imp 969 10
* 2 966
+ 971 6
= 40 972
imp 973 10
all 974
imp 975 10
imp 976 10
imp 970 977
imp 978 10
imp 979 321
imp 964 980
all 981
all 982
= 570 4
imp 984 10
all 985
imp 986 10
* 197 120
s 988
= 25 989
imp 990 10
all 991
imp 992 10
* 2 989
+ 994 14
= 127 995
imp 996 10
all 997
imp 998 10
imp 999 10
imp 993 1000
imp 1001 10
= 32 485
imp 1003 10
all 1004
imp 1005 10
+ 490 6
= 166 1007
imp 1008 10
all 1009
imp 1010 10
imp 1011 10
imp 1006 1012
imp 1013 10
imp 1014 869
imp 1002 1015
imp 149 1016
all 1017
all 1018
all 1019
+ 290 2
= 1021 26
imp 1022 10
all 1023
imp 1024 10
s 290
* 1026 166
s 1027
= 25 1028
imp 1029 10
all 1030
imp 1031 10
* 2 1028
+ 1033 14
= 120 1034
imp 1035 10
all 1036
imp 1037 10
imp 1038 10
imp 1032 1039
imp 1040 10
* 1026 33
s 1042
= 32 1043
imp 1044 10
all 1045
imp 1046 10
* 2 1043
+ 1048 6
= 40 1049
imp 1050 10
all 1051
imp 1052 10
imp 1053 10
imp 1047 1054
imp 1055 10
imp 1056 321
imp 1041 1057
imp 1025 1058
all 1059
all 1060
= 84 4
imp 1062 10
all 1063
imp 1064 10
imp 1065 904
imp 1061 1066
imp 1020 1067
imp 987 1068
imp 983 1069
all 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
= 570 40
imp 1079 10
all 1080
imp 1081 10
= 25 151
imp 1083 10
all 1084
imp 1085 10
+ 157 14
= 156 1087
imp 1088 10
all 1089
imp 1090 10
imp 1091 10
imp 1086 1092
imp 1093 10
= 32 168
imp 1095 10
all 1096
imp 1097 10
+ 173 6
= 120 1099
imp 1100 10
all 1101
imp 1102 10
imp 1103 10
imp 1098 1104
imp 1105 10
imp 1106 578
imp 1094 1107
imp 1082 1108
all 1109
all 1110
all 1111
+ 4 2
= 1113 106
imp 1114 10
all 1115
imp 1116 10
* 197 127
s 1118
= 25 1119
imp 1120 10
all 1121
imp 1122 10
* 2 1119
+ 1124 14
= 156 1125
imp 1126 10
all 1127
imp 1128 10
imp 1129 10
imp 1123 1130
imp 1131 10
= 32 199
imp 1133 10
all 1134
imp 1135 10
+ 204 6
= 120 1137
imp 1138 10
all 1139
imp 1140 10
imp 1141 10
imp 1136 1142
imp 1143 10
imp 1144 869
imp 1132 1145
imp 715 1146
all 1147
all 1148
all 1149
imp 559 937
imp 498 1151
imp 868 1152
imp 1150 1153
imp 1117 1154
imp 1112 1155
all 1156
all 1157
all 1158
all 1159
all 1160
all 1161
all 1162
all 1163
all 1164
= 789 0
imp 1166 10
all 1167
imp 1168 10
imp 279 869
imp 212 1170
imp 441 1171
all 1172
all 1173
all 1174
+ 5 2
= 1176 106
imp 1177 10
all 1178
imp 1179 10
* 743 40
s 1181
= 25 1182
imp 1183 10
all 1184
imp 1185 10
* 2 1182
+ 1187 14
= 166 1188
imp 1189 10
all 1190
imp 1191 10
imp 1192 10
imp 1186 1193
imp 1194 10
* 743 26
s 1196
= 32 1197
imp 1198 10
all 1199
imp 1200 10
* 2 1197
+ 1202 6
= 33 1203
imp 1204 10
all 1205
imp 1206 10
imp 1207 10
imp 1201 1208
imp 1209 10
imp 1210 321
imp 1195 1211
imp 1180 1212
all 1213
all 1214
= 32 0
imp 1216 10
all 1217
imp 1218 10
imp 868 1171
all 1220
all 1221
all 1222
imp 559 321
imp 498 1224
imp 441 1225
all 1226
all 1227
imp 1228 321
imp 1223 1229
imp 1219 1230
imp 1215 1231
imp 1175 1232
imp 1169 1233
all 1234
all 1235
all 1236
all 1237
all 1238
all 1239
all 1240
= 6 82
imp 1242 647
imp 279 1243
imp 844 1244
imp 149 1245
all 1246
all 1247
all 1248
imp 1242 10
imp 1250 937
imp 279 1251
imp 844 1252
imp 149 1253
all 1254
all 1255
all 1256
imp 1257 647
imp 1249 1258
imp 1169 1259
imp 355 1260
imp 832 1261
all 1262
all 1263
all 1264
all 1265
all 1266
imp 1267 10
imp 1241 1268
imp 1269 10
imp 1270 10
imp 1165 1271
imp 1272 10
imp 1273 10
imp 1078 1274
imp 1275 10
imp 1276 10
imp 948 1277
imp 1278 10
imp 1279 10
imp 929 1280
imp 1281 10
imp 1282 10
imp 864 1283
imp 1284 10
imp 1285 10
imp 858 1286
imp 1287 10
imp 1288 10
imp 820 1289
imp 1290 10
imp 1291 10
imp 803 1292
imp 1293 10
imp 1294 10
imp 669 1295
imp 1296 10
imp 1297 10
imp 665 1298
imp 1299 10
imp 1300 10
imp 620 1301
imp 1302 10
imp 1303 10
imp 384 1304
imp 1305 10
imp 1306 10
imp 374 1307
imp 1308 10
imp 1309 10
imp 81 1310
imp 1311 10"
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
= 665 1369
imp 1432 89
all 1433
imp 1434 89
+ 1374 112
= 690 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
* 561 519
s 1444
= 169 1445
imp 1446 89
all 1447
imp 1448 89
* 1 1445
+ 1450 17
= 690 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1449 1456
imp 1457 89
* 561 364
s 1459
= 7 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 5
= 512 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
= 665 519
imp 1474 89
all 1475
imp 1476 89
= 169 1231
imp 1478 89
all 1479
imp 1480 89
+ 1236 17
= 955 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1481 1487
imp 1488 89
= 7 1246
imp 1490 89
all 1491
imp 1492 89
+ 1251 5
= 757 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1493 1499
imp 1500 89
s 135
+ 1502 1
s 561
* 1504 955
s 1505
= 1503 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 135
= 979 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
s 18
+ 1520 1
* 1504 757
s 1522
= 1521 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 18
= 785 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1519 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1501 1542
imp 1489 1543
imp 1477 1544
all 1545
all 1546
all 1547
= 5 25
imp 1548 1549
imp 1473 1550
imp 1458 1551
imp 1187 1552
imp 1443 1553
all 1554
all 1555
all 1556
all 1557
all 1558
all 1559
all 1560
all 1561
+ 18 51
= 1563 1
= 665 5
imp 1565 89
all 1566
imp 1567 89
imp 186 89
imp 1568 1569
imp 1570 89
imp 1564 1571
all 1572
all 1573
all 1574
= 169 718
imp 1576 89
all 1577
imp 1578 89
+ 723 17
= 364 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1579 1585
imp 1586 89
imp 1085 204
imp 809 1588
imp 972 1589
all 1590
all 1591
all 1592
imp 1593 204
imp 624 1594
imp 1587 1595
all 1596
all 1597
all 1598
all 1599
all 1600
= 8 0
imp 1602 89
all 1603
imp 1604 89
imp 1605 191
all 1606
imp 1347 187
imp 1286 1608
imp 778 1609
all 1610
all 1611
all 1612
imp 905 104
imp 838 1614
imp 778 1615
all 1616
all 1617
imp 225 229
imp 1618 1619
imp 1613 1620
imp 204 1621
imp 1367 1622
imp 1357 1623
imp 1311 1624
imp 1225 1625
imp 1202 1626
imp 1187 1627
all 1628
all 1629
all 1630
all 1631
all 1632
all 1633
all 1634
all 1635
imp 1473 104
imp 1458 1637
all 1638
all 1639
imp 225 379
imp 1618 1641
imp 1613 1642
imp 204 1643
imp 1640 1644
all 1645
all 1646
all 1647
all 1648
all 1649
all 1650
s 512
* 1652 757
s 1653
= 169 1654
imp 1655 89
all 1656
imp 1657 89
* 1 1654
+ 1659 17
= 785 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1658 1665
imp 1666 89
* 1652 519
s 1668
= 7 1669
imp 1670 89
all 1671
imp 1672 89
* 1 1669
+ 1674 5
= 690 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1673 1680
imp 1681 89
imp 1682 104
imp 1667 1683
all 1684
all 1685
= 113 127
imp 1687 89
all 1688
imp 1689 89
* 823 785
s 1691
= 169 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 17
= 955 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
= 7 1273
imp 1706 89
all 1707
imp 1708 89
+ 1278 5
= 757 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 1717 187
imp 1705 1718
imp 972 1719
all 1720
all 1721
all 1722
+ 563 1
= 1724 512
imp 1725 89
all 1726
imp 1727 89
s 563
* 1729 757
s 1730
= 169 1731
imp 1732 89
all 1733
imp 1734 89
* 1 1731
+ 1736 17
= 785 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1735 1742
imp 1743 89
* 1729 519
s 1745
= 7 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 5
= 690 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
imp 1759 104
imp 1744 1760
imp 1728 1761
all 1762
all 1763
imp 359 1615
imp 1764 1765
imp 1723 1766
imp 1690 1767
imp 1686 1768
all 1769
all 1770
all 1771
all 1772
all 1773
all 1774
all 1775
all 1776
= 113 690
imp 1778 89
all 1779
imp 1780 89
= 169 974
imp 1782 89
all 1783
imp 1784 89
+ 980 17
= 979 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1785 1791
imp 1792 89
= 7 780
imp 1794 89
all 1795
imp 1796 89
+ 786 5
= 785 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1797 1803
imp 1804 89
imp 1805 204
imp 1793 1806
imp 1781 1807
all 1808
all 1809
all 1810
= 128 364
imp 1812 89
all 1813
imp 1814 89
* 823 955
s 1816
= 169 1817
imp 1818 89
all 1819
imp 1820 89
* 1 1817
+ 1822 17
= 979 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
= 7 1014
imp 1831 89
all 1832
imp 1833 89
+ 1019 5
= 785 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1834 1840
imp 1841 89
imp 1842 187
imp 1830 1843
imp 1477 1844
all 1845
all 1846
all 1847
imp 1347 379
imp 1286 1849
imp 778 1850
imp 1848 1851
imp 1815 1852
imp 1811 1853
all 1854
all 1855
all 1856
all 1857
all 1858
all 1859
all 1860
all 1861
all 1862
imp 1085 187
imp 1027 1864
imp 1229 1865
all 1866
all 1867
all 1868
= 562 364
imp 1870 89
all 1871
imp 1872 89
* 1504 690
s 1874
= 169 1875
imp 1876 89
all 1877
imp 1878 89
* 1 1875
+ 1880 17
= 757 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1879 1886
imp 1887 89
* 1504 512
s 1889
= 7 1890
imp 1891 89
all 1892
imp 1893 89
* 1 1890
+ 1895 5
= 519 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1894 1901
imp 1902 89
imp 1903 104
imp 1888 1904
imp 1873 1905
all 1906
all 1907
imp 778 1865
all 1909
all 1910
all 1911
imp 1347 104
imp 1286 1913
imp 1229 1914
all 1915
all 1916
imp 1917 104
imp 1912 1918
imp 423 1919
imp 1908 1920
imp 1869 1921
imp 375 1922
all 1923
all 1924
all 1925
all 1926
all 1927
all 1928
all 1929
= 5 0
imp 1931 191
imp 1085 1932
imp 809 1933
imp 972 1934
all 1935
all 1936
all 1937
imp 1931 89
imp 1939 379
imp 1085 1940
imp 809 1941
imp 972 1942
all 1943
all 1944
all 1945
imp 1946 191
imp 1938 1947
imp 375 1948
imp 624 1949
imp 1587 1950
all 1951
all 1952
all 1953
all 1954
all 1955
imp 1956 89
imp 1930 1957
imp 1958 89
imp 1959 89
imp 1863 1960
imp 1961 89
imp 1962 89
imp 1777 1963
imp 1964 89
imp 1965 89
imp 1651 1966
imp 1967 89
imp 1968 89
imp 1636 1969
imp 1970 89
imp 1971 89
imp 1607 1972
imp 1973 89
imp 1974 89
imp 1601 1975
imp 1976 89
imp 1977 89
imp 1575 1978
imp 1979 89
imp 1980 89
imp 1562 1981
imp 1982 89
imp 1983 89
imp 1431 1984
imp 1985 89
imp 1986 89
imp 1428 1987
imp 1988 89
imp 1989 89
imp 1399 1990
imp 1991 89
imp 1992 89
imp 1172 1993
imp 1994 89
imp 1995 89
imp 1163 1996
imp 1997 89
hyp
mp 716 1999 1999
mp 1163 1999 1999
mp 1172 1999 1999
mp 1399 1999 1999
mp 1428 1999 1999
mp 1431 1999 1999
mp 1562 1999 1999
mp 1575 1999 1999
mp 1601 1999 1999
mp 1607 1999 1999
mp 1636 1999 1999
mp 1651 1999 1999
mp 1777 1999 1999
mp 1863 1999 1999
mp 1930 1999 1999
mp 1956 2014 1999
intro 2015
mp 1959 2013 2016
intro 2017
mp 1962 2012 2018
intro 2019
mp 1965 2011 2020
intro 2021
mp 1968 2010 2022
intro 2023
mp 1971 2009 2024
intro 2025
mp 1974 2008 2026
intro 2027
mp 1977 2007 2028
intro 2029
mp 1980 2006 2030
intro 2031
mp 1983 2005 2032
intro 2033
mp 1986 2004 2034
intro 2035
mp 1989 2003 2036
intro 2037
mp 1992 2002 2038
intro 2039
mp 1995 2001 2040
intro 2041
mp 1998 2000 2042
intro 2043
intro 2044
spec 214 1 1999
spec 213 0 2046
+ 5 112
+ 2048 1
+ 0 112
= 2049 2050
imp 2051 89
all 2052
imp 2053 89
+ 0 5
= 19 2055
imp 2056 89
all 2057
imp 2058 89
= 25 0
imp 2060 89
all 2061
imp 2062 89
imp 2059 2063
spec 166 1 1999
spec 165 0 2065
spec 2064 17 2066
= 2049 2048
imp 2068 89
all 2069
imp 2070 89
+ 17 127
+ 2072 1
= 2073 2072
imp 2074 89
all 2075
imp 2076 89
= 2073 5
imp 2078 89
all 2079
imp 2080 89
imp 2081 2081
imp 2077 2082
+ 0 17
+ 112 364
+ 2085 1
= 2086 17
imp 2087 89
all 2088
imp 2089 89
= 2086 5
imp 2091 89
all 2092
imp 2093 89
imp 108 2094
imp 2090 2095
all 2096
spec 125 42 1999
spec 2097 42 2098
spec 2083 2084 2099
= 42 42
= 2048 1
imp 2102 2081
spec 110 42 1999
spec 2103 42 2104
refl 42
law 2106
mp 2101 2105 2107
mp 2071 2100 2108
= 113 2050
imp 2110 89
all 2111
imp 2112 89
= 2049 112
imp 2114 89
all 2115
imp 2116 89
= 2073 127
imp 2118 89
all 2119
imp 2120 89
imp 635 2081
imp 2121 2122
spec 2097 17 2098
spec 2123 2084 2124
+ 5 127
+ 2126 1
= 2127 127
imp 2128 89
all 2129
imp 2130 89
imp 1473 2131
= 113 112
imp 2133 89
all 2134
imp 2135 89
+ 5 17
+ 2137 1
= 2138 364
imp 2139 89
all 2140
imp 2141 89
imp 528 2142
all 2143
imp 363 2144
= 7 127
imp 2146 89
all 2147
imp 2148 89
* 880 512
s 2150
= 7 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 5
= 519 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
+ 5 168
+ 2165 1
= 2166 364
imp 2167 89
all 2168
imp 2169 89
imp 2164 2170
all 2171
imp 2149 2172
imp 2145 2173
all 2174
= 2 112
imp 2176 89
all 2177
imp 2178 89
= 7 1174
imp 2180 89
all 2181
imp 2182 89
+ 1179 5
= 512 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
+ 5 0
+ 2192 1
= 2193 127
imp 2194 89
all 2195
imp 2196 89
imp 2191 2197
all 2198
imp 2179 2199
ind 2145
= 2193 364
imp 2202 89
all 2203
imp 2204 89
= 1 5
= 665 1174
imp 2207 89
all 2208
imp 2209 89
+ 1179 112
= 512 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
= 169 935
imp 2219 89
all 2220
imp 2221 89
+ 940 17
= 519 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2222 2228
imp 2229 89
= 7 935
imp 2231 89
all 2232
imp 2233 89
+ 940 5
= 519 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2234 2240
imp 2241 89
imp 2242 104
imp 2230 2243
= 169 1369
imp 2245 89
all 2246
imp 2247 89
+ 1374 17
= 690 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2248 2254
imp 2255 89
imp 1382 104
imp 2256 2257
all 2258
imp 1501 104
imp 1259 2260
all 2261
all 2262
= 785 462
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 460 2268
imp 2269 89
= 785 617
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 616 2275
imp 2276 89
imp 2277 104
imp 2270 2278
all 2279
all 2280
all 2281
spec 630 364 1999
spec 2282 127 2283
spec 2263 0 2284
spec 2259 1 2285
spec 2244 17 2286
mp 2191 2287 1999
mp 2218 2288 1999
refl 1
law 2290
subst 2206 1 17 2289 2291
+ 112 0
+ 2293 1
= 2294 112
imp 2295 89
all 2296
imp 2297 89
+ 127 0
+ 2299 1
= 2300 127
imp 2301 89
all 2302
imp 2303 89
= 2300 5
imp 2305 89
all 2306
imp 2307 89
imp 635 2308
imp 2304 2309
+ 364 0
+ 2311 1
= 2312 17
imp 2313 89
all 2314
imp 2315 89
= 2312 5
imp 2317 89
all 2318
imp 2319 89
imp 108 2320
imp 2316 2321
all 2322
+ 17 0
spec 125 2324 1999
spec 2323 17 2325
spec 2310 112 2326
= 2324 17
= 2293 1
imp 2329 2308
spec 110 2324 1999
spec 2330 17 2331
add0 17
law 2333
mp 2328 2332 2334
mp 2298 2327 2335
= 128 127
imp 2337 89
all 2338
imp 2339 89
+ 364 1
= 2341 5
imp 2342 89
all 2343
imp 2344 89
imp 2345 635
imp 1815 2346
= 2341 17
imp 2348 89
all 2349
imp 2350 89
imp 108 2345
imp 2351 2352
all 2353
spec 125 17 1999
spec 2354 112 2355
spec 2347 112 2356
mp 1690 2357 1999
= 112 112
= 127 1
imp 2360 2345
spec 110 112 1999
spec 2361 112 2362
refl 112
law 2364
mp 2359 2363 2365
mp 2340 2358 2366
mp 1690 2336 2367
subst 2205 17 1 2292 2368
intro 2369
gen 2370
intro 2371
mp 2200 2201 2372
imp 1012 89
all 2374
imp 766 89
all 2376
imp 2377 89
= 785 318
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 307 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
all 2388
spec 335 512 1999
spec 2389 364 2390
spec 2378 5 2391
+ 17 283
+ 2393 1
= 2394 512
imp 2395 89
all 2396
imp 2397 89
= 2049 512
imp 2399 89
all 2400
imp 2401 89
= 2394 2048
imp 2403 89
all 2404
imp 2405 89
+ 112 561
+ 2407 1
= 2408 2072
imp 2409 89
all 2410
imp 2411 89
= 2408 5
imp 2413 89
all 2414
imp 2415 89
imp 2081 2416
imp 2412 2417
+ 127 563
+ 2419 1
= 2420 17
imp 2421 89
all 2422
imp 2423 89
= 2420 5
imp 2425 89
all 2426
imp 2427 89
imp 108 2428
imp 2424 2429
all 2430
spec 125 2165 1999
spec 2431 42 2432
spec 2418 364 2433
+ 168 112
+ 2435 1
= 2436 2048
imp 2437 89
all 2438
imp 2439 89
= 2394 2435
imp 2441 89
all 2442
imp 2443 89
+ 283 127
= 2408 2445
imp 2446 89
all 2447
imp 2448 89
+ 2445 1
= 2450 5
imp 2451 89
all 2452
imp 2453 89
imp 2454 2416
imp 2449 2455
+ 6 17
spec 2431 2457 2432
spec 2456 42 2458
= 2165 2457
= 2393 1
imp 2461 2416
spec 110 2165 1999
spec 2462 2457 2463
+ 51 2137
= 1 2435
= 2435 1
+ 51 5
+ 2468 17
+ 51 17
+ 2470 1
+ 51 25
= 2471 2472
+ 2468 1
+ 51 8
= 2474 2475
all 2476
spec 23 51 1999
spec 2477 5 2478
spec 2473 17 2479
+ 1 112
= 2435 2481
= 168 1
+ 5 51
= 25 42
spec 15 5 1999
spec 2485 51 2486
+ 17 51
= 1 2488
= 2488 1
s 2192
s 2324
= 2492 193
add0 5
law 2494
refl 2491
law 2496
subst 2493 2192 5 2495 2497
addS 5 0
law 2499
subst 2490 2491 6 2498 2500
refl 2484
law 2502
subst 2489 2484 6 2501 2503
subst 2483 2484 2468 2487 2504
refl 2457
law 2506
subst 2482 6 2468 2505 2507
subst 2467 2469 2465 2480 2508
subst 2466 2457 2465 2509 2507
+ 5 2470
+ 17 216
= 2512 2472
+ 112 8
+ 5 113
= 2514 2515
all 2516
spec 34 5 1999
spec 2517 51 2518
spec 2513 17 2519
= 2393 25
= 283 1
= 113 2481
spec 15 17 1999
spec 2523 51 2524
+ 112 51
= 1 2526
= 2526 1
s 2293
= 2529 193
refl 2492
law 2531
subst 2530 2324 17 2334 2532
addS 17 0
law 2534
subst 2528 2492 168 2533 2535
refl 2488
law 2537
subst 2527 2488 168 2536 2538
subst 2522 2488 2470 2525 2539
refl 2165
law 2541
subst 2521 168 2470 2540 2542
subst 2461 2511 2465 2520 2543
subst 2461 2465 2457 2510 2544
mp 2460 2464 2545
mp 2444 2459 2546
= 2450 2072
imp 2548 89
all 2549
imp 2550 89
imp 2081 2454
imp 2551 2552
+ 561 364
+ 2554 1
= 2555 17
imp 2556 89
all 2557
imp 2558 89
= 2555 5
imp 2560 89
all 2561
imp 2562 89
imp 108 2563
imp 2559 2564
all 2565
spec 125 2457 1999
spec 2566 42 2567
spec 2553 42 2568
= 665 17
imp 2570 89
all 2571
imp 2572 89
= 2450 18
imp 2574 89
all 2575
imp 2576 89
imp 635 2577
imp 2573 2578
= 562 112
imp 2580 89
all 2581
imp 2582 89
+ 561 17
+ 2584 1
= 2585 135
imp 2586 89
all 2587
imp 2588 89
imp 108 2589
imp 2583 2590
all 2591
= 1724 112
imp 2593 89
all 2594
imp 2595 89
+ 563 17
+ 2597 1
= 2598 135
imp 2599 89
all 2600
imp 2601 89
imp 108 2602
imp 2596 2603
all 2604
all 2605
spec 144 6 1999
spec 2606 1 2607
spec 2592 17 2608
spec 2579 17 2609
= 562 519
imp 2611 89
all 2612
imp 2613 89
* 561 690
s 2615
= 169 2616
imp 2617 89
all 2618
imp 2619 89
* 1 2616
+ 2621 17
= 757 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2620 2627
imp 2628 89
= 7 1875
imp 2630 89
all 2631
imp 2632 89
+ 1880 5
= 757 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
imp 2641 1940
imp 2629 2642
imp 2614 2643
= 1724 690
imp 2645 89
all 2646
imp 2647 89
* 563 757
s 2649
= 169 2650
imp 2651 89
all 2652
imp 2653 89
* 1 2650
+ 2655 17
= 785 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2654 2661
imp 2662 89
= 7 1731
imp 2664 89
all 2665
imp 2666 89
+ 1736 5
= 785 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2667 2673
imp 2674 89
imp 2675 1940
imp 2663 2676
imp 2648 2677
all 2678
= 665 757
imp 2680 89
all 2681
imp 2682 89
= 7 1692
imp 2684 89
all 2685
imp 2686 89
+ 1697 5
= 955 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2687 2693
imp 2694 89
imp 2695 1940
imp 1489 2696
imp 2683 2697
all 2698
all 2699
spec 2700 17 1999
spec 2679 1 2701
spec 2644 5 2702
mp 972 2703 1999
mp 1012 2704 1999
mp 838 2705 1999
mp 192 2706 1999
mp 186 2610 2707
spec 92 17 1999
mp 2136 2708 2709
mp 2440 2569 2710
mp 2071 2711 2108
mp 2440 2547 2712
mp 2406 2434 2713
= 7 2616
imp 2715 89
all 2716
imp 2717 89
+ 2621 5
= 757 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2725 89
= 2127 519
imp 2727 89
all 2728
imp 2729 89
imp 2726 2730
= 113 283
imp 2732 89
all 2733
imp 2734 89
= 128 561
imp 2736 89
all 2737
imp 2738 89
= 562 5
imp 2740 89
all 2741
imp 2742 89
imp 2743 635
imp 2739 2744
spec 2354 168 2355
spec 2745 364 2746
spec 102 17 1999
mp 2735 2747 2748
mp 972 2749 1999
mp 1403 1999 2750
spec 2731 1 2751
mp 1012 2752 1999
mp 2402 2714 2753
mp 2398 1999 2754
intro 2755
+ 5 561
+ 2757 1
= 2758 519
imp 2759 89
all 2760
imp 2761 89
= 1 17
imp 2641 1932
imp 2629 2764
imp 2614 2765
imp 2675 1932
imp 2663 2767
imp 2648 2768
all 2769
imp 2695 1932
imp 1489 2771
imp 2683 2772
all 2773
all 2774
spec 2775 17 1999
spec 2770 1 2776
spec 2766 5 2777
mp 972 2778 1999
mp 1012 2779 1999
mp 838 2780 1999
mp 191 2781 1999
refl 5
law 2783
subst 2763 5 0 2782 2784
+ 0 283
+ 2786 1
= 2787 283
imp 2788 89
all 2789
imp 2790 89
+ 0 561
+ 2792 1
= 2793 561
imp 2794 89
all 2795
imp 2796 89
= 2793 5
imp 2798 89
all 2799
imp 2800 89
imp 2743 2801
imp 2797 2802
+ 0 563
+ 2804 1
= 2805 17
imp 2806 89
all 2807
imp 2808 89
= 2805 5
imp 2810 89
all 2811
imp 2812 89
imp 108 2813
imp 2809 2814
all 2815
+ 0 168
spec 125 2817 1999
spec 2816 168 2818
spec 2803 364 2819
= 2817 168
= 2786 1
imp 2822 2801
spec 110 2817 1999
spec 2823 168 2824
= 1 283
refl 168
law 2827
subst 2826 168 2470 2540 2828
+ 0 2470
spec 3 2470 1999
= 2786 2
refl 2817
law 2833
subst 2832 168 2470 2540 2834
subst 2822 2830 2470 2831 2835
subst 2822 2470 168 2829 2836
mp 2821 2825 2837
mp 2791 2820 2838
+ 512 1
= 2840 512
imp 2841 89
all 2842
imp 2843 89
+ 519 1
= 2845 5
imp 2846 89
all 2847
imp 2848 89
imp 2849 2743
imp 2614 2850
= 1724 17
imp 2852 89
all 2853
imp 2854 89
= 1724 5
imp 2856 89
all 2857
imp 2858 89
imp 108 2859
imp 2855 2860
all 2861
spec 125 168 1999
spec 2862 364 2863
spec 2851 364 2864
mp 972 2865 1999
= 364 364
= 512 1
imp 2868 2849
spec 110 364 1999
spec 2869 364 2870
refl 364
law 2872
mp 2867 2871 2873
mp 2844 2866 2874
mp 972 2839 2875
subst 2762 0 5 2785 2876
mp 2398 1999 2877
intro 2878
mp 192 2756 2879
intro 2880
dne 2881
mp 2398 1999 2882
intro 2883
gen 2884
mp 2375 2392 2885
intro 2886
dne 2887
intro 2888
gen 2889
intro 2890
intro 2891
gen 2892
mp 2175 2373 2893
spec 2145 17 2894
mp 2136 2895 2709
spec 2132 1 2896
mp 624 2897 1999
mp 2117 2125 2898
= 17 2084
= 112 1
imp 2901 635
spec 110 17 1999
spec 2902 2084 2903
= 1 2050
spec 3 17 1999
refl 2084
law 2907
subst 2905 2084 17 2906 2908
mp 2900 2904 2909
mp 2113 2899 2910
mp 2054 2109 2911
mp 2054 2067 2912
mp 1605 2047 2913
spec 97 1 1999
mp 97 2914 2915
intro 2916
intro 2917
intro 2918
intro 2919
intro 2920
gen 2921
gen 2922
gen 2923
gen 2924
gen 2925
mp 1956 2045 2926
intro 2927
* 880 519
s 2929
= 7 2930
imp 2931 89
all 2932
imp 2933 89
* 1 2930
+ 2935 5
= 690 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2934 2941
imp 2942 89
imp 2943 89
all 2944
spec 2378 193 2391
all 1348
imp 699 89
all 2948
imp 2949 89
= 757 318
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 307 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
all 2960
spec 335 364 1999
spec 2961 127 2962
spec 2950 6 2963
= 665 1523
imp 2965 89
all 2966
imp 2967 89
+ 1528 112
= 785 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
* 1504 519
s 2977
= 7 2978
imp 2979 89
all 2980
imp 2981 89
* 1 2978
+ 2983 5
= 690 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2982 2989
imp 2990 89
= 17 1
imp 2992 89
imp 2991 2993
imp 2976 2994
imp 1873 2995
* 1729 785
s 2997
= 169 2998
imp 2999 89
all 3000
imp 3001 89
* 1 2998
+ 3003 17
= 955 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3002 3009
imp 3010 89
* 1729 690
s 3012
= 7 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 5
= 757 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
imp 3026 187
imp 3011 3027
imp 1728 3028
all 3029
spec 1847 17 1999
spec 3030 5 3031
spec 2996 1 3032
= 17 112
imp 3034 89
imp 2901 89
imp 3036 2743
imp 635 3037
spec 210 17 1999
spec 3038 112 3039
imp 132 89
imp 2345 89
= 8 364
imp 3043 89
all 3044
imp 3045 89
imp 3042 3046
spec 206 112 1999
spec 3047 17 3048
mp 3041 3049 1999
mp 1690 3040 3050
= 112 17
= 1 112
refl 17
law 3054
subst 3053 17 112 1999 3055
mp 3052 1999 3056
intro 3057
mp 3035 3051 3058
mp 778 3033 3059
mp 1286 3060 1999
mp 1347 3061 1999
= 562 512
imp 3063 89
all 3064
imp 3065 89
imp 2991 2992
imp 2976 3067
imp 3066 3068
= 1724 519
imp 3070 89
all 3071
imp 3072 89
imp 3026 104
imp 3011 3074
imp 3073 3075
all 3076
spec 3077 5 1999
spec 3069 1 3078
mp 1229 3079 1999
mp 1286 3080 1999
mp 1347 3081 1999
mp 104 3062 3082
mp 89 1999 3083
intro 3084
gen 3085
mp 2947 2964 3086
intro 3087
dne 3088
mp 89 1999 3089
intro 3090
gen 3091
mp 2945 2946 3092
intro 3093
dne 3094
intro 3095
dne 3096
mp 104 1999 3097
intro 3098
all 1086
spec 2378 6 2391
imp 1903 89
all 3102
spec 2950 168 2963
= 1724 127
imp 3105 89
all 3106
imp 3107 89
= 665 1731
imp 3109 89
all 3110
imp 3111 89
+ 1736 112
= 785 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3112 3118
imp 3119 89
imp 1759 2993
imp 3120 3121
imp 3108 3122
+ 1652 1
= 3124 364
imp 3125 89
all 3126
imp 3127 89
s 1652
* 3129 785
s 3130
= 169 3131
imp 3132 89
all 3133
imp 3134 89
* 1 3131
+ 3136 17
= 955 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
* 3129 690
s 3145
= 7 3146
imp 3147 89
all 3148
imp 3149 89
* 1 3146
+ 3151 5
= 757 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3150 3157
imp 3158 89
imp 3159 187
imp 3144 3160
imp 3128 3161
all 3162
imp 972 1844
all 3164
all 3165
spec 3166 112 1999
spec 3163 5 3167
spec 3123 1 3168
imp 3052 89
imp 2360 89
imp 3171 2859
imp 2345 3172
spec 210 112 1999
spec 3173 17 3174
mp 132 3175 1999
mp 3170 3176 1999
mp 2583 3169 3177
mp 1888 3178 1999
mp 1903 3179 1999
imp 1759 2992
imp 3120 3181
imp 1728 3182
= 3124 519
imp 3184 89
all 3185
imp 3186 89
imp 3159 104
imp 3144 3188
imp 3187 3189
all 3190
spec 3191 5 1999
spec 3183 1 3192
imp 635 2859
imp 3108 3194
= 3124 17
imp 3196 89
all 3197
imp 3198 89
= 3124 5
imp 3200 89
all 3201
imp 3202 89
imp 108 3203
imp 3199 3204
all 3205
spec 125 283 1999
spec 3206 17 3207
spec 3195 127 3208
mp 2583 3209 3177
spec 2745 127 2746
mp 2735 3211 2748
mp 1229 3212 1999
mp 1361 3210 3213
mp 1873 3193 3214
mp 1888 3215 1999
mp 1903 3216 1999
mp 104 3180 3217
mp 89 1999 3218
intro 3219
gen 3220
mp 3103 3104 3221
intro 3222
dne 3223
mp 89 1999 3224
intro 3225
gen 3226
mp 3100 3101 3227
intro 3228
dne 3229
intro 3230
dne 3231
mp 104 1999 3232
intro 3233
mp 200 3099 3234
intro 3235
dne 3236
mp 104 1999 3237
intro 3238
mp 104 1999 1999
intro 3240
mp 187 3239 3241
intro 3242
dne 3243
intro 3244
intro 3245
intro 3246
intro 3247
intro 3248
intro 3249
gen 3250
gen 3251
gen 3252
gen 3253
gen 3254
gen 3255
gen 3256
mp 1930 2928 3257
intro 3258
imp 2206 89
spec 210 1 1999
spec 209 5 3261
imp 2991 264
imp 2976 3263
imp 3066 3264
imp 3026 204
imp 3011 3266
imp 3073 3267
all 3268
spec 1810 168 1999
spec 3269 5 3270
spec 3265 1 3271
imp 2345 2743
imp 1873 3273
spec 2862 112 2863
spec 3274 127 3275
mp 778 3276 1999
mp 1815 3277 1999
mp 1229 3272 3278
mp 1286 3279 1999
mp 1347 3280 1999
mp 204 3262 3281
mp 778 3033 1999
mp 1286 3283 1999
mp 1347 3284 1999
subst 2206 1 5 1999 2291
mp 104 3285 3286
intro 3287
mp 3260 3282 3288
intro 3289
intro 3290
intro 3291
intro 3292
intro 3293
intro 3294
gen 3295
gen 3296
gen 3297
gen 3298
gen 3299
gen 3300
gen 3301
gen 3302
gen 3303
mp 1863 3259 3304
intro 3305
= 665 1875
imp 3307 89
all 3308
imp 3309 89
+ 1880 112
= 757 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3310 3316
imp 3317 89
imp 1903 2992
imp 3318 3319
imp 1873 3320
spec 1763 5 1999
spec 3321 1 3322
s 519
* 3324 785
s 3325
= 169 3326
imp 3327 89
all 3328
imp 3329 89
* 1 3326
+ 3331 17
= 955 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3330 3337
imp 3338 89
* 3324 690
s 3340
= 7 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 5
= 757 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
imp 3354 104
imp 3339 3355
all 3356
all 3357
imp 778 1844
all 3359
all 3360
all 3361
imp 1717 104
imp 1705 3363
imp 1477 3364
all 3365
all 3366
= 216 364
imp 3368 89
all 3369
imp 3370 89
= 7 364
imp 3372 89
all 3373
imp 3374 89
imp 3371 3375
imp 3367 3376
imp 3362 3377
imp 3046 3378
imp 3358 3379
* 561 955
s 3381
= 169 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 17
= 979 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
* 561 757
s 3396
= 7 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 5
= 785 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
imp 3410 104
imp 3395 3411
all 3412
all 3413
* 823 979
s 3415
= 169 3416
imp 3417 89
all 3418
imp 3419 89
v n13
* 1 3416
+ 3422 17
= 3421 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3420 3428
imp 3429 89
imp 2695 187
imp 3430 3431
imp 778 3432
all 3433
all 3434
all 3435
imp 1842 104
imp 1830 3437
imp 778 3438
all 3439
all 3440
imp 3441 1641
imp 3436 3442
imp 204 3443
imp 3414 3444
all 3445
* 561 979
s 3447
= 169 3448
imp 3449 89
all 3450
imp 3451 89
* 1 3448
+ 3453 17
= 3421 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3452 3459
imp 3460 89
= 955 1466
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 1464 3466
imp 3467 89
imp 3468 104
imp 3461 3469
all 3470
all 3471
* 823 3421
s 3473
= 169 3474
imp 3475 89
all 3476
imp 3477 89
v n14
* 1 3474
+ 3480 17
= 3479 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3478 3486
imp 3487 89
= 979 1340
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 1339 3493
imp 3494 89
imp 3495 187
imp 3488 3496
imp 778 3497
all 3498
all 3499
all 3500
= 955 898
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 897 3506
imp 3507 89
imp 3508 104
imp 3430 3509
imp 778 3510
all 3511
all 3512
imp 3513 1641
imp 3501 3514
imp 204 3515
imp 3472 3516
all 3517
all 3518
* 561 3421
s 3520
= 169 3521
imp 3522 89
all 3523
imp 3524 89
* 1 3521
+ 3526 17
= 3479 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3525 3532
imp 3533 89
imp 3534 1637
all 3535
all 3536
* 823 3479
s 3538
= 169 3539
imp 3540 89
all 3541
imp 3542 89
v n15
* 1 3539
+ 3545 17
= 3544 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3543 3551
imp 3552 89
imp 3553 1608
imp 778 3554
all 3555
all 3556
all 3557
imp 3488 1614
imp 778 3559
all 3560
all 3561
imp 3562 1641
imp 3558 3563
imp 204 3564
imp 3537 3565
all 3566
all 3567
all 3568
= 3544 1451
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 1449 3574
imp 3575 89
imp 3576 1637
all 3577
all 3578
v n16
= 3580 1279
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 1277 3585
imp 3586 89
imp 3587 1608
imp 778 3588
all 3589
all 3590
all 3591
= 3544 831
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 829 3597
imp 3598 89
imp 3599 1614
imp 778 3600
all 3601
all 3602
imp 3603 1641
imp 3592 3604
imp 204 3605
imp 3579 3606
all 3607
all 3608
all 3609
all 3610
spec 1650 519 1999
spec 3611 512 3612
spec 3569 364 3613
spec 3519 127 3614
spec 3446 112 3615
spec 3380 17 3616
mp 1686 3617 1999
mp 1690 3618 1999
mp 1723 3619 1999
mp 1764 3620 1999
mp 359 3621 1999
mp 778 3323 3622
mp 838 3623 1999
mp 905 3624 1999
intro 3625
intro 3626
intro 3627
intro 3628
intro 3629
intro 3630
intro 3631
gen 3632
gen 3633
gen 3634
gen 3635
gen 3636
gen 3637
gen 3638
gen 3639
mp 1777 3306 3640
intro 3641
mp 204 3262 1999
= 17 193
imp 3644 89
all 3645
spec 198 5 1999
= 0 5
= 0 1
imp 3649 89
imp 229 3650
spec 189 0 1999
spec 3651 5 3652
mp 225 3653 1999
subst 2763 5 0 1999 2784
mp 3648 3654 3655
intro 3656
mp 1939 3647 3657
= 7 1445
imp 3659 89
all 3660
imp 3661 89
+ 1450 5
= 690 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 3662 3668
imp 3669 89
imp 3670 89
all 3671
spec 2378 17 2391
imp 1125 89
all 3674
spec 2950 112 2963
= 1 127
subst 3677 112 127 1999 2365
= 1 364
refl 127
law 3680
subst 3679 127 168 1999 3681
subst 2522 127 112 3678 3682
spec 92 168 1999
subst 2743 168 112 3683 3684
mp 778 3033 3685
* 6 757
s 3687
= 665 3688
imp 3689 89
all 3690
imp 3691 89
* 1 3688
+ 3693 112
= 785 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3692 3699
imp 3700 89
subst 3701 127 168 1999 1999
mp 1286 3686 3702
* 6 519
s 3704
= 169 3705
imp 3706 89
all 3707
imp 3708 89
* 1 3705
+ 3710 17
= 690 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3709 3716
imp 3717 89
subst 3718 127 168 1999 1999
mp 1347 3703 3719
= 665 1654
imp 3721 89
all 3722
imp 3723 89
+ 1659 112
= 785 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
imp 1682 2992
imp 3732 3733
spec 3357 5 1999
spec 3734 1 3735
mp 1110 3736 1999
mp 1125 3737 1999
mp 104 3720 3738
mp 89 1999 3739
intro 3740
gen 3741
mp 3675 3676 3742
intro 3743
dne 3744
mp 89 1999 3745
intro 3746
gen 3747
mp 3672 3673 3748
intro 3749
dne 3750
mp 89 1999 3751
intro 3752
gen 3753
mp 3646 3658 3754
intro 3755
dne 3756
intro 3757
mp 3260 3643 3758
intro 3759
intro 3760
intro 3761
intro 3762
intro 3763
gen 3764
gen 3765
gen 3766
gen 3767
gen 3768
gen 3769
mp 1651 3642 3770
intro 3771
imp 3650 229
imp 97 3773
spec 210 0 1999
spec 3774 1 3775
mp 97 3776 2915
* 51 690
s 3778
= 7 3779
imp 3780 89
all 3781
imp 3782 89
* 1 3779
+ 3784 5
= 757 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3783 3790
imp 3791 89
imp 3792 89
all 3793
imp 1221 89
all 3795
imp 3796 89
= 955 318
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 307 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
all 3807
spec 335 519 1999
spec 3808 512 3809
spec 3797 0 3810
= 216 0
imp 3812 89
all 3813
imp 3814 89
spec 181 0 1999
= 216 51
imp 3817 89
all 3818
imp 3819 89
imp 229 229
imp 3820 3821
imp 108 229
imp 225 3823
all 3824
spec 125 51 1999
spec 3825 51 3826
spec 3822 0 3827
spec 220 0 1999
mp 3820 3828 3829
* 880 127
s 3831
= 216 3832
imp 3833 89
all 3834
imp 3835 89
* 1 3832
+ 3837 0
= 364 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3836 3843
imp 3844 89
= 867 2151
imp 3846 89
all 3847
imp 3848 89
+ 2156 51
= 519 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3849 3855
imp 3856 89
= 867 825
imp 3858 89
all 3859
imp 3860 89
+ 830 51
= 690 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3861 3867
imp 3868 89
= 51 1
imp 905 3870
imp 3869 3871
imp 778 3872
spec 1907 51 1999
spec 3873 0 3874
subst 2149 0 5 3655 1999
mp 750 3875 3876
* 839 519
s 3878
= 867 3879
imp 3880 89
all 3881
imp 3882 89
* 1 3879
+ 3884 51
= 690 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3883 3890
imp 3891 89
* 866 512
s 3893
= 867 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 51
= 519 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
* 866 127
s 3908
= 216 3909
imp 3910 89
all 3911
imp 3912 89
* 1 3909
+ 3914 0
= 364 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3913 3920
imp 3921 89
imp 3922 89
imp 3907 3923
= 867 3779
imp 3925 89
all 3926
imp 3927 89
+ 3784 51
= 757 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3928 3934
imp 3935 89
* 51 757
s 3937
= 867 3938
imp 3939 89
all 3940
imp 3941 89
* 1 3938
+ 3943 51
= 785 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3942 3949
imp 3950 89
= 216 1369
imp 3952 89
all 3953
imp 3954 89
+ 1374 0
= 690 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
imp 3955 3961
imp 3962 89
* 866 519
s 3964
= 867 3965
imp 3966 89
all 3967
imp 3968 89
* 1 3965
+ 3970 51
= 690 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
* 866 364
s 3979
= 7 3980
imp 3981 89
all 3982
imp 3983 89
* 1 3980
+ 3985 5
= 512 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3984 3991
imp 3992 89
imp 3993 89
imp 3978 3994
imp 3995 89
imp 2191 3996
imp 3963 3997
imp 3951 3998
imp 359 3999
* 51 785
s 4001
= 867 4002
imp 4003 89
all 4004
imp 4005 89
* 1 4002
+ 4007 51
= 955 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4006 4013
imp 4014 89
= 169 3779
imp 4016 89
all 4017
imp 4018 89
+ 3784 17
= 757 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 4019 4025
imp 4026 89
* 866 690
s 4028
= 881 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 168
= 757 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
= 7 3894
imp 4043 89
all 4044
imp 4045 89
+ 3899 5
= 519 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4046 4052
imp 4053 89
imp 4054 89
imp 4042 4055
imp 4056 89
imp 2242 4057
imp 4027 4058
imp 4015 4059
imp 3371 4060
all 4061
spec 1094 0 1999
spec 4062 0 4063
spec 4000 0 4064
mp 493 4065 1999
= 7 3938
imp 4067 89
all 4068
imp 4069 89
+ 3943 5
= 785 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4070 4076
imp 4077 89
* 168 955
s 4079
= 7 4080
imp 4081 89
all 4082
imp 4083 89
* 1 4080
+ 4085 5
= 979 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4084 4091
imp 4092 89
imp 4093 770
imp 683 4094
all 4095
all 4096
* 283 979
s 4098
= 216 4099
imp 4100 89
all 4101
imp 4102 89
* 1 4099
+ 4104 0
= 3421 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4103 4110
imp 4111 89
= 840 1273
imp 4113 89
all 4114
imp 4115 89
+ 1278 6
= 757 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4116 4122
imp 4123 89
imp 4124 89
imp 1705 4125
imp 4126 89
imp 1501 4127
imp 1489 4128
imp 4112 4129
imp 1477 4130
all 4131
all 4132
all 4133
= 867 4099
imp 4135 89
all 4136
imp 4137 89
+ 4104 51
= 3421 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4138 4144
imp 4145 89
= 881 1692
imp 4147 89
all 4148
imp 4149 89
+ 1697 168
= 955 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4150 4156
imp 4157 89
imp 1717 89
imp 4158 4159
imp 4160 89
imp 1501 4161
imp 1489 4162
imp 4146 4163
imp 1477 4164
all 4165
all 4166
all 4167
= 113 519
imp 4169 89
all 4170
imp 4171 89
imp 1501 204
imp 1489 4173
imp 4172 4174
all 4175
all 4176
all 4177
imp 4078 1383
imp 359 4179
imp 4178 4180
imp 4168 4181
imp 4134 4182
imp 4097 4183
imp 1187 4184
imp 3963 4185
= 216 3779
imp 4187 89
all 4188
imp 4189 89
+ 3784 0
= 757 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4190 4196
imp 4197 89
* 168 979
s 4199
= 7 4200
imp 4201 89
all 4202
imp 4203 89
* 1 4200
+ 4205 5
= 3421 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4204 4211
imp 4212 89
imp 4213 770
imp 1206 4214
all 4215
all 4216
* 283 3421
s 4218
= 216 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 0
= 3479 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
= 840 1014
imp 4233 89
all 4234
imp 4235 89
+ 1019 6
= 785 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4236 4242
imp 4243 89
imp 4244 89
imp 1830 4245
imp 4246 89
imp 1805 4247
imp 1793 4248
imp 4232 4249
imp 1229 4250
all 4251
all 4252
all 4253
= 867 4219
imp 4255 89
all 4256
imp 4257 89
+ 4224 51
= 3479 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
= 881 1817
imp 4267 89
all 4268
imp 4269 89
+ 1822 168
= 979 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4270 4276
imp 4277 89
imp 1842 89
imp 4278 4279
imp 4280 89
imp 1805 4281
imp 1793 4282
imp 4266 4283
imp 1229 4284
all 4285
all 4286
all 4287
imp 1361 1807
all 4289
all 4290
all 4291
= 7 4002
imp 4293 89
all 4294
imp 4295 89
+ 4007 5
= 955 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4296 4302
imp 4303 89
imp 4304 1383
imp 225 4305
imp 4292 4306
imp 4288 4307
imp 4254 4308
imp 4217 4309
imp 948 4310
imp 4198 4311
all 4312
= 216 3938
imp 4314 89
all 4315
imp 4316 89
+ 3943 0
= 785 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
= 690 1195
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 1193 4330
imp 4331 89
* 168 3421
s 4333
= 7 4334
imp 4335 89
all 4336
imp 4337 89
* 1 4334
+ 4339 5
= 3479 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4338 4345
imp 4346 89
imp 4347 770
imp 1206 4348
all 4349
all 4350
* 283 3479
s 4352
= 216 4353
imp 4354 89
all 4355
imp 4356 89
* 1 4353
+ 4358 0
= 3544 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4357 4364
imp 4365 89
= 169 4099
imp 4367 89
all 4368
imp 4369 89
+ 4104 17
= 3421 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 4370 4376
imp 4377 89
= 955 1264
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 1263 4383
imp 4384 89
= 955 1294
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 1292 4390
imp 4391 89
imp 4392 89
imp 3430 4393
imp 4394 89
imp 4385 4395
imp 4378 4396
imp 4366 4397
imp 1229 4398
all 4399
all 4400
all 4401
= 867 4353
imp 4403 89
all 4404
imp 4405 89
+ 4358 51
= 3544 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4406 4412
imp 4413 89
= 881 3416
imp 4415 89
all 4416
imp 4417 89
+ 3422 168
= 3421 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4418 4424
imp 4425 89
= 955 1340
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 1339 4431
imp 4432 89
imp 4433 89
imp 4426 4434
imp 4435 89
imp 4385 4436
imp 4378 4437
imp 4414 4438
imp 1229 4439
all 4440
all 4441
all 4442
imp 4385 204
imp 4378 4444
imp 1361 4445
all 4446
all 4447
all 4448
* 51 955
s 4450
= 7 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 5
= 979 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
imp 4464 1383
imp 225 4465
imp 4449 4466
imp 4443 4467
imp 4402 4468
imp 4351 4469
imp 4332 4470
imp 4325 4471
all 4472
all 4473
= 216 4002
imp 4475 89
all 4476
imp 4477 89
+ 4007 0
= 955 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
* 168 3479
s 4487
= 7 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 5
= 3544 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
imp 4501 770
imp 1206 4502
all 4503
all 4504
* 283 3544
s 4506
= 216 4507
imp 4508 89
all 4509
imp 4510 89
* 1 4507
+ 4512 0
= 3580 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4511 4518
imp 4519 89
= 169 4219
imp 4521 89
all 4522
imp 4523 89
+ 4224 17
= 3479 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4524 4530
imp 4531 89
imp 3488 1302
imp 4533 89
imp 1271 4534
imp 4532 4535
imp 4520 4536
imp 1229 4537
all 4538
all 4539
all 4540
= 867 4507
imp 4542 89
all 4543
imp 4544 89
+ 4512 51
= 3580 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
= 881 3474
imp 4554 89
all 4555
imp 4556 89
+ 3480 168
= 3479 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 4565 1348
imp 4566 89
imp 1271 4567
imp 4532 4568
imp 4553 4569
imp 1229 4570
all 4571
all 4572
all 4573
imp 4532 1362
imp 1361 4575
all 4576
all 4577
all 4578
* 51 979
s 4580
= 7 4581
imp 4582 89
all 4583
imp 4584 89
* 1 4581
+ 4586 5
= 3421 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4585 4592
imp 4593 89
imp 4594 1383
imp 225 4595
imp 4579 4596
imp 4574 4597
imp 4541 4598
imp 4505 4599
imp 1202 4600
imp 4486 4601
all 4602
all 4603
all 4604
= 979 1180
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 1178 4610
imp 4611 89
* 168 3544
s 4613
= 7 4614
imp 4615 89
all 4616
imp 4617 89
* 1 4614
+ 4619 5
= 3580 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4618 4625
imp 4626 89
imp 4627 770
imp 1206 4628
all 4629
all 4630
* 283 3580
s 4632
= 216 4633
imp 4634 89
all 4635
imp 4636 89
v n17
* 1 4633
+ 4639 0
= 4638 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4637 4645
imp 4646 89
= 3544 1252
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 1250 4652
imp 4653 89
= 3544 1279
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 1277 4659
imp 4660 89
imp 4661 1302
imp 4662 89
imp 1271 4663
imp 4654 4664
imp 4647 4665
imp 1229 4666
all 4667
all 4668
all 4669
= 867 4633
imp 4671 89
all 4672
imp 4673 89
+ 4639 51
= 4638 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4674 4680
imp 4681 89
= 3544 1328
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 1327 4687
imp 4688 89
imp 4689 1348
imp 4690 89
imp 1271 4691
imp 4654 4692
imp 4682 4693
imp 1229 4694
all 4695
all 4696
all 4697
imp 4654 1362
imp 1361 4699
all 4700
all 4701
all 4702
* 51 3421
s 4704
= 7 4705
imp 4706 89
all 4707
imp 4708 89
* 1 4705
+ 4710 5
= 3479 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4709 4716
imp 4717 89
imp 4718 1383
imp 225 4719
imp 4703 4720
imp 4698 4721
imp 4670 4722
imp 4631 4723
imp 1202 4724
imp 4612 4725
all 4726
all 4727
all 4728
all 4729
* 168 3580
s 4731
= 7 4732
imp 4733 89
all 4734
imp 4735 89
* 1 4732
+ 4737 5
= 4638 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4736 4743
imp 4744 89
imp 4745 770
imp 1206 4746
all 4747
all 4748
* 283 4638
s 4750
= 216 4751
imp 4752 89
all 4753
imp 4754 89
v n18
* 1 4751
+ 4757 0
= 4756 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4755 4763
imp 4764 89
imp 4765 1306
imp 1229 4766
all 4767
all 4768
all 4769
= 867 4751
imp 4771 89
all 4772
imp 4773 89
+ 4757 51
= 4756 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4774 4780
imp 4781 89
imp 4782 1352
imp 1229 4783
all 4784
all 4785
all 4786
* 51 3479
s 4788
= 7 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 5
= 3544 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
imp 4802 1383
imp 225 4803
imp 1367 4804
imp 4787 4805
imp 4770 4806
imp 4749 4807
imp 1202 4808
imp 1187 4809
all 4810
all 4811
all 4812
all 4813
all 4814
= 4756 1214
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 1212 4820
imp 4821 89
imp 4822 770
imp 1206 4823
all 4824
all 4825
v n19
= 4827 1237
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 1235 4832
imp 4833 89
imp 4834 1306
imp 1229 4835
all 4836
all 4837
all 4838
= 4827 1316
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 1315 4844
imp 4845 89
imp 4846 1352
imp 1229 4847
all 4848
all 4849
all 4850
= 3580 1375
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 1373 4856
imp 4857 89
imp 4858 1383
imp 225 4859
imp 1367 4860
imp 4851 4861
imp 4839 4862
imp 4826 4863
imp 1202 4864
imp 1187 4865
all 4866
all 4867
all 4868
all 4869
all 4870
all 4871
spec 1398 690 1999
spec 4872 519 4873
spec 4815 512 4874
spec 4730 364 4875
spec 4605 127 4876
spec 4474 112 4877
spec 4313 17 4878
spec 4186 1 4879
mp 948 4880 1999
mp 731 4881 1999
mp 968 4882 1999
mp 1049 4883 1999
mp 1095 4884 1999
mp 1409 4885 1999
mp 493 4886 1999
mp 3792 4887 1999
subst 4078 1 51 4888 1999
mp 3936 4066 4889
mp 948 4890 1999
mp 731 4891 1999
mp 3907 1999 1999
intro 4893
intro 4894
mp 3924 4892 4895
intro 4896
dne 4897
subst 3892 0 5 3655 4898
mp 3857 3877 4899
* 839 364
s 4901
= 216 4902
imp 4903 89
all 4904
imp 4905 89
* 1 4902
+ 4907 0
= 512 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4906 4913
imp 4914 89
mp 3922 1999 1999
intro 4916
intro 4917
mp 3924 4892 4918
intro 4919
dne 4920
subst 4915 0 5 3655 4921
mp 3845 4900 4922
spec 92 51 1999
subst 229 51 0 4923 4924
mp 3815 3830 4925
mp 3815 3816 4926
mp 89 1999 4927
intro 4928
gen 4929
mp 3794 3811 4930
intro 4931
dne 4932
intro 4933
refl 0
law 4935
subst 191 0 1 1999 4936
mp 191 4934 4937
intro 4938
mp 3650 3777 4939
intro 4940
intro 4941
intro 4942
intro 4943
intro 4944
intro 4945
intro 4946
intro 4947
intro 4948
intro 4949
gen 4950
gen 4951
gen 4952
gen 4953
gen 4954
gen 4955
gen 4956
gen 4957
mp 1636 3772 4958
intro 4959
mp 1605 2047 1999
mp 97 4961 2915
intro 4962
gen 4963
mp 1607 4960 4964
intro 4965
imp 1473 264
imp 528 363
all 4968
imp 363 4969
imp 2164 363
all 4971
imp 2149 4972
imp 4970 4973
all 4974
imp 2191 264
all 4976
imp 2179 4977
ind 4970
subst 363 17 1 2292 2709
intro 4980
gen 4981
intro 4982
mp 4978 4979 4983
= 25 364
imp 4985 89
all 4986
imp 4987 89
= 128 17
imp 4989 89
all 4990
imp 4991 89
imp 108 635
imp 4992 4993
all 4994
spec 125 5 1999
spec 4995 1 4996
spec 123 127 4997
imp 2641 204
imp 2629 4999
imp 2614 5000
imp 2675 204
imp 2663 5002
imp 2648 5003
all 5004
imp 2695 204
imp 1489 5006
imp 2683 5007
all 5008
all 5009
spec 5010 17 1999
spec 5005 1 5011
spec 5001 5 5012
mp 972 5013 1999
mp 1012 5014 1999
mp 838 5015 1999
mp 108 4998 5016
= 8 512
imp 5018 89
all 5019
imp 5020 89
imp 2726 5021
spec 5022 1 2751
mp 1012 5023 1999
mp 3046 5017 5024
mp 4988 1999 5025
intro 5026
gen 5027
mp 2375 2392 5028
intro 5029
dne 5030
intro 5031
gen 5032
intro 5033
intro 5034
gen 5035
mp 4975 4984 5036
spec 4970 17 5037
mp 2136 5038 2709
spec 4967 1 5039
mp 624 5040 1999
intro 5041
intro 5042
intro 5043
gen 5044
gen 5045
gen 5046
gen 5047
gen 5048
mp 1601 4966 5049
intro 5050
+ 168 5
= 5052 1563
+ 112 17
+ 5054 51
= 665 5055
imp 5056 89
spec 5057 5 1999
+ 283 17
= 5059 1
= 1 5055
= 5055 1
+ 2137 51
+ 17 112
+ 5064 51
= 5065 1
+ 5 2488
+ 17 2526
= 5068 25
refl 5067
law 5070
subst 5069 2488 2470 2525 5071
+ 5064 1
+ 17 113
= 5073 5074
= 159 2514
all 5076
spec 23 5 1999
spec 5077 17 5078
spec 5075 51 5079
subst 5066 5067 2511 5072 5080
subst 5066 2511 2465 2520 5081
+ 1 51
= 5055 5083
spec 2523 5 2524
refl 1563
law 5086
subst 5084 18 2137 5085 5087
subst 5062 5063 2465 5082 5088
subst 5061 1563 2465 5089 5087
+ 2470 5
+ 51 112
+ 5092 17
= 5093 1
+ 51 18
+ 51 5054
= 5096 216
refl 5095
law 5098
subst 5097 18 2137 5085 5099
+ 5092 1
+ 51 113
= 5101 5102
spec 2477 17 2478
spec 5103 5 5104
subst 5094 5095 2465 5100 5105
= 5059 42
refl 5052
law 5108
subst 5107 168 2470 2540 5109
subst 5060 5091 2465 5106 5110
subst 5060 2465 1563 5090 5111
mp 5053 5058 5112
intro 5113
subst 2743 1563 1 1999 5114
mp 1568 1999 5115
= 2457 1563
= 169 5055
imp 5118 89
spec 5119 17 1999
subst 2467 2465 1563 5090 2509
mp 5117 5120 5121
intro 5122
subst 1568 1563 1 1999 5123
mp 186 5116 5124
intro 5125
intro 5126
gen 5127
gen 5128
gen 5129
mp 1575 5051 5130
intro 5131
= 5 2341
imp 1501 5133
imp 1489 5134
all 5135
all 5136
imp 3046 5137
all 5138
= 665 1097
imp 5140 89
all 5141
imp 5142 89
+ 1102 112
= 757 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5143 5149
imp 5150 89
= 17 113
imp 1125 5152
imp 5151 5153
= 5 128
imp 1682 5155
imp 1667 5156
all 5157
spec 5138 112 1999
spec 92 112 1999
mp 2340 5159 5160
spec 5158 5 5161
spec 5154 1 5162
mp 1458 5163 1999
mp 1473 5164 1999
intro 5165
imp 1717 5133
imp 1705 5167
all 5168
all 5169
imp 3375 5170
imp 5138 5171
all 5172
= 2 127
imp 5174 89
all 5175
imp 5176 89
= 169 3938
imp 5178 89
all 5179
imp 5180 89
+ 3943 17
= 785 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 1382 5155
imp 5189 5190
all 5191
all 5192
imp 5177 5193
ind 5138
= 364 1
= 2311 2341
imp 3792 104
imp 4027 5198
imp 4078 104
imp 5189 5200
all 5201
= 7 1231
imp 5203 89
all 5204
imp 5205 89
+ 1236 5
= 955 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5206 5212
imp 5213 89
imp 5214 104
imp 1489 5215
all 5216
all 5217
= 979 462
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 460 5223
imp 5224 89
= 979 617
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 616 5230
imp 5231 89
imp 5232 104
imp 5225 5233
all 5234
all 5235
all 5236
spec 630 519 1999
spec 5237 512 5238
spec 5218 0 5239
spec 5202 1 5240
spec 5199 0 5241
mp 1382 5242 1999
mp 3963 5243 1999
subst 2206 1 0 5244 2291
refl 2299
law 5246
subst 5197 0 1 5245 5247
= 1 2311
add0 127
law 5250
subst 5249 2299 127 5251 5247
subst 5196 2299 128 5248 5252
= 1724 3938
imp 5254 89
all 5255
imp 5256 89
+ 3943 364
= 785 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
= 665 4002
imp 5266 89
all 5267
imp 5268 89
+ 4007 112
= 955 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 5269 5275
imp 5276 89
imp 4304 2992
imp 5277 5278
= 169 4451
imp 5280 89
all 5281
imp 5282 89
+ 4456 17
= 979 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5283 5289
imp 5290 89
imp 4464 104
imp 5291 5292
all 5293
= 7 4099
imp 5295 89
all 5296
imp 5297 89
+ 4104 5
= 3421 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5298 5304
imp 5305 89
imp 5306 104
imp 4378 5307
all 5308
all 5309
= 3479 462
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 460 5315
imp 5316 89
= 3479 617
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 616 5322
imp 5323 89
imp 5324 104
imp 5317 5325
all 5326
all 5327
all 5328
spec 630 757 1999
spec 5329 690 5330
spec 5310 0 5331
spec 5294 5 5332
spec 5279 127 5333
mp 5189 5334 1999
mp 5265 5335 1999
subst 2992 127 128 5253 5336
intro 5337
intro 5338
gen 5339
gen 5340
intro 5341
mp 5194 5195 5342
= 7 3382
imp 5344 89
all 5345
imp 5346 89
+ 3387 5
= 979 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5347 5353
imp 5354 89
imp 5355 89
all 5356
imp 4213 89
all 5358
imp 5359 89
= 3479 318
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 307 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
all 5370
spec 335 785 1999
spec 5371 757 5372
spec 5360 17 5373
+ 512 5
= 17 5375
* 563 785
s 5377
= 7 5378
imp 5379 89
all 5380
imp 5381 89
* 1 5378
+ 5383 5
= 955 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5382 5389
imp 5390 89
imp 5391 89
all 5392
imp 4093 89
all 5394
imp 5395 89
= 3421 318
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 307 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
all 5406
spec 335 757 1999
spec 5407 690 5408
spec 5396 112 5409
+ 519 17
= 112 5411
* 3129 3421
s 5413
= 1503 5414
imp 5415 89
all 5416
imp 5417 89
* 1 5414
+ 5419 135
= 3479 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 5418 5425
imp 5426 89
* 3129 955
s 5428
= 1521 5429
imp 5430 89
all 5431
imp 5432 89
* 1 5429
+ 5434 18
= 979 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5433 5440
imp 5441 89
imp 5442 89
imp 5427 5443
imp 5444 89
imp 5445 89
all 5446
* 563 979
s 5448
= 169 5449
imp 5450 89
all 5451
imp 5452 89
* 1 5449
+ 5454 17
= 3421 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5453 5460
imp 5461 89
= 1724 757
imp 5463 89
all 5464
imp 5465 89
= 3124 785
imp 5467 89
all 5468
imp 5469 89
* 1652 3421
s 5471
= 665 5472
imp 5473 89
all 5474
imp 5475 89
* 1 5472
+ 5477 112
= 3479 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5476 5483
imp 5484 89
* 1652 955
s 5486
= 7 5487
imp 5488 89
all 5489
imp 5490 89
* 1 5487
+ 5492 5
= 979 5493
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 5491 5498
imp 5499 89
+ 127 5
s 5501
+ 5502 1
s 3324
* 5504 3479
s 5505
= 5503 5506
imp 5507 89
all 5508
imp 5509 89
* 1 5506
+ 5511 5501
= 3544 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5510 5517
imp 5518 89
* 5504 979
s 5520
= 1521 5521
imp 5522 89
all 5523
imp 5524 89
* 1 5521
+ 5526 18
= 3421 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5525 5532
imp 5533 89
imp 5534 89
imp 5519 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5500 5540
imp 5485 5541
imp 5470 5542
+ 3324 1
= 5544 955
imp 5545 89
all 5546
imp 5547 89
* 3324 3479
s 5549
= 169 5550
imp 5551 89
all 5552
imp 5553 89
* 1 5550
+ 5555 17
= 3544 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5554 5561
imp 5562 89
* 3324 979
s 5564
= 7 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 5
= 3421 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
s 690
s 5579
* 5580 3544
s 5581
= 1503 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 135
= 3580 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
* 5580 3421
s 5596
= 1521 5597
imp 5598 89
all 5599
imp 5600 89
* 1 5597
+ 5602 18
= 3479 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5601 5608
imp 5609 89
imp 5610 89
imp 5595 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5578 5616
imp 5563 5617
imp 5548 5618
all 5619
= 665 979
imp 5621 89
all 5622
imp 5623 89
= 169 4507
imp 5625 89
all 5626
imp 5627 89
+ 4512 17
= 3580 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5628 5634
imp 5635 89
= 7 4219
imp 5637 89
all 5638
imp 5639 89
+ 4224 5
= 3479 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5640 5646
imp 5647 89
* 1504 3580
s 5649
= 1503 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 135
= 4638 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
* 1504 3479
s 5664
= 1521 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 18
= 3544 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
imp 5678 89
imp 5663 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5648 5684
imp 5636 5685
imp 5624 5686
all 5687
all 5688
spec 5689 127 1999
spec 5620 5 5690
spec 5543 1 5691
mp 5466 5692 1999
mp 5462 5693 1999
mp 5391 5694 1999
+ 690 112
= 127 5696
= 135 1
+ 690 5
+ 5699 1
+ 757 17
+ 5701 5
= 5702 1
+ 690 8
+ 757 1
+ 757 127
= 5705 5706
= 1 18
= 562 5429
imp 5709 89
all 5710
imp 5711 89
+ 5434 127
= 979 5713
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 5712 5718
imp 5719 89
s 5054
+ 5721 1
= 5722 5521
imp 5723 89
all 5724
imp 5725 89
+ 5526 5054
= 3421 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5726 5732
imp 5733 89
= 7 5521
imp 5735 89
all 5736
imp 5737 89
+ 5526 5
= 3421 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5738 5744
imp 5745 89
= 18 1
imp 5746 5747
imp 5734 5748
= 169 5597
imp 5750 89
all 5751
imp 5752 89
+ 5602 17
= 3479 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5753 5759
imp 5760 89
= 7 5597
imp 5762 89
all 5763
imp 5764 89
+ 5602 5
= 3479 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 104
imp 5761 5774
all 5775
= 169 4353
imp 5777 89
all 5778
imp 5779 89
+ 4358 17
= 3544 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5780 5786
imp 5787 89
= 7 4353
imp 5789 89
all 5790
imp 5791 89
+ 4358 5
= 3544 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5792 5798
imp 5799 89
imp 5800 104
imp 5788 5801
all 5802
all 5803
= 3580 462
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 460 5809
imp 5810 89
= 3580 617
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 616 5816
imp 5817 89
imp 5818 104
imp 5811 5819
all 5820
all 5821
all 5822
spec 630 955 1999
spec 5823 785 5824
spec 5804 563 5825
spec 5776 8 5826
spec 5749 112 5827
mp 5442 5828 1999
mp 5720 5829 1999
refl 8
law 5831
subst 5708 8 112 5830 5832
refl 5696
law 5834
subst 5707 112 8 5833 5835
+ 5 690
+ 1 5837
+ 757 18
= 1 5839
= 5839 1
+ 690 13
+ 757 2137
= 5843 1
+ 1 5699
+ 5 5701
= 5846 8
+ 1 757
= 5705 5848
spec 15 690 1999
spec 5849 5 5850
refl 5845
law 5852
subst 5847 5699 5837 5851 5853
+ 757 8
+ 5 5705
= 5855 5856
+ 785 8
+ 785 1
+ 5 5859
= 5858 5860
all 5861
spec 34 690 1999
spec 5862 1 5863
spec 5857 5 5864
subst 5844 5845 5838 5854 5865
= 5839 5705
spec 2485 1 2486
refl 5704
law 5869
subst 5867 8 13 5868 5870
subst 5841 5842 5838 5866 5871
subst 5840 5704 5838 5872 5870
+ 5837 1
+ 17 757
+ 5875 5
= 5876 1
+ 1 690
+ 5 5878
spec 2517 1 2518
spec 32 690 5880
+ 690 1
+ 5 5882
+ 757 5
+ 17 5884
= 5885 25
spec 5849 1 5850
refl 5883
law 5888
subst 5886 5882 5878 5887 5889
+ 5875 1
+ 17 5705
= 5891 5892
spec 5077 690 5078
spec 5893 1 5894
subst 5877 5883 5879 5890 5895
subst 5877 5879 5838 5881 5896
= 5702 13
refl 5700
law 5899
subst 5898 5699 5837 5851 5900
subst 5703 5874 5838 5897 5901
subst 5703 5838 5704 5873 5902
subst 5703 5704 5696 5836 5903
= 13 5702
= 169 5487
imp 5906 89
all 5907
imp 5908 89
+ 5492 17
= 979 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5909 5915
imp 5916 89
= 562 5550
imp 5918 89
all 5919
imp 5920 89
+ 5555 127
= 3544 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 5921 5927
imp 5928 89
= 112 5705
imp 5578 5930
imp 5929 5931
* 5579 3544
s 5933
= 169 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 17
= 3580 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
* 5579 3421
s 5948
= 7 5949
imp 5950 89
all 5951
imp 5952 89
* 1 5949
+ 5954 5
= 3479 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5953 5960
imp 5961 89
= 5 5859
imp 5962 5963
imp 5947 5964
all 5965
= 2840 785
imp 5967 89
all 5968
imp 5969 89
= 2840 1652
imp 5971 89
all 5972
imp 5973 89
= 2845 3324
imp 5975 89
all 5976
imp 5977 89
= 5544 5
imp 5979 89
all 5980
imp 5981 89
imp 5982 2849
imp 5978 5983
= 5882 17
imp 5985 89
all 5986
imp 5987 89
= 5882 5
imp 5989 89
all 5990
imp 5991 89
imp 108 5992
imp 5988 5993
all 5994
spec 125 364 1999
spec 5995 563 5996
spec 5984 757 5997
spec 102 364 1999
mp 5974 5998 5999
mp 5470 6000 1999
mp 5970 1999 6001
spec 5966 17 6002
spec 5932 5 6003
mp 5485 6004 1999
mp 5917 6005 1999
subst 3053 17 5699 6006 3055
subst 5905 5699 17 6007 5900
subst 5698 5700 5696 5904 6008
= 1724 5414
imp 6010 89
all 6011
imp 6012 89
+ 5419 364
= 3479 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
= 3124 5506
imp 6022 89
all 6023
imp 6024 89
+ 5511 512
= 3544 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6025 6031
imp 6032 89
= 7 5506
imp 6034 89
all 6035
imp 6036 89
+ 5511 5
= 3544 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6037 6043
imp 6044 89
imp 6045 5196
imp 6033 6046
= 169 5582
imp 6048 89
all 6049
imp 6050 89
+ 5587 17
= 3580 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 6051 6057
imp 6058 89
= 7 5582
imp 6060 89
all 6061
imp 6062 89
+ 5587 5
= 3580 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6063 6069
imp 6070 89
imp 6071 104
imp 6059 6072
all 6073
= 169 4633
imp 6075 89
all 6076
imp 6077 89
+ 4639 17
= 4638 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6078 6084
imp 6085 89
= 7 4633
imp 6087 89
all 6088
imp 6089 89
+ 4639 5
= 4638 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6090 6096
imp 6097 89
imp 6098 104
imp 6086 6099
all 6100
all 6101
= 4756 462
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 460 6107
imp 6108 89
= 4756 617
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 616 6114
imp 6115 89
imp 6116 104
imp 6109 6117
all 6118
all 6119
all 6120
spec 630 3421 1999
spec 6121 979 6122
spec 6102 563 6123
spec 6074 127 6124
spec 6047 25 6125
mp 6021 6126 1999
mp 5427 6127 1999
subst 5196 25 5696 6009 6128
intro 6129
mp 5442 1999 1999
intro 6131
intro 6132
mp 5444 1999 6133
intro 6134
dne 6135
mp 5442 6130 6136
intro 6137
mp 5427 1999 1999
intro 6139
intro 6140
mp 5444 1999 6141
intro 6142
dne 6143
mp 5427 6138 6144
intro 6145
mp 5445 6146 1999
mp 5697 1999 6147
intro 6148
gen 6149
mp 5447 5695 6150
intro 6151
dne 6152
mp 5412 1999 6153
intro 6154
gen 6155
mp 5393 5410 6156
intro 6157
dne 6158
mp 5376 1999 6159
intro 6160
gen 6161
mp 5357 5374 6162
intro 6163
dne 6164
intro 6165
intro 6166
gen 6167
gen 6168
intro 6169
intro 6170
gen 6171
mp 5173 5343 6172
mp 5139 5166 6173
intro 6174
intro 6175
intro 6176
intro 6177
intro 6178
gen 6179
gen 6180
gen 6181
gen 6182
gen 6183
gen 6184
gen 6185
gen 6186
mp 1562 5132 6187
intro 6188
spec 213 51 2046
mp 770 6190 1999
mp 191 1999 4937
intro 6192
mp 3650 3777 6193
mp 229 6191 6194
intro 6195
intro 6196
gen 6197
mp 1431 6189 6198
intro 6199
* 561 512
s 6201
= 7 6202
imp 6203 89
all 6204
imp 6205 89
* 1 6202
+ 6207 5
= 519 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6206 6213
imp 6214 89
imp 6215 89
all 6216
spec 2950 17 2963
= 169 17
imp 6219 89
all 6220
imp 6221 89
spec 181 5 1999
imp 108 1568
imp 2573 6224
= 562 17
imp 6226 89
all 6227
imp 6228 89
imp 108 2743
imp 6229 6230
all 6231
spec 125 6 1999
spec 6232 1 6233
spec 6225 5 6234
= 881 1097
imp 6236 89
all 6237
imp 6238 89
+ 1102 168
= 757 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6239 6245
imp 6246 89
+ 823 1
= 6248 1654
imp 6249 89
all 6250
imp 6251 89
+ 1659 283
= 785 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6252 6258
imp 6259 89
imp 1682 2483
imp 6260 6261
spec 3357 6 1999
spec 6262 1 6263
= 6248 3688
imp 6265 89
all 6266
imp 6267 89
+ 3693 283
= 785 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6268 6274
imp 6275 89
= 881 1875
imp 6277 89
all 6278
imp 6279 89
+ 1880 168
= 757 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6280 6286
imp 6287 89
imp 6288 3102
* 561 785
s 6290
= 867 6291
imp 6292 89
all 6293
imp 6294 89
* 1 6291
+ 6296 51
= 955 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6295 6302
imp 6303 89
* 563 955
s 6305
= 867 6306
imp 6307 89
all 6308
imp 6309 89
* 1 6306
+ 6311 51
= 979 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6310 6317
imp 6318 89
= 665 2650
imp 6320 89
all 6321
imp 6322 89
+ 2655 112
= 785 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 6323 6329
imp 6330 89
* 563 519
s 6332
= 7 6333
imp 6334 89
all 6335
imp 6336 89
* 1 6333
+ 6338 5
= 690 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6337 6344
imp 6345 89
= 6248 1731
imp 6347 89
all 6348
imp 6349 89
+ 1736 283
= 785 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6350 6356
imp 6357 89
imp 1759 89
imp 6358 6359
imp 6360 89
imp 6346 6361
imp 6331 6362
imp 6319 6363
imp 1728 6364
* 1652 979
s 6366
= 867 6367
imp 6368 89
all 6369
imp 6370 89
* 1 6367
+ 6372 51
= 3421 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6371 6378
imp 6379 89
* 1652 785
s 6381
= 169 6382
imp 6383 89
all 6384
imp 6385 89
* 1 6382
+ 6387 17
= 955 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6386 6393
imp 6394 89
* 1652 690
s 6396
= 7 6397
imp 6398 89
all 6399
imp 6400 89
* 1 6397
+ 6402 5
= 757 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6401 6408
imp 6409 89
= 881 3131
imp 6411 89
all 6412
imp 6413 89
+ 3136 168
= 955 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6414 6420
imp 6421 89
imp 3159 89
imp 6422 6423
imp 6424 89
imp 6410 6425
imp 6395 6426
imp 6380 6427
imp 3187 6428
all 6429
= 665 690
imp 6431 89
all 6432
imp 6433 89
imp 6434 4284
all 6435
all 6436
spec 6437 112 1999
spec 6430 5 6438
spec 6365 1 6439
spec 92 283 1999
subst 2859 283 127 1999 6441
mp 1873 6440 6442
= 7 6306
imp 6444 89
all 6445
imp 6446 89
+ 6311 5
= 979 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
= 113 51
imp 6456 89
all 6457
imp 6458 89
imp 363 2901
imp 635 6460
spec 214 17 1999
spec 6461 51 6462
= 665 6291
imp 6464 89
all 6465
imp 6466 89
+ 6296 112
= 955 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 6467 6473
imp 6474 89
imp 6455 770
imp 1728 6476
= 169 519
imp 6478 89
all 6479
imp 6480 89
imp 6481 4214
all 6482
spec 6483 112 1999
spec 6477 17 6484
mp 1873 6485 6442
mp 6475 6486 1999
mp 6459 6463 6487
= 0 17
imp 6489 89
spec 3774 17 3775
spec 97 17 1999
mp 2179 6491 6492
= 17 0
subst 191 0 17 1999 4936
mp 6494 1999 6495
intro 6496
mp 6490 6493 6497
mp 493 6488 6498
subst 6455 17 51 6499 1999
mp 6304 6443 6500
mp 2629 6501 1999
mp 6215 6502 1999
mp 6288 1999 1999
intro 6504
intro 6505
mp 6289 6503 6506
intro 6507
dne 6508
subst 6276 283 127 1999 6509
mp 6247 6264 6510
mp 1903 1999 1999
intro 6512
intro 6513
mp 6289 6503 6514
intro 6515
dne 6516
subst 3718 283 127 1999 6517
mp 1125 6511 6518
spec 92 6 1999
subst 1568 6 1 6519 6520
mp 186 6235 6521
= 2341 512
imp 6523 89
all 6524
imp 6525 89
imp 6346 264
imp 6331 6527
imp 6526 6528
= 2840 519
imp 6530 89
all 6531
imp 6532 89
imp 6410 204
imp 6395 6534
imp 6533 6535
all 6536
spec 1810 112 1999
spec 6537 5 6538
spec 6529 1 6539
= 2341 563
imp 6541 89
all 6542
imp 6543 89
imp 2859 2345
imp 6544 6545
= 2840 17
imp 6547 89
all 6548
imp 6549 89
= 2840 5
imp 6551 89
all 6552
imp 6553 89
imp 108 6554
imp 6550 6555
all 6556
spec 125 112 1999
spec 6557 283 6558
spec 6546 127 6559
spec 102 112 1999
mp 2739 6560 6561
mp 1873 6562 6442
mp 1815 6540 6563
mp 2629 6564 1999
mp 6215 6565 1999
mp 204 6522 6566
mp 6222 6223 6567
mp 89 1999 6568
intro 6569
gen 6570
mp 6217 6218 6571
intro 6572
dne 6573
mp 89 1999 6574
intro 6575
gen 6576
mp 2375 2392 6577
intro 6578
dne 6579
intro 6580
dne 6581
mp 191 1999 6582
intro 6583
mp 191 1999 1999
intro 6585
mp 192 6584 6586
intro 6587
dne 6588
intro 6589
intro 6590
intro 6591
intro 6592
intro 6593
intro 6594
intro 6595
intro 6596
intro 6597
gen 6598
gen 6599
gen 6600
gen 6601
gen 6602
gen 6603
gen 6604
gen 6605
gen 6606
mp 1428 6200 6607
intro 6608
imp 3792 770
imp 493 6610
spec 1224 0 1999
spec 6611 1 6612
mp 225 6613 1999
mp 1382 6614 1999
mp 770 6190 6615
mp 229 6616 6194
mp 1383 1999 6617
intro 6618
* 866 112
s 6620
= 867 6621
imp 6622 89
all 6623
imp 6624 89
* 1 6621
+ 6626 51
= 127 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6625 6632
imp 6633 89
= 216 3980
imp 6635 89
all 6636
imp 6637 89
+ 3985 0
= 512 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6638 6644
imp 6645 89
= 216 3894
imp 6647 89
all 6648
imp 6649 89
+ 3899 0
= 519 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6650 6656
imp 6657 89
= 7 3909
imp 6659 89
all 6660
imp 6661 89
+ 3914 5
= 364 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6662 6668
imp 6669 89
imp 6670 1605
imp 6658 6671
imp 493 6672
= 169 3965
imp 6674 89
all 6675
imp 6676 89
+ 3970 17
= 690 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6677 6683
imp 6684 89
imp 3993 204
imp 6685 6686
imp 359 6687
all 6688
spec 1366 51 1999
spec 6689 0 6690
spec 6673 51 6691
mp 225 6692 1999
imp 6634 89
imp 6646 6694
= 7 718
imp 6696 89
all 6697
imp 6698 89
+ 723 5
= 364 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6699 6705
imp 6706 89
= 840 3909
imp 6708 89
all 6709
imp 6710 89
+ 3914 6
= 364 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6711 6717
imp 6718 89
imp 6719 89
imp 6658 6720
imp 6721 89
imp 6707 6722
imp 948 6723
imp 4198 6724
imp 493 6725
= 840 3980
imp 6727 89
all 6728
imp 6729 89
+ 3985 6
= 512 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
imp 6738 89
imp 6685 6739
imp 6740 89
imp 2191 6741
imp 2256 6742
imp 4325 6743
imp 359 6744
all 6745
spec 1310 0 1999
spec 6746 0 6747
spec 6726 0 6748
mp 225 6749 1999
subst 3792 1 0 1999 1999
mp 3963 6750 6751
mp 1187 6752 1999
mp 1202 6753 1999
mp 6646 1999 1999
intro 6755
intro 6756
mp 6695 6754 6757
intro 6758
dne 6759
mp 6646 6693 6760
mp 6634 1999 1999
intro 6762
intro 6763
mp 6695 6754 6764
intro 6765
dne 6766
mp 6634 6761 6767
mp 3815 3830 6768
mp 3815 3816 6769
intro 6770
dne 6771
mp 1383 1999 6772
intro 6773
mp 192 6619 6774
intro 6775
dne 6776
intro 6777
intro 6778
intro 6779
intro 6780
intro 6781
intro 6782
intro 6783
intro 6784
gen 6785
gen 6786
gen 6787
gen 6788
gen 6789
gen 6790
gen 6791
gen 6792
mp 1399 6609 6793
intro 6794
= 665 1445
imp 6796 89
all 6797
imp 6798 89
+ 1450 112
= 690 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6799 6805
imp 6806 89
imp 1473 2992
imp 6807 6808
spec 1128 5 1999
spec 6809 1 6810
mp 1144 6811 1999
mp 624 6812 1999
intro 6813
intro 6814
intro 6815
gen 6816
gen 6817
gen 6818
gen 6819
gen 6820
gen 6821
gen 6822
mp 1172 6795 6823
intro 6824
* 866 17
= 6826 1
+ 5 5
+ 17 17
= 6829 1
imp 1473 372
imp 6807 6831
imp 1125 360
imp 1110 6833
all 6834
imp 1012 201
imp 1000 6836
all 6837
all 6838
imp 363 6839
imp 750 4094
all 6841
all 6842
imp 778 4130
all 6844
all 6845
all 6846
imp 778 4164
all 6848
all 6849
all 6850
imp 1501 201
imp 1489 6852
all 6853
all 6854
imp 204 6855
all 6856
imp 6851 6857
imp 6847 6858
imp 6843 6859
imp 1187 6860
imp 3963 6861
= 519 739
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 737 6867
imp 6868 89
imp 750 4214
all 6870
all 6871
= 785 815
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 813 6877
imp 6878 89
= 785 848
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 846 6884
imp 6885 89
imp 6886 89
imp 1830 6887
imp 6888 89
imp 6879 6889
imp 1793 6890
imp 4232 6891
imp 778 6892
all 6893
all 6894
all 6895
= 785 898
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 897 6901
imp 6902 89
imp 6903 89
imp 4278 6904
imp 6905 89
imp 6879 6906
imp 1793 6907
imp 4266 6908
imp 778 6909
all 6910
all 6911
all 6912
imp 6879 201
imp 1793 6914
all 6915
all 6916
imp 204 6917
all 6918
imp 6913 6919
imp 6896 6920
imp 6872 6921
imp 6869 6922
imp 4198 6923
all 6924
imp 750 4348
all 6926
all 6927
imp 3430 856
imp 6929 89
imp 822 6930
imp 4378 6931
imp 4366 6932
imp 778 6933
all 6934
all 6935
all 6936
imp 4426 906
imp 6938 89
imp 822 6939
imp 4378 6940
imp 4414 6941
imp 778 6942
all 6943
all 6944
all 6945
imp 4378 916
all 6947
all 6948
imp 204 6949
all 6950
imp 6946 6951
imp 6937 6952
imp 6928 6953
imp 746 6954
imp 4325 6955
all 6956
all 6957
= 955 724
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 722 6963
imp 6964 89
imp 750 4502
all 6966
all 6967
= 3479 802
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 800 6973
imp 6974 89
= 3479 831
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 829 6980
imp 6981 89
imp 6982 856
imp 6983 89
imp 822 6984
imp 6975 6985
imp 4520 6986
imp 778 6987
all 6988
all 6989
all 6990
= 3479 886
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 885 6996
imp 6997 89
imp 6998 906
imp 6999 89
imp 822 7000
imp 6975 7001
imp 4553 7002
imp 778 7003
all 7004
all 7005
all 7006
imp 6975 916
all 7008
all 7009
imp 204 7010
all 7011
imp 7007 7012
imp 6991 7013
imp 6968 7014
imp 746 7015
imp 6965 7016
all 7017
all 7018
all 7019
imp 750 4628
all 7021
all 7022
imp 4647 860
imp 778 7024
all 7025
all 7026
all 7027
imp 4682 910
imp 778 7029
all 7030
all 7031
all 7032
imp 7033 921
imp 7028 7034
imp 7023 7035
imp 746 7036
imp 731 7037
all 7038
all 7039
all 7040
all 7041
= 4638 759
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 756 7047
imp 7048 89
imp 7049 770
imp 750 7050
all 7051
all 7052
= 4756 787
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 784 7058
imp 7059 89
imp 7060 860
imp 778 7061
all 7062
all 7063
all 7064
= 4756 872
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 871 7070
imp 7071 89
imp 7072 910
imp 778 7073
all 7074
all 7075
all 7076
imp 7077 921
imp 7065 7078
imp 7053 7079
imp 746 7080
imp 731 7081
all 7082
all 7083
all 7084
all 7085
all 7086
spec 932 690 1999
spec 7087 519 7088
spec 7042 512 7089
spec 7020 364 7090
spec 6958 127 7091
spec 6925 112 7092
spec 6862 17 7093
mp 948 7094 1999
mp 731 7095 1999
mp 968 7096 1999
mp 1049 7097 1999
mp 1095 7098 1999
spec 6840 17 7099
mp 2136 7100 2709
spec 6835 5 7101
spec 6832 1 7102
mp 1144 7103 1999
mp 624 7104 1999
+ 1 1
= 7106 13
subst 2763 5 1 6813 2784
refl 7106
law 7109
subst 7107 1 5 7108 7110
subst 6830 8 17 7105 7111
+ 51 51
* 7113 5
* 7113 17
= 7115 1
* 51 5
+ 7117 7117
+ 732 732
= 7119 1
+ 5 7117
+ 17 732
= 7122 25
spec 56 5 1999
refl 7121
law 7125
subst 7123 7117 5 7124 7126
+ 1 732
= 7119 7128
refl 7118
law 7130
subst 7129 7117 5 7124 7131
subst 7120 7121 6828 7127 7132
* 7113 1
+ 55 55
= 7134 7135
* 2468 1
+ 55 59
= 7137 7138
all 7139
spec 80 51 1999
spec 7140 51 7141
spec 7136 5 7142
subst 7116 7118 6828 7133 7143
* 1 17
= 6826 7145
= 1 7113
= 7113 1
+ 51 0
s 7149
= 7150 193
add0 51
law 7152
refl 7150
law 7154
subst 7151 7149 51 7153 7155
addS 51 0
law 7157
subst 7148 7150 866 7156 7158
refl 7113
law 7160
subst 7147 7113 866 7159 7161
refl 1145
law 7163
subst 7146 866 7113 7162 7164
subst 6827 7114 6828 7144 7165
subst 6827 6828 17 7112 7166
intro 7167
intro 7168
intro 7169
intro 7170
intro 7171
intro 7172
intro 7173
intro 7174
gen 7175
gen 7176
gen 7177
gen 7178
gen 7179
gen 7180
gen 7181
gen 7182
gen 7183
mp 1163 6825 7184
intro 7185
= 8 168
imp 905 7187
imp 838 7188
all 7189
all 7190
imp 379 7191
imp 920 7192
all 7193
imp 6707 1602
imp 2230 7195
all 7196
all 7197
imp 97 7198
ind 920
= 13 0
imp 1382 2992
imp 1443 7202
all 5199
imp 1805 104
imp 1000 7205
all 7206
all 7207
= 955 462
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 460 7213
imp 7214 89
= 955 617
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 616 7220
imp 7221 89
imp 7222 104
imp 7215 7223
all 7224
all 7225
all 7226
spec 630 512 1999
spec 7227 364 7228
spec 7208 0 7229
spec 7204 5 7230
spec 7203 0 7231
mp 2230 7232 1999
mp 948 7233 1999
subst 2763 5 0 7234 2784
= 2 0
= 169 1174
imp 7237 89
all 7238
imp 7239 89
+ 1179 17
= 512 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
imp 2191 104
imp 7248 7249
all 2244
imp 1012 104
imp 809 7252
all 7253
all 7254
= 757 462
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 460 7260
imp 7261 89
= 757 617
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 616 7267
imp 7268 89
imp 7269 104
imp 7262 7270
all 7271
all 7272
all 7273
spec 630 127 1999
spec 7274 112 7275
spec 7255 0 7276
spec 7251 1 7277
spec 7250 0 7278
mp 6707 7279 1999
mp 731 7280 1999
subst 2206 1 0 7281 2291
add0 0
law 7283
subst 7236 0 1 7282 7284
subst 7201 0 5 7235 7285
intro 7286
intro 7287
gen 7288
gen 7289
intro 7290
mp 7199 7200 7291
= 7 6291
imp 7293 89
all 7294
imp 7295 89
+ 6296 5
= 955 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7296 7302
imp 7303 89
imp 7304 89
all 7305
spec 5396 17 5409
= 18 283
= 7 2650
imp 7309 89
all 7310
imp 7311 89
+ 2655 5
= 785 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7312 7318
imp 7319 89
imp 7320 89
all 7321
imp 964 89
all 7323
imp 7324 89
= 979 318
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 307 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
all 7335
spec 335 690 1999
spec 7336 519 7337
spec 7325 112 7338
= 5054 561
imp 6410 89
all 7341
spec 3797 127 3810
+ 127 112
= 7344 563
imp 6494 89
+ 1 127
= 7347 1652
= 1724 3131
imp 7349 89
all 7350
imp 7351 89
+ 3136 364
= 955 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7352 7358
imp 7359 89
* 5504 955
s 7361
= 3124 7362
imp 7363 89
all 7364
imp 7365 89
* 1 7362
+ 7367 512
= 979 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7366 7373
imp 7374 89
= 7 7362
imp 7376 89
all 7377
imp 7378 89
+ 7367 5
= 979 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 7379 7385
imp 7386 89
imp 7387 5196
imp 7375 7388
* 5580 979
s 7390
= 169 7391
imp 7392 89
all 7393
imp 7394 89
* 1 7391
+ 7396 17
= 3421 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7395 7402
imp 7403 89
= 7 7391
imp 7405 89
all 7406
imp 7407 89
+ 7396 5
= 3421 7409
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 7408 7414
imp 7415 89
imp 7416 104
imp 7404 7417
all 7418
imp 5648 104
imp 4532 7420
all 7421
all 7422
= 3544 462
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 460 7428
imp 7429 89
= 3544 617
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 616 7435
imp 7436 89
imp 7437 104
imp 7430 7438
all 7439
all 7440
all 7441
spec 630 785 1999
spec 7442 757 7443
spec 7423 563 7444
spec 7419 127 7445
spec 7389 6 7446
mp 7360 7447 1999
= 5544 690
imp 7449 89
all 7450
imp 7451 89
* 3324 3421
s 7453
= 867 7454
imp 7455 89
all 7456
imp 7457 89
* 1 7454
+ 7459 51
= 3479 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7458 7465
imp 7466 89
* 3324 955
s 7468
= 665 7469
imp 7470 89
all 7471
imp 7472 89
* 1 7469
+ 7474 112
= 979 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7473 7480
imp 7481 89
* 3324 757
s 7483
= 7 7484
imp 7485 89
all 7486
imp 7487 89
* 1 7484
+ 7489 5
= 785 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7488 7495
imp 7496 89
= 6248 7362
imp 7498 89
all 7499
imp 7500 89
+ 7367 283
= 979 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 7501 7507
imp 7508 89
* 5504 757
s 7510
= 7 7511
imp 7512 89
all 7513
imp 7514 89
* 1 7511
+ 7516 5
= 785 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7515 7522
imp 7523 89
imp 7524 89
imp 7509 7525
imp 7526 89
imp 7497 7527
imp 7482 7528
imp 7467 7529
imp 7452 7530
+ 5579 1
= 7532 757
imp 7533 89
all 7534
imp 7535 89
* 5579 3479
s 7537
= 867 7538
imp 7539 89
all 7540
imp 7541 89
* 1 7538
+ 7543 51
= 3544 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7542 7549
imp 7550 89
* 5579 979
s 7552
= 169 7553
imp 7554 89
all 7555
imp 7556 89
* 1 7553
+ 7558 17
= 3421 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7557 7564
imp 7565 89
* 5579 785
s 7567
= 7 7568
imp 7569 89
all 7570
imp 7571 89
* 1 7568
+ 7573 5
= 955 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7572 7579
imp 7580 89
= 881 7391
imp 7582 89
all 7583
imp 7584 89
+ 7396 168
= 3421 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7585 7591
imp 7592 89
* 5580 785
s 7594
= 7 7595
imp 7596 89
all 7597
imp 7598 89
* 1 7595
+ 7600 5
= 955 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7599 7606
imp 7607 89
imp 7608 89
imp 7593 7609
imp 7610 89
imp 7581 7611
imp 7566 7612
imp 7551 7613
imp 7536 7614
all 7615
= 665 785
imp 7617 89
all 7618
imp 7619 89
= 7 974
imp 7621 89
all 7622
imp 7623 89
+ 980 5
= 979 7625
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 7624 7630
imp 7631 89
= 7 1817
imp 7633 89
all 7634
imp 7635 89
+ 1822 5
= 979 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7636 7642
imp 7643 89
imp 7644 89
imp 4565 7645
imp 7646 89
imp 7632 7647
imp 4532 7648
imp 4553 7649
imp 7620 7650
all 7651
all 7652
spec 7653 364 1999
spec 7616 5 7654
spec 7531 1 7655
mp 3187 7656 1999
= 7 7454
imp 7658 89
all 7659
imp 7660 89
+ 7459 5
= 3479 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7661 7667
imp 7668 89
= 665 6367
imp 7670 89
all 7671
imp 7672 89
+ 6372 112
= 3421 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7673 7679
imp 7680 89
imp 7669 770
imp 7452 7682
= 169 757
imp 7684 89
all 7685
imp 7686 89
imp 7687 4502
all 7688
spec 7689 364 1999
spec 7683 17 7690
mp 3187 7691 1999
mp 7681 7692 1999
mp 6459 6463 7693
mp 493 7694 6498
subst 7669 17 51 7695 1999
mp 6380 7657 7696
mp 6395 7697 1999
mp 6410 7698 1999
mp 6422 1999 1999
intro 7700
intro 7701
mp 6424 7699 7702
intro 7703
dne 7704
mp 6422 7448 7705
subst 3679 127 6 7706 3681
= 169 1652
= 562 3146
imp 7709 89
all 7710
imp 7711 89
+ 3151 127
= 757 7713
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 7712 7718
imp 7719 89
= 1724 7511
imp 7721 89
all 7722
imp 7723 89
+ 7516 364
= 785 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7724 7730
imp 7731 89
imp 7524 2360
imp 7732 7733
= 169 7595
imp 7735 89
all 7736
imp 7737 89
+ 7600 17
= 955 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7738 7744
imp 7745 89
imp 7608 104
imp 7746 7747
all 7748
imp 7632 104
imp 1793 7750
all 7751
all 7752
= 3421 462
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 460 7758
imp 7759 89
= 3421 617
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 616 7765
imp 7766 89
imp 7767 104
imp 7760 7768
all 7769
all 7770
all 7771
spec 630 690 1999
spec 7772 519 7773
spec 7753 563 7774
spec 7749 112 7775
spec 7734 1 7776
mp 7720 7777 1999
mp 3159 1999 1999
intro 7779
intro 7780
mp 6424 7699 7781
intro 7782
dne 7783
mp 3159 7778 7784
subst 3677 112 1 7785 2365
= 5052 1
= 193 1652
= 25 512
imp 7497 7789
imp 7482 7790
= 8 519
imp 7581 7792
imp 7566 7793
all 7794
spec 5984 512 5997
mp 5974 7796 5999
mp 3187 7797 1999
mp 6533 1999 7798
spec 7795 5 7799
spec 7791 1 7800
mp 6395 7801 1999
mp 6410 7802 1999
subst 5708 8 364 7803 5832
refl 563
law 7805
subst 7788 364 8 7804 7806
+ 51 13
= 1 1520
= 1520 1
+ 13 51
= 5063 1
+ 1 2468
+ 5 216
= 7814 2475
spec 34 1 1999
spec 33 51 7816
spec 7815 5 7817
+ 1 2484
= 5067 8
refl 7819
law 7821
subst 7820 2484 2468 2487 7822
= 2138 31
spec 23 1 1999
spec 22 5 7825
spec 7824 51 7826
subst 7812 7819 7813 7823 7827
subst 7812 7813 7808 7818 7828
s 13
= 1 5063
+ 13 0
s 7832
+ 2137 0
s 7834
= 7835 193
add0 13
law 7837
refl 7833
law 7839
subst 7836 7832 13 7838 7840
addS 13 0
law 7842
subst 7812 7833 7830 7841 7843
refl 7811
law 7845
subst 7831 7811 7830 7844 7846
= 1520 193
refl 9
law 7849
subst 7848 8 13 5868 7850
subst 7810 7830 7811 7847 7851
subst 7810 7811 7808 7829 7852
subst 7809 9 7808 7853 7850
= 5091 1
= 5095 216
refl 2475
law 7857
subst 7856 8 13 5868 7858
spec 2473 1 2479
subst 7855 2475 7808 7859 7860
= 5052 13
refl 7
law 7863
subst 7862 6 2468 2505 7864
subst 7787 2474 7808 7861 7865
subst 7787 7808 9 7854 7866
subst 7787 9 563 7807 7867
subst 7708 1 112 7786 7868
subst 7348 6 127 7707 7869
mp 7345 1999 7870
intro 7871
spec 7389 5 7446
mp 7360 7873 1999
= 840 3146
imp 7875 89
all 7876
imp 7877 89
+ 3151 6
= 757 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7878 7884
imp 7885 89
imp 7886 89
imp 3144 7887
= 216 6367
imp 7889 89
all 7890
imp 7891 89
+ 6372 0
= 3421 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7892 7898
imp 7899 89
= 216 7454
imp 7901 89
all 7902
imp 7903 89
+ 7459 0
= 3479 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 7904 7910
imp 7911 89
= 665 7362
imp 7913 89
all 7914
imp 7915 89
+ 7367 112
= 979 7917
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 7916 7922
imp 7923 89
= 840 7511
imp 7925 89
all 7926
imp 7927 89
+ 7516 6
= 785 7929
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 7928 7934
imp 7935 89
imp 7936 89
imp 7924 7937
imp 7938 89
imp 7497 7939
imp 7482 7940
imp 7912 7941
imp 7452 7942
= 216 7538
imp 7944 89
all 7945
imp 7946 89
+ 7543 0
= 3544 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7947 7953
imp 7954 89
= 840 7595
imp 7956 89
all 7957
imp 7958 89
+ 7600 6
= 955 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7959 7965
imp 7966 89
imp 7967 89
imp 7404 7968
imp 7969 89
imp 7581 7970
imp 7566 7971
imp 7955 7972
imp 7536 7973
all 7974
= 840 1817
imp 7976 89
all 7977
imp 7978 89
+ 1822 6
= 979 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7979 7985
imp 7986 89
imp 7987 89
imp 3488 7988
imp 7989 89
imp 7632 7990
imp 4532 7991
imp 4520 7992
imp 7620 7993
all 7994
all 7995
spec 7996 364 1999
spec 7975 5 7997
spec 7943 1 7998
mp 3187 7999 1999
subst 7669 17 0 1999 1999
mp 7900 8000 8001
mp 6395 8002 1999
mp 6410 8003 1999
mp 3144 1999 1999
intro 8005
intro 8006
mp 7888 8004 8007
intro 8008
dne 8009
mp 3144 7874 8010
subst 3679 127 5 8011 3681
= 25 1652
spec 7734 193 7776
mp 7720 8014 1999
mp 7886 1999 1999
intro 8016
intro 8017
mp 7888 8004 8018
intro 8019
dne 8020
mp 7886 8015 8021
subst 3677 112 193 8022 2365
+ 17 6
= 8024 1
+ 17 2468
= 8026 1
spec 2513 1 2519
subst 8027 2475 7808 7859 8028
= 8024 25
= 6 1
spec 15 1 1999
spec 14 51 8032
= 1 2484
= 2484 1
+ 1 0
s 8036
= 2491 193
add0 1
law 8039
refl 8037
law 8041
subst 8038 8036 1 8040 8042
addS 1 0
law 8044
subst 8035 8037 193 8043 8045
refl 5083
law 8047
subst 8034 5083 193 8046 8048
subst 8031 5083 216 8033 8049
+ 5 193
refl 8051
law 8052
subst 8030 193 216 8050 8053
subst 8025 7814 7808 8029 8054
subst 8025 7808 9 7854 8055
subst 8025 9 563 7807 8056
subst 8013 193 112 8023 8057
subst 7348 5 127 8012 8058
mp 7345 1999 8059
intro 8060
mp 7346 7872 8061
intro 8062
dne 8063
mp 7345 1999 8064
intro 8065
gen 8066
mp 7342 7343 8067
intro 8068
dne 8069
mp 7340 1999 8070
intro 8071
gen 8072
mp 7322 7339 8073
intro 8074
dne 8075
mp 7308 1999 8076
intro 8077
gen 8078
mp 7306 7307 8079
intro 8080
dne 8081
intro 8082
intro 8083
gen 8084
gen 8085
intro 8086
intro 8087
gen 8088
mp 7194 7292 8089
intro 8090
intro 8091
intro 8092
intro 8093
intro 8094
gen 8095
gen 8096
gen 8097
gen 8098
gen 8099
gen 8100
gen 8101
mp 933 7186 8102
intro 8103
imp 363 268
imp 229 8105
all 8106
+ 364 17
+ 8108 1
= 8109 5
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8107 8114
imp 8115 89
imp 8116 89
imp 229 8117
imp 8118 89
imp 8119 89
all 8120
+ 512 112
+ 8122 1
= 8123 5
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 271 8128
imp 8129 89
imp 8130 89
imp 229 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
spec 281 113 1999
spec 8136 5 8137
* 563 5
s 8139
= 562 8140
imp 8141 89
all 8142
imp 8143 89
* 1 8140
+ 8145 127
= 17 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8144 8151
imp 8152 89
imp 766 325
imp 6481 8154
all 8155
all 8156
imp 8157 89
imp 8153 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 699 650
imp 683 8167
all 8168
all 8169
imp 8170 89
all 8171
imp 3046 268
imp 229 8173
all 8174
imp 766 650
imp 6481 8176
all 8177
all 8178
imp 8179 89
all 8180
imp 8181 89
imp 6554 8182
imp 8175 8183
imp 229 8184
imp 1221 650
imp 511 8186
all 8187
all 8188
imp 8189 89
all 8190
imp 8191 89
imp 2849 8192
imp 271 8193
imp 229 8194
all 8195
= 955 521
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 518 8201
imp 8202 89
imp 8203 650
imp 511 8204
all 8205
all 8206
imp 8207 89
all 8208
imp 8209 89
imp 5992 8210
imp 271 8211
imp 229 8212
all 8213
all 8214
spec 663 127 1999
spec 8215 112 8216
spec 8196 17 8217
spec 8185 1 8218
mp 229 8219 1999
mp 8107 8220 1999
= 2341 8108
imp 8222 89
all 8223
imp 8224 89
= 2840 8122
imp 8226 89
all 8227
imp 8228 89
imp 8127 6554
imp 8229 8230
= 2845 17
imp 8232 89
all 8233
imp 8234 89
imp 108 2849
imp 8235 8236
all 8237
spec 125 127 1999
spec 8238 5501 8239
spec 8231 1 8240
= 5501 5501
spec 8223 5 1999
refl 5501
law 8244
mp 8242 8243 8245
intro 8246
mp 8225 8241 8247
mp 8113 8248 1999
mp 2345 8221 8249
* 1652 5
s 8251
= 1724 8252
imp 8253 89
all 8254
imp 8255 89
* 1 8252
+ 8257 364
= 17 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8256 8263
imp 8264 89
= 169 690
imp 8266 89
all 8267
imp 8268 89
imp 1221 325
imp 8269 8270
all 8271
all 8272
imp 8273 89
imp 8265 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
* 563 112
s 8283
= 562 8284
imp 8285 89
all 8286
imp 8287 89
* 1 8284
+ 8289 127
= 5 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8288 8295
imp 8296 89
= 7 381
imp 8298 89
all 8299
imp 8300 89
* 1 381
+ 8302 5
= 127 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8301 8308
imp 8309 89
= 112 8303
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 8301 8315
imp 8316 89
imp 8310 8317
imp 6481 8318
all 8319
all 8320
imp 8321 89
imp 8297 8322
imp 8323 89
imp 8324 89
all 8325
imp 3046 416
imp 229 8327
all 8328
imp 5021 497
imp 229 8330
all 8331
* 1652 127
s 8333
= 169 8334
imp 8335 89
all 8336
imp 8337 89
* 1 8334
+ 8339 17
= 5 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8338 8345
imp 8346 89
= 364 521
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 518 8352
imp 8353 89
imp 8354 535
imp 8269 8355
all 8356
all 8357
imp 8358 89
imp 8347 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 264 8364
imp 8332 8365
imp 493 8366
imp 264 368
imp 229 8368
all 8369
= 169 384
imp 8371 89
all 8372
imp 8373 89
+ 814 17
= 5 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8374 8380
imp 8381 89
= 512 692
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 689 8387
imp 8388 89
= 112 692
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 689 8394
imp 8395 89
imp 8389 8396
imp 511 8397
all 8398
all 8399
imp 8400 89
imp 8382 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 363 8406
imp 8370 8407
imp 359 8408
all 8409
spec 551 1 1999
spec 550 5 8411
spec 8410 112 8412
spec 8367 17 8413
mp 225 8414 1999
mp 8329 8415 1999
= 8123 17
imp 8417 89
all 8418
imp 8419 89
= 113 8122
imp 8421 89
all 8422
imp 8423 89
+ 519 127
= 128 8425
imp 8426 89
all 8427
imp 8428 89
+ 8425 1
= 8430 5
imp 8431 89
all 8432
imp 8433 89
imp 8434 635
imp 8429 8435
spec 2354 8108 2355
spec 8436 5 8437
+ 17 364
= 8439 8108
spec 8422 364 1999
spec 2523 364 2524
mp 8440 8441 8442
intro 8443
mp 8424 8438 8444
mp 8420 8445 1999
mp 117 8416 8446
* 3324 5
s 8448
= 3124 8449
imp 8450 89
all 8451
imp 8452 89
* 1 8449
+ 8454 512
= 17 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8453 8460
imp 8461 89
imp 964 325
imp 7687 8463
all 8464
all 8465
imp 8466 89
imp 8462 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
spec 8473 1 1999
imp 766 8317
imp 6481 8477
all 8478
all 8479
imp 8480 89
imp 8297 8481
imp 8482 89
spec 8277 17 1999
mp 8297 1999 1999
= 364 1264
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 1263 8490
imp 8491 89
= 127 1264
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 1263 8497
imp 8498 89
imp 8492 8499
imp 6434 8500
= 364 692
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 689 8506
imp 8507 89
imp 8389 8508
imp 7687 8509
all 8510
spec 8511 5 1999
spec 8501 1 8512
mp 6481 8513 1999
imp 1805 8492
imp 6434 8515
imp 964 8389
imp 7687 8517
all 8518
spec 8519 5 1999
spec 8516 1 8520
mp 6481 8521 1999
mp 766 8522 1999
mp 8310 8514 8523
intro 8524
intro 8525
gen 8526
gen 8527
mp 8480 8485 8528
intro 8529
mp 8483 8484 8530
intro 8531
mp 8279 8476 8532
intro 8533
intro 8534
mp 8321 1999 1999
intro 8536
intro 8537
mp 8323 1999 8538
intro 8539
dne 8540
mp 8321 8535 8541
intro 8542
intro 8485
intro 8544
mp 8323 1999 8545
intro 8546
dne 8547
mp 8297 8543 8548
intro 8549
mp 8324 8550 1999
mp 8475 1999 8551
intro 8552
gen 8553
mp 8326 8447 8554
intro 8555
dne 8556
mp 8282 1999 8557
intro 8558
gen 8559
mp 8172 8250 8560
intro 8561
dne 8562
intro 8563
mp 8113 1999 1999
intro 8565
intro 8566
mp 8115 1999 8567
intro 8568
dne 8569
mp 8113 8564 8570
intro 8571
mp 8107 1999 1999
intro 8573
intro 8574
mp 8115 1999 8575
intro 8576
dne 8577
mp 8107 8572 8578
intro 8579
mp 8116 1999 1999
intro 8581
intro 8582
mp 8118 1999 8583
intro 8584
dne 8585
mp 8116 8580 8586
intro 8587
mp 229 1999 1999
intro 8589
intro 8590
mp 8118 1999 8591
intro 8592
dne 8593
mp 229 8588 8594
intro 8595
mp 8119 8596 1999
mp 8166 1999 8597
intro 8598
gen 8599
mp 8121 8138 8600
intro 8601
dne 8602
gen 8603
gen 8604
gen 8605
gen 8606
mp 716 8104 8607
intro 8608
imp 699 8317
imp 1206 8610
all 8611
all 8612
imp 8613 89
all 8614
imp 8615 89
imp 264 8616
all 8617
= 25 17
imp 8619 89
all 8620
imp 8621 89
spec 8617 5 1999
spec 92 5 1999
mp 8622 8623 8624
intro 8625
= 169 561
imp 8627 89
all 8628
imp 8629 89
imp 8630 8610
all 8631
all 8632
imp 8633 89
all 8634
imp 8635 89
imp 423 8636
imp 8617 8637
all 8638
= 2 17
imp 8640 89
all 8641
imp 8642 89
= 169 0
imp 8644 89
all 8645
imp 8646 89
imp 8647 651
all 8648
all 8649
imp 8650 89
all 8651
imp 8652 89
imp 8643 8653
ind 8617
= 512 8303
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 8301 8660
imp 8661 89
= 0 318
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 307 8667
imp 8668 89
imp 8662 8669
imp 8647 8670
all 8671
all 8672
spec 8651 0 1999
= 665 0
imp 8675 89
all 8676
imp 8677 89
imp 97 1568
imp 8678 8679
spec 6232 0 6233
spec 8680 5 8681
mp 8647 8682 1999
spec 97 5 1999
mp 8643 8683 8684
mp 6222 6223 8685
intro 8686
dne 8687
intro 8688
intro 8689
gen 8690
gen 8691
mp 8673 8674 8692
intro 8693
intro 8694
mp 8654 8655 8695
mp 264 1999 1999
= 169 563
imp 8698 89
all 8699
imp 8700 89
imp 766 535
imp 8701 8702
all 8703
all 8704
imp 8705 89
all 8706
imp 8707 89
imp 1271 89
all 8709
spec 2950 5 2963
imp 7708 89
all 8712
imp 8713 89
imp 1221 8396
imp 8714 8715
all 8716
all 8717
imp 8718 89
all 8719
imp 8720 89
= 169 1460
imp 8722 89
all 8723
imp 8724 89
+ 1465 17
= 5 8726
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8725 8731
imp 8732 89
imp 8508 8396
imp 683 8734
all 8735
all 8736
imp 8737 89
imp 8733 8738
imp 8739 89
imp 8740 89
all 8741
= 59 512
imp 8743 89
all 8744
imp 8745 89
imp 3046 8746
imp 229 8747
all 8748
= 169 1112
imp 8750 89
all 8751
imp 8752 89
+ 1117 17
= 5 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 8753 8759
imp 8760 89
= 512 759
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 756 8766
imp 8767 89
= 112 759
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 756 8773
imp 8774 89
imp 8768 8775
imp 6481 8776
all 8777
all 8778
imp 8779 89
imp 8761 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 3046 8785
imp 8749 8786
imp 3371 8787
= 216 512
imp 8789 89
all 8790
imp 8791 89
= 59 519
imp 8793 89
all 8794
imp 8795 89
imp 264 8796
imp 229 8797
all 8798
= 5 802
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 800 8804
imp 8805 89
= 519 1214
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 1212 8811
imp 8812 89
= 112 1214
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 1212 8818
imp 8819 89
imp 8813 8820
imp 511 8821
all 8822
all 8823
imp 8824 89
imp 8806 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 5021 8830
imp 8799 8831
imp 8792 8832
all 8833
= 690 521
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 518 8839
imp 8840 89
imp 8841 535
imp 511 8842
all 8843
all 8844
imp 8845 89
imp 507 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 264 8851
imp 500 8852
imp 493 8853
all 8854
all 8855
spec 551 5 1999
spec 8856 112 8857
spec 8834 17 8858
spec 8788 1 8859
mp 359 8860 1999
imp 7792 89
all 8862
imp 8863 89
imp 8864 8746
imp 229 8865
spec 8866 1 1999
mp 229 8867 1999
= 128 512
imp 8869 89
all 8870
imp 8871 89
imp 2345 108
imp 4988 8873
spec 125 1 1999
spec 124 112 8875
spec 8874 364 8876
mp 363 8877 1999
mp 8872 8878 1999
mp 5021 8868 8879
intro 8880
intro 8881
gen 8882
mp 371 8861 8883
= 2845 127
imp 8885 89
all 8886
imp 8887 89
= 25 690
imp 8889 89
all 8890
imp 8891 89
imp 5992 108
imp 8892 8893
spec 124 512 8875
spec 8894 112 8895
= 8 690
imp 8897 89
all 8898
imp 8899 89
imp 3670 8900
= 8 757
imp 8902 89
all 8903
imp 8904 89
imp 766 8905
all 8906
= 8 785
imp 8908 89
all 8909
imp 8910 89
imp 2385 8911
all 8912
all 8913
spec 556 512 1999
spec 8914 364 8915
spec 8907 17 8916
spec 8901 1 8917
mp 1271 8918 1999
mp 8864 8896 8919
mp 8888 8920 1999
mp 363 8884 8921
= 169 3324
imp 8923 89
all 8924
imp 8925 89
imp 964 8775
imp 8926 8927
all 8928
all 8929
imp 8930 89
all 8931
imp 8932 89
spec 8931 1 1999
= 5 364
imp 8935 89
= 512 1494
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 1493 8941
imp 8942 89
= 127 1494
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 1493 8948
imp 8949 89
imp 8943 8950
imp 1477 8951
= 364 1214
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 1212 8957
imp 8958 89
imp 8813 8959
imp 8269 8960
all 8961
spec 8962 5 1999
spec 8952 1 8963
mp 683 8964 1999
imp 5214 8943
imp 1477 8966
imp 4093 8813
imp 8269 8968
all 8969
spec 8970 5 1999
spec 8967 1 8971
mp 683 8972 1999
mp 1221 8973 1999
mp 8508 8965 8974
intro 8975
imp 7789 89
all 8977
imp 8978 89
imp 2993 1568
imp 121 8980
spec 210 5 1999
spec 8981 364 8982
= 665 6
imp 8984 89
all 8985
imp 8986 89
imp 8987 121
spec 252 5 1999
spec 8988 364 8989
mp 8714 8990 1999
mp 8979 8983 8991
mp 8936 8992 1999
mp 683 8976 8993
mp 8396 1999 8994
intro 8995
* 6 690
s 8997
= 169 8998
imp 8999 89
all 9000
imp 9001 89
* 1 8998
+ 9003 17
= 127 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9002 9009
imp 9010 89
subst 2763 5 364 1999 2784
= 7 1654
imp 9013 89
all 9014
imp 9015 89
+ 1659 5
= 785 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9016 9022
imp 9023 89
= 127 3347
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 3345 9029
imp 9030 89
= 562 1654
imp 9032 89
all 9033
imp 9034 89
+ 1659 127
= 785 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9035 9041
imp 9042 89
= 1724 3326
imp 9044 89
all 9045
imp 9046 89
+ 3331 364
= 955 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9047 9053
imp 9054 89
= 7 3326
imp 9056 89
all 9057
imp 9058 89
+ 3331 5
= 955 9060
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 9059 9065
imp 9066 89
imp 9067 2360
imp 9055 9068
* 5579 955
s 9070
= 169 9071
imp 9072 89
all 9073
imp 9074 89
* 1 9071
+ 9076 17
= 979 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 9075 9082
imp 9083 89
= 7 9071
imp 9085 89
all 9086
imp 9087 89
+ 9076 5
= 979 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 9088 9094
imp 9095 89
imp 9096 104
imp 9084 9097
all 9098
spec 5310 364 5331
spec 9099 112 9100
spec 9069 1 9101
mp 9043 9102 1999
mp 9024 9103 1999
subst 9031 112 1 9104 1999
intro 9105
* 6 785
s 9107
= 169 9108
imp 9109 89
all 9110
imp 9111 89
* 1 9108
+ 9113 17
= 955 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9112 9119
imp 9120 89
= 1 512
subst 9122 364 5 9012 2873
subst 9121 5 364 9123 1999
mp 9024 9106 9124
subst 9011 364 5 9012 9125
mp 8396 1999 9126
intro 9127
mp 8936 8996 9128
intro 9129
dne 9130
intro 9131
intro 9132
gen 9133
gen 9134
mp 8718 8934 9135
intro 9136
intro 9137
mp 8737 1999 1999
intro 9139
intro 9140
mp 8739 1999 9141
intro 9142
dne 9143
mp 8737 9138 9144
intro 9145
mp 8733 1999 1999
intro 9147
intro 9148
mp 8739 1999 9149
intro 9150
dne 9151
mp 8733 9146 9152
intro 9153
mp 8740 9154 1999
mp 8933 1999 9155
intro 9156
gen 9157
mp 8742 8922 9158
intro 9159
dne 9160
mp 8721 1999 9161
intro 9162
gen 9163
mp 8710 8711 9164
intro 9165
dne 9166
mp 8708 1999 9167
intro 9168
gen 9169
mp 8615 8697 9170
intro 9171
dne 9172
intro 9173
= 25 168
imp 9175 89
all 9176
imp 9177 89
imp 186 108
imp 9178 9179
spec 124 193 8875
spec 9180 17 9181
spec 102 1 1999
mp 102 9182 9183
mp 423 9184 1999
mp 264 9174 9185
intro 9186
intro 9187
gen 9188
mp 8639 8696 9189
mp 8618 8626 9190
intro 9191
intro 9192
intro 9193
gen 9194
gen 9195
gen 9196
gen 9197
mp 664 8609 9198
intro 9199
+ 470 5
= 9201 364
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 616 9206
imp 9207 89
+ 470 17
= 9209 364
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 460 9214
imp 9215 89
= 665 1460
imp 9217 89
all 9218
imp 9219 89
* 1460 1
+ 9221 112
= 9222 512
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9220 9227
imp 9228 89
+ 9221 5
= 9230 512
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 1464 9235
imp 9236 89
imp 9237 2992
imp 9229 9238
* 1112 1
+ 9240 17
= 9241 519
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 8753 9246
imp 9247 89
+ 9240 5
= 9249 519
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 1116 9254
imp 9255 89
imp 9256 104
imp 9248 9257
all 9258
= 587 690
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 586 9264
imp 9265 89
= 289 690
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 287 9271
imp 9272 89
imp 9273 104
imp 9266 9274
all 9275
all 9276
spec 606 127 1999
spec 9277 302 9278
spec 9259 5 9279
spec 9239 1 9280
imp 1473 9237
* 514 1
+ 9283 5
= 9284 519
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 518 9289
imp 9290 89
imp 528 9291
all 9292
= 690 318
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 307 9298
imp 9299 89
= 309 690
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 307 9305
imp 9306 89
imp 9300 9307
all 9308
all 9309
spec 611 127 1999
spec 9310 112 9311
spec 9293 17 9312
spec 9282 5 9313
mp 469 9314 1999
mp 9216 9281 9315
spec 9282 1 9313
mp 624 9317 1999
mp 9208 9316 9318
intro 9319
intro 9320
gen 9321
gen 9322
gen 9323
gen 9324
gen 9325
mp 631 9200 9326
intro 9327
mp 307 1999 1999
intro 9329
intro 9330
mp 324 1999 9331
intro 9332
dne 9333
mp 307 1999 9334
mp 322 1999 1999
intro 9336
intro 9337
mp 324 1999 9338
intro 9339
dne 9340
spec 9211 1 1999
* 428 5
+ 9343 17
= 9344 1
subst 3679 127 318 1999 3681
= 9344 42
= 470 461
spec 66 303 1999
spec 9348 1 9349
refl 309
law 9351
subst 9347 308 317 9350 9352
subst 9345 318 127 9346 9353
mp 310 9342 9354
intro 9355
mp 9213 1999 9356
intro 9357
gen 9358
mp 321 9341 9359
intro 9360
dne 9361
mp 313 9335 9362
intro 9363
intro 9364
gen 9365
gen 9366
gen 9367
gen 9368
mp 612 9328 9369
intro 9370
imp 573 89
all 9372
+ 568 17
= 569 9374
= 7347 2481
= 127 112
imp 9376 9377
+ 1 364
= 9379 13
= 364 5
imp 9380 9381
all 9382
spec 46 112 1999
spec 9383 17 9384
spec 9378 568 9385
* 563 17
+ 9387 127
= 9388 1
* 563 1
+ 9390 112
+ 9387 112
= 9391 9392
imp 264 2992
imp 121 9394
spec 214 5 1999
spec 9395 1 9396
= 665 563
imp 9398 89
all 9399
imp 9400 89
= 562 1652
imp 9402 89
all 9403
imp 9404 89
+ 8139 112
= 9406 512
+ 9390 127
= 9408 512
imp 9409 204
imp 9407 9410
imp 9405 9411
= 1724 3324
imp 9413 89
all 9414
imp 9415 89
+ 8251 127
= 9417 519
* 1652 1
+ 9419 364
= 9420 519
imp 9421 204
imp 9418 9422
imp 9416 9423
all 9424
= 3124 5579
imp 9426 89
all 9427
imp 9428 89
+ 8448 364
= 9430 690
* 3324 1
+ 9432 17
= 9433 690
imp 9434 204
imp 9431 9435
imp 9429 9436
all 9437
all 9438
s 757
= 562 9440
imp 9441 89
all 9442
imp 9443 89
* 5579 5
+ 9445 112
= 9446 757
* 5579 1
+ 9448 17
= 9449 757
imp 9450 204
imp 9447 9451
imp 9444 9452
all 9453
all 9454
all 9455
= 569 785
= 572 785
imp 9458 204
imp 9457 9459
imp 567 9460
all 9461
all 9462
all 9463
all 9464
spec 581 364 1999
spec 9465 127 9466
spec 9456 17 9467
spec 9439 112 9468
spec 9425 1 9469
spec 9412 5 9470
mp 9401 9471 1999
mp 573 9472 1999
mp 570 9473 1999
mp 108 9397 9474
= 1724 1652
imp 9476 89
all 9477
imp 9478 89
= 9388 512
= 9391 512
imp 9481 264
imp 9480 9482
imp 9479 9483
= 3124 3324
imp 9485 89
all 9486
imp 9487 89
+ 8251 364
= 9489 519
+ 9419 127
= 9491 519
imp 9492 204
imp 9490 9493
imp 9488 9494
all 9495
= 5544 5579
imp 9497 89
all 9498
imp 9499 89
+ 8448 512
= 9501 690
imp 9502 9435
imp 9500 9503
all 9504
all 9505
spec 9456 112 9467
spec 9506 17 9507
spec 9496 5 9508
spec 9484 1 9509
mp 567 9510 1999
mp 570 9511 1999
mp 573 9512 1999
mp 204 9475 9513
subst 2763 5 1 9514 2784
subst 2206 1 5 9515 2291
refl 9374
law 9517
subst 9393 5 1 9516 9518
= 1 9406
refl 572
law 9521
subst 9520 572 364 1999 9522
subst 2868 572 9374 9519 9523
subst 9389 364 9374 9524 1999
mp 9375 9386 9525
mp 3052 1999 9526
intro 9527
gen 9528
mp 9373 1999 9529
intro 9530
dne 9531
mp 37 1999 9532
intro 9533
gen 9534
mp 590 1999 9535
intro 9536
dne 9537
intro 9538
mp 598 1999 1999
intro 9540
intro 9541
mp 600 1999 9542
intro 9543
dne 9544
mp 598 9539 9545
intro 9546
mp 287 1999 1999
intro 9548
intro 9549
mp 600 1999 9550
intro 9551
dne 9552
mp 287 9547 9553
intro 9554
mp 601 9555 1999
intro 9556
mp 591 1999 1999
intro 9558
intro 9559
mp 593 1999 9560
intro 9561
dne 9562
mp 591 9557 9563
intro 9564
mp 586 1999 1999
intro 9566
intro 9567
mp 593 1999 9568
intro 9569
dne 9570
mp 586 9565 9571
intro 9572
mp 594 9573 1999
intro 9574
intro 9575
gen 9576
gen 9577
gen 9578
gen 9579
mp 607 9371 9580
intro 9581
s 9388
+ 9583 1
= 9584 9388
imp 9585 89
all 9586
imp 9587 89
spec 181 569 1999
+ 9406 1
= 9590 9388
imp 9591 89
all 9592
imp 9593 89
= 9584 9406
imp 9595 89
all 9596
imp 9597 89
* 1652 112
+ 9599 364
s 9600
+ 9601 1
* 1652 17
+ 9603 127
= 9602 9604
imp 9605 89
all 9606
imp 9607 89
+ 9604 1
= 9609 5
imp 9610 89
all 9611
imp 9612 89
= 9602 5
imp 9614 89
all 9615
imp 9616 89
imp 9613 9617
imp 9608 9618
* 3324 127
+ 9620 512
s 9621
+ 9622 1
= 9623 17
imp 9624 89
all 9625
imp 9626 89
= 9623 5
imp 9628 89
all 9629
imp 9630 89
imp 108 9631
imp 9627 9632
all 9633
s 569
spec 125 9635 1999
spec 9634 572 9636
spec 9619 569 9637
+ 9387 563
+ 9639 1
= 9640 9406
imp 9641 89
all 9642
imp 9643 89
= 9584 9639
imp 9645 89
all 9646
imp 9647 89
+ 9599 1652
= 9602 9649
imp 9650 89
all 9651
imp 9652 89
+ 9649 1
= 9654 5
imp 9655 89
all 9656
imp 9657 89
imp 9658 9617
imp 9653 9659
+ 568 561
spec 9634 9661 9636
spec 9660 572 9662
+ 9387 561
+ 9664 1
= 9665 9639
imp 9666 89
all 9667
imp 9668 89
= 9584 9664
imp 9670 89
all 9671
imp 9672 89
+ 9599 563
= 9602 9674
imp 9675 89
all 9676
imp 9677 89
+ 9674 1
= 9679 5
imp 9680 89
all 9681
imp 9682 89
imp 9683 9617
imp 9678 9684
+ 568 283
spec 9634 9686 9636
spec 9685 9661 9687
= 9635 9686
= 9583 1
imp 9690 9617
spec 110 9635 1999
spec 9691 9686 9692
= 1 9664
addS 568 112
law 9695
refl 9686
law 9697
subst 9694 9686 9635 9696 9698
mp 9689 9693 9699
mp 9673 9688 9700
+ 9387 1
= 9702 9387
imp 9703 89
all 9704
imp 9705 89
+ 9599 1
= 9707 9599
imp 9708 89
all 9709
imp 9710 89
+ 9599 5
= 9679 9712
imp 9713 89
all 9714
imp 9715 89
imp 2859 9716
imp 9711 9717
+ 9620 1
= 9719 9620
imp 9720 89
all 9721
imp 9722 89
+ 9620 17
+ 9724 1
+ 9620 5
= 9725 9726
imp 9727 89
all 9728
imp 9729 89
imp 108 9730
imp 9723 9731
all 9732
* 5579 364
+ 9734 1
= 9735 112
imp 9736 89
all 9737
imp 9738 89
+ 9734 17
+ 9740 1
= 9741 135
imp 9742 89
all 9743
imp 9744 89
imp 108 9745
imp 9739 9746
all 9747
all 9748
spec 144 568 1999
spec 9749 568 9750
spec 9733 283 9751
spec 9718 561 9752
spec 92 568 1999
mp 9706 9753 9754
mp 567 9755 1999
mp 9669 9701 9756
mp 9648 9663 9757
+ 8139 1
= 9759 9406
imp 9760 89
all 9761
imp 9762 89
= 9640 8139
imp 9764 89
all 9765
imp 9766 89
= 9654 9603
imp 9768 89
all 9769
imp 9770 89
+ 9603 1
= 9772 5
imp 9773 89
all 9774
imp 9775 89
imp 9776 9658
imp 9771 9777
+ 9620 3324
+ 9779 1
= 9780 17
imp 9781 89
all 9782
imp 9783 89
= 9780 5
imp 9785 89
all 9786
imp 9787 89
imp 108 9788
imp 9784 9789
all 9790
spec 125 9661 1999
spec 9791 571 9792
spec 9778 572 9793
* 563 168
+ 9795 1
= 9796 8139
imp 9797 89
all 9798
imp 9799 89
= 9640 9795
imp 9801 89
all 9802
imp 9803 89
* 1652 283
= 9654 9805
imp 9806 89
all 9807
imp 9808 89
+ 9805 1
= 9810 5
imp 9811 89
all 9812
imp 9813 89
imp 9814 9658
imp 9809 9815
* 561 6
spec 9791 9817 9792
spec 9816 571 9818
= 9661 9817
= 9639 1
imp 9821 9658
spec 110 9661 1999
spec 9822 9817 9823
= 1 9795
mulS 561 5
law 9826
refl 9817
law 9828
subst 9825 9817 9661 9827 9829
mp 9820 9824 9830
mp 9804 9819 9831
= 1724 563
imp 9833 89
all 9834
imp 9835 89
= 3124 1652
imp 9837 89
all 9838
imp 9839 89
= 9810 8251
imp 9841 89
all 9842
imp 9843 89
imp 1568 9844
imp 9840 9845
= 5544 3324
imp 9847 89
all 9848
imp 9849 89
* 3324 17
+ 9851 1
= 9852 8448
imp 9853 89
all 9854
imp 9855 89
imp 108 9856
imp 9850 9857
all 9858
= 7532 112
imp 9860 89
all 9861
imp 9862 89
* 5579 17
+ 9864 1
= 9865 148
imp 9866 89
all 9867
imp 9868 89
imp 108 9869
imp 9863 9870
all 9871
all 9872
spec 157 561 1999
spec 9873 561 9874
spec 9859 6 9875
spec 9846 1 9876
spec 92 561 1999
mp 9836 9877 9878
mp 186 9879 1999
mp 9800 9832 9880
mp 9767 9794 9881
= 572 572
spec 9761 17 1999
mp 9883 9884 9522
intro 9885
mp 9763 9882 9886
mp 9644 9758 9887
mp 9598 9638 9888
= 572 569
= 9406 1
imp 9891 9613
spec 110 572 1999
spec 9892 569 9893
= 1 9388
refl 569
law 9896
subst 9895 569 364 1999 9897
subst 9891 364 569 9898 1999
mp 9890 9894 9899
mp 9594 9889 9900
mp 9588 9589 9901
intro 9902
imp 204 89
spec 559 1 1999
spec 558 5 9905
mp 9904 9906 1999
mp 186 9903 9907
intro 9908
dne 9909
intro 9910
intro 9911
intro 9912
gen 9913
gen 9914
gen 9915
gen 9916
gen 9917
gen 9918
mp 582 9582 9919
intro 9920
imp 272 264
spec 206 5 1999
spec 9922 1 9923
mp 200 9924 1999
mp 204 3262 9925
imp 2992 121
spec 110 5 1999
spec 9927 1 9928
mp 104 9929 3286
mp 108 1999 9930
intro 9931
mp 3260 9926 9932
intro 9933
gen 9934
gen 9935
mp 560 9921 9936
intro 9937
+ 5 317
= 9939 127
spec 4986 317 1999
* 5 428
+ 17 9942
= 9943 1
spec 2485 317 2486
subst 9944 318 127 9346 9945
mp 9940 9941 9946
intro 9947
mp 4988 1999 9948
intro 9949
gen 9950
mp 321 9341 9951
intro 9952
dne 9953
intro 9954
gen 9955
gen 9956
gen 9957
gen 9958
mp 557 9938 9959
intro 9960
* 6 364
s 9962
* 9963 1
* 1460 17
s 9965
= 9964 9966
imp 9967 89
all 9968
imp 9969 89
imp 2149 9970
all 9971
imp 9972 89
all 9973
imp 204 368
imp 229 9975
all 9976
* 6 512
s 9978
* 9979 1
* 1131 17
s 9981
= 9980 9982
imp 9983 89
all 9984
imp 9985 89
imp 423 9986
all 9987
imp 9988 89
all 9989
imp 9990 89
imp 9977 9991
imp 359 9992
spec 442 17 1999
spec 9993 5 9994
mp 493 9995 1999
mp 500 9996 1999
+ 1465 112
= 5 9998
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 9220 10003
imp 10004 89
imp 699 8396
imp 683 10006
all 10007
all 10008
imp 10009 89
imp 10005 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
s 9343
* 427 364
+ 10017 17
* 10016 10018
+ 364 10019
= 10020 462
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 460 10025
imp 10026 89
* 1112 112
s 10028
* 1111 519
+ 10030 127
* 10029 10031
+ 519 10032
= 10033 521
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
imp 518 10038
imp 10039 89
imp 528 10040
imp 511 10041
all 10042
all 10043
imp 10044 89
imp 10027 10045
imp 10046 89
s 308
* 302 127
+ 10049 5
* 10048 10050
+ 127 10051
spec 10013 10052 1999
= 25 427
imp 10054 89
all 10055
imp 10056 89
imp 121 8987
spec 175 5 1999
spec 10058 302 10059
= 128 427
imp 10061 89
all 10062
imp 10063 89
= 25 127
imp 10065 89
all 10066
imp 10067 89
imp 2345 121
imp 1361 10069
spec 4995 112 4996
spec 10070 302 10071
mp 10068 10072 1999
+ 717 1
= 10074 427
imp 10075 89
all 10076
imp 10077 89
= 128 717
imp 10079 89
all 10080
imp 10081 89
= 2341 1173
imp 10083 89
all 10084
imp 10085 89
+ 1173 1
= 10087 5
imp 10088 89
all 10089
imp 10090 89
imp 10091 2345
imp 10086 10092
spec 6557 1188 6558
spec 10093 302 10094
= 112 1188
spec 2361 1188 2362
= 1 717
spec 56 112 1999
refl 1188
law 10100
subst 10098 1188 112 10099 10101
mp 10096 10097 10102
mp 10082 10095 10103
= 216 283
imp 10105 89
all 10106
imp 10107 89
= 216 561
imp 10109 89
all 10110
imp 10111 89
= 10087 568
imp 10113 89
all 10114
imp 10115 89
imp 2345 10116
imp 10112 10117
= 216 563
imp 10119 89
all 10120
imp 10121 89
+ 732 1
= 10123 8139
imp 10124 89
all 10125
imp 10126 89
imp 108 10127
imp 10122 10128
all 10129
= 10123 148
imp 10131 89
all 10132
imp 10133 89
imp 108 10134
imp 493 10135
all 10136
all 10137
spec 157 51 1999
spec 10138 168 10139
spec 10130 112 10140
spec 10118 112 10141
spec 220 17 1999
mp 10108 10142 10143
mp 2340 10144 5160
mp 10078 10104 10145
mp 10064 10073 10146
mp 10057 10060 10147
mp 460 1999 10148
* 1 10050
+ 10150 127
* 10151 303
+ 10152 5
= 10052 10153
spec 10022 10151 1999
s 470
* 10156 10018
+ 364 10157
* 1 10018
+ 10159 364
* 10160 428
+ 10161 17
= 10158 10162
s 9221
* 1459 512
+ 10165 5
* 10164 10166
+ 512 10167
* 1 10166
+ 10169 512
* 10170 1460
+ 10171 5
= 10168 10172
all 10173
s 9240
* 1111 17
+ 10176 5
* 10175 10177
+ 17 10178
* 1 10177
+ 10180 17
* 10181 1112
+ 10182 5
= 10179 10183
all 10184
all 10185
spec 455 302 1999
spec 10186 127 10187
spec 10174 5 10188
spec 10163 1 10189
mp 10154 10155 10190
intro 10191
mp 10024 10149 10192
intro 10193
mp 10027 1999 10194
= 9283 10032
imp 10196 89
all 10197
imp 10198 89
* 796 1
= 10200 5
imp 10201 89
all 10202
imp 10203 89
= 5699 802
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 800 10209
imp 10210 89
imp 10204 10211
imp 809 10212
+ 10165 112
* 9966 10214
* 2616 1
= 10216 5
imp 10217 89
all 10218
imp 10219 89
= 5884 2622
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 2620 10225
imp 10226 89
imp 10220 10227
imp 2629 10228
all 10229
* 780 1
= 10231 5
imp 10232 89
all 10233
imp 10234 89
+ 785 5
= 10236 993
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 992 10241
imp 10242 89
imp 10235 10243
imp 1000 10244
all 10245
all 10246
+ 955 5
= 10248 462
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 460 10253
imp 10254 89
imp 474 10255
imp 7215 10256
all 10257
all 10258
all 10259
spec 488 512 1999
spec 10260 364 10261
spec 10247 5 10262
spec 10230 1 10263
spec 10213 10215 10264
mp 528 10265 1999
= 9283 10029
imp 10267 89
all 10268
imp 10269 89
* 1669 127
s 10271
= 10200 10272
imp 10273 89
all 10274
imp 10275 89
* 10272 5
= 10200 10277
imp 10278 89
all 10279
imp 10280 89
imp 10276 10281
= 10216 17
imp 10283 89
all 10284
imp 10285 89
= 10216 69
imp 10287 89
all 10288
imp 10289 89
imp 10286 10290
all 10291
spec 249 9963 1999
spec 10292 9966 10293
spec 10282 10214 10294
= 7 512
imp 10296 89
all 10297
imp 10298 89
* 3705 1
= 10300 10272
imp 10301 89
all 10302
imp 10303 89
imp 10299 10304
spec 10305 5 1999
mp 511 10306 1999
mp 10270 10295 10307
mp 10199 10266 10308
intro 10309
intro 10310
gen 10311
gen 10312
mp 10044 10195 10313
intro 10314
mp 10047 10053 10315
intro 10316
mp 10015 1999 10317
intro 10318
gen 10319
mp 9974 9997 10320
intro 10321
dne 10322
intro 10323
intro 10324
intro 10325
gen 10326
gen 10327
gen 10328
gen 10329
mp 552 9961 10330
intro 10331
mp 460 1999 1999
intro 10333
intro 10334
mp 468 1999 10335
intro 10336
dne 10337
mp 460 1999 10338
mp 466 1999 1999
intro 10340
intro 10341
mp 468 1999 10342
intro 10343
dne 10344
+ 512 17
= 10346 9998
imp 10347 89
all 10348
imp 10349 89
= 9221 17
imp 10351 89
all 10352
+ 519 112
+ 1117 127
= 10354 10355
imp 10356 89
all 10357
imp 10358 89
* 8 1460
+ 10360 112
= 10346 10361
spec 10357 8 1999
* 18 1112
+ 10364 127
= 2481 10365
* 5 1460
+ 10367 112
= 1 519
refl 512
law 10370
subst 10369 512 10368 1999 10371
* 17 1112
+ 10373 127
+ 10374 1
= 10375 10365
* 1112 5
= 1 10377
refl 9221
law 10379
subst 10378 9221 17 1999 10380
subst 3053 17 9221 10381 3055
+ 10374 10377
= 10383 1
* 127 364
* 1 10385
* 1 364
* 5 10385
* 5 364
+ 10389 112
+ 10388 10390
+ 5 10391
+ 10387 10392
+ 10386 10393
+ 1 10394
= 1 10365
= 10365 1
+ 10388 10389
+ 5 10398
+ 10387 10399
+ 10386 10400
+ 1 10401
+ 10402 112
* 364 512
* 5 10404
* 5 512
* 17 10404
* 17 512
+ 10407 10408
+ 17 10409
+ 10406 10410
+ 10405 10411
+ 5 10412
+ 10413 127
= 10414 1
+ 10401 112
+ 1 10416
+ 10412 127
+ 5 10418
= 10419 8
= 10418 1
+ 10400 112
+ 10386 10422
+ 10411 127
+ 10405 10424
+ 10405 1
= 10425 10426
= 10424 1
+ 10399 112
+ 10387 10429
+ 10410 127
+ 10406 10431
+ 10406 1
= 10432 10433
= 10431 1
+ 10398 112
+ 5 10436
+ 10409 127
+ 17 10438
= 10439 25
+ 10409 1
+ 10408 1
+ 10407 10442
= 10441 10443
* 512 519
* 112 10445
+ 10446 5
+ 10447 1
+ 10446 8
= 10448 10449
all 10450
spec 23 10388 1999
spec 10451 10389 10452
spec 10444 112 10453
refl 10437
law 10455
subst 10440 10436 10391 10454 10456
+ 10410 1
+ 17 10441
= 10458 10459
spec 5077 10398 5078
spec 10460 112 10461
subst 10435 10437 10392 10457 10462
refl 10430
law 10464
subst 10434 10429 10392 10463 10465
+ 10411 1
+ 10406 10458
= 10467 10468
* 17 519
+ 10470 5
+ 10471 1
+ 10470 8
= 10472 10473
all 10474
spec 23 10387 1999
spec 10475 10399 10476
spec 10469 112 10477
subst 10428 10430 10393 10466 10478
refl 10423
law 10480
subst 10427 10422 10393 10479 10481
+ 10412 1
+ 10405 10467
= 10483 10484
* 17 10445
+ 10486 5
+ 10487 1
+ 10486 8
= 10488 10489
all 10490
spec 23 10386 1999
spec 10491 10400 10492
spec 10485 112 10493
subst 10421 10423 10394 10482 10494
refl 10417
law 10496
subst 10420 10416 10394 10495 10497
+ 10413 1
+ 5 10483
= 10499 10500
spec 22 10401 7825
spec 10501 112 10502
subst 10415 10417 10395 10498 10503
= 10365 7347
= 10364 1
+ 10385 364
+ 51 10507
* 13 10508
+ 10404 512
+ 51 10510
* 2137 10511
= 10512 1
+ 10386 10387
+ 1 10514
+ 10515 10399
+ 10405 10406
+ 5 10517
+ 10518 10410
= 10519 1
+ 10514 10399
+ 1 10521
+ 10517 10410
+ 5 10523
= 10524 8
+ 10517 1
+ 10405 10433
= 10526 10527
spec 10491 10387 10492
spec 10528 10399 10529
refl 10522
law 10531
subst 10525 10521 10401 10530 10532
+ 10518 1
+ 5 10526
= 10534 10535
spec 22 10514 7825
spec 10536 10399 10537
subst 10520 10522 10402 10533 10538
* 1 10508
* 5 10508
+ 10540 10541
* 5 10511
* 17 10511
+ 10543 10544
= 10545 1
+ 10515 10541
+ 10518 10544
= 10548 10534
= 10544 1
* 5 51
* 5 10507
+ 10551 10552
* 17 51
* 17 10510
+ 10554 10555
= 10556 1
+ 5 10552
+ 17 10555
= 10559 25
+ 10404 1
* 17 10561
+ 10407 70
= 10562 10563
* 112 8
+ 148 238
= 10565 10566
all 10567
spec 74 5 1999
spec 10568 10385 10569
spec 10564 364 10570
refl 10558
law 10572
subst 10560 10552 10398 10571 10573
+ 1 10555
= 10556 10575
spec 53 5 1999
refl 10553
law 10578
subst 10576 10551 5 10577 10579
subst 10557 10558 10399 10574 10580
* 17 216
+ 10554 70
= 10582 10583
spec 10568 51 10569
spec 10584 10507 10585
subst 10550 10553 10399 10581 10586
refl 10547
law 10588
subst 10549 10541 10399 10587 10589
+ 1 10544
= 10545 10591
= 10543 1
* 1 10507
+ 52 10594
* 5 10510
+ 10551 10596
= 10597 1
+ 1 10594
+ 5 10596
= 10600 8
* 5 10561
+ 10405 59
= 10602 10603
spec 74 1 1999
spec 73 10385 10605
spec 10604 364 10606
refl 10599
law 10608
subst 10601 10594 10514 10607 10609
+ 1 10596
= 10597 10611
spec 53 1 1999
refl 10595
law 10614
subst 10612 52 1 10613 10615
subst 10598 10599 10515 10610 10616
* 5 216
+ 10551 59
= 10618 10619
spec 73 51 10605
spec 10620 10507 10621
subst 10593 10595 10515 10617 10622
refl 10542
law 10624
subst 10592 10540 10515 10623 10625
subst 10546 10547 10516 10590 10626
* 2137 1
+ 59 70
= 10628 10629
spec 80 1 1999
spec 79 5 10631
spec 10630 10508 10632
subst 10513 10542 10516 10627 10633
subst 10513 10516 10402 10539 10634
* 13 1460
* 2137 1112
= 10637 10628
= 1112 1
+ 10507 51
+ 10510 51
= 10641 1
+ 51 364
+ 10385 10643
+ 10404 216
+ 51 10561
= 10645 10646
+ 10445 8
+ 10445 1
+ 5 10649
= 10648 10650
all 10651
spec 34 10385 1999
spec 10652 51 10653
spec 10647 364 10654
+ 364 51
+ 10385 10656
+ 512 51
+ 10404 10658
= 10659 10561
+ 1 512
= 2840 10661
spec 15 364 1999
spec 10662 51 10663
refl 10657
law 10665
subst 10660 10656 10643 10664 10666
+ 10510 1
+ 10404 2840
= 10668 10669
+ 10445 5
+ 10671 1
= 10672 10648
all 10673
spec 23 10385 1999
spec 10674 364 10675
spec 10670 51 10676
subst 10642 10657 10644 10667 10677
subst 10642 10644 10508 10655 10678
s 10507
= 1 10641
+ 10507 0
s 10682
+ 10510 0
s 10684
= 10685 193
add0 10507
law 10687
refl 10683
law 10689
subst 10686 10682 10507 10688 10690
addS 10507 0
law 10692
subst 10642 10683 10680 10691 10693
refl 10640
law 10695
subst 10681 10640 10680 10694 10696
= 1112 193
= 1111 1
+ 51 127
* 10700 364
* 10643 512
= 10702 1
+ 364 10385
spec 10662 10385 10663
+ 1173 10385
+ 934 10404
+ 1 10404
= 10707 10708
spec 56 364 1999
refl 10706
law 10711
subst 10709 1173 364 10710 10712
* 10643 1
* 364 1
+ 55 10715
= 10714 10716
spec 7140 127 7141
spec 10717 364 10718
subst 10703 10706 10704 10713 10719
subst 10703 10704 10507 10705 10720
* 1 512
= 1111 10722
= 563 1
+ 127 51
= 2341 9379
spec 15 127 1999
spec 10726 51 10727
= 1 10656
= 10656 1
s 2299
s 2311
= 10732 193
refl 10731
law 10734
subst 10733 2299 127 5251 10735
addS 127 0
law 10737
subst 10730 10731 561 10736 10738
refl 10725
law 10740
subst 10729 10725 561 10739 10741
subst 10724 10725 10700 10728 10742
refl 1459
law 10744
subst 10723 561 10700 10743 10745
subst 10699 10701 10507 10721 10746
refl 1460
law 10748
subst 10698 1459 10507 10747 10749
subst 10639 10680 10640 10697 10750
subst 10639 10640 10508 10679 10751
refl 10636
law 10753
subst 10638 1460 10508 10752 10754
= 10364 1117
refl 10360
law 10757
subst 10756 8 13 5868 10758
subst 10506 10636 10509 10755 10759
subst 10506 10509 10402 10635 10760
refl 10361
law 10762
subst 10505 10360 10402 10761 10763
subst 10397 10403 10395 10504 10764
subst 10396 10361 10395 10765 10763
+ 10392 10515
+ 10408 127
+ 10407 10768
+ 17 10769
+ 10770 10518
= 10771 1
+ 10387 10391
+ 10386 10773
+ 1 10774
+ 5 10775
+ 10406 10769
+ 10405 10777
+ 5 10778
+ 17 10779
= 10780 1
+ 5 10774
+ 1 10782
+ 17 10778
+ 5 10784
= 10785 8
= 10784 1
+ 5 10773
+ 10386 10788
+ 17 10777
+ 10405 10790
= 10791 10426
+ 17 10433
+ 10406 25
= 10793 10794
spec 2517 10387 2518
spec 10795 10391 10796
refl 10789
law 10798
subst 10792 10788 10393 10797 10799
+ 17 10426
+ 10405 25
= 10801 10802
spec 2517 10386 2518
spec 10803 10773 10804
subst 10787 10789 10394 10800 10805
refl 10783
law 10807
subst 10786 10782 10394 10806 10808
spec 32 10774 5880
subst 10781 10783 10395 10809 10810
+ 10391 10515
+ 5 10812
+ 10769 10518
+ 17 10814
= 10815 25
= 10814 1
+ 10387 10390
+ 10386 10818
+ 1 10819
+ 10388 10820
+ 10406 10768
+ 10405 10822
+ 5 10823
+ 10407 10824
= 10825 1
+ 10388 10819
+ 1 10827
+ 10407 10823
+ 5 10829
= 10830 8
= 10829 1
+ 10388 10818
+ 10386 10833
+ 10407 10822
+ 10405 10835
= 10836 10426
+ 10407 10433
+ 10407 1
+ 10406 10839
= 10838 10840
+ 10446 1
+ 5 10842
= 10449 10843
all 10844
spec 34 10388 1999
spec 10845 10387 10846
spec 10841 10390 10847
refl 10834
law 10849
subst 10837 10833 10773 10848 10850
+ 10407 10426
+ 10405 10839
= 10852 10853
spec 10845 10386 10846
spec 10854 10818 10855
subst 10832 10834 10774 10851 10856
refl 10828
law 10858
subst 10831 10827 10774 10857 10859
+ 10407 8
+ 5 10839
= 10861 10862
spec 10845 1 10846
spec 10863 10819 10864
subst 10826 10828 10775 10860 10865
+ 10390 10515
+ 10388 10867
+ 10768 10518
+ 10407 10869
= 10870 10839
= 10869 1
+ 10387 112
+ 10386 10873
+ 1 10874
+ 10389 10875
+ 10406 127
+ 10405 10877
+ 5 10878
+ 10408 10879
= 10880 1
+ 10389 10874
+ 1 10882
+ 10408 10878
+ 5 10884
= 10885 8
= 10884 1
+ 10389 10873
+ 10386 10888
+ 10408 10877
+ 10405 10890
= 10891 10426
+ 10408 10433
+ 10406 10442
= 10893 10894
* 112 519
+ 10896 8
+ 10896 1
+ 5 10898
= 10897 10899
all 10900
spec 34 10389 1999
spec 10901 10387 10902
spec 10895 112 10903
refl 10889
law 10905
subst 10892 10888 10818 10904 10906
+ 10408 10426
+ 10405 10442
= 10908 10909
spec 10901 10386 10902
spec 10910 10873 10911
subst 10887 10889 10819 10907 10912
refl 10883
law 10914
subst 10886 10882 10819 10913 10915
+ 10408 8
+ 5 10442
= 10917 10918
spec 10901 1 10902
spec 10919 10874 10920
subst 10881 10883 10820 10916 10921
+ 112 10515
+ 10389 10923
+ 127 10518
+ 10408 10925
= 10926 10442
= 10925 1
+ 112 10514
+ 1 10929
+ 127 10517
+ 5 10931
= 10932 8
= 10931 1
+ 112 10387
+ 10386 10935
+ 127 10406
+ 10405 10937
= 10938 10426
= 128 7347
spec 15 112 1999
spec 10940 10387 10941
refl 10936
law 10943
subst 10939 10935 10873 10942 10944
+ 127 10426
+ 10405 128
= 10946 10947
+ 364 8
+ 5 2341
= 10949 10950
all 10951
spec 34 112 1999
spec 10952 10386 10953
spec 10948 10387 10954
subst 10934 10936 10874 10945 10955
refl 10930
law 10957
subst 10933 10929 10874 10956 10958
+ 127 8
+ 5 128
= 10960 10961
spec 10952 1 10953
spec 10962 10514 10963
subst 10928 10930 10875 10959 10964
refl 10924
law 10966
subst 10927 10923 10875 10965 10967
+ 10768 1
+ 10408 128
= 10969 10970
+ 10896 5
+ 10972 1
= 10973 10897
all 10974
spec 23 10389 1999
spec 10975 112 10976
spec 10971 10515 10977
subst 10872 10924 10876 10968 10978
subst 10872 10876 10820 10922 10979
refl 10868
law 10981
subst 10871 10867 10820 10980 10982
+ 10769 1
+ 10407 10969
= 10984 10985
spec 10451 10390 10452
spec 10986 10515 10987
subst 10817 10868 10821 10983 10988
subst 10817 10821 10775 10866 10989
refl 10813
law 10991
subst 10816 10812 10775 10990 10992
+ 10770 1
+ 17 10984
= 10994 10995
spec 5077 10391 5078
spec 10996 10515 10997
subst 10772 10813 10776 10993 10998
subst 10772 10776 10395 10811 10999
+ 10392 9221
+ 10770 10377
= 11002 10994
= 10377 1
* 10508 1
* 10511 5
= 11006 1
* 10507 1
+ 55 11008
* 10510 5
+ 7117 11010
= 11011 1
+ 1 11008
+ 5 11010
= 11014 8
= 11010 1
* 10385 1
+ 11017 10715
* 10404 5
* 512 5
+ 11019 11020
= 11021 1
+ 10386 10715
+ 10405 11020
= 11024 10426
* 512 1
= 11026 10722
spec 66 364 1999
spec 11027 1 11028
refl 11023
law 11030
subst 11025 10715 10387 11029 11031
+ 1 11020
= 11021 11033
= 11019 1
* 127 10387
* 364 10406
= 11037 1
* 1 127
* 11039 364
* 10389 1
* 5 10715
= 11041 11042
spec 86 1 1999
spec 85 127 11044
spec 11043 364 11045
* 127 1
* 11047 364
* 364 5
* 11049 512
= 11050 10722
= 10715 10387
spec 66 127 1999
spec 11052 1 11053
refl 11048
law 11055
subst 11051 11047 11039 11054 11056
= 1 11050
* 11049 1
* 364 59
= 11059 11060
* 11020 1
* 512 59
= 11062 11063
all 11064
spec 86 127 1999
spec 11065 1 11066
spec 11061 364 11067
subst 11058 11048 11036 11068 11056
subst 11038 11048 11040 11057 11069
subst 11038 11040 10386 11046 11070
* 127 10715
* 364 11020
= 11073 10715
refl 11072
law 11075
subst 11074 10715 10387 11029 11076
* 10404 1
* 364 11026
= 11078 11079
spec 11065 364 11066
spec 11080 1 11081
subst 11035 11072 11036 11077 11082
subst 11035 11036 10386 11071 11083
refl 11018
law 11085
subst 11034 11017 10386 11084 11086
subst 11022 11023 10514 11032 11087
* 10510 1
+ 11078 11026
= 11089 11090
* 10671 1
* 10445 1
+ 11093 59
= 11092 11094
all 11095
spec 80 10385 1999
spec 11096 364 11097
spec 11091 1 11098
subst 11016 11018 10514 11088 11099
refl 11013
law 11101
subst 11015 11008 10514 11100 11102
+ 1 11010
= 11011 11104
spec 56 1 1999
refl 11009
law 11107
subst 11105 55 1 11106 11108
subst 11012 11013 10515 11103 11109
* 10511 1
+ 55 11089
= 11111 11112
spec 7140 10507 7141
spec 11113 1 11114
subst 11007 11009 10515 11110 11115
= 10377 64
subst 11117 1460 10508 10752 10380
subst 11004 11005 10515 11116 11118
refl 11001
law 11120
subst 11003 9221 10515 11119 11121
+ 1 10377
= 10383 11123
= 10374 1
= 10374 7347
= 10373 1
= 10373 70
refl 10367
law 11129
subst 11128 1460 10508 10752 11130
subst 11127 10541 10399 10587 11131
refl 10368
law 11133
subst 11126 10367 10399 11132 11134
subst 11125 10429 10392 10463 11135
+ 10368 9221
refl 11137
law 11138
subst 11124 10368 10392 11136 11139
subst 10384 11001 10767 11122 11140
subst 10384 10767 10395 11000 11141
subst 10384 10395 10361 10766 11142
subst 10376 9221 17 10382 11143
subst 10366 10368 512 10372 11144
mp 10362 10363 11145
intro 11146
mp 10359 1999 11147
intro 11148
gen 11149
mp 10353 1999 11150
intro 11151
dne 11152
mp 10350 1999 11153
intro 11154
gen 11155
mp 465 10345 11156
intro 11157
dne 11158
mp 479 10339 11159
intro 11160
intro 11161
intro 11162
gen 11163
gen 11164
gen 11165
gen 11166
gen 11167
mp 489 10332 11168
intro 11169
* 127 112
+ 11171 17
* 666 11172
+ 112 11173
= 11174 1
* 5 112
* 1 11176
* 17 112
* 1 11178
* 112 112
* 17 11180
* 1 11181
+ 17 11178
+ 5 11183
+ 11182 11184
+ 11179 11185
+ 11177 11186
+ 64 11187
* 5 11172
+ 11189 112
* 11190 561
+ 11191 17
= 1 11192
= 11192 1
+ 11182 11183
+ 11179 11195
+ 11177 11196
+ 64 11197
+ 11198 5
* 5 17
* 17 127
* 5 11201
* 112 127
* 5 11203
* 127 127
* 112 11205
* 5 11206
+ 112 11203
+ 11207 11208
+ 11204 11209
+ 11202 11210
+ 11200 11211
+ 11212 17
= 11213 1
+ 11197 5
+ 64 11215
+ 11211 17
+ 11200 11217
+ 11200 1
= 11218 11219
= 11217 1
+ 11196 5
+ 11177 11222
+ 11210 17
+ 11202 11224
+ 11202 1
= 11225 11226
= 11224 1
+ 11195 5
+ 11179 11229
+ 11209 17
+ 11204 11231
+ 11204 1
= 11232 11233
= 11231 1
+ 11183 5
+ 11182 11236
+ 11208 17
+ 11207 11238
+ 11207 1
= 11239 11240
= 11238 1
+ 5 11178
+ 17 11243
+ 112 25
= 11245 5074
all 10962
spec 34 17 1999
spec 11247 5 11248
spec 11246 11178 11249
+ 11178 5
+ 17 11251
+ 11203 17
+ 112 11253
= 11254 113
+ 11203 1
+ 1 11203
= 11256 11257
spec 15 11178 1999
spec 11258 5 11259
refl 11252
law 11261
subst 11255 11251 11243 11260 11262
+ 11208 1
+ 112 11256
= 11264 11265
+ 5501 1
= 11267 10960
all 11268
spec 23 17 1999
spec 11269 11178 11270
spec 11266 5 11271
subst 11242 11252 11244 11263 11272
subst 11242 11244 11184 11250 11273
refl 11237
law 11275
subst 11241 11236 11184 11274 11276
+ 11209 1
+ 11207 11264
= 11278 11279
* 364 364
* 127 11281
* 17 11282
+ 11283 5
+ 11284 1
+ 11283 8
= 11285 11286
all 11287
spec 23 11182 1999
spec 11288 11183 11289
spec 11280 5 11290
subst 11235 11237 11185 11277 11291
refl 11230
law 11293
subst 11234 11229 11185 11292 11294
+ 11210 1
+ 11204 11278
= 11296 11297
* 17 10385
+ 11299 5
+ 11300 1
+ 11299 8
= 11301 11302
all 11303
spec 23 11179 1999
spec 11304 11195 11305
spec 11298 5 11306
subst 11228 11230 11186 11295 11307
refl 11223
law 11309
subst 11227 11222 11186 11308 11310
+ 11211 1
+ 11202 11296
= 11312 11313
* 112 364
* 17 11315
+ 11316 5
+ 11317 1
+ 11316 8
= 11318 11319
all 11320
spec 23 11177 1999
spec 11321 11196 11322
spec 11314 5 11323
subst 11221 11223 11187 11311 11324
refl 11216
law 11326
subst 11220 11215 11187 11325 11327
+ 11212 1
+ 11200 11312
= 11329 11330
+ 11251 1
+ 11178 8
= 11332 11333
all 11334
spec 23 64 1999
spec 11335 11197 11336
spec 11331 5 11337
subst 11214 11216 11188 11328 11338
= 11192 42
= 11191 1
+ 11179 17
+ 64 11342
* 11343 5092
+ 11204 112
+ 11200 11345
* 11346 10700
= 11347 1
+ 64 11177
+ 11349 11196
+ 11200 11202
+ 11351 1
+ 11200 11226
= 11352 11353
spec 11335 11177 11336
spec 11354 11196 11355
* 64 5092
* 11342 5092
+ 11357 11358
* 11200 10700
* 11345 10700
+ 11360 11361
= 11362 1
+ 11349 11358
+ 11351 11361
= 11365 11352
= 11361 1
+ 11179 11182
+ 11368 11183
+ 11204 11207
+ 11370 1
+ 11204 11240
= 11371 11372
spec 11304 11182 11305
spec 11373 11183 11374
* 11179 5092
* 17 5092
+ 11376 11377
* 11204 10700
* 112 10700
+ 11379 11380
= 11381 1
+ 11368 11377
+ 11370 11380
= 11384 11371
= 11380 1
+ 10554 11178
* 112 51
+ 11388 11203
= 11389 11257
spec 53 17 1999
refl 11387
law 11392
subst 11390 10554 17 11391 11393
* 112 216
+ 11388 238
= 11395 11396
* 127 8
* 127 5
+ 11399 11047
= 11398 11400
all 11401
spec 74 17 1999
spec 11402 51 11403
spec 11397 112 11404
subst 11386 11387 11183 11394 11405
refl 11383
law 11407
subst 11385 11377 11183 11406 11408
+ 1 11380
= 11381 11410
= 11379 1
* 11179 51
* 11179 112
+ 11413 11414
* 11204 51
* 11204 127
+ 11416 11417
= 11418 1
+ 11179 11414
+ 11204 11417
= 11421 11233
= 11417 1
* 11178 112
* 1 11424
* 11203 127
* 5 11426
= 11427 59
* 11203 1
* 112 11047
= 11429 11430
* 11399 1
* 127 59
= 11432 11433
all 11434
spec 86 17 1999
spec 11435 112 11436
spec 11431 112 11437
refl 11425
law 11439
subst 11428 11424 11181 11438 11440
* 11204 1
* 5 11429
= 11442 11443
spec 85 11178 11044
spec 11444 112 11445
subst 11423 11425 11182 11441 11446
refl 11420
law 11448
subst 11422 11414 11182 11447 11449
+ 1 11417
= 11418 11451
spec 53 11179 1999
refl 11415
law 11454
subst 11452 11413 11179 11453 11455
subst 11419 11420 11368 11450 11456
* 11204 216
+ 11416 11442
= 11458 11459
* 11299 8
* 11299 5
* 11299 1
+ 11462 11463
= 11461 11464
all 11465
spec 74 11179 1999
spec 11466 51 11467
spec 11460 112 11468
subst 11412 11415 11368 11457 11469
refl 11378
law 11471
subst 11411 11376 11368 11470 11472
subst 11382 11383 11369 11409 11473
* 11345 1
+ 11442 238
= 11475 11476
* 11300 1
+ 11463 59
= 11478 11479
all 11480
spec 80 11179 1999
spec 11481 17 11482
spec 11477 5092 11483
subst 11367 11378 11369 11474 11484
subst 11367 11369 11196 11375 11485
refl 11364
law 11487
subst 11366 11358 11196 11486 11488
+ 1 11361
= 11362 11490
= 11360 1
* 64 51
* 64 112
+ 11493 11494
* 11200 51
* 11200 127
+ 11496 11497
= 11498 1
+ 64 11494
+ 11200 11497
= 11501 11219
* 11200 1
* 5 70
= 11503 11504
spec 85 5 11044
spec 11505 112 11506
refl 11500
law 11508
subst 11502 11494 11177 11507 11509
+ 1 11497
= 11498 11511
spec 53 64 1999
refl 11495
law 11514
subst 11512 11493 64 11513 11515
subst 11499 11500 11349 11510 11516
* 11200 216
+ 11496 11503
= 11518 11519
* 11178 8
* 11178 5
* 11178 1
+ 11522 11523
= 11521 11524
all 11525
spec 74 64 1999
spec 11526 51 11527
spec 11520 112 11528
subst 11492 11495 11349 11517 11529
refl 11359
law 11531
subst 11491 11357 11349 11530 11532
subst 11363 11364 11350 11489 11533
* 11346 1
+ 11503 11475
= 11535 11536
* 11251 1
+ 11523 59
= 11538 11539
all 11540
spec 80 64 1999
spec 11541 11342 11542
spec 11537 5092 11543
subst 11348 11359 11350 11534 11544
subst 11348 11350 11198 11356 11545
* 11343 283
* 11346 561
= 11548 11535
= 561 1
spec 10940 51 10941
= 1 10725
= 10725 1
= 10731 193
add0 112
law 11555
refl 2529
law 11557
subst 11554 2293 112 11556 11558
addS 112 0
law 11560
subst 11553 2529 283 11559 11561
refl 2526
law 11563
subst 11552 2526 283 11562 11564
subst 11550 2526 5092 11551 11565
refl 11547
law 11567
subst 11549 283 5092 11566 11568
* 1 561
= 11191 11570
= 11190 1
+ 64 11179
+ 11573 17
+ 11200 11204
+ 11575 1
+ 11200 11233
= 11576 11577
spec 11335 11179 11336
spec 11578 17 11579
= 11190 2481
= 11189 1
* 1 11243
* 5 25
+ 11200 59
= 11584 11585
spec 73 5 10605
spec 11586 11178 11587
= 11189 59
= 11172 1
= 11172 42
= 11047 11039
spec 66 112 1999
spec 11592 17 11593
refl 445
law 11595
subst 11591 348 11178 11594 11596
subst 11590 11251 11243 11260 11597
refl 448
law 11599
subst 11589 445 11243 11598 11600
subst 11582 11583 11573 11588 11601
refl 449
law 11603
subst 11581 448 11573 11602 11604
subst 11572 11574 11343 11580 11605
refl 450
law 11607
subst 11571 449 11343 11606 11608
subst 11341 11547 11344 11569 11609
subst 11341 11344 11198 11546 11610
refl 451
law 11612
subst 11340 450 11198 11611 11613
subst 11194 11199 11188 11339 11614
subst 11193 451 11188 11615 11613
+ 11182 11243
+ 11179 11617
+ 11177 11618
+ 64 11619
+ 17 11620
+ 17 11203
+ 11207 11622
+ 11204 11623
+ 11202 11624
+ 11200 11625
+ 112 11626
= 11627 1
+ 17 11619
+ 64 11629
+ 112 11625
+ 11200 11631
= 11632 11219
= 11631 1
+ 17 11618
+ 11177 11635
+ 112 11624
+ 11202 11637
= 11638 11226
= 11637 1
+ 17 11617
+ 11179 11641
+ 112 11623
+ 11204 11643
= 11644 11233
= 11643 1
+ 11182 11244
+ 112 11622
+ 11207 11648
= 11649 11240
refl 11647
law 11651
subst 11650 11244 11184 11250 11652
+ 112 11240
+ 11207 113
= 11654 11655
spec 11247 11182 11248
spec 11656 11243 11657
subst 11646 11647 11185 11653 11658
refl 11642
law 11660
subst 11645 11641 11185 11659 11661
+ 112 11233
+ 11204 113
= 11663 11664
spec 11247 11179 11248
spec 11665 11617 11666
subst 11640 11642 11186 11662 11667
refl 11636
law 11669
subst 11639 11635 11186 11668 11670
+ 112 11226
+ 11202 113
= 11672 11673
spec 11247 11177 11248
spec 11674 11618 11675
subst 11634 11636 11187 11671 11676
refl 11630
law 11678
subst 11633 11629 11187 11677 11679
+ 112 11219
+ 11200 113
= 11681 11682
spec 11247 64 11248
spec 11683 11619 11684
subst 11628 11630 11188 11680 11685
= 11174 113
= 11173 1
* 1 112
+ 1 11689
+ 51 11690
* 11691 11243
* 5 127
+ 5 11693
+ 51 11694
* 11695 11622
= 11696 1
+ 11177 11368
+ 64 11698
+ 11243 11699
+ 11202 11370
+ 11200 11701
+ 11622 11702
= 11703 1
+ 11182 11178
+ 11179 11705
+ 11177 11706
+ 64 11707
+ 5 11708
+ 11207 11203
+ 11204 11710
+ 11202 11711
+ 11200 11712
+ 17 11713
= 11714 1
+ 5 11707
+ 64 11716
+ 17 11712
+ 11200 11718
= 11719 11219
= 11718 1
+ 5 11706
+ 11177 11722
+ 17 11711
+ 11202 11724
= 11725 11226
= 11724 1
+ 5 11705
+ 11179 11728
+ 17 11710
+ 11204 11730
= 11731 11233
+ 17 11240
+ 11207 25
= 11733 11734
spec 2517 11182 2518
spec 11735 11178 11736
refl 11729
law 11738
subst 11732 11728 11617 11737 11739
+ 17 11233
+ 11204 25
= 11741 11742
spec 2517 11179 2518
spec 11743 11705 11744
subst 11727 11729 11618 11740 11745
refl 11723
law 11747
subst 11726 11722 11618 11746 11748
+ 17 11226
+ 11202 25
= 11750 11751
spec 2517 11177 2518
spec 11752 11706 11753
subst 11721 11723 11619 11749 11754
refl 11717
law 11756
subst 11720 11716 11619 11755 11757
+ 17 11219
+ 11200 25
= 11759 11760
spec 2517 64 2518
spec 11761 11707 11762
subst 11715 11717 11620 11758 11763
+ 11178 11699
+ 5 11765
+ 11203 11702
+ 17 11767
= 11768 25
= 11767 1
+ 11178 11698
+ 64 11771
+ 11203 11701
+ 11200 11773
= 11774 11219
= 11773 1
+ 11178 11368
+ 11177 11777
+ 11203 11370
+ 11202 11779
= 11780 11226
= 11779 1
+ 11178 11182
+ 11179 11783
+ 11203 11207
+ 11204 11785
= 11786 11233
spec 11258 11182 11259
refl 11784
law 11789
subst 11787 11783 11705 11788 11790
+ 11203 11233
+ 11204 11256
= 11792 11793
+ 10385 8
+ 10385 1
+ 5 11796
= 11795 11797
all 11798
spec 34 11178 1999
spec 11799 11179 11800
spec 11794 11182 11801
subst 11782 11784 11706 11791 11802
refl 11778
law 11804
subst 11781 11777 11706 11803 11805
+ 11203 11226
+ 11202 11256
= 11807 11808
spec 11799 11177 11800
spec 11809 11368 11810
subst 11776 11778 11707 11806 11811
refl 11772
law 11813
subst 11775 11771 11707 11812 11814
+ 11203 11219
+ 11200 11256
= 11816 11817
spec 11799 64 11800
spec 11818 11698 11819
subst 11770 11772 11708 11815 11820
refl 11766
law 11822
subst 11769 11765 11708 11821 11823
+ 11622 1
+ 17 11256
= 11825 11826
spec 5077 11178 5078
spec 11827 11699 11828
subst 11704 11766 11709 11824 11829
subst 11704 11709 11620 11764 11830
* 51 11243
* 11690 11243
+ 11832 11833
* 51 11622
* 11694 11622
+ 11835 11836
= 11837 1
+ 11243 11833
+ 11622 11836
= 11840 11825
= 11836 1
+ 11177 11182
+ 11573 11843
+ 11202 11207
+ 11575 11845
= 11846 1
+ 11179 11843
+ 64 11848
+ 11204 11845
+ 11200 11850
= 11851 11219
+ 11204 11226
+ 11202 11233
= 11853 11854
+ 11299 1
+ 5 11856
= 11302 11857
all 11858
spec 34 11179 1999
spec 11859 11177 11860
spec 11855 11182 11861
refl 11849
law 11863
subst 11852 11848 11698 11862 11864
spec 11578 11843 11579
subst 11847 11849 11699 11865 11866
* 11689 11243
+ 11583 11868
* 5 11622
* 11693 11622
+ 11870 11871
= 11872 1
+ 11573 11868
+ 11575 11871
= 11875 11576
= 11871 1
* 11689 5
* 11689 11178
+ 11878 11879
* 11693 17
* 11693 11203
+ 11881 11882
= 11883 1
+ 11177 11879
+ 11202 11882
= 11886 11226
= 11882 1
* 112 11178
* 1 11889
* 127 11203
* 5 11891
= 11892 59
= 11891 1
* 348 112
* 11171 127
= 11896 11039
refl 11895
law 11898
subst 11897 348 11178 11594 11899
= 1 11896
* 11171 1
* 127 238
= 11902 11903
all 11061
spec 86 112 1999
spec 11905 17 11906
spec 11904 112 11907
subst 11901 11895 11889 11908 11899
subst 11894 11895 11424 11900 11909
subst 11894 11424 11181 11438 11910
refl 11890
law 11912
subst 11893 11889 11181 11911 11913
* 11693 1
* 5 11047
= 11915 11916
spec 85 112 11044
spec 11917 11178 11918
subst 11888 11890 11182 11914 11919
refl 11885
law 11921
subst 11887 11879 11182 11920 11922
+ 1 11882
= 11883 11924
= 11881 1
* 1 148
* 5 146
= 11928 59
spec 11592 5 11593
refl 11927
law 11931
subst 11929 148 11176 11930 11932
spec 11917 5 11918
subst 11926 11927 11177 11933 11934
refl 11880
law 11936
subst 11925 11878 11177 11935 11937
subst 11884 11885 11843 11923 11938
* 11693 25
+ 11881 11915
= 11940 11941
* 17 364
* 11943 8
* 11943 5
* 11943 1
+ 11945 11946
= 11944 11947
all 11948
spec 74 11689 1999
spec 11949 5 11950
spec 11942 11178 11951
subst 11877 11880 11843 11939 11952
refl 11874
law 11954
subst 11876 11868 11843 11953 11955
+ 1 11871
= 11872 11957
refl 11869
law 11959
subst 11958 11583 11573 11588 11960
subst 11873 11874 11844 11956 11961
* 11694 1
+ 59 11915
= 11963 11964
spec 79 11689 10631
spec 11965 11243 11966
subst 11842 11869 11844 11962 11967
subst 11842 11844 11699 11867 11968
refl 11839
law 11970
subst 11841 11833 11699 11969 11971
+ 1 11836
= 11837 11973
= 11835 1
* 51 11178
+ 7117 11976
* 51 11203
+ 732 11978
= 11979 1
+ 5 11976
+ 17 11978
= 11982 25
spec 56 11178 1999
refl 11981
law 11985
subst 11983 11976 11178 11984 11986
+ 1 11978
= 11979 11988
refl 11977
law 11990
subst 11989 7117 5 7124 11991
subst 11980 11981 11243 11987 11992
* 51 25
+ 732 55
= 11994 11995
* 51 8
+ 7117 55
= 11997 11998
all 11999
spec 74 51 1999
spec 12000 5 12001
spec 11996 11178 12002
subst 11975 11977 11243 11993 12003
refl 11834
law 12005
subst 11974 11832 11243 12004 12006
subst 11838 11839 11700 11972 12007
* 11695 1
+ 55 11963
= 12009 12010
spec 7140 11690 7141
spec 12011 11243 12012
subst 11697 11834 11700 12008 12013
subst 11697 11700 11620 11831 12014
* 11691 445
* 11695 11172
= 12017 12009
refl 12016
law 12019
subst 12018 445 11243 11598 12020
* 1 11172
= 11173 12022
= 666 1
+ 11690 51
+ 11694 51
= 12026 1
+ 51 11689
+ 1 12028
spec 7815 11689 7817
+ 11689 51
+ 1 12031
+ 11693 51
+ 5 12033
= 12034 8
+ 11693 1
+ 1 11693
= 12036 12037
spec 15 11689 1999
spec 12038 51 12039
refl 12032
law 12041
subst 12035 12031 12028 12040 12042
+ 11694 1
+ 5 12036
= 12044 12045
spec 22 11689 7825
spec 12046 51 12047
subst 12027 12032 12029 12043 12048
subst 12027 12029 11691 12030 12049
s 11690
= 1 12026
+ 11690 0
s 12053
+ 11694 0
s 12055
= 12056 193
add0 11690
law 12058
refl 12054
law 12060
subst 12057 12053 11690 12059 12061
addS 11690 0
law 12063
subst 12027 12054 12051 12062 12064
refl 12025
law 12066
subst 12052 12025 12051 12065 12067
= 666 193
= 568 1
* 5092 1
* 10700 5
= 12072 1
+ 55 238
+ 7117 11399
= 12075 1
+ 1 238
+ 5 11399
= 12078 8
spec 11592 1 11593
refl 12077
law 12081
subst 12079 238 11689 12080 12082
+ 1 11399
= 12075 12084
refl 12074
law 12086
subst 12085 55 1 11106 12087
subst 12076 12077 11690 12083 12088
* 10700 1
+ 55 11047
= 12090 12091
spec 7140 112 7141
spec 12092 1 12093
subst 12073 12074 11690 12089 12094
= 568 64
refl 288
law 12097
subst 12096 283 5092 11566 12098
subst 12070 12071 11690 12095 12099
refl 444
law 12101
subst 12069 288 11690 12100 12102
subst 12024 12051 12025 12068 12103
subst 12024 12025 11691 12050 12104
refl 446
law 12106
subst 12023 444 11691 12105 12107
subst 11688 12016 11692 12021 12108
subst 11688 11692 11620 12015 12109
refl 447
law 12111
subst 11687 446 11620 12110 12112
subst 11175 11621 11188 11686 12113
subst 11175 11188 451 11616 12114
gen 12115
gen 12116
gen 12117
gen 12118
mp 456 11170 12119
intro 12120
imp 423 9970
all 12122
imp 12123 89
all 12124
imp 12125 89
imp 204 12126
all 12127
spec 12127 1 1999
spec 92 1 1999
mp 92 12129 12130
intro 12131
imp 287 9970
all 12133
imp 12134 89
all 12135
imp 12136 89
imp 379 12137
imp 12127 12138
all 12139
= 7 0
imp 12141 89
all 12142
imp 12143 89
imp 12144 434
all 12145
imp 12146 89
all 12147
imp 12148 89
imp 97 12149
ind 12127
* 6 112
s 12152
* 12153 1
* 303 0
s 12155
= 12154 12156
imp 12157 89
all 12158
imp 12159 89
imp 12144 12160
all 12161
spec 12147 0 1999
spec 181 1 1999
imp 97 186
imp 8647 12165
all 6225
spec 125 193 1999
spec 12167 0 12168
spec 12166 1 12169
mp 12144 12170 1999
mp 97 12171 2915
mp 180 12164 12172
intro 12173
dne 12174
intro 12175
gen 12176
mp 12162 12163 12177
intro 12178
intro 12179
mp 12150 12151 12180
spec 9180 5 9181
mp 102 12182 9183
mp 379 12183 1999
mp 204 1999 12184
= 7 561
imp 12186 89
all 12187
imp 12188 89
* 1112 17
s 12190
= 9980 12191
imp 12192 89
all 12193
imp 12194 89
imp 12189 12195
all 12196
imp 12197 89
all 12198
imp 12199 89
* 384 5
= 12201 10164
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
* 514 5
= 12208 10175
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 2149 12215
imp 2340 12216
imp 8749 12217
imp 3371 12218
imp 5021 8796
imp 229 12220
all 12221
* 685 5
s 10200
= 12223 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 379 12231
imp 4988 12232
imp 12222 12233
imp 8792 12234
all 12235
= 216 519
imp 12237 89
all 12238
imp 12239 89
= 59 690
imp 12241 89
all 12242
imp 12243 89
imp 363 12244
imp 229 12245
all 12246
* 752 5
* 1246 1
s 12249
= 12248 12250
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 379 12257
imp 375 12258
imp 12247 12259
imp 12240 12260
all 12261
all 12262
spec 400 112 1999
spec 12263 17 12264
spec 12236 17 12265
spec 12219 5 12266
mp 359 12267 1999
mp 371 12268 1999
mp 2136 12269 2709
mp 750 12270 1999
= 7 563
imp 12272 89
all 12273
imp 12274 89
* 1669 17
s 12276
= 10300 12277
imp 12278 89
all 12279
imp 12280 89
imp 12275 12281
all 12282
imp 12283 89
all 12284
imp 12285 89
= 7 1652
imp 12287 89
all 12288
imp 12289 89
* 8998 1
* 3341 17
s 12292
= 12291 12293
imp 12294 89
all 12295
imp 12296 89
imp 12290 12297
all 12298
imp 12299 89
all 12300
imp 12301 89
* 127 12277
+ 12303 17
* 1669 12304
s 12305
= 10300 12306
imp 12307 89
all 12308
imp 12309 89
imp 12275 12310
all 12311
* 17 10164
+ 12313 1
spec 12300 12314 1999
* 752 1
= 12316 5
imp 12317 89
all 12318
imp 12319 89
s 10377
* 10029 12321
* 112 12321
+ 12323 5
* 1112 12324
s 12325
= 1 12306
* 1669 1
s 12328
* 127 12329
+ 12330 1
* 1669 12331
s 12332
* 10272 12329
= 12333 12334
* 3341 1
s 12336
* 5 12337
+ 12338 1
* 3341 12339
s 12340
* 3341 5
s 12342
* 12343 12337
= 12341 12344
all 12345
spec 411 1112 1999
spec 12346 112 12347
spec 12335 5 12348
refl 12326
law 12350
subst 12327 12326 12322 12349 12351
imp 3677 89
* 10272 12277
= 10300 12354
imp 12355 89
all 12356
imp 12357 89
* 3341 364
s 12359
= 12316 12360
imp 12361 89
all 12362
imp 12363 89
* 12360 5
= 12316 12365
imp 12366 89
all 12367
imp 12368 89
imp 12364 12369
= 10231 17
imp 12371 89
all 12372
imp 12373 89
= 10231 69
imp 12375 89
all 12376
imp 12377 89
imp 12374 12378
all 12379
* 193 512
s 12381
spec 249 12382 1999
spec 12380 10029 12383
spec 12370 12321 12384
= 12291 12360
imp 12386 89
all 12387
imp 12388 89
imp 10299 12389
spec 12390 1 1999
spec 209 127 3261
spec 252 1 1999
spec 251 127 12393
mp 12275 12394 1999
mp 3046 12392 12395
mp 12353 12396 1999
mp 3375 12391 12397
mp 10304 12385 12398
mp 12358 1999 12399
intro 12400
* 3341 112
s 12402
* 12360 12403
= 12291 12404
imp 12405 89
all 12406
imp 12407 89
subst 2206 1 127 1999 2291
* 6397 1
= 12410 5
imp 12411 89
all 12412
imp 12413 89
* 12321 10029
= 1 12354
* 10272 1
* 1 10272
= 12417 12418
spec 66 10029 1999
spec 12419 12321 12420
refl 12322
law 12422
subst 12416 12322 12415 12421 12423
* 6333 1
= 12425 12277
imp 12426 89
all 12427
imp 12428 89
= 12410 12403
imp 12430 89
all 12431
imp 12432 89
* 12403 5
= 12410 12434
imp 12435 89
all 12436
imp 12437 89
imp 12433 12438
* 7484 1
= 12440 17
imp 12441 89
all 12442
imp 12443 89
= 12440 69
imp 12445 89
all 12446
imp 12447 89
imp 12444 12448
all 12449
spec 249 6202 1999
spec 12450 12321 12451
spec 12439 10029 12452
* 6202 17
= 12454 12321
spec 12427 17 1999
mp 12455 12456 1999
intro 12457
mp 12429 12453 12458
subst 12414 12415 12322 12424 12459
subst 12408 127 1 12409 12460
mp 12358 1999 12461
intro 12462
mp 12353 12401 12463
intro 12464
dne 12465
subst 12320 12322 12326 12352 12466
intro 12467
gen 12468
mp 12312 12315 12469
intro 12470
mp 12302 1999 12471
intro 12472
gen 12473
mp 12204 1999 12474
intro 12475
dne 12476
mp 12286 1999 12477
intro 12478
gen 12479
mp 12207 12271 12480
intro 12481
dne 12482
mp 12200 1999 12483
intro 12484
gen 12485
mp 12125 12185 12486
intro 12487
dne 12488
intro 12489
intro 12490
gen 12491
mp 12140 12181 12492
mp 12128 12132 12493
intro 12494
intro 12495
gen 12496
gen 12497
mp 443 12121 12498
intro 12499
s 148
* 17 12501
+ 12502 5
* 112 12503
s 12504
= 12505 1
* 17 17
* 5 12507
* 1 12508
+ 7145 11200
+ 12509 12510
+ 51 12511
s 348
* 12513 12501
= 1 12514
= 12514 1
+ 51 11200
+ 51 7145
* 12517 12518
+ 51 11178
+ 51 11176
* 12520 12521
= 12522 1
+ 12509 11200
+ 12518 12524
* 5 11181
+ 12526 11178
+ 12521 12527
= 12528 1
+ 7145 12524
+ 51 12530
+ 11176 12527
+ 51 12532
= 12533 216
+ 12526 1
+ 11176 12535
+ 11176 1
+ 12526 12537
= 12536 12538
+ 11201 8
+ 11201 1
+ 5 12541
= 12540 12542
all 12543
spec 34 7145 1999
spec 12544 12509 12545
spec 12539 11200 12546
refl 12531
law 12548
subst 12534 12530 12511 12547 12549
+ 12521 1
+ 51 12537
= 12551 12552
spec 2477 7145 2478
spec 12553 12524 12554
subst 12529 12531 12512 12550 12555
* 51 12518
* 11200 12518
+ 12557 12558
* 51 12521
* 11178 12521
+ 12560 12561
= 12562 1
+ 12518 12558
+ 12521 12561
= 12565 12551
= 12561 1
+ 11200 12509
+ 11178 1
+ 1 11178
= 12569 12570
spec 15 11200 1999
spec 12571 12509 12572
* 11200 7145
+ 11496 12574
* 11178 51
* 11178 11176
+ 12576 12577
= 12578 1
+ 11200 12574
+ 11178 12577
= 12581 12569
= 12577 1
* 1 12507
* 5 12584
* 5 11180
* 17 12586
= 12587 1
* 64 12507
spec 11505 12507 11506
* 59 12507
* 69 11180
* 1 11180
= 12592 12593
= 70 7145
spec 66 5 1999
spec 12595 1 12596
refl 12591
law 12598
subst 12594 59 64 12597 12599
= 1 12592
* 148 1
* 112 59
= 12602 12603
all 12604
spec 86 5 1999
spec 12605 1 12606
spec 84 12507 12607
subst 12601 12591 12585 12608 12599
subst 12588 12591 12589 12600 12609
subst 12588 12589 12509 12590 12610
* 17 7145
* 5 12612
* 112 11176
* 17 12614
= 12615 70
= 12614 1
* 7145 17
* 11176 1
* 5 238
= 12619 12620
spec 85 17 11044
spec 12621 17 12622
* 70 17
* 148 112
= 12625 11689
= 238 11689
spec 66 17 1999
spec 12627 1 12628
refl 12624
law 12630
subst 12626 70 7145 12629 12631
= 1 12625
spec 11435 1 11436
spec 12604 17 12634
subst 12633 12624 12612 12635 12631
subst 12617 12624 12618 12632 12636
subst 12617 12618 12584 12623 12637
refl 12613
law 12639
subst 12616 12612 12584 12638 12640
* 17 238
= 11523 12642
spec 12605 17 12606
spec 12643 7145 12644
subst 12583 12613 12585 12641 12645
subst 12583 12585 12509 12611 12646
refl 12580
law 12648
subst 12582 12574 12509 12647 12649
+ 1 12577
= 12578 12651
spec 53 11200 1999
refl 12575
law 12654
subst 12652 11496 11200 12653 12655
subst 12579 12580 12568 12650 12656
* 11178 216
+ 12576 11523
= 12658 12659
* 11203 8
* 11203 5
+ 12662 11429
= 12661 12663
all 12664
spec 74 11200 1999
spec 12665 51 12666
spec 12660 7145 12667
subst 12567 12575 12568 12657 12668
subst 12567 12568 12524 12573 12669
refl 12564
law 12671
subst 12566 12558 12524 12670 12672
+ 1 12561
= 12562 12674
= 12560 1
* 51 51
* 51 7145
+ 12677 12678
* 51 11176
+ 12677 12680
= 12681 1
+ 51 12678
+ 51 12680
= 12684 216
spec 56 7145 1999
refl 12683
law 12687
subst 12685 12678 7145 12686 12688
+ 1 12680
= 12681 12690
spec 56 51 1999
refl 12679
law 12693
subst 12691 12677 51 12692 12694
subst 12682 12683 12518 12689 12695
* 51 216
+ 12677 55
= 12697 12698
spec 12000 51 12001
spec 12699 7145 12700
subst 12676 12679 12518 12696 12701
refl 12559
law 12703
subst 12675 12557 12518 12702 12704
subst 12563 12564 12525 12673 12705
* 12520 1
+ 55 11523
= 12707 12708
spec 7140 11200 7141
spec 12709 12518 12710
subst 12523 12559 12525 12706 12711
subst 12523 12525 12512 12556 12712
* 12517 402
* 12520 12501
= 12715 12707
= 12501 1
+ 7145 51
+ 1 11176
= 12537 12719
spec 15 7145 1999
spec 12720 51 12721
s 7145
+ 11176 51
= 1 12724
= 12724 1
+ 7145 0
s 12727
+ 11176 0
s 12729
= 12730 193
add0 7145
law 12732
refl 12728
law 12734
subst 12731 12727 7145 12733 12735
addS 7145 0
law 12737
subst 12726 12728 12723 12736 12738
refl 12718
law 12740
subst 12725 12718 12723 12739 12741
= 12501 193
refl 402
law 12744
subst 12743 70 7145 12629 12745
subst 12717 12723 12718 12742 12746
subst 12717 12718 12518 12722 12747
refl 12714
law 12749
subst 12716 402 12518 12748 12750
* 1 12501
= 12514 12752
= 12513 1
+ 11200 51
spec 12571 51 12572
s 11200
+ 11178 51
= 1 12758
= 12758 1
+ 11200 0
s 12761
+ 11178 0
s 12763
= 12764 193
add0 11200
law 12766
refl 12762
law 12768
subst 12765 12761 11200 12767 12769
addS 11200 0
law 12771
subst 12760 12762 12757 12770 12772
refl 12755
law 12774
subst 12759 12755 12757 12773 12775
= 12513 193
spec 12627 5 12628
refl 407
law 12779
subst 12777 69 11200 12778 12780
subst 12754 12757 12755 12776 12781
subst 12754 12755 12517 12756 12782
refl 408
law 12784
subst 12753 407 12517 12783 12785
subst 12516 12714 12519 12751 12786
subst 12516 12519 12512 12713 12787
subst 12515 408 12512 12788 12785
+ 12511 51
+ 11176 11178
+ 12526 12791
+ 12792 51
= 12793 1
+ 51 12510
+ 12509 12795
+ 12526 216
+ 51 12535
= 12797 12798
* 17 11206
+ 12800 8
+ 12800 1
+ 5 12802
= 12801 12803
all 12804
spec 34 12509 1999
spec 12805 51 12806
spec 12799 12510 12807
+ 12510 51
+ 12509 12809
+ 12791 51
+ 12526 12811
= 12812 12535
= 12811 1
+ 7145 12517
+ 11176 216
= 12816 12552
spec 12544 51 12545
spec 12817 11200 12818
+ 7145 12755
+ 11176 12758
= 12821 12537
refl 12820
law 12823
subst 12822 12755 12517 12756 12824
+ 12791 1
+ 11176 12569
= 12826 12827
+ 11201 5
+ 12829 1
= 12830 12540
all 12831
spec 23 7145 1999
spec 12832 11200 12833
spec 12828 51 12834
subst 12814 12820 12815 12825 12835
subst 12814 12815 12795 12819 12836
refl 12810
law 12838
subst 12813 12809 12795 12837 12839
+ 12792 1
+ 12526 12826
= 12841 12842
+ 12800 5
+ 12844 1
= 12845 12801
all 12846
spec 23 12509 1999
spec 12847 12510 12848
spec 12843 51 12849
subst 12794 12810 12796 12840 12850
subst 12794 12796 12512 12808 12851
s 12511
= 1 12793
+ 12511 0
s 12855
+ 12792 0
s 12857
= 12858 193
add0 12511
law 12860
refl 12856
law 12862
subst 12859 12855 12511 12861 12863
addS 12511 0
law 12865
subst 12794 12856 12853 12864 12866
refl 12790
law 12868
subst 12854 12790 12853 12867 12869
= 12505 193
= 12504 1
* 1 11200
+ 12873 5
+ 1 12874
* 17 12875
* 5 11178
+ 12877 17
+ 5 12878
* 112 12879
= 12880 1
* 17 12874
+ 70 12882
* 112 12878
+ 148 12884
= 12885 1
+ 7145 12882
+ 11176 12884
= 12888 12537
= 12884 1
* 17 12873
+ 12891 69
* 112 12877
+ 12893 348
= 12894 1
+ 12509 69
+ 12526 348
= 12897 12535
refl 12896
law 12899
subst 12898 69 11200 12778 12900
+ 1 348
= 12894 12902
= 12893 1
* 17 11200
* 1 12905
* 5 11889
= 12907 59
= 11889 1
* 11200 17
spec 12643 17 12644
* 69 17
= 11895 11689
refl 12912
law 12914
subst 12913 69 11200 12778 12915
= 1 11895
* 348 1
* 112 70
= 12918 12919
spec 11435 5 11436
spec 12920 17 12921
subst 12917 12912 12905 12922 12915
subst 12909 12912 12910 12916 12923
subst 12909 12910 12508 12911 12924
refl 12906
law 12926
subst 12908 12905 12508 12925 12927
* 7145 11200
spec 12621 11200 12622
* 70 11200
* 148 11178
= 12932 11179
refl 12931
law 12934
subst 12933 70 7145 12629 12935
= 1 12932
spec 12604 11200 12634
subst 12937 12931 12891 12938 12935
subst 12904 12931 12929 12936 12939
subst 12904 12929 12906 12930 12940
subst 12904 12906 12509 12928 12941
refl 12892
law 12943
subst 12903 12891 12509 12942 12944
subst 12895 12896 12524 12901 12945
+ 12877 1
* 112 12947
+ 12893 238
= 12948 12949
spec 11402 12873 11403
spec 12950 5 12951
subst 12890 12892 12524 12946 12952
refl 12887
law 12954
subst 12889 12882 12524 12953 12955
+ 1 12884
= 12885 12957
refl 12883
law 12959
subst 12958 70 7145 12629 12960
subst 12886 12887 12530 12956 12961
spec 11402 1 11403
spec 10567 12874 12963
subst 12881 12883 12530 12962 12964
subst 12881 12530 12511 12547 12965
= 12504 238
= 12503 1
+ 12874 1
+ 12878 5
= 12970 1
+ 12873 13
+ 12877 8
+ 5 12947
= 12973 12974
* 17 11203
+ 12976 8
+ 12976 1
+ 5 12978
= 12977 12979
all 12980
spec 34 12873 1999
spec 12981 1 12982
spec 12975 5 12983
+ 12873 8
+ 12877 18
= 12986 12947
refl 12985
law 12988
subst 12987 8 13 5868 12989
+ 12878 1
+ 12877 25
= 12991 12992
+ 12976 5
+ 12994 1
= 12995 12977
all 12996
spec 23 12873 1999
spec 12997 5 12998
spec 12993 1 12999
subst 12971 12985 12972 12990 13000
subst 12971 12972 12875 12984 13001
= 12503 13
= 12502 1
* 5 12518
* 17 12521
= 13006 1
+ 5 12873
spec 2485 12873 2486
* 5 7145
+ 10551 13010
* 17 11176
+ 10554 13012
= 13013 1
+ 5 13010
+ 17 13012
= 13016 25
= 13012 1
* 64 17
spec 11505 17 11506
* 59 17
* 69 112
= 13022 11689
refl 13021
law 13024
subst 13023 59 64 12597 13025
= 1 13022
spec 84 17 12607
subst 13027 13021 13010 13028 13025
subst 13018 13021 13019 13026 13029
subst 13018 13019 12873 13020 13030
refl 13015
law 13032
subst 13017 13010 12873 13031 13033
+ 1 13012
= 13013 13035
refl 13011
law 13037
subst 13036 10551 5 10577 13038
subst 13014 13015 13008 13034 13039
spec 10584 7145 10585
subst 13007 13011 13008 13040 13041
subst 13007 13008 12874 13009 13042
= 12502 70
refl 403
law 13045
subst 13044 402 12518 12748 13046
subst 13004 13005 12874 13043 13047
refl 404
law 13049
subst 13003 403 12874 13048 13050
subst 12968 12969 12875 13002 13051
refl 405
law 13053
subst 12967 404 12875 13052 13054
subst 12872 12876 12511 12966 13055
refl 406
law 13057
subst 12871 405 12511 13056 13058
subst 12506 12853 12790 12870 13059
subst 12506 12790 12512 12852 13060
subst 12506 12512 408 12789 13061
gen 13062
gen 13063
gen 13064
mp 412 12500 13065
intro 13066
* 1131 5
* 6202 1
s 13069
= 13068 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
= 58 364
imp 13078 89
all 13079
spec 8748 193 1999
spec 220 1 1999
mp 220 13081 13082
imp 635 186
imp 1206 13084
spec 12167 17 12168
spec 13085 112 13086
+ 193 5
= 13088 17
spec 421 5 1999
= 2457 1
= 1 5052
subst 13092 7 7808 7866 7864
+ 216 5
spec 2477 1 2478
spec 2476 5 13095
= 2457 42
refl 13088
law 13098
subst 13097 193 216 8050 13099
subst 13091 13094 7808 13096 13100
subst 13091 7808 7 13093 13101
subst 13091 7 17 1999 13102
mp 13089 13090 13103
intro 13104
mp 423 13087 13105
mp 1690 13106 1999
mp 2149 13083 13107
* 1445 5
s 12425
= 13109 13110
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
* 1131 1
* 1130 1130
* 1130 13119
s 13120
= 13118 13121
imp 13122 89
all 13123
= 216 1130
imp 13125 89
all 13126
imp 13127 89
spec 346 380 1999
= 216 568
imp 13130 89
all 13131
imp 13132 89
imp 229 13133
imp 10112 13134
spec 236 168 1999
spec 13135 364 13136
mp 10108 13137 10143
mp 8792 13138 1999
mp 13128 13129 13139
* 1097 5
s 12410
= 13141 13142
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
* 561 17
* 561 1444
* 13150 13151
+ 13152 5
* 1445 13153
= 13154 13110
imp 13155 89
all 13156
imp 13157 89
* 283 5
* 283 1130
* 13159 13160
+ 13161 1
spec 13147 13162 1999
* 1131 13162
* 6202 13161
s 13165
= 13164 13166
spec 13156 13161 1999
= 13154 1
* 1131 13161
+ 13170 13118
* 1445 13152
+ 13172 13109
= 13173 1
+ 13170 13121
* 1444 1444
* 1444 13176
s 13177
+ 13172 13178
= 13179 1
* 513 13161
s 13181
+ 13170 13182
* 795 13152
s 13184
+ 13172 13185
= 13186 1
+ 1131 513
* 13188 13161
s 13189
+ 1445 795
* 13191 13152
s 13192
* 1 13152
s 13194
= 13193 13195
= 1 6333
= 6333 1
+ 283 168
* 13199 512
s 13200
+ 561 283
* 13202 519
s 13203
= 13204 1
+ 1130 513
s 13206
= 1 13191
+ 1445 1
+ 1444 1
s 13210
= 13209 13211
spec 11 1130 1999
spec 13212 513 13213
refl 13188
law 13215
subst 13208 13188 13207 13214 13216
= 13204 193
* 13202 1
+ 571 288
= 13219 13220
+ 563 5
* 13222 1
+ 9390 59
= 13223 13224
all 13225
spec 80 283 1999
spec 13226 168 13227
spec 13221 512 13228
refl 13201
law 13230
subst 13218 13200 13206 13229 13231
subst 13205 13207 13188 13217 13232
* 1 519
s 13234
= 6333 13235
s 5059
= 1 13202
addS 283 17
law 13239
refl 13199
law 13241
subst 13238 13199 13237 13240 13242
= 563 193
+ 561 112
= 1 13245
refl 5059
law 13247
subst 13246 5059 127 1999 13248
refl 561
law 13250
subst 13244 127 5059 13249 13251
subst 10724 13237 13199 13243 13252
refl 6202
law 13254
subst 13236 561 13199 13253 13255
subst 13198 13201 13188 13233 13256
subst 13197 6202 13188 13257 13255
refl 13190
law 13259
subst 13196 13188 6202 13258 13260
+ 13170 13181
s 13262
+ 13172 13184
s 13264
= 13265 193
= 1 13192
* 13191 1
* 1445 1
* 795 1
+ 13269 13270
= 13268 13271
+ 1097 5
* 13273 1
* 1097 1
+ 13275 59
= 13274 13276
all 13277
spec 80 1131 1999
spec 13278 513 13279
spec 13272 13161 13280
refl 13189
law 13282
subst 13267 13189 13262 13281 13283
refl 13263
law 13285
subst 13266 13262 13189 13284 13286
addS 13170 13181
law 13288
subst 13187 13263 13190 13287 13289
subst 13187 13190 13166 13261 13290
+ 13172 193
= 13179 13292
= 1 13184
= 13184 1
* 168 13159
* 512 13160
* 13296 13297
* 519 13151
* 1 13299
= 13300 13177
* 283 13150
= 1 13302
= 13302 1
* 168 5
* 283 13305
* 283 17
* 561 13307
= 13308 571
refl 13306
law 13310
subst 13309 13305 512 1999 13311
+ 12877 11176
+ 11200 13313
+ 5 13314
= 1 13308
= 13308 1
+ 5 11200
* 5092 13318
* 10700 11183
= 13320 1
+ 13318 13313
+ 11183 1
+ 17 12569
= 13323 13324
spec 5077 11200 5078
spec 13325 13313 13326
* 51 13318
* 112 13318
+ 13328 13329
* 51 11183
* 127 11183
+ 13331 13332
= 13333 1
+ 13318 13329
+ 11183 13332
= 13336 13323
= 13332 1
+ 11176 12877
+ 1 11201
= 12541 13340
spec 15 11176 1999
spec 13341 12877 13342
* 112 11200
+ 148 13344
* 127 11178
+ 146 13346
= 13347 1
+ 11176 13344
+ 11201 13346
= 13350 12541
= 13346 1
* 5 348
* 17 11171
= 13354 70
refl 13353
law 13356
subst 13355 348 11178 11594 13357
* 11176 17
* 11201 1
* 17 11047
= 13360 13361
spec 12605 112 12606
spec 13362 17 13363
* 148 17
* 146 112
= 13366 11689
refl 13365
law 13368
subst 13367 148 11176 11930 13369
= 1 13366
* 146 1
* 127 70
= 13372 13373
spec 11905 5 11906
spec 13374 17 13375
subst 13371 13365 13344 13376 13369
subst 13352 13365 13359 13370 13377
subst 13352 13359 13353 13364 13378
subst 13352 13353 12877 13358 13379
refl 13349
law 13381
subst 13351 13344 12877 13380 13382
+ 1 13346
= 13347 13384
refl 13345
law 13386
subst 13385 148 11176 11930 13387
subst 13348 13349 13339 13383 13388
* 127 25
+ 146 11047
= 13390 13391
* 364 8
+ 11049 10715
= 13393 13394
all 13395
spec 74 112 1999
spec 13396 5 13397
spec 13392 11200 13398
subst 13338 13345 13339 13389 13399
subst 13338 13339 13313 13343 13400
refl 13335
law 13402
subst 13337 13329 13313 13401 13403
+ 1 13332
= 13333 13405
= 13331 1
* 51 11200
+ 7117 13408
+ 732 11976
= 13410 1
+ 5 13408
+ 17 11976
= 13413 25
spec 56 11200 1999
refl 13412
law 13416
subst 13414 13408 11200 13415 13417
+ 1 11976
= 13410 13419
refl 13409
law 13421
subst 13420 7117 5 7124 13422
subst 13411 13412 13318 13418 13423
spec 11996 11200 12002
subst 13407 13409 13318 13424 13425
refl 13330
law 13427
subst 13406 13328 13318 13426 13428
subst 13334 13335 13322 13404 13429
spec 12092 13318 12093
subst 13321 13330 13322 13430 13431
subst 13321 13322 13315 13327 13432
* 5092 13305
* 10700 13307
= 13435 12090
= 13307 1
* 2470 5
* 5092 17
= 13439 1
+ 7117 69
+ 732 348
= 13442 1
+ 5 69
+ 17 348
= 13445 25
refl 13444
law 13447
subst 13446 69 11200 12778 13448
= 13442 12902
refl 13441
law 13451
subst 13450 7117 5 7124 13452
subst 13443 13444 13318 13449 13453
= 12071 12074
spec 7140 17 7141
spec 13455 5 13456
subst 13440 13441 13318 13454 13457
= 13307 7145
refl 13305
law 13460
subst 13459 168 2470 2540 13461
subst 13437 13438 13318 13458 13462
refl 13434
law 13464
subst 13436 13305 13318 13463 13465
* 1 13307
= 13308 13467
subst 13468 283 5092 11566 13311
subst 13317 13434 13319 13466 13469
subst 13317 13319 13315 13433 13470
subst 13316 13306 13315 13471 13311
+ 5 11176
* 2470 13473
+ 17 11201
* 5092 13475
= 13476 1
+ 11200 12877
+ 13473 13478
+ 11178 12976
+ 13475 13480
= 13481 1
+ 11176 13478
+ 5 13483
+ 11201 13480
+ 17 13485
= 13486 25
= 13485 1
+ 11200 13339
+ 11201 12976
+ 11178 13490
= 13491 12569
refl 13489
law 13493
subst 13492 13339 13313 13343 13494
+ 11201 12569
+ 11178 12541
= 13496 13497
+ 11315 8
+ 11315 1
+ 5 13500
= 13499 13501
all 13502
spec 34 11176 1999
spec 13503 11200 13504
spec 13498 12877 13505
subst 13488 13489 13314 13495 13506
refl 13484
law 13508
subst 13487 13483 13314 13507 13509
+ 13475 1
+ 17 12541
= 13511 13512
spec 5077 11176 5078
spec 13513 13478 13514
subst 13482 13484 13315 13510 13515
* 51 13473
* 17 13473
+ 13517 13518
* 51 13475
* 112 13475
+ 13520 13521
= 13522 1
+ 13473 13518
+ 13475 13521
= 13525 13511
= 13521 1
+ 69 13012
* 112 11201
+ 348 13529
= 13530 1
+ 11200 13012
+ 11178 13529
= 13533 12569
= 13529 1
* 11200 112
spec 12643 112 12644
* 348 127
= 13538 11039
refl 13022
law 13540
subst 13539 69 11200 12778 13541
= 1 13538
spec 12920 112 12921
subst 13543 13022 13012 13544 13541
subst 13535 13022 13536 13542 13545
subst 13535 13536 12877 13537 13546
refl 13532
law 13548
subst 13534 13012 12877 13547 13549
+ 1 13529
= 13530 13551
refl 13528
law 13553
subst 13552 69 11200 12778 13554
subst 13531 13532 13478 13550 13555
* 112 25
+ 348 238
= 13557 13558
spec 11402 5 11403
spec 13559 11176 13560
subst 13527 13528 13478 13556 13561
refl 13524
law 13563
subst 13526 13518 13478 13562 13564
+ 1 13521
= 13522 13566
= 13520 1
+ 7117 12680
* 51 11201
+ 732 13570
= 13571 1
+ 5 12680
+ 17 13570
= 13574 25
spec 56 11176 1999
refl 13573
law 13577
subst 13575 12680 11176 13576 13578
+ 1 13570
= 13571 13580
refl 13569
law 13582
subst 13581 7117 5 7124 13583
subst 13572 13573 13473 13579 13584
spec 11996 11176 12002
subst 13568 13569 13473 13585 13586
refl 13519
law 13588
subst 13567 13517 13473 13587 13589
subst 13523 13524 13479 13565 13590
spec 13455 13473 13456
subst 13477 13519 13479 13591 13592
subst 13477 13479 13315 13516 13593
* 2470 13159
* 5092 13150
= 13596 12071
= 13150 1
* 5092 5
* 10700 17
= 13600 1
+ 7117 148
+ 732 146
= 13603 1
+ 5 148
+ 17 146
= 13606 25
refl 13605
law 13608
subst 13607 148 11176 11930 13609
+ 1 146
= 13603 13611
refl 13602
law 13613
subst 13612 7117 5 7124 13614
subst 13604 13605 13473 13610 13615
spec 12092 5 12093
subst 13601 13602 13473 13616 13617
= 13150 7145
refl 13159
law 13620
subst 13619 283 5092 11566 13621
subst 13598 13599 13473 13618 13622
refl 13595
law 13624
subst 13597 13159 13473 13623 13625
* 1 13150
= 13302 13627
refl 13296
law 13629
subst 13628 168 2470 2540 13630
subst 13304 13595 13474 13626 13631
subst 13304 13474 13315 13594 13632
subst 13304 13315 13306 13472 13633
subst 13304 13306 1130 13312 13634
subst 13303 13296 1130 13635 13630
* 1444 1
= 13637 13177
= 1 13299
= 13299 1
* 512 283
* 13641 1130
* 519 561
* 13643 1444
* 1 1444
= 13644 13645
* 519 1
= 13647 13234
spec 66 512 1999
spec 13648 283 13649
refl 13642
law 13651
subst 13646 13641 1130 13650 13652
= 1 13644
* 13643 1
* 519 571
= 13655 13656
* 690 5
* 13658 1
* 690 59
= 13659 13660
all 13661
spec 86 512 1999
spec 13662 283 13663
spec 13657 1130 13664
subst 13654 13642 13297 13665 13652
subst 13640 13642 13119 13653 13666
refl 13297
law 13668
subst 13639 13297 13119 13667 13669
refl 13120
law 13671
subst 13638 13119 13297 13670 13672
subst 13301 1130 13296 13636 13673
* 13150 1
* 795 13675
* 13302 13647
= 13676 13677
* 2615 59
* 690 1
* 568 13680
= 13679 13681
all 13682
* 9387 59
* 8139 70
= 13684 13685
all 13686
all 13687
spec 354 168 1999
spec 13688 512 13689
spec 13683 13159 13690
spec 13678 13160 13691
subst 13295 13298 13120 13674 13692
refl 13181
law 13694
subst 13294 13181 13120 13693 13695
refl 13175
law 13697
subst 13293 13120 13181 13696 13698
subst 13180 13183 13166 13291 13699
+ 13172 1
= 13173 13701
refl 13171
law 13703
subst 13702 13118 13121 1999 13704
subst 13174 13175 13166 13700 13705
+ 13152 1
* 1445 13707
+ 13172 13269
= 13708 13709
* 1097 8
+ 13141 13275
= 13711 13712
all 13713
spec 74 1131 1999
spec 13714 13161 13715
spec 13710 1 13716
subst 13169 13171 13166 13706 13717
mp 13167 13168 13718
intro 13719
mp 13158 13163 13720
intro 13721
mp 13149 1999 13722
intro 13723
gen 13724
mp 13124 13140 13725
intro 13726
dne 13727
mp 13117 1999 13728
intro 13729
gen 13730
mp 13080 13108 13731
intro 13732
dne 13733
mp 13077 1999 13734
intro 13735
gen 13736
mp 378 1999 13737
intro 13738
dne 13739
intro 13740
intro 13741
intro 13742
intro 13743
gen 13744
gen 13745
gen 13746
gen 13747
mp 401 13067 13748
intro 13749
* 11171 69
= 13751 1
* 112 83
* 112 69
* 127 13754
= 13755 1
* 112 11504
* 146 148
= 1 13758
spec 13374 70 13375
refl 350
law 13761
subst 13759 350 13757 13760 13762
= 13755 11047
= 13754 1
* 17 148
= 1 13766
= 13766 1
= 13766 70
refl 11504
law 13770
subst 13769 70 7145 12629 13771
subst 13768 13010 12873 13031 13772
subst 13767 11504 12873 13773 13771
* 17 64
= 13344 1
* 1 69
= 13353 59
refl 13777
law 13779
subst 13778 69 11200 12778 13780
* 7145 5
spec 12621 5 12622
* 70 5
= 13365 7145
refl 13784
law 13786
subst 13785 70 7145 12629 13787
= 1 13365
spec 12604 5 12634
subst 13789 13784 13775 13790 13787
subst 13776 13784 13782 13788 13791
subst 13776 13782 13777 13783 13792
subst 13776 13777 12873 13781 13793
= 13754 238
refl 83
law 13796
subst 13795 59 64 12597 13797
subst 13765 13775 12873 13794 13798
subst 13765 12873 11504 13774 13799
refl 13753
law 13801
subst 13764 83 11504 13800 13802
subst 13756 13757 350 13763 13803
spec 11904 59 11907
subst 13752 13753 350 13804 13805
gen 13806
gen 13807
gen 13808
gen 13809
mp 355 13750 13810
intro 13811
spec 337 1 1999
mp 229 13813 1999
* 168 1
* 17 12507
s 13816
= 13815 13817
imp 13818 89
all 13819
imp 13820 89
s 59
* 6 13822
= 13823 341
spec 13819 13822 1999
s 64
* 193 13826
* 1 1
* 1 13828
s 13829
= 13827 13830
subst 2763 5 193 1999 2784
* 6 5
s 13833
* 839 13834
= 13835 1
+ 13828 13829
+ 13828 13837
+ 13828 13838
+ 1 13839
+ 1 13840
+ 1 13841
+ 51 13842
+ 51 13843
* 193 193
* 193 13845
s 13846
* 6 6
* 6 13848
s 13849
= 1 13850
= 13850 1
+ 13843 51
+ 339 340
+ 339 13854
+ 339 13855
+ 5 13856
+ 5 13857
+ 5 13858
+ 51 13859
+ 13860 51
= 13861 1
+ 13842 51
+ 51 13863
+ 13859 51
+ 51 13865
= 13866 216
= 13865 1
+ 51 13841
+ 1 13869
spec 7815 13841 7817
+ 13841 51
+ 1 13872
+ 13858 51
+ 5 13874
= 13875 8
= 13874 1
+ 51 13840
+ 1 13878
spec 7815 13840 7817
+ 13840 51
+ 1 13881
+ 13857 51
+ 5 13883
= 13884 8
= 13883 1
+ 51 13839
+ 1 13887
spec 7815 13839 7817
+ 13839 51
+ 1 13890
+ 13856 51
+ 5 13892
= 13893 8
= 13892 1
+ 51 13838
+ 13828 13896
+ 339 216
+ 339 1
+ 51 13899
= 13898 13900
+ 12507 8
+ 12507 1
+ 5 13903
= 13902 13904
all 13905
spec 34 13828 1999
spec 13906 51 13907
spec 13901 13838 13908
+ 13838 51
+ 13828 13910
+ 13855 51
+ 339 13912
= 13913 13899
= 13912 1
+ 51 13837
+ 13828 13916
spec 13901 13837 13908
+ 13837 51
+ 13828 13919
+ 13854 51
+ 339 13921
= 13922 13899
= 13921 1
+ 51 13829
+ 13828 13925
spec 13901 13829 13908
+ 13829 51
+ 13828 13928
+ 340 51
+ 339 13930
= 13931 13899
+ 340 1
+ 1 340
= 13933 13934
spec 15 13829 1999
spec 13935 51 13936
refl 13929
law 13938
subst 13932 13928 13925 13937 13939
+ 13854 1
+ 339 13933
= 13941 13942
+ 12507 5
+ 13944 1
= 13945 13902
all 13946
spec 23 13828 1999
spec 13947 13829 13948
spec 13943 51 13949
subst 13924 13929 13926 13940 13950
subst 13924 13926 13916 13927 13951
refl 13920
law 13953
subst 13923 13919 13916 13952 13954
+ 13855 1
+ 339 13941
= 13956 13957
spec 13947 13837 13948
spec 13958 51 13959
subst 13915 13920 13917 13955 13960
subst 13915 13917 13896 13918 13961
refl 13911
law 13963
subst 13914 13910 13896 13962 13964
+ 13856 1
+ 339 13956
= 13966 13967
spec 13947 13838 13948
spec 13968 51 13969
subst 13895 13911 13897 13965 13970
subst 13895 13897 13887 13909 13971
refl 13891
law 13973
subst 13894 13890 13887 13972 13974
+ 13857 1
+ 5 13966
= 13976 13977
spec 22 13839 7825
spec 13978 51 13979
subst 13886 13891 13888 13975 13980
subst 13886 13888 13878 13889 13981
refl 13882
law 13983
subst 13885 13881 13878 13982 13984
+ 13858 1
+ 5 13976
= 13986 13987
spec 22 13840 7825
spec 13988 51 13989
subst 13877 13882 13879 13985 13990
subst 13877 13879 13869 13880 13991
refl 13873
law 13993
subst 13876 13872 13869 13992 13994
+ 13859 1
+ 5 13986
= 13996 13997
spec 22 13841 7825
spec 13998 51 13999
subst 13868 13873 13870 13995 14000
subst 13868 13870 13843 13871 14001
refl 13864
law 14003
subst 13867 13863 13843 14002 14004
+ 13860 1
+ 51 13996
= 14006 14007
spec 2477 13842 2478
spec 14008 51 14009
subst 13862 13864 13844 14005 14010
s 13843
= 1 13861
+ 13843 0
s 14014
+ 13860 0
s 14016
= 14017 193
add0 13843
law 14019
refl 14015
law 14021
subst 14018 14014 13843 14020 14022
addS 13843 0
law 14024
subst 13862 14015 14012 14023 14025
refl 13853
law 14027
subst 14013 13853 14012 14026 14028
= 13850 193
= 13849 1
+ 1 13828
+ 1 14032
+ 51 14033
* 216 14034
+ 5 339
+ 5 14036
+ 51 14037
* 2468 14038
= 14039 1
+ 1 13838
+ 14034 14041
+ 5 13855
+ 14038 14043
= 14044 1
+ 14033 14041
+ 51 14046
+ 14037 14043
+ 51 14048
= 14049 216
= 14048 1
+ 14032 14041
+ 1 14052
+ 14036 14043
+ 5 14054
= 14055 8
= 14054 1
+ 13828 14041
+ 1 14058
+ 339 14043
+ 5 14060
= 14061 8
+ 339 8
+ 5 13899
= 14063 14064
spec 13906 1 13907
spec 14065 13838 14066
refl 14059
law 14068
subst 14062 14058 13840 14067 14069
+ 14036 1
= 14071 14064
spec 22 13828 7825
spec 14072 14041 14073
subst 14057 14059 13841 14070 14074
refl 14053
law 14076
subst 14056 14052 13841 14075 14077
+ 14037 1
+ 5 14071
= 14079 14080
spec 22 14032 7825
spec 14081 14041 14082
subst 14051 14053 13842 14078 14083
refl 14047
law 14085
subst 14050 14046 13842 14084 14086
+ 14038 1
+ 51 14079
= 14088 14089
spec 2477 14033 2478
spec 14090 14041 14091
subst 14045 14047 13843 14087 14092
* 51 14034
* 1 14034
+ 14094 14095
* 51 14038
* 5 14038
+ 14097 14098
= 14099 1
+ 14034 14095
+ 14038 14098
= 14102 14088
= 14098 1
* 1 14033
+ 52 14105
* 5 14037
+ 10551 14107
= 14108 1
+ 1 14105
+ 5 14107
= 14111 8
= 14107 1
* 1 14032
+ 13828 14114
* 5 14036
+ 339 14116
= 14117 13899
* 5 8
+ 339 59
= 14119 14120
spec 73 1 10605
spec 14121 13828 14122
refl 14115
law 14124
subst 14118 14114 13837 14123 14125
spec 14121 14032 14122
subst 14113 14115 13838 14126 14127
refl 14110
law 14129
subst 14112 14105 13838 14128 14130
+ 1 14107
= 14108 14132
refl 14106
law 14134
subst 14133 52 1 10613 14135
subst 14109 14110 14041 14131 14136
spec 10620 14033 10621
subst 14104 14106 14041 14137 14138
refl 14101
law 14140
subst 14103 14095 14041 14139 14141
+ 1 14098
= 14099 14143
= 14097 1
* 51 14033
+ 12677 14146
* 51 14037
+ 12677 14148
= 14149 1
+ 51 14146
+ 51 14148
= 14152 216
= 14148 1
* 51 14032
+ 55 14155
* 51 14036
+ 7117 14157
= 14158 1
+ 1 14155
+ 5 14157
= 14161 8
= 14157 1
* 51 13828
+ 55 14164
* 51 339
+ 7117 14166
= 14167 1
+ 1 14164
+ 5 14166
= 14170 8
spec 56 13828 1999
refl 14169
law 14173
subst 14171 14164 13828 14172 14174
+ 1 14166
= 14167 14176
refl 14165
law 14178
subst 14177 55 1 11106 14179
subst 14168 14169 14032 14175 14180
spec 12000 1 12001
spec 11999 13828 14182
subst 14163 14165 14032 14181 14183
refl 14160
law 14185
subst 14162 14155 14032 14184 14186
+ 1 14157
= 14158 14188
refl 14156
law 14190
subst 14189 55 1 11106 14191
subst 14159 14160 14033 14187 14192
spec 11999 14032 14182
subst 14154 14156 14033 14193 14194
refl 14151
law 14196
subst 14153 14146 14033 14195 14197
+ 1 14148
= 14149 14199
refl 14147
law 14201
subst 14200 12677 51 12692 14202
subst 14150 14151 14034 14198 14203
spec 12699 14033 12700
subst 14145 14147 14034 14204 14205
refl 14096
law 14207
subst 14144 14094 14034 14206 14208
subst 14100 14101 14042 14142 14209
spec 7140 1 7141
spec 7139 14034 14211
subst 14040 14096 14042 14210 14212
subst 14040 14042 13843 14093 14213
* 216 13845
* 2468 13848
= 14216 7137
= 13848 1
* 216 216
* 2468 2468
= 14220 1
+ 216 14032
spec 2476 14032 13095
* 1 216
+ 12697 14224
* 51 2468
* 5 2468
+ 14226 14227
= 14228 1
+ 216 14224
+ 2468 14227
= 14231 2474
= 14227 1
+ 52 13828
+ 10551 339
+ 1 339
= 14235 14236
refl 14234
law 14238
subst 14237 52 1 10613 14239
spec 10620 1 10621
subst 14233 14234 14032 14240 14241
refl 14230
law 14243
subst 14232 14224 14032 14242 14244
+ 1 14227
= 14228 14246
= 14226 1
+ 12677 7117
= 14249 1
+ 51 55
+ 51 7117
= 14252 216
refl 14251
law 14254
subst 14253 55 1 11106 14255
+ 1 7117
= 14249 14257
refl 12698
law 14259
subst 14258 12677 51 12692 14260
subst 14250 14251 216 14256 14261
spec 12699 1 12700
subst 14248 12698 216 14262 14263
refl 14225
law 14265
subst 14247 12697 216 14264 14266
subst 14229 14230 14222 14245 14267
spec 7139 216 14211
subst 14221 14225 14222 14268 14269
subst 14221 14222 14034 14223 14270
* 216 193
* 2468 6
= 14273 7137
refl 14272
law 14275
subst 14274 193 216 8050 14276
* 1 6
= 13848 14278
refl 13845
law 14280
subst 14279 193 216 8050 14281
subst 14218 14272 14219 14277 14282
subst 14218 14219 14034 14271 14283
refl 14215
law 14285
subst 14217 13845 14034 14284 14286
* 1 13848
= 13849 14288
refl 13846
law 14290
subst 14289 193 216 8050 14291
subst 14031 14215 14035 14287 14292
subst 14031 14035 13843 14214 14293
refl 13847
law 14295
subst 14030 13846 13843 14294 14296
subst 13852 14012 13853 14029 14297
subst 13852 13853 13844 14011 14298
subst 13851 13847 13844 14299 14296
+ 51 216
+ 51 14032
* 14301 14302
+ 51 2468
+ 51 14036
* 14304 14305
= 14306 1
+ 1 14041
+ 51 14308
+ 14302 14309
+ 5 14043
+ 51 14311
+ 14305 14312
= 14313 1
+ 14032 14309
+ 51 14315
+ 14036 14312
+ 51 14317
= 14318 216
= 14317 1
+ 13828 14309
+ 1 14321
+ 339 14312
+ 5 14323
= 14324 8
= 14323 1
+ 13828 14308
+ 51 14327
+ 339 14311
+ 51 14329
= 14330 216
= 14329 1
spec 14065 14041 14066
subst 14332 14059 13841 14070 14333
refl 14328
law 14335
subst 14331 14327 13841 14334 14336
spec 13901 14308 13908
subst 14326 14328 13869 14337 14338
refl 14322
law 14340
subst 14325 14321 13869 14339 14341
spec 14072 14309 14073
subst 14320 14322 13870 14342 14343
subst 14320 13870 13843 13871 14344
refl 14316
law 14346
subst 14319 14315 13843 14345 14347
+ 14305 1
+ 51 14071
= 14349 14350
spec 2477 14032 2478
spec 14351 14309 14352
subst 14314 14316 13844 14348 14353
* 51 14302
* 216 14302
+ 14355 14356
* 51 14305
* 2468 14305
+ 14358 14359
= 14360 1
+ 14302 14356
+ 14305 14359
= 14363 14349
= 14359 1
+ 1 13837
+ 14302 14366
+ 5 13854
+ 14305 14368
= 14369 1
+ 14032 14366
+ 51 14371
+ 14036 14368
+ 51 14373
= 14374 216
= 14373 1
+ 13828 14366
+ 1 14377
+ 339 14368
+ 5 14379
= 14380 8
spec 14065 13837 14066
refl 14378
law 14383
subst 14381 14377 14041 14382 14384
spec 14072 14366 14073
subst 14376 14378 14308 14385 14386
refl 14372
law 14388
subst 14375 14371 14308 14387 14389
spec 14351 14366 14352
subst 14370 14372 14309 14390 14391
* 1 14302
+ 14355 14393
* 5 14305
+ 14358 14395
= 14396 1
+ 14302 14393
+ 14305 14395
= 14399 14349
= 14395 1
+ 52 14114
+ 10551 14116
= 14403 1
+ 1 14114
+ 5 14116
= 14406 8
refl 14405
law 14408
subst 14407 14114 13837 14123 14409
+ 1 14116
= 14403 14411
refl 14402
law 14413
subst 14412 52 1 10613 14414
subst 14404 14405 14366 14410 14415
spec 10620 14032 10621
subst 14401 14402 14366 14416 14417
refl 14398
law 14419
subst 14400 14393 14366 14418 14420
+ 1 14395
= 14396 14422
= 14358 1
+ 12677 14155
+ 12677 14157
= 14426 1
+ 51 14155
+ 51 14157
= 14429 216
refl 14428
law 14431
subst 14430 14155 14032 14184 14432
= 14426 14188
refl 14425
law 14435
subst 14434 12677 51 12692 14436
subst 14427 14428 14302 14433 14437
spec 12699 14032 12700
subst 14424 14425 14302 14438 14439
refl 14394
law 14441
subst 14423 14355 14302 14440 14442
subst 14397 14398 14367 14421 14443
spec 7139 14302 14211
subst 14365 14394 14367 14444 14445
subst 14365 14367 14309 14392 14446
refl 14362
law 14448
subst 14364 14356 14309 14447 14449
+ 1 14359
= 14360 14451
refl 14357
law 14453
subst 14452 14355 14302 14440 14454
subst 14361 14362 14310 14450 14455
* 14304 1
+ 55 7137
= 14457 14458
spec 7140 216 7141
spec 14459 14302 14460
subst 14307 14357 14310 14456 14461
subst 14307 14310 13844 14354 14462
* 193 1
s 14464
* 14301 14465
* 14304 13834
= 14467 14457
= 13834 1
+ 14032 51
+ 14036 51
= 14471 1
+ 51 13828
+ 1 14473
spec 7815 13828 7817
+ 13828 51
+ 1 14476
+ 339 51
+ 5 14478
= 14479 8
= 13899 14236
spec 15 13828 1999
spec 14481 51 14482
refl 14477
law 14484
subst 14480 14476 14473 14483 14485
spec 14072 51 14073
subst 14472 14477 14474 14486 14487
subst 14472 14474 14302 14475 14488
s 14032
= 1 14471
+ 14032 0
s 14492
+ 14036 0
s 14494
= 14495 193
add0 14032
law 14497
refl 14493
law 14499
subst 14496 14492 14032 14498 14500
addS 14032 0
law 14502
subst 14472 14493 14490 14501 14503
refl 14470
law 14505
subst 14491 14470 14490 14504 14506
= 13834 193
= 13833 1
* 216 1
* 2468 5
= 14511 1
+ 55 13828
+ 7117 339
= 14514 14236
refl 14513
law 14516
subst 14515 55 1 11106 14517
spec 7139 1 14211
subst 14512 14513 14032 14518 14519
= 13833 64
refl 14464
law 14522
subst 14521 193 216 8050 14523
subst 14509 14510 14032 14520 14524
refl 14465
law 14526
subst 14508 14464 14032 14525 14527
subst 14469 14490 14470 14507 14528
subst 14469 14470 14302 14489 14529
refl 14466
law 14531
subst 14468 14465 14302 14530 14532
* 1 13834
= 13835 14534
s 193
= 839 1
+ 216 51
+ 2468 51
= 14539 1
+ 51 5083
+ 51 2484
= 14542 216
refl 14541
law 14544
subst 14543 5083 216 8033 14545
spec 2476 51 13095
subst 14540 14541 14301 14546 14547
s 216
= 1 14539
+ 216 0
s 14551
+ 2468 0
s 14553
= 14554 193
add0 216
law 14556
refl 14552
law 14558
subst 14555 14551 216 14557 14559
addS 216 0
law 14561
subst 14540 14552 14549 14560 14562
refl 14538
law 14564
subst 14550 14538 14549 14563 14565
= 839 193
refl 14536
law 14568
subst 14567 193 216 8050 14569
subst 14537 14549 14538 14566 14570
subst 14537 14538 14301 14548 14571
* 14536 14465
refl 14573
law 14574
subst 14535 14536 14301 14572 14575
subst 13836 14466 14303 14533 14576
subst 13836 14303 13844 14463 14577
subst 13836 13844 13847 14300 14578
subst 13831 193 5 13832 14579
mp 13824 13825 14580
intro 14581
mp 13821 1999 14582
intro 14583
gen 14584
mp 196 13814 14585
intro 14586
dne 14587
intro 14588
gen 14589
mp 347 13812 14590
intro 14591
spec 198 1 1999
spec 3651 1 3652
mp 229 14594 1999
subst 2206 1 0 1999 2291
mp 3649 14595 14596
intro 14597
mp 192 14593 14598
intro 14599
gen 14600
mp 338 14592 14601
intro 14602
imp 316 89
all 14604
= 9201 17
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
imp 616 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
* 193 5
spec 300 14616 1999
spec 14615 17 14617
imp 624 89
all 14619
imp 14620 89
spec 14619 1 1999
imp 9208 624
* 381 1
+ 14624 5
= 14625 512
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
imp 8301 14630
imp 14631 89
imp 14632 8662
all 14633
= 309 519
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 307 14639
imp 14640 89
= 519 318
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 307 14646
imp 14647 89
imp 14641 14648
all 14649
all 14650
spec 329 112 1999
spec 14651 17 14652
spec 14634 5 14653
spec 14623 1 14654
mp 316 14655 1999
mp 325 14622 14656
intro 14657
mp 14621 1999 14658
intro 14659
gen 14660
mp 14605 14618 14661
intro 14662
dne 14663
gen 14664
gen 14665
gen 14666
mp 336 14603 14667
intro 14668
mp 315 1999 9331
intro 14670
dne 14671
mp 307 1999 14672
mp 313 1999 1999
intro 14674
intro 14675
mp 315 1999 14676
intro 14677
dne 14678
spec 464 1 1999
= 1 9344
subst 14681 309 127 1999 9352
subst 5196 309 318 9353 14682
mp 319 14680 14683
intro 14684
mp 466 1999 14685
intro 14686
gen 14687
mp 312 14679 14688
intro 14689
dne 14690
mp 322 14673 14691
intro 14692
intro 14693
gen 14694
gen 14695
gen 14696
gen 14697
mp 330 14669 14698
intro 14699
= 289 168
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
imp 287 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 299 14710
all 14711
= 7 168
imp 14713 89
all 14714
imp 14715 89
+ 13815 5
= 14717 0
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
imp 14716 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
ind 299
+ 58 0
= 14729 0
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 220 14734
imp 14735 89
spec 14725 0 1999
mp 220 1999 13082
* 193 0
+ 14739 0
= 14740 0
spec 14731 0 1999
* 6 0
+ 14743 0
= 14744 1
mul0 193
law 14746
add0 14739
law 14748
subst 14745 14739 0 14747 14749
mp 14741 14742 14750
intro 14751
mp 14733 14738 14752
intro 14753
mp 14736 14737 14754
intro 14755
mp 14727 14728 14756
+ 571 5
= 14758 283
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 12189 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
mp 293 1999 1999
intro 14769
intro 14770
mp 295 1999 14771
intro 14772
dne 14773
+ 9390 5
= 14775 561
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
imp 12275 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
= 6 283
imp 14786 89
= 881 561
imp 14788 89
all 14789
imp 14790 89
+ 571 168
= 14792 283
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
imp 14791 14797
imp 14798 89
spec 14783 6 1999
imp 2483 89
= 6248 5
imp 14802 89
all 14803
imp 14804 89
imp 14801 14805
imp 1568 14806
spec 210 6 1999
spec 14807 283 14808
mp 8630 14809 1999
mp 14787 14810 1999
mp 14791 1999 14811
+ 288 6
= 14813 168
spec 14794 1 1999
+ 568 168
= 14816 1
s 289
s 9374
= 14819 193
refl 14818
law 14821
subst 14820 289 17 1999 14822
addS 288 5
law 14824
subst 14817 14818 168 14823 14825
mp 14814 14815 14826
intro 14827
mp 14796 14812 14828
intro 14829
mp 14799 14800 14830
intro 14831
mp 14785 1999 14832
intro 14833
+ 571 0
= 14835 283
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
imp 10112 14840
imp 14841 89
spec 14783 0 1999
spec 220 112 1999
mp 10112 1999 14844
* 283 193
+ 14846 0
= 14847 168
spec 14837 193 1999
+ 9817 0
= 14850 1
+ 288 283
= 9661 1
+ 64 1
+ 64 168
= 14854 14855
= 1 561
= 1 168
refl 6
law 14859
subst 14858 6 283 1999 14860
refl 283
law 14862
subst 14857 283 6 14861 14863
+ 58 6
refl 14865
law 14866
subst 14856 6 283 14864 14867
subst 14853 14813 168 14826 14868
mulS 283 1
law 14870
add0 14846
law 14872
subst 14851 14846 14852 14871 14873
subst 14851 14852 168 14869 14874
mp 14848 14849 14875
intro 14876
mp 14839 14845 14877
intro 14878
mp 14842 14843 14879
intro 14880
mp 14785 1999 14881
intro 14882
mp 14787 14834 14883
intro 14884
dne 14885
mp 14785 1999 14886
intro 14887
gen 14888
mp 292 14774 14889
intro 14890
dne 14891
intro 14892
mp 295 1999 9550
intro 14894
dne 14895
mp 287 14893 14896
mp 14768 1999 14897
intro 14898
gen 14899
mp 298 1999 14900
intro 14901
dne 14902
intro 14903
gen 14904
mp 14712 14757 14905
gen 14906
mp 301 14700 14907
intro 14908
= 8 283
imp 14910 89
all 14911
imp 14912 89
imp 14913 268
imp 229 14914
all 14915
imp 14916 272
imp 14917 89
imp 14918 89
imp 229 14919
imp 14920 89
imp 14921 89
all 14922
imp 14923 89
imp 280 14924
all 14925
imp 1605 268
imp 229 14927
all 14928
imp 14929 200
imp 14930 89
imp 14931 89
imp 229 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
ind 280
= 59 168
imp 14939 89
all 14940
imp 14941 89
imp 1605 14942
imp 229 14943
all 14944
imp 102 89
imp 14945 14946
imp 14947 89
imp 14948 89
imp 220 14949
imp 14950 89
spec 14935 193 1999
spec 3825 1 3826
spec 3824 0 14953
mp 229 14954 1999
mp 1605 14955 1999
mp 3815 3816 14956
intro 14957
dne 14958
intro 14959
intro 14960
gen 14961
mp 14945 1999 14962
mp 102 14963 9183
intro 14964
mp 14948 14738 14965
intro 14966
mp 14951 14952 14967
intro 14968
mp 14937 14938 14969
= 8 561
imp 14971 89
all 14972
imp 14973 89
imp 14974 268
imp 229 14975
all 14976
imp 635 89
imp 14977 14978
imp 14979 89
imp 14980 89
imp 229 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
* 5 168
= 216 14987
imp 14988 89
all 14989
imp 14990 89
* 17 283
= 59 14992
imp 14993 89
all 14994
imp 14995 89
imp 14913 14996
imp 229 14997
all 14998
= 113 14987
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14999 15004
imp 15005 89
imp 15006 89
imp 14991 15007
imp 15008 89
spec 14984 14278 1999
= 216 168
imp 15011 89
all 15012
imp 15013 89
spec 236 1 1999
spec 235 6 15015
mp 229 15016 1999
spec 220 5 1999
mp 15014 15017 15018
mp 14991 1999 15019
imp 14858 89
= 70 112
imp 15022 89
all 15023
imp 15024 89
= 70 148
imp 15026 89
all 15027
imp 15028 89
imp 15025 15029
spec 249 1 1999
spec 248 5 15031
spec 15030 168 15032
imp 363 416
imp 229 15034
spec 15035 1 1999
mp 229 15036 1999
spec 251 17 12393
spec 209 168 3261
mp 14913 15039 1999
mp 15021 15040 1999
mp 287 15038 15041
mp 264 15037 15042
mp 268 15033 15043
mp 14996 1999 15044
intro 15045
= 64 14987
spec 14994 5 1999
= 7145 14992
subst 2206 1 168 1999 2291
* 1 283
= 288 15051
spec 66 168 1999
spec 15052 5 15053
subst 15049 168 1 15050 15054
mp 15047 15048 15055
intro 15056
mp 14996 1999 15057
intro 15058
mp 15021 15046 15059
intro 15060
dne 15061
intro 15062
intro 15063
gen 15064
mp 14999 1999 15065
= 8 14987
imp 15067 89
all 15068
imp 15069 89
spec 2354 1 2355
spec 4994 14278 15071
mp 121 15072 1999
spec 259 1 1999
spec 258 6 15074
mp 15014 15075 15018
mp 15070 15073 15076
mp 15003 15066 15077
intro 15078
mp 15006 15020 15079
intro 15080
mp 15009 15010 15081
intro 15082
intro 15083
mp 121 1999 1999
intro 15085
intro 15086
mp 273 1999 15087
intro 15088
dne 15089
mp 121 15084 15090
intro 15091
mp 271 1999 1999
intro 15093
intro 15094
mp 273 1999 15095
intro 15096
dne 15097
mp 271 15092 15098
intro 15099
mp 274 1999 1999
intro 15101
intro 15102
mp 276 1999 15103
intro 15104
dne 15105
mp 274 15100 15106
intro 15107
mp 276 1999 8591
intro 15109
dne 15110
mp 229 15108 15111
intro 15112
mp 277 15113 1999
mp 14986 1999 15114
intro 15115
gen 15116
mp 279 1999 15117
intro 15118
dne 15119
intro 15120
gen 15121
mp 14926 14970 15122
gen 15123
mp 282 14909 15124
intro 15125
+ 10554 1
= 15127 69
imp 15128 89
all 15129
imp 15130 89
= 25 10554
imp 15132 89
all 15133
imp 15134 89
= 113 11388
imp 15136 89
all 15137
imp 15138 89
+ 11388 1
= 15140 5
imp 15141 89
all 15142
imp 15143 89
imp 15144 121
imp 15139 15145
spec 4995 10551 4996
spec 15146 59 15147
= 5 10551
spec 9927 10551 9928
= 1 10554
refl 10551
law 15152
subst 15151 10551 5 10577 15153
mp 15149 15150 15154
mp 15135 15148 15155
= 15140 148
imp 15157 89
all 15158
imp 15159 89
imp 229 15160
imp 2136 15161
= 147 11399
imp 15163 89
all 15164
imp 15165 89
imp 108 15166
imp 2340 15167
all 15168
= 2341 112
imp 15170 89
all 15171
imp 15172 89
* 364 17
+ 15174 1
= 15175 148
imp 15176 89
all 15177
imp 15178 89
imp 108 15179
imp 15173 15180
all 15181
all 15182
spec 157 5 1999
spec 15183 5 15184
spec 15169 51 15185
spec 15162 1 15186
mp 8622 15187 8624
mp 229 15188 1999
mp 15131 15156 15189
intro 15190
gen 15191
gen 15192
mp 260 15126 15193
intro 15194
+ 2488 1
= 15196 2484
imp 15197 89
all 15198
imp 15199 89
= 11267 18
imp 15201 89
all 15202
imp 15203 89
imp 15204 4992
all 15205
spec 166 5 1999
spec 15206 1 15207
spec 164 51 15208
= 169 2484
imp 15210 89
all 15211
imp 15212 89
= 15196 168
imp 15214 89
all 15215
imp 15216 89
+ 2526 1
= 15218 283
imp 15219 89
all 15220
imp 15221 89
= 15218 5
imp 15223 89
all 15224
imp 15225 89
imp 1568 15226
imp 15222 15227
+ 10725 1
= 15229 17
imp 15230 89
all 15231
imp 15232 89
= 15229 5
imp 15234 89
all 15235
imp 15236 89
imp 108 15237
imp 15233 15238
all 15239
spec 125 2484 1999
spec 15240 6 15241
spec 15228 5083 15242
= 2484 6
imp 2490 15226
spec 110 2484 1999
spec 15245 6 15246
subst 14858 6 2468 2505 14860
subst 2490 2468 6 15248 2487
mp 15244 15247 15249
mp 15217 15243 15250
= 7 2484
imp 15252 89
all 15253
imp 15254 89
= 665 168
imp 15256 89
all 15257
imp 15258 89
imp 186 1568
imp 15259 15260
spec 6232 193 6233
spec 15261 5083 15262
mp 173 15263 1999
= 193 5083
imp 8031 186
spec 110 193 1999
spec 15266 5083 15267
subst 8034 5083 216 8033 8048
subst 8031 216 5083 15269 8050
mp 15265 15268 15270
mp 15255 15264 15271
mp 15213 15251 15272
mp 15200 15209 15273
intro 15274
gen 15275
gen 15276
mp 253 15195 15277
intro 15278
= 11047 348
imp 15280 89
all 15281
imp 15282 89
* 112 64
= 15284 69
spec 15281 64 1999
* 127 11200
= 15287 1
* 238 5
* 11399 17
= 15290 7145
refl 15289
law 15292
subst 15291 238 17 1999 15293
= 1 15290
spec 11905 1 11906
spec 11434 5 15296
subst 15295 15289 15284 15297 15293
subst 15288 15289 69 15294 15298
mp 15285 15286 15299
intro 15300
mp 15283 1999 15301
intro 15302
gen 15303
mp 241 1999 15304
intro 15305
dne 15306
intro 15307
gen 15308
gen 15309
gen 15310
mp 250 15279 15311
intro 15312
+ 12677 1
= 15314 69
imp 15315 89
all 15316
imp 15317 89
= 216 12677
imp 15319 89
all 15320
imp 15321 89
= 15314 5
imp 15323 89
all 15324
imp 15325 89
imp 15326 229
imp 15322 15327
spec 3825 12677 3826
spec 15328 59 15329
= 51 12677
imp 3870 229
spec 110 51 1999
spec 15332 12677 15333
= 1 12677
refl 12677
law 15336
subst 15335 12677 51 12692 15337
mp 15331 15334 15338
mp 15322 15330 15339
= 15314 148
imp 15341 89
all 15342
imp 15343 89
imp 229 15344
imp 493 15345
= 10123 11399
imp 15347 89
all 15348
imp 15349 89
imp 108 15350
imp 359 15351
all 15352
spec 10138 5 10139
spec 15353 51 15354
spec 15346 1 15355
mp 225 15356 1999
mp 229 15357 1999
mp 15318 15340 15358
intro 15359
intro 15360
gen 15361
gen 15362
mp 237 15313 15363
intro 15364
imp 97 220
spec 175 0 1999
spec 15366 1 15367
mp 97 15368 2915
gen 15369
mp 221 15365 15370
intro 15371
spec 8981 1 8982
mp 108 15373 1999
mp 187 15374 1999
mp 186 6235 15375
mp 204 15376 1999
mp 6222 6223 15377
intro 15378
dne 15379
intro 15380
intro 15381
gen 15382
gen 15383
mp 215 15372 15384
intro 15385
mp 192 14593 1999
spec 2581 1 1999
+ 561 5
= 15389 1
= 1 133
refl 135
law 15392
subst 15391 135 17 1999 15393
subst 3053 17 135 15394 3055
= 15389 128
+ 51 2481
+ 112 193
+ 127 6
= 1 15399
= 15399 1
+ 112 216
+ 127 2468
= 15403 1
+ 51 5501
= 15405 216
spec 10940 1 10941
refl 5102
law 15408
subst 15406 113 2481 15407 15409
+ 127 216
+ 51 128
= 15411 15412
spec 10952 51 10953
spec 15413 1 15414
subst 15404 5102 15397 15410 15415
= 15399 128
refl 15398
law 15418
subst 15417 193 216 8050 15419
subst 15401 15402 15397 15416 15420
subst 15400 15398 15397 15421 15419
+ 10700 5
= 15423 1
+ 10700 1
= 15425 15412
spec 2477 112 2478
spec 15426 1 15427
subst 15424 5102 15397 15410 15428
= 15389 13
refl 665
law 15431
subst 15430 283 5092 11566 15432
subst 15390 5101 15397 15429 15433
subst 15390 15397 15398 15422 15434
subst 15396 193 5 13832 15435
subst 15390 135 17 15395 15436
mp 2570 15388 15437
intro 15438
mp 2583 1999 15439
intro 15440
gen 15441
mp 196 15387 15442
intro 15443
dne 15444
mp 2573 1999 15445
intro 15446
= 112 113
= 1 2293
refl 2324
law 15450
subst 15449 2324 17 2334 15451
subst 15448 0 1 14596 15452
subst 2901 25 5 1999 15453
mp 37 1999 15454
intro 15455
dne 15456
mp 2573 1999 15457
intro 15458
mp 192 15447 15459
intro 15460
dne 15461
mp 2573 1999 15462
intro 15463
gen 15464
mp 107 1999 15465
intro 15466
dne 15467
intro 15468
intro 15469
gen 15470
gen 15471
mp 211 15386 15472
intro 15473
imp 7187 89
all 15475
imp 15476 89
imp 1569 15477
all 15478
imp 206 15479
all 15480
imp 97 89
imp 15482 1605
all 15483
ind 206
mp 97 1999 2915
intro 15486
dne 15487
intro 15488
gen 15489
mp 15484 15485 15490
= 25 283
imp 15492 89
all 15493
imp 15494 89
spec 175 1 1999
spec 174 17 15496
imp 14978 363
spec 15498 1 1999
= 562 6
imp 15500 89
all 15501
imp 15502 89
imp 635 15503
spec 175 17 1999
spec 15504 1 15505
mp 121 15506 1999
subst 2743 193 5 13832 15507
mp 2573 1999 15508
intro 15509
mp 272 15499 15510
mp 264 15497 15511
subst 14974 193 5 13832 15512
mp 15495 1999 15513
intro 15514
gen 15515
mp 196 15387 15516
intro 15517
dne 15518
mp 15477 1999 15519
intro 15520
spec 97 6 1999
subst 14913 0 1 14596 15522
mp 15477 1999 15523
intro 15524
mp 192 15521 15525
intro 15526
dne 15527
intro 15528
gen 15529
intro 15530
gen 15531
mp 15481 15491 15532
mp 207 15474 15533
intro 15534
= 193 0
imp 15536 89
= 6 193
imp 15538 89
all 15539
imp 15540 89
imp 15537 15541
imp 198 15542
all 15543
= 0 0
imp 15545 89
= 0 193
imp 15547 89
all 15548
imp 15549 89
imp 15546 15550
ind 198
mp 15545 1999 4936
intro 15553
dne 15554
intro 15555
mp 15551 15552 15556
= 193 193
spec 15539 1 1999
refl 193
law 15560
mp 15558 15559 15561
intro 15562
intro 15563
intro 15564
gen 15565
mp 15544 15557 15566
mp 199 15535 15567
intro 15568
mp 186 6235 1999
spec 110 1 1999
spec 109 5 15571
subst 2763 5 1 1999 2784
mp 2206 15572 15573
mp 204 15570 15574
mp 6222 6223 15575
intro 15576
intro 15577
gen 15578
gen 15579
mp 190 15569 15580
intro 15581
nz 1
law 15583
= 8051 2192
+ 1 6
= 15586 8036
= 6 0
imp 15587 15588
+ 1 168
= 15590 13
= 168 5
imp 15591 15592
all 15593
spec 46 193 1999
spec 15594 0 15595
spec 15589 5 15596
= 1 2324
refl 2192
law 15599
subst 15598 2192 5 2495 15600
subst 7787 5 2192 15601 1999
subst 8025 7808 7 13093 8055
subst 8025 7 2192 15602 15603
mp 15585 15597 15604
mp 15536 15584 15605
mp 89 1999 15606
intro 15607
gen 15608
mp 179 1999 15609
intro 15610
dne 15611
intro 15612
gen 15613
mp 182 15582 15614
intro 15615
spec 15257 1 1999
+ 283 5
= 15618 193
= 1 135
refl 25
law 15621
subst 15620 25 5 1999 15622
subst 2763 5 25 15623 2784
= 15618 1
+ 51 42
s 25
= 1 1502
= 1502 1
+ 42 51
+ 2048 51
= 15631 1
+ 1 2470
spec 7815 17 7817
+ 1 2488
+ 5 2526
= 15636 8
refl 15635
law 15638
subst 15637 2488 2470 2525 15639
= 2049 2515
spec 22 17 7825
spec 15641 51 15642
subst 15632 15635 15633 15640 15643
subst 15632 15633 15626 15634 15644
s 42
= 1 15631
+ 42 0
s 15648
+ 2048 0
s 15650
= 15651 193
add0 42
law 15653
refl 15649
law 15655
subst 15652 15648 42 15654 15656
addS 42 0
law 15658
subst 15632 15649 15646 15657 15659
refl 15630
law 15661
subst 15647 15630 15646 15660 15662
= 1502 193
spec 2523 1 2524
refl 15627
law 15666
subst 15664 25 42 15665 15667
subst 15629 15646 15630 15663 15668
subst 15629 15630 15626 15645 15669
subst 15628 15627 15626 15670 15667
+ 5092 5
= 15672 1
+ 51 135
= 15674 216
refl 2472
law 15676
subst 15675 25 42 15665 15677
spec 5103 1 5104
subst 15673 2472 15626 15678 15679
= 15618 13
refl 169
law 15682
subst 15681 168 2470 2540 15683
subst 15625 2471 15626 15680 15684
subst 15625 15626 15627 15671 15685
subst 15619 25 5 15624 15686
mp 170 15617 15687
intro 15688
mp 15259 1999 15689
intro 15690
gen 15691
mp 107 1999 15692
intro 15693
dne 15694
intro 15695
gen 15696
gen 15697
mp 176 15616 15698
intro 15699
spec 130 1 1999
+ 113 5
= 15702 18
= 11267 113
= 5501 112
imp 15704 15705
= 8109 8
= 8108 5
imp 15707 15708
all 15709
spec 40 113 1999
spec 15710 17 15711
spec 15706 5 15712
+ 5501 17
= 15714 1
+ 1 2048
+ 133 5
= 1 15717
= 15717 1
+ 2072 5
= 15720 1
+ 5 2481
spec 32 112 5880
+ 17 5501
= 15724 25
refl 2515
law 15726
subst 15725 113 2481 15407 15727
+ 17 128
= 2073 15729
spec 5077 112 5078
spec 15730 1 15731
subst 15721 2515 15722 15728 15732
subst 15721 15722 15716 15723 15733
= 15717 13
spec 10940 5 10941
refl 159
law 15737
subst 15735 135 2048 15736 15738
subst 15719 2049 15716 15734 15739
subst 15718 159 15716 15740 15738
+ 2481 5
+ 2126 17
= 15743 1
+ 1 135
+ 5 133
= 15746 8
refl 15745
law 15748
subst 15747 135 2048 15736 15749
= 2127 10961
spec 22 112 7825
spec 15751 5 15752
subst 15744 15745 15716 15750 15753
= 15714 42
refl 15702
law 15756
subst 15755 113 2481 15407 15757
subst 15715 15742 15716 15754 15758
subst 15715 15716 159 15741 15759
subst 15715 159 18 1999 15760
mp 15703 15713 15761
mp 114 15701 15762
intro 15763
mp 132 1999 15764
intro 15765
gen 15766
mp 162 1999 15767
intro 15768
dne 15769
intro 15770
gen 15771
gen 15772
gen 15773
mp 167 15700 15774
intro 15775
* 364 112
+ 15777 1
= 15778 146
imp 15779 89
all 15780
imp 15781 89
* 512 127
+ 15783 1
= 15784 15777
imp 15785 89
all 15786
imp 15787 89
+ 11176 11047
+ 15777 15789
= 15790 146
spec 15786 15789 1999
+ 11201 64
+ 15783 15793
= 15794 11689
= 1 10346
refl 475
law 15797
subst 15796 475 127 1999 15798
subst 3679 127 475 15799 3681
* 10346 5
+ 11201 15801
+ 15783 15802
* 10346 1
= 15803 15804
= 1 5501
refl 113
law 15807
subst 15806 113 17 1999 15808
subst 3053 17 113 15809 3055
= 15803 1
+ 11176 11315
+ 10387 15812
+ 64 15813
* 475 113
* 10346 5501
= 1 15816
= 15816 1
+ 5 364
* 15819 2481
+ 17 512
* 15821 2126
= 15822 1
+ 64 11176
+ 10387 11315
+ 15824 15825
+ 11200 11201
* 127 512
+ 10406 15828
+ 15827 15829
= 15830 1
+ 11176 15825
+ 64 15832
+ 11201 15829
+ 11200 15834
= 15835 11219
+ 11201 10433
+ 10406 12541
= 15837 15838
spec 13503 10387 13504
spec 15839 11315 15840
refl 15833
law 15842
subst 15836 15832 15813 15841 15843
+ 15827 1
+ 11200 12541
= 15845 15846
spec 11335 11176 11336
spec 15847 15825 15848
subst 15831 15833 15814 15844 15849
* 5 2481
* 364 2481
+ 15851 15852
* 17 2126
* 512 2126
+ 15854 15855
= 15856 1
+ 15824 15852
+ 15827 15855
= 15859 15845
= 15855 1
+ 10715 15777
+ 11020 15783
= 15863 1
+ 10387 15777
+ 10406 15783
= 15866 10433
spec 11027 112 11028
refl 15865
law 15869
subst 15867 15777 11315 15868 15870
+ 1 15783
= 15863 15872
refl 15862
law 15874
subst 15873 10715 10387 11029 15875
subst 15864 15865 15825 15871 15876
* 512 8
+ 11020 11026
= 15878 15879
* 519 8
* 519 5
+ 15882 13647
= 15881 15883
all 15884
spec 74 364 1999
spec 15885 1 15886
spec 15880 112 15887
subst 15861 15862 15825 15877 15888
refl 15858
law 15890
subst 15860 15852 15825 15889 15891
+ 1 15855
= 15856 15893
= 15854 1
+ 59 11176
+ 69 11201
= 15897 13340
refl 15896
law 15899
subst 15898 59 64 12597 15900
spec 10568 1 10569
spec 72 112 15902
subst 15895 15896 15824 15901 15903
refl 15853
law 15905
subst 15894 15851 15824 15904 15906
subst 15857 15858 15826 15892 15907
* 15821 1
+ 70 11026
= 15909 15910
* 135 1
+ 238 59
= 15912 15913
all 15914
spec 80 5 1999
spec 15915 364 15916
spec 15911 2481 15917
subst 15823 15853 15826 15908 15918
subst 15823 15826 15814 15850 15919
* 15819 113
* 15821 5501
= 15922 15909
refl 15921
law 15924
subst 15923 113 2481 15407 15925
* 1 5501
= 15816 15927
spec 10662 5 10663
refl 15815
law 15930
subst 15928 475 15819 15929 15931
subst 15818 15921 15820 15926 15932
subst 15818 15820 15814 15920 15933
subst 15817 15815 15814 15934 15931
+ 10387 11176
+ 64 15936
+ 11315 15937
+ 10406 11201
+ 11200 15939
+ 15828 15940
= 15941 1
+ 11315 15936
+ 64 15943
+ 15828 15939
+ 11200 15945
= 15946 11219
= 15945 1
+ 11315 11176
+ 10387 15949
+ 15828 11201
+ 10406 15951
= 15952 10433
+ 15828 1
+ 1 15828
= 15954 15955
spec 15 11315 1999
spec 15956 11176 15957
refl 15950
law 15959
subst 15953 15949 15812 15958 15960
+ 15828 10433
+ 10406 15954
= 15962 15963
* 364 519
+ 15965 8
+ 15965 1
+ 5 15967
= 15966 15968
all 15969
spec 34 11315 1999
spec 15970 10387 15971
spec 15964 11176 15972
subst 15948 15950 15813 15961 15973
refl 15944
law 15975
subst 15947 15943 15813 15974 15976
+ 15828 11219
+ 11200 15954
= 15978 15979
spec 15970 64 15971
spec 15980 15936 15981
subst 15942 15944 15814 15977 15982
* 475 1
+ 11176 15984
+ 11315 15985
+ 15828 15802
= 15987 15954
= 15802 1
+ 64 10387
+ 11176 15990
+ 11200 10406
+ 11201 15992
= 15993 1
+ 11176 10387
+ 64 15995
+ 11201 10406
+ 11200 15997
= 15998 11219
spec 13341 10387 13342
refl 15996
law 16001
subst 15999 15995 15936 16000 16002
+ 11201 11219
= 16004 15846
spec 13503 64 13504
spec 16005 10387 16006
subst 15994 15996 15937 16003 16007
= 15802 12541
= 15801 1
* 15819 1
* 15821 5
= 16012 1
+ 59 10715
+ 69 11020
= 16015 1
+ 64 10715
+ 11200 11020
= 16018 11219
refl 16017
law 16020
subst 16019 10715 10387 11029 16021
= 16015 11033
refl 16014
law 16024
subst 16023 59 64 12597 16025
subst 16016 16017 15990 16022 16026
spec 15911 1 15917
subst 16013 16014 15990 16027 16028
= 15801 64
refl 15984
law 16031
subst 16030 475 15819 15929 16032
subst 16010 16011 15990 16029 16033
refl 15985
law 16035
subst 16009 15984 15990 16034 16036
subst 15989 15991 15937 16008 16037
refl 15986
law 16039
subst 15988 15985 15937 16038 16040
+ 1 15802
= 15803 16042
+ 15777 15985
refl 16044
law 16045
subst 16043 15777 11315 15868 16046
subst 15811 15986 15938 16041 16047
subst 15811 15938 15814 15983 16048
subst 15811 15814 15815 15935 16049
subst 15805 113 17 15810 16050
subst 15795 475 127 15800 16051
mp 15791 15792 16052
intro 16053
mp 15788 1999 16054
intro 16055
gen 16056
mp 116 1999 16057
intro 16058
dne 16059
mp 15782 1999 16060
intro 16061
gen 16062
mp 131 1999 16063
intro 16064
dne 16065
intro 16066
intro 16067
gen 16068
gen 16069
gen 16070
gen 16071
mp 158 15776 16072
intro 16073
+ 364 112
+ 16075 1
= 16076 133
imp 16077 89
all 16078
imp 16079 89
+ 512 127
+ 16081 1
= 16082 16075
imp 16083 89
all 16084
imp 16085 89
+ 16075 8
= 16087 133
spec 16084 8 1999
+ 16081 18
= 16090 2481
+ 10346 1
= 16090 16092
= 16090 1
+ 5 2085
+ 1 16095
+ 475 113
+ 10346 5501
= 1 16098
= 16098 1
+ 15819 2481
+ 15821 2126
= 16102 1
+ 1 2085
+ 5 16104
spec 32 2085 5880
+ 364 2481
+ 5 16107
+ 512 2126
+ 17 16109
= 16110 25
= 16109 1
+ 1 16075
+ 5 16081
= 16114 8
spec 10662 112 10663
refl 16113
law 16117
subst 16115 16075 2085 16116 16118
+ 512 8
+ 5 2840
= 16120 16121
+ 519 8
+ 5 2845
= 16123 16124
all 16125
spec 34 364 1999
spec 16126 1 16127
spec 16122 112 16128
subst 16112 16113 16104 16119 16129
refl 16108
law 16131
subst 16111 16107 16104 16130 16132
+ 15821 1
+ 17 2840
= 16134 16135
spec 5077 364 5078
spec 16136 2481 16137
subst 16103 16108 16105 16133 16138
subst 16103 16105 16096 16106 16139
+ 15819 113
+ 15821 5501
= 16142 16134
refl 16141
law 16144
subst 16143 113 2481 15407 16145
+ 1 5501
= 16098 16147
refl 16097
law 16149
subst 16148 475 15819 15929 16150
subst 16100 16141 16101 16146 16151
subst 16100 16101 16096 16140 16152
subst 16099 16097 16096 16153 16150
+ 2085 13
+ 127 512
+ 16156 2137
= 16157 1
+ 1 15819
+ 112 16159
+ 5 15821
+ 127 16161
= 16162 1
+ 112 15819
+ 1 16164
+ 127 15821
+ 5 16166
= 16167 8
+ 127 25
= 16169 15729
spec 10952 5 10953
spec 16170 364 16171
refl 16165
law 16173
subst 16168 16164 16095 16172 16174
spec 10962 15819 10963
subst 16163 16165 16096 16175 16176
+ 364 13
+ 112 16178
+ 512 2137
+ 127 16180
= 16181 128
= 16180 1
+ 1 475
+ 5 10346
= 16185 8
refl 16184
law 16187
subst 16186 475 15819 15929 16188
spec 16122 5 16128
subst 16183 16184 16159 16189 16190
refl 16179
law 16192
subst 16182 16178 16159 16191 16193
+ 16156 1
+ 127 2840
= 16195 16196
+ 475 1
= 16198 10949
all 16199
spec 23 112 1999
spec 16200 364 16201
spec 16197 13 16202
subst 16158 16179 16160 16194 16203
subst 16158 16160 16096 16177 16204
+ 2085 8
+ 16156 18
= 16207 16195
refl 16206
law 16209
subst 16208 8 13 5868 16210
+ 1 18
= 16090 16212
refl 16087
law 16214
subst 16213 16075 2085 16116 16215
subst 16094 16206 16155 16211 16216
subst 16094 16155 16096 16205 16217
subst 16094 16096 16097 16154 16218
subst 16093 113 17 15810 16219
subst 16091 475 127 15800 16220
mp 16088 16089 16221
intro 16222
mp 16086 1999 16223
intro 16224
gen 16225
mp 116 1999 16226
intro 16227
dne 16228
mp 16080 1999 16229
intro 16230
gen 16231
mp 131 1999 16232
intro 16233
dne 16234
intro 16235
intro 16236
gen 16237
gen 16238
gen 16239
gen 16240
mp 145 16074 16241
intro 16242
= 10960 17
spec 15171 8 1999
+ 364 18
= 16246 1
= 16246 13
= 1 8108
subst 16249 5501 112 1999 8245
subst 3677 112 5501 16250 2365
+ 1 2126
+ 8108 5
= 1 16253
= 16253 1
+ 8439 5
= 16256 1
+ 5 7347
spec 32 127 5880
+ 17 475
= 16260 25
spec 10726 1 10727
refl 10961
law 16263
subst 16261 128 7347 16262 16264
+ 8439 1
+ 17 2341
= 16266 16267
spec 5077 127 5078
spec 16268 1 16269
subst 16257 10961 16258 16265 16270
subst 16257 16258 16252 16259 16271
= 16253 13
spec 10726 5 10727
refl 11267
law 16275
subst 16273 5501 2126 16274 16276
subst 16255 2127 16252 16272 16277
subst 16254 11267 16252 16278 16276
+ 127 13
+ 364 2137
= 16281 1
+ 5 8108
= 16283 8
refl 16147
law 16285
subst 16284 5501 2126 16274 16286
all 16122
spec 34 127 1999
spec 16288 1 16289
spec 10951 5 16290
subst 16282 16147 16252 16287 16291
= 16246 2341
refl 10960
law 16294
subst 16293 8 13 5868 16295
subst 16247 16280 16252 16292 16296
subst 16247 16252 11267 16279 16297
subst 16248 5501 112 16251 16298
subst 16247 113 17 15810 16299
mp 16244 16245 16300
intro 16301
mp 15173 1999 16302
intro 16303
gen 16304
mp 116 1999 16305
intro 16306
dne 16307
mp 4992 1999 16308
intro 16309
gen 16310
mp 116 1999 16311
intro 16312
dne 16313
intro 16314
intro 16315
gen 16316
gen 16317
gen 16318
mp 126 16243 16319
intro 16320
= 2192 1
spec 106 0 1999
= 2324 1
subst 16324 5 1 1999 2495
mp 16322 16323 16325
intro 16326
intro 16327
gen 16328
gen 16329
mp 111 16321 16330
intro 16331
= 5083 193
spec 100 51 1999
= 1 6
subst 16335 193 216 8050 15561
subst 8035 216 193 16336 8033
mp 16333 16334 16337
intro 16338
gen 16339
mp 103 16332 16340
intro 16341
spec 95 1 1999
spec 3 1 1999
mp 3 16343 16344
intro 16345
gen 16346
mp 98 16342 16347
intro 16348
= 8036 1
spec 90 0 1999
mp 16350 16351 8040
intro 16352
gen 16353
mp 93 16349 16354
intro 16355
* 69 193
* 5 193
* 17 16358
= 16357 16359
imp 84 16360
all 16361
* 59 0
* 1 0
* 5 16364
= 16363 16365
ind 84
* 69 0
= 16368 1
* 5 0
* 17 0
= 16371 70
= 1 16370
mul0 1
law 16374
refl 16364
law 16376
subst 16373 16364 0 16375 16377
refl 16370
law 16379
subst 16372 0 16364 16378 16380
= 1 16371
mul0 5
law 16383
subst 16382 16370 0 16384 16380
subst 3649 16370 16365 16381 16385
mul0 59
law 16387
subst 16369 0 16365 16386 16388
mp 16366 16367 16389
* 348 6
= 16391 1
+ 82 69
* 348 5
+ 16394 348
= 16395 1
+ 83 69
+ 13754 348
= 16398 1
+ 59 5
* 17 16400
+ 69 17
* 112 16402
= 16403 238
* 17 6
= 1 16405
mulS 5 1
law 16407
refl 16358
law 16409
subst 16406 16358 16400 16408 16410
refl 16401
law 16412
subst 16404 16400 16358 16411 16413
= 1 16403
+ 69 1
* 112 16416
+ 13754 238
= 16417 16418
spec 11402 59 11403
spec 16419 5 16420
subst 16415 16401 16397 16421 16413
subst 16399 16401 16359 16414 16422
= 16395 12902
refl 16393
law 16425
subst 16424 82 83 1999 16426
subst 16396 16397 16359 16423 16427
mulS 69 1
law 16429
subst 16392 16393 16359 16428 16430
intro 16431
gen 16432
mp 16362 16390 16433
gen 16434
gen 16435
mp 87 16356 16436
intro 16437
* 5054 5
= 16439 1
* 1 18
* 5 5054
= 16442 1
+ 7145 64
+ 11176 11200
= 16445 1
+ 70 64
+ 148 11200
+ 148 1
= 16448 16449
spec 66 1 1999
spec 65 5 16451
refl 16447
law 16453
subst 16450 64 59 16452 16454
+ 1 11200
= 16445 16456
spec 65 17 16451
refl 16444
law 16459
subst 16457 7145 70 16458 16460
subst 16446 16447 77 16455 16461
* 5 113
+ 11176 59
= 16463 16464
spec 73 17 10605
spec 16465 5 16466
subst 16443 16444 77 16462 16467
* 5054 1
* 1 5054
= 16469 16470
spec 66 18 1999
spec 16471 1 16472
subst 16440 16441 77 16468 16473
gen 16474
gen 16475
gen 16476
mp 81 16438 16477
intro 16478
* 17 8051
* 17 193
+ 69 16481
= 16480 16482
imp 72 16483
all 16484
* 5 8036
+ 59 16370
= 16486 16487
ind 72
* 17 2192
= 16490 1
= 69 1
+ 59 0
+ 69 0
= 16494 16416
refl 16493
law 16496
subst 16495 0 16370 16385 16497
= 1 16494
add0 59
law 16500
subst 16499 16493 59 16501 16497
subst 16492 16493 16487 16498 16502
= 16490 70
refl 16486
law 16505
subst 16504 8036 1 8040 16506
subst 16491 59 16487 16503 16507
mp 16488 16489 16508
* 112 8024
= 16510 1
* 17 9
* 112 1520
= 16513 1
+ 68 17
* 112 18
+ 16516 112
= 16517 1
+ 71 17
+ 348 148
+ 16520 112
= 16521 1
+ 70 17
+ 69 16523
+ 148 112
+ 348 16525
+ 348 1
= 16526 16527
* 112 6
= 1 16529
mulS 17 1
law 16531
refl 16481
law 16533
subst 16530 16481 16523 16532 16534
refl 16524
law 16536
subst 16528 16523 16481 16535 16537
+ 16520 1
+ 348 16449
= 16539 16540
+ 11171 5
+ 16542 1
+ 11171 8
= 16543 16544
all 16545
spec 23 69 1999
spec 16546 70 16547
spec 16541 17 16548
subst 16522 16524 16482 16538 16549
= 16517 2481
refl 16515
law 16552
subst 16551 68 71 1999 16553
subst 16518 16519 16482 16550 16554
mulS 17 8
law 16556
subst 16514 16515 16482 16555 16557
= 16510 238
addS 5 1
law 16560
refl 16480
law 16562
subst 16559 8051 9 16561 16563
subst 16511 16512 16482 16558 16564
intro 16565
gen 16566
mp 16485 16509 16567
gen 16568
gen 16569
mp 75 16479 16570
intro 16571
= 16358 14616
imp 65 16573
all 16574
= 16364 48
ind 65
= 16370 1
* 0 5
= 1 16579
spec 49 1 1999
refl 48
law 16582
subst 16580 48 0 16581 16583
subst 16578 0 48 16584 16375
mp 16576 16577 16585
= 16405 1
= 16402 1
+ 64 5
* 6 17
= 1 16590
spec 62 1 1999
spec 61 5 16592
refl 14616
law 16594
subst 16591 14616 16589 16593 16595
= 16402 42
refl 16400
law 16598
subst 16597 59 64 1999 16599
subst 16588 16589 14616 16596 16600
subst 16587 16400 14616 16601 16408
intro 16602
gen 16603
mp 16575 16586 16604
gen 16605
mp 67 16572 16606
intro 16607
* 6 193
+ 16358 193
= 16609 16610
imp 61 16611
all 16612
+ 16364 0
= 14739 16614
ind 61
= 14743 1
+ 16370 0
= 1 16618
add0 16364
law 16620
refl 16614
law 16622
subst 16619 16614 16364 16621 16623
subst 3649 16364 16614 16624 16378
subst 16617 0 16614 16625 14747
mp 16615 16616 16626
* 168 6
= 16628 1
+ 13305 168
= 16630 1
+ 60 6
+ 69 5
+ 16633 168
= 16634 1
+ 60 5
s 16636
+ 16633 17
s 16638
= 16639 1
+ 16400 1
s 16641
+ 16402 5
s 16643
= 16644 1
+ 16400 193
+ 16402 6
= 16647 15586
refl 16646
law 16649
subst 16648 16400 16358 16411 16650
= 1 16647
addS 16400 1
law 16653
subst 16652 16646 16642 16654 16650
subst 16645 16646 16610 16651 16655
= 16639 193
+ 16633 1
+ 16416 5
= 16658 16659
+ 445 1
+ 16527 5
= 16661 16662
all 16663
spec 29 59 1999
spec 16664 1 16665
spec 16660 5 16666
refl 16637
law 16668
subst 16657 16636 16641 16667 16669
subst 16640 16642 16610 16656 16670
addS 60 5
law 16672
subst 16635 16637 16610 16671 16673
= 16630 15590
subst 16675 58 60 1999 14867
subst 16631 16632 16610 16674 16676
mulS 6 1
law 16678
subst 16629 14865 16610 16677 16679
intro 16680
gen 16681
mp 16613 16627 16682
gen 16683
mp 63 16608 16684
intro 16685
* 51 193
= 16687 193
imp 56 16688
all 16689
* 51 0
= 16691 0
ind 56
mul0 51
law 16694
mp 16692 16693 16695
* 51 6
= 16697 1
+ 55 51
+ 7117 51
= 16700 1
+ 55 0
s 16702
+ 7117 0
s 16704
= 16705 1
s 55
s 7117
= 16708 193
refl 16707
law 16710
subst 16709 55 1 1999 16711
= 16705 193
add0 55
law 16714
refl 16703
law 16716
subst 16713 16702 55 16715 16717
subst 16706 16707 193 16712 16718
addS 55 0
law 16720
subst 16701 16703 193 16719 16721
mulS 51 1
law 16723
subst 16698 16699 193 16722 16724
intro 16725
gen 16726
mp 16690 16696 16727
mp 57 16686 16728
intro 16729
= 10551 1
+ 16364 1
+ 16370 5
= 16733 1
= 16733 13
refl 16732
law 16736
subst 16735 16364 0 16375 16737
subst 16734 2 1 16344 16738
mulS 1 0
law 16740
subst 16731 16732 1 16739 16741
gen 16742
mp 54 16730 16743
intro 16744
* 0 193
= 16746 0
imp 49 16747
all 16748
* 0 0
= 16750 0
ind 49
mul0 0
law 16753
mp 16751 16752 16754
* 0 6
= 16756 1
+ 48 0
+ 16579 0
= 16759 1
add0 48
law 16761
subst 16760 48 0 1999 16762
mulS 0 1
law 16764
subst 16757 16758 0 16763 16765
intro 16766
gen 16767
mp 16749 16755 16768
mp 50 16745 16769
intro 16770
= 113 25
imp 16772 3052
= 128 8
= 127 5
imp 16774 16775
all 16776
spec 40 17 1999
spec 16777 5 16778
spec 16773 1 16779
spec 14 5 8032
subst 2102 13 8 16781 1999
subst 5698 42 8 16782 15665
mp 36 16780 16783
intro 16784
gen 16785
gen 16786
gen 16787
mp 47 16771 16788
intro 16789
+ 17 193
= 16791 8051
imp 16792 37
imp 38 16793
all 16794
= 2192 8036
imp 16796 104
ind 38
subst 16324 8036 1 8040 1999
subst 2992 2192 1 16799 15601
intro 16800
mp 16797 16798 16801
= 15627 9
inj 25 8
law 16804
+ 112 6
= 16806 1
subst 16807 8051 9 16561 1999
= 1 16806
addS 17 1
law 16810
refl 16791
law 16812
subst 16809 16791 15627 16811 16813
subst 15629 16791 9 16808 16814
mp 16803 16805 16815
mp 36 1999 16816
intro 16817
intro 16818
gen 16819
mp 16795 16802 16820
gen 16821
gen 16822
mp 41 16790 16823
intro 16824
+ 112 18
= 16826 1
+ 5054 5
= 16828 1
spec 5075 1 5079
= 16828 13
refl 19
law 16832
subst 16831 18 2137 5085 16833
subst 16829 2138 31 16830 16834
= 1 16828
+ 5054 1
= 16837 11245
spec 11269 5 11270
spec 16838 1 16839
subst 16836 19 20 16840 16833
subst 16827 19 31 16835 16841
gen 16842
gen 16843
gen 16844
mp 35 16825 16845
intro 16846
+ 17 13
+ 135 17
= 1 16849
spec 11269 1 11270
spec 5076 5 16851
refl 26
law 16853
subst 16850 26 16848 16852 16854
= 16826 113
refl 20
law 16857
subst 16856 8 13 5868 16858
subst 16827 16848 26 16855 16859
subst 16829 20 26 16860 16840
gen 16861
gen 16862
gen 16863
mp 30 16847 16864
intro 16865
+ 18 193
+ 17 8051
= 16867 16868
imp 21 16869
all 16870
+ 8 0
+ 5 8036
= 16872 16873
ind 21
+ 18 0
= 16876 1
= 18 25
= 1 2192
refl 8036
law 16880
subst 16879 8036 1 8040 16881
subst 16878 1 8036 16882 5832
add0 8
law 16884
subst 16877 8 16873 16883 16885
mp 16874 16875 16886
+ 5054 6
= 16888 1
s 19
s 16828
= 16891 1
s 20
s 16826
= 16894 1
+ 17 9
+ 112 1520
= 16897 113
= 1 8024
subst 16899 8051 9 16561 8053
refl 16896
law 16901
subst 16898 9 8051 16900 16902
= 1 16897
addS 17 8
law 16905
subst 16904 16896 16893 16906 16902
subst 16895 16896 16868 16903 16907
= 16891 193
refl 16890
law 16910
subst 16909 19 20 1999 16911
subst 16892 16893 16868 16908 16912
addS 18 1
law 16914
subst 16889 16890 16868 16913 16915
intro 16916
gen 16917
mp 16871 16887 16918
gen 16919
gen 16920
mp 24 16866 16921
intro 16922
= 8051 13088
imp 14 16924
all 16925
= 8036 2
ind 14
= 1 2055
refl 2
law 16930
subst 16929 2 1 16344 16931
subst 16322 1 2 16932 8040
mp 16927 16928 16933
= 1 2457
spec 11 1 1999
spec 10 5 16936
subst 16935 13088 7830 16937 13099
subst 7848 8 13 1999 7850
subst 7810 7830 13088 16938 16939
subst 8025 9 13088 16940 16561
intro 16941
gen 16942
mp 16926 16934 16943
gen 16944
mp 16 16923 16945
intro 16946
+ 6 193
s 8051
= 16948 16949
imp 10 16950
all 16951
+ 193 0
= 16953 8037
ind 10
+ 6 0
= 16956 1
subst 15538 1 8036 16882 15561
add0 193
law 16959
subst 16957 193 8037 16958 16960
mp 16954 16955 16961
+ 168 6
= 16963 1
s 7
s 5052
= 16966 1
s 9
s 1520
= 16969 193
refl 16968
law 16971
subst 16970 9 8051 16900 16972
= 16966 193
refl 16965
law 16975
subst 16974 7 9 1999 16976
subst 16967 16968 16949 16973 16977
addS 6 1
law 16979
subst 16964 16965 16949 16978 16980
intro 16981
gen 16982
mp 16952 16962 16983
gen 16984
mp 12 16947 16985
intro 16986
+ 0 193
= 16988 193
imp 3 16989
all 16990
+ 0 0
= 16992 0
ind 3
mp 16993 16994 7284
+ 0 6
= 16996 1
s 2
s 2055
= 16999 193
refl 16998
law 17001
subst 17000 2 1 1999 17002
addS 0 1
law 17004
subst 16997 16998 193 17003 17005
intro 17006
gen 17007
mp 16991 16995 17008
mp 4 16987 17009"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → (n9 = n10))))) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n7) = n6)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8))))) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (n5 = n6))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n9 + n10) = (Nat.succ 0)) → False)) → False))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n7)) → False)) → False) → False)) → False) → (n7 = (Nat.succ 0)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → (n9 = n10))))) → (((Nat.succ n7) = n6) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (n8 = 0))))))))))))))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = (n5 + n7))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 + n1) + (Nat.succ 0)) = n2) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False))))))) → ((∀ n5 : Nat, (((n4 + n5) = n3) → False)) → False))))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n9 + n10) = (Nat.succ 0)) → False)) → False))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))) → (((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n7) → False)) → False))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7))))) → (((∀ n6 : Nat, (((n5 + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → ((n7 = n8) → False))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7)))))) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9))))) → (((∀ n8 : Nat, (((n5 + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n10)) → False)) → False) → False)) → False) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False))))))) → (((∀ n9 : Nat, (((n5 + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)) → False)) → False) → False)) → False) → ((n10 = n11) → False))))))) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n7) → False)) → False)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)) → False)) → False) → False)) → False) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8)))))) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)) → False)) → False) → False)) → False) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8)))))) → (n5 = n6)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → ((n6 = 0) → (n7 = 0)))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((n6 = 0) → False) → ((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n6) → False)) → False)))))))) → (n4 = 0))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → (n9 = n10))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → (((Nat.succ (Nat.succ 0)) * n7) = n6)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)))) → (n7 = n8))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (n5 = n6))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, ((n9 + n10) = (Nat.succ 0))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n7)))) → (n7 = (Nat.succ 0)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = n10)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → (n9 = n10))))) → (((Nat.succ n7) = n6) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (n8 = 0))))))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))))))))))))) → (n6 = (n5 + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 + n1) + (Nat.succ 0)) = n2) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → (∃ n8 : Nat, ((n7 + n8) = n6)))))))) → (∃ n5 : Nat, ((n4 + n5) = n3)))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = 0)) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, ((n9 + n10) = (Nat.succ 0))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))) → ((∃ n8 : Nat, ((n7 + n8) = n6)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n7)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)))) → (n8 = n9)))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (∃ n8 : Nat, (((Nat.succ 0) + n8) = n7)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → (n6 = n7))))) → ((∃ n6 : Nat, ((n5 + n6) = n4)) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n5)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → ((n7 = n8) → False))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)))) → (n6 = n7)))))) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n4))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)))) → (n8 = n9))))) → ((∃ n8 : Nat, ((n5 + n8) = n4)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n10)))) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n9)))) → (n8 = n9)))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)))) → (n6 = n7)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = n10)))))))) → ((∃ n9 : Nat, ((n5 + n9) = n4)) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)))) → ((n10 = n11) → False))))))) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n5)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n7))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)))) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n8)))) → (n7 = n8)))))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)))) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → (n7 = n8)))))) → (n5 = n6)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∃ n5 : Nat, ((n3 + n5) = n2)) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((n6 = 0) → (n7 = 0)))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → (((n6 = 0) → False) → (∃ n8 : Nat, (((Nat.succ n7) + n8) = n6))))))))) → (n4 = 0)))))))))))))))))))))))))) :=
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
