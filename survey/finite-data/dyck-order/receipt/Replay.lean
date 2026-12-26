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
imp 858 10
imp 820 859
imp 860 10
imp 861 10
imp 803 862
imp 863 10
imp 864 10
imp 669 865
imp 866 10
imp 867 10
imp 665 868
imp 869 10
imp 870 10
imp 620 871
imp 872 10
imp 873 10
imp 384 874
imp 875 10
imp 876 10
imp 374 877
imp 878 10
imp 879 10
imp 81 880
imp 881 10"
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
imp 1601 89
imp 1575 1602
imp 1603 89
imp 1604 89
imp 1562 1605
imp 1606 89
imp 1607 89
imp 1431 1608
imp 1609 89
imp 1610 89
imp 1428 1611
imp 1612 89
imp 1613 89
imp 1399 1614
imp 1615 89
imp 1616 89
imp 1172 1617
imp 1618 89
imp 1619 89
imp 1163 1620
imp 1621 89
hyp
mp 716 1623 1623
mp 1163 1623 1623
mp 1172 1623 1623
mp 1399 1623 1623
mp 1428 1623 1623
mp 1431 1623 1623
mp 1562 1623 1623
mp 1575 1623 1623
mp 1601 1631 1623
intro 1632
mp 1604 1630 1633
intro 1634
mp 1607 1629 1635
intro 1636
mp 1610 1628 1637
intro 1638
mp 1613 1627 1639
intro 1640
mp 1616 1626 1641
intro 1642
mp 1619 1625 1643
intro 1644
mp 1622 1624 1645
intro 1646
intro 1647
imp 1473 264
= 113 112
imp 1650 89
all 1651
imp 1652 89
imp 528 363
all 1654
imp 363 1655
= 7 127
imp 1657 89
all 1658
imp 1659 89
* 880 512
s 1661
= 7 1662
imp 1663 89
all 1664
imp 1665 89
* 1 1662
+ 1667 5
= 519 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1666 1673
imp 1674 89
imp 1675 363
all 1676
imp 1660 1677
imp 1656 1678
all 1679
= 2 112
imp 1681 89
all 1682
imp 1683 89
= 7 1174
imp 1685 89
all 1686
imp 1687 89
+ 1179 5
= 512 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1688 1694
imp 1695 89
imp 1696 264
all 1697
imp 1684 1698
ind 1656
= 1 5
= 665 1174
imp 1702 89
all 1703
imp 1704 89
+ 1179 112
= 512 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1705 1711
imp 1712 89
= 169 935
imp 1714 89
all 1715
imp 1716 89
+ 940 17
= 519 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
= 7 935
imp 1726 89
all 1727
imp 1728 89
+ 940 5
= 519 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1729 1735
imp 1736 89
imp 1737 104
imp 1725 1738
= 169 1369
imp 1740 89
all 1741
imp 1742 89
+ 1374 17
= 690 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1743 1749
imp 1750 89
imp 1382 104
imp 1751 1752
all 1753
imp 1501 104
imp 1259 1755
all 1756
all 1757
= 785 462
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 460 1763
imp 1764 89
= 785 617
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 616 1770
imp 1771 89
imp 1772 104
imp 1765 1773
all 1774
all 1775
all 1776
spec 630 364 1623
spec 1777 127 1778
spec 1758 0 1779
spec 1754 1 1780
spec 1739 17 1781
mp 1696 1782 1623
mp 1713 1783 1623
refl 1
law 1785
subst 1701 1 17 1784 1786
spec 92 17 1623
subst 363 17 1 1787 1788
intro 1789
gen 1790
intro 1791
mp 1699 1700 1792
imp 1012 89
all 1794
imp 766 89
all 1796
imp 1797 89
= 785 318
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 307 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
all 1808
spec 335 512 1623
spec 1809 364 1810
spec 1798 5 1811
= 25 364
imp 1813 89
all 1814
imp 1815 89
= 8 364
imp 1817 89
all 1818
imp 1819 89
= 128 17
imp 1821 89
all 1822
imp 1823 89
imp 108 635
imp 1824 1825
all 1826
spec 125 5 1623
spec 1827 1 1828
spec 123 127 1829
= 562 519
imp 1831 89
all 1832
imp 1833 89
* 561 690
s 1835
= 169 1836
imp 1837 89
all 1838
imp 1839 89
* 1 1836
+ 1841 17
= 757 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1840 1847
imp 1848 89
* 1504 690
s 1850
= 7 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 5
= 757 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
imp 1864 204
imp 1849 1865
imp 1834 1866
+ 563 1
= 1868 690
imp 1869 89
all 1870
imp 1871 89
* 563 757
s 1873
= 169 1874
imp 1875 89
all 1876
imp 1877 89
* 1 1874
+ 1879 17
= 785 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1878 1885
imp 1886 89
s 563
* 1888 757
s 1889
= 7 1890
imp 1891 89
all 1892
imp 1893 89
* 1 1890
+ 1895 5
= 785 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1894 1901
imp 1902 89
imp 1903 204
imp 1887 1904
imp 1872 1905
all 1906
= 665 757
imp 1908 89
all 1909
imp 1910 89
* 823 785
s 1912
= 7 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 5
= 955 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 204
imp 1489 1927
imp 1911 1928
all 1929
all 1930
spec 1931 17 1623
spec 1907 1 1932
spec 1867 5 1933
mp 972 1934 1623
mp 1012 1935 1623
mp 838 1936 1623
mp 108 1830 1937
= 7 1836
imp 1939 89
all 1940
imp 1941 89
+ 1841 5
= 757 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1942 1948
imp 1949 89
= 8 512
imp 1951 89
all 1952
imp 1953 89
imp 1950 1954
= 113 283
imp 1956 89
all 1957
imp 1958 89
= 128 561
imp 1960 89
all 1961
imp 1962 89
= 562 5
imp 1964 89
all 1965
imp 1966 89
imp 1967 635
imp 1963 1968
+ 364 1
= 1970 17
imp 1971 89
all 1972
imp 1973 89
= 1970 5
imp 1975 89
all 1976
imp 1977 89
imp 108 1978
imp 1974 1979
all 1980
spec 125 17 1623
spec 1981 168 1982
spec 1969 364 1983
spec 102 17 1623
mp 1959 1984 1985
mp 972 1986 1623
mp 1403 1623 1987
spec 1955 1 1988
mp 1012 1989 1623
mp 1820 1938 1990
mp 1816 1623 1991
intro 1992
gen 1993
mp 1795 1812 1994
intro 1995
dne 1996
intro 1997
gen 1998
intro 1999
intro 2000
gen 2001
mp 1680 1793 2002
spec 1656 17 2003
mp 1653 2004 1788
spec 1649 1 2005
mp 624 2006 1623
intro 2007
intro 2008
intro 2009
gen 2010
gen 2011
gen 2012
gen 2013
gen 2014
mp 1601 1648 2015
intro 2016
+ 168 5
= 2018 1563
+ 112 17
+ 2020 51
= 665 2021
imp 2022 89
spec 2023 5 1623
+ 283 17
= 2025 1
+ 5 17
+ 51 2027
= 1 2021
= 2021 1
+ 2027 51
+ 17 112
+ 2032 51
= 2033 1
+ 51 17
+ 5 2035
+ 17 216
+ 51 25
= 2037 2038
+ 112 8
+ 5 113
= 2040 2041
all 2042
spec 34 5 1623
spec 2043 51 2044
spec 2039 17 2045
+ 17 51
+ 5 2047
+ 112 51
+ 17 2049
= 2050 25
+ 1 112
= 113 2052
spec 15 17 1623
spec 2053 51 2054
refl 2048
law 2056
subst 2051 2047 2035 2055 2057
+ 2032 1
+ 17 113
= 2059 2060
= 159 2040
all 2062
spec 23 5 1623
spec 2063 17 2064
spec 2061 51 2065
subst 2034 2048 2036 2058 2066
subst 2034 2036 2028 2046 2067
+ 1 51
= 2021 2069
spec 2053 5 2054
refl 1563
law 2072
subst 2070 18 2027 2071 2073
subst 2030 2031 2028 2068 2074
subst 2029 1563 2028 2075 2073
+ 2035 5
+ 51 112
+ 2078 17
= 2079 1
+ 51 18
+ 51 2020
= 2082 216
refl 2081
law 2084
subst 2083 18 2027 2071 2085
+ 2078 1
+ 51 113
= 2087 2088
+ 51 5
+ 2090 1
+ 51 8
= 2091 2092
all 2093
spec 23 51 1623
spec 2094 17 2095
spec 2089 5 2096
subst 2080 2081 2028 2086 2097
= 2025 42
= 283 1
= 1 2049
= 2049 1
+ 17 0
s 2103
+ 112 0
s 2105
= 2106 193
add0 17
law 2108
refl 2104
law 2110
subst 2107 2103 17 2109 2111
addS 17 0
law 2113
subst 2102 2104 168 2112 2114
refl 2047
law 2116
subst 2101 2047 168 2115 2117
subst 2100 2047 2035 2055 2118
refl 2018
law 2120
subst 2099 168 2035 2119 2121
subst 2026 2077 2028 2098 2122
subst 2026 2028 1563 2076 2123
mp 2019 2024 2124
intro 2125
subst 1967 1563 1 1623 2126
mp 1568 1623 2127
+ 6 17
= 2129 1563
= 169 2021
imp 2131 89
spec 2132 17 1623
+ 168 112
= 2134 1
+ 2090 17
+ 2035 1
= 2137 2038
spec 2094 5 2095
spec 2138 17 2139
= 2134 2052
= 168 1
+ 5 51
= 25 42
spec 15 5 1623
spec 2144 51 2145
= 1 2047
= 2047 1
+ 5 0
s 2149
= 2104 193
add0 5
law 2152
refl 2150
law 2154
subst 2151 2149 5 2153 2155
addS 5 0
law 2157
subst 2148 2150 6 2156 2158
refl 2143
law 2160
subst 2147 2143 6 2159 2161
subst 2142 2143 2090 2146 2162
refl 2129
law 2164
subst 2141 6 2090 2163 2165
subst 2135 2136 2028 2140 2166
subst 2135 2028 1563 2076 2167
mp 2130 2133 2168
intro 2169
subst 1568 1563 1 1623 2170
mp 186 2128 2171
intro 2172
intro 2173
gen 2174
gen 2175
gen 2176
mp 1575 2017 2177
intro 2178
= 5 1970
imp 1501 2180
imp 1489 2181
all 2182
all 2183
imp 1820 2184
all 2185
= 665 1097
imp 2187 89
all 2188
imp 2189 89
+ 1102 112
= 757 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2190 2196
imp 2197 89
= 17 113
imp 1125 2199
imp 2198 2200
s 512
* 2202 757
s 2203
= 169 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 17
= 785 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
* 2202 519
s 2218
= 7 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 5
= 690 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
= 5 128
imp 2232 2233
imp 2217 2234
all 2235
= 128 127
imp 2237 89
all 2238
imp 2239 89
spec 2185 112 1623
spec 92 112 1623
mp 2240 2241 2242
spec 2236 5 2243
spec 2201 1 2244
mp 1458 2245 1623
mp 1473 2246 1623
intro 2247
= 7 364
imp 2249 89
all 2250
imp 2251 89
= 169 1913
imp 2253 89
all 2254
imp 2255 89
+ 1918 17
= 955 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
= 7 1273
imp 2265 89
all 2266
imp 2267 89
+ 1278 5
= 757 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2268 2274
imp 2275 89
imp 2276 2180
imp 2264 2277
all 2278
all 2279
imp 2252 2280
imp 2185 2281
all 2282
= 2 127
imp 2284 89
all 2285
imp 2286 89
* 51 757
s 2288
= 169 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 17
= 785 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
imp 1382 2233
imp 2302 2303
all 2304
all 2305
imp 2287 2306
ind 2185
= 17 1
= 364 1
+ 127 0
+ 364 0
= 2312 1970
= 216 1369
imp 2314 89
all 2315
imp 2316 89
+ 1374 0
= 690 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2317 2323
imp 2324 89
* 51 690
s 2326
= 169 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 17
= 757 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
= 7 2327
imp 2341 89
all 2342
imp 2343 89
+ 2332 5
= 757 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2344 2350
imp 2351 89
imp 2352 104
imp 2340 2353
= 7 2289
imp 2355 89
all 2356
imp 2357 89
+ 2294 5
= 785 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2358 2364
imp 2365 89
imp 2366 104
imp 2302 2367
all 2368
= 7 1231
imp 2370 89
all 2371
imp 2372 89
+ 1236 5
= 955 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2373 2379
imp 2380 89
imp 2381 104
imp 1489 2382
all 2383
all 2384
= 979 462
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 460 2390
imp 2391 89
= 979 617
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 616 2397
imp 2398 89
imp 2399 104
imp 2392 2400
all 2401
all 2402
all 2403
spec 630 519 1623
spec 2404 512 2405
spec 2385 0 2406
spec 2369 1 2407
spec 2354 0 2408
mp 1382 2409 1623
mp 2325 2410 1623
subst 1701 1 0 2411 1786
refl 2311
law 2413
subst 2313 0 1 2412 2414
= 1 2312
add0 127
law 2417
subst 2416 2311 127 2418 2414
subst 2310 2311 128 2415 2419
= 1868 2289
imp 2421 89
all 2422
imp 2423 89
+ 2294 364
= 785 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2424 2430
imp 2431 89
* 51 785
s 2433
= 665 2434
imp 2435 89
all 2436
imp 2437 89
* 1 2434
+ 2439 112
= 955 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2438 2445
imp 2446 89
= 7 2434
imp 2448 89
all 2449
imp 2450 89
+ 2439 5
= 955 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2451 2457
imp 2458 89
imp 2459 2309
imp 2447 2460
* 51 955
s 2462
= 169 2463
imp 2464 89
all 2465
imp 2466 89
* 1 2463
+ 2468 17
= 979 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2467 2474
imp 2475 89
= 7 2463
imp 2477 89
all 2478
imp 2479 89
+ 2468 5
= 979 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
imp 2488 104
imp 2476 2489
all 2490
* 283 979
s 2492
= 169 2493
imp 2494 89
all 2495
imp 2496 89
v n13
* 1 2493
+ 2499 17
= 2498 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2497 2505
imp 2506 89
= 7 2493
imp 2508 89
all 2509
imp 2510 89
+ 2499 5
= 2498 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2511 2517
imp 2518 89
imp 2519 104
imp 2507 2520
all 2521
all 2522
v n14
= 2524 462
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 460 2529
imp 2530 89
= 2524 617
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 616 2536
imp 2537 89
imp 2538 104
imp 2531 2539
all 2540
all 2541
all 2542
spec 630 757 1623
spec 2543 690 2544
spec 2523 0 2545
spec 2491 5 2546
spec 2461 127 2547
mp 2302 2548 1623
mp 2432 2549 1623
subst 2309 127 128 2420 2550
intro 2551
intro 2552
gen 2553
gen 2554
intro 2555
mp 2307 2308 2556
* 561 955
s 2558
= 7 2559
imp 2560 89
all 2561
imp 2562 89
* 1 2559
+ 2564 5
= 979 2565
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 2563 2570
imp 2571 89
imp 2572 89
all 2573
* 168 979
s 2575
= 7 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 5
= 2498 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
= 2524 318
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 307 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
all 2602
spec 335 785 1623
spec 2603 757 2604
spec 2592 17 2605
+ 512 5
= 17 2607
* 563 785
s 2609
= 7 2610
imp 2611 89
all 2612
imp 2613 89
* 1 2610
+ 2615 5
= 955 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2614 2621
imp 2622 89
imp 2623 89
all 2624
* 168 955
s 2626
= 7 2627
imp 2628 89
all 2629
imp 2630 89
* 1 2627
+ 2632 5
= 979 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2631 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
= 2498 318
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 307 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
all 2653
spec 335 757 1623
spec 2654 690 2655
spec 2643 112 2656
+ 519 17
= 112 2658
s 2202
* 2660 2498
s 2661
= 1503 2662
imp 2663 89
all 2664
imp 2665 89
* 1 2662
+ 2667 135
= 2524 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2666 2673
imp 2674 89
* 2660 955
s 2676
= 1521 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 18
= 979 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
imp 2690 89
imp 2675 2691
imp 2692 89
imp 2693 89
all 2694
* 563 979
s 2696
= 169 2697
imp 2698 89
all 2699
imp 2700 89
* 1 2697
+ 2702 17
= 2498 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2701 2708
imp 2709 89
= 1868 757
imp 2711 89
all 2712
imp 2713 89
+ 2202 1
= 2715 785
imp 2716 89
all 2717
imp 2718 89
* 2202 2498
s 2720
= 665 2721
imp 2722 89
all 2723
imp 2724 89
* 1 2721
+ 2726 112
= 2524 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2725 2732
imp 2733 89
* 2202 955
s 2735
= 7 2736
imp 2737 89
all 2738
imp 2739 89
* 1 2736
+ 2741 5
= 979 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2740 2747
imp 2748 89
+ 127 5
s 2750
+ 2751 1
s 519
s 2753
* 2754 2524
s 2755
= 2752 2756
imp 2757 89
all 2758
imp 2759 89
v n15
* 1 2756
+ 2762 2750
= 2761 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2760 2768
imp 2769 89
* 2754 979
s 2771
= 1521 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 18
= 2498 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
imp 2785 89
imp 2770 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2749 2791
imp 2734 2792
imp 2719 2793
+ 2753 1
= 2795 955
imp 2796 89
all 2797
imp 2798 89
* 2753 2524
s 2800
= 169 2801
imp 2802 89
all 2803
imp 2804 89
* 1 2801
+ 2806 17
= 2761 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
* 2753 979
s 2815
= 7 2816
imp 2817 89
all 2818
imp 2819 89
* 1 2816
+ 2821 5
= 2498 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2820 2827
imp 2828 89
s 690
s 2830
* 2831 2761
s 2832
= 1503 2833
imp 2834 89
all 2835
imp 2836 89
v n16
* 1 2833
+ 2839 135
= 2838 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2837 2845
imp 2846 89
* 2831 2498
s 2848
= 1521 2849
imp 2850 89
all 2851
imp 2852 89
* 1 2849
+ 2854 18
= 2524 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2853 2860
imp 2861 89
imp 2862 89
imp 2847 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2829 2868
imp 2814 2869
imp 2799 2870
all 2871
= 665 979
imp 2873 89
all 2874
imp 2875 89
* 283 2761
s 2877
= 169 2878
imp 2879 89
all 2880
imp 2881 89
* 1 2878
+ 2883 17
= 2838 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2882 2889
imp 2890 89
* 283 2498
s 2892
= 7 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 5
= 2524 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
* 1504 2838
s 2907
= 1503 2908
imp 2909 89
all 2910
imp 2911 89
v n17
* 1 2908
+ 2914 135
= 2913 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2912 2920
imp 2921 89
* 1504 2524
s 2923
= 1521 2924
imp 2925 89
all 2926
imp 2927 89
* 1 2924
+ 2929 18
= 2761 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
imp 2937 89
imp 2922 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2906 2943
imp 2891 2944
imp 2876 2945
all 2946
all 2947
spec 2948 127 1623
spec 2872 5 2949
spec 2794 1 2950
mp 2714 2951 1623
mp 2710 2952 1623
mp 2623 2953 1623
+ 690 112
= 127 2955
= 135 1
+ 690 5
+ 2958 1
+ 757 17
+ 2960 5
= 2961 1
+ 690 8
+ 757 1
+ 757 127
= 2964 2965
= 1 18
= 562 2677
imp 2968 89
all 2969
imp 2970 89
+ 2682 127
= 979 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2971 2977
imp 2978 89
s 2020
+ 2980 1
= 2981 2772
imp 2982 89
all 2983
imp 2984 89
+ 2777 2020
= 2498 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2985 2991
imp 2992 89
= 7 2772
imp 2994 89
all 2995
imp 2996 89
+ 2777 5
= 2498 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
= 18 1
imp 3005 3006
imp 2993 3007
= 169 2849
imp 3009 89
all 3010
imp 3011 89
+ 2854 17
= 2524 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3012 3018
imp 3019 89
= 7 2849
imp 3021 89
all 3022
imp 3023 89
+ 2854 5
= 2524 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3024 3030
imp 3031 89
imp 3032 104
imp 3020 3033
all 3034
* 283 2524
s 3036
= 169 3037
imp 3038 89
all 3039
imp 3040 89
* 1 3037
+ 3042 17
= 2761 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
= 7 3037
imp 3051 89
all 3052
imp 3053 89
+ 3042 5
= 2761 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
imp 3062 104
imp 3050 3063
all 3064
all 3065
= 2838 462
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 460 3071
imp 3072 89
= 2838 617
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 616 3078
imp 3079 89
imp 3080 104
imp 3073 3081
all 3082
all 3083
all 3084
spec 630 955 1623
spec 3085 785 3086
spec 3066 563 3087
spec 3035 8 3088
spec 3008 112 3089
mp 2690 3090 1623
mp 2979 3091 1623
refl 8
law 3093
subst 2967 8 112 3092 3094
refl 2955
law 3096
subst 2966 112 8 3095 3097
+ 5 690
+ 1 3099
+ 757 18
= 1 3101
= 3101 1
+ 690 13
+ 757 2027
= 3105 1
+ 1 2958
+ 5 2960
= 3108 8
+ 1 757
= 2964 3110
spec 15 690 1623
spec 3111 5 3112
refl 3107
law 3114
subst 3109 2958 3099 3113 3115
+ 757 8
+ 5 2964
= 3117 3118
+ 785 8
+ 785 1
+ 5 3121
= 3120 3122
all 3123
spec 34 690 1623
spec 3124 1 3125
spec 3119 5 3126
subst 3106 3107 3100 3116 3127
= 3101 2964
spec 2144 1 2145
refl 2963
law 3131
subst 3129 8 13 3130 3132
subst 3103 3104 3100 3128 3133
subst 3102 2963 3100 3134 3132
+ 3099 1
+ 17 757
+ 3137 5
= 3138 1
+ 1 690
+ 5 3140
spec 2043 1 2044
spec 32 690 3142
+ 690 1
+ 5 3144
+ 757 5
+ 17 3146
= 3147 25
spec 3111 1 3112
refl 3145
law 3150
subst 3148 3144 3140 3149 3151
+ 3137 1
+ 17 2964
= 3153 3154
spec 2063 690 2064
spec 3155 1 3156
subst 3139 3145 3141 3152 3157
subst 3139 3141 3100 3143 3158
= 2961 13
refl 2959
law 3161
subst 3160 2958 3099 3113 3162
subst 2962 3136 3100 3159 3163
subst 2962 3100 2963 3135 3164
subst 2962 2963 2955 3098 3165
= 13 2961
= 1 112
= 169 2736
imp 3169 89
all 3170
imp 3171 89
+ 2741 17
= 979 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3172 3178
imp 3179 89
= 562 2801
imp 3181 89
all 3182
imp 3183 89
+ 2806 127
= 2761 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3184 3190
imp 3191 89
= 112 2964
imp 2829 3193
imp 3192 3194
* 2830 2761
s 3196
= 169 3197
imp 3198 89
all 3199
imp 3200 89
* 1 3197
+ 3202 17
= 2838 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3201 3208
imp 3209 89
* 2830 2498
s 3211
= 7 3212
imp 3213 89
all 3214
imp 3215 89
* 1 3212
+ 3217 5
= 2524 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3216 3223
imp 3224 89
= 5 3121
imp 3225 3226
imp 3210 3227
all 3228
+ 512 1
= 3230 785
imp 3231 89
all 3232
imp 3233 89
= 3230 2202
imp 3235 89
all 3236
imp 3237 89
+ 519 1
= 3239 2753
imp 3240 89
all 3241
imp 3242 89
= 2795 5
imp 3244 89
all 3245
imp 3246 89
= 3239 5
imp 3248 89
all 3249
imp 3250 89
imp 3247 3251
imp 3243 3252
= 3144 17
imp 3254 89
all 3255
imp 3256 89
= 3144 5
imp 3258 89
all 3259
imp 3260 89
imp 108 3261
imp 3257 3262
all 3263
spec 125 364 1623
spec 3264 563 3265
spec 3253 757 3266
spec 102 364 1623
mp 3238 3267 3268
mp 2719 3269 1623
mp 3234 1623 3270
spec 3229 17 3271
spec 3195 5 3272
mp 2734 3273 1623
mp 3180 3274 1623
refl 17
law 3276
subst 3168 17 2958 3275 3277
subst 3167 2958 17 3278 3162
subst 2957 2959 2955 3166 3279
= 1868 2662
imp 3281 89
all 3282
imp 3283 89
+ 2667 364
= 2524 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3284 3290
imp 3291 89
= 2715 2756
imp 3293 89
all 3294
imp 3295 89
+ 2762 512
= 2761 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3296 3302
imp 3303 89
= 7 2756
imp 3305 89
all 3306
imp 3307 89
+ 2762 5
= 2761 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3308 3314
imp 3315 89
imp 3316 2310
imp 3304 3317
= 169 2833
imp 3319 89
all 3320
imp 3321 89
+ 2839 17
= 2838 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3322 3328
imp 3329 89
= 7 2833
imp 3331 89
all 3332
imp 3333 89
+ 2839 5
= 2838 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3334 3340
imp 3341 89
imp 3342 104
imp 3330 3343
all 3344
* 283 2838
s 3346
= 169 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 17
= 2913 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
= 7 3347
imp 3361 89
all 3362
imp 3363 89
+ 3352 5
= 2913 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3364 3370
imp 3371 89
imp 3372 104
imp 3360 3373
all 3374
all 3375
v n18
= 3377 462
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 460 3382
imp 3383 89
= 3377 617
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 616 3389
imp 3390 89
imp 3391 104
imp 3384 3392
all 3393
all 3394
all 3395
spec 630 2498 1623
spec 3396 979 3397
spec 3376 563 3398
spec 3345 127 3399
spec 3318 25 3400
mp 3292 3401 1623
mp 2675 3402 1623
subst 2310 25 2955 3280 3403
intro 3404
mp 2690 1623 1623
intro 3406
intro 3407
mp 2692 1623 3408
intro 3409
dne 3410
mp 2690 3405 3411
intro 3412
mp 2675 1623 1623
intro 3414
intro 3415
mp 2692 1623 3416
intro 3417
dne 3418
mp 2675 3413 3419
intro 3420
mp 2693 3421 1623
mp 2956 1623 3422
intro 3423
gen 3424
mp 2695 2954 3425
intro 3426
dne 3427
mp 2659 1623 3428
intro 3429
gen 3430
mp 2625 2657 3431
intro 3432
dne 3433
mp 2608 1623 3434
intro 3435
gen 3436
mp 2574 2606 3437
intro 3438
dne 3439
intro 3440
intro 3441
gen 3442
gen 3443
intro 3444
intro 3445
gen 3446
mp 2283 2557 3447
mp 2186 2248 3448
intro 3449
intro 3450
intro 3451
intro 3452
intro 3453
gen 3454
gen 3455
gen 3456
gen 3457
gen 3458
gen 3459
gen 3460
gen 3461
mp 1562 2179 3462
intro 3463
spec 214 1 1623
spec 213 51 3465
mp 770 3466 1623
= 0 1
imp 3468 89
imp 3469 229
imp 97 3470
spec 210 0 1623
spec 3471 1 3472
spec 97 1 1623
mp 97 3473 3474
refl 0
law 3476
subst 191 0 1 1623 3477
mp 191 1623 3478
intro 3479
mp 3469 3475 3480
mp 229 3467 3481
intro 3482
intro 3483
gen 3484
mp 1431 3464 3485
intro 3486
* 561 512
s 3488
= 7 3489
imp 3490 89
all 3491
imp 3492 89
* 1 3489
+ 3494 5
= 519 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
imp 3502 89
all 3503
imp 699 89
all 3505
imp 3506 89
= 757 318
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 307 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
all 3517
spec 335 364 1623
spec 3518 127 3519
spec 3507 17 3520
= 169 17
imp 3522 89
all 3523
imp 3524 89
spec 181 5 1623
= 665 17
imp 3527 89
all 3528
imp 3529 89
imp 108 1568
imp 3530 3531
= 562 17
imp 3533 89
all 3534
imp 3535 89
imp 108 1967
imp 3536 3537
all 3538
spec 125 6 1623
spec 3539 1 3540
spec 3532 5 3541
= 881 1097
imp 3543 89
all 3544
imp 3545 89
+ 1102 168
= 757 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 3546 3552
imp 3553 89
+ 823 1
= 3555 2204
imp 3556 89
all 3557
imp 3558 89
+ 2209 283
= 785 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3559 3565
imp 3566 89
imp 2232 2142
imp 3567 3568
* 2753 785
s 3570
= 169 3571
imp 3572 89
all 3573
imp 3574 89
* 1 3571
+ 3576 17
= 955 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3575 3582
imp 3583 89
* 2753 690
s 3585
= 7 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 5
= 757 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
imp 3599 104
imp 3584 3600
all 3601
spec 3602 6 1623
spec 3569 1 3603
* 6 757
s 3605
= 3555 3606
imp 3607 89
all 3608
imp 3609 89
* 1 3606
+ 3611 283
= 785 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3610 3617
imp 3618 89
= 881 1851
imp 3620 89
all 3621
imp 3622 89
+ 1856 168
= 757 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3623 3629
imp 3630 89
* 1504 512
s 3632
= 7 3633
imp 3634 89
all 3635
imp 3636 89
* 1 3633
+ 3638 5
= 519 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3637 3644
imp 3645 89
imp 3646 89
imp 3631 3647
* 561 785
s 3649
= 867 3650
imp 3651 89
all 3652
imp 3653 89
* 1 3650
+ 3655 51
= 955 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3654 3661
imp 3662 89
= 562 364
imp 3664 89
all 3665
imp 3666 89
= 1868 512
imp 3668 89
all 3669
imp 3670 89
* 563 955
s 3672
= 867 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 51
= 979 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
= 665 1874
imp 3687 89
all 3688
imp 3689 89
+ 1879 112
= 785 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3690 3696
imp 3697 89
* 563 519
s 3699
= 7 3700
imp 3701 89
all 3702
imp 3703 89
* 1 3700
+ 3705 5
= 690 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3704 3711
imp 3712 89
= 3555 1890
imp 3714 89
all 3715
imp 3716 89
+ 1895 283
= 785 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3717 3723
imp 3724 89
* 1888 519
s 3726
= 7 3727
imp 3728 89
all 3729
imp 3730 89
* 1 3727
+ 3732 5
= 690 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3731 3738
imp 3739 89
imp 3740 89
imp 3725 3741
imp 3742 89
imp 3713 3743
imp 3698 3744
imp 3686 3745
imp 3671 3746
= 2715 519
imp 3748 89
all 3749
imp 3750 89
* 2202 979
s 3752
= 867 3753
imp 3754 89
all 3755
imp 3756 89
* 1 3753
+ 3758 51
= 2498 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3757 3764
imp 3765 89
* 2202 785
s 3767
= 169 3768
imp 3769 89
all 3770
imp 3771 89
* 1 3768
+ 3773 17
= 955 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3772 3779
imp 3780 89
* 2202 690
s 3782
= 7 3783
imp 3784 89
all 3785
imp 3786 89
* 1 3783
+ 3788 5
= 757 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3787 3794
imp 3795 89
* 2660 785
s 3797
= 881 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 168
= 955 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
* 2660 690
s 3812
= 7 3813
imp 3814 89
all 3815
imp 3816 89
* 1 3813
+ 3818 5
= 757 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3817 3824
imp 3825 89
imp 3826 89
imp 3811 3827
imp 3828 89
imp 3796 3829
imp 3781 3830
imp 3766 3831
imp 3751 3832
all 3833
= 665 690
imp 3835 89
all 3836
imp 3837 89
= 867 2893
imp 3839 89
all 3840
imp 3841 89
+ 2898 51
= 2524 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
= 169 974
imp 3851 89
all 3852
imp 3853 89
+ 980 17
= 979 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
= 7 780
imp 3863 89
all 3864
imp 3865 89
+ 786 5
= 785 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3866 3872
imp 3873 89
* 823 955
s 3875
= 881 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 168
= 979 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
= 7 1014
imp 3890 89
all 3891
imp 3892 89
+ 1019 5
= 785 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3893 3899
imp 3900 89
imp 3901 89
imp 3889 3902
imp 3903 89
imp 3874 3904
imp 3862 3905
imp 3850 3906
imp 3838 3907
all 3908
all 3909
spec 3910 112 1623
spec 3834 5 3911
spec 3747 1 3912
= 1868 5
imp 3914 89
all 3915
imp 3916 89
spec 92 283 1623
subst 3917 283 127 1623 3918
mp 3667 3913 3919
= 7 3673
imp 3921 89
all 3922
imp 3923 89
+ 3678 5
= 979 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3924 3930
imp 3931 89
= 113 51
imp 3933 89
all 3934
imp 3935 89
= 112 1
imp 363 3937
imp 635 3938
spec 214 17 1623
spec 3939 51 3940
= 665 3650
imp 3942 89
all 3943
imp 3944 89
+ 3655 112
= 955 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3945 3951
imp 3952 89
imp 3932 770
imp 3671 3954
= 169 519
imp 3956 89
all 3957
imp 3958 89
imp 2589 770
imp 3959 3960
all 3961
spec 3962 112 1623
spec 3955 17 3963
mp 3667 3964 3919
mp 3953 3965 1623
mp 3936 3941 3966
= 0 17
imp 3968 89
spec 3471 17 3472
spec 97 17 1623
mp 1684 3970 3971
= 17 0
subst 191 0 17 1623 3477
mp 3973 1623 3974
intro 3975
mp 3969 3972 3976
mp 493 3967 3977
subst 3932 17 51 3978 1623
mp 3663 3920 3979
mp 1849 3980 1623
mp 3502 3981 1623
mp 3631 1623 1623
intro 3983
intro 3984
mp 3648 3982 3985
intro 3986
dne 3987
subst 3619 283 127 1623 3988
mp 3554 3604 3989
* 6 519
s 3991
= 169 3992
imp 3993 89
all 3994
imp 3995 89
* 1 3992
+ 3997 17
= 690 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3996 4003
imp 4004 89
mp 3646 1623 1623
intro 4006
intro 4007
mp 3648 3982 4008
intro 4009
dne 4010
subst 4005 283 127 1623 4011
mp 1125 3990 4012
spec 92 6 1623
subst 1568 6 1 4013 4014
mp 186 3542 4015
= 128 364
imp 4017 89
all 4018
imp 4019 89
= 1970 512
imp 4021 89
all 4022
imp 4023 89
imp 3713 264
imp 3698 4025
imp 4024 4026
= 3230 519
imp 4028 89
all 4029
imp 4030 89
imp 3796 204
imp 3781 4032
imp 4031 4033
all 4034
= 113 690
imp 4036 89
all 4037
imp 4038 89
imp 3874 204
imp 3862 4040
imp 4039 4041
all 4042
all 4043
spec 4044 112 1623
spec 4035 5 4045
spec 4027 1 4046
= 1970 563
imp 4048 89
all 4049
imp 4050 89
imp 3917 1978
imp 4051 4052
= 3230 17
imp 4054 89
all 4055
imp 4056 89
= 3230 5
imp 4058 89
all 4059
imp 4060 89
imp 108 4061
imp 4057 4062
all 4063
spec 125 112 1623
spec 4064 283 4065
spec 4053 127 4066
spec 102 112 1623
mp 1963 4067 4068
mp 3667 4069 3919
mp 4020 4047 4070
mp 1849 4071 1623
mp 3502 4072 1623
mp 204 4016 4073
mp 3525 3526 4074
mp 89 1623 4075
intro 4076
gen 4077
mp 3504 3521 4078
intro 4079
dne 4080
mp 89 1623 4081
intro 4082
gen 4083
mp 1795 1812 4084
intro 4085
dne 4086
intro 4087
dne 4088
mp 191 1623 4089
intro 4090
mp 191 1623 1623
intro 4092
mp 192 4091 4093
intro 4094
dne 4095
intro 4096
intro 4097
intro 4098
intro 4099
intro 4100
intro 4101
intro 4102
intro 4103
intro 4104
gen 4105
gen 4106
gen 4107
gen 4108
gen 4109
gen 4110
gen 4111
gen 4112
gen 4113
mp 1428 3487 4114
intro 4115
imp 2352 770
imp 493 4117
spec 1224 0 1623
spec 4118 1 4119
mp 225 4120 1623
mp 1382 4121 1623
mp 770 3466 4122
mp 229 4123 3481
mp 1383 1623 4124
intro 4125
= 216 0
imp 4127 89
all 4128
imp 4129 89
spec 181 0 1623
= 216 51
imp 4132 89
all 4133
imp 4134 89
imp 229 229
imp 4135 4136
imp 108 229
imp 225 4138
all 4139
spec 125 51 1623
spec 4140 51 4141
spec 4137 0 4142
spec 220 0 1623
mp 4135 4143 4144
* 866 112
s 4146
= 867 4147
imp 4148 89
all 4149
imp 4150 89
* 1 4147
+ 4152 51
= 127 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4151 4158
imp 4159 89
* 866 364
s 4161
= 216 4162
imp 4163 89
all 4164
imp 4165 89
* 1 4162
+ 4167 0
= 512 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4166 4173
imp 4174 89
* 866 512
s 4176
= 216 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 0
= 519 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
* 866 127
s 4191
= 7 4192
imp 4193 89
all 4194
imp 4195 89
* 1 4192
+ 4197 5
= 364 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
= 8 0
imp 4206 89
all 4207
imp 4208 89
imp 4205 4209
imp 4190 4210
imp 493 4211
* 866 519
s 4213
= 169 4214
imp 4215 89
all 4216
imp 4217 89
* 1 4214
+ 4219 17
= 690 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4218 4225
imp 4226 89
= 7 4162
imp 4228 89
all 4229
imp 4230 89
+ 4167 5
= 512 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4231 4237
imp 4238 89
imp 4239 204
imp 4227 4240
imp 359 4241
all 4242
spec 1366 51 1623
spec 4243 0 4244
spec 4212 51 4245
mp 225 4246 1623
imp 4160 89
imp 4175 4248
= 216 2327
imp 4250 89
all 4251
imp 4252 89
+ 2332 0
= 757 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4253 4259
imp 4260 89
= 7 718
imp 4262 89
all 4263
imp 4264 89
+ 723 5
= 364 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
= 840 4192
imp 4274 89
all 4275
imp 4276 89
+ 4197 6
= 364 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4277 4283
imp 4284 89
imp 4285 89
imp 4190 4286
imp 4287 89
imp 4273 4288
imp 948 4289
imp 4261 4290
imp 493 4291
= 216 2289
imp 4293 89
all 4294
imp 4295 89
+ 2294 0
= 785 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4296 4302
imp 4303 89
= 840 4162
imp 4305 89
all 4306
imp 4307 89
+ 4167 6
= 512 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4308 4314
imp 4315 89
imp 4316 89
imp 4227 4317
imp 4318 89
imp 1696 4319
imp 1751 4320
imp 4304 4321
imp 359 4322
all 4323
spec 1310 0 1623
spec 4324 0 4325
spec 4292 0 4326
mp 225 4327 1623
subst 2352 1 0 1623 1623
mp 2325 4328 4329
mp 1187 4330 1623
mp 1202 4331 1623
mp 4175 1623 1623
intro 4333
intro 4334
mp 4249 4332 4335
intro 4336
dne 4337
mp 4175 4247 4338
mp 4160 1623 1623
intro 4340
intro 4341
mp 4249 4332 4342
intro 4343
dne 4344
mp 4160 4339 4345
mp 4130 4145 4346
mp 4130 4131 4347
intro 4348
dne 4349
mp 1383 1623 4350
intro 4351
mp 192 4126 4352
intro 4353
dne 4354
intro 4355
intro 4356
intro 4357
intro 4358
intro 4359
intro 4360
intro 4361
intro 4362
gen 4363
gen 4364
gen 4365
gen 4366
gen 4367
gen 4368
gen 4369
gen 4370
mp 1399 4116 4371
intro 4372
= 665 1445
imp 4374 89
all 4375
imp 4376 89
+ 1450 112
= 690 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4377 4383
imp 4384 89
imp 1473 2309
imp 4385 4386
spec 1128 5 1623
spec 4387 1 4388
mp 1144 4389 1623
mp 624 4390 1623
intro 4391
intro 4392
intro 4393
gen 4394
gen 4395
gen 4396
gen 4397
gen 4398
gen 4399
gen 4400
mp 1172 4373 4401
intro 4402
* 866 17
= 4404 1
+ 5 5
+ 17 17
= 4407 1
imp 1473 372
imp 4385 4409
imp 1125 360
imp 1110 4411
all 4412
imp 1012 201
imp 1000 4414
all 4415
all 4416
imp 363 4417
imp 2640 770
imp 750 4419
all 4420
all 4421
= 216 2493
imp 4423 89
all 4424
imp 4425 89
+ 2499 0
= 2498 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
= 840 1273
imp 4435 89
all 4436
imp 4437 89
+ 1278 6
= 757 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4438 4444
imp 4445 89
imp 4446 89
imp 2264 4447
imp 4448 89
imp 1501 4449
imp 1489 4450
imp 4434 4451
imp 778 4452
all 4453
all 4454
all 4455
= 867 2493
imp 4457 89
all 4458
imp 4459 89
+ 2499 51
= 2498 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4460 4466
imp 4467 89
= 881 1913
imp 4469 89
all 4470
imp 4471 89
+ 1918 168
= 955 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4472 4478
imp 4479 89
imp 2276 89
imp 4480 4481
imp 4482 89
imp 1501 4483
imp 1489 4484
imp 4468 4485
imp 778 4486
all 4487
all 4488
all 4489
imp 1501 201
imp 1489 4491
all 4492
all 4493
imp 204 4494
all 4495
imp 4490 4496
imp 4456 4497
imp 4422 4498
imp 1187 4499
imp 2325 4500
= 519 739
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 737 4506
imp 4507 89
imp 750 3960
all 4509
all 4510
= 216 2893
imp 4512 89
all 4513
imp 4514 89
+ 2898 0
= 2524 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4515 4521
imp 4522 89
= 785 815
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 813 4528
imp 4529 89
= 169 3876
imp 4531 89
all 4532
imp 4533 89
+ 3881 17
= 979 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4534 4540
imp 4541 89
= 785 848
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 846 4547
imp 4548 89
imp 4549 89
imp 4542 4550
imp 4551 89
imp 4530 4552
imp 3862 4553
imp 4523 4554
imp 778 4555
all 4556
all 4557
all 4558
= 785 898
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 897 4564
imp 4565 89
imp 4566 89
imp 3889 4567
imp 4568 89
imp 4530 4569
imp 3862 4570
imp 3850 4571
imp 778 4572
all 4573
all 4574
all 4575
imp 4530 201
imp 3862 4577
all 4578
all 4579
imp 204 4580
all 4581
imp 4576 4582
imp 4559 4583
imp 4511 4584
imp 4508 4585
imp 4261 4586
all 4587
* 168 2498
s 4589
= 7 4590
imp 4591 89
all 4592
imp 4593 89
* 1 4590
+ 4595 5
= 2524 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4594 4601
imp 4602 89
imp 4603 770
imp 750 4604
all 4605
all 4606
= 216 3037
imp 4608 89
all 4609
imp 4610 89
+ 3042 0
= 2761 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4611 4617
imp 4618 89
* 823 979
s 4620
= 169 4621
imp 4622 89
all 4623
imp 4624 89
* 1 4621
+ 4626 17
= 2498 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4625 4632
imp 4633 89
imp 4634 856
imp 4635 89
imp 822 4636
imp 2507 4637
imp 4619 4638
imp 778 4639
all 4640
all 4641
all 4642
= 867 3037
imp 4644 89
all 4645
imp 4646 89
+ 3042 51
= 2761 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4647 4653
imp 4654 89
= 881 4621
imp 4656 89
all 4657
imp 4658 89
+ 4626 168
= 2498 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4659 4665
imp 4666 89
imp 4667 906
imp 4668 89
imp 822 4669
imp 2507 4670
imp 4655 4671
imp 778 4672
all 4673
all 4674
all 4675
imp 2507 916
all 4677
all 4678
imp 204 4679
all 4680
imp 4676 4681
imp 4643 4682
imp 4607 4683
imp 746 4684
imp 4304 4685
all 4686
all 4687
= 955 724
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 722 4693
imp 4694 89
* 168 2524
s 4696
= 7 4697
imp 4698 89
all 4699
imp 4700 89
* 1 4697
+ 4702 5
= 2761 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4701 4708
imp 4709 89
imp 4710 770
imp 750 4711
all 4712
all 4713
= 216 2878
imp 4715 89
all 4716
imp 4717 89
+ 2883 0
= 2838 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 4718 4724
imp 4725 89
= 2524 802
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 800 4731
imp 4732 89
= 2524 831
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 829 4738
imp 4739 89
imp 4740 856
imp 4741 89
imp 822 4742
imp 4733 4743
imp 4726 4744
imp 778 4745
all 4746
all 4747
all 4748
= 867 2878
imp 4750 89
all 4751
imp 4752 89
+ 2883 51
= 2838 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4753 4759
imp 4760 89
= 2524 886
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 885 4766
imp 4767 89
imp 4768 906
imp 4769 89
imp 822 4770
imp 4733 4771
imp 4761 4772
imp 778 4773
all 4774
all 4775
all 4776
imp 4733 916
all 4778
all 4779
imp 204 4780
all 4781
imp 4777 4782
imp 4749 4783
imp 4714 4784
imp 746 4785
imp 4695 4786
all 4787
all 4788
all 4789
* 168 2761
s 4791
= 7 4792
imp 4793 89
all 4794
imp 4795 89
* 1 4792
+ 4797 5
= 2838 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4796 4803
imp 4804 89
imp 4805 770
imp 750 4806
all 4807
all 4808
= 216 3347
imp 4810 89
all 4811
imp 4812 89
+ 3352 0
= 2913 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4813 4819
imp 4820 89
imp 4821 860
imp 778 4822
all 4823
all 4824
all 4825
= 867 3347
imp 4827 89
all 4828
imp 4829 89
+ 3352 51
= 2913 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 4830 4836
imp 4837 89
imp 4838 910
imp 778 4839
all 4840
all 4841
all 4842
imp 4843 921
imp 4826 4844
imp 4809 4845
imp 746 4846
imp 731 4847
all 4848
all 4849
all 4850
all 4851
= 2913 759
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 756 4857
imp 4858 89
imp 4859 770
imp 750 4860
all 4861
all 4862
= 3377 787
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 784 4868
imp 4869 89
imp 4870 860
imp 778 4871
all 4872
all 4873
all 4874
= 3377 872
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 871 4880
imp 4881 89
imp 4882 910
imp 778 4883
all 4884
all 4885
all 4886
imp 4887 921
imp 4875 4888
imp 4863 4889
imp 746 4890
imp 731 4891
all 4892
all 4893
all 4894
all 4895
all 4896
spec 932 690 1623
spec 4897 519 4898
spec 4852 512 4899
spec 4790 364 4900
spec 4688 127 4901
spec 4588 112 4902
spec 4501 17 4903
mp 948 4904 1623
mp 731 4905 1623
mp 968 4906 1623
mp 1049 4907 1623
mp 1095 4908 1623
spec 4418 17 4909
mp 1653 4910 1788
spec 4413 5 4911
spec 4410 1 4912
mp 1144 4913 1623
mp 624 4914 1623
+ 1 1
= 4916 13
= 1 17
refl 5
law 4919
subst 4918 5 1 4391 4920
refl 4916
law 4922
subst 4917 1 5 4921 4923
subst 4408 8 17 4915 4924
+ 51 51
* 4926 5
* 4926 17
= 4928 1
* 51 5
+ 4930 4930
+ 732 732
= 4932 1
+ 5 4930
+ 17 732
= 4935 25
spec 56 5 1623
refl 4934
law 4938
subst 4936 4930 5 4937 4939
+ 1 732
= 4932 4941
refl 4931
law 4943
subst 4942 4930 5 4937 4944
subst 4933 4934 4406 4940 4945
* 4926 1
+ 55 55
= 4947 4948
* 2090 1
+ 55 59
= 4950 4951
all 4952
spec 80 51 1623
spec 4953 51 4954
spec 4949 5 4955
subst 4929 4931 4406 4946 4956
* 1 17
= 4404 4958
= 1 4926
= 4926 1
+ 51 0
s 4962
= 4963 193
add0 51
law 4965
refl 4963
law 4967
subst 4964 4962 51 4966 4968
addS 51 0
law 4970
subst 4961 4963 866 4969 4971
refl 4926
law 4973
subst 4960 4926 866 4972 4974
refl 1145
law 4976
subst 4959 866 4926 4975 4977
subst 4405 4927 4406 4957 4978
subst 4405 4406 17 4925 4979
intro 4980
intro 4981
intro 4982
intro 4983
intro 4984
intro 4985
intro 4986
intro 4987
gen 4988
gen 4989
gen 4990
gen 4991
gen 4992
gen 4993
gen 4994
gen 4995
gen 4996
mp 1163 4403 4997
intro 4998
= 8 168
imp 905 5000
imp 838 5001
all 5002
all 5003
imp 379 5004
imp 920 5005
all 5006
imp 4273 4206
imp 1725 5008
all 5009
all 5010
imp 97 5011
ind 920
= 13 0
imp 1382 2309
imp 1443 5015
all 2354
imp 3874 104
imp 1000 5018
all 5019
all 5020
= 955 462
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 460 5026
imp 5027 89
= 955 617
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 616 5033
imp 5034 89
imp 5035 104
imp 5028 5036
all 5037
all 5038
all 5039
spec 630 512 1623
spec 5040 364 5041
spec 5021 0 5042
spec 5017 5 5043
spec 5016 0 5044
mp 1725 5045 1623
mp 948 5046 1623
subst 4918 5 0 5047 4920
= 2 0
= 169 1174
imp 5050 89
all 5051
imp 5052 89
+ 1179 17
= 512 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5053 5059
imp 5060 89
imp 1696 104
imp 5061 5062
all 1739
imp 1012 104
imp 809 5065
all 5066
all 5067
= 757 462
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 460 5073
imp 5074 89
= 757 617
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 616 5080
imp 5081 89
imp 5082 104
imp 5075 5083
all 5084
all 5085
all 5086
spec 630 127 1623
spec 5087 112 5088
spec 5068 0 5089
spec 5064 1 5090
spec 5063 0 5091
mp 4273 5092 1623
mp 731 5093 1623
subst 1701 1 0 5094 1786
add0 0
law 5096
subst 5049 0 1 5095 5097
subst 5014 0 5 5048 5098
intro 5099
intro 5100
gen 5101
gen 5102
intro 5103
mp 5012 5013 5104
= 7 3650
imp 5106 89
all 5107
imp 5108 89
+ 3655 5
= 955 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5109 5115
imp 5116 89
imp 5117 89
all 5118
spec 2643 17 2656
= 18 283
= 7 1874
imp 5122 89
all 5123
imp 5124 89
+ 1879 5
= 785 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5125 5131
imp 5132 89
imp 5133 89
all 5134
imp 964 89
all 5136
imp 5137 89
= 979 318
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 307 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
all 5148
spec 335 690 1623
spec 5149 519 5150
spec 5138 112 5151
= 2020 561
imp 3796 89
all 5154
imp 1221 89
all 5156
imp 5157 89
= 955 318
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 307 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
all 5168
spec 335 519 1623
spec 5169 512 5170
spec 5158 127 5171
+ 127 112
= 5173 563
imp 3973 89
+ 1 127
= 5176 2202
= 1 364
= 1868 3798
imp 5179 89
all 5180
imp 5181 89
+ 3803 364
= 955 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5182 5188
imp 5189 89
* 2754 955
s 5191
= 2715 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 512
= 979 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
= 7 5192
imp 5206 89
all 5207
imp 5208 89
+ 5197 5
= 979 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
imp 5217 2310
imp 5205 5218
* 2831 979
s 5220
= 169 5221
imp 5222 89
all 5223
imp 5224 89
* 1 5221
+ 5226 17
= 2498 5227
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
imp 5225 5232
imp 5233 89
= 7 5221
imp 5235 89
all 5236
imp 5237 89
+ 5226 5
= 2498 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5238 5244
imp 5245 89
imp 5246 104
imp 5234 5247
all 5248
= 169 2893
imp 5250 89
all 5251
imp 5252 89
+ 2898 17
= 2524 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5253 5259
imp 5260 89
imp 2906 104
imp 5261 5262
all 5263
all 5264
= 2761 462
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 460 5270
imp 5271 89
= 2761 617
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 616 5277
imp 5278 89
imp 5279 104
imp 5272 5280
all 5281
all 5282
all 5283
spec 630 785 1623
spec 5284 757 5285
spec 5265 563 5286
spec 5249 127 5287
spec 5219 6 5288
mp 5190 5289 1623
= 2795 690
imp 5291 89
all 5292
imp 5293 89
* 2753 2498
s 5295
= 867 5296
imp 5297 89
all 5298
imp 5299 89
* 1 5296
+ 5301 51
= 2524 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5300 5307
imp 5308 89
* 2753 955
s 5310
= 665 5311
imp 5312 89
all 5313
imp 5314 89
* 1 5311
+ 5316 112
= 979 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5315 5322
imp 5323 89
* 2753 757
s 5325
= 7 5326
imp 5327 89
all 5328
imp 5329 89
* 1 5326
+ 5331 5
= 785 5332
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 5330 5337
imp 5338 89
= 3555 5192
imp 5340 89
all 5341
imp 5342 89
+ 5197 283
= 979 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 5343 5349
imp 5350 89
* 2754 757
s 5352
= 7 5353
imp 5354 89
all 5355
imp 5356 89
* 1 5353
+ 5358 5
= 785 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5357 5364
imp 5365 89
imp 5366 89
imp 5351 5367
imp 5368 89
imp 5339 5369
imp 5324 5370
imp 5309 5371
imp 5294 5372
+ 2830 1
= 5374 757
imp 5375 89
all 5376
imp 5377 89
* 2830 2524
s 5379
= 867 5380
imp 5381 89
all 5382
imp 5383 89
* 1 5380
+ 5385 51
= 2761 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5384 5391
imp 5392 89
* 2830 979
s 5394
= 169 5395
imp 5396 89
all 5397
imp 5398 89
* 1 5395
+ 5400 17
= 2498 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5399 5406
imp 5407 89
* 2830 785
s 5409
= 7 5410
imp 5411 89
all 5412
imp 5413 89
* 1 5410
+ 5415 5
= 955 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5414 5421
imp 5422 89
= 881 5221
imp 5424 89
all 5425
imp 5426 89
+ 5226 168
= 2498 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5427 5433
imp 5434 89
* 2831 785
s 5436
= 7 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 5
= 955 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
imp 5450 89
imp 5435 5451
imp 5452 89
imp 5423 5453
imp 5408 5454
imp 5393 5455
imp 5378 5456
all 5457
= 665 785
imp 5459 89
all 5460
imp 5461 89
= 7 974
imp 5463 89
all 5464
imp 5465 89
+ 980 5
= 979 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5466 5472
imp 5473 89
* 823 2498
s 5475
= 881 5476
imp 5477 89
all 5478
imp 5479 89
* 1 5476
+ 5481 168
= 2524 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5480 5487
imp 5488 89
= 7 3876
imp 5490 89
all 5491
imp 5492 89
+ 3881 5
= 979 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
imp 5501 89
imp 5489 5502
imp 5503 89
imp 5474 5504
imp 5261 5505
imp 4761 5506
imp 5462 5507
all 5508
all 5509
spec 5510 364 1623
spec 5458 5 5511
spec 5373 1 5512
mp 3751 5513 1623
= 7 5296
imp 5515 89
all 5516
imp 5517 89
+ 5301 5
= 2524 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
= 665 3753
imp 5527 89
all 5528
imp 5529 89
+ 3758 112
= 2498 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5530 5536
imp 5537 89
imp 5526 770
imp 5294 5539
= 169 757
imp 5541 89
all 5542
imp 5543 89
imp 5544 4711
all 5545
spec 5546 364 1623
spec 5540 17 5547
mp 3751 5548 1623
mp 5538 5549 1623
mp 3936 3941 5550
mp 493 5551 3977
subst 5526 17 51 5552 1623
mp 3766 5514 5553
mp 3781 5554 1623
mp 3796 5555 1623
mp 3811 1623 1623
intro 5557
intro 5558
mp 3828 5556 5559
intro 5560
dne 5561
mp 3811 5290 5562
refl 127
law 5564
subst 5178 127 6 5563 5565
= 169 2202
= 1 127
= 562 3813
imp 5569 89
all 5570
imp 5571 89
+ 3818 127
= 757 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5572 5578
imp 5579 89
= 1868 5353
imp 5581 89
all 5582
imp 5583 89
+ 5358 364
= 785 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5584 5590
imp 5591 89
= 127 1
imp 5366 5593
imp 5592 5594
= 169 5437
imp 5596 89
all 5597
imp 5598 89
+ 5442 17
= 955 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 5450 104
imp 5607 5608
all 5609
imp 5474 104
imp 3862 5611
all 5612
all 5613
= 2498 462
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 460 5619
imp 5620 89
= 2498 617
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 616 5626
imp 5627 89
imp 5628 104
imp 5621 5629
all 5630
all 5631
all 5632
spec 630 690 1623
spec 5633 519 5634
spec 5614 563 5635
spec 5610 112 5636
spec 5595 1 5637
mp 5580 5638 1623
mp 3826 1623 1623
intro 5640
intro 5641
mp 3828 5556 5642
intro 5643
dne 5644
mp 3826 5639 5645
refl 112
law 5647
subst 5568 112 1 5646 5648
= 2018 1
= 193 2202
= 25 512
imp 5339 5652
imp 5324 5653
= 8 519
imp 5423 5655
imp 5408 5656
all 5657
spec 3253 512 3266
mp 3238 5659 3268
mp 3751 5660 1623
mp 4031 1623 5661
spec 5658 5 5662
spec 5654 1 5663
mp 3781 5664 1623
mp 3796 5665 1623
subst 2967 8 364 5666 3094
refl 563
law 5668
subst 5651 364 8 5667 5669
+ 51 13
= 1 1520
= 1520 1
+ 13 51
= 2031 1
+ 1 2090
+ 5 216
= 5677 2092
spec 34 1 1623
spec 33 51 5679
spec 5678 5 5680
+ 1 2143
= 2048 8
refl 5682
law 5684
subst 5683 2143 2090 2146 5685
+ 2027 1
= 5687 31
spec 23 1 1623
spec 22 5 5689
spec 5688 51 5690
subst 5675 5682 5676 5686 5691
subst 5675 5676 5671 5681 5692
s 13
= 1 2031
+ 13 0
s 5696
+ 2027 0
s 5698
= 5699 193
add0 13
law 5701
refl 5697
law 5703
subst 5700 5696 13 5702 5704
addS 13 0
law 5706
subst 5675 5697 5694 5705 5707
refl 5674
law 5709
subst 5695 5674 5694 5708 5710
= 1520 193
refl 9
law 5713
subst 5712 8 13 3130 5714
subst 5673 5694 5674 5711 5715
subst 5673 5674 5671 5693 5716
subst 5672 9 5671 5717 5714
= 2077 1
= 2081 216
refl 2092
law 5721
subst 5720 8 13 3130 5722
spec 2138 1 2139
subst 5719 2092 5671 5723 5724
= 2018 13
refl 7
law 5727
subst 5726 6 2090 2163 5728
subst 5650 2091 5671 5725 5729
subst 5650 5671 9 5718 5730
subst 5650 9 563 5670 5731
subst 5567 1 112 5649 5732
subst 5177 6 127 5566 5733
mp 5174 1623 5734
intro 5735
= 169 3798
imp 5737 89
all 5738
imp 5739 89
+ 3803 17
= 955 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5740 5746
imp 5747 89
spec 5219 5 5288
mp 5190 5749 1623
= 840 3813
imp 5751 89
all 5752
imp 5753 89
+ 3818 6
= 757 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
imp 5762 89
imp 5748 5763
= 216 3753
imp 5765 89
all 5766
imp 5767 89
+ 3758 0
= 2498 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5768 5774
imp 5775 89
= 216 5296
imp 5777 89
all 5778
imp 5779 89
+ 5301 0
= 2524 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5780 5786
imp 5787 89
= 665 5192
imp 5789 89
all 5790
imp 5791 89
+ 5197 112
= 979 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5792 5798
imp 5799 89
= 840 5353
imp 5801 89
all 5802
imp 5803 89
+ 5358 6
= 785 5805
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5804 5810
imp 5811 89
imp 5812 89
imp 5800 5813
imp 5814 89
imp 5339 5815
imp 5324 5816
imp 5788 5817
imp 5294 5818
= 216 5380
imp 5820 89
all 5821
imp 5822 89
+ 5385 0
= 2761 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5823 5829
imp 5830 89
= 840 5437
imp 5832 89
all 5833
imp 5834 89
+ 5442 6
= 955 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5842 89
imp 5843 89
imp 5234 5844
imp 5845 89
imp 5423 5846
imp 5408 5847
imp 5831 5848
imp 5378 5849
all 5850
= 169 5476
imp 5852 89
all 5853
imp 5854 89
+ 5481 17
= 2524 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5855 5861
imp 5862 89
= 840 3876
imp 5864 89
all 5865
imp 5866 89
+ 3881 6
= 979 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
imp 5875 89
imp 5863 5876
imp 5877 89
imp 5474 5878
imp 5261 5879
imp 4726 5880
imp 5462 5881
all 5882
all 5883
spec 5884 364 1623
spec 5851 5 5885
spec 5819 1 5886
mp 3751 5887 1623
subst 5526 17 0 1623 1623
mp 5776 5888 5889
mp 3781 5890 1623
mp 3796 5891 1623
mp 5748 1623 1623
intro 5893
intro 5894
mp 5764 5892 5895
intro 5896
dne 5897
mp 5748 5750 5898
subst 5178 127 5 5899 5565
= 25 2202
spec 5595 193 5637
mp 5580 5902 1623
mp 5762 1623 1623
intro 5904
intro 5905
mp 5764 5892 5906
intro 5907
dne 5908
mp 5762 5903 5909
subst 5568 112 193 5910 5648
+ 17 6
= 5912 1
+ 17 2090
= 5914 1
spec 2039 1 2045
subst 5915 2092 5671 5723 5916
= 5912 25
= 6 1
spec 15 1 1623
spec 14 51 5920
= 1 2143
= 2143 1
+ 1 0
s 5924
= 2150 193
add0 1
law 5927
refl 5925
law 5929
subst 5926 5924 1 5928 5930
addS 1 0
law 5932
subst 5923 5925 193 5931 5933
refl 2069
law 5935
subst 5922 2069 193 5934 5936
subst 5919 2069 216 5921 5937
+ 5 193
refl 5939
law 5940
subst 5918 193 216 5938 5941
subst 5913 5677 5671 5917 5942
subst 5913 5671 9 5718 5943
subst 5913 9 563 5670 5944
subst 5901 193 112 5911 5945
subst 5177 5 127 5900 5946
mp 5174 1623 5947
intro 5948
mp 5175 5736 5949
intro 5950
dne 5951
mp 5174 1623 5952
intro 5953
gen 5954
mp 5155 5172 5955
intro 5956
dne 5957
mp 5153 1623 5958
intro 5959
gen 5960
mp 5135 5152 5961
intro 5962
dne 5963
mp 5121 1623 5964
intro 5965
gen 5966
mp 5119 5120 5967
intro 5968
dne 5969
intro 5970
intro 5971
gen 5972
gen 5973
intro 5974
intro 5975
gen 5976
mp 5007 5105 5977
intro 5978
intro 5979
intro 5980
intro 5981
intro 5982
gen 5983
gen 5984
gen 5985
gen 5986
gen 5987
gen 5988
gen 5989
mp 933 4999 5990
intro 5991
imp 363 268
imp 229 5993
all 5994
+ 364 17
+ 5996 1
= 5997 5
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5995 6002
imp 6003 89
imp 6004 89
imp 229 6005
imp 6006 89
imp 6007 89
all 6008
+ 512 112
+ 6010 1
= 6011 5
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 271 6016
imp 6017 89
imp 6018 89
imp 229 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
spec 281 113 1623
spec 6024 5 6025
* 563 5
s 6027
= 562 6028
imp 6029 89
all 6030
imp 6031 89
* 1 6028
+ 6033 127
= 17 6034
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
imp 6032 6039
imp 6040 89
imp 766 325
imp 3959 6042
all 6043
all 6044
imp 6045 89
imp 6041 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 699 650
imp 683 6055
all 6056
all 6057
imp 6058 89
all 6059
imp 1820 268
imp 229 6061
all 6062
imp 766 650
imp 3959 6064
all 6065
all 6066
imp 6067 89
all 6068
imp 6069 89
imp 4061 6070
imp 6063 6071
imp 229 6072
imp 1221 650
imp 511 6074
all 6075
all 6076
imp 6077 89
all 6078
imp 6079 89
imp 3251 6080
imp 271 6081
imp 229 6082
all 6083
= 955 521
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 518 6089
imp 6090 89
imp 6091 650
imp 511 6092
all 6093
all 6094
imp 6095 89
all 6096
imp 6097 89
imp 3261 6098
imp 271 6099
imp 229 6100
all 6101
all 6102
spec 663 127 1623
spec 6103 112 6104
spec 6084 17 6105
spec 6073 1 6106
mp 229 6107 1623
mp 5995 6108 1623
= 1970 5996
imp 6110 89
all 6111
imp 6112 89
= 3230 6010
imp 6114 89
all 6115
imp 6116 89
imp 6015 4061
imp 6117 6118
= 3239 17
imp 6120 89
all 6121
imp 6122 89
imp 108 3251
imp 6123 6124
all 6125
spec 125 127 1623
spec 6126 2750 6127
spec 6119 1 6128
= 2750 2750
spec 6111 5 1623
refl 2750
law 6132
mp 6130 6131 6133
intro 6134
mp 6113 6129 6135
mp 6001 6136 1623
mp 1978 6109 6137
* 2202 5
s 6139
= 1868 6140
imp 6141 89
all 6142
imp 6143 89
* 1 6140
+ 6145 364
= 17 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6144 6151
imp 6152 89
= 169 690
imp 6154 89
all 6155
imp 6156 89
imp 1221 325
imp 6157 6158
all 6159
all 6160
imp 6161 89
imp 6153 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
* 563 112
s 6171
= 562 6172
imp 6173 89
all 6174
imp 6175 89
* 1 6172
+ 6177 127
= 5 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6176 6183
imp 6184 89
= 7 381
imp 6186 89
all 6187
imp 6188 89
* 1 381
+ 6190 5
= 127 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6189 6196
imp 6197 89
= 112 6191
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6189 6203
imp 6204 89
imp 6198 6205
imp 3959 6206
all 6207
all 6208
imp 6209 89
imp 6185 6210
imp 6211 89
imp 6212 89
all 6213
imp 1820 416
imp 229 6215
all 6216
imp 1954 497
imp 229 6218
all 6219
* 2202 127
s 6221
= 169 6222
imp 6223 89
all 6224
imp 6225 89
* 1 6222
+ 6227 17
= 5 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6226 6233
imp 6234 89
= 364 521
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 518 6240
imp 6241 89
imp 6242 535
imp 6157 6243
all 6244
all 6245
imp 6246 89
imp 6235 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 264 6252
imp 6220 6253
imp 493 6254
imp 264 368
imp 229 6256
all 6257
= 169 384
imp 6259 89
all 6260
imp 6261 89
+ 814 17
= 5 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6262 6268
imp 6269 89
= 512 692
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 689 6275
imp 6276 89
= 112 692
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 689 6282
imp 6283 89
imp 6277 6284
imp 511 6285
all 6286
all 6287
imp 6288 89
imp 6270 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 363 6294
imp 6258 6295
imp 359 6296
all 6297
spec 551 1 1623
spec 550 5 6299
spec 6298 112 6300
spec 6255 17 6301
mp 225 6302 1623
mp 6217 6303 1623
= 6011 17
imp 6305 89
all 6306
imp 6307 89
= 113 6010
imp 6309 89
all 6310
imp 6311 89
+ 519 127
= 128 6313
imp 6314 89
all 6315
imp 6316 89
+ 6313 1
= 6318 5
imp 6319 89
all 6320
imp 6321 89
imp 6322 635
imp 6317 6323
spec 1981 5996 1982
spec 6324 5 6325
+ 17 364
= 6327 5996
spec 6310 364 1623
spec 2053 364 2054
mp 6328 6329 6330
intro 6331
mp 6312 6326 6332
mp 6308 6333 1623
mp 117 6304 6334
* 2753 5
s 6336
= 2715 6337
imp 6338 89
all 6339
imp 6340 89
* 1 6337
+ 6342 512
= 17 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6341 6348
imp 6349 89
imp 964 325
imp 5544 6351
all 6352
all 6353
imp 6354 89
imp 6350 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
spec 6361 1 1623
imp 766 6205
imp 3959 6365
all 6366
all 6367
imp 6368 89
imp 6185 6369
imp 6370 89
spec 6165 17 1623
mp 6185 1623 1623
= 364 1264
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 1263 6378
imp 6379 89
= 127 1264
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 1263 6385
imp 6386 89
imp 6380 6387
imp 3838 6388
= 364 692
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 689 6394
imp 6395 89
imp 6277 6396
imp 5544 6397
all 6398
spec 6399 5 1623
spec 6389 1 6400
mp 3959 6401 1623
imp 3874 6380
imp 3838 6403
imp 964 6277
imp 5544 6405
all 6406
spec 6407 5 1623
spec 6404 1 6408
mp 3959 6409 1623
mp 766 6410 1623
mp 6198 6402 6411
intro 6412
intro 6413
gen 6414
gen 6415
mp 6368 6373 6416
intro 6417
mp 6371 6372 6418
intro 6419
mp 6167 6364 6420
intro 6421
intro 6422
mp 6209 1623 1623
intro 6424
intro 6425
mp 6211 1623 6426
intro 6427
dne 6428
mp 6209 6423 6429
intro 6430
intro 6373
intro 6432
mp 6211 1623 6433
intro 6434
dne 6435
mp 6185 6431 6436
intro 6437
mp 6212 6438 1623
mp 6363 1623 6439
intro 6440
gen 6441
mp 6214 6335 6442
intro 6443
dne 6444
mp 6170 1623 6445
intro 6446
gen 6447
mp 6060 6138 6448
intro 6449
dne 6450
intro 6451
mp 6001 1623 1623
intro 6453
intro 6454
mp 6003 1623 6455
intro 6456
dne 6457
mp 6001 6452 6458
intro 6459
mp 5995 1623 1623
intro 6461
intro 6462
mp 6003 1623 6463
intro 6464
dne 6465
mp 5995 6460 6466
intro 6467
mp 6004 1623 1623
intro 6469
intro 6470
mp 6006 1623 6471
intro 6472
dne 6473
mp 6004 6468 6474
intro 6475
mp 229 1623 1623
intro 6477
intro 6478
mp 6006 1623 6479
intro 6480
dne 6481
mp 229 6476 6482
intro 6483
mp 6007 6484 1623
mp 6054 1623 6485
intro 6486
gen 6487
mp 6009 6026 6488
intro 6489
dne 6490
gen 6491
gen 6492
gen 6493
gen 6494
mp 716 5992 6495
intro 6496
imp 699 6205
imp 1206 6498
all 6499
all 6500
imp 6501 89
all 6502
imp 6503 89
imp 264 6504
all 6505
= 25 17
imp 6507 89
all 6508
imp 6509 89
spec 6505 5 1623
spec 92 5 1623
mp 6510 6511 6512
intro 6513
= 169 561
imp 6515 89
all 6516
imp 6517 89
imp 6518 6498
all 6519
all 6520
imp 6521 89
all 6522
imp 6523 89
imp 423 6524
imp 6505 6525
all 6526
= 2 17
imp 6528 89
all 6529
imp 6530 89
= 169 0
imp 6532 89
all 6533
imp 6534 89
imp 6535 651
all 6536
all 6537
imp 6538 89
all 6539
imp 6540 89
imp 6531 6541
ind 6505
= 512 6191
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6189 6548
imp 6549 89
= 0 318
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 307 6555
imp 6556 89
imp 6550 6557
imp 6535 6558
all 6559
all 6560
spec 6539 0 1623
= 665 0
imp 6563 89
all 6564
imp 6565 89
imp 97 1568
imp 6566 6567
spec 3539 0 3540
spec 6568 5 6569
mp 6535 6570 1623
spec 97 5 1623
mp 6531 6571 6572
mp 3525 3526 6573
intro 6574
dne 6575
intro 6576
intro 6577
gen 6578
gen 6579
mp 6561 6562 6580
intro 6581
intro 6582
mp 6542 6543 6583
mp 264 1623 1623
= 169 563
imp 6586 89
all 6587
imp 6588 89
imp 766 535
imp 6589 6590
all 6591
all 6592
imp 6593 89
all 6594
imp 6595 89
imp 1271 89
all 6597
spec 3507 5 3520
imp 5567 89
all 6600
imp 6601 89
imp 1221 6284
imp 6602 6603
all 6604
all 6605
imp 6606 89
all 6607
imp 6608 89
= 169 1460
imp 6610 89
all 6611
imp 6612 89
+ 1465 17
= 5 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6613 6619
imp 6620 89
imp 6396 6284
imp 683 6622
all 6623
all 6624
imp 6625 89
imp 6621 6626
imp 6627 89
imp 6628 89
all 6629
= 216 364
imp 6631 89
all 6632
imp 6633 89
= 59 512
imp 6635 89
all 6636
imp 6637 89
imp 1820 6638
imp 229 6639
all 6640
= 169 1112
imp 6642 89
all 6643
imp 6644 89
+ 1117 17
= 5 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6645 6651
imp 6652 89
= 512 759
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 756 6658
imp 6659 89
= 112 759
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 756 6665
imp 6666 89
imp 6660 6667
imp 3959 6668
all 6669
all 6670
imp 6671 89
imp 6653 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 1820 6677
imp 6641 6678
imp 6634 6679
= 216 512
imp 6681 89
all 6682
imp 6683 89
= 59 519
imp 6685 89
all 6686
imp 6687 89
imp 264 6688
imp 229 6689
all 6690
= 5 802
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
imp 800 6696
imp 6697 89
= 519 1214
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 1212 6703
imp 6704 89
= 112 1214
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 1212 6710
imp 6711 89
imp 6705 6712
imp 511 6713
all 6714
all 6715
imp 6716 89
imp 6698 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 1954 6722
imp 6691 6723
imp 6684 6724
all 6725
= 690 521
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 518 6731
imp 6732 89
imp 6733 535
imp 511 6734
all 6735
all 6736
imp 6737 89
imp 507 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 264 6743
imp 500 6744
imp 493 6745
all 6746
all 6747
spec 551 5 1623
spec 6748 112 6749
spec 6726 17 6750
spec 6680 1 6751
mp 359 6752 1623
imp 5655 89
all 6754
imp 6755 89
imp 6756 6638
imp 229 6757
spec 6758 1 1623
mp 229 6759 1623
= 128 512
imp 6761 89
all 6762
imp 6763 89
imp 1978 108
imp 1816 6765
spec 125 1 1623
spec 124 112 6767
spec 6766 364 6768
mp 363 6769 1623
mp 6764 6770 1623
mp 1954 6760 6771
intro 6772
intro 6773
gen 6774
mp 371 6753 6775
= 3239 127
imp 6777 89
all 6778
imp 6779 89
= 25 690
imp 6781 89
all 6782
imp 6783 89
imp 3261 108
imp 6784 6785
spec 124 512 6767
spec 6786 112 6787
= 7 1445
imp 6789 89
all 6790
imp 6791 89
+ 1450 5
= 690 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6792 6798
imp 6799 89
= 8 690
imp 6801 89
all 6802
imp 6803 89
imp 6800 6804
= 8 757
imp 6806 89
all 6807
imp 6808 89
imp 766 6809
all 6810
= 8 785
imp 6812 89
all 6813
imp 6814 89
imp 1805 6815
all 6816
all 6817
spec 556 512 1623
spec 6818 364 6819
spec 6811 17 6820
spec 6805 1 6821
mp 1271 6822 1623
mp 6756 6788 6823
mp 6780 6824 1623
mp 363 6776 6825
= 169 2753
imp 6827 89
all 6828
imp 6829 89
imp 964 6667
imp 6830 6831
all 6832
all 6833
imp 6834 89
all 6835
imp 6836 89
spec 6835 1 1623
= 5 364
imp 6839 89
= 512 1494
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 1493 6845
imp 6846 89
= 127 1494
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 1493 6852
imp 6853 89
imp 6847 6854
imp 1477 6855
= 364 1214
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 1212 6861
imp 6862 89
imp 6705 6863
imp 6157 6864
all 6865
spec 6866 5 1623
spec 6856 1 6867
mp 683 6868 1623
imp 2381 6847
imp 1477 6870
imp 2640 6705
imp 6157 6872
all 6873
spec 6874 5 1623
spec 6871 1 6875
mp 683 6876 1623
mp 1221 6877 1623
mp 6396 6869 6878
intro 6879
imp 5652 89
all 6881
imp 6882 89
imp 2309 89
imp 6884 1568
imp 121 6885
spec 210 5 1623
spec 6886 364 6887
= 665 6
imp 6889 89
all 6890
imp 6891 89
imp 6892 121
spec 252 5 1623
spec 6893 364 6894
mp 6602 6895 1623
mp 6883 6888 6896
mp 6840 6897 1623
mp 683 6880 6898
mp 6284 1623 6899
intro 6900
* 6 690
s 6902
= 169 6903
imp 6904 89
all 6905
imp 6906 89
* 1 6903
+ 6908 17
= 127 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6907 6914
imp 6915 89
subst 4918 5 364 1623 4920
= 7 2204
imp 6918 89
all 6919
imp 6920 89
+ 2209 5
= 785 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6921 6927
imp 6928 89
= 127 3592
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 3590 6934
imp 6935 89
= 562 2204
imp 6937 89
all 6938
imp 6939 89
+ 2209 127
= 785 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6940 6946
imp 6947 89
= 1868 3571
imp 6949 89
all 6950
imp 6951 89
+ 3576 364
= 955 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6952 6958
imp 6959 89
= 7 3571
imp 6961 89
all 6962
imp 6963 89
+ 3576 5
= 955 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
imp 6972 5593
imp 6960 6973
* 2830 955
s 6975
= 169 6976
imp 6977 89
all 6978
imp 6979 89
* 1 6976
+ 6981 17
= 979 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6980 6987
imp 6988 89
= 7 6976
imp 6990 89
all 6991
imp 6992 89
+ 6981 5
= 979 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6993 6999
imp 7000 89
imp 7001 104
imp 6989 7002
all 7003
spec 2523 364 2545
spec 7004 112 7005
spec 6974 1 7006
mp 6948 7007 1623
mp 6929 7008 1623
subst 6936 112 1 7009 1623
intro 7010
* 6 785
s 7012
= 169 7013
imp 7014 89
all 7015
imp 7016 89
* 1 7013
+ 7018 17
= 955 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7017 7024
imp 7025 89
= 1 512
refl 364
law 7028
subst 7027 364 5 6917 7029
subst 7026 5 364 7030 1623
mp 6929 7011 7031
subst 6916 364 5 6917 7032
mp 6284 1623 7033
intro 7034
mp 6840 6901 7035
intro 7036
dne 7037
intro 7038
intro 7039
gen 7040
gen 7041
mp 6606 6838 7042
intro 7043
intro 7044
mp 6625 1623 1623
intro 7046
intro 7047
mp 6627 1623 7048
intro 7049
dne 7050
mp 6625 7045 7051
intro 7052
mp 6621 1623 1623
intro 7054
intro 7055
mp 6627 1623 7056
intro 7057
dne 7058
mp 6621 7053 7059
intro 7060
mp 6628 7061 1623
mp 6837 1623 7062
intro 7063
gen 7064
mp 6630 6826 7065
intro 7066
dne 7067
mp 6609 1623 7068
intro 7069
gen 7070
mp 6598 6599 7071
intro 7072
dne 7073
mp 6596 1623 7074
intro 7075
gen 7076
mp 6503 6585 7077
intro 7078
dne 7079
intro 7080
= 25 168
imp 7082 89
all 7083
imp 7084 89
imp 186 108
imp 7085 7086
spec 124 193 6767
spec 7087 17 7088
spec 102 1 1623
mp 102 7089 7090
mp 423 7091 1623
mp 264 7081 7092
intro 7093
intro 7094
gen 7095
mp 6527 6584 7096
mp 6506 6514 7097
intro 7098
intro 7099
intro 7100
gen 7101
gen 7102
gen 7103
gen 7104
mp 664 6497 7105
intro 7106
+ 470 5
= 7108 364
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 616 7113
imp 7114 89
+ 470 17
= 7116 364
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 460 7121
imp 7122 89
= 665 1460
imp 7124 89
all 7125
imp 7126 89
* 1460 1
+ 7128 112
= 7129 512
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7127 7134
imp 7135 89
+ 7128 5
= 7137 512
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 1464 7142
imp 7143 89
imp 7144 2309
imp 7136 7145
* 1112 1
+ 7147 17
= 7148 519
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 6645 7153
imp 7154 89
+ 7147 5
= 7156 519
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 1116 7161
imp 7162 89
imp 7163 104
imp 7155 7164
all 7165
= 587 690
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 586 7171
imp 7172 89
= 289 690
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 287 7178
imp 7179 89
imp 7180 104
imp 7173 7181
all 7182
all 7183
spec 606 127 1623
spec 7184 302 7185
spec 7166 5 7186
spec 7146 1 7187
imp 1473 7144
* 514 1
+ 7190 5
= 7191 519
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 518 7196
imp 7197 89
imp 528 7198
all 7199
= 690 318
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 307 7205
imp 7206 89
= 309 690
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 307 7212
imp 7213 89
imp 7207 7214
all 7215
all 7216
spec 611 127 1623
spec 7217 112 7218
spec 7200 17 7219
spec 7189 5 7220
mp 469 7221 1623
mp 7123 7188 7222
spec 7189 1 7220
mp 624 7224 1623
mp 7115 7223 7225
intro 7226
intro 7227
gen 7228
gen 7229
gen 7230
gen 7231
gen 7232
mp 631 7107 7233
intro 7234
mp 307 1623 1623
intro 7236
intro 7237
mp 324 1623 7238
intro 7239
dne 7240
mp 307 1623 7241
mp 322 1623 1623
intro 7243
intro 7244
mp 324 1623 7245
intro 7246
dne 7247
spec 7118 1 1623
* 428 5
+ 7250 17
= 7251 1
subst 5178 127 318 1623 5565
= 7251 42
= 470 461
spec 66 303 1623
spec 7255 1 7256
refl 309
law 7258
subst 7254 308 317 7257 7259
subst 7252 318 127 7253 7260
mp 310 7249 7261
intro 7262
mp 7120 1623 7263
intro 7264
gen 7265
mp 321 7248 7266
intro 7267
dne 7268
mp 313 7242 7269
intro 7270
intro 7271
gen 7272
gen 7273
gen 7274
gen 7275
mp 612 7235 7276
intro 7277
imp 573 89
all 7279
= 112 17
+ 568 17
= 569 7282
= 5176 2052
= 127 112
imp 7284 7285
+ 1 364
= 7287 13
= 364 5
imp 7288 7289
all 7290
spec 46 112 1623
spec 7291 17 7292
spec 7286 568 7293
* 563 17
+ 7295 127
= 7296 1
= 512 1
* 563 1
+ 7299 112
+ 7295 112
= 7300 7301
imp 264 2309
imp 121 7303
spec 214 5 1623
spec 7304 1 7305
= 665 563
imp 7307 89
all 7308
imp 7309 89
= 562 2202
imp 7311 89
all 7312
imp 7313 89
+ 6027 112
= 7315 512
+ 7299 127
= 7317 512
imp 7318 204
imp 7316 7319
imp 7314 7320
= 1868 2753
imp 7322 89
all 7323
imp 7324 89
+ 6139 127
= 7326 519
* 2202 1
+ 7328 364
= 7329 519
imp 7330 204
imp 7327 7331
imp 7325 7332
all 7333
= 2715 2830
imp 7335 89
all 7336
imp 7337 89
+ 6336 364
= 7339 690
* 2753 1
+ 7341 17
= 7342 690
imp 7343 204
imp 7340 7344
imp 7338 7345
all 7346
all 7347
s 757
= 562 7349
imp 7350 89
all 7351
imp 7352 89
* 2830 5
+ 7354 112
= 7355 757
* 2830 1
+ 7357 17
= 7358 757
imp 7359 204
imp 7356 7360
imp 7353 7361
all 7362
all 7363
all 7364
= 569 785
= 572 785
imp 7367 204
imp 7366 7368
imp 567 7369
all 7370
all 7371
all 7372
all 7373
spec 581 364 1623
spec 7374 127 7375
spec 7365 17 7376
spec 7348 112 7377
spec 7334 1 7378
spec 7321 5 7379
mp 7310 7380 1623
mp 573 7381 1623
mp 570 7382 1623
mp 108 7306 7383
= 1868 2202
imp 7385 89
all 7386
imp 7387 89
= 7296 512
= 7300 512
imp 7390 264
imp 7389 7391
imp 7388 7392
= 2715 2753
imp 7394 89
all 7395
imp 7396 89
+ 6139 364
= 7398 519
+ 7328 127
= 7400 519
imp 7401 204
imp 7399 7402
imp 7397 7403
all 7404
= 2795 2830
imp 7406 89
all 7407
imp 7408 89
+ 6336 512
= 7410 690
imp 7411 7344
imp 7409 7412
all 7413
all 7414
spec 7365 112 7376
spec 7415 17 7416
spec 7405 5 7417
spec 7393 1 7418
mp 567 7419 1623
mp 570 7420 1623
mp 573 7421 1623
mp 204 7384 7422
subst 4918 5 1 7423 4920
subst 1701 1 5 7424 1786
refl 7282
law 7426
subst 7302 5 1 7425 7427
= 1 7315
refl 572
law 7430
subst 7429 572 364 1623 7431
subst 7298 572 7282 7428 7432
subst 7297 364 7282 7433 1623
mp 7283 7294 7434
mp 7281 1623 7435
intro 7436
gen 7437
mp 7280 1623 7438
intro 7439
dne 7440
mp 37 1623 7441
intro 7442
gen 7443
mp 590 1623 7444
intro 7445
dne 7446
intro 7447
mp 598 1623 1623
intro 7449
intro 7450
mp 600 1623 7451
intro 7452
dne 7453
mp 598 7448 7454
intro 7455
mp 287 1623 1623
intro 7457
intro 7458
mp 600 1623 7459
intro 7460
dne 7461
mp 287 7456 7462
intro 7463
mp 601 7464 1623
intro 7465
mp 591 1623 1623
intro 7467
intro 7468
mp 593 1623 7469
intro 7470
dne 7471
mp 591 7466 7472
intro 7473
mp 586 1623 1623
intro 7475
intro 7476
mp 593 1623 7477
intro 7478
dne 7479
mp 586 7474 7480
intro 7481
mp 594 7482 1623
intro 7483
intro 7484
gen 7485
gen 7486
gen 7487
gen 7488
mp 607 7278 7489
intro 7490
s 7296
+ 7492 1
= 7493 7296
imp 7494 89
all 7495
imp 7496 89
spec 181 569 1623
+ 7315 1
= 7499 7296
imp 7500 89
all 7501
imp 7502 89
= 7493 7315
imp 7504 89
all 7505
imp 7506 89
* 2202 112
+ 7508 364
s 7509
+ 7510 1
* 2202 17
+ 7512 127
= 7511 7513
imp 7514 89
all 7515
imp 7516 89
+ 7513 1
= 7518 5
imp 7519 89
all 7520
imp 7521 89
= 7511 5
imp 7523 89
all 7524
imp 7525 89
imp 7522 7526
imp 7517 7527
* 2753 127
+ 7529 512
s 7530
+ 7531 1
= 7532 17
imp 7533 89
all 7534
imp 7535 89
= 7532 5
imp 7537 89
all 7538
imp 7539 89
imp 108 7540
imp 7536 7541
all 7542
s 569
spec 125 7544 1623
spec 7543 572 7545
spec 7528 569 7546
+ 7295 563
+ 7548 1
= 7549 7315
imp 7550 89
all 7551
imp 7552 89
= 7493 7548
imp 7554 89
all 7555
imp 7556 89
+ 7508 2202
= 7511 7558
imp 7559 89
all 7560
imp 7561 89
+ 7558 1
= 7563 5
imp 7564 89
all 7565
imp 7566 89
imp 7567 7526
imp 7562 7568
+ 568 561
spec 7543 7570 7545
spec 7569 572 7571
+ 7295 561
+ 7573 1
= 7574 7548
imp 7575 89
all 7576
imp 7577 89
= 7493 7573
imp 7579 89
all 7580
imp 7581 89
+ 7508 563
= 7511 7583
imp 7584 89
all 7585
imp 7586 89
+ 7583 1
= 7588 5
imp 7589 89
all 7590
imp 7591 89
imp 7592 7526
imp 7587 7593
+ 568 283
spec 7543 7595 7545
spec 7594 7570 7596
= 7544 7595
= 7492 1
imp 7599 7526
spec 110 7544 1623
spec 7600 7595 7601
= 1 7573
addS 568 112
law 7604
refl 7595
law 7606
subst 7603 7595 7544 7605 7607
mp 7598 7602 7608
mp 7582 7597 7609
+ 7295 1
= 7611 7295
imp 7612 89
all 7613
imp 7614 89
+ 7508 1
= 7616 7508
imp 7617 89
all 7618
imp 7619 89
+ 7508 5
= 7588 7621
imp 7622 89
all 7623
imp 7624 89
imp 3917 7625
imp 7620 7626
+ 7529 1
= 7628 7529
imp 7629 89
all 7630
imp 7631 89
+ 7529 17
+ 7633 1
+ 7529 5
= 7634 7635
imp 7636 89
all 7637
imp 7638 89
imp 108 7639
imp 7632 7640
all 7641
* 2830 364
+ 7643 1
= 7644 112
imp 7645 89
all 7646
imp 7647 89
+ 7643 17
+ 7649 1
= 7650 135
imp 7651 89
all 7652
imp 7653 89
imp 108 7654
imp 7648 7655
all 7656
all 7657
spec 144 568 1623
spec 7658 568 7659
spec 7642 283 7660
spec 7627 561 7661
spec 92 568 1623
mp 7615 7662 7663
mp 567 7664 1623
mp 7578 7610 7665
mp 7557 7572 7666
+ 6027 1
= 7668 7315
imp 7669 89
all 7670
imp 7671 89
= 7549 6027
imp 7673 89
all 7674
imp 7675 89
= 7563 7512
imp 7677 89
all 7678
imp 7679 89
+ 7512 1
= 7681 5
imp 7682 89
all 7683
imp 7684 89
imp 7685 7567
imp 7680 7686
+ 7529 2753
+ 7688 1
= 7689 17
imp 7690 89
all 7691
imp 7692 89
= 7689 5
imp 7694 89
all 7695
imp 7696 89
imp 108 7697
imp 7693 7698
all 7699
spec 125 7570 1623
spec 7700 571 7701
spec 7687 572 7702
* 563 168
+ 7704 1
= 7705 6027
imp 7706 89
all 7707
imp 7708 89
= 7549 7704
imp 7710 89
all 7711
imp 7712 89
* 2202 283
= 7563 7714
imp 7715 89
all 7716
imp 7717 89
+ 7714 1
= 7719 5
imp 7720 89
all 7721
imp 7722 89
imp 7723 7567
imp 7718 7724
* 561 6
spec 7700 7726 7701
spec 7725 571 7727
= 7570 7726
= 7548 1
imp 7730 7567
spec 110 7570 1623
spec 7731 7726 7732
= 1 7704
mulS 561 5
law 7735
refl 7726
law 7737
subst 7734 7726 7570 7736 7738
mp 7729 7733 7739
mp 7713 7728 7740
= 1868 563
imp 7742 89
all 7743
imp 7744 89
= 2715 2202
imp 7746 89
all 7747
imp 7748 89
= 7719 6139
imp 7750 89
all 7751
imp 7752 89
imp 1568 7753
imp 7749 7754
= 2795 2753
imp 7756 89
all 7757
imp 7758 89
* 2753 17
+ 7760 1
= 7761 6336
imp 7762 89
all 7763
imp 7764 89
imp 108 7765
imp 7759 7766
all 7767
= 5374 112
imp 7769 89
all 7770
imp 7771 89
* 2830 17
+ 7773 1
= 7774 148
imp 7775 89
all 7776
imp 7777 89
imp 108 7778
imp 7772 7779
all 7780
all 7781
spec 157 561 1623
spec 7782 561 7783
spec 7768 6 7784
spec 7755 1 7785
spec 92 561 1623
mp 7745 7786 7787
mp 186 7788 1623
mp 7709 7741 7789
mp 7676 7703 7790
= 572 572
spec 7670 17 1623
mp 7792 7793 7431
intro 7794
mp 7672 7791 7795
mp 7553 7667 7796
mp 7507 7547 7797
= 572 569
= 7315 1
imp 7800 7522
spec 110 572 1623
spec 7801 569 7802
= 1 7296
refl 569
law 7805
subst 7804 569 364 1623 7806
subst 7800 364 569 7807 1623
mp 7799 7803 7808
mp 7503 7798 7809
mp 7497 7498 7810
intro 7811
imp 204 89
spec 559 1 1623
spec 558 5 7814
mp 7813 7815 1623
mp 186 7812 7816
intro 7817
dne 7818
intro 7819
intro 7820
intro 7821
gen 7822
gen 7823
gen 7824
gen 7825
gen 7826
gen 7827
mp 582 7491 7828
intro 7829
imp 1701 89
spec 210 1 1623
spec 209 5 7832
imp 272 264
spec 206 5 1623
spec 7834 1 7835
mp 200 7836 1623
mp 204 7833 7837
imp 2309 121
spec 110 5 1623
spec 7839 1 7840
subst 1701 1 5 1623 1786
mp 104 7841 7842
mp 108 1623 7843
intro 7844
mp 7831 7838 7845
intro 7846
gen 7847
gen 7848
mp 560 7830 7849
intro 7850
+ 5 317
= 7852 127
spec 1814 317 1623
* 5 428
+ 17 7855
= 7856 1
spec 2144 317 2145
subst 7857 318 127 7253 7858
mp 7853 7854 7859
intro 7860
mp 1816 1623 7861
intro 7862
gen 7863
mp 321 7248 7864
intro 7865
dne 7866
intro 7867
gen 7868
gen 7869
gen 7870
gen 7871
mp 557 7851 7872
intro 7873
* 6 364
s 7875
* 7876 1
* 1460 17
s 7878
= 7877 7879
imp 7880 89
all 7881
imp 7882 89
imp 1660 7883
all 7884
imp 7885 89
all 7886
imp 204 368
imp 229 7888
all 7889
* 6 512
s 7891
* 7892 1
* 1131 17
s 7894
= 7893 7895
imp 7896 89
all 7897
imp 7898 89
imp 423 7899
all 7900
imp 7901 89
all 7902
imp 7903 89
imp 7890 7904
imp 359 7905
spec 442 17 1623
spec 7906 5 7907
mp 493 7908 1623
mp 500 7909 1623
+ 1465 112
= 5 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 7127 7916
imp 7917 89
imp 699 6284
imp 683 7919
all 7920
all 7921
imp 7922 89
imp 7918 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
s 7250
* 427 364
+ 7930 17
* 7929 7931
+ 364 7932
= 7933 462
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 460 7938
imp 7939 89
* 1112 112
s 7941
* 1111 519
+ 7943 127
* 7942 7944
+ 519 7945
= 7946 521
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 518 7951
imp 7952 89
imp 528 7953
imp 511 7954
all 7955
all 7956
imp 7957 89
imp 7940 7958
imp 7959 89
s 308
* 302 127
+ 7962 5
* 7961 7963
+ 127 7964
spec 7926 7965 1623
= 25 427
imp 7967 89
all 7968
imp 7969 89
imp 121 6892
spec 175 5 1623
spec 7971 302 7972
= 128 427
imp 7974 89
all 7975
imp 7976 89
= 25 127
imp 7978 89
all 7979
imp 7980 89
imp 1978 121
imp 1361 7982
spec 1827 112 1828
spec 7983 302 7984
mp 7981 7985 1623
+ 717 1
= 7987 427
imp 7988 89
all 7989
imp 7990 89
= 128 717
imp 7992 89
all 7993
imp 7994 89
= 1970 1173
imp 7996 89
all 7997
imp 7998 89
+ 1173 1
= 8000 5
imp 8001 89
all 8002
imp 8003 89
imp 8004 1978
imp 7999 8005
spec 4064 1188 4065
spec 8006 302 8007
= 112 1188
imp 5593 1978
spec 110 112 1623
spec 8010 1188 8011
= 1 717
spec 56 112 1623
refl 1188
law 8015
subst 8013 1188 112 8014 8016
mp 8009 8012 8017
mp 7995 8008 8018
= 216 283
imp 8020 89
all 8021
imp 8022 89
= 216 561
imp 8024 89
all 8025
imp 8026 89
= 8000 568
imp 8028 89
all 8029
imp 8030 89
imp 1978 8031
imp 8027 8032
= 216 563
imp 8034 89
all 8035
imp 8036 89
+ 732 1
= 8038 6027
imp 8039 89
all 8040
imp 8041 89
imp 108 8042
imp 8037 8043
all 8044
= 8038 148
imp 8046 89
all 8047
imp 8048 89
imp 108 8049
imp 493 8050
all 8051
all 8052
spec 157 51 1623
spec 8053 168 8054
spec 8045 112 8055
spec 8033 112 8056
spec 220 17 1623
mp 8023 8057 8058
mp 2240 8059 2242
mp 7991 8019 8060
mp 7977 7986 8061
mp 7970 7973 8062
mp 460 1623 8063
* 1 7963
+ 8065 127
* 8066 303
+ 8067 5
= 7965 8068
spec 7935 8066 1623
s 470
* 8071 7931
+ 364 8072
* 1 7931
+ 8074 364
* 8075 428
+ 8076 17
= 8073 8077
s 7128
* 1459 512
+ 8080 5
* 8079 8081
+ 512 8082
* 1 8081
+ 8084 512
* 8085 1460
+ 8086 5
= 8083 8087
all 8088
s 7147
* 1111 17
+ 8091 5
* 8090 8092
+ 17 8093
* 1 8092
+ 8095 17
* 8096 1112
+ 8097 5
= 8094 8098
all 8099
all 8100
spec 455 302 1623
spec 8101 127 8102
spec 8089 5 8103
spec 8078 1 8104
mp 8069 8070 8105
intro 8106
mp 7937 8064 8107
intro 8108
mp 7940 1623 8109
= 7190 7945
imp 8111 89
all 8112
imp 8113 89
* 796 1
= 8115 5
imp 8116 89
all 8117
imp 8118 89
= 2958 802
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 800 8124
imp 8125 89
imp 8119 8126
imp 809 8127
+ 8080 112
* 7879 8129
* 1836 1
= 8131 5
imp 8132 89
all 8133
imp 8134 89
= 3146 1842
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 1840 8140
imp 8141 89
imp 8135 8142
imp 1849 8143
all 8144
* 780 1
= 8146 5
imp 8147 89
all 8148
imp 8149 89
+ 785 5
= 8151 993
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 992 8156
imp 8157 89
imp 8150 8158
imp 1000 8159
all 8160
all 8161
+ 955 5
= 8163 462
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 460 8168
imp 8169 89
imp 474 8170
imp 5028 8171
all 8172
all 8173
all 8174
spec 488 512 1623
spec 8175 364 8176
spec 8162 5 8177
spec 8145 1 8178
spec 8128 8130 8179
mp 528 8180 1623
= 7190 7942
imp 8182 89
all 8183
imp 8184 89
* 2219 127
s 8186
= 8115 8187
imp 8188 89
all 8189
imp 8190 89
* 8187 5
= 8115 8192
imp 8193 89
all 8194
imp 8195 89
imp 8191 8196
= 8131 17
imp 8198 89
all 8199
imp 8200 89
= 8131 69
imp 8202 89
all 8203
imp 8204 89
imp 8201 8205
all 8206
spec 249 7876 1623
spec 8207 7879 8208
spec 8197 8129 8209
= 7 512
imp 8211 89
all 8212
imp 8213 89
* 3992 1
= 8215 8187
imp 8216 89
all 8217
imp 8218 89
imp 8214 8219
spec 8220 5 1623
mp 511 8221 1623
mp 8185 8210 8222
mp 8114 8181 8223
intro 8224
intro 8225
gen 8226
gen 8227
mp 7957 8110 8228
intro 8229
mp 7960 7966 8230
intro 8231
mp 7928 1623 8232
intro 8233
gen 8234
mp 7887 7910 8235
intro 8236
dne 8237
intro 8238
intro 8239
intro 8240
gen 8241
gen 8242
gen 8243
gen 8244
mp 552 7874 8245
intro 8246
mp 460 1623 1623
intro 8248
intro 8249
mp 468 1623 8250
intro 8251
dne 8252
mp 460 1623 8253
mp 466 1623 1623
intro 8255
intro 8256
mp 468 1623 8257
intro 8258
dne 8259
+ 512 17
= 8261 7911
imp 8262 89
all 8263
imp 8264 89
= 7128 17
imp 8266 89
all 8267
+ 519 112
+ 1117 127
= 8269 8270
imp 8271 89
all 8272
imp 8273 89
* 8 1460
+ 8275 112
= 8261 8276
spec 8272 8 1623
* 18 1112
+ 8279 127
= 2052 8280
* 5 1460
+ 8282 112
= 1 519
refl 512
law 8285
subst 8284 512 8283 1623 8286
* 17 1112
+ 8288 127
+ 8289 1
= 8290 8280
* 1112 5
= 1 8292
refl 7128
law 8294
subst 8293 7128 17 1623 8295
subst 3168 17 7128 8296 3277
+ 8289 8292
= 8298 1
* 127 364
* 1 8300
* 1 364
* 5 8300
* 5 364
+ 8304 112
+ 8303 8305
+ 5 8306
+ 8302 8307
+ 8301 8308
+ 1 8309
= 1 8280
= 8280 1
+ 8303 8304
+ 5 8313
+ 8302 8314
+ 8301 8315
+ 1 8316
+ 8317 112
* 364 512
* 5 8319
* 5 512
* 17 8319
* 17 512
+ 8322 8323
+ 17 8324
+ 8321 8325
+ 8320 8326
+ 5 8327
+ 8328 127
= 8329 1
+ 8316 112
+ 1 8331
+ 8327 127
+ 5 8333
= 8334 8
= 8333 1
+ 8315 112
+ 8301 8337
+ 8326 127
+ 8320 8339
+ 8320 1
= 8340 8341
= 8339 1
+ 8314 112
+ 8302 8344
+ 8325 127
+ 8321 8346
+ 8321 1
= 8347 8348
= 8346 1
+ 8313 112
+ 5 8351
+ 8324 127
+ 17 8353
= 8354 25
+ 8324 1
+ 8323 1
+ 8322 8357
= 8356 8358
* 512 519
* 112 8360
+ 8361 5
+ 8362 1
+ 8361 8
= 8363 8364
all 8365
spec 23 8303 1623
spec 8366 8304 8367
spec 8359 112 8368
refl 8352
law 8370
subst 8355 8351 8306 8369 8371
+ 8325 1
+ 17 8356
= 8373 8374
spec 2063 8313 2064
spec 8375 112 8376
subst 8350 8352 8307 8372 8377
refl 8345
law 8379
subst 8349 8344 8307 8378 8380
+ 8326 1
+ 8321 8373
= 8382 8383
* 17 519
+ 8385 5
+ 8386 1
+ 8385 8
= 8387 8388
all 8389
spec 23 8302 1623
spec 8390 8314 8391
spec 8384 112 8392
subst 8343 8345 8308 8381 8393
refl 8338
law 8395
subst 8342 8337 8308 8394 8396
+ 8327 1
+ 8320 8382
= 8398 8399
* 17 8360
+ 8401 5
+ 8402 1
+ 8401 8
= 8403 8404
all 8405
spec 23 8301 1623
spec 8406 8315 8407
spec 8400 112 8408
subst 8336 8338 8309 8397 8409
refl 8332
law 8411
subst 8335 8331 8309 8410 8412
+ 8328 1
+ 5 8398
= 8414 8415
spec 22 8316 5689
spec 8416 112 8417
subst 8330 8332 8310 8413 8418
= 8280 5176
= 8279 1
+ 8300 364
+ 51 8422
* 13 8423
+ 8319 512
+ 51 8425
* 2027 8426
= 8427 1
+ 8301 8302
+ 1 8429
+ 8430 8314
+ 8320 8321
+ 5 8432
+ 8433 8325
= 8434 1
+ 8429 8314
+ 1 8436
+ 8432 8325
+ 5 8438
= 8439 8
+ 8432 1
+ 8320 8348
= 8441 8442
spec 8406 8302 8407
spec 8443 8314 8444
refl 8437
law 8446
subst 8440 8436 8316 8445 8447
+ 8433 1
+ 5 8441
= 8449 8450
spec 22 8429 5689
spec 8451 8314 8452
subst 8435 8437 8317 8448 8453
* 1 8423
* 5 8423
+ 8455 8456
* 5 8426
* 17 8426
+ 8458 8459
= 8460 1
+ 8430 8456
+ 8433 8459
= 8463 8449
= 8459 1
* 5 51
* 5 8422
+ 8466 8467
* 17 51
* 17 8425
+ 8469 8470
= 8471 1
+ 5 8467
+ 17 8470
= 8474 25
+ 8319 1
* 17 8476
+ 8322 70
= 8477 8478
* 112 8
+ 148 238
= 8480 8481
all 8482
spec 74 5 1623
spec 8483 8300 8484
spec 8479 364 8485
refl 8473
law 8487
subst 8475 8467 8313 8486 8488
+ 1 8470
= 8471 8490
spec 53 5 1623
refl 8468
law 8493
subst 8491 8466 5 8492 8494
subst 8472 8473 8314 8489 8495
* 17 216
+ 8469 70
= 8497 8498
spec 8483 51 8484
spec 8499 8422 8500
subst 8465 8468 8314 8496 8501
refl 8462
law 8503
subst 8464 8456 8314 8502 8504
+ 1 8459
= 8460 8506
= 8458 1
* 1 8422
+ 52 8509
* 5 8425
+ 8466 8511
= 8512 1
+ 1 8509
+ 5 8511
= 8515 8
* 5 8476
+ 8320 59
= 8517 8518
spec 74 1 1623
spec 73 8300 8520
spec 8519 364 8521
refl 8514
law 8523
subst 8516 8509 8429 8522 8524
+ 1 8511
= 8512 8526
spec 53 1 1623
refl 8510
law 8529
subst 8527 52 1 8528 8530
subst 8513 8514 8430 8525 8531
* 5 216
+ 8466 59
= 8533 8534
spec 73 51 8520
spec 8535 8422 8536
subst 8508 8510 8430 8532 8537
refl 8457
law 8539
subst 8507 8455 8430 8538 8540
subst 8461 8462 8431 8505 8541
* 2027 1
+ 59 70
= 8543 8544
spec 80 1 1623
spec 79 5 8546
spec 8545 8423 8547
subst 8428 8457 8431 8542 8548
subst 8428 8431 8317 8454 8549
* 13 1460
* 2027 1112
= 8552 8543
= 1112 1
+ 8422 51
+ 8425 51
= 8556 1
+ 51 364
+ 8300 8558
+ 8319 216
+ 51 8476
= 8560 8561
+ 8360 8
+ 8360 1
+ 5 8564
= 8563 8565
all 8566
spec 34 8300 1623
spec 8567 51 8568
spec 8562 364 8569
+ 364 51
+ 8300 8571
+ 512 51
+ 8319 8573
= 8574 8476
+ 1 512
= 3230 8576
spec 15 364 1623
spec 8577 51 8578
refl 8572
law 8580
subst 8575 8571 8558 8579 8581
+ 8425 1
+ 8319 3230
= 8583 8584
+ 8360 5
+ 8586 1
= 8587 8563
all 8588
spec 23 8300 1623
spec 8589 364 8590
spec 8585 51 8591
subst 8557 8572 8559 8582 8592
subst 8557 8559 8423 8570 8593
s 8422
= 1 8556
+ 8422 0
s 8597
+ 8425 0
s 8599
= 8600 193
add0 8422
law 8602
refl 8598
law 8604
subst 8601 8597 8422 8603 8605
addS 8422 0
law 8607
subst 8557 8598 8595 8606 8608
refl 8555
law 8610
subst 8596 8555 8595 8609 8611
= 1112 193
= 1111 1
+ 51 127
* 8615 364
* 8558 512
= 8617 1
+ 364 8300
spec 8577 8300 8578
+ 1173 8300
+ 934 8319
+ 1 8319
= 8622 8623
spec 56 364 1623
refl 8621
law 8626
subst 8624 1173 364 8625 8627
* 8558 1
* 364 1
+ 55 8630
= 8629 8631
spec 4953 127 4954
spec 8632 364 8633
subst 8618 8621 8619 8628 8634
subst 8618 8619 8422 8620 8635
* 1 512
= 1111 8637
= 563 1
+ 127 51
= 1970 7287
spec 15 127 1623
spec 8641 51 8642
= 1 8571
= 8571 1
s 2311
s 2312
= 8647 193
refl 8646
law 8649
subst 8648 2311 127 2418 8650
addS 127 0
law 8652
subst 8645 8646 561 8651 8653
refl 8640
law 8655
subst 8644 8640 561 8654 8656
subst 8639 8640 8615 8643 8657
refl 1459
law 8659
subst 8638 561 8615 8658 8660
subst 8614 8616 8422 8636 8661
refl 1460
law 8663
subst 8613 1459 8422 8662 8664
subst 8554 8595 8555 8612 8665
subst 8554 8555 8423 8594 8666
refl 8551
law 8668
subst 8553 1460 8423 8667 8669
= 8279 1117
refl 8275
law 8672
subst 8671 8 13 3130 8673
subst 8421 8551 8424 8670 8674
subst 8421 8424 8317 8550 8675
refl 8276
law 8677
subst 8420 8275 8317 8676 8678
subst 8312 8318 8310 8419 8679
subst 8311 8276 8310 8680 8678
+ 8307 8430
+ 8323 127
+ 8322 8683
+ 17 8684
+ 8685 8433
= 8686 1
+ 8302 8306
+ 8301 8688
+ 1 8689
+ 5 8690
+ 8321 8684
+ 8320 8692
+ 5 8693
+ 17 8694
= 8695 1
+ 5 8689
+ 1 8697
+ 17 8693
+ 5 8699
= 8700 8
= 8699 1
+ 5 8688
+ 8301 8703
+ 17 8692
+ 8320 8705
= 8706 8341
+ 17 8348
+ 8321 25
= 8708 8709
spec 2043 8302 2044
spec 8710 8306 8711
refl 8704
law 8713
subst 8707 8703 8308 8712 8714
+ 17 8341
+ 8320 25
= 8716 8717
spec 2043 8301 2044
spec 8718 8688 8719
subst 8702 8704 8309 8715 8720
refl 8698
law 8722
subst 8701 8697 8309 8721 8723
spec 32 8689 3142
subst 8696 8698 8310 8724 8725
+ 8306 8430
+ 5 8727
+ 8684 8433
+ 17 8729
= 8730 25
= 8729 1
+ 8302 8305
+ 8301 8733
+ 1 8734
+ 8303 8735
+ 8321 8683
+ 8320 8737
+ 5 8738
+ 8322 8739
= 8740 1
+ 8303 8734
+ 1 8742
+ 8322 8738
+ 5 8744
= 8745 8
= 8744 1
+ 8303 8733
+ 8301 8748
+ 8322 8737
+ 8320 8750
= 8751 8341
+ 8322 8348
+ 8322 1
+ 8321 8754
= 8753 8755
+ 8361 1
+ 5 8757
= 8364 8758
all 8759
spec 34 8303 1623
spec 8760 8302 8761
spec 8756 8305 8762
refl 8749
law 8764
subst 8752 8748 8688 8763 8765
+ 8322 8341
+ 8320 8754
= 8767 8768
spec 8760 8301 8761
spec 8769 8733 8770
subst 8747 8749 8689 8766 8771
refl 8743
law 8773
subst 8746 8742 8689 8772 8774
+ 8322 8
+ 5 8754
= 8776 8777
spec 8760 1 8761
spec 8778 8734 8779
subst 8741 8743 8690 8775 8780
+ 8305 8430
+ 8303 8782
+ 8683 8433
+ 8322 8784
= 8785 8754
= 8784 1
+ 8302 112
+ 8301 8788
+ 1 8789
+ 8304 8790
+ 8321 127
+ 8320 8792
+ 5 8793
+ 8323 8794
= 8795 1
+ 8304 8789
+ 1 8797
+ 8323 8793
+ 5 8799
= 8800 8
= 8799 1
+ 8304 8788
+ 8301 8803
+ 8323 8792
+ 8320 8805
= 8806 8341
+ 8323 8348
+ 8321 8357
= 8808 8809
* 112 519
+ 8811 8
+ 8811 1
+ 5 8813
= 8812 8814
all 8815
spec 34 8304 1623
spec 8816 8302 8817
spec 8810 112 8818
refl 8804
law 8820
subst 8807 8803 8733 8819 8821
+ 8323 8341
+ 8320 8357
= 8823 8824
spec 8816 8301 8817
spec 8825 8788 8826
subst 8802 8804 8734 8822 8827
refl 8798
law 8829
subst 8801 8797 8734 8828 8830
+ 8323 8
+ 5 8357
= 8832 8833
spec 8816 1 8817
spec 8834 8789 8835
subst 8796 8798 8735 8831 8836
+ 112 8430
+ 8304 8838
+ 127 8433
+ 8323 8840
= 8841 8357
= 8840 1
+ 112 8429
+ 1 8844
+ 127 8432
+ 5 8846
= 8847 8
= 8846 1
+ 112 8302
+ 8301 8850
+ 127 8321
+ 8320 8852
= 8853 8341
= 128 5176
spec 15 112 1623
spec 8855 8302 8856
refl 8851
law 8858
subst 8854 8850 8788 8857 8859
+ 127 8341
+ 8320 128
= 8861 8862
+ 364 8
+ 5 1970
= 8864 8865
all 8866
spec 34 112 1623
spec 8867 8301 8868
spec 8863 8302 8869
subst 8849 8851 8789 8860 8870
refl 8845
law 8872
subst 8848 8844 8789 8871 8873
+ 127 8
+ 5 128
= 8875 8876
spec 8867 1 8868
spec 8877 8429 8878
subst 8843 8845 8790 8874 8879
refl 8839
law 8881
subst 8842 8838 8790 8880 8882
+ 8683 1
+ 8323 128
= 8884 8885
+ 8811 5
+ 8887 1
= 8888 8812
all 8889
spec 23 8304 1623
spec 8890 112 8891
spec 8886 8430 8892
subst 8787 8839 8791 8883 8893
subst 8787 8791 8735 8837 8894
refl 8783
law 8896
subst 8786 8782 8735 8895 8897
+ 8684 1
+ 8322 8884
= 8899 8900
spec 8366 8305 8367
spec 8901 8430 8902
subst 8732 8783 8736 8898 8903
subst 8732 8736 8690 8781 8904
refl 8728
law 8906
subst 8731 8727 8690 8905 8907
+ 8685 1
+ 17 8899
= 8909 8910
spec 2063 8306 2064
spec 8911 8430 8912
subst 8687 8728 8691 8908 8913
subst 8687 8691 8310 8726 8914
+ 8307 7128
+ 8685 8292
= 8917 8909
= 8292 1
* 8423 1
* 8426 5
= 8921 1
* 8422 1
+ 55 8923
* 8425 5
+ 4930 8925
= 8926 1
+ 1 8923
+ 5 8925
= 8929 8
= 8925 1
* 8300 1
+ 8932 8630
* 8319 5
* 512 5
+ 8934 8935
= 8936 1
+ 8301 8630
+ 8320 8935
= 8939 8341
* 512 1
= 8941 8637
spec 66 364 1623
spec 8942 1 8943
refl 8938
law 8945
subst 8940 8630 8302 8944 8946
+ 1 8935
= 8936 8948
= 8934 1
* 127 8302
* 364 8321
= 8952 1
* 1 127
* 8954 364
* 8304 1
* 5 8630
= 8956 8957
spec 86 1 1623
spec 85 127 8959
spec 8958 364 8960
* 127 1
* 8962 364
* 364 5
* 8964 512
= 8965 8637
= 8630 8302
spec 66 127 1623
spec 8967 1 8968
refl 8963
law 8970
subst 8966 8962 8954 8969 8971
= 1 8965
* 8964 1
* 364 59
= 8974 8975
* 8935 1
* 512 59
= 8977 8978
all 8979
spec 86 127 1623
spec 8980 1 8981
spec 8976 364 8982
subst 8973 8963 8951 8983 8971
subst 8953 8963 8955 8972 8984
subst 8953 8955 8301 8961 8985
* 127 8630
* 364 8935
= 8988 8630
refl 8987
law 8990
subst 8989 8630 8302 8944 8991
* 8319 1
* 364 8941
= 8993 8994
spec 8980 364 8981
spec 8995 1 8996
subst 8950 8987 8951 8992 8997
subst 8950 8951 8301 8986 8998
refl 8933
law 9000
subst 8949 8932 8301 8999 9001
subst 8937 8938 8429 8947 9002
* 8425 1
+ 8993 8941
= 9004 9005
* 8586 1
* 8360 1
+ 9008 59
= 9007 9009
all 9010
spec 80 8300 1623
spec 9011 364 9012
spec 9006 1 9013
subst 8931 8933 8429 9003 9014
refl 8928
law 9016
subst 8930 8923 8429 9015 9017
+ 1 8925
= 8926 9019
spec 56 1 1623
refl 8924
law 9022
subst 9020 55 1 9021 9023
subst 8927 8928 8430 9018 9024
* 8426 1
+ 55 9004
= 9026 9027
spec 4953 8422 4954
spec 9028 1 9029
subst 8922 8924 8430 9025 9030
= 8292 64
subst 9032 1460 8423 8667 8295
subst 8919 8920 8430 9031 9033
refl 8916
law 9035
subst 8918 7128 8430 9034 9036
+ 1 8292
= 8298 9038
= 8289 1
= 8289 5176
= 8288 1
= 8288 70
refl 8282
law 9044
subst 9043 1460 8423 8667 9045
subst 9042 8456 8314 8502 9046
refl 8283
law 9048
subst 9041 8282 8314 9047 9049
subst 9040 8344 8307 8378 9050
+ 8283 7128
refl 9052
law 9053
subst 9039 8283 8307 9051 9054
subst 8299 8916 8682 9037 9055
subst 8299 8682 8310 8915 9056
subst 8299 8310 8276 8681 9057
subst 8291 7128 17 8297 9058
subst 8281 8283 512 8287 9059
mp 8277 8278 9060
intro 9061
mp 8274 1623 9062
intro 9063
gen 9064
mp 8268 1623 9065
intro 9066
dne 9067
mp 8265 1623 9068
intro 9069
gen 9070
mp 465 8260 9071
intro 9072
dne 9073
mp 479 8254 9074
intro 9075
intro 9076
intro 9077
gen 9078
gen 9079
gen 9080
gen 9081
gen 9082
mp 489 8247 9083
intro 9084
* 127 112
+ 9086 17
* 666 9087
+ 112 9088
= 9089 1
* 5 112
* 1 9091
* 17 112
* 1 9093
* 112 112
* 17 9095
* 1 9096
+ 17 9093
+ 5 9098
+ 9097 9099
+ 9094 9100
+ 9092 9101
+ 64 9102
* 5 9087
+ 9104 112
* 9105 561
+ 9106 17
= 1 9107
= 9107 1
+ 9097 9098
+ 9094 9110
+ 9092 9111
+ 64 9112
+ 9113 5
* 5 17
* 17 127
* 5 9116
* 112 127
* 5 9118
* 127 127
* 112 9120
* 5 9121
+ 112 9118
+ 9122 9123
+ 9119 9124
+ 9117 9125
+ 9115 9126
+ 9127 17
= 9128 1
+ 9112 5
+ 64 9130
+ 9126 17
+ 9115 9132
+ 9115 1
= 9133 9134
= 9132 1
+ 9111 5
+ 9092 9137
+ 9125 17
+ 9117 9139
+ 9117 1
= 9140 9141
= 9139 1
+ 9110 5
+ 9094 9144
+ 9124 17
+ 9119 9146
+ 9119 1
= 9147 9148
= 9146 1
+ 9098 5
+ 9097 9151
+ 9123 17
+ 9122 9153
+ 9122 1
= 9154 9155
= 9153 1
+ 5 9093
+ 17 9158
+ 112 25
= 9160 2060
all 8877
spec 34 17 1623
spec 9162 5 9163
spec 9161 9093 9164
+ 9093 5
+ 17 9166
+ 9118 17
+ 112 9168
= 9169 113
+ 9118 1
+ 1 9118
= 9171 9172
spec 15 9093 1623
spec 9173 5 9174
refl 9167
law 9176
subst 9170 9166 9158 9175 9177
+ 9123 1
+ 112 9171
= 9179 9180
+ 2750 1
= 9182 8875
all 9183
spec 23 17 1623
spec 9184 9093 9185
spec 9181 5 9186
subst 9157 9167 9159 9178 9187
subst 9157 9159 9099 9165 9188
refl 9152
law 9190
subst 9156 9151 9099 9189 9191
+ 9124 1
+ 9122 9179
= 9193 9194
* 364 364
* 127 9196
* 17 9197
+ 9198 5
+ 9199 1
+ 9198 8
= 9200 9201
all 9202
spec 23 9097 1623
spec 9203 9098 9204
spec 9195 5 9205
subst 9150 9152 9100 9192 9206
refl 9145
law 9208
subst 9149 9144 9100 9207 9209
+ 9125 1
+ 9119 9193
= 9211 9212
* 17 8300
+ 9214 5
+ 9215 1
+ 9214 8
= 9216 9217
all 9218
spec 23 9094 1623
spec 9219 9110 9220
spec 9213 5 9221
subst 9143 9145 9101 9210 9222
refl 9138
law 9224
subst 9142 9137 9101 9223 9225
+ 9126 1
+ 9117 9211
= 9227 9228
* 112 364
* 17 9230
+ 9231 5
+ 9232 1
+ 9231 8
= 9233 9234
all 9235
spec 23 9092 1623
spec 9236 9111 9237
spec 9229 5 9238
subst 9136 9138 9102 9226 9239
refl 9131
law 9241
subst 9135 9130 9102 9240 9242
+ 9127 1
+ 9115 9227
= 9244 9245
+ 9166 1
+ 9093 8
= 9247 9248
all 9249
spec 23 64 1623
spec 9250 9112 9251
spec 9246 5 9252
subst 9129 9131 9103 9243 9253
= 9107 42
= 9106 1
+ 9094 17
+ 64 9257
* 9258 2078
+ 9119 112
+ 9115 9260
* 9261 8615
= 9262 1
+ 64 9092
+ 9264 9111
+ 9115 9117
+ 9266 1
+ 9115 9141
= 9267 9268
spec 9250 9092 9251
spec 9269 9111 9270
* 64 2078
* 9257 2078
+ 9272 9273
* 9115 8615
* 9260 8615
+ 9275 9276
= 9277 1
+ 9264 9273
+ 9266 9276
= 9280 9267
= 9276 1
+ 9094 9097
+ 9283 9098
+ 9119 9122
+ 9285 1
+ 9119 9155
= 9286 9287
spec 9219 9097 9220
spec 9288 9098 9289
* 9094 2078
* 17 2078
+ 9291 9292
* 9119 8615
* 112 8615
+ 9294 9295
= 9296 1
+ 9283 9292
+ 9285 9295
= 9299 9286
= 9295 1
+ 8469 9093
* 112 51
+ 9303 9118
= 9304 9172
spec 53 17 1623
refl 9302
law 9307
subst 9305 8469 17 9306 9308
* 112 216
+ 9303 238
= 9310 9311
* 127 8
* 127 5
+ 9314 8962
= 9313 9315
all 9316
spec 74 17 1623
spec 9317 51 9318
spec 9312 112 9319
subst 9301 9302 9098 9309 9320
refl 9298
law 9322
subst 9300 9292 9098 9321 9323
+ 1 9295
= 9296 9325
= 9294 1
* 9094 51
* 9094 112
+ 9328 9329
* 9119 51
* 9119 127
+ 9331 9332
= 9333 1
+ 9094 9329
+ 9119 9332
= 9336 9148
= 9332 1
* 9093 112
* 1 9339
* 9118 127
* 5 9341
= 9342 59
* 9118 1
* 112 8962
= 9344 9345
* 9314 1
* 127 59
= 9347 9348
all 9349
spec 86 17 1623
spec 9350 112 9351
spec 9346 112 9352
refl 9340
law 9354
subst 9343 9339 9096 9353 9355
* 9119 1
* 5 9344
= 9357 9358
spec 85 9093 8959
spec 9359 112 9360
subst 9338 9340 9097 9356 9361
refl 9335
law 9363
subst 9337 9329 9097 9362 9364
+ 1 9332
= 9333 9366
spec 53 9094 1623
refl 9330
law 9369
subst 9367 9328 9094 9368 9370
subst 9334 9335 9283 9365 9371
* 9119 216
+ 9331 9357
= 9373 9374
* 9214 8
* 9214 5
* 9214 1
+ 9377 9378
= 9376 9379
all 9380
spec 74 9094 1623
spec 9381 51 9382
spec 9375 112 9383
subst 9327 9330 9283 9372 9384
refl 9293
law 9386
subst 9326 9291 9283 9385 9387
subst 9297 9298 9284 9324 9388
* 9260 1
+ 9357 238
= 9390 9391
* 9215 1
+ 9378 59
= 9393 9394
all 9395
spec 80 9094 1623
spec 9396 17 9397
spec 9392 2078 9398
subst 9282 9293 9284 9389 9399
subst 9282 9284 9111 9290 9400
refl 9279
law 9402
subst 9281 9273 9111 9401 9403
+ 1 9276
= 9277 9405
= 9275 1
* 64 51
* 64 112
+ 9408 9409
* 9115 51
* 9115 127
+ 9411 9412
= 9413 1
+ 64 9409
+ 9115 9412
= 9416 9134
* 9115 1
* 5 70
= 9418 9419
spec 85 5 8959
spec 9420 112 9421
refl 9415
law 9423
subst 9417 9409 9092 9422 9424
+ 1 9412
= 9413 9426
spec 53 64 1623
refl 9410
law 9429
subst 9427 9408 64 9428 9430
subst 9414 9415 9264 9425 9431
* 9115 216
+ 9411 9418
= 9433 9434
* 9093 8
* 9093 5
* 9093 1
+ 9437 9438
= 9436 9439
all 9440
spec 74 64 1623
spec 9441 51 9442
spec 9435 112 9443
subst 9407 9410 9264 9432 9444
refl 9274
law 9446
subst 9406 9272 9264 9445 9447
subst 9278 9279 9265 9404 9448
* 9261 1
+ 9418 9390
= 9450 9451
* 9166 1
+ 9438 59
= 9453 9454
all 9455
spec 80 64 1623
spec 9456 9257 9457
spec 9452 2078 9458
subst 9263 9274 9265 9449 9459
subst 9263 9265 9113 9271 9460
* 9258 283
* 9261 561
= 9463 9450
= 561 1
spec 8855 51 8856
= 1 8640
= 8640 1
= 8646 193
add0 112
law 9470
refl 2106
law 9472
subst 9469 2105 112 9471 9473
addS 112 0
law 9475
subst 9468 2106 283 9474 9476
refl 2049
law 9478
subst 9467 2049 283 9477 9479
subst 9465 2049 2078 9466 9480
refl 9462
law 9482
subst 9464 283 2078 9481 9483
* 1 561
= 9106 9485
= 9105 1
+ 64 9094
+ 9488 17
+ 9115 9119
+ 9490 1
+ 9115 9148
= 9491 9492
spec 9250 9094 9251
spec 9493 17 9494
= 9105 2052
= 9104 1
* 1 9158
* 5 25
+ 9115 59
= 9499 9500
spec 73 5 8520
spec 9501 9093 9502
= 9104 59
= 9087 1
= 9087 42
= 8962 8954
spec 66 112 1623
spec 9507 17 9508
refl 445
law 9510
subst 9506 348 9093 9509 9511
subst 9505 9166 9158 9175 9512
refl 448
law 9514
subst 9504 445 9158 9513 9515
subst 9497 9498 9488 9503 9516
refl 449
law 9518
subst 9496 448 9488 9517 9519
subst 9487 9489 9258 9495 9520
refl 450
law 9522
subst 9486 449 9258 9521 9523
subst 9256 9462 9259 9484 9524
subst 9256 9259 9113 9461 9525
refl 451
law 9527
subst 9255 450 9113 9526 9528
subst 9109 9114 9103 9254 9529
subst 9108 451 9103 9530 9528
+ 9097 9158
+ 9094 9532
+ 9092 9533
+ 64 9534
+ 17 9535
+ 17 9118
+ 9122 9537
+ 9119 9538
+ 9117 9539
+ 9115 9540
+ 112 9541
= 9542 1
+ 17 9534
+ 64 9544
+ 112 9540
+ 9115 9546
= 9547 9134
= 9546 1
+ 17 9533
+ 9092 9550
+ 112 9539
+ 9117 9552
= 9553 9141
= 9552 1
+ 17 9532
+ 9094 9556
+ 112 9538
+ 9119 9558
= 9559 9148
= 9558 1
+ 9097 9159
+ 112 9537
+ 9122 9563
= 9564 9155
refl 9562
law 9566
subst 9565 9159 9099 9165 9567
+ 112 9155
+ 9122 113
= 9569 9570
spec 9162 9097 9163
spec 9571 9158 9572
subst 9561 9562 9100 9568 9573
refl 9557
law 9575
subst 9560 9556 9100 9574 9576
+ 112 9148
+ 9119 113
= 9578 9579
spec 9162 9094 9163
spec 9580 9532 9581
subst 9555 9557 9101 9577 9582
refl 9551
law 9584
subst 9554 9550 9101 9583 9585
+ 112 9141
+ 9117 113
= 9587 9588
spec 9162 9092 9163
spec 9589 9533 9590
subst 9549 9551 9102 9586 9591
refl 9545
law 9593
subst 9548 9544 9102 9592 9594
+ 112 9134
+ 9115 113
= 9596 9597
spec 9162 64 9163
spec 9598 9534 9599
subst 9543 9545 9103 9595 9600
= 9089 113
= 9088 1
* 1 112
+ 1 9604
+ 51 9605
* 9606 9158
* 5 127
+ 5 9608
+ 51 9609
* 9610 9537
= 9611 1
+ 9092 9283
+ 64 9613
+ 9158 9614
+ 9117 9285
+ 9115 9616
+ 9537 9617
= 9618 1
+ 9097 9093
+ 9094 9620
+ 9092 9621
+ 64 9622
+ 5 9623
+ 9122 9118
+ 9119 9625
+ 9117 9626
+ 9115 9627
+ 17 9628
= 9629 1
+ 5 9622
+ 64 9631
+ 17 9627
+ 9115 9633
= 9634 9134
= 9633 1
+ 5 9621
+ 9092 9637
+ 17 9626
+ 9117 9639
= 9640 9141
= 9639 1
+ 5 9620
+ 9094 9643
+ 17 9625
+ 9119 9645
= 9646 9148
+ 17 9155
+ 9122 25
= 9648 9649
spec 2043 9097 2044
spec 9650 9093 9651
refl 9644
law 9653
subst 9647 9643 9532 9652 9654
+ 17 9148
+ 9119 25
= 9656 9657
spec 2043 9094 2044
spec 9658 9620 9659
subst 9642 9644 9533 9655 9660
refl 9638
law 9662
subst 9641 9637 9533 9661 9663
+ 17 9141
+ 9117 25
= 9665 9666
spec 2043 9092 2044
spec 9667 9621 9668
subst 9636 9638 9534 9664 9669
refl 9632
law 9671
subst 9635 9631 9534 9670 9672
+ 17 9134
+ 9115 25
= 9674 9675
spec 2043 64 2044
spec 9676 9622 9677
subst 9630 9632 9535 9673 9678
+ 9093 9614
+ 5 9680
+ 9118 9617
+ 17 9682
= 9683 25
= 9682 1
+ 9093 9613
+ 64 9686
+ 9118 9616
+ 9115 9688
= 9689 9134
= 9688 1
+ 9093 9283
+ 9092 9692
+ 9118 9285
+ 9117 9694
= 9695 9141
= 9694 1
+ 9093 9097
+ 9094 9698
+ 9118 9122
+ 9119 9700
= 9701 9148
spec 9173 9097 9174
refl 9699
law 9704
subst 9702 9698 9620 9703 9705
+ 9118 9148
+ 9119 9171
= 9707 9708
+ 8300 8
+ 8300 1
+ 5 9711
= 9710 9712
all 9713
spec 34 9093 1623
spec 9714 9094 9715
spec 9709 9097 9716
subst 9697 9699 9621 9706 9717
refl 9693
law 9719
subst 9696 9692 9621 9718 9720
+ 9118 9141
+ 9117 9171
= 9722 9723
spec 9714 9092 9715
spec 9724 9283 9725
subst 9691 9693 9622 9721 9726
refl 9687
law 9728
subst 9690 9686 9622 9727 9729
+ 9118 9134
+ 9115 9171
= 9731 9732
spec 9714 64 9715
spec 9733 9613 9734
subst 9685 9687 9623 9730 9735
refl 9681
law 9737
subst 9684 9680 9623 9736 9738
+ 9537 1
+ 17 9171
= 9740 9741
spec 2063 9093 2064
spec 9742 9614 9743
subst 9619 9681 9624 9739 9744
subst 9619 9624 9535 9679 9745
* 51 9158
* 9605 9158
+ 9747 9748
* 51 9537
* 9609 9537
+ 9750 9751
= 9752 1
+ 9158 9748
+ 9537 9751
= 9755 9740
= 9751 1
+ 9092 9097
+ 9488 9758
+ 9117 9122
+ 9490 9760
= 9761 1
+ 9094 9758
+ 64 9763
+ 9119 9760
+ 9115 9765
= 9766 9134
+ 9119 9141
+ 9117 9148
= 9768 9769
+ 9214 1
+ 5 9771
= 9217 9772
all 9773
spec 34 9094 1623
spec 9774 9092 9775
spec 9770 9097 9776
refl 9764
law 9778
subst 9767 9763 9613 9777 9779
spec 9493 9758 9494
subst 9762 9764 9614 9780 9781
* 9604 9158
+ 9498 9783
* 5 9537
* 9608 9537
+ 9785 9786
= 9787 1
+ 9488 9783
+ 9490 9786
= 9790 9491
= 9786 1
* 9604 5
* 9604 9093
+ 9793 9794
* 9608 17
* 9608 9118
+ 9796 9797
= 9798 1
+ 9092 9794
+ 9117 9797
= 9801 9141
= 9797 1
* 112 9093
* 1 9804
* 127 9118
* 5 9806
= 9807 59
= 9806 1
* 348 112
* 9086 127
= 9811 8954
refl 9810
law 9813
subst 9812 348 9093 9509 9814
= 1 9811
* 9086 1
* 127 238
= 9817 9818
all 8976
spec 86 112 1623
spec 9820 17 9821
spec 9819 112 9822
subst 9816 9810 9804 9823 9814
subst 9809 9810 9339 9815 9824
subst 9809 9339 9096 9353 9825
refl 9805
law 9827
subst 9808 9804 9096 9826 9828
* 9608 1
* 5 8962
= 9830 9831
spec 85 112 8959
spec 9832 9093 9833
subst 9803 9805 9097 9829 9834
refl 9800
law 9836
subst 9802 9794 9097 9835 9837
+ 1 9797
= 9798 9839
= 9796 1
* 1 148
* 5 146
= 9843 59
spec 9507 5 9508
refl 9842
law 9846
subst 9844 148 9091 9845 9847
spec 9832 5 9833
subst 9841 9842 9092 9848 9849
refl 9795
law 9851
subst 9840 9793 9092 9850 9852
subst 9799 9800 9758 9838 9853
* 9608 25
+ 9796 9830
= 9855 9856
* 17 364
* 9858 8
* 9858 5
* 9858 1
+ 9860 9861
= 9859 9862
all 9863
spec 74 9604 1623
spec 9864 5 9865
spec 9857 9093 9866
subst 9792 9795 9758 9854 9867
refl 9789
law 9869
subst 9791 9783 9758 9868 9870
+ 1 9786
= 9787 9872
refl 9784
law 9874
subst 9873 9498 9488 9503 9875
subst 9788 9789 9759 9871 9876
* 9609 1
+ 59 9830
= 9878 9879
spec 79 9604 8546
spec 9880 9158 9881
subst 9757 9784 9759 9877 9882
subst 9757 9759 9614 9782 9883
refl 9754
law 9885
subst 9756 9748 9614 9884 9886
+ 1 9751
= 9752 9888
= 9750 1
* 51 9093
+ 4930 9891
* 51 9118
+ 732 9893
= 9894 1
+ 5 9891
+ 17 9893
= 9897 25
spec 56 9093 1623
refl 9896
law 9900
subst 9898 9891 9093 9899 9901
+ 1 9893
= 9894 9903
refl 9892
law 9905
subst 9904 4930 5 4937 9906
subst 9895 9896 9158 9902 9907
* 51 25
+ 732 55
= 9909 9910
* 51 8
+ 4930 55
= 9912 9913
all 9914
spec 74 51 1623
spec 9915 5 9916
spec 9911 9093 9917
subst 9890 9892 9158 9908 9918
refl 9749
law 9920
subst 9889 9747 9158 9919 9921
subst 9753 9754 9615 9887 9922
* 9610 1
+ 55 9878
= 9924 9925
spec 4953 9605 4954
spec 9926 9158 9927
subst 9612 9749 9615 9923 9928
subst 9612 9615 9535 9746 9929
* 9606 445
* 9610 9087
= 9932 9924
refl 9931
law 9934
subst 9933 445 9158 9513 9935
* 1 9087
= 9088 9937
= 666 1
+ 9605 51
+ 9609 51
= 9941 1
+ 51 9604
+ 1 9943
spec 5678 9604 5680
+ 9604 51
+ 1 9946
+ 9608 51
+ 5 9948
= 9949 8
+ 9608 1
+ 1 9608
= 9951 9952
spec 15 9604 1623
spec 9953 51 9954
refl 9947
law 9956
subst 9950 9946 9943 9955 9957
+ 9609 1
+ 5 9951
= 9959 9960
spec 22 9604 5689
spec 9961 51 9962
subst 9942 9947 9944 9958 9963
subst 9942 9944 9606 9945 9964
s 9605
= 1 9941
+ 9605 0
s 9968
+ 9609 0
s 9970
= 9971 193
add0 9605
law 9973
refl 9969
law 9975
subst 9972 9968 9605 9974 9976
addS 9605 0
law 9978
subst 9942 9969 9966 9977 9979
refl 9940
law 9981
subst 9967 9940 9966 9980 9982
= 666 193
= 568 1
* 2078 1
* 8615 5
= 9987 1
+ 55 238
+ 4930 9314
= 9990 1
+ 1 238
+ 5 9314
= 9993 8
spec 9507 1 9508
refl 9992
law 9996
subst 9994 238 9604 9995 9997
+ 1 9314
= 9990 9999
refl 9989
law 10001
subst 10000 55 1 9021 10002
subst 9991 9992 9605 9998 10003
* 8615 1
+ 55 8962
= 10005 10006
spec 4953 112 4954
spec 10007 1 10008
subst 9988 9989 9605 10004 10009
= 568 64
refl 288
law 10012
subst 10011 283 2078 9481 10013
subst 9985 9986 9605 10010 10014
refl 444
law 10016
subst 9984 288 9605 10015 10017
subst 9939 9966 9940 9983 10018
subst 9939 9940 9606 9965 10019
refl 446
law 10021
subst 9938 444 9606 10020 10022
subst 9603 9931 9607 9936 10023
subst 9603 9607 9535 9930 10024
refl 447
law 10026
subst 9602 446 9535 10025 10027
subst 9090 9536 9103 9601 10028
subst 9090 9103 451 9531 10029
gen 10030
gen 10031
gen 10032
gen 10033
mp 456 9085 10034
intro 10035
imp 423 7883
all 10037
imp 10038 89
all 10039
imp 10040 89
imp 204 10041
all 10042
spec 10042 1 1623
spec 92 1 1623
mp 92 10044 10045
intro 10046
imp 287 7883
all 10048
imp 10049 89
all 10050
imp 10051 89
imp 379 10052
imp 10042 10053
all 10054
= 7 0
imp 10056 89
all 10057
imp 10058 89
imp 10059 434
all 10060
imp 10061 89
all 10062
imp 10063 89
imp 97 10064
ind 10042
* 6 112
s 10067
* 10068 1
* 303 0
s 10070
= 10069 10071
imp 10072 89
all 10073
imp 10074 89
imp 10059 10075
all 10076
spec 10062 0 1623
spec 181 1 1623
imp 97 186
imp 6535 10080
all 3532
spec 125 193 1623
spec 10082 0 10083
spec 10081 1 10084
mp 10059 10085 1623
mp 97 10086 3474
mp 180 10079 10087
intro 10088
dne 10089
intro 10090
gen 10091
mp 10077 10078 10092
intro 10093
intro 10094
mp 10065 10066 10095
spec 7087 5 7088
mp 102 10097 7090
mp 379 10098 1623
mp 204 1623 10099
= 7 561
imp 10101 89
all 10102
imp 10103 89
* 1112 17
s 10105
= 7893 10106
imp 10107 89
all 10108
imp 10109 89
imp 10104 10110
all 10111
imp 10112 89
all 10113
imp 10114 89
* 384 5
= 10116 8079
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
all 10121
* 514 5
= 10123 8090
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 1660 10130
imp 2240 10131
imp 6641 10132
imp 6634 10133
imp 1954 6688
imp 229 10135
all 10136
* 685 5
s 8115
= 10138 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 379 10146
imp 1816 10147
imp 10137 10148
imp 6684 10149
all 10150
= 216 519
imp 10152 89
all 10153
imp 10154 89
= 59 690
imp 10156 89
all 10157
imp 10158 89
imp 363 10159
imp 229 10160
all 10161
* 752 5
* 1246 1
s 10164
= 10163 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 379 10172
imp 375 10173
imp 10162 10174
imp 10155 10175
all 10176
all 10177
spec 400 112 1623
spec 10178 17 10179
spec 10151 17 10180
spec 10134 5 10181
mp 359 10182 1623
mp 371 10183 1623
mp 1653 10184 1788
mp 750 10185 1623
= 7 563
imp 10187 89
all 10188
imp 10189 89
* 2219 17
s 10191
= 8215 10192
imp 10193 89
all 10194
imp 10195 89
imp 10190 10196
all 10197
imp 10198 89
all 10199
imp 10200 89
= 7 2202
imp 10202 89
all 10203
imp 10204 89
* 6903 1
* 3586 17
s 10207
= 10206 10208
imp 10209 89
all 10210
imp 10211 89
imp 10205 10212
all 10213
imp 10214 89
all 10215
imp 10216 89
* 127 10192
+ 10218 17
* 2219 10219
s 10220
= 8215 10221
imp 10222 89
all 10223
imp 10224 89
imp 10190 10225
all 10226
* 17 8079
+ 10228 1
spec 10215 10229 1623
* 752 1
= 10231 5
imp 10232 89
all 10233
imp 10234 89
s 8292
* 7942 10236
* 112 10236
+ 10238 5
* 1112 10239
s 10240
= 1 10221
* 2219 1
s 10243
* 127 10244
+ 10245 1
* 2219 10246
s 10247
* 8187 10244
= 10248 10249
* 3586 1
s 10251
* 5 10252
+ 10253 1
* 3586 10254
s 10255
* 3586 5
s 10257
* 10258 10252
= 10256 10259
all 10260
spec 411 1112 1623
spec 10261 112 10262
spec 10250 5 10263
refl 10241
law 10265
subst 10242 10241 10237 10264 10266
imp 5568 89
* 8187 10192
= 8215 10269
imp 10270 89
all 10271
imp 10272 89
* 3586 364
s 10274
= 10231 10275
imp 10276 89
all 10277
imp 10278 89
* 10275 5
= 10231 10280
imp 10281 89
all 10282
imp 10283 89
imp 10279 10284
= 8146 17
imp 10286 89
all 10287
imp 10288 89
= 8146 69
imp 10290 89
all 10291
imp 10292 89
imp 10289 10293
all 10294
* 193 512
s 10296
spec 249 10297 1623
spec 10295 7942 10298
spec 10285 10236 10299
= 10206 10275
imp 10301 89
all 10302
imp 10303 89
imp 8214 10304
spec 10305 1 1623
spec 209 127 7832
spec 252 1 1623
spec 251 127 10308
mp 10190 10309 1623
mp 1820 10307 10310
mp 10268 10311 1623
mp 2252 10306 10312
mp 8219 10300 10313
mp 10273 1623 10314
intro 10315
* 3586 112
s 10317
* 10275 10318
= 10206 10319
imp 10320 89
all 10321
imp 10322 89
subst 1701 1 127 1623 1786
* 3783 1
= 10325 5
imp 10326 89
all 10327
imp 10328 89
* 10236 7942
= 1 10269
* 8187 1
* 1 8187
= 10332 10333
spec 66 7942 1623
spec 10334 10236 10335
refl 10237
law 10337
subst 10331 10237 10330 10336 10338
* 3700 1
= 10340 10192
imp 10341 89
all 10342
imp 10343 89
= 10325 10318
imp 10345 89
all 10346
imp 10347 89
* 10318 5
= 10325 10349
imp 10350 89
all 10351
imp 10352 89
imp 10348 10353
* 5326 1
= 10355 17
imp 10356 89
all 10357
imp 10358 89
= 10355 69
imp 10360 89
all 10361
imp 10362 89
imp 10359 10363
all 10364
spec 249 3489 1623
spec 10365 10236 10366
spec 10354 7942 10367
* 3489 17
= 10369 10236
spec 10342 17 1623
mp 10370 10371 1623
intro 10372
mp 10344 10368 10373
subst 10329 10330 10237 10339 10374
subst 10323 127 1 10324 10375
mp 10273 1623 10376
intro 10377
mp 10268 10316 10378
intro 10379
dne 10380
subst 10235 10237 10241 10267 10381
intro 10382
gen 10383
mp 10227 10230 10384
intro 10385
mp 10217 1623 10386
intro 10387
gen 10388
mp 10119 1623 10389
intro 10390
dne 10391
mp 10201 1623 10392
intro 10393
gen 10394
mp 10122 10186 10395
intro 10396
dne 10397
mp 10115 1623 10398
intro 10399
gen 10400
mp 10040 10100 10401
intro 10402
dne 10403
intro 10404
intro 10405
gen 10406
mp 10055 10096 10407
mp 10043 10047 10408
intro 10409
intro 10410
gen 10411
gen 10412
mp 443 10036 10413
intro 10414
s 148
* 17 10416
+ 10417 5
* 112 10418
s 10419
= 10420 1
* 17 17
* 5 10422
* 1 10423
+ 4958 9115
+ 10424 10425
+ 51 10426
s 348
* 10428 10416
= 1 10429
= 10429 1
+ 51 9115
+ 51 4958
* 10432 10433
+ 51 9093
+ 51 9091
* 10435 10436
= 10437 1
+ 10424 9115
+ 10433 10439
* 5 9096
+ 10441 9093
+ 10436 10442
= 10443 1
+ 4958 10439
+ 51 10445
+ 9091 10442
+ 51 10447
= 10448 216
+ 10441 1
+ 9091 10450
+ 9091 1
+ 10441 10452
= 10451 10453
+ 9116 8
+ 9116 1
+ 5 10456
= 10455 10457
all 10458
spec 34 4958 1623
spec 10459 10424 10460
spec 10454 9115 10461
refl 10446
law 10463
subst 10449 10445 10426 10462 10464
+ 10436 1
+ 51 10452
= 10466 10467
spec 2094 4958 2095
spec 10468 10439 10469
subst 10444 10446 10427 10465 10470
* 51 10433
* 9115 10433
+ 10472 10473
* 51 10436
* 9093 10436
+ 10475 10476
= 10477 1
+ 10433 10473
+ 10436 10476
= 10480 10466
= 10476 1
+ 9115 10424
+ 9093 1
+ 1 9093
= 10484 10485
spec 15 9115 1623
spec 10486 10424 10487
* 9115 4958
+ 9411 10489
* 9093 51
* 9093 9091
+ 10491 10492
= 10493 1
+ 9115 10489
+ 9093 10492
= 10496 10484
= 10492 1
* 1 10422
* 5 10499
* 5 9095
* 17 10501
= 10502 1
* 64 10422
spec 9420 10422 9421
* 59 10422
* 69 9095
* 1 9095
= 10507 10508
= 70 4958
spec 66 5 1623
spec 10510 1 10511
refl 10506
law 10513
subst 10509 59 64 10512 10514
= 1 10507
* 148 1
* 112 59
= 10517 10518
all 10519
spec 86 5 1623
spec 10520 1 10521
spec 84 10422 10522
subst 10516 10506 10500 10523 10514
subst 10503 10506 10504 10515 10524
subst 10503 10504 10424 10505 10525
* 17 4958
* 5 10527
* 112 9091
* 17 10529
= 10530 70
= 10529 1
* 4958 17
* 9091 1
* 5 238
= 10534 10535
spec 85 17 8959
spec 10536 17 10537
* 70 17
* 148 112
= 10540 9604
= 238 9604
spec 66 17 1623
spec 10542 1 10543
refl 10539
law 10545
subst 10541 70 4958 10544 10546
= 1 10540
spec 9350 1 9351
spec 10519 17 10549
subst 10548 10539 10527 10550 10546
subst 10532 10539 10533 10547 10551
subst 10532 10533 10499 10538 10552
refl 10528
law 10554
subst 10531 10527 10499 10553 10555
* 17 238
= 9438 10557
spec 10520 17 10521
spec 10558 4958 10559
subst 10498 10528 10500 10556 10560
subst 10498 10500 10424 10526 10561
refl 10495
law 10563
subst 10497 10489 10424 10562 10564
+ 1 10492
= 10493 10566
spec 53 9115 1623
refl 10490
law 10569
subst 10567 9411 9115 10568 10570
subst 10494 10495 10483 10565 10571
* 9093 216
+ 10491 9438
= 10573 10574
* 9118 8
* 9118 5
+ 10577 9344
= 10576 10578
all 10579
spec 74 9115 1623
spec 10580 51 10581
spec 10575 4958 10582
subst 10482 10490 10483 10572 10583
subst 10482 10483 10439 10488 10584
refl 10479
law 10586
subst 10481 10473 10439 10585 10587
+ 1 10476
= 10477 10589
= 10475 1
* 51 51
* 51 4958
+ 10592 10593
* 51 9091
+ 10592 10595
= 10596 1
+ 51 10593
+ 51 10595
= 10599 216
spec 56 4958 1623
refl 10598
law 10602
subst 10600 10593 4958 10601 10603
+ 1 10595
= 10596 10605
spec 56 51 1623
refl 10594
law 10608
subst 10606 10592 51 10607 10609
subst 10597 10598 10433 10604 10610
* 51 216
+ 10592 55
= 10612 10613
spec 9915 51 9916
spec 10614 4958 10615
subst 10591 10594 10433 10611 10616
refl 10474
law 10618
subst 10590 10472 10433 10617 10619
subst 10478 10479 10440 10588 10620
* 10435 1
+ 55 9438
= 10622 10623
spec 4953 9115 4954
spec 10624 10433 10625
subst 10438 10474 10440 10621 10626
subst 10438 10440 10427 10471 10627
* 10432 402
* 10435 10416
= 10630 10622
= 10416 1
+ 4958 51
+ 1 9091
= 10452 10634
spec 15 4958 1623
spec 10635 51 10636
s 4958
+ 9091 51
= 1 10639
= 10639 1
+ 4958 0
s 10642
+ 9091 0
s 10644
= 10645 193
add0 4958
law 10647
refl 10643
law 10649
subst 10646 10642 4958 10648 10650
addS 4958 0
law 10652
subst 10641 10643 10638 10651 10653
refl 10633
law 10655
subst 10640 10633 10638 10654 10656
= 10416 193
refl 402
law 10659
subst 10658 70 4958 10544 10660
subst 10632 10638 10633 10657 10661
subst 10632 10633 10433 10637 10662
refl 10629
law 10664
subst 10631 402 10433 10663 10665
* 1 10416
= 10429 10667
= 10428 1
+ 9115 51
spec 10486 51 10487
s 9115
+ 9093 51
= 1 10673
= 10673 1
+ 9115 0
s 10676
+ 9093 0
s 10678
= 10679 193
add0 9115
law 10681
refl 10677
law 10683
subst 10680 10676 9115 10682 10684
addS 9115 0
law 10686
subst 10675 10677 10672 10685 10687
refl 10670
law 10689
subst 10674 10670 10672 10688 10690
= 10428 193
spec 10542 5 10543
refl 407
law 10694
subst 10692 69 9115 10693 10695
subst 10669 10672 10670 10691 10696
subst 10669 10670 10432 10671 10697
refl 408
law 10699
subst 10668 407 10432 10698 10700
subst 10431 10629 10434 10666 10701
subst 10431 10434 10427 10628 10702
subst 10430 408 10427 10703 10700
+ 10426 51
+ 9091 9093
+ 10441 10706
+ 10707 51
= 10708 1
+ 51 10425
+ 10424 10710
+ 10441 216
+ 51 10450
= 10712 10713
* 17 9121
+ 10715 8
+ 10715 1
+ 5 10717
= 10716 10718
all 10719
spec 34 10424 1623
spec 10720 51 10721
spec 10714 10425 10722
+ 10425 51
+ 10424 10724
+ 10706 51
+ 10441 10726
= 10727 10450
= 10726 1
+ 4958 10432
+ 9091 216
= 10731 10467
spec 10459 51 10460
spec 10732 9115 10733
+ 4958 10670
+ 9091 10673
= 10736 10452
refl 10735
law 10738
subst 10737 10670 10432 10671 10739
+ 10706 1
+ 9091 10484
= 10741 10742
+ 9116 5
+ 10744 1
= 10745 10455
all 10746
spec 23 4958 1623
spec 10747 9115 10748
spec 10743 51 10749
subst 10729 10735 10730 10740 10750
subst 10729 10730 10710 10734 10751
refl 10725
law 10753
subst 10728 10724 10710 10752 10754
+ 10707 1
+ 10441 10741
= 10756 10757
+ 10715 5
+ 10759 1
= 10760 10716
all 10761
spec 23 10424 1623
spec 10762 10425 10763
spec 10758 51 10764
subst 10709 10725 10711 10755 10765
subst 10709 10711 10427 10723 10766
s 10426
= 1 10708
+ 10426 0
s 10770
+ 10707 0
s 10772
= 10773 193
add0 10426
law 10775
refl 10771
law 10777
subst 10774 10770 10426 10776 10778
addS 10426 0
law 10780
subst 10709 10771 10768 10779 10781
refl 10705
law 10783
subst 10769 10705 10768 10782 10784
= 10420 193
= 10419 1
* 1 9115
+ 10788 5
+ 1 10789
* 17 10790
* 5 9093
+ 10792 17
+ 5 10793
* 112 10794
= 10795 1
* 17 10789
+ 70 10797
* 112 10793
+ 148 10799
= 10800 1
+ 4958 10797
+ 9091 10799
= 10803 10452
= 10799 1
* 17 10788
+ 10806 69
* 112 10792
+ 10808 348
= 10809 1
+ 10424 69
+ 10441 348
= 10812 10450
refl 10811
law 10814
subst 10813 69 9115 10693 10815
+ 1 348
= 10809 10817
= 10808 1
* 17 9115
* 1 10820
* 5 9804
= 10822 59
= 9804 1
* 9115 17
spec 10558 17 10559
* 69 17
= 9810 9604
refl 10827
law 10829
subst 10828 69 9115 10693 10830
= 1 9810
* 348 1
* 112 70
= 10833 10834
spec 9350 5 9351
spec 10835 17 10836
subst 10832 10827 10820 10837 10830
subst 10824 10827 10825 10831 10838
subst 10824 10825 10423 10826 10839
refl 10821
law 10841
subst 10823 10820 10423 10840 10842
* 4958 9115
spec 10536 9115 10537
* 70 9115
* 148 9093
= 10847 9094
refl 10846
law 10849
subst 10848 70 4958 10544 10850
= 1 10847
spec 10519 9115 10549
subst 10852 10846 10806 10853 10850
subst 10819 10846 10844 10851 10854
subst 10819 10844 10821 10845 10855
subst 10819 10821 10424 10843 10856
refl 10807
law 10858
subst 10818 10806 10424 10857 10859
subst 10810 10811 10439 10816 10860
+ 10792 1
* 112 10862
+ 10808 238
= 10863 10864
spec 9317 10788 9318
spec 10865 5 10866
subst 10805 10807 10439 10861 10867
refl 10802
law 10869
subst 10804 10797 10439 10868 10870
+ 1 10799
= 10800 10872
refl 10798
law 10874
subst 10873 70 4958 10544 10875
subst 10801 10802 10445 10871 10876
spec 9317 1 9318
spec 8482 10789 10878
subst 10796 10798 10445 10877 10879
subst 10796 10445 10426 10462 10880
= 10419 238
= 10418 1
+ 10789 1
+ 10793 5
= 10885 1
+ 10788 13
+ 10792 8
+ 5 10862
= 10888 10889
* 17 9118
+ 10891 8
+ 10891 1
+ 5 10893
= 10892 10894
all 10895
spec 34 10788 1623
spec 10896 1 10897
spec 10890 5 10898
+ 10788 8
+ 10792 18
= 10901 10862
refl 10900
law 10903
subst 10902 8 13 3130 10904
+ 10793 1
+ 10792 25
= 10906 10907
+ 10891 5
+ 10909 1
= 10910 10892
all 10911
spec 23 10788 1623
spec 10912 5 10913
spec 10908 1 10914
subst 10886 10900 10887 10905 10915
subst 10886 10887 10790 10899 10916
= 10418 13
= 10417 1
* 5 10433
* 17 10436
= 10921 1
+ 5 10788
spec 2144 10788 2145
* 5 4958
+ 8466 10925
* 17 9091
+ 8469 10927
= 10928 1
+ 5 10925
+ 17 10927
= 10931 25
= 10927 1
* 64 17
spec 9420 17 9421
* 59 17
* 69 112
= 10937 9604
refl 10936
law 10939
subst 10938 59 64 10512 10940
= 1 10937
spec 84 17 10522
subst 10942 10936 10925 10943 10940
subst 10933 10936 10934 10941 10944
subst 10933 10934 10788 10935 10945
refl 10930
law 10947
subst 10932 10925 10788 10946 10948
+ 1 10927
= 10928 10950
refl 10926
law 10952
subst 10951 8466 5 8492 10953
subst 10929 10930 10923 10949 10954
spec 8499 4958 8500
subst 10922 10926 10923 10955 10956
subst 10922 10923 10789 10924 10957
= 10417 70
refl 403
law 10960
subst 10959 402 10433 10663 10961
subst 10919 10920 10789 10958 10962
refl 404
law 10964
subst 10918 403 10789 10963 10965
subst 10883 10884 10790 10917 10966
refl 405
law 10968
subst 10882 404 10790 10967 10969
subst 10787 10791 10426 10881 10970
refl 406
law 10972
subst 10786 405 10426 10971 10973
subst 10421 10768 10705 10785 10974
subst 10421 10705 10427 10767 10975
subst 10421 10427 408 10704 10976
gen 10977
gen 10978
gen 10979
mp 412 10415 10980
intro 10981
* 1131 5
* 3489 1
s 10984
= 10983 10985
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
= 58 364
imp 10993 89
all 10994
spec 6640 193 1623
spec 220 1 1623
mp 220 10996 10997
= 113 127
imp 10999 89
all 11000
imp 11001 89
imp 635 186
imp 1206 11003
spec 10082 17 10083
spec 11004 112 11005
+ 193 5
= 11007 17
spec 421 5 1623
= 2129 1
= 1 2018
subst 11011 7 5671 5730 5728
+ 216 5
spec 2094 1 2095
spec 2093 5 11014
= 2129 42
refl 11007
law 11017
subst 11016 193 216 5938 11018
subst 11010 11013 5671 11015 11019
subst 11010 5671 7 11012 11020
subst 11010 7 17 1623 11021
mp 11008 11009 11022
intro 11023
mp 423 11006 11024
mp 11002 11025 1623
mp 1660 10998 11026
* 1445 5
s 10340
= 11028 11029
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
* 1131 1
* 1130 1130
* 1130 11038
s 11039
= 11037 11040
imp 11041 89
all 11042
= 216 1130
imp 11044 89
all 11045
imp 11046 89
spec 346 380 1623
= 216 568
imp 11049 89
all 11050
imp 11051 89
imp 229 11052
imp 8027 11053
spec 236 168 1623
spec 11054 364 11055
mp 8023 11056 8058
mp 6684 11057 1623
mp 11047 11048 11058
* 1097 5
s 10325
= 11060 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
* 561 17
* 561 1444
* 11069 11070
+ 11071 5
* 1445 11072
= 11073 11029
imp 11074 89
all 11075
imp 11076 89
* 283 5
* 283 1130
* 11078 11079
+ 11080 1
spec 11066 11081 1623
* 1131 11081
* 3489 11080
s 11084
= 11083 11085
spec 11075 11080 1623
= 11073 1
* 1131 11080
+ 11089 11037
* 1445 11071
+ 11091 11028
= 11092 1
+ 11089 11040
* 1444 1444
* 1444 11095
s 11096
+ 11091 11097
= 11098 1
* 513 11080
s 11100
+ 11089 11101
* 795 11071
s 11103
+ 11091 11104
= 11105 1
+ 1131 513
* 11107 11080
s 11108
+ 1445 795
* 11110 11071
s 11111
* 1 11071
s 11113
= 11112 11114
= 1 3700
= 3700 1
+ 283 168
* 11118 512
s 11119
+ 561 283
* 11121 519
s 11122
= 11123 1
+ 1130 513
s 11125
= 1 11110
+ 1445 1
+ 1444 1
s 11129
= 11128 11130
spec 11 1130 1623
spec 11131 513 11132
refl 11107
law 11134
subst 11127 11107 11126 11133 11135
= 11123 193
* 11121 1
+ 571 288
= 11138 11139
+ 563 5
* 11141 1
+ 7299 59
= 11142 11143
all 11144
spec 80 283 1623
spec 11145 168 11146
spec 11140 512 11147
refl 11120
law 11149
subst 11137 11119 11125 11148 11150
subst 11124 11126 11107 11136 11151
* 1 519
s 11153
= 3700 11154
s 2025
= 1 11121
addS 283 17
law 11158
refl 11118
law 11160
subst 11157 11118 11156 11159 11161
= 563 193
+ 561 112
= 1 11164
refl 2025
law 11166
subst 11165 2025 127 1623 11167
refl 561
law 11169
subst 11163 127 2025 11168 11170
subst 8639 11156 11118 11162 11171
refl 3489
law 11173
subst 11155 561 11118 11172 11174
subst 11117 11120 11107 11152 11175
subst 11116 3489 11107 11176 11174
refl 11109
law 11178
subst 11115 11107 3489 11177 11179
+ 11089 11100
s 11181
+ 11091 11103
s 11183
= 11184 193
= 1 11111
* 11110 1
* 1445 1
* 795 1
+ 11188 11189
= 11187 11190
+ 1097 5
* 11192 1
* 1097 1
+ 11194 59
= 11193 11195
all 11196
spec 80 1131 1623
spec 11197 513 11198
spec 11191 11080 11199
refl 11108
law 11201
subst 11186 11108 11181 11200 11202
refl 11182
law 11204
subst 11185 11181 11108 11203 11205
addS 11089 11100
law 11207
subst 11106 11182 11109 11206 11208
subst 11106 11109 11085 11180 11209
+ 11091 193
= 11098 11211
= 1 11103
= 11103 1
* 168 11078
* 512 11079
* 11215 11216
* 519 11070
* 1 11218
= 11219 11096
* 283 11069
= 1 11221
= 11221 1
* 168 5
* 283 11224
* 283 17
* 561 11226
= 11227 571
refl 11225
law 11229
subst 11228 11224 512 1623 11230
+ 10792 9091
+ 9115 11232
+ 5 11233
= 1 11227
= 11227 1
+ 5 9115
* 2078 11237
* 8615 9098
= 11239 1
+ 11237 11232
+ 9098 1
+ 17 10484
= 11242 11243
spec 2063 9115 2064
spec 11244 11232 11245
* 51 11237
* 112 11237
+ 11247 11248
* 51 9098
* 127 9098
+ 11250 11251
= 11252 1
+ 11237 11248
+ 9098 11251
= 11255 11242
= 11251 1
+ 9091 10792
+ 1 9116
= 10456 11259
spec 15 9091 1623
spec 11260 10792 11261
* 112 9115
+ 148 11263
* 127 9093
+ 146 11265
= 11266 1
+ 9091 11263
+ 9116 11265
= 11269 10456
= 11265 1
* 5 348
* 17 9086
= 11273 70
refl 11272
law 11275
subst 11274 348 9093 9509 11276
* 9091 17
* 9116 1
* 17 8962
= 11279 11280
spec 10520 112 10521
spec 11281 17 11282
* 148 17
* 146 112
= 11285 9604
refl 11284
law 11287
subst 11286 148 9091 9845 11288
= 1 11285
* 146 1
* 127 70
= 11291 11292
spec 9820 5 9821
spec 11293 17 11294
subst 11290 11284 11263 11295 11288
subst 11271 11284 11278 11289 11296
subst 11271 11278 11272 11283 11297
subst 11271 11272 10792 11277 11298
refl 11268
law 11300
subst 11270 11263 10792 11299 11301
+ 1 11265
= 11266 11303
refl 11264
law 11305
subst 11304 148 9091 9845 11306
subst 11267 11268 11258 11302 11307
* 127 25
+ 146 8962
= 11309 11310
* 364 8
+ 8964 8630
= 11312 11313
all 11314
spec 74 112 1623
spec 11315 5 11316
spec 11311 9115 11317
subst 11257 11264 11258 11308 11318
subst 11257 11258 11232 11262 11319
refl 11254
law 11321
subst 11256 11248 11232 11320 11322
+ 1 11251
= 11252 11324
= 11250 1
* 51 9115
+ 4930 11327
+ 732 9891
= 11329 1
+ 5 11327
+ 17 9891
= 11332 25
spec 56 9115 1623
refl 11331
law 11335
subst 11333 11327 9115 11334 11336
+ 1 9891
= 11329 11338
refl 11328
law 11340
subst 11339 4930 5 4937 11341
subst 11330 11331 11237 11337 11342
spec 9911 9115 9917
subst 11326 11328 11237 11343 11344
refl 11249
law 11346
subst 11325 11247 11237 11345 11347
subst 11253 11254 11241 11323 11348
spec 10007 11237 10008
subst 11240 11249 11241 11349 11350
subst 11240 11241 11234 11246 11351
* 2078 11224
* 8615 11226
= 11354 10005
= 11226 1
* 2035 5
* 2078 17
= 11358 1
+ 4930 69
+ 732 348
= 11361 1
+ 5 69
+ 17 348
= 11364 25
refl 11363
law 11366
subst 11365 69 9115 10693 11367
= 11361 10817
refl 11360
law 11370
subst 11369 4930 5 4937 11371
subst 11362 11363 11237 11368 11372
= 9986 9989
spec 4953 17 4954
spec 11374 5 11375
subst 11359 11360 11237 11373 11376
= 11226 4958
refl 11224
law 11379
subst 11378 168 2035 2119 11380
subst 11356 11357 11237 11377 11381
refl 11353
law 11383
subst 11355 11224 11237 11382 11384
* 1 11226
= 11227 11386
subst 11387 283 2078 9481 11230
subst 11236 11353 11238 11385 11388
subst 11236 11238 11234 11352 11389
subst 11235 11225 11234 11390 11230
+ 5 9091
* 2035 11392
+ 17 9116
* 2078 11394
= 11395 1
+ 9115 10792
+ 11392 11397
+ 9093 10891
+ 11394 11399
= 11400 1
+ 9091 11397
+ 5 11402
+ 9116 11399
+ 17 11404
= 11405 25
= 11404 1
+ 9115 11258
+ 9116 10891
+ 9093 11409
= 11410 10484
refl 11408
law 11412
subst 11411 11258 11232 11262 11413
+ 9116 10484
+ 9093 10456
= 11415 11416
+ 9230 8
+ 9230 1
+ 5 11419
= 11418 11420
all 11421
spec 34 9091 1623
spec 11422 9115 11423
spec 11417 10792 11424
subst 11407 11408 11233 11414 11425
refl 11403
law 11427
subst 11406 11402 11233 11426 11428
+ 11394 1
+ 17 10456
= 11430 11431
spec 2063 9091 2064
spec 11432 11397 11433
subst 11401 11403 11234 11429 11434
* 51 11392
* 17 11392
+ 11436 11437
* 51 11394
* 112 11394
+ 11439 11440
= 11441 1
+ 11392 11437
+ 11394 11440
= 11444 11430
= 11440 1
+ 69 10927
* 112 9116
+ 348 11448
= 11449 1
+ 9115 10927
+ 9093 11448
= 11452 10484
= 11448 1
* 9115 112
spec 10558 112 10559
* 348 127
= 11457 8954
refl 10937
law 11459
subst 11458 69 9115 10693 11460
= 1 11457
spec 10835 112 10836
subst 11462 10937 10927 11463 11460
subst 11454 10937 11455 11461 11464
subst 11454 11455 10792 11456 11465
refl 11451
law 11467
subst 11453 10927 10792 11466 11468
+ 1 11448
= 11449 11470
refl 11447
law 11472
subst 11471 69 9115 10693 11473
subst 11450 11451 11397 11469 11474
* 112 25
+ 348 238
= 11476 11477
spec 9317 5 9318
spec 11478 9091 11479
subst 11446 11447 11397 11475 11480
refl 11443
law 11482
subst 11445 11437 11397 11481 11483
+ 1 11440
= 11441 11485
= 11439 1
+ 4930 10595
* 51 9116
+ 732 11489
= 11490 1
+ 5 10595
+ 17 11489
= 11493 25
spec 56 9091 1623
refl 11492
law 11496
subst 11494 10595 9091 11495 11497
+ 1 11489
= 11490 11499
refl 11488
law 11501
subst 11500 4930 5 4937 11502
subst 11491 11492 11392 11498 11503
spec 9911 9091 9917
subst 11487 11488 11392 11504 11505
refl 11438
law 11507
subst 11486 11436 11392 11506 11508
subst 11442 11443 11398 11484 11509
spec 11374 11392 11375
subst 11396 11438 11398 11510 11511
subst 11396 11398 11234 11435 11512
* 2035 11078
* 2078 11069
= 11515 9986
= 11069 1
* 2078 5
* 8615 17
= 11519 1
+ 4930 148
+ 732 146
= 11522 1
+ 5 148
+ 17 146
= 11525 25
refl 11524
law 11527
subst 11526 148 9091 9845 11528
+ 1 146
= 11522 11530
refl 11521
law 11532
subst 11531 4930 5 4937 11533
subst 11523 11524 11392 11529 11534
spec 10007 5 10008
subst 11520 11521 11392 11535 11536
= 11069 4958
refl 11078
law 11539
subst 11538 283 2078 9481 11540
subst 11517 11518 11392 11537 11541
refl 11514
law 11543
subst 11516 11078 11392 11542 11544
* 1 11069
= 11221 11546
refl 11215
law 11548
subst 11547 168 2035 2119 11549
subst 11223 11514 11393 11545 11550
subst 11223 11393 11234 11513 11551
subst 11223 11234 11225 11391 11552
subst 11223 11225 1130 11231 11553
subst 11222 11215 1130 11554 11549
* 1444 1
= 11556 11096
= 1 11218
= 11218 1
* 512 283
* 11560 1130
* 519 561
* 11562 1444
* 1 1444
= 11563 11564
* 519 1
= 11566 11153
spec 66 512 1623
spec 11567 283 11568
refl 11561
law 11570
subst 11565 11560 1130 11569 11571
= 1 11563
* 11562 1
* 519 571
= 11574 11575
* 690 5
* 11577 1
* 690 59
= 11578 11579
all 11580
spec 86 512 1623
spec 11581 283 11582
spec 11576 1130 11583
subst 11573 11561 11216 11584 11571
subst 11559 11561 11038 11572 11585
refl 11216
law 11587
subst 11558 11216 11038 11586 11588
refl 11039
law 11590
subst 11557 11038 11216 11589 11591
subst 11220 1130 11215 11555 11592
* 11069 1
* 795 11594
* 11221 11566
= 11595 11596
* 1835 59
* 690 1
* 568 11599
= 11598 11600
all 11601
* 7295 59
* 6027 70
= 11603 11604
all 11605
all 11606
spec 354 168 1623
spec 11607 512 11608
spec 11602 11078 11609
spec 11597 11079 11610
subst 11214 11217 11039 11593 11611
refl 11100
law 11613
subst 11213 11100 11039 11612 11614
refl 11094
law 11616
subst 11212 11039 11100 11615 11617
subst 11099 11102 11085 11210 11618
+ 11091 1
= 11092 11620
refl 11090
law 11622
subst 11621 11037 11040 1623 11623
subst 11093 11094 11085 11619 11624
+ 11071 1
* 1445 11626
+ 11091 11188
= 11627 11628
* 1097 8
+ 11060 11194
= 11630 11631
all 11632
spec 74 1131 1623
spec 11633 11080 11634
spec 11629 1 11635
subst 11088 11090 11085 11625 11636
mp 11086 11087 11637
intro 11638
mp 11077 11082 11639
intro 11640
mp 11068 1623 11641
intro 11642
gen 11643
mp 11043 11059 11644
intro 11645
dne 11646
mp 11036 1623 11647
intro 11648
gen 11649
mp 10995 11027 11650
intro 11651
dne 11652
mp 10992 1623 11653
intro 11654
gen 11655
mp 378 1623 11656
intro 11657
dne 11658
intro 11659
intro 11660
intro 11661
intro 11662
gen 11663
gen 11664
gen 11665
gen 11666
mp 401 10982 11667
intro 11668
* 9086 69
= 11670 1
* 112 83
* 112 69
* 127 11673
= 11674 1
* 112 9419
* 146 148
= 1 11677
spec 11293 70 11294
refl 350
law 11680
subst 11678 350 11676 11679 11681
= 11674 8962
= 11673 1
* 17 148
= 1 11685
= 11685 1
= 11685 70
refl 9419
law 11689
subst 11688 70 4958 10544 11690
subst 11687 10925 10788 10946 11691
subst 11686 9419 10788 11692 11690
* 17 64
= 11263 1
* 1 69
= 11272 59
refl 11696
law 11698
subst 11697 69 9115 10693 11699
* 4958 5
spec 10536 5 10537
* 70 5
= 11284 4958
refl 11703
law 11705
subst 11704 70 4958 10544 11706
= 1 11284
spec 10519 5 10549
subst 11708 11703 11694 11709 11706
subst 11695 11703 11701 11707 11710
subst 11695 11701 11696 11702 11711
subst 11695 11696 10788 11700 11712
= 11673 238
refl 83
law 11715
subst 11714 59 64 10512 11716
subst 11684 11694 10788 11713 11717
subst 11684 10788 9419 11693 11718
refl 11672
law 11720
subst 11683 83 9419 11719 11721
subst 11675 11676 350 11682 11722
spec 9819 59 9822
subst 11671 11672 350 11723 11724
gen 11725
gen 11726
gen 11727
gen 11728
mp 355 11669 11729
intro 11730
spec 337 1 1623
mp 229 11732 1623
* 168 1
* 17 10422
s 11735
= 11734 11736
imp 11737 89
all 11738
imp 11739 89
s 59
* 6 11741
= 11742 341
spec 11738 11741 1623
s 64
* 193 11745
* 1 1
* 1 11747
s 11748
= 11746 11749
subst 4918 5 193 1623 4920
* 6 5
s 11752
* 839 11753
= 11754 1
+ 11747 11748
+ 11747 11756
+ 11747 11757
+ 1 11758
+ 1 11759
+ 1 11760
+ 51 11761
+ 51 11762
* 193 193
* 193 11764
s 11765
* 6 6
* 6 11767
s 11768
= 1 11769
= 11769 1
+ 11762 51
+ 339 340
+ 339 11773
+ 339 11774
+ 5 11775
+ 5 11776
+ 5 11777
+ 51 11778
+ 11779 51
= 11780 1
+ 11761 51
+ 51 11782
+ 11778 51
+ 51 11784
= 11785 216
= 11784 1
+ 51 11760
+ 1 11788
spec 5678 11760 5680
+ 11760 51
+ 1 11791
+ 11777 51
+ 5 11793
= 11794 8
= 11793 1
+ 51 11759
+ 1 11797
spec 5678 11759 5680
+ 11759 51
+ 1 11800
+ 11776 51
+ 5 11802
= 11803 8
= 11802 1
+ 51 11758
+ 1 11806
spec 5678 11758 5680
+ 11758 51
+ 1 11809
+ 11775 51
+ 5 11811
= 11812 8
= 11811 1
+ 51 11757
+ 11747 11815
+ 339 216
+ 339 1
+ 51 11818
= 11817 11819
+ 10422 8
+ 10422 1
+ 5 11822
= 11821 11823
all 11824
spec 34 11747 1623
spec 11825 51 11826
spec 11820 11757 11827
+ 11757 51
+ 11747 11829
+ 11774 51
+ 339 11831
= 11832 11818
= 11831 1
+ 51 11756
+ 11747 11835
spec 11820 11756 11827
+ 11756 51
+ 11747 11838
+ 11773 51
+ 339 11840
= 11841 11818
= 11840 1
+ 51 11748
+ 11747 11844
spec 11820 11748 11827
+ 11748 51
+ 11747 11847
+ 340 51
+ 339 11849
= 11850 11818
+ 340 1
+ 1 340
= 11852 11853
spec 15 11748 1623
spec 11854 51 11855
refl 11848
law 11857
subst 11851 11847 11844 11856 11858
+ 11773 1
+ 339 11852
= 11860 11861
+ 10422 5
+ 11863 1
= 11864 11821
all 11865
spec 23 11747 1623
spec 11866 11748 11867
spec 11862 51 11868
subst 11843 11848 11845 11859 11869
subst 11843 11845 11835 11846 11870
refl 11839
law 11872
subst 11842 11838 11835 11871 11873
+ 11774 1
+ 339 11860
= 11875 11876
spec 11866 11756 11867
spec 11877 51 11878
subst 11834 11839 11836 11874 11879
subst 11834 11836 11815 11837 11880
refl 11830
law 11882
subst 11833 11829 11815 11881 11883
+ 11775 1
+ 339 11875
= 11885 11886
spec 11866 11757 11867
spec 11887 51 11888
subst 11814 11830 11816 11884 11889
subst 11814 11816 11806 11828 11890
refl 11810
law 11892
subst 11813 11809 11806 11891 11893
+ 11776 1
+ 5 11885
= 11895 11896
spec 22 11758 5689
spec 11897 51 11898
subst 11805 11810 11807 11894 11899
subst 11805 11807 11797 11808 11900
refl 11801
law 11902
subst 11804 11800 11797 11901 11903
+ 11777 1
+ 5 11895
= 11905 11906
spec 22 11759 5689
spec 11907 51 11908
subst 11796 11801 11798 11904 11909
subst 11796 11798 11788 11799 11910
refl 11792
law 11912
subst 11795 11791 11788 11911 11913
+ 11778 1
+ 5 11905
= 11915 11916
spec 22 11760 5689
spec 11917 51 11918
subst 11787 11792 11789 11914 11919
subst 11787 11789 11762 11790 11920
refl 11783
law 11922
subst 11786 11782 11762 11921 11923
+ 11779 1
+ 51 11915
= 11925 11926
spec 2094 11761 2095
spec 11927 51 11928
subst 11781 11783 11763 11924 11929
s 11762
= 1 11780
+ 11762 0
s 11933
+ 11779 0
s 11935
= 11936 193
add0 11762
law 11938
refl 11934
law 11940
subst 11937 11933 11762 11939 11941
addS 11762 0
law 11943
subst 11781 11934 11931 11942 11944
refl 11772
law 11946
subst 11932 11772 11931 11945 11947
= 11769 193
= 11768 1
+ 1 11747
+ 1 11951
+ 51 11952
* 216 11953
+ 5 339
+ 5 11955
+ 51 11956
* 2090 11957
= 11958 1
+ 1 11757
+ 11953 11960
+ 5 11774
+ 11957 11962
= 11963 1
+ 11952 11960
+ 51 11965
+ 11956 11962
+ 51 11967
= 11968 216
= 11967 1
+ 11951 11960
+ 1 11971
+ 11955 11962
+ 5 11973
= 11974 8
= 11973 1
+ 11747 11960
+ 1 11977
+ 339 11962
+ 5 11979
= 11980 8
+ 339 8
+ 5 11818
= 11982 11983
spec 11825 1 11826
spec 11984 11757 11985
refl 11978
law 11987
subst 11981 11977 11759 11986 11988
+ 11955 1
= 11990 11983
spec 22 11747 5689
spec 11991 11960 11992
subst 11976 11978 11760 11989 11993
refl 11972
law 11995
subst 11975 11971 11760 11994 11996
+ 11956 1
+ 5 11990
= 11998 11999
spec 22 11951 5689
spec 12000 11960 12001
subst 11970 11972 11761 11997 12002
refl 11966
law 12004
subst 11969 11965 11761 12003 12005
+ 11957 1
+ 51 11998
= 12007 12008
spec 2094 11952 2095
spec 12009 11960 12010
subst 11964 11966 11762 12006 12011
* 51 11953
* 1 11953
+ 12013 12014
* 51 11957
* 5 11957
+ 12016 12017
= 12018 1
+ 11953 12014
+ 11957 12017
= 12021 12007
= 12017 1
* 1 11952
+ 52 12024
* 5 11956
+ 8466 12026
= 12027 1
+ 1 12024
+ 5 12026
= 12030 8
= 12026 1
* 1 11951
+ 11747 12033
* 5 11955
+ 339 12035
= 12036 11818
* 5 8
+ 339 59
= 12038 12039
spec 73 1 8520
spec 12040 11747 12041
refl 12034
law 12043
subst 12037 12033 11756 12042 12044
spec 12040 11951 12041
subst 12032 12034 11757 12045 12046
refl 12029
law 12048
subst 12031 12024 11757 12047 12049
+ 1 12026
= 12027 12051
refl 12025
law 12053
subst 12052 52 1 8528 12054
subst 12028 12029 11960 12050 12055
spec 8535 11952 8536
subst 12023 12025 11960 12056 12057
refl 12020
law 12059
subst 12022 12014 11960 12058 12060
+ 1 12017
= 12018 12062
= 12016 1
* 51 11952
+ 10592 12065
* 51 11956
+ 10592 12067
= 12068 1
+ 51 12065
+ 51 12067
= 12071 216
= 12067 1
* 51 11951
+ 55 12074
* 51 11955
+ 4930 12076
= 12077 1
+ 1 12074
+ 5 12076
= 12080 8
= 12076 1
* 51 11747
+ 55 12083
* 51 339
+ 4930 12085
= 12086 1
+ 1 12083
+ 5 12085
= 12089 8
spec 56 11747 1623
refl 12088
law 12092
subst 12090 12083 11747 12091 12093
+ 1 12085
= 12086 12095
refl 12084
law 12097
subst 12096 55 1 9021 12098
subst 12087 12088 11951 12094 12099
spec 9915 1 9916
spec 9914 11747 12101
subst 12082 12084 11951 12100 12102
refl 12079
law 12104
subst 12081 12074 11951 12103 12105
+ 1 12076
= 12077 12107
refl 12075
law 12109
subst 12108 55 1 9021 12110
subst 12078 12079 11952 12106 12111
spec 9914 11951 12101
subst 12073 12075 11952 12112 12113
refl 12070
law 12115
subst 12072 12065 11952 12114 12116
+ 1 12067
= 12068 12118
refl 12066
law 12120
subst 12119 10592 51 10607 12121
subst 12069 12070 11953 12117 12122
spec 10614 11952 10615
subst 12064 12066 11953 12123 12124
refl 12015
law 12126
subst 12063 12013 11953 12125 12127
subst 12019 12020 11961 12061 12128
spec 4953 1 4954
spec 4952 11953 12130
subst 11959 12015 11961 12129 12131
subst 11959 11961 11762 12012 12132
* 216 11764
* 2090 11767
= 12135 4950
= 11767 1
* 216 216
* 2090 2090
= 12139 1
+ 216 11951
spec 2093 11951 11014
* 1 216
+ 10612 12143
* 51 2090
* 5 2090
+ 12145 12146
= 12147 1
+ 216 12143
+ 2090 12146
= 12150 2091
= 12146 1
+ 52 11747
+ 8466 339
+ 1 339
= 12154 12155
refl 12153
law 12157
subst 12156 52 1 8528 12158
spec 8535 1 8536
subst 12152 12153 11951 12159 12160
refl 12149
law 12162
subst 12151 12143 11951 12161 12163
+ 1 12146
= 12147 12165
= 12145 1
+ 10592 4930
= 12168 1
+ 51 55
+ 51 4930
= 12171 216
refl 12170
law 12173
subst 12172 55 1 9021 12174
+ 1 4930
= 12168 12176
refl 10613
law 12178
subst 12177 10592 51 10607 12179
subst 12169 12170 216 12175 12180
spec 10614 1 10615
subst 12167 10613 216 12181 12182
refl 12144
law 12184
subst 12166 10612 216 12183 12185
subst 12148 12149 12141 12164 12186
spec 4952 216 12130
subst 12140 12144 12141 12187 12188
subst 12140 12141 11953 12142 12189
* 216 193
* 2090 6
= 12192 4950
refl 12191
law 12194
subst 12193 193 216 5938 12195
* 1 6
= 11767 12197
refl 11764
law 12199
subst 12198 193 216 5938 12200
subst 12137 12191 12138 12196 12201
subst 12137 12138 11953 12190 12202
refl 12134
law 12204
subst 12136 11764 11953 12203 12205
* 1 11767
= 11768 12207
refl 11765
law 12209
subst 12208 193 216 5938 12210
subst 11950 12134 11954 12206 12211
subst 11950 11954 11762 12133 12212
refl 11766
law 12214
subst 11949 11765 11762 12213 12215
subst 11771 11931 11772 11948 12216
subst 11771 11772 11763 11930 12217
subst 11770 11766 11763 12218 12215
+ 51 216
+ 51 11951
* 12220 12221
+ 51 2090
+ 51 11955
* 12223 12224
= 12225 1
+ 1 11960
+ 51 12227
+ 12221 12228
+ 5 11962
+ 51 12230
+ 12224 12231
= 12232 1
+ 11951 12228
+ 51 12234
+ 11955 12231
+ 51 12236
= 12237 216
= 12236 1
+ 11747 12228
+ 1 12240
+ 339 12231
+ 5 12242
= 12243 8
= 12242 1
+ 11747 12227
+ 51 12246
+ 339 12230
+ 51 12248
= 12249 216
= 12248 1
spec 11984 11960 11985
subst 12251 11978 11760 11989 12252
refl 12247
law 12254
subst 12250 12246 11760 12253 12255
spec 11820 12227 11827
subst 12245 12247 11788 12256 12257
refl 12241
law 12259
subst 12244 12240 11788 12258 12260
spec 11991 12228 11992
subst 12239 12241 11789 12261 12262
subst 12239 11789 11762 11790 12263
refl 12235
law 12265
subst 12238 12234 11762 12264 12266
+ 12224 1
+ 51 11990
= 12268 12269
spec 2094 11951 2095
spec 12270 12228 12271
subst 12233 12235 11763 12267 12272
* 51 12221
* 216 12221
+ 12274 12275
* 51 12224
* 2090 12224
+ 12277 12278
= 12279 1
+ 12221 12275
+ 12224 12278
= 12282 12268
= 12278 1
+ 1 11756
+ 12221 12285
+ 5 11773
+ 12224 12287
= 12288 1
+ 11951 12285
+ 51 12290
+ 11955 12287
+ 51 12292
= 12293 216
= 12292 1
+ 11747 12285
+ 1 12296
+ 339 12287
+ 5 12298
= 12299 8
spec 11984 11756 11985
refl 12297
law 12302
subst 12300 12296 11960 12301 12303
spec 11991 12285 11992
subst 12295 12297 12227 12304 12305
refl 12291
law 12307
subst 12294 12290 12227 12306 12308
spec 12270 12285 12271
subst 12289 12291 12228 12309 12310
* 1 12221
+ 12274 12312
* 5 12224
+ 12277 12314
= 12315 1
+ 12221 12312
+ 12224 12314
= 12318 12268
= 12314 1
+ 52 12033
+ 8466 12035
= 12322 1
+ 1 12033
+ 5 12035
= 12325 8
refl 12324
law 12327
subst 12326 12033 11756 12042 12328
+ 1 12035
= 12322 12330
refl 12321
law 12332
subst 12331 52 1 8528 12333
subst 12323 12324 12285 12329 12334
spec 8535 11951 8536
subst 12320 12321 12285 12335 12336
refl 12317
law 12338
subst 12319 12312 12285 12337 12339
+ 1 12314
= 12315 12341
= 12277 1
+ 10592 12074
+ 10592 12076
= 12345 1
+ 51 12074
+ 51 12076
= 12348 216
refl 12347
law 12350
subst 12349 12074 11951 12103 12351
= 12345 12107
refl 12344
law 12354
subst 12353 10592 51 10607 12355
subst 12346 12347 12221 12352 12356
spec 10614 11951 10615
subst 12343 12344 12221 12357 12358
refl 12313
law 12360
subst 12342 12274 12221 12359 12361
subst 12316 12317 12286 12340 12362
spec 4952 12221 12130
subst 12284 12313 12286 12363 12364
subst 12284 12286 12228 12311 12365
refl 12281
law 12367
subst 12283 12275 12228 12366 12368
+ 1 12278
= 12279 12370
refl 12276
law 12372
subst 12371 12274 12221 12359 12373
subst 12280 12281 12229 12369 12374
* 12223 1
+ 55 4950
= 12376 12377
spec 4953 216 4954
spec 12378 12221 12379
subst 12226 12276 12229 12375 12380
subst 12226 12229 11763 12273 12381
* 193 1
s 12383
* 12220 12384
* 12223 11753
= 12386 12376
= 11753 1
+ 11951 51
+ 11955 51
= 12390 1
+ 51 11747
+ 1 12392
spec 5678 11747 5680
+ 11747 51
+ 1 12395
+ 339 51
+ 5 12397
= 12398 8
= 11818 12155
spec 15 11747 1623
spec 12400 51 12401
refl 12396
law 12403
subst 12399 12395 12392 12402 12404
spec 11991 51 11992
subst 12391 12396 12393 12405 12406
subst 12391 12393 12221 12394 12407
s 11951
= 1 12390
+ 11951 0
s 12411
+ 11955 0
s 12413
= 12414 193
add0 11951
law 12416
refl 12412
law 12418
subst 12415 12411 11951 12417 12419
addS 11951 0
law 12421
subst 12391 12412 12409 12420 12422
refl 12389
law 12424
subst 12410 12389 12409 12423 12425
= 11753 193
= 11752 1
* 216 1
* 2090 5
= 12430 1
+ 55 11747
+ 4930 339
= 12433 12155
refl 12432
law 12435
subst 12434 55 1 9021 12436
spec 4952 1 12130
subst 12431 12432 11951 12437 12438
= 11752 64
refl 12383
law 12441
subst 12440 193 216 5938 12442
subst 12428 12429 11951 12439 12443
refl 12384
law 12445
subst 12427 12383 11951 12444 12446
subst 12388 12409 12389 12426 12447
subst 12388 12389 12221 12408 12448
refl 12385
law 12450
subst 12387 12384 12221 12449 12451
* 1 11753
= 11754 12453
s 193
= 839 1
+ 216 51
+ 2090 51
= 12458 1
+ 51 2069
+ 51 2143
= 12461 216
refl 12460
law 12463
subst 12462 2069 216 5921 12464
spec 2093 51 11014
subst 12459 12460 12220 12465 12466
s 216
= 1 12458
+ 216 0
s 12470
+ 2090 0
s 12472
= 12473 193
add0 216
law 12475
refl 12471
law 12477
subst 12474 12470 216 12476 12478
addS 216 0
law 12480
subst 12459 12471 12468 12479 12481
refl 12457
law 12483
subst 12469 12457 12468 12482 12484
= 839 193
refl 12455
law 12487
subst 12486 193 216 5938 12488
subst 12456 12468 12457 12485 12489
subst 12456 12457 12220 12467 12490
* 12455 12384
refl 12492
law 12493
subst 12454 12455 12220 12491 12494
subst 11755 12385 12222 12452 12495
subst 11755 12222 11763 12382 12496
subst 11755 11763 11766 12219 12497
subst 11750 193 5 11751 12498
mp 11743 11744 12499
intro 12500
mp 11740 1623 12501
intro 12502
gen 12503
mp 196 11733 12504
intro 12505
dne 12506
intro 12507
gen 12508
mp 347 11731 12509
intro 12510
spec 198 1 1623
imp 229 3469
spec 189 0 1623
spec 12513 1 12514
mp 229 12515 1623
subst 1701 1 0 1623 1786
mp 3468 12516 12517
intro 12518
mp 192 12512 12519
intro 12520
gen 12521
mp 338 12511 12522
intro 12523
imp 316 89
all 12525
= 7108 17
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 616 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
* 193 5
spec 300 12537 1623
spec 12536 17 12538
imp 624 89
all 12540
imp 12541 89
spec 12540 1 1623
imp 7115 624
* 381 1
+ 12545 5
= 12546 512
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 6189 12551
imp 12552 89
imp 12553 6550
all 12554
= 309 519
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 307 12560
imp 12561 89
= 519 318
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
imp 307 12567
imp 12568 89
imp 12562 12569
all 12570
all 12571
spec 329 112 1623
spec 12572 17 12573
spec 12555 5 12574
spec 12544 1 12575
mp 316 12576 1623
mp 325 12543 12577
intro 12578
mp 12542 1623 12579
intro 12580
gen 12581
mp 12526 12539 12582
intro 12583
dne 12584
gen 12585
gen 12586
gen 12587
mp 336 12524 12588
intro 12589
mp 315 1623 7238
intro 12591
dne 12592
mp 307 1623 12593
mp 313 1623 1623
intro 12595
intro 12596
mp 315 1623 12597
intro 12598
dne 12599
spec 464 1 1623
= 1 7251
subst 12602 309 127 1623 7259
subst 2310 309 318 7260 12603
mp 319 12601 12604
intro 12605
mp 466 1623 12606
intro 12607
gen 12608
mp 312 12600 12609
intro 12610
dne 12611
mp 322 12594 12612
intro 12613
intro 12614
gen 12615
gen 12616
gen 12617
gen 12618
mp 330 12590 12619
intro 12620
= 289 168
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
imp 287 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 299 12631
all 12632
= 7 168
imp 12634 89
all 12635
imp 12636 89
+ 11734 5
= 12638 0
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
imp 12637 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
ind 299
+ 58 0
= 12650 0
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 220 12655
imp 12656 89
spec 12646 0 1623
mp 220 1623 10997
* 193 0
+ 12660 0
= 12661 0
spec 12652 0 1623
* 6 0
+ 12664 0
= 12665 1
mul0 193
law 12667
add0 12660
law 12669
subst 12666 12660 0 12668 12670
mp 12662 12663 12671
intro 12672
mp 12654 12659 12673
intro 12674
mp 12657 12658 12675
intro 12676
mp 12648 12649 12677
+ 571 5
= 12679 283
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 10104 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
mp 293 1623 1623
intro 12690
intro 12691
mp 295 1623 12692
intro 12693
dne 12694
+ 7299 5
= 12696 561
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
imp 10190 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
= 6 283
imp 12707 89
= 881 561
imp 12709 89
all 12710
imp 12711 89
+ 571 168
= 12713 283
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 12712 12718
imp 12719 89
spec 12704 6 1623
imp 2142 89
= 3555 5
imp 12723 89
all 12724
imp 12725 89
imp 12722 12726
imp 1568 12727
spec 210 6 1623
spec 12728 283 12729
mp 6518 12730 1623
mp 12708 12731 1623
mp 12712 1623 12732
+ 288 6
= 12734 168
spec 12715 1 1623
+ 568 168
= 12737 1
s 289
s 7282
= 12740 193
refl 12739
law 12742
subst 12741 289 17 1623 12743
addS 288 5
law 12745
subst 12738 12739 168 12744 12746
mp 12735 12736 12747
intro 12748
mp 12717 12733 12749
intro 12750
mp 12720 12721 12751
intro 12752
mp 12706 1623 12753
intro 12754
+ 571 0
= 12756 283
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 8027 12761
imp 12762 89
spec 12704 0 1623
spec 220 112 1623
mp 8027 1623 12765
* 283 193
+ 12767 0
= 12768 168
spec 12758 193 1623
+ 7726 0
= 12771 1
+ 288 283
= 7570 1
+ 64 1
+ 64 168
= 12775 12776
= 1 561
= 1 168
refl 6
law 12780
subst 12779 6 283 1623 12781
refl 283
law 12783
subst 12778 283 6 12782 12784
+ 58 6
refl 12786
law 12787
subst 12777 6 283 12785 12788
subst 12774 12734 168 12747 12789
mulS 283 1
law 12791
add0 12767
law 12793
subst 12772 12767 12773 12792 12794
subst 12772 12773 168 12790 12795
mp 12769 12770 12796
intro 12797
mp 12760 12766 12798
intro 12799
mp 12763 12764 12800
intro 12801
mp 12706 1623 12802
intro 12803
mp 12708 12755 12804
intro 12805
dne 12806
mp 12706 1623 12807
intro 12808
gen 12809
mp 292 12695 12810
intro 12811
dne 12812
intro 12813
mp 295 1623 7459
intro 12815
dne 12816
mp 287 12814 12817
mp 12689 1623 12818
intro 12819
gen 12820
mp 298 1623 12821
intro 12822
dne 12823
intro 12824
gen 12825
mp 12633 12678 12826
gen 12827
mp 301 12621 12828
intro 12829
= 8 283
imp 12831 89
all 12832
imp 12833 89
imp 12834 268
imp 229 12835
all 12836
imp 12837 272
imp 12838 89
imp 12839 89
imp 229 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 280 12845
all 12846
imp 4209 268
imp 229 12848
all 12849
imp 12850 200
imp 12851 89
imp 12852 89
imp 229 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
ind 280
= 59 168
imp 12860 89
all 12861
imp 12862 89
imp 4209 12863
imp 229 12864
all 12865
imp 102 89
imp 12866 12867
imp 12868 89
imp 12869 89
imp 220 12870
imp 12871 89
spec 12856 193 1623
spec 4140 1 4141
spec 4139 0 12874
mp 229 12875 1623
mp 4209 12876 1623
mp 4130 4131 12877
intro 12878
dne 12879
intro 12880
intro 12881
gen 12882
mp 12866 1623 12883
mp 102 12884 7090
intro 12885
mp 12869 12659 12886
intro 12887
mp 12872 12873 12888
intro 12889
mp 12858 12859 12890
= 8 561
imp 12892 89
all 12893
imp 12894 89
imp 12895 268
imp 229 12896
all 12897
imp 635 89
imp 12898 12899
imp 12900 89
imp 12901 89
imp 229 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
* 5 168
= 216 12908
imp 12909 89
all 12910
imp 12911 89
* 17 283
= 59 12913
imp 12914 89
all 12915
imp 12916 89
imp 12834 12917
imp 229 12918
all 12919
= 113 12908
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
imp 12920 12925
imp 12926 89
imp 12927 89
imp 12912 12928
imp 12929 89
spec 12905 12197 1623
= 216 168
imp 12932 89
all 12933
imp 12934 89
spec 236 1 1623
spec 235 6 12936
mp 229 12937 1623
spec 220 5 1623
mp 12935 12938 12939
mp 12912 1623 12940
imp 12779 89
= 70 112
imp 12943 89
all 12944
imp 12945 89
= 70 148
imp 12947 89
all 12948
imp 12949 89
imp 12946 12950
spec 249 1 1623
spec 248 5 12952
spec 12951 168 12953
imp 363 416
imp 229 12955
spec 12956 1 1623
mp 229 12957 1623
spec 251 17 10308
spec 209 168 7832
mp 12834 12960 1623
mp 12942 12961 1623
mp 287 12959 12962
mp 264 12958 12963
mp 268 12954 12964
mp 12917 1623 12965
intro 12966
= 64 12908
spec 12915 5 1623
= 4958 12913
subst 1701 1 168 1623 1786
* 1 283
= 288 12972
spec 66 168 1623
spec 12973 5 12974
subst 12970 168 1 12971 12975
mp 12968 12969 12976
intro 12977
mp 12917 1623 12978
intro 12979
mp 12942 12967 12980
intro 12981
dne 12982
intro 12983
intro 12984
gen 12985
mp 12920 1623 12986
= 8 12908
imp 12988 89
all 12989
imp 12990 89
spec 1981 1 1982
spec 1826 12197 12992
mp 121 12993 1623
spec 259 1 1623
spec 258 6 12995
mp 12935 12996 12939
mp 12991 12994 12997
mp 12924 12987 12998
intro 12999
mp 12927 12941 13000
intro 13001
mp 12930 12931 13002
intro 13003
intro 13004
mp 121 1623 1623
intro 13006
intro 13007
mp 273 1623 13008
intro 13009
dne 13010
mp 121 13005 13011
intro 13012
mp 271 1623 1623
intro 13014
intro 13015
mp 273 1623 13016
intro 13017
dne 13018
mp 271 13013 13019
intro 13020
mp 274 1623 1623
intro 13022
intro 13023
mp 276 1623 13024
intro 13025
dne 13026
mp 274 13021 13027
intro 13028
mp 276 1623 6479
intro 13030
dne 13031
mp 229 13029 13032
intro 13033
mp 277 13034 1623
mp 12907 1623 13035
intro 13036
gen 13037
mp 279 1623 13038
intro 13039
dne 13040
intro 13041
gen 13042
mp 12847 12891 13043
gen 13044
mp 282 12830 13045
intro 13046
+ 8469 1
= 13048 69
imp 13049 89
all 13050
imp 13051 89
= 25 8469
imp 13053 89
all 13054
imp 13055 89
= 113 9303
imp 13057 89
all 13058
imp 13059 89
+ 9303 1
= 13061 5
imp 13062 89
all 13063
imp 13064 89
imp 13065 121
imp 13060 13066
spec 1827 8466 1828
spec 13067 59 13068
= 5 8466
spec 7839 8466 7840
= 1 8469
refl 8466
law 13073
subst 13072 8466 5 8492 13074
mp 13070 13071 13075
mp 13056 13069 13076
= 13061 148
imp 13078 89
all 13079
imp 13080 89
imp 229 13081
imp 1653 13082
= 147 9314
imp 13084 89
all 13085
imp 13086 89
imp 108 13087
imp 2240 13088
all 13089
= 1970 112
imp 13091 89
all 13092
imp 13093 89
* 364 17
+ 13095 1
= 13096 148
imp 13097 89
all 13098
imp 13099 89
imp 108 13100
imp 13094 13101
all 13102
all 13103
spec 157 5 1623
spec 13104 5 13105
spec 13090 51 13106
spec 13083 1 13107
mp 6510 13108 6512
mp 229 13109 1623
mp 13052 13077 13110
intro 13111
gen 13112
gen 13113
mp 260 13047 13114
intro 13115
+ 2047 1
= 13117 2143
imp 13118 89
all 13119
imp 13120 89
= 9182 18
imp 13122 89
all 13123
imp 13124 89
imp 13125 1824
all 13126
spec 166 5 1623
spec 13127 1 13128
spec 164 51 13129
= 169 2143
imp 13131 89
all 13132
imp 13133 89
= 13117 168
imp 13135 89
all 13136
imp 13137 89
+ 2049 1
= 13139 283
imp 13140 89
all 13141
imp 13142 89
= 13139 5
imp 13144 89
all 13145
imp 13146 89
imp 1568 13147
imp 13143 13148
+ 8640 1
= 13150 17
imp 13151 89
all 13152
imp 13153 89
= 13150 5
imp 13155 89
all 13156
imp 13157 89
imp 108 13158
imp 13154 13159
all 13160
spec 125 2143 1623
spec 13161 6 13162
spec 13149 2069 13163
= 2143 6
imp 2148 13147
spec 110 2143 1623
spec 13166 6 13167
subst 12779 6 2090 2163 12781
subst 2148 2090 6 13169 2146
mp 13165 13168 13170
mp 13138 13164 13171
= 7 2143
imp 13173 89
all 13174
imp 13175 89
= 665 168
imp 13177 89
all 13178
imp 13179 89
imp 186 1568
imp 13180 13181
spec 3539 193 3540
spec 13182 2069 13183
mp 173 13184 1623
= 193 2069
imp 5919 186
spec 110 193 1623
spec 13187 2069 13188
subst 5922 2069 216 5921 5936
subst 5919 216 2069 13190 5938
mp 13186 13189 13191
mp 13176 13185 13192
mp 13134 13172 13193
mp 13121 13130 13194
intro 13195
gen 13196
gen 13197
mp 253 13116 13198
intro 13199
= 8962 348
imp 13201 89
all 13202
imp 13203 89
* 112 64
= 13205 69
spec 13202 64 1623
* 127 9115
= 13208 1
* 238 5
* 9314 17
= 13211 4958
refl 13210
law 13213
subst 13212 238 17 1623 13214
= 1 13211
spec 9820 1 9821
spec 9349 5 13217
subst 13216 13210 13205 13218 13214
subst 13209 13210 69 13215 13219
mp 13206 13207 13220
intro 13221
mp 13204 1623 13222
intro 13223
gen 13224
mp 241 1623 13225
intro 13226
dne 13227
intro 13228
gen 13229
gen 13230
gen 13231
mp 250 13200 13232
intro 13233
+ 10592 1
= 13235 69
imp 13236 89
all 13237
imp 13238 89
= 216 10592
imp 13240 89
all 13241
imp 13242 89
= 13235 5
imp 13244 89
all 13245
imp 13246 89
imp 13247 229
imp 13243 13248
spec 4140 10592 4141
spec 13249 59 13250
= 51 10592
= 51 1
imp 13253 229
spec 110 51 1623
spec 13254 10592 13255
= 1 10592
refl 10592
law 13258
subst 13257 10592 51 10607 13259
mp 13252 13256 13260
mp 13243 13251 13261
= 13235 148
imp 13263 89
all 13264
imp 13265 89
imp 229 13266
imp 493 13267
= 8038 9314
imp 13269 89
all 13270
imp 13271 89
imp 108 13272
imp 359 13273
all 13274
spec 8053 5 8054
spec 13275 51 13276
spec 13268 1 13277
mp 225 13278 1623
mp 229 13279 1623
mp 13239 13262 13280
intro 13281
intro 13282
gen 13283
gen 13284
mp 237 13234 13285
intro 13286
imp 97 220
spec 175 0 1623
spec 13288 1 13289
mp 97 13290 3474
gen 13291
mp 221 13287 13292
intro 13293
spec 6886 1 6887
mp 108 13295 1623
mp 187 13296 1623
mp 186 3542 13297
mp 204 13298 1623
mp 3525 3526 13299
intro 13300
dne 13301
intro 13302
intro 13303
gen 13304
gen 13305
mp 215 13294 13306
intro 13307
mp 192 12512 1623
= 562 112
imp 13310 89
all 13311
imp 13312 89
spec 13311 1 1623
+ 561 5
= 13315 1
= 1 133
refl 135
law 13318
subst 13317 135 17 1623 13319
subst 3168 17 135 13320 3277
= 13315 128
+ 51 2052
+ 112 193
+ 127 6
= 1 13325
= 13325 1
+ 112 216
+ 127 2090
= 13329 1
+ 51 2750
= 13331 216
spec 8855 1 8856
refl 2088
law 13334
subst 13332 113 2052 13333 13335
+ 127 216
+ 51 128
= 13337 13338
spec 8867 51 8868
spec 13339 1 13340
subst 13330 2088 13323 13336 13341
= 13325 128
refl 13324
law 13344
subst 13343 193 216 5938 13345
subst 13327 13328 13323 13342 13346
subst 13326 13324 13323 13347 13345
+ 8615 5
= 13349 1
+ 8615 1
= 13351 13338
spec 2094 112 2095
spec 13352 1 13353
subst 13350 2088 13323 13336 13354
= 13315 13
refl 665
law 13357
subst 13356 283 2078 9481 13358
subst 13316 2087 13323 13355 13359
subst 13316 13323 13324 13348 13360
subst 13322 193 5 11751 13361
subst 13316 135 17 13321 13362
mp 3527 13314 13363
intro 13364
mp 13313 1623 13365
intro 13366
gen 13367
mp 196 13309 13368
intro 13369
dne 13370
mp 3530 1623 13371
intro 13372
= 112 113
= 1 2105
refl 2103
law 13376
subst 13375 2103 17 2109 13377
subst 13374 0 1 12517 13378
subst 3937 25 5 1623 13379
mp 37 1623 13380
intro 13381
dne 13382
mp 3530 1623 13383
intro 13384
mp 192 13373 13385
intro 13386
dne 13387
mp 3530 1623 13388
intro 13389
gen 13390
mp 107 1623 13391
intro 13392
dne 13393
intro 13394
intro 13395
gen 13396
gen 13397
mp 211 13308 13398
intro 13399
imp 5000 89
all 13401
imp 13402 89
imp 1569 13403
all 13404
imp 206 13405
all 13406
imp 97 89
imp 13408 4209
all 13409
ind 206
mp 97 1623 3474
intro 13412
dne 13413
intro 13414
gen 13415
mp 13410 13411 13416
= 25 283
imp 13418 89
all 13419
imp 13420 89
spec 175 1 1623
spec 174 17 13422
imp 12899 363
spec 13424 1 1623
= 562 6
imp 13426 89
all 13427
imp 13428 89
imp 635 13429
spec 175 17 1623
spec 13430 1 13431
mp 121 13432 1623
subst 1967 193 5 11751 13433
mp 3530 1623 13434
intro 13435
mp 272 13425 13436
mp 264 13423 13437
subst 12895 193 5 11751 13438
mp 13421 1623 13439
intro 13440
gen 13441
mp 196 13309 13442
intro 13443
dne 13444
mp 13403 1623 13445
intro 13446
spec 97 6 1623
subst 12834 0 1 12517 13448
mp 13403 1623 13449
intro 13450
mp 192 13447 13451
intro 13452
dne 13453
intro 13454
gen 13455
intro 13456
gen 13457
mp 13407 13417 13458
mp 207 13400 13459
intro 13460
= 193 0
imp 13462 89
= 6 193
imp 13464 89
all 13465
imp 13466 89
imp 13463 13467
imp 198 13468
all 13469
= 0 0
imp 13471 89
= 0 193
imp 13473 89
all 13474
imp 13475 89
imp 13472 13476
ind 198
mp 13471 1623 3477
intro 13479
dne 13480
intro 13481
mp 13477 13478 13482
= 193 193
spec 13465 1 1623
refl 193
law 13486
mp 13484 13485 13487
intro 13488
intro 13489
intro 13490
gen 13491
mp 13470 13483 13492
mp 199 13461 13493
intro 13494
mp 186 3542 1623
spec 110 1 1623
spec 109 5 13497
subst 4918 5 1 1623 4920
mp 1701 13498 13499
mp 204 13496 13500
mp 3525 3526 13501
intro 13502
intro 13503
gen 13504
gen 13505
mp 190 13495 13506
intro 13507
nz 1
law 13509
= 5939 2149
+ 1 6
= 13512 5924
= 6 0
imp 13513 13514
+ 1 168
= 13516 13
= 168 5
imp 13517 13518
all 13519
spec 46 193 1623
spec 13520 0 13521
spec 13515 5 13522
= 1 2103
refl 2149
law 13525
subst 13524 2149 5 2153 13526
subst 5650 5 2149 13527 1623
subst 5913 5671 7 11012 5943
subst 5913 7 2149 13528 13529
mp 13511 13523 13530
mp 13462 13510 13531
mp 89 1623 13532
intro 13533
gen 13534
mp 179 1623 13535
intro 13536
dne 13537
intro 13538
gen 13539
mp 182 13508 13540
intro 13541
spec 13178 1 1623
+ 283 5
= 13544 193
= 1 135
refl 25
law 13547
subst 13546 25 5 1623 13548
subst 4918 5 25 13549 4920
= 13544 1
+ 51 42
s 25
= 1 1502
= 1502 1
+ 42 51
+ 5 112
+ 13557 51
= 13558 1
+ 1 2035
spec 5678 17 5680
+ 1 2047
+ 5 2049
= 13563 8
refl 13562
law 13565
subst 13564 2047 2035 2055 13566
+ 13557 1
= 13568 2041
spec 22 17 5689
spec 13569 51 13570
subst 13559 13562 13560 13567 13571
subst 13559 13560 13552 13561 13572
s 42
= 1 13558
+ 42 0
s 13576
+ 13557 0
s 13578
= 13579 193
add0 42
law 13581
refl 13577
law 13583
subst 13580 13576 42 13582 13584
addS 42 0
law 13586
subst 13559 13577 13574 13585 13587
refl 13556
law 13589
subst 13575 13556 13574 13588 13590
= 1502 193
spec 2053 1 2054
refl 13553
law 13594
subst 13592 25 42 13593 13595
subst 13555 13574 13556 13591 13596
subst 13555 13556 13552 13573 13597
subst 13554 13553 13552 13598 13595
+ 2078 5
= 13600 1
+ 51 135
= 13602 216
refl 2038
law 13604
subst 13603 25 42 13593 13605
spec 2089 1 2096
subst 13601 2038 13552 13606 13607
= 13544 13
refl 169
law 13610
subst 13609 168 2035 2119 13611
subst 13551 2137 13552 13608 13612
subst 13551 13552 13553 13599 13613
subst 13545 25 5 13550 13614
mp 170 13543 13615
intro 13616
mp 13180 1623 13617
intro 13618
gen 13619
mp 107 1623 13620
intro 13621
dne 13622
intro 13623
gen 13624
gen 13625
mp 176 13542 13626
intro 13627
spec 130 1 1623
+ 113 5
= 13630 18
= 9182 113
= 2750 112
imp 13632 13633
= 5997 8
= 5996 5
imp 13635 13636
all 13637
spec 40 113 1623
spec 13638 17 13639
spec 13634 5 13640
+ 2750 17
= 13642 1
+ 1 13557
+ 133 5
= 1 13645
= 13645 1
+ 17 127
+ 13648 5
= 13649 1
+ 5 2052
spec 32 112 3142
+ 17 2750
= 13653 25
refl 2041
law 13655
subst 13654 113 2052 13333 13656
+ 13648 1
+ 17 128
= 13658 13659
spec 2063 112 2064
spec 13660 1 13661
subst 13650 2041 13651 13657 13662
subst 13650 13651 13644 13652 13663
= 13645 13
spec 8855 5 8856
refl 159
law 13667
subst 13665 135 13557 13666 13668
subst 13647 13568 13644 13664 13669
subst 13646 159 13644 13670 13668
+ 2052 5
+ 5 127
+ 13673 17
= 13674 1
+ 1 135
+ 5 133
= 13677 8
refl 13676
law 13679
subst 13678 135 13557 13666 13680
+ 13673 1
= 13682 8876
spec 22 112 5689
spec 13683 5 13684
subst 13675 13676 13644 13681 13685
= 13642 42
refl 13630
law 13688
subst 13687 113 2052 13333 13689
subst 13643 13672 13644 13686 13690
subst 13643 13644 159 13671 13691
subst 13643 159 18 1623 13692
mp 13631 13641 13693
mp 114 13629 13694
intro 13695
mp 132 1623 13696
intro 13697
gen 13698
mp 162 1623 13699
intro 13700
dne 13701
intro 13702
gen 13703
gen 13704
gen 13705
mp 167 13628 13706
intro 13707
* 364 112
+ 13709 1
= 13710 146
imp 13711 89
all 13712
imp 13713 89
* 512 127
+ 13715 1
= 13716 13709
imp 13717 89
all 13718
imp 13719 89
+ 9091 8962
+ 13709 13721
= 13722 146
spec 13718 13721 1623
+ 9116 64
+ 13715 13725
= 13726 9604
= 1 8261
refl 475
law 13729
subst 13728 475 127 1623 13730
subst 5178 127 475 13731 5565
* 8261 5
+ 9116 13733
+ 13715 13734
* 8261 1
= 13735 13736
= 1 2750
refl 113
law 13739
subst 13738 113 17 1623 13740
subst 3168 17 113 13741 3277
= 13735 1
+ 9091 9230
+ 8302 13744
+ 64 13745
* 475 113
* 8261 2750
= 1 13748
= 13748 1
+ 5 364
* 13751 2052
+ 17 512
* 13753 13673
= 13754 1
+ 64 9091
+ 8302 9230
+ 13756 13757
+ 9115 9116
* 127 512
+ 8321 13760
+ 13759 13761
= 13762 1
+ 9091 13757
+ 64 13764
+ 9116 13761
+ 9115 13766
= 13767 9134
+ 9116 8348
+ 8321 10456
= 13769 13770
spec 11422 8302 11423
spec 13771 9230 13772
refl 13765
law 13774
subst 13768 13764 13745 13773 13775
+ 13759 1
+ 9115 10456
= 13777 13778
spec 9250 9091 9251
spec 13779 13757 13780
subst 13763 13765 13746 13776 13781
* 5 2052
* 364 2052
+ 13783 13784
* 17 13673
* 512 13673
+ 13786 13787
= 13788 1
+ 13756 13784
+ 13759 13787
= 13791 13777
= 13787 1
+ 8630 13709
+ 8935 13715
= 13795 1
+ 8302 13709
+ 8321 13715
= 13798 8348
spec 8942 112 8943
refl 13797
law 13801
subst 13799 13709 9230 13800 13802
+ 1 13715
= 13795 13804
refl 13794
law 13806
subst 13805 8630 8302 8944 13807
subst 13796 13797 13757 13803 13808
* 512 8
+ 8935 8941
= 13810 13811
* 519 8
* 519 5
+ 13814 11566
= 13813 13815
all 13816
spec 74 364 1623
spec 13817 1 13818
spec 13812 112 13819
subst 13793 13794 13757 13809 13820
refl 13790
law 13822
subst 13792 13784 13757 13821 13823
+ 1 13787
= 13788 13825
= 13786 1
+ 59 9091
+ 69 9116
= 13829 11259
refl 13828
law 13831
subst 13830 59 64 10512 13832
spec 8483 1 8484
spec 72 112 13834
subst 13827 13828 13756 13833 13835
refl 13785
law 13837
subst 13826 13783 13756 13836 13838
subst 13789 13790 13758 13824 13839
* 13753 1
+ 70 8941
= 13841 13842
* 135 1
+ 238 59
= 13844 13845
all 13846
spec 80 5 1623
spec 13847 364 13848
spec 13843 2052 13849
subst 13755 13785 13758 13840 13850
subst 13755 13758 13746 13782 13851
* 13751 113
* 13753 2750
= 13854 13841
refl 13853
law 13856
subst 13855 113 2052 13333 13857
* 1 2750
= 13748 13859
spec 8577 5 8578
refl 13747
law 13862
subst 13860 475 13751 13861 13863
subst 13750 13853 13752 13858 13864
subst 13750 13752 13746 13852 13865
subst 13749 13747 13746 13866 13863
+ 8302 9091
+ 64 13868
+ 9230 13869
+ 8321 9116
+ 9115 13871
+ 13760 13872
= 13873 1
+ 9230 13868
+ 64 13875
+ 13760 13871
+ 9115 13877
= 13878 9134
= 13877 1
+ 9230 9091
+ 8302 13881
+ 13760 9116
+ 8321 13883
= 13884 8348
+ 13760 1
+ 1 13760
= 13886 13887
spec 15 9230 1623
spec 13888 9091 13889
refl 13882
law 13891
subst 13885 13881 13744 13890 13892
+ 13760 8348
+ 8321 13886
= 13894 13895
* 364 519
+ 13897 8
+ 13897 1
+ 5 13899
= 13898 13900
all 13901
spec 34 9230 1623
spec 13902 8302 13903
spec 13896 9091 13904
subst 13880 13882 13745 13893 13905
refl 13876
law 13907
subst 13879 13875 13745 13906 13908
+ 13760 9134
+ 9115 13886
= 13910 13911
spec 13902 64 13903
spec 13912 13868 13913
subst 13874 13876 13746 13909 13914
* 475 1
+ 9091 13916
+ 9230 13917
+ 13760 13734
= 13919 13886
= 13734 1
+ 64 8302
+ 9091 13922
+ 9115 8321
+ 9116 13924
= 13925 1
+ 9091 8302
+ 64 13927
+ 9116 8321
+ 9115 13929
= 13930 9134
spec 11260 8302 11261
refl 13928
law 13933
subst 13931 13927 13868 13932 13934
+ 9116 9134
= 13936 13778
spec 11422 64 11423
spec 13937 8302 13938
subst 13926 13928 13869 13935 13939
= 13734 10456
= 13733 1
* 13751 1
* 13753 5
= 13944 1
+ 59 8630
+ 69 8935
= 13947 1
+ 64 8630
+ 9115 8935
= 13950 9134
refl 13949
law 13952
subst 13951 8630 8302 8944 13953
= 13947 8948
refl 13946
law 13956
subst 13955 59 64 10512 13957
subst 13948 13949 13922 13954 13958
spec 13843 1 13849
subst 13945 13946 13922 13959 13960
= 13733 64
refl 13916
law 13963
subst 13962 475 13751 13861 13964
subst 13942 13943 13922 13961 13965
refl 13917
law 13967
subst 13941 13916 13922 13966 13968
subst 13921 13923 13869 13940 13969
refl 13918
law 13971
subst 13920 13917 13869 13970 13972
+ 1 13734
= 13735 13974
+ 13709 13917
refl 13976
law 13977
subst 13975 13709 9230 13800 13978
subst 13743 13918 13870 13973 13979
subst 13743 13870 13746 13915 13980
subst 13743 13746 13747 13867 13981
subst 13737 113 17 13742 13982
subst 13727 475 127 13732 13983
mp 13723 13724 13984
intro 13985
mp 13720 1623 13986
intro 13987
gen 13988
mp 116 1623 13989
intro 13990
dne 13991
mp 13714 1623 13992
intro 13993
gen 13994
mp 131 1623 13995
intro 13996
dne 13997
intro 13998
intro 13999
gen 14000
gen 14001
gen 14002
gen 14003
mp 158 13708 14004
intro 14005
+ 364 112
+ 14007 1
= 14008 133
imp 14009 89
all 14010
imp 14011 89
+ 512 127
+ 14013 1
= 14014 14007
imp 14015 89
all 14016
imp 14017 89
+ 14007 8
= 14019 133
spec 14016 8 1623
+ 14013 18
= 14022 2052
+ 8261 1
= 14022 14024
= 14022 1
+ 112 364
+ 5 14027
+ 1 14028
+ 475 113
+ 8261 2750
= 1 14031
= 14031 1
+ 13751 2052
+ 13753 13673
= 14035 1
+ 1 14027
+ 5 14037
spec 32 14027 3142
+ 364 2052
+ 5 14040
+ 512 13673
+ 17 14042
= 14043 25
= 14042 1
+ 1 14007
+ 5 14013
= 14047 8
spec 8577 112 8578
refl 14046
law 14050
subst 14048 14007 14027 14049 14051
+ 512 8
+ 5 3230
= 14053 14054
+ 519 8
+ 5 3239
= 14056 14057
all 14058
spec 34 364 1623
spec 14059 1 14060
spec 14055 112 14061
subst 14045 14046 14037 14052 14062
refl 14041
law 14064
subst 14044 14040 14037 14063 14065
+ 13753 1
+ 17 3230
= 14067 14068
spec 2063 364 2064
spec 14069 2052 14070
subst 14036 14041 14038 14066 14071
subst 14036 14038 14029 14039 14072
+ 13751 113
+ 13753 2750
= 14075 14067
refl 14074
law 14077
subst 14076 113 2052 13333 14078
+ 1 2750
= 14031 14080
refl 14030
law 14082
subst 14081 475 13751 13861 14083
subst 14033 14074 14034 14079 14084
subst 14033 14034 14029 14073 14085
subst 14032 14030 14029 14086 14083
+ 14027 13
+ 127 512
+ 14089 2027
= 14090 1
+ 1 13751
+ 112 14092
+ 5 13753
+ 127 14094
= 14095 1
+ 112 13751
+ 1 14097
+ 127 13753
+ 5 14099
= 14100 8
+ 127 25
= 14102 13659
spec 8867 5 8868
spec 14103 364 14104
refl 14098
law 14106
subst 14101 14097 14028 14105 14107
spec 8877 13751 8878
subst 14096 14098 14029 14108 14109
+ 364 13
+ 112 14111
+ 512 2027
+ 127 14113
= 14114 128
= 14113 1
+ 1 475
+ 5 8261
= 14118 8
refl 14117
law 14120
subst 14119 475 13751 13861 14121
spec 14055 5 14061
subst 14116 14117 14092 14122 14123
refl 14112
law 14125
subst 14115 14111 14092 14124 14126
+ 14089 1
+ 127 3230
= 14128 14129
+ 475 1
= 14131 8864
all 14132
spec 23 112 1623
spec 14133 364 14134
spec 14130 13 14135
subst 14091 14112 14093 14127 14136
subst 14091 14093 14029 14110 14137
+ 14027 8
+ 14089 18
= 14140 14128
refl 14139
law 14142
subst 14141 8 13 3130 14143
+ 1 18
= 14022 14145
refl 14019
law 14147
subst 14146 14007 14027 14049 14148
subst 14026 14139 14088 14144 14149
subst 14026 14088 14029 14138 14150
subst 14026 14029 14030 14087 14151
subst 14025 113 17 13742 14152
subst 14023 475 127 13732 14153
mp 14020 14021 14154
intro 14155
mp 14018 1623 14156
intro 14157
gen 14158
mp 116 1623 14159
intro 14160
dne 14161
mp 14012 1623 14162
intro 14163
gen 14164
mp 131 1623 14165
intro 14166
dne 14167
intro 14168
intro 14169
gen 14170
gen 14171
gen 14172
gen 14173
mp 145 14006 14174
intro 14175
= 8875 17
spec 13092 8 1623
+ 364 18
= 14179 1
= 14179 13
= 1 5996
subst 14182 2750 112 1623 6133
subst 5568 112 2750 14183 5648
+ 1 13673
+ 5996 5
= 1 14186
= 14186 1
+ 6327 5
= 14189 1
+ 5 5176
spec 32 127 3142
+ 17 475
= 14193 25
spec 8641 1 8642
refl 8876
law 14196
subst 14194 128 5176 14195 14197
+ 6327 1
+ 17 1970
= 14199 14200
spec 2063 127 2064
spec 14201 1 14202
subst 14190 8876 14191 14198 14203
subst 14190 14191 14185 14192 14204
= 14186 13
spec 8641 5 8642
refl 9182
law 14208
subst 14206 2750 13673 14207 14209
subst 14188 13682 14185 14205 14210
subst 14187 9182 14185 14211 14209
+ 127 13
+ 364 2027
= 14214 1
+ 5 5996
= 14216 8
refl 14080
law 14218
subst 14217 2750 13673 14207 14219
all 14055
spec 34 127 1623
spec 14221 1 14222
spec 8866 5 14223
subst 14215 14080 14185 14220 14224
= 14179 1970
refl 8875
law 14227
subst 14226 8 13 3130 14228
subst 14180 14213 14185 14225 14229
subst 14180 14185 9182 14212 14230
subst 14181 2750 112 14184 14231
subst 14180 113 17 13742 14232
mp 14177 14178 14233
intro 14234
mp 13094 1623 14235
intro 14236
gen 14237
mp 116 1623 14238
intro 14239
dne 14240
mp 1824 1623 14241
intro 14242
gen 14243
mp 116 1623 14244
intro 14245
dne 14246
intro 14247
intro 14248
gen 14249
gen 14250
gen 14251
mp 126 14176 14252
intro 14253
= 2149 1
spec 106 0 1623
= 2103 1
subst 14257 5 1 1623 2153
mp 14255 14256 14258
intro 14259
intro 14260
gen 14261
gen 14262
mp 111 14254 14263
intro 14264
= 2069 193
spec 100 51 1623
= 1 6
subst 14268 193 216 5938 13487
subst 5923 216 193 14269 5921
mp 14266 14267 14270
intro 14271
gen 14272
mp 103 14265 14273
intro 14274
spec 95 1 1623
spec 3 1 1623
mp 3 14276 14277
intro 14278
gen 14279
mp 98 14275 14280
intro 14281
= 5924 1
spec 90 0 1623
mp 14283 14284 5928
intro 14285
gen 14286
mp 93 14282 14287
intro 14288
* 69 193
* 5 193
* 17 14291
= 14290 14292
imp 84 14293
all 14294
* 59 0
* 1 0
* 5 14297
= 14296 14298
ind 84
* 69 0
= 14301 1
* 5 0
* 17 0
= 14304 70
= 1 14303
mul0 1
law 14307
refl 14297
law 14309
subst 14306 14297 0 14308 14310
refl 14303
law 14312
subst 14305 0 14297 14311 14313
= 1 14304
mul0 5
law 14316
subst 14315 14303 0 14317 14313
subst 3468 14303 14298 14314 14318
mul0 59
law 14320
subst 14302 0 14298 14319 14321
mp 14299 14300 14322
* 348 6
= 14324 1
+ 82 69
* 348 5
+ 14327 348
= 14328 1
+ 83 69
+ 11673 348
= 14331 1
+ 59 5
* 17 14333
+ 69 17
* 112 14335
= 14336 238
* 17 6
= 1 14338
mulS 5 1
law 14340
refl 14291
law 14342
subst 14339 14291 14333 14341 14343
refl 14334
law 14345
subst 14337 14333 14291 14344 14346
= 1 14336
+ 69 1
* 112 14349
+ 11673 238
= 14350 14351
spec 9317 59 9318
spec 14352 5 14353
subst 14348 14334 14330 14354 14346
subst 14332 14334 14292 14347 14355
= 14328 10817
refl 14326
law 14358
subst 14357 82 83 1623 14359
subst 14329 14330 14292 14356 14360
mulS 69 1
law 14362
subst 14325 14326 14292 14361 14363
intro 14364
gen 14365
mp 14295 14323 14366
gen 14367
gen 14368
mp 87 14289 14369
intro 14370
* 2020 5
= 14372 1
* 1 18
* 5 2020
= 14375 1
+ 4958 64
+ 9091 9115
= 14378 1
+ 70 64
+ 148 9115
+ 148 1
= 14381 14382
spec 66 1 1623
spec 65 5 14384
refl 14380
law 14386
subst 14383 64 59 14385 14387
+ 1 9115
= 14378 14389
spec 65 17 14384
refl 14377
law 14392
subst 14390 4958 70 14391 14393
subst 14379 14380 77 14388 14394
* 5 113
+ 9091 59
= 14396 14397
spec 73 17 8520
spec 14398 5 14399
subst 14376 14377 77 14395 14400
* 2020 1
* 1 2020
= 14402 14403
spec 66 18 1623
spec 14404 1 14405
subst 14373 14374 77 14401 14406
gen 14407
gen 14408
gen 14409
mp 81 14371 14410
intro 14411
* 17 5939
* 17 193
+ 69 14414
= 14413 14415
imp 72 14416
all 14417
* 5 5924
+ 59 14303
= 14419 14420
ind 72
* 17 2149
= 14423 1
= 69 1
+ 59 0
+ 69 0
= 14427 14349
refl 14426
law 14429
subst 14428 0 14303 14318 14430
= 1 14427
add0 59
law 14433
subst 14432 14426 59 14434 14430
subst 14425 14426 14420 14431 14435
= 14423 70
refl 14419
law 14438
subst 14437 5924 1 5928 14439
subst 14424 59 14420 14436 14440
mp 14421 14422 14441
* 112 5912
= 14443 1
* 17 9
* 112 1520
= 14446 1
+ 68 17
* 112 18
+ 14449 112
= 14450 1
+ 71 17
+ 348 148
+ 14453 112
= 14454 1
+ 70 17
+ 69 14456
+ 148 112
+ 348 14458
+ 348 1
= 14459 14460
* 112 6
= 1 14462
mulS 17 1
law 14464
refl 14414
law 14466
subst 14463 14414 14456 14465 14467
refl 14457
law 14469
subst 14461 14456 14414 14468 14470
+ 14453 1
+ 348 14382
= 14472 14473
+ 9086 5
+ 14475 1
+ 9086 8
= 14476 14477
all 14478
spec 23 69 1623
spec 14479 70 14480
spec 14474 17 14481
subst 14455 14457 14415 14471 14482
= 14450 2052
refl 14448
law 14485
subst 14484 68 71 1623 14486
subst 14451 14452 14415 14483 14487
mulS 17 8
law 14489
subst 14447 14448 14415 14488 14490
= 14443 238
addS 5 1
law 14493
refl 14413
law 14495
subst 14492 5939 9 14494 14496
subst 14444 14445 14415 14491 14497
intro 14498
gen 14499
mp 14418 14442 14500
gen 14501
gen 14502
mp 75 14412 14503
intro 14504
= 14291 12537
imp 65 14506
all 14507
= 14297 48
ind 65
= 14303 1
* 0 5
= 1 14512
spec 49 1 1623
refl 48
law 14515
subst 14513 48 0 14514 14516
subst 14511 0 48 14517 14308
mp 14509 14510 14518
= 14338 1
= 14335 1
+ 64 5
* 6 17
= 1 14523
spec 62 1 1623
spec 61 5 14525
refl 12537
law 14527
subst 14524 12537 14522 14526 14528
= 14335 42
refl 14333
law 14531
subst 14530 59 64 1623 14532
subst 14521 14522 12537 14529 14533
subst 14520 14333 12537 14534 14341
intro 14535
gen 14536
mp 14508 14519 14537
gen 14538
mp 67 14505 14539
intro 14540
* 6 193
+ 14291 193
= 14542 14543
imp 61 14544
all 14545
+ 14297 0
= 12660 14547
ind 61
= 12664 1
+ 14303 0
= 1 14551
add0 14297
law 14553
refl 14547
law 14555
subst 14552 14547 14297 14554 14556
subst 3468 14297 14547 14557 14311
subst 14550 0 14547 14558 12668
mp 14548 14549 14559
* 168 6
= 14561 1
+ 11224 168
= 14563 1
+ 60 6
+ 69 5
+ 14566 168
= 14567 1
+ 60 5
s 14569
+ 14566 17
s 14571
= 14572 1
+ 14333 1
s 14574
+ 14335 5
s 14576
= 14577 1
+ 14333 193
+ 14335 6
= 14580 13512
refl 14579
law 14582
subst 14581 14333 14291 14344 14583
= 1 14580
addS 14333 1
law 14586
subst 14585 14579 14575 14587 14583
subst 14578 14579 14543 14584 14588
= 14572 193
+ 14566 1
+ 14349 5
= 14591 14592
+ 445 1
+ 14460 5
= 14594 14595
all 14596
spec 29 59 1623
spec 14597 1 14598
spec 14593 5 14599
refl 14570
law 14601
subst 14590 14569 14574 14600 14602
subst 14573 14575 14543 14589 14603
addS 60 5
law 14605
subst 14568 14570 14543 14604 14606
= 14563 13516
subst 14608 58 60 1623 12788
subst 14564 14565 14543 14607 14609
mulS 6 1
law 14611
subst 14562 12786 14543 14610 14612
intro 14613
gen 14614
mp 14546 14560 14615
gen 14616
mp 63 14541 14617
intro 14618
* 51 193
= 14620 193
imp 56 14621
all 14622
* 51 0
= 14624 0
ind 56
mul0 51
law 14627
mp 14625 14626 14628
* 51 6
= 14630 1
+ 55 51
+ 4930 51
= 14633 1
+ 55 0
s 14635
+ 4930 0
s 14637
= 14638 1
s 55
s 4930
= 14641 193
refl 14640
law 14643
subst 14642 55 1 1623 14644
= 14638 193
add0 55
law 14647
refl 14636
law 14649
subst 14646 14635 55 14648 14650
subst 14639 14640 193 14645 14651
addS 55 0
law 14653
subst 14634 14636 193 14652 14654
mulS 51 1
law 14656
subst 14631 14632 193 14655 14657
intro 14658
gen 14659
mp 14623 14629 14660
mp 57 14619 14661
intro 14662
= 8466 1
+ 14297 1
+ 14303 5
= 14666 1
= 14666 13
refl 14665
law 14669
subst 14668 14297 0 14308 14670
subst 14667 2 1 14277 14671
mulS 1 0
law 14673
subst 14664 14665 1 14672 14674
gen 14675
mp 54 14663 14676
intro 14677
* 0 193
= 14679 0
imp 49 14680
all 14681
* 0 0
= 14683 0
ind 49
mul0 0
law 14686
mp 14684 14685 14687
* 0 6
= 14689 1
+ 48 0
+ 14512 0
= 14692 1
add0 48
law 14694
subst 14693 48 0 1623 14695
mulS 0 1
law 14697
subst 14690 14691 0 14696 14698
intro 14699
gen 14700
mp 14682 14688 14701
mp 50 14678 14702
intro 14703
= 113 25
imp 14705 7281
= 128 8
= 127 5
imp 14707 14708
all 14709
spec 40 17 1623
spec 14710 5 14711
spec 14706 1 14712
= 13557 1
spec 14 5 5920
subst 14714 13 8 14715 1623
subst 2957 42 8 14716 13593
mp 36 14713 14717
intro 14718
gen 14719
gen 14720
gen 14721
mp 47 14704 14722
intro 14723
+ 17 193
= 14725 5939
imp 14726 37
imp 38 14727
all 14728
= 2149 5924
imp 14730 104
ind 38
subst 14257 5924 1 5928 1623
subst 2309 2149 1 14733 13527
intro 14734
mp 14731 14732 14735
= 13553 9
inj 25 8
law 14738
+ 112 6
= 14740 1
subst 14741 5939 9 14494 1623
= 1 14740
addS 17 1
law 14744
refl 14725
law 14746
subst 14743 14725 13553 14745 14747
subst 13555 14725 9 14742 14748
mp 14737 14739 14749
mp 36 1623 14750
intro 14751
intro 14752
gen 14753
mp 14729 14736 14754
gen 14755
gen 14756
mp 41 14724 14757
intro 14758
+ 112 18
= 14760 1
+ 2020 5
= 14762 1
spec 2061 1 2065
= 14762 13
refl 19
law 14766
subst 14765 18 2027 2071 14767
subst 14763 5687 31 14764 14768
= 1 14762
+ 2020 1
= 14771 9160
spec 9184 5 9185
spec 14772 1 14773
subst 14770 19 20 14774 14767
subst 14761 19 31 14769 14775
gen 14776
gen 14777
gen 14778
mp 35 14759 14779
intro 14780
+ 17 13
+ 135 17
= 1 14783
spec 9184 1 9185
spec 2062 5 14785
refl 26
law 14787
subst 14784 26 14782 14786 14788
= 14760 113
refl 20
law 14791
subst 14790 8 13 3130 14792
subst 14761 14782 26 14789 14793
subst 14763 20 26 14794 14774
gen 14795
gen 14796
gen 14797
mp 30 14781 14798
intro 14799
+ 18 193
+ 17 5939
= 14801 14802
imp 21 14803
all 14804
+ 8 0
+ 5 5924
= 14806 14807
ind 21
+ 18 0
= 14810 1
= 18 25
= 1 2149
refl 5924
law 14814
subst 14813 5924 1 5928 14815
subst 14812 1 5924 14816 3094
add0 8
law 14818
subst 14811 8 14807 14817 14819
mp 14808 14809 14820
+ 2020 6
= 14822 1
s 19
s 14762
= 14825 1
s 20
s 14760
= 14828 1
+ 17 9
+ 112 1520
= 14831 113
= 1 5912
subst 14833 5939 9 14494 5941
refl 14830
law 14835
subst 14832 9 5939 14834 14836
= 1 14831
addS 17 8
law 14839
subst 14838 14830 14827 14840 14836
subst 14829 14830 14802 14837 14841
= 14825 193
refl 14824
law 14844
subst 14843 19 20 1623 14845
subst 14826 14827 14802 14842 14846
addS 18 1
law 14848
subst 14823 14824 14802 14847 14849
intro 14850
gen 14851
mp 14805 14821 14852
gen 14853
gen 14854
mp 24 14800 14855
intro 14856
= 5939 11007
imp 14 14858
all 14859
= 5924 2
ind 14
+ 0 5
= 1 14863
refl 2
law 14865
subst 14864 2 1 14277 14866
subst 14255 1 2 14867 5928
mp 14861 14862 14868
= 1 2129
spec 11 1 1623
spec 10 5 14871
subst 14870 11007 5694 14872 11018
subst 5712 8 13 1623 5714
subst 5673 5694 11007 14873 14874
subst 5913 9 11007 14875 14494
intro 14876
gen 14877
mp 14860 14869 14878
gen 14879
mp 16 14857 14880
intro 14881
+ 6 193
s 5939
= 14883 14884
imp 10 14885
all 14886
+ 193 0
= 14888 5925
ind 10
+ 6 0
= 14891 1
subst 13464 1 5924 14816 13487
add0 193
law 14894
subst 14892 193 5925 14893 14895
mp 14889 14890 14896
+ 168 6
= 14898 1
s 7
s 2018
= 14901 1
s 9
s 1520
= 14904 193
refl 14903
law 14906
subst 14905 9 5939 14834 14907
= 14901 193
refl 14900
law 14910
subst 14909 7 9 1623 14911
subst 14902 14903 14884 14908 14912
addS 6 1
law 14914
subst 14899 14900 14884 14913 14915
intro 14916
gen 14917
mp 14887 14897 14918
gen 14919
mp 12 14882 14920
intro 14921
+ 0 193
= 14923 193
imp 3 14924
all 14925
+ 0 0
= 14927 0
ind 3
mp 14928 14929 5097
+ 0 6
= 14931 1
s 2
s 14863
= 14934 193
refl 14933
law 14936
subst 14935 2 1 1623 14937
addS 0 1
law 14939
subst 14932 14933 193 14938 14940
intro 14941
gen 14942
mp 14926 14930 14943
mp 4 14922 14944"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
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
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → (n9 = n10))))) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n7) = n6)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8))))) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (n5 = n6))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n9 + n10) = (Nat.succ 0)) → False)) → False))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n7)) → False)) → False) → False)) → False) → (n7 = (Nat.succ 0)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → (n9 = n10))))) → (((Nat.succ n7) = n6) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (n8 = 0))))))))))))))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = (n5 + n7))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 + n1) + (Nat.succ 0)) = n2) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False))))))) → ((∀ n5 : Nat, (((n4 + n5) = n3) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → (n9 = n10))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → (((Nat.succ (Nat.succ 0)) * n7) = n6)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)))) → (n7 = n8))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (n5 = n6))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, ((n9 + n10) = (Nat.succ 0))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n7)))) → (n7 = (Nat.succ 0)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = n10)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → (n9 = n10))))) → (((Nat.succ n7) = n6) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (n8 = 0))))))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))))))))))))) → (n6 = (n5 + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 + n1) + (Nat.succ 0)) = n2) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → (∃ n8 : Nat, ((n7 + n8) = n6)))))))) → (∃ n5 : Nat, ((n4 + n5) = n3)))))))))))))))))) :=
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
