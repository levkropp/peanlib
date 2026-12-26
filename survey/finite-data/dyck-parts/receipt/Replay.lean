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
imp 820 10
imp 803 821
imp 822 10
imp 823 10
imp 669 824
imp 825 10
imp 826 10
imp 665 827
imp 828 10
imp 829 10
imp 620 830
imp 831 10
imp 832 10
imp 384 833
imp 834 10
imp 835 10
imp 374 836
imp 837 10
imp 838 10
imp 81 839
imp 840 10"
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
imp 1575 89
imp 1562 1576
imp 1577 89
imp 1578 89
imp 1431 1579
imp 1580 89
imp 1581 89
imp 1428 1582
imp 1583 89
imp 1584 89
imp 1399 1585
imp 1586 89
imp 1587 89
imp 1172 1588
imp 1589 89
imp 1590 89
imp 1163 1591
imp 1592 89
hyp
mp 716 1594 1594
mp 1163 1594 1594
mp 1172 1594 1594
mp 1399 1594 1594
mp 1428 1594 1594
mp 1431 1594 1594
mp 1562 1594 1594
mp 1575 1601 1594
intro 1602
mp 1578 1600 1603
intro 1604
mp 1581 1599 1605
intro 1606
mp 1584 1598 1607
intro 1608
mp 1587 1597 1609
intro 1610
mp 1590 1596 1611
intro 1612
mp 1593 1595 1613
intro 1614
intro 1615
= 562 5
imp 1617 89
all 1618
imp 1619 89
+ 168 5
= 1621 1563
+ 112 17
+ 1623 51
= 665 1624
imp 1625 89
spec 1626 5 1594
+ 283 17
= 1628 1
+ 5 17
+ 51 1630
= 1 1624
= 1624 1
+ 1630 51
+ 17 112
+ 1635 51
= 1636 1
+ 51 17
+ 5 1638
+ 17 216
+ 51 25
= 1640 1641
+ 112 8
+ 5 113
= 1643 1644
all 1645
spec 34 5 1594
spec 1646 51 1647
spec 1642 17 1648
+ 17 51
+ 5 1650
+ 112 51
+ 17 1652
= 1653 25
+ 1 112
= 113 1655
spec 15 17 1594
spec 1656 51 1657
refl 1651
law 1659
subst 1654 1650 1638 1658 1660
+ 1635 1
+ 17 113
= 1662 1663
= 159 1643
all 1665
spec 23 5 1594
spec 1666 17 1667
spec 1664 51 1668
subst 1637 1651 1639 1661 1669
subst 1637 1639 1631 1649 1670
+ 1 51
= 1624 1672
spec 1656 5 1657
refl 1563
law 1675
subst 1673 18 1630 1674 1676
subst 1633 1634 1631 1671 1677
subst 1632 1563 1631 1678 1676
+ 1638 5
+ 51 112
+ 1681 17
= 1682 1
+ 51 18
+ 51 1623
= 1685 216
refl 1684
law 1687
subst 1686 18 1630 1674 1688
+ 1681 1
+ 51 113
= 1690 1691
+ 51 5
+ 1693 1
+ 51 8
= 1694 1695
all 1696
spec 23 51 1594
spec 1697 17 1698
spec 1692 5 1699
subst 1683 1684 1631 1689 1700
= 1628 42
= 283 1
= 1 1652
= 1652 1
+ 17 0
s 1706
+ 112 0
s 1708
= 1709 193
add0 17
law 1711
refl 1707
law 1713
subst 1710 1706 17 1712 1714
addS 17 0
law 1716
subst 1705 1707 168 1715 1717
refl 1650
law 1719
subst 1704 1650 168 1718 1720
subst 1703 1650 1638 1658 1721
refl 1621
law 1723
subst 1702 168 1638 1722 1724
subst 1629 1680 1631 1701 1725
subst 1629 1631 1563 1679 1726
mp 1622 1627 1727
intro 1728
subst 1620 1563 1 1594 1729
mp 1568 1594 1730
+ 6 17
= 1732 1563
= 169 1624
imp 1734 89
spec 1735 17 1594
+ 168 112
= 1737 1
+ 1693 17
+ 1638 1
= 1740 1641
spec 1697 5 1698
spec 1741 17 1742
= 1737 1655
= 168 1
+ 5 51
= 25 42
spec 15 5 1594
spec 1747 51 1748
= 1 1650
= 1650 1
+ 5 0
s 1752
= 1707 193
add0 5
law 1755
refl 1753
law 1757
subst 1754 1752 5 1756 1758
addS 5 0
law 1760
subst 1751 1753 6 1759 1761
refl 1746
law 1763
subst 1750 1746 6 1762 1764
subst 1745 1746 1693 1749 1765
refl 1732
law 1767
subst 1744 6 1693 1766 1768
subst 1738 1739 1631 1743 1769
subst 1738 1631 1563 1679 1770
mp 1733 1736 1771
intro 1772
subst 1568 1563 1 1594 1773
mp 186 1731 1774
intro 1775
intro 1776
gen 1777
gen 1778
gen 1779
mp 1575 1616 1780
intro 1781
= 8 364
imp 1783 89
all 1784
imp 1785 89
+ 364 1
= 5 1787
imp 1501 1788
imp 1489 1789
all 1790
all 1791
imp 1786 1792
all 1793
= 665 1097
imp 1795 89
all 1796
imp 1797 89
+ 1102 112
= 757 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1798 1804
imp 1805 89
= 17 113
imp 1125 1807
imp 1806 1808
s 512
* 1810 757
s 1811
= 169 1812
imp 1813 89
all 1814
imp 1815 89
* 1 1812
+ 1817 17
= 785 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1816 1823
imp 1824 89
* 1810 519
s 1826
= 7 1827
imp 1828 89
all 1829
imp 1830 89
* 1 1827
+ 1832 5
= 690 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1831 1838
imp 1839 89
= 5 128
imp 1840 1841
imp 1825 1842
all 1843
= 128 127
imp 1845 89
all 1846
imp 1847 89
spec 1793 112 1594
spec 92 112 1594
mp 1848 1849 1850
spec 1844 5 1851
spec 1809 1 1852
mp 1458 1853 1594
mp 1473 1854 1594
intro 1855
= 7 364
imp 1857 89
all 1858
imp 1859 89
* 823 785
s 1861
= 169 1862
imp 1863 89
all 1864
imp 1865 89
* 1 1862
+ 1867 17
= 955 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1866 1873
imp 1874 89
= 7 1273
imp 1876 89
all 1877
imp 1878 89
+ 1278 5
= 757 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
imp 1887 1788
imp 1875 1888
all 1889
all 1890
imp 1860 1891
imp 1793 1892
all 1893
= 2 127
imp 1895 89
all 1896
imp 1897 89
* 51 757
s 1899
= 169 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 17
= 785 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
imp 1382 1841
imp 1913 1914
all 1915
all 1916
imp 1898 1917
ind 1793
= 17 1
= 364 1
+ 127 0
+ 364 0
= 1923 1787
= 1 5
= 216 1369
imp 1926 89
all 1927
imp 1928 89
+ 1374 0
= 690 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
* 51 690
s 1938
= 169 1939
imp 1940 89
all 1941
imp 1942 89
* 1 1939
+ 1944 17
= 757 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1943 1950
imp 1951 89
= 7 1939
imp 1953 89
all 1954
imp 1955 89
+ 1944 5
= 757 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
imp 1964 104
imp 1952 1965
= 7 1900
imp 1967 89
all 1968
imp 1969 89
+ 1905 5
= 785 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1970 1976
imp 1977 89
imp 1978 104
imp 1913 1979
all 1980
= 7 1231
imp 1982 89
all 1983
imp 1984 89
+ 1236 5
= 955 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1985 1991
imp 1992 89
imp 1993 104
imp 1489 1994
all 1995
all 1996
= 979 462
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 460 2002
imp 2003 89
= 979 617
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 616 2009
imp 2010 89
imp 2011 104
imp 2004 2012
all 2013
all 2014
all 2015
spec 630 519 1594
spec 2016 512 2017
spec 1997 0 2018
spec 1981 1 2019
spec 1966 0 2020
mp 1382 2021 1594
mp 1937 2022 1594
refl 1
law 2024
subst 1925 1 0 2023 2025
refl 1922
law 2027
subst 1924 0 1 2026 2028
= 1 1923
add0 127
law 2031
subst 2030 1922 127 2032 2028
subst 1921 1922 128 2029 2033
+ 563 1
= 2035 1900
imp 2036 89
all 2037
imp 2038 89
+ 1905 364
= 785 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2039 2045
imp 2046 89
* 51 785
s 2048
= 665 2049
imp 2050 89
all 2051
imp 2052 89
* 1 2049
+ 2054 112
= 955 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 2053 2060
imp 2061 89
= 7 2049
imp 2063 89
all 2064
imp 2065 89
+ 2054 5
= 955 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2066 2072
imp 2073 89
imp 2074 1920
imp 2062 2075
* 51 955
s 2077
= 169 2078
imp 2079 89
all 2080
imp 2081 89
* 1 2078
+ 2083 17
= 979 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2082 2089
imp 2090 89
= 7 2078
imp 2092 89
all 2093
imp 2094 89
+ 2083 5
= 979 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
imp 2103 104
imp 2091 2104
all 2105
* 283 979
s 2107
= 169 2108
imp 2109 89
all 2110
imp 2111 89
v n13
* 1 2108
+ 2114 17
= 2113 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2112 2120
imp 2121 89
= 7 2108
imp 2123 89
all 2124
imp 2125 89
+ 2114 5
= 2113 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
imp 2134 104
imp 2122 2135
all 2136
all 2137
v n14
= 2139 462
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 460 2144
imp 2145 89
= 2139 617
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 616 2151
imp 2152 89
imp 2153 104
imp 2146 2154
all 2155
all 2156
all 2157
spec 630 757 1594
spec 2158 690 2159
spec 2138 0 2160
spec 2106 5 2161
spec 2076 127 2162
mp 1913 2163 1594
mp 2047 2164 1594
subst 1920 127 128 2034 2165
intro 2166
intro 2167
gen 2168
gen 2169
intro 2170
mp 1918 1919 2171
* 561 955
s 2173
= 7 2174
imp 2175 89
all 2176
imp 2177 89
* 1 2174
+ 2179 5
= 979 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2178 2185
imp 2186 89
imp 2187 89
all 2188
* 168 979
s 2190
= 7 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 5
= 2113 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
= 2139 318
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 307 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
all 2217
spec 335 785 1594
spec 2218 757 2219
spec 2207 17 2220
+ 512 5
= 17 2222
* 563 785
s 2224
= 7 2225
imp 2226 89
all 2227
imp 2228 89
* 1 2225
+ 2230 5
= 955 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2229 2236
imp 2237 89
imp 2238 89
all 2239
* 168 955
s 2241
= 7 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 5
= 979 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
= 2113 318
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 307 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
all 2268
spec 335 757 1594
spec 2269 690 2270
spec 2258 112 2271
+ 519 17
= 112 2273
s 1810
* 2275 2113
s 2276
= 1503 2277
imp 2278 89
all 2279
imp 2280 89
* 1 2277
+ 2282 135
= 2139 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2281 2288
imp 2289 89
* 2275 955
s 2291
= 1521 2292
imp 2293 89
all 2294
imp 2295 89
* 1 2292
+ 2297 18
= 979 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2296 2303
imp 2304 89
imp 2305 89
imp 2290 2306
imp 2307 89
imp 2308 89
all 2309
* 563 979
s 2311
= 169 2312
imp 2313 89
all 2314
imp 2315 89
* 1 2312
+ 2317 17
= 2113 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2316 2323
imp 2324 89
= 2035 757
imp 2326 89
all 2327
imp 2328 89
+ 1810 1
= 2330 785
imp 2331 89
all 2332
imp 2333 89
* 1810 2113
s 2335
= 665 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 112
= 2139 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
* 1810 955
s 2350
= 7 2351
imp 2352 89
all 2353
imp 2354 89
* 1 2351
+ 2356 5
= 979 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2355 2362
imp 2363 89
+ 127 5
s 2365
+ 2366 1
s 519
s 2368
* 2369 2139
s 2370
= 2367 2371
imp 2372 89
all 2373
imp 2374 89
v n15
* 1 2371
+ 2377 2365
= 2376 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2375 2383
imp 2384 89
* 2369 979
s 2386
= 1521 2387
imp 2388 89
all 2389
imp 2390 89
* 1 2387
+ 2392 18
= 2113 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2391 2398
imp 2399 89
imp 2400 89
imp 2385 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2364 2406
imp 2349 2407
imp 2334 2408
+ 2368 1
= 2410 955
imp 2411 89
all 2412
imp 2413 89
* 2368 2139
s 2415
= 169 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 17
= 2376 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
* 2368 979
s 2430
= 7 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 5
= 2113 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
s 690
s 2445
* 2446 2376
s 2447
= 1503 2448
imp 2449 89
all 2450
imp 2451 89
v n16
* 1 2448
+ 2454 135
= 2453 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2452 2460
imp 2461 89
* 2446 2113
s 2463
= 1521 2464
imp 2465 89
all 2466
imp 2467 89
* 1 2464
+ 2469 18
= 2139 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2468 2475
imp 2476 89
imp 2477 89
imp 2462 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2444 2483
imp 2429 2484
imp 2414 2485
all 2486
= 665 979
imp 2488 89
all 2489
imp 2490 89
* 283 2376
s 2492
= 169 2493
imp 2494 89
all 2495
imp 2496 89
* 1 2493
+ 2498 17
= 2453 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2497 2504
imp 2505 89
* 283 2113
s 2507
= 7 2508
imp 2509 89
all 2510
imp 2511 89
* 1 2508
+ 2513 5
= 2139 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2512 2519
imp 2520 89
* 1504 2453
s 2522
= 1503 2523
imp 2524 89
all 2525
imp 2526 89
v n17
* 1 2523
+ 2529 135
= 2528 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2527 2535
imp 2536 89
* 1504 2139
s 2538
= 1521 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 18
= 2376 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
imp 2552 89
imp 2537 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2521 2558
imp 2506 2559
imp 2491 2560
all 2561
all 2562
spec 2563 127 1594
spec 2487 5 2564
spec 2409 1 2565
mp 2329 2566 1594
mp 2325 2567 1594
mp 2238 2568 1594
+ 690 112
= 127 2570
= 135 1
+ 690 5
+ 2573 1
+ 757 17
+ 2575 5
= 2576 1
+ 690 8
+ 757 1
+ 757 127
= 2579 2580
= 1 18
= 562 2292
imp 2583 89
all 2584
imp 2585 89
+ 2297 127
= 979 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2586 2592
imp 2593 89
s 1623
+ 2595 1
= 2596 2387
imp 2597 89
all 2598
imp 2599 89
+ 2392 1623
= 2113 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2600 2606
imp 2607 89
= 7 2387
imp 2609 89
all 2610
imp 2611 89
+ 2392 5
= 2113 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2612 2618
imp 2619 89
= 18 1
imp 2620 2621
imp 2608 2622
= 169 2464
imp 2624 89
all 2625
imp 2626 89
+ 2469 17
= 2139 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2627 2633
imp 2634 89
= 7 2464
imp 2636 89
all 2637
imp 2638 89
+ 2469 5
= 2139 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 2647 104
imp 2635 2648
all 2649
* 283 2139
s 2651
= 169 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 17
= 2376 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
= 7 2652
imp 2666 89
all 2667
imp 2668 89
+ 2657 5
= 2376 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
imp 2677 104
imp 2665 2678
all 2679
all 2680
= 2453 462
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 460 2686
imp 2687 89
= 2453 617
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 616 2693
imp 2694 89
imp 2695 104
imp 2688 2696
all 2697
all 2698
all 2699
spec 630 955 1594
spec 2700 785 2701
spec 2681 563 2702
spec 2650 8 2703
spec 2623 112 2704
mp 2305 2705 1594
mp 2594 2706 1594
refl 8
law 2708
subst 2582 8 112 2707 2709
refl 2570
law 2711
subst 2581 112 8 2710 2712
+ 5 690
+ 1 2714
+ 757 18
= 1 2716
= 2716 1
+ 690 13
+ 757 1630
= 2720 1
+ 1 2573
+ 5 2575
= 2723 8
+ 1 757
= 2579 2725
spec 15 690 1594
spec 2726 5 2727
refl 2722
law 2729
subst 2724 2573 2714 2728 2730
+ 757 8
+ 5 2579
= 2732 2733
+ 785 8
+ 785 1
+ 5 2736
= 2735 2737
all 2738
spec 34 690 1594
spec 2739 1 2740
spec 2734 5 2741
subst 2721 2722 2715 2731 2742
= 2716 2579
spec 1747 1 1748
refl 2578
law 2746
subst 2744 8 13 2745 2747
subst 2718 2719 2715 2743 2748
subst 2717 2578 2715 2749 2747
+ 2714 1
+ 17 757
+ 2752 5
= 2753 1
+ 1 690
+ 5 2755
spec 1646 1 1647
spec 32 690 2757
+ 690 1
+ 5 2759
+ 757 5
+ 17 2761
= 2762 25
spec 2726 1 2727
refl 2760
law 2765
subst 2763 2759 2755 2764 2766
+ 2752 1
+ 17 2579
= 2768 2769
spec 1666 690 1667
spec 2770 1 2771
subst 2754 2760 2756 2767 2772
subst 2754 2756 2715 2758 2773
= 2576 13
refl 2574
law 2776
subst 2775 2573 2714 2728 2777
subst 2577 2751 2715 2774 2778
subst 2577 2715 2578 2750 2779
subst 2577 2578 2570 2713 2780
= 13 2576
= 1 112
= 169 2351
imp 2784 89
all 2785
imp 2786 89
+ 2356 17
= 979 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2787 2793
imp 2794 89
= 562 2416
imp 2796 89
all 2797
imp 2798 89
+ 2421 127
= 2376 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2799 2805
imp 2806 89
= 112 2579
imp 2444 2808
imp 2807 2809
* 2445 2376
s 2811
= 169 2812
imp 2813 89
all 2814
imp 2815 89
* 1 2812
+ 2817 17
= 2453 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2816 2823
imp 2824 89
* 2445 2113
s 2826
= 7 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 5
= 2139 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
= 5 2736
imp 2840 2841
imp 2825 2842
all 2843
+ 512 1
= 2845 785
imp 2846 89
all 2847
imp 2848 89
= 2845 1810
imp 2850 89
all 2851
imp 2852 89
+ 519 1
= 2854 2368
imp 2855 89
all 2856
imp 2857 89
= 2410 5
imp 2859 89
all 2860
imp 2861 89
= 2854 5
imp 2863 89
all 2864
imp 2865 89
imp 2862 2866
imp 2858 2867
= 2759 17
imp 2869 89
all 2870
imp 2871 89
= 2759 5
imp 2873 89
all 2874
imp 2875 89
imp 108 2876
imp 2872 2877
all 2878
spec 125 364 1594
spec 2879 563 2880
spec 2868 757 2881
spec 102 364 1594
mp 2853 2882 2883
mp 2334 2884 1594
mp 2849 1594 2885
spec 2844 17 2886
spec 2810 5 2887
mp 2349 2888 1594
mp 2795 2889 1594
refl 17
law 2891
subst 2783 17 2573 2890 2892
subst 2782 2573 17 2893 2777
subst 2572 2574 2570 2781 2894
= 2035 2277
imp 2896 89
all 2897
imp 2898 89
+ 2282 364
= 2139 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2899 2905
imp 2906 89
= 2330 2371
imp 2908 89
all 2909
imp 2910 89
+ 2377 512
= 2376 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
= 7 2371
imp 2920 89
all 2921
imp 2922 89
+ 2377 5
= 2376 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2930 89
imp 2931 1921
imp 2919 2932
= 169 2448
imp 2934 89
all 2935
imp 2936 89
+ 2454 17
= 2453 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2937 2943
imp 2944 89
= 7 2448
imp 2946 89
all 2947
imp 2948 89
+ 2454 5
= 2453 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 104
imp 2945 2958
all 2959
* 283 2453
s 2961
= 169 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 17
= 2528 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
= 7 2962
imp 2976 89
all 2977
imp 2978 89
+ 2967 5
= 2528 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2979 2985
imp 2986 89
imp 2987 104
imp 2975 2988
all 2989
all 2990
v n18
= 2992 462
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 460 2997
imp 2998 89
= 2992 617
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 616 3004
imp 3005 89
imp 3006 104
imp 2999 3007
all 3008
all 3009
all 3010
spec 630 2113 1594
spec 3011 979 3012
spec 2991 563 3013
spec 2960 127 3014
spec 2933 25 3015
mp 2907 3016 1594
mp 2290 3017 1594
subst 1921 25 2570 2895 3018
intro 3019
mp 2305 1594 1594
intro 3021
intro 3022
mp 2307 1594 3023
intro 3024
dne 3025
mp 2305 3020 3026
intro 3027
mp 2290 1594 1594
intro 3029
intro 3030
mp 2307 1594 3031
intro 3032
dne 3033
mp 2290 3028 3034
intro 3035
mp 2308 3036 1594
mp 2571 1594 3037
intro 3038
gen 3039
mp 2310 2569 3040
intro 3041
dne 3042
mp 2274 1594 3043
intro 3044
gen 3045
mp 2240 2272 3046
intro 3047
dne 3048
mp 2223 1594 3049
intro 3050
gen 3051
mp 2189 2221 3052
intro 3053
dne 3054
intro 3055
intro 3056
gen 3057
gen 3058
intro 3059
intro 3060
gen 3061
mp 1894 2172 3062
mp 1794 1856 3063
intro 3064
intro 3065
intro 3066
intro 3067
intro 3068
gen 3069
gen 3070
gen 3071
gen 3072
gen 3073
gen 3074
gen 3075
gen 3076
mp 1562 1782 3077
intro 3078
spec 214 1 1594
spec 213 51 3080
mp 770 3081 1594
= 0 1
imp 3083 89
imp 3084 229
imp 97 3085
spec 210 0 1594
spec 3086 1 3087
spec 97 1 1594
mp 97 3088 3089
refl 0
law 3091
subst 191 0 1 1594 3092
mp 191 1594 3093
intro 3094
mp 3084 3090 3095
mp 229 3082 3096
intro 3097
intro 3098
gen 3099
mp 1431 3079 3100
intro 3101
imp 1012 89
all 3103
imp 766 89
all 3105
imp 3106 89
= 785 318
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 307 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
all 3117
spec 335 512 1594
spec 3118 364 3119
spec 3107 5 3120
* 561 512
s 3122
= 7 3123
imp 3124 89
all 3125
imp 3126 89
* 1 3123
+ 3128 5
= 519 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3127 3134
imp 3135 89
imp 3136 89
all 3137
imp 699 89
all 3139
imp 3140 89
= 757 318
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 307 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
all 3151
spec 335 364 1594
spec 3152 127 3153
spec 3141 17 3154
= 169 17
imp 3156 89
all 3157
imp 3158 89
spec 181 5 1594
= 665 17
imp 3161 89
all 3162
imp 3163 89
imp 108 1568
imp 3164 3165
= 562 17
imp 3167 89
all 3168
imp 3169 89
imp 108 1620
imp 3170 3171
all 3172
spec 125 6 1594
spec 3173 1 3174
spec 3166 5 3175
= 881 1097
imp 3177 89
all 3178
imp 3179 89
+ 1102 168
= 757 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3180 3186
imp 3187 89
+ 823 1
= 3189 1812
imp 3190 89
all 3191
imp 3192 89
+ 1817 283
= 785 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3193 3199
imp 3200 89
imp 1840 1745
imp 3201 3202
* 2368 785
s 3204
= 169 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 17
= 955 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
* 2368 690
s 3219
= 7 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 5
= 757 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
imp 3233 104
imp 3218 3234
all 3235
spec 3236 6 1594
spec 3203 1 3237
* 6 757
s 3239
= 3189 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 283
= 785 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
* 1504 690
s 3254
= 881 3255
imp 3256 89
all 3257
imp 3258 89
* 1 3255
+ 3260 168
= 757 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3259 3266
imp 3267 89
* 1504 512
s 3269
= 7 3270
imp 3271 89
all 3272
imp 3273 89
* 1 3270
+ 3275 5
= 519 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3274 3281
imp 3282 89
imp 3283 89
imp 3268 3284
* 561 690
s 3286
= 169 3287
imp 3288 89
all 3289
imp 3290 89
* 1 3287
+ 3292 17
= 757 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3291 3298
imp 3299 89
* 561 785
s 3301
= 867 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 51
= 955 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
= 562 364
imp 3316 89
all 3317
imp 3318 89
= 2035 512
imp 3320 89
all 3321
imp 3322 89
* 563 955
s 3324
= 867 3325
imp 3326 89
all 3327
imp 3328 89
* 1 3325
+ 3330 51
= 979 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3329 3336
imp 3337 89
* 563 757
s 3339
= 665 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 112
= 785 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
* 563 519
s 3354
= 7 3355
imp 3356 89
all 3357
imp 3358 89
* 1 3355
+ 3360 5
= 690 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3359 3366
imp 3367 89
s 563
* 3369 757
s 3370
= 3189 3371
imp 3372 89
all 3373
imp 3374 89
* 1 3371
+ 3376 283
= 785 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3375 3382
imp 3383 89
* 3369 519
s 3385
= 7 3386
imp 3387 89
all 3388
imp 3389 89
* 1 3386
+ 3391 5
= 690 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3390 3397
imp 3398 89
imp 3399 89
imp 3384 3400
imp 3401 89
imp 3368 3402
imp 3353 3403
imp 3338 3404
imp 3323 3405
= 2330 519
imp 3407 89
all 3408
imp 3409 89
* 1810 979
s 3411
= 867 3412
imp 3413 89
all 3414
imp 3415 89
* 1 3412
+ 3417 51
= 2113 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3416 3423
imp 3424 89
* 1810 785
s 3426
= 169 3427
imp 3428 89
all 3429
imp 3430 89
* 1 3427
+ 3432 17
= 955 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3431 3438
imp 3439 89
* 1810 690
s 3441
= 7 3442
imp 3443 89
all 3444
imp 3445 89
* 1 3442
+ 3447 5
= 757 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3446 3453
imp 3454 89
* 2275 785
s 3456
= 881 3457
imp 3458 89
all 3459
imp 3460 89
* 1 3457
+ 3462 168
= 955 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3461 3468
imp 3469 89
* 2275 690
s 3471
= 7 3472
imp 3473 89
all 3474
imp 3475 89
* 1 3472
+ 3477 5
= 757 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3476 3483
imp 3484 89
imp 3485 89
imp 3470 3486
imp 3487 89
imp 3455 3488
imp 3440 3489
imp 3425 3490
imp 3410 3491
all 3492
= 665 690
imp 3494 89
all 3495
imp 3496 89
= 867 2508
imp 3498 89
all 3499
imp 3500 89
+ 2513 51
= 2139 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3501 3507
imp 3508 89
= 169 974
imp 3510 89
all 3511
imp 3512 89
+ 980 17
= 979 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
= 7 780
imp 3522 89
all 3523
imp 3524 89
+ 786 5
= 785 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3525 3531
imp 3532 89
* 823 955
s 3534
= 881 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 168
= 979 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
= 7 1014
imp 3549 89
all 3550
imp 3551 89
+ 1019 5
= 785 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3552 3558
imp 3559 89
imp 3560 89
imp 3548 3561
imp 3562 89
imp 3533 3563
imp 3521 3564
imp 3509 3565
imp 3497 3566
all 3567
all 3568
spec 3569 112 1594
spec 3493 5 3570
spec 3406 1 3571
= 2035 5
imp 3573 89
all 3574
imp 3575 89
spec 92 283 1594
subst 3576 283 127 1594 3577
mp 3319 3572 3578
= 7 3325
imp 3580 89
all 3581
imp 3582 89
+ 3330 5
= 979 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3583 3589
imp 3590 89
= 113 51
imp 3592 89
all 3593
imp 3594 89
= 112 1
imp 363 3596
imp 635 3597
spec 214 17 1594
spec 3598 51 3599
= 665 3302
imp 3601 89
all 3602
imp 3603 89
+ 3307 112
= 955 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
imp 3591 770
imp 3323 3613
= 169 519
imp 3615 89
all 3616
imp 3617 89
imp 2204 770
imp 3618 3619
all 3620
spec 3621 112 1594
spec 3614 17 3622
mp 3319 3623 3578
mp 3612 3624 1594
mp 3595 3600 3625
= 0 17
imp 3627 89
= 2 112
imp 3629 89
all 3630
imp 3631 89
spec 3086 17 3087
spec 97 17 1594
mp 3632 3633 3634
= 17 0
subst 191 0 17 1594 3092
mp 3636 1594 3637
intro 3638
mp 3628 3635 3639
mp 493 3626 3640
subst 3591 17 51 3641 1594
mp 3315 3579 3642
mp 3300 3643 1594
mp 3136 3644 1594
mp 3268 1594 1594
intro 3646
intro 3647
mp 3285 3645 3648
intro 3649
dne 3650
subst 3253 283 127 1594 3651
mp 3188 3238 3652
* 6 519
s 3654
= 169 3655
imp 3656 89
all 3657
imp 3658 89
* 1 3655
+ 3660 17
= 690 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3659 3666
imp 3667 89
mp 3283 1594 1594
intro 3669
intro 3670
mp 3285 3645 3671
intro 3672
dne 3673
subst 3668 283 127 1594 3674
mp 1125 3653 3675
spec 92 6 1594
subst 1568 6 1 3676 3677
mp 186 3176 3678
= 128 364
imp 3680 89
all 3681
imp 3682 89
= 1787 512
imp 3684 89
all 3685
imp 3686 89
imp 3368 264
imp 3353 3688
imp 3687 3689
= 2845 519
imp 3691 89
all 3692
imp 3693 89
imp 3455 204
imp 3440 3695
imp 3694 3696
all 3697
= 113 690
imp 3699 89
all 3700
imp 3701 89
imp 3533 204
imp 3521 3703
imp 3702 3704
all 3705
all 3706
spec 3707 112 1594
spec 3698 5 3708
spec 3690 1 3709
= 128 561
imp 3711 89
all 3712
imp 3713 89
= 1787 563
imp 3715 89
all 3716
imp 3717 89
= 1787 5
imp 3719 89
all 3720
imp 3721 89
imp 3576 3722
imp 3718 3723
= 2845 17
imp 3725 89
all 3726
imp 3727 89
= 2845 5
imp 3729 89
all 3730
imp 3731 89
imp 108 3732
imp 3728 3733
all 3734
spec 125 112 1594
spec 3735 283 3736
spec 3724 127 3737
spec 102 112 1594
mp 3714 3738 3739
mp 3319 3740 3578
mp 3683 3710 3741
mp 3300 3742 1594
mp 3136 3743 1594
mp 204 3679 3744
mp 3159 3160 3745
mp 89 1594 3746
intro 3747
gen 3748
mp 3138 3155 3749
intro 3750
dne 3751
mp 89 1594 3752
intro 3753
gen 3754
mp 3104 3121 3755
intro 3756
dne 3757
intro 3758
dne 3759
mp 191 1594 3760
intro 3761
mp 191 1594 1594
intro 3763
mp 192 3762 3764
intro 3765
dne 3766
intro 3767
intro 3768
intro 3769
intro 3770
intro 3771
intro 3772
intro 3773
intro 3774
intro 3775
gen 3776
gen 3777
gen 3778
gen 3779
gen 3780
gen 3781
gen 3782
gen 3783
gen 3784
mp 1428 3102 3785
intro 3786
imp 1964 770
imp 493 3788
spec 1224 0 1594
spec 3789 1 3790
mp 225 3791 1594
mp 1382 3792 1594
mp 770 3081 3793
mp 229 3794 3096
mp 1383 1594 3795
intro 3796
= 216 0
imp 3798 89
all 3799
imp 3800 89
spec 181 0 1594
= 216 51
imp 3803 89
all 3804
imp 3805 89
imp 229 229
imp 3806 3807
imp 108 229
imp 225 3809
all 3810
spec 125 51 1594
spec 3811 51 3812
spec 3808 0 3813
spec 220 0 1594
mp 3806 3814 3815
* 866 112
s 3817
= 867 3818
imp 3819 89
all 3820
imp 3821 89
* 1 3818
+ 3823 51
= 127 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 3822 3829
imp 3830 89
* 866 364
s 3832
= 216 3833
imp 3834 89
all 3835
imp 3836 89
* 1 3833
+ 3838 0
= 512 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3837 3844
imp 3845 89
* 866 512
s 3847
= 216 3848
imp 3849 89
all 3850
imp 3851 89
* 1 3848
+ 3853 0
= 519 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3852 3859
imp 3860 89
* 866 127
s 3862
= 7 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 5
= 364 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
= 8 0
imp 3877 89
all 3878
imp 3879 89
imp 3876 3880
imp 3861 3881
imp 493 3882
* 866 519
s 3884
= 169 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 17
= 690 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
= 7 3833
imp 3899 89
all 3900
imp 3901 89
+ 3838 5
= 512 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3902 3908
imp 3909 89
imp 3910 204
imp 3898 3911
imp 359 3912
all 3913
spec 1366 51 1594
spec 3914 0 3915
spec 3883 51 3916
mp 225 3917 1594
imp 3831 89
imp 3846 3919
= 216 1939
imp 3921 89
all 3922
imp 3923 89
+ 1944 0
= 757 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3924 3930
imp 3931 89
= 7 718
imp 3933 89
all 3934
imp 3935 89
+ 723 5
= 364 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3936 3942
imp 3943 89
= 840 3863
imp 3945 89
all 3946
imp 3947 89
+ 3868 6
= 364 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3948 3954
imp 3955 89
imp 3956 89
imp 3861 3957
imp 3958 89
imp 3944 3959
imp 948 3960
imp 3932 3961
imp 493 3962
= 216 1900
imp 3964 89
all 3965
imp 3966 89
+ 1905 0
= 785 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3967 3973
imp 3974 89
= 169 1369
imp 3976 89
all 3977
imp 3978 89
+ 1374 17
= 690 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3979 3985
imp 3986 89
= 7 1174
imp 3988 89
all 3989
imp 3990 89
+ 1179 5
= 512 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3991 3997
imp 3998 89
= 840 3833
imp 4000 89
all 4001
imp 4002 89
+ 3838 6
= 512 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4003 4009
imp 4010 89
imp 4011 89
imp 3898 4012
imp 4013 89
imp 3999 4014
imp 3987 4015
imp 3975 4016
imp 359 4017
all 4018
spec 1310 0 1594
spec 4019 0 4020
spec 3963 0 4021
mp 225 4022 1594
subst 1964 1 0 1594 1594
mp 1937 4023 4024
mp 1187 4025 1594
mp 1202 4026 1594
mp 3846 1594 1594
intro 4028
intro 4029
mp 3920 4027 4030
intro 4031
dne 4032
mp 3846 3918 4033
mp 3831 1594 1594
intro 4035
intro 4036
mp 3920 4027 4037
intro 4038
dne 4039
mp 3831 4034 4040
mp 3801 3816 4041
mp 3801 3802 4042
intro 4043
dne 4044
mp 1383 1594 4045
intro 4046
mp 192 3797 4047
intro 4048
dne 4049
intro 4050
intro 4051
intro 4052
intro 4053
intro 4054
intro 4055
intro 4056
intro 4057
gen 4058
gen 4059
gen 4060
gen 4061
gen 4062
gen 4063
gen 4064
gen 4065
mp 1399 3787 4066
intro 4067
= 665 1445
imp 4069 89
all 4070
imp 4071 89
+ 1450 112
= 690 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 1473 1920
imp 4080 4081
spec 1128 5 1594
spec 4082 1 4083
mp 1144 4084 1594
mp 624 4085 1594
intro 4086
intro 4087
intro 4088
gen 4089
gen 4090
gen 4091
gen 4092
gen 4093
gen 4094
gen 4095
mp 1172 4068 4096
intro 4097
* 866 17
= 4099 1
+ 5 5
+ 17 17
= 4102 1
imp 1473 372
imp 4080 4104
imp 1125 360
imp 1110 4106
all 4107
= 113 112
imp 4109 89
all 4110
imp 4111 89
imp 1012 201
imp 1000 4113
all 4114
all 4115
imp 363 4116
imp 2255 770
imp 750 4118
all 4119
all 4120
= 216 2108
imp 4122 89
all 4123
imp 4124 89
+ 2114 0
= 2113 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4125 4131
imp 4132 89
= 840 1273
imp 4134 89
all 4135
imp 4136 89
+ 1278 6
= 757 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4137 4143
imp 4144 89
imp 4145 89
imp 1875 4146
imp 4147 89
imp 1501 4148
imp 1489 4149
imp 4133 4150
imp 778 4151
all 4152
all 4153
all 4154
= 867 2108
imp 4156 89
all 4157
imp 4158 89
+ 2114 51
= 2113 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4159 4165
imp 4166 89
= 881 1862
imp 4168 89
all 4169
imp 4170 89
+ 1867 168
= 955 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4171 4177
imp 4178 89
imp 1887 89
imp 4179 4180
imp 4181 89
imp 1501 4182
imp 1489 4183
imp 4167 4184
imp 778 4185
all 4186
all 4187
all 4188
imp 1501 201
imp 1489 4190
all 4191
all 4192
imp 204 4193
all 4194
imp 4189 4195
imp 4155 4196
imp 4121 4197
imp 1187 4198
imp 1937 4199
= 519 739
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 737 4205
imp 4206 89
imp 750 3619
all 4208
all 4209
= 216 2508
imp 4211 89
all 4212
imp 4213 89
+ 2513 0
= 2139 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4214 4220
imp 4221 89
= 785 815
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 813 4227
imp 4228 89
= 169 3535
imp 4230 89
all 4231
imp 4232 89
+ 3540 17
= 979 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4233 4239
imp 4240 89
= 785 848
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 846 4246
imp 4247 89
imp 4248 89
imp 4241 4249
imp 4250 89
imp 4229 4251
imp 3521 4252
imp 4222 4253
imp 778 4254
all 4255
all 4256
all 4257
= 785 898
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 897 4263
imp 4264 89
imp 4265 89
imp 3548 4266
imp 4267 89
imp 4229 4268
imp 3521 4269
imp 3509 4270
imp 778 4271
all 4272
all 4273
all 4274
imp 4229 201
imp 3521 4276
all 4277
all 4278
imp 204 4279
all 4280
imp 4275 4281
imp 4258 4282
imp 4210 4283
imp 4207 4284
imp 3932 4285
all 4286
* 168 2113
s 4288
= 7 4289
imp 4290 89
all 4291
imp 4292 89
* 1 4289
+ 4294 5
= 2139 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4293 4300
imp 4301 89
imp 4302 770
imp 750 4303
all 4304
all 4305
= 216 2652
imp 4307 89
all 4308
imp 4309 89
+ 2657 0
= 2376 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4310 4316
imp 4317 89
* 823 979
s 4319
= 169 4320
imp 4321 89
all 4322
imp 4323 89
* 1 4320
+ 4325 17
= 2113 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4324 4331
imp 4332 89
imp 4333 856
imp 4334 89
imp 822 4335
imp 2122 4336
imp 4318 4337
imp 778 4338
all 4339
all 4340
all 4341
= 867 2652
imp 4343 89
all 4344
imp 4345 89
+ 2657 51
= 2376 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4346 4352
imp 4353 89
= 881 4320
imp 4355 89
all 4356
imp 4357 89
+ 4325 168
= 2113 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4358 4364
imp 4365 89
imp 4366 906
imp 4367 89
imp 822 4368
imp 2122 4369
imp 4354 4370
imp 778 4371
all 4372
all 4373
all 4374
imp 2122 916
all 4376
all 4377
imp 204 4378
all 4379
imp 4375 4380
imp 4342 4381
imp 4306 4382
imp 746 4383
imp 3975 4384
all 4385
all 4386
= 955 724
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 722 4392
imp 4393 89
* 168 2139
s 4395
= 7 4396
imp 4397 89
all 4398
imp 4399 89
* 1 4396
+ 4401 5
= 2376 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4400 4407
imp 4408 89
imp 4409 770
imp 750 4410
all 4411
all 4412
= 216 2493
imp 4414 89
all 4415
imp 4416 89
+ 2498 0
= 2453 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4417 4423
imp 4424 89
= 2139 802
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 800 4430
imp 4431 89
= 2139 831
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 829 4437
imp 4438 89
imp 4439 856
imp 4440 89
imp 822 4441
imp 4432 4442
imp 4425 4443
imp 778 4444
all 4445
all 4446
all 4447
= 867 2493
imp 4449 89
all 4450
imp 4451 89
+ 2498 51
= 2453 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4452 4458
imp 4459 89
= 2139 886
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 885 4465
imp 4466 89
imp 4467 906
imp 4468 89
imp 822 4469
imp 4432 4470
imp 4460 4471
imp 778 4472
all 4473
all 4474
all 4475
imp 4432 916
all 4477
all 4478
imp 204 4479
all 4480
imp 4476 4481
imp 4448 4482
imp 4413 4483
imp 746 4484
imp 4394 4485
all 4486
all 4487
all 4488
* 168 2376
s 4490
= 7 4491
imp 4492 89
all 4493
imp 4494 89
* 1 4491
+ 4496 5
= 2453 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4495 4502
imp 4503 89
imp 4504 770
imp 750 4505
all 4506
all 4507
= 216 2962
imp 4509 89
all 4510
imp 4511 89
+ 2967 0
= 2528 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4512 4518
imp 4519 89
imp 4520 860
imp 778 4521
all 4522
all 4523
all 4524
= 867 2962
imp 4526 89
all 4527
imp 4528 89
+ 2967 51
= 2528 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4529 4535
imp 4536 89
imp 4537 910
imp 778 4538
all 4539
all 4540
all 4541
imp 4542 921
imp 4525 4543
imp 4508 4544
imp 746 4545
imp 731 4546
all 4547
all 4548
all 4549
all 4550
= 2528 759
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 756 4556
imp 4557 89
imp 4558 770
imp 750 4559
all 4560
all 4561
= 2992 787
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 784 4567
imp 4568 89
imp 4569 860
imp 778 4570
all 4571
all 4572
all 4573
= 2992 872
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 871 4579
imp 4580 89
imp 4581 910
imp 778 4582
all 4583
all 4584
all 4585
imp 4586 921
imp 4574 4587
imp 4562 4588
imp 746 4589
imp 731 4590
all 4591
all 4592
all 4593
all 4594
all 4595
spec 932 690 1594
spec 4596 519 4597
spec 4551 512 4598
spec 4489 364 4599
spec 4387 127 4600
spec 4287 112 4601
spec 4200 17 4602
mp 948 4603 1594
mp 731 4604 1594
mp 968 4605 1594
mp 1049 4606 1594
mp 1095 4607 1594
spec 4117 17 4608
spec 92 17 1594
mp 4112 4609 4610
spec 4108 5 4611
spec 4105 1 4612
mp 1144 4613 1594
mp 624 4614 1594
+ 1 1
= 4616 13
= 1 17
refl 5
law 4619
subst 4618 5 1 4086 4620
refl 4616
law 4622
subst 4617 1 5 4621 4623
subst 4103 8 17 4615 4624
+ 51 51
* 4626 5
* 4626 17
= 4628 1
* 51 5
+ 4630 4630
+ 732 732
= 4632 1
+ 5 4630
+ 17 732
= 4635 25
spec 56 5 1594
refl 4634
law 4638
subst 4636 4630 5 4637 4639
+ 1 732
= 4632 4641
refl 4631
law 4643
subst 4642 4630 5 4637 4644
subst 4633 4634 4101 4640 4645
* 4626 1
+ 55 55
= 4647 4648
* 1693 1
+ 55 59
= 4650 4651
all 4652
spec 80 51 1594
spec 4653 51 4654
spec 4649 5 4655
subst 4629 4631 4101 4646 4656
* 1 17
= 4099 4658
= 1 4626
= 4626 1
+ 51 0
s 4662
= 4663 193
add0 51
law 4665
refl 4663
law 4667
subst 4664 4662 51 4666 4668
addS 51 0
law 4670
subst 4661 4663 866 4669 4671
refl 4626
law 4673
subst 4660 4626 866 4672 4674
refl 1145
law 4676
subst 4659 866 4626 4675 4677
subst 4100 4627 4101 4657 4678
subst 4100 4101 17 4625 4679
intro 4680
intro 4681
intro 4682
intro 4683
intro 4684
intro 4685
intro 4686
intro 4687
gen 4688
gen 4689
gen 4690
gen 4691
gen 4692
gen 4693
gen 4694
gen 4695
gen 4696
mp 1163 4098 4697
intro 4698
= 8 168
imp 905 4700
imp 838 4701
all 4702
all 4703
imp 379 4704
imp 920 4705
all 4706
= 169 935
imp 4708 89
all 4709
imp 4710 89
+ 940 17
= 519 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
imp 3944 3877
imp 4719 4720
all 4721
all 4722
imp 97 4723
ind 920
= 13 0
imp 1382 1920
imp 1443 4727
all 1966
imp 3533 104
imp 1000 4730
all 4731
all 4732
= 955 462
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 460 4738
imp 4739 89
= 955 617
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 616 4745
imp 4746 89
imp 4747 104
imp 4740 4748
all 4749
all 4750
all 4751
spec 630 512 1594
spec 4752 364 4753
spec 4733 0 4754
spec 4729 5 4755
spec 4728 0 4756
mp 4719 4757 1594
mp 948 4758 1594
subst 4618 5 0 4759 4620
= 2 0
= 169 1174
imp 4762 89
all 4763
imp 4764 89
+ 1179 17
= 512 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4765 4771
imp 4772 89
imp 3999 104
imp 4773 4774
= 7 935
imp 4776 89
all 4777
imp 4778 89
+ 940 5
= 519 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4779 4785
imp 4786 89
imp 4787 104
imp 4719 4788
all 4789
imp 1012 104
imp 809 4791
all 4792
all 4793
= 757 462
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 460 4799
imp 4800 89
= 757 617
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 616 4806
imp 4807 89
imp 4808 104
imp 4801 4809
all 4810
all 4811
all 4812
spec 630 127 1594
spec 4813 112 4814
spec 4794 0 4815
spec 4790 1 4816
spec 4775 0 4817
mp 3944 4818 1594
mp 731 4819 1594
subst 1925 1 0 4820 2025
add0 0
law 4822
subst 4761 0 1 4821 4823
subst 4726 0 5 4760 4824
intro 4825
intro 4826
gen 4827
gen 4828
intro 4829
mp 4724 4725 4830
= 7 3302
imp 4832 89
all 4833
imp 4834 89
+ 3307 5
= 955 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4843 89
all 4844
spec 2258 17 2271
= 18 283
= 7 3340
imp 4848 89
all 4849
imp 4850 89
+ 3345 5
= 785 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4851 4857
imp 4858 89
imp 4859 89
all 4860
imp 964 89
all 4862
imp 4863 89
= 979 318
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 307 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
all 4874
spec 335 690 1594
spec 4875 519 4876
spec 4864 112 4877
= 1623 561
imp 3455 89
all 4880
imp 1221 89
all 4882
imp 4883 89
= 955 318
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 307 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
all 4894
spec 335 519 1594
spec 4895 512 4896
spec 4884 127 4897
+ 127 112
= 4899 563
imp 3636 89
+ 1 127
= 4902 1810
= 1 364
= 2035 3457
imp 4905 89
all 4906
imp 4907 89
+ 3462 364
= 955 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4908 4914
imp 4915 89
* 2369 955
s 4917
= 2330 4918
imp 4919 89
all 4920
imp 4921 89
* 1 4918
+ 4923 512
= 979 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
= 7 4918
imp 4932 89
all 4933
imp 4934 89
+ 4923 5
= 979 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4935 4941
imp 4942 89
imp 4943 1921
imp 4931 4944
* 2446 979
s 4946
= 169 4947
imp 4948 89
all 4949
imp 4950 89
* 1 4947
+ 4952 17
= 2113 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4951 4958
imp 4959 89
= 7 4947
imp 4961 89
all 4962
imp 4963 89
+ 4952 5
= 2113 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4964 4970
imp 4971 89
imp 4972 104
imp 4960 4973
all 4974
= 169 2508
imp 4976 89
all 4977
imp 4978 89
+ 2513 17
= 2139 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4979 4985
imp 4986 89
imp 2521 104
imp 4987 4988
all 4989
all 4990
= 2376 462
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 460 4996
imp 4997 89
= 2376 617
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 616 5003
imp 5004 89
imp 5005 104
imp 4998 5006
all 5007
all 5008
all 5009
spec 630 785 1594
spec 5010 757 5011
spec 4991 563 5012
spec 4975 127 5013
spec 4945 6 5014
mp 4916 5015 1594
= 2410 690
imp 5017 89
all 5018
imp 5019 89
* 2368 2113
s 5021
= 867 5022
imp 5023 89
all 5024
imp 5025 89
* 1 5022
+ 5027 51
= 2139 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5026 5033
imp 5034 89
* 2368 955
s 5036
= 665 5037
imp 5038 89
all 5039
imp 5040 89
* 1 5037
+ 5042 112
= 979 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
* 2368 757
s 5051
= 7 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 5
= 785 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
= 3189 4918
imp 5066 89
all 5067
imp 5068 89
+ 4923 283
= 979 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
* 2369 757
s 5078
= 7 5079
imp 5080 89
all 5081
imp 5082 89
* 1 5079
+ 5084 5
= 785 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5083 5090
imp 5091 89
imp 5092 89
imp 5077 5093
imp 5094 89
imp 5065 5095
imp 5050 5096
imp 5035 5097
imp 5020 5098
+ 2445 1
= 5100 757
imp 5101 89
all 5102
imp 5103 89
* 2445 2139
s 5105
= 867 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 51
= 2376 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
* 2445 979
s 5120
= 169 5121
imp 5122 89
all 5123
imp 5124 89
* 1 5121
+ 5126 17
= 2113 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5125 5132
imp 5133 89
* 2445 785
s 5135
= 7 5136
imp 5137 89
all 5138
imp 5139 89
* 1 5136
+ 5141 5
= 955 5142
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 5140 5147
imp 5148 89
= 881 4947
imp 5150 89
all 5151
imp 5152 89
+ 4952 168
= 2113 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5153 5159
imp 5160 89
* 2446 785
s 5162
= 7 5163
imp 5164 89
all 5165
imp 5166 89
* 1 5163
+ 5168 5
= 955 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
imp 5176 89
imp 5161 5177
imp 5178 89
imp 5149 5179
imp 5134 5180
imp 5119 5181
imp 5104 5182
all 5183
= 665 785
imp 5185 89
all 5186
imp 5187 89
= 7 974
imp 5189 89
all 5190
imp 5191 89
+ 980 5
= 979 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5192 5198
imp 5199 89
* 823 2113
s 5201
= 881 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 168
= 2139 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
= 7 3535
imp 5216 89
all 5217
imp 5218 89
+ 3540 5
= 979 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5219 5225
imp 5226 89
imp 5227 89
imp 5215 5228
imp 5229 89
imp 5200 5230
imp 4987 5231
imp 4460 5232
imp 5188 5233
all 5234
all 5235
spec 5236 364 1594
spec 5184 5 5237
spec 5099 1 5238
mp 3410 5239 1594
= 7 5022
imp 5241 89
all 5242
imp 5243 89
+ 5027 5
= 2139 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5244 5250
imp 5251 89
= 665 3412
imp 5253 89
all 5254
imp 5255 89
+ 3417 112
= 2113 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 5256 5262
imp 5263 89
imp 5252 770
imp 5020 5265
= 169 757
imp 5267 89
all 5268
imp 5269 89
imp 5270 4410
all 5271
spec 5272 364 1594
spec 5266 17 5273
mp 3410 5274 1594
mp 5264 5275 1594
mp 3595 3600 5276
mp 493 5277 3640
subst 5252 17 51 5278 1594
mp 3425 5240 5279
mp 3440 5280 1594
mp 3455 5281 1594
mp 3470 1594 1594
intro 5283
intro 5284
mp 3487 5282 5285
intro 5286
dne 5287
mp 3470 5016 5288
refl 127
law 5290
subst 4904 127 6 5289 5291
= 169 1810
= 1 127
= 562 3472
imp 5295 89
all 5296
imp 5297 89
+ 3477 127
= 757 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5298 5304
imp 5305 89
= 2035 5079
imp 5307 89
all 5308
imp 5309 89
+ 5084 364
= 785 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5310 5316
imp 5317 89
= 127 1
imp 5092 5319
imp 5318 5320
= 169 5163
imp 5322 89
all 5323
imp 5324 89
+ 5168 17
= 955 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5325 5331
imp 5332 89
imp 5176 104
imp 5333 5334
all 5335
imp 5200 104
imp 3521 5337
all 5338
all 5339
= 2113 462
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 460 5345
imp 5346 89
= 2113 617
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 616 5352
imp 5353 89
imp 5354 104
imp 5347 5355
all 5356
all 5357
all 5358
spec 630 690 1594
spec 5359 519 5360
spec 5340 563 5361
spec 5336 112 5362
spec 5321 1 5363
mp 5306 5364 1594
mp 3485 1594 1594
intro 5366
intro 5367
mp 3487 5282 5368
intro 5369
dne 5370
mp 3485 5365 5371
refl 112
law 5373
subst 5294 112 1 5372 5374
= 1621 1
= 193 1810
= 25 512
imp 5065 5378
imp 5050 5379
= 8 519
imp 5149 5381
imp 5134 5382
all 5383
spec 2868 512 2881
mp 2853 5385 2883
mp 3410 5386 1594
mp 3694 1594 5387
spec 5384 5 5388
spec 5380 1 5389
mp 3440 5390 1594
mp 3455 5391 1594
subst 2582 8 364 5392 2709
refl 563
law 5394
subst 5377 364 8 5393 5395
+ 51 13
= 1 1520
= 1520 1
+ 13 51
= 1634 1
+ 1 1693
+ 5 216
= 5403 1695
spec 34 1 1594
spec 33 51 5405
spec 5404 5 5406
+ 1 1746
= 1651 8
refl 5408
law 5410
subst 5409 1746 1693 1749 5411
+ 1630 1
= 5413 31
spec 23 1 1594
spec 22 5 5415
spec 5414 51 5416
subst 5401 5408 5402 5412 5417
subst 5401 5402 5397 5407 5418
s 13
= 1 1634
+ 13 0
s 5422
+ 1630 0
s 5424
= 5425 193
add0 13
law 5427
refl 5423
law 5429
subst 5426 5422 13 5428 5430
addS 13 0
law 5432
subst 5401 5423 5420 5431 5433
refl 5400
law 5435
subst 5421 5400 5420 5434 5436
= 1520 193
refl 9
law 5439
subst 5438 8 13 2745 5440
subst 5399 5420 5400 5437 5441
subst 5399 5400 5397 5419 5442
subst 5398 9 5397 5443 5440
= 1680 1
= 1684 216
refl 1695
law 5447
subst 5446 8 13 2745 5448
spec 1741 1 1742
subst 5445 1695 5397 5449 5450
= 1621 13
refl 7
law 5453
subst 5452 6 1693 1766 5454
subst 5376 1694 5397 5451 5455
subst 5376 5397 9 5444 5456
subst 5376 9 563 5396 5457
subst 5293 1 112 5375 5458
subst 4903 6 127 5292 5459
mp 4900 1594 5460
intro 5461
= 169 3457
imp 5463 89
all 5464
imp 5465 89
+ 3462 17
= 955 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5466 5472
imp 5473 89
spec 4945 5 5014
mp 4916 5475 1594
= 840 3472
imp 5477 89
all 5478
imp 5479 89
+ 3477 6
= 757 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5480 5486
imp 5487 89
imp 5488 89
imp 5474 5489
= 216 3412
imp 5491 89
all 5492
imp 5493 89
+ 3417 0
= 2113 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5494 5500
imp 5501 89
= 216 5022
imp 5503 89
all 5504
imp 5505 89
+ 5027 0
= 2139 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
= 665 4918
imp 5515 89
all 5516
imp 5517 89
+ 4923 112
= 979 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
= 840 5079
imp 5527 89
all 5528
imp 5529 89
+ 5084 6
= 785 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5530 5536
imp 5537 89
imp 5538 89
imp 5526 5539
imp 5540 89
imp 5065 5541
imp 5050 5542
imp 5514 5543
imp 5020 5544
= 216 5106
imp 5546 89
all 5547
imp 5548 89
+ 5111 0
= 2376 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 5549 5555
imp 5556 89
= 840 5163
imp 5558 89
all 5559
imp 5560 89
+ 5168 6
= 955 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5561 5567
imp 5568 89
imp 5569 89
imp 4960 5570
imp 5571 89
imp 5149 5572
imp 5134 5573
imp 5557 5574
imp 5104 5575
all 5576
= 169 5202
imp 5578 89
all 5579
imp 5580 89
+ 5207 17
= 2139 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5581 5587
imp 5588 89
= 840 3535
imp 5590 89
all 5591
imp 5592 89
+ 3540 6
= 979 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5593 5599
imp 5600 89
imp 5601 89
imp 5589 5602
imp 5603 89
imp 5200 5604
imp 4987 5605
imp 4425 5606
imp 5188 5607
all 5608
all 5609
spec 5610 364 1594
spec 5577 5 5611
spec 5545 1 5612
mp 3410 5613 1594
subst 5252 17 0 1594 1594
mp 5502 5614 5615
mp 3440 5616 1594
mp 3455 5617 1594
mp 5474 1594 1594
intro 5619
intro 5620
mp 5490 5618 5621
intro 5622
dne 5623
mp 5474 5476 5624
subst 4904 127 5 5625 5291
= 25 1810
spec 5321 193 5363
mp 5306 5628 1594
mp 5488 1594 1594
intro 5630
intro 5631
mp 5490 5618 5632
intro 5633
dne 5634
mp 5488 5629 5635
subst 5294 112 193 5636 5374
+ 17 6
= 5638 1
+ 17 1693
= 5640 1
spec 1642 1 1648
subst 5641 1695 5397 5449 5642
= 5638 25
= 6 1
spec 15 1 1594
spec 14 51 5646
= 1 1746
= 1746 1
+ 1 0
s 5650
= 1753 193
add0 1
law 5653
refl 5651
law 5655
subst 5652 5650 1 5654 5656
addS 1 0
law 5658
subst 5649 5651 193 5657 5659
refl 1672
law 5661
subst 5648 1672 193 5660 5662
subst 5645 1672 216 5647 5663
+ 5 193
refl 5665
law 5666
subst 5644 193 216 5664 5667
subst 5639 5403 5397 5643 5668
subst 5639 5397 9 5444 5669
subst 5639 9 563 5396 5670
subst 5627 193 112 5637 5671
subst 4903 5 127 5626 5672
mp 4900 1594 5673
intro 5674
mp 4901 5462 5675
intro 5676
dne 5677
mp 4900 1594 5678
intro 5679
gen 5680
mp 4881 4898 5681
intro 5682
dne 5683
mp 4879 1594 5684
intro 5685
gen 5686
mp 4861 4878 5687
intro 5688
dne 5689
mp 4847 1594 5690
intro 5691
gen 5692
mp 4845 4846 5693
intro 5694
dne 5695
intro 5696
intro 5697
gen 5698
gen 5699
intro 5700
intro 5701
gen 5702
mp 4707 4831 5703
intro 5704
intro 5705
intro 5706
intro 5707
intro 5708
gen 5709
gen 5710
gen 5711
gen 5712
gen 5713
gen 5714
gen 5715
mp 933 4699 5716
intro 5717
imp 363 268
imp 229 5719
all 5720
+ 364 17
+ 5722 1
= 5723 5
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5721 5728
imp 5729 89
imp 5730 89
imp 229 5731
imp 5732 89
imp 5733 89
all 5734
+ 512 112
+ 5736 1
= 5737 5
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 271 5742
imp 5743 89
imp 5744 89
imp 229 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
spec 281 113 1594
spec 5750 5 5751
* 563 5
s 5753
= 562 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 127
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
imp 766 325
imp 3618 5768
all 5769
all 5770
imp 5771 89
imp 5767 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 699 650
imp 683 5781
all 5782
all 5783
imp 5784 89
all 5785
imp 1786 268
imp 229 5787
all 5788
imp 766 650
imp 3618 5790
all 5791
all 5792
imp 5793 89
all 5794
imp 5795 89
imp 3732 5796
imp 5789 5797
imp 229 5798
imp 1221 650
imp 511 5800
all 5801
all 5802
imp 5803 89
all 5804
imp 5805 89
imp 2866 5806
imp 271 5807
imp 229 5808
all 5809
= 955 521
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 518 5815
imp 5816 89
imp 5817 650
imp 511 5818
all 5819
all 5820
imp 5821 89
all 5822
imp 5823 89
imp 2876 5824
imp 271 5825
imp 229 5826
all 5827
all 5828
spec 663 127 1594
spec 5829 112 5830
spec 5810 17 5831
spec 5799 1 5832
mp 229 5833 1594
mp 5721 5834 1594
= 1787 5722
imp 5836 89
all 5837
imp 5838 89
= 2845 5736
imp 5840 89
all 5841
imp 5842 89
imp 5741 3732
imp 5843 5844
= 2854 17
imp 5846 89
all 5847
imp 5848 89
imp 108 2866
imp 5849 5850
all 5851
spec 125 127 1594
spec 5852 2365 5853
spec 5845 1 5854
= 2365 2365
spec 5837 5 1594
refl 2365
law 5858
mp 5856 5857 5859
intro 5860
mp 5839 5855 5861
mp 5727 5862 1594
mp 3722 5835 5863
* 1810 5
s 5865
= 2035 5866
imp 5867 89
all 5868
imp 5869 89
* 1 5866
+ 5871 364
= 17 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5870 5877
imp 5878 89
= 169 690
imp 5880 89
all 5881
imp 5882 89
imp 1221 325
imp 5883 5884
all 5885
all 5886
imp 5887 89
imp 5879 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
* 563 112
s 5897
= 562 5898
imp 5899 89
all 5900
imp 5901 89
* 1 5898
+ 5903 127
= 5 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5902 5909
imp 5910 89
= 7 381
imp 5912 89
all 5913
imp 5914 89
* 1 381
+ 5916 5
= 127 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5915 5922
imp 5923 89
= 112 5917
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5915 5929
imp 5930 89
imp 5924 5931
imp 3618 5932
all 5933
all 5934
imp 5935 89
imp 5911 5936
imp 5937 89
imp 5938 89
all 5939
imp 1786 416
imp 229 5941
all 5942
= 8 512
imp 5944 89
all 5945
imp 5946 89
imp 5947 497
imp 229 5948
all 5949
* 1810 127
s 5951
= 169 5952
imp 5953 89
all 5954
imp 5955 89
* 1 5952
+ 5957 17
= 5 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5956 5963
imp 5964 89
= 364 521
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 518 5970
imp 5971 89
imp 5972 535
imp 5883 5973
all 5974
all 5975
imp 5976 89
imp 5965 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 264 5982
imp 5950 5983
imp 493 5984
imp 264 368
imp 229 5986
all 5987
= 169 384
imp 5989 89
all 5990
imp 5991 89
+ 814 17
= 5 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 5992 5998
imp 5999 89
= 512 692
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 689 6005
imp 6006 89
= 112 692
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 689 6012
imp 6013 89
imp 6007 6014
imp 511 6015
all 6016
all 6017
imp 6018 89
imp 6000 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 363 6024
imp 5988 6025
imp 359 6026
all 6027
spec 551 1 1594
spec 550 5 6029
spec 6028 112 6030
spec 5985 17 6031
mp 225 6032 1594
mp 5943 6033 1594
= 5737 17
imp 6035 89
all 6036
imp 6037 89
= 113 5736
imp 6039 89
all 6040
imp 6041 89
+ 519 127
= 128 6043
imp 6044 89
all 6045
imp 6046 89
+ 6043 1
= 6048 5
imp 6049 89
all 6050
imp 6051 89
imp 6052 635
imp 6047 6053
= 1787 17
imp 6055 89
all 6056
imp 6057 89
imp 108 3722
imp 6058 6059
all 6060
spec 125 17 1594
spec 6061 5722 6062
spec 6054 5 6063
+ 17 364
= 6065 5722
spec 6040 364 1594
spec 1656 364 1657
mp 6066 6067 6068
intro 6069
mp 6042 6064 6070
mp 6038 6071 1594
mp 117 6034 6072
* 2368 5
s 6074
= 2330 6075
imp 6076 89
all 6077
imp 6078 89
* 1 6075
+ 6080 512
= 17 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6079 6086
imp 6087 89
imp 964 325
imp 5270 6089
all 6090
all 6091
imp 6092 89
imp 6088 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
spec 6099 1 1594
imp 766 5931
imp 3618 6103
all 6104
all 6105
imp 6106 89
imp 5911 6107
imp 6108 89
spec 5891 17 1594
mp 5911 1594 1594
= 364 1264
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 1263 6116
imp 6117 89
= 127 1264
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 1263 6123
imp 6124 89
imp 6118 6125
imp 3497 6126
= 364 692
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 689 6132
imp 6133 89
imp 6007 6134
imp 5270 6135
all 6136
spec 6137 5 1594
spec 6127 1 6138
mp 3618 6139 1594
imp 3533 6118
imp 3497 6141
imp 964 6007
imp 5270 6143
all 6144
spec 6145 5 1594
spec 6142 1 6146
mp 3618 6147 1594
mp 766 6148 1594
mp 5924 6140 6149
intro 6150
intro 6151
gen 6152
gen 6153
mp 6106 6111 6154
intro 6155
mp 6109 6110 6156
intro 6157
mp 5893 6102 6158
intro 6159
intro 6160
mp 5935 1594 1594
intro 6162
intro 6163
mp 5937 1594 6164
intro 6165
dne 6166
mp 5935 6161 6167
intro 6168
intro 6111
intro 6170
mp 5937 1594 6171
intro 6172
dne 6173
mp 5911 6169 6174
intro 6175
mp 5938 6176 1594
mp 6101 1594 6177
intro 6178
gen 6179
mp 5940 6073 6180
intro 6181
dne 6182
mp 5896 1594 6183
intro 6184
gen 6185
mp 5786 5864 6186
intro 6187
dne 6188
intro 6189
mp 5727 1594 1594
intro 6191
intro 6192
mp 5729 1594 6193
intro 6194
dne 6195
mp 5727 6190 6196
intro 6197
mp 5721 1594 1594
intro 6199
intro 6200
mp 5729 1594 6201
intro 6202
dne 6203
mp 5721 6198 6204
intro 6205
mp 5730 1594 1594
intro 6207
intro 6208
mp 5732 1594 6209
intro 6210
dne 6211
mp 5730 6206 6212
intro 6213
mp 229 1594 1594
intro 6215
intro 6216
mp 5732 1594 6217
intro 6218
dne 6219
mp 229 6214 6220
intro 6221
mp 5733 6222 1594
mp 5780 1594 6223
intro 6224
gen 6225
mp 5735 5752 6226
intro 6227
dne 6228
gen 6229
gen 6230
gen 6231
gen 6232
mp 716 5718 6233
intro 6234
imp 699 5931
imp 1206 6236
all 6237
all 6238
imp 6239 89
all 6240
imp 6241 89
imp 264 6242
all 6243
= 25 17
imp 6245 89
all 6246
imp 6247 89
spec 6243 5 1594
spec 92 5 1594
mp 6248 6249 6250
intro 6251
= 169 561
imp 6253 89
all 6254
imp 6255 89
imp 6256 6236
all 6257
all 6258
imp 6259 89
all 6260
imp 6261 89
imp 423 6262
imp 6243 6263
all 6264
= 2 17
imp 6266 89
all 6267
imp 6268 89
= 169 0
imp 6270 89
all 6271
imp 6272 89
imp 6273 651
all 6274
all 6275
imp 6276 89
all 6277
imp 6278 89
imp 6269 6279
ind 6243
= 512 5917
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 5915 6286
imp 6287 89
= 0 318
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 307 6293
imp 6294 89
imp 6288 6295
imp 6273 6296
all 6297
all 6298
spec 6277 0 1594
= 665 0
imp 6301 89
all 6302
imp 6303 89
imp 97 1568
imp 6304 6305
spec 3173 0 3174
spec 6306 5 6307
mp 6273 6308 1594
spec 97 5 1594
mp 6269 6309 6310
mp 3159 3160 6311
intro 6312
dne 6313
intro 6314
intro 6315
gen 6316
gen 6317
mp 6299 6300 6318
intro 6319
intro 6320
mp 6280 6281 6321
mp 264 1594 1594
= 169 563
imp 6324 89
all 6325
imp 6326 89
imp 766 535
imp 6327 6328
all 6329
all 6330
imp 6331 89
all 6332
imp 6333 89
imp 1271 89
all 6335
spec 3141 5 3154
imp 5293 89
all 6338
imp 6339 89
imp 1221 6014
imp 6340 6341
all 6342
all 6343
imp 6344 89
all 6345
imp 6346 89
= 169 1460
imp 6348 89
all 6349
imp 6350 89
+ 1465 17
= 5 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6134 6014
imp 683 6360
all 6361
all 6362
imp 6363 89
imp 6359 6364
imp 6365 89
imp 6366 89
all 6367
= 216 364
imp 6369 89
all 6370
imp 6371 89
= 59 512
imp 6373 89
all 6374
imp 6375 89
imp 1786 6376
imp 229 6377
all 6378
= 169 1112
imp 6380 89
all 6381
imp 6382 89
+ 1117 17
= 5 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6383 6389
imp 6390 89
= 512 759
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 756 6396
imp 6397 89
= 112 759
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 756 6403
imp 6404 89
imp 6398 6405
imp 3618 6406
all 6407
all 6408
imp 6409 89
imp 6391 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 1786 6415
imp 6379 6416
imp 6372 6417
= 216 512
imp 6419 89
all 6420
imp 6421 89
= 59 519
imp 6423 89
all 6424
imp 6425 89
imp 264 6426
imp 229 6427
all 6428
= 5 802
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 800 6434
imp 6435 89
= 519 1214
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 1212 6441
imp 6442 89
= 112 1214
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 1212 6448
imp 6449 89
imp 6443 6450
imp 511 6451
all 6452
all 6453
imp 6454 89
imp 6436 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 5947 6460
imp 6429 6461
imp 6422 6462
all 6463
= 690 521
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 518 6469
imp 6470 89
imp 6471 535
imp 511 6472
all 6473
all 6474
imp 6475 89
imp 507 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 264 6481
imp 500 6482
imp 493 6483
all 6484
all 6485
spec 551 5 1594
spec 6486 112 6487
spec 6464 17 6488
spec 6418 1 6489
mp 359 6490 1594
imp 5381 89
all 6492
imp 6493 89
imp 6494 6376
imp 229 6495
spec 6496 1 1594
mp 229 6497 1594
= 128 512
imp 6499 89
all 6500
imp 6501 89
= 25 364
imp 6503 89
all 6504
imp 6505 89
imp 3722 108
imp 6506 6507
spec 125 1 1594
spec 124 112 6509
spec 6508 364 6510
mp 363 6511 1594
mp 6502 6512 1594
mp 5947 6498 6513
intro 6514
intro 6515
gen 6516
mp 371 6491 6517
= 2854 127
imp 6519 89
all 6520
imp 6521 89
= 25 690
imp 6523 89
all 6524
imp 6525 89
imp 2876 108
imp 6526 6527
spec 124 512 6509
spec 6528 112 6529
= 7 1445
imp 6531 89
all 6532
imp 6533 89
+ 1450 5
= 690 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6534 6540
imp 6541 89
= 8 690
imp 6543 89
all 6544
imp 6545 89
imp 6542 6546
= 8 757
imp 6548 89
all 6549
imp 6550 89
imp 766 6551
all 6552
= 8 785
imp 6554 89
all 6555
imp 6556 89
imp 3114 6557
all 6558
all 6559
spec 556 512 1594
spec 6560 364 6561
spec 6553 17 6562
spec 6547 1 6563
mp 1271 6564 1594
mp 6494 6530 6565
mp 6522 6566 1594
mp 363 6518 6567
= 169 2368
imp 6569 89
all 6570
imp 6571 89
imp 964 6405
imp 6572 6573
all 6574
all 6575
imp 6576 89
all 6577
imp 6578 89
spec 6577 1 1594
= 5 364
imp 6581 89
= 512 1494
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 1493 6587
imp 6588 89
= 127 1494
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 1493 6594
imp 6595 89
imp 6589 6596
imp 1477 6597
= 364 1214
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 1212 6603
imp 6604 89
imp 6443 6605
imp 5883 6606
all 6607
spec 6608 5 1594
spec 6598 1 6609
mp 683 6610 1594
imp 1993 6589
imp 1477 6612
imp 2255 6443
imp 5883 6614
all 6615
spec 6616 5 1594
spec 6613 1 6617
mp 683 6618 1594
mp 1221 6619 1594
mp 6134 6611 6620
intro 6621
imp 5378 89
all 6623
imp 6624 89
imp 1920 89
imp 6626 1568
imp 121 6627
spec 210 5 1594
spec 6628 364 6629
= 665 6
imp 6631 89
all 6632
imp 6633 89
imp 6634 121
spec 252 5 1594
spec 6635 364 6636
mp 6340 6637 1594
mp 6625 6630 6638
mp 6582 6639 1594
mp 683 6622 6640
mp 6014 1594 6641
intro 6642
* 6 690
s 6644
= 169 6645
imp 6646 89
all 6647
imp 6648 89
* 1 6645
+ 6650 17
= 127 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6649 6656
imp 6657 89
subst 4618 5 364 1594 4620
= 7 1812
imp 6660 89
all 6661
imp 6662 89
+ 1817 5
= 785 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6663 6669
imp 6670 89
= 127 3226
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 3224 6676
imp 6677 89
= 562 1812
imp 6679 89
all 6680
imp 6681 89
+ 1817 127
= 785 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
= 2035 3205
imp 6691 89
all 6692
imp 6693 89
+ 3210 364
= 955 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6694 6700
imp 6701 89
= 7 3205
imp 6703 89
all 6704
imp 6705 89
+ 3210 5
= 955 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6706 6712
imp 6713 89
imp 6714 5319
imp 6702 6715
* 2445 955
s 6717
= 169 6718
imp 6719 89
all 6720
imp 6721 89
* 1 6718
+ 6723 17
= 979 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6722 6729
imp 6730 89
= 7 6718
imp 6732 89
all 6733
imp 6734 89
+ 6723 5
= 979 6736
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 6735 6741
imp 6742 89
imp 6743 104
imp 6731 6744
all 6745
spec 2138 364 2160
spec 6746 112 6747
spec 6716 1 6748
mp 6690 6749 1594
mp 6671 6750 1594
subst 6678 112 1 6751 1594
intro 6752
* 6 785
s 6754
= 169 6755
imp 6756 89
all 6757
imp 6758 89
* 1 6755
+ 6760 17
= 955 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6759 6766
imp 6767 89
= 1 512
refl 364
law 6770
subst 6769 364 5 6659 6771
subst 6768 5 364 6772 1594
mp 6671 6753 6773
subst 6658 364 5 6659 6774
mp 6014 1594 6775
intro 6776
mp 6582 6643 6777
intro 6778
dne 6779
intro 6780
intro 6781
gen 6782
gen 6783
mp 6344 6580 6784
intro 6785
intro 6786
mp 6363 1594 1594
intro 6788
intro 6789
mp 6365 1594 6790
intro 6791
dne 6792
mp 6363 6787 6793
intro 6794
mp 6359 1594 1594
intro 6796
intro 6797
mp 6365 1594 6798
intro 6799
dne 6800
mp 6359 6795 6801
intro 6802
mp 6366 6803 1594
mp 6579 1594 6804
intro 6805
gen 6806
mp 6368 6568 6807
intro 6808
dne 6809
mp 6347 1594 6810
intro 6811
gen 6812
mp 6336 6337 6813
intro 6814
dne 6815
mp 6334 1594 6816
intro 6817
gen 6818
mp 6241 6323 6819
intro 6820
dne 6821
intro 6822
= 25 168
imp 6824 89
all 6825
imp 6826 89
imp 186 108
imp 6827 6828
spec 124 193 6509
spec 6829 17 6830
spec 102 1 1594
mp 102 6831 6832
mp 423 6833 1594
mp 264 6823 6834
intro 6835
intro 6836
gen 6837
mp 6265 6322 6838
mp 6244 6252 6839
intro 6840
intro 6841
intro 6842
gen 6843
gen 6844
gen 6845
gen 6846
mp 664 6235 6847
intro 6848
+ 470 5
= 6850 364
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 616 6855
imp 6856 89
+ 470 17
= 6858 364
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 460 6863
imp 6864 89
= 665 1460
imp 6866 89
all 6867
imp 6868 89
* 1460 1
+ 6870 112
= 6871 512
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6869 6876
imp 6877 89
+ 6870 5
= 6879 512
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 1464 6884
imp 6885 89
imp 6886 1920
imp 6878 6887
* 1112 1
+ 6889 17
= 6890 519
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6383 6895
imp 6896 89
+ 6889 5
= 6898 519
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 1116 6903
imp 6904 89
imp 6905 104
imp 6897 6906
all 6907
= 587 690
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 586 6913
imp 6914 89
= 289 690
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 287 6920
imp 6921 89
imp 6922 104
imp 6915 6923
all 6924
all 6925
spec 606 127 1594
spec 6926 302 6927
spec 6908 5 6928
spec 6888 1 6929
imp 1473 6886
* 514 1
+ 6932 5
= 6933 519
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 518 6938
imp 6939 89
imp 528 6940
all 6941
= 690 318
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 307 6947
imp 6948 89
= 309 690
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 307 6954
imp 6955 89
imp 6949 6956
all 6957
all 6958
spec 611 127 1594
spec 6959 112 6960
spec 6942 17 6961
spec 6931 5 6962
mp 469 6963 1594
mp 6865 6930 6964
spec 6931 1 6962
mp 624 6966 1594
mp 6857 6965 6967
intro 6968
intro 6969
gen 6970
gen 6971
gen 6972
gen 6973
gen 6974
mp 631 6849 6975
intro 6976
mp 307 1594 1594
intro 6978
intro 6979
mp 324 1594 6980
intro 6981
dne 6982
mp 307 1594 6983
mp 322 1594 1594
intro 6985
intro 6986
mp 324 1594 6987
intro 6988
dne 6989
spec 6860 1 1594
* 428 5
+ 6992 17
= 6993 1
subst 4904 127 318 1594 5291
= 6993 42
= 470 461
spec 66 303 1594
spec 6997 1 6998
refl 309
law 7000
subst 6996 308 317 6999 7001
subst 6994 318 127 6995 7002
mp 310 6991 7003
intro 7004
mp 6862 1594 7005
intro 7006
gen 7007
mp 321 6990 7008
intro 7009
dne 7010
mp 313 6984 7011
intro 7012
intro 7013
gen 7014
gen 7015
gen 7016
gen 7017
mp 612 6977 7018
intro 7019
imp 573 89
all 7021
= 112 17
+ 568 17
= 569 7024
= 4902 1655
= 127 112
imp 7026 7027
+ 1 364
= 7029 13
= 364 5
imp 7030 7031
all 7032
spec 46 112 1594
spec 7033 17 7034
spec 7028 568 7035
* 563 17
+ 7037 127
= 7038 1
= 512 1
* 563 1
+ 7041 112
+ 7037 112
= 7042 7043
imp 264 1920
imp 121 7045
spec 214 5 1594
spec 7046 1 7047
= 665 563
imp 7049 89
all 7050
imp 7051 89
= 562 1810
imp 7053 89
all 7054
imp 7055 89
+ 5753 112
= 7057 512
+ 7041 127
= 7059 512
imp 7060 204
imp 7058 7061
imp 7056 7062
= 2035 2368
imp 7064 89
all 7065
imp 7066 89
+ 5865 127
= 7068 519
* 1810 1
+ 7070 364
= 7071 519
imp 7072 204
imp 7069 7073
imp 7067 7074
all 7075
= 2330 2445
imp 7077 89
all 7078
imp 7079 89
+ 6074 364
= 7081 690
* 2368 1
+ 7083 17
= 7084 690
imp 7085 204
imp 7082 7086
imp 7080 7087
all 7088
all 7089
s 757
= 562 7091
imp 7092 89
all 7093
imp 7094 89
* 2445 5
+ 7096 112
= 7097 757
* 2445 1
+ 7099 17
= 7100 757
imp 7101 204
imp 7098 7102
imp 7095 7103
all 7104
all 7105
all 7106
= 569 785
= 572 785
imp 7109 204
imp 7108 7110
imp 567 7111
all 7112
all 7113
all 7114
all 7115
spec 581 364 1594
spec 7116 127 7117
spec 7107 17 7118
spec 7090 112 7119
spec 7076 1 7120
spec 7063 5 7121
mp 7052 7122 1594
mp 573 7123 1594
mp 570 7124 1594
mp 108 7048 7125
= 2035 1810
imp 7127 89
all 7128
imp 7129 89
= 7038 512
= 7042 512
imp 7132 264
imp 7131 7133
imp 7130 7134
= 2330 2368
imp 7136 89
all 7137
imp 7138 89
+ 5865 364
= 7140 519
+ 7070 127
= 7142 519
imp 7143 204
imp 7141 7144
imp 7139 7145
all 7146
= 2410 2445
imp 7148 89
all 7149
imp 7150 89
+ 6074 512
= 7152 690
imp 7153 7086
imp 7151 7154
all 7155
all 7156
spec 7107 112 7118
spec 7157 17 7158
spec 7147 5 7159
spec 7135 1 7160
mp 567 7161 1594
mp 570 7162 1594
mp 573 7163 1594
mp 204 7126 7164
subst 4618 5 1 7165 4620
subst 1925 1 5 7166 2025
refl 7024
law 7168
subst 7044 5 1 7167 7169
= 1 7057
refl 572
law 7172
subst 7171 572 364 1594 7173
subst 7040 572 7024 7170 7174
subst 7039 364 7024 7175 1594
mp 7025 7036 7176
mp 7023 1594 7177
intro 7178
gen 7179
mp 7022 1594 7180
intro 7181
dne 7182
mp 37 1594 7183
intro 7184
gen 7185
mp 590 1594 7186
intro 7187
dne 7188
intro 7189
mp 598 1594 1594
intro 7191
intro 7192
mp 600 1594 7193
intro 7194
dne 7195
mp 598 7190 7196
intro 7197
mp 287 1594 1594
intro 7199
intro 7200
mp 600 1594 7201
intro 7202
dne 7203
mp 287 7198 7204
intro 7205
mp 601 7206 1594
intro 7207
mp 591 1594 1594
intro 7209
intro 7210
mp 593 1594 7211
intro 7212
dne 7213
mp 591 7208 7214
intro 7215
mp 586 1594 1594
intro 7217
intro 7218
mp 593 1594 7219
intro 7220
dne 7221
mp 586 7216 7222
intro 7223
mp 594 7224 1594
intro 7225
intro 7226
gen 7227
gen 7228
gen 7229
gen 7230
mp 607 7020 7231
intro 7232
s 7038
+ 7234 1
= 7235 7038
imp 7236 89
all 7237
imp 7238 89
spec 181 569 1594
+ 7057 1
= 7241 7038
imp 7242 89
all 7243
imp 7244 89
= 7235 7057
imp 7246 89
all 7247
imp 7248 89
* 1810 112
+ 7250 364
s 7251
+ 7252 1
* 1810 17
+ 7254 127
= 7253 7255
imp 7256 89
all 7257
imp 7258 89
+ 7255 1
= 7260 5
imp 7261 89
all 7262
imp 7263 89
= 7253 5
imp 7265 89
all 7266
imp 7267 89
imp 7264 7268
imp 7259 7269
* 2368 127
+ 7271 512
s 7272
+ 7273 1
= 7274 17
imp 7275 89
all 7276
imp 7277 89
= 7274 5
imp 7279 89
all 7280
imp 7281 89
imp 108 7282
imp 7278 7283
all 7284
s 569
spec 125 7286 1594
spec 7285 572 7287
spec 7270 569 7288
+ 7037 563
+ 7290 1
= 7291 7057
imp 7292 89
all 7293
imp 7294 89
= 7235 7290
imp 7296 89
all 7297
imp 7298 89
+ 7250 1810
= 7253 7300
imp 7301 89
all 7302
imp 7303 89
+ 7300 1
= 7305 5
imp 7306 89
all 7307
imp 7308 89
imp 7309 7268
imp 7304 7310
+ 568 561
spec 7285 7312 7287
spec 7311 572 7313
+ 7037 561
+ 7315 1
= 7316 7290
imp 7317 89
all 7318
imp 7319 89
= 7235 7315
imp 7321 89
all 7322
imp 7323 89
+ 7250 563
= 7253 7325
imp 7326 89
all 7327
imp 7328 89
+ 7325 1
= 7330 5
imp 7331 89
all 7332
imp 7333 89
imp 7334 7268
imp 7329 7335
+ 568 283
spec 7285 7337 7287
spec 7336 7312 7338
= 7286 7337
= 7234 1
imp 7341 7268
spec 110 7286 1594
spec 7342 7337 7343
= 1 7315
addS 568 112
law 7346
refl 7337
law 7348
subst 7345 7337 7286 7347 7349
mp 7340 7344 7350
mp 7324 7339 7351
+ 7037 1
= 7353 7037
imp 7354 89
all 7355
imp 7356 89
+ 7250 1
= 7358 7250
imp 7359 89
all 7360
imp 7361 89
+ 7250 5
= 7330 7363
imp 7364 89
all 7365
imp 7366 89
imp 3576 7367
imp 7362 7368
+ 7271 1
= 7370 7271
imp 7371 89
all 7372
imp 7373 89
+ 7271 17
+ 7375 1
+ 7271 5
= 7376 7377
imp 7378 89
all 7379
imp 7380 89
imp 108 7381
imp 7374 7382
all 7383
* 2445 364
+ 7385 1
= 7386 112
imp 7387 89
all 7388
imp 7389 89
+ 7385 17
+ 7391 1
= 7392 135
imp 7393 89
all 7394
imp 7395 89
imp 108 7396
imp 7390 7397
all 7398
all 7399
spec 144 568 1594
spec 7400 568 7401
spec 7384 283 7402
spec 7369 561 7403
spec 92 568 1594
mp 7357 7404 7405
mp 567 7406 1594
mp 7320 7352 7407
mp 7299 7314 7408
+ 5753 1
= 7410 7057
imp 7411 89
all 7412
imp 7413 89
= 7291 5753
imp 7415 89
all 7416
imp 7417 89
= 7305 7254
imp 7419 89
all 7420
imp 7421 89
+ 7254 1
= 7423 5
imp 7424 89
all 7425
imp 7426 89
imp 7427 7309
imp 7422 7428
+ 7271 2368
+ 7430 1
= 7431 17
imp 7432 89
all 7433
imp 7434 89
= 7431 5
imp 7436 89
all 7437
imp 7438 89
imp 108 7439
imp 7435 7440
all 7441
spec 125 7312 1594
spec 7442 571 7443
spec 7429 572 7444
* 563 168
+ 7446 1
= 7447 5753
imp 7448 89
all 7449
imp 7450 89
= 7291 7446
imp 7452 89
all 7453
imp 7454 89
* 1810 283
= 7305 7456
imp 7457 89
all 7458
imp 7459 89
+ 7456 1
= 7461 5
imp 7462 89
all 7463
imp 7464 89
imp 7465 7309
imp 7460 7466
* 561 6
spec 7442 7468 7443
spec 7467 571 7469
= 7312 7468
= 7290 1
imp 7472 7309
spec 110 7312 1594
spec 7473 7468 7474
= 1 7446
mulS 561 5
law 7477
refl 7468
law 7479
subst 7476 7468 7312 7478 7480
mp 7471 7475 7481
mp 7455 7470 7482
= 2035 563
imp 7484 89
all 7485
imp 7486 89
= 2330 1810
imp 7488 89
all 7489
imp 7490 89
= 7461 5865
imp 7492 89
all 7493
imp 7494 89
imp 1568 7495
imp 7491 7496
= 2410 2368
imp 7498 89
all 7499
imp 7500 89
* 2368 17
+ 7502 1
= 7503 6074
imp 7504 89
all 7505
imp 7506 89
imp 108 7507
imp 7501 7508
all 7509
= 5100 112
imp 7511 89
all 7512
imp 7513 89
* 2445 17
+ 7515 1
= 7516 148
imp 7517 89
all 7518
imp 7519 89
imp 108 7520
imp 7514 7521
all 7522
all 7523
spec 157 561 1594
spec 7524 561 7525
spec 7510 6 7526
spec 7497 1 7527
spec 92 561 1594
mp 7487 7528 7529
mp 186 7530 1594
mp 7451 7483 7531
mp 7418 7445 7532
= 572 572
spec 7412 17 1594
mp 7534 7535 7173
intro 7536
mp 7414 7533 7537
mp 7295 7409 7538
mp 7249 7289 7539
= 572 569
= 7057 1
imp 7542 7264
spec 110 572 1594
spec 7543 569 7544
= 1 7038
refl 569
law 7547
subst 7546 569 364 1594 7548
subst 7542 364 569 7549 1594
mp 7541 7545 7550
mp 7245 7540 7551
mp 7239 7240 7552
intro 7553
imp 204 89
spec 559 1 1594
spec 558 5 7556
mp 7555 7557 1594
mp 186 7554 7558
intro 7559
dne 7560
intro 7561
intro 7562
intro 7563
gen 7564
gen 7565
gen 7566
gen 7567
gen 7568
gen 7569
mp 582 7233 7570
intro 7571
imp 1925 89
spec 210 1 1594
spec 209 5 7574
imp 272 264
spec 206 5 1594
spec 7576 1 7577
mp 200 7578 1594
mp 204 7575 7579
imp 1920 121
spec 110 5 1594
spec 7581 1 7582
subst 1925 1 5 1594 2025
mp 104 7583 7584
mp 108 1594 7585
intro 7586
mp 7573 7580 7587
intro 7588
gen 7589
gen 7590
mp 560 7572 7591
intro 7592
+ 5 317
= 7594 127
spec 6504 317 1594
* 5 428
+ 17 7597
= 7598 1
spec 1747 317 1748
subst 7599 318 127 6995 7600
mp 7595 7596 7601
intro 7602
mp 6506 1594 7603
intro 7604
gen 7605
mp 321 6990 7606
intro 7607
dne 7608
intro 7609
gen 7610
gen 7611
gen 7612
gen 7613
mp 557 7593 7614
intro 7615
= 7 127
imp 7617 89
all 7618
imp 7619 89
* 6 364
s 7621
* 7622 1
* 1460 17
s 7624
= 7623 7625
imp 7626 89
all 7627
imp 7628 89
imp 7620 7629
all 7630
imp 7631 89
all 7632
imp 204 368
imp 229 7634
all 7635
* 6 512
s 7637
* 7638 1
* 1131 17
s 7640
= 7639 7641
imp 7642 89
all 7643
imp 7644 89
imp 423 7645
all 7646
imp 7647 89
all 7648
imp 7649 89
imp 7636 7650
imp 359 7651
spec 442 17 1594
spec 7652 5 7653
mp 493 7654 1594
mp 500 7655 1594
+ 1465 112
= 5 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 6869 7662
imp 7663 89
imp 699 6014
imp 683 7665
all 7666
all 7667
imp 7668 89
imp 7664 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
s 6992
* 427 364
+ 7676 17
* 7675 7677
+ 364 7678
= 7679 462
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 460 7684
imp 7685 89
* 1112 112
s 7687
* 1111 519
+ 7689 127
* 7688 7690
+ 519 7691
= 7692 521
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 518 7697
imp 7698 89
imp 528 7699
imp 511 7700
all 7701
all 7702
imp 7703 89
imp 7686 7704
imp 7705 89
s 308
* 302 127
+ 7708 5
* 7707 7709
+ 127 7710
spec 7672 7711 1594
= 25 427
imp 7713 89
all 7714
imp 7715 89
imp 121 6634
spec 175 5 1594
spec 7717 302 7718
= 128 427
imp 7720 89
all 7721
imp 7722 89
= 25 127
imp 7724 89
all 7725
imp 7726 89
imp 3722 121
imp 1361 7728
= 128 17
imp 7730 89
all 7731
imp 7732 89
imp 108 635
imp 7733 7734
all 7735
spec 125 5 1594
spec 7736 112 7737
spec 7729 302 7738
mp 7727 7739 1594
+ 717 1
= 7741 427
imp 7742 89
all 7743
imp 7744 89
= 128 717
imp 7746 89
all 7747
imp 7748 89
= 1787 1173
imp 7750 89
all 7751
imp 7752 89
+ 1173 1
= 7754 5
imp 7755 89
all 7756
imp 7757 89
imp 7758 3722
imp 7753 7759
spec 3735 1188 3736
spec 7760 302 7761
= 112 1188
imp 5319 3722
spec 110 112 1594
spec 7764 1188 7765
= 1 717
spec 56 112 1594
refl 1188
law 7769
subst 7767 1188 112 7768 7770
mp 7763 7766 7771
mp 7749 7762 7772
= 216 283
imp 7774 89
all 7775
imp 7776 89
= 216 561
imp 7778 89
all 7779
imp 7780 89
= 7754 568
imp 7782 89
all 7783
imp 7784 89
imp 3722 7785
imp 7781 7786
= 216 563
imp 7788 89
all 7789
imp 7790 89
+ 732 1
= 7792 5753
imp 7793 89
all 7794
imp 7795 89
imp 108 7796
imp 7791 7797
all 7798
= 7792 148
imp 7800 89
all 7801
imp 7802 89
imp 108 7803
imp 493 7804
all 7805
all 7806
spec 157 51 1594
spec 7807 168 7808
spec 7799 112 7809
spec 7787 112 7810
spec 220 17 1594
mp 7777 7811 7812
mp 1848 7813 1850
mp 7745 7773 7814
mp 7723 7740 7815
mp 7716 7719 7816
mp 460 1594 7817
* 1 7709
+ 7819 127
* 7820 303
+ 7821 5
= 7711 7822
spec 7681 7820 1594
s 470
* 7825 7677
+ 364 7826
* 1 7677
+ 7828 364
* 7829 428
+ 7830 17
= 7827 7831
s 6870
* 1459 512
+ 7834 5
* 7833 7835
+ 512 7836
* 1 7835
+ 7838 512
* 7839 1460
+ 7840 5
= 7837 7841
all 7842
s 6889
* 1111 17
+ 7845 5
* 7844 7846
+ 17 7847
* 1 7846
+ 7849 17
* 7850 1112
+ 7851 5
= 7848 7852
all 7853
all 7854
spec 455 302 1594
spec 7855 127 7856
spec 7843 5 7857
spec 7832 1 7858
mp 7823 7824 7859
intro 7860
mp 7683 7818 7861
intro 7862
mp 7686 1594 7863
= 6932 7691
imp 7865 89
all 7866
imp 7867 89
* 796 1
= 7869 5
imp 7870 89
all 7871
imp 7872 89
= 2573 802
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 800 7878
imp 7879 89
imp 7873 7880
imp 809 7881
+ 7834 112
* 7625 7883
* 3287 1
= 7885 5
imp 7886 89
all 7887
imp 7888 89
= 2761 3293
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 3291 7894
imp 7895 89
imp 7889 7896
imp 3300 7897
all 7898
* 780 1
= 7900 5
imp 7901 89
all 7902
imp 7903 89
+ 785 5
= 7905 993
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 992 7910
imp 7911 89
imp 7904 7912
imp 1000 7913
all 7914
all 7915
+ 955 5
= 7917 462
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 460 7922
imp 7923 89
imp 474 7924
imp 4740 7925
all 7926
all 7927
all 7928
spec 488 512 1594
spec 7929 364 7930
spec 7916 5 7931
spec 7899 1 7932
spec 7882 7884 7933
mp 528 7934 1594
= 6932 7688
imp 7936 89
all 7937
imp 7938 89
* 1827 127
s 7940
= 7869 7941
imp 7942 89
all 7943
imp 7944 89
* 7941 5
= 7869 7946
imp 7947 89
all 7948
imp 7949 89
imp 7945 7950
= 7885 17
imp 7952 89
all 7953
imp 7954 89
= 7885 69
imp 7956 89
all 7957
imp 7958 89
imp 7955 7959
all 7960
spec 249 7622 1594
spec 7961 7625 7962
spec 7951 7883 7963
= 7 512
imp 7965 89
all 7966
imp 7967 89
* 3655 1
= 7969 7941
imp 7970 89
all 7971
imp 7972 89
imp 7968 7973
spec 7974 5 1594
mp 511 7975 1594
mp 7939 7964 7976
mp 7868 7935 7977
intro 7978
intro 7979
gen 7980
gen 7981
mp 7703 7864 7982
intro 7983
mp 7706 7712 7984
intro 7985
mp 7674 1594 7986
intro 7987
gen 7988
mp 7633 7656 7989
intro 7990
dne 7991
intro 7992
intro 7993
intro 7994
gen 7995
gen 7996
gen 7997
gen 7998
mp 552 7616 7999
intro 8000
mp 460 1594 1594
intro 8002
intro 8003
mp 468 1594 8004
intro 8005
dne 8006
mp 460 1594 8007
mp 466 1594 1594
intro 8009
intro 8010
mp 468 1594 8011
intro 8012
dne 8013
+ 512 17
= 8015 7657
imp 8016 89
all 8017
imp 8018 89
= 6870 17
imp 8020 89
all 8021
+ 519 112
+ 1117 127
= 8023 8024
imp 8025 89
all 8026
imp 8027 89
* 8 1460
+ 8029 112
= 8015 8030
spec 8026 8 1594
* 18 1112
+ 8033 127
= 1655 8034
* 5 1460
+ 8036 112
= 1 519
refl 512
law 8039
subst 8038 512 8037 1594 8040
* 17 1112
+ 8042 127
+ 8043 1
= 8044 8034
* 1112 5
= 1 8046
refl 6870
law 8048
subst 8047 6870 17 1594 8049
subst 2783 17 6870 8050 2892
+ 8043 8046
= 8052 1
* 127 364
* 1 8054
* 1 364
* 5 8054
* 5 364
+ 8058 112
+ 8057 8059
+ 5 8060
+ 8056 8061
+ 8055 8062
+ 1 8063
= 1 8034
= 8034 1
+ 8057 8058
+ 5 8067
+ 8056 8068
+ 8055 8069
+ 1 8070
+ 8071 112
* 364 512
* 5 8073
* 5 512
* 17 8073
* 17 512
+ 8076 8077
+ 17 8078
+ 8075 8079
+ 8074 8080
+ 5 8081
+ 8082 127
= 8083 1
+ 8070 112
+ 1 8085
+ 8081 127
+ 5 8087
= 8088 8
= 8087 1
+ 8069 112
+ 8055 8091
+ 8080 127
+ 8074 8093
+ 8074 1
= 8094 8095
= 8093 1
+ 8068 112
+ 8056 8098
+ 8079 127
+ 8075 8100
+ 8075 1
= 8101 8102
= 8100 1
+ 8067 112
+ 5 8105
+ 8078 127
+ 17 8107
= 8108 25
+ 8078 1
+ 8077 1
+ 8076 8111
= 8110 8112
* 512 519
* 112 8114
+ 8115 5
+ 8116 1
+ 8115 8
= 8117 8118
all 8119
spec 23 8057 1594
spec 8120 8058 8121
spec 8113 112 8122
refl 8106
law 8124
subst 8109 8105 8060 8123 8125
+ 8079 1
+ 17 8110
= 8127 8128
spec 1666 8067 1667
spec 8129 112 8130
subst 8104 8106 8061 8126 8131
refl 8099
law 8133
subst 8103 8098 8061 8132 8134
+ 8080 1
+ 8075 8127
= 8136 8137
* 17 519
+ 8139 5
+ 8140 1
+ 8139 8
= 8141 8142
all 8143
spec 23 8056 1594
spec 8144 8068 8145
spec 8138 112 8146
subst 8097 8099 8062 8135 8147
refl 8092
law 8149
subst 8096 8091 8062 8148 8150
+ 8081 1
+ 8074 8136
= 8152 8153
* 17 8114
+ 8155 5
+ 8156 1
+ 8155 8
= 8157 8158
all 8159
spec 23 8055 1594
spec 8160 8069 8161
spec 8154 112 8162
subst 8090 8092 8063 8151 8163
refl 8086
law 8165
subst 8089 8085 8063 8164 8166
+ 8082 1
+ 5 8152
= 8168 8169
spec 22 8070 5415
spec 8170 112 8171
subst 8084 8086 8064 8167 8172
= 8034 4902
= 8033 1
+ 8054 364
+ 51 8176
* 13 8177
+ 8073 512
+ 51 8179
* 1630 8180
= 8181 1
+ 8055 8056
+ 1 8183
+ 8184 8068
+ 8074 8075
+ 5 8186
+ 8187 8079
= 8188 1
+ 8183 8068
+ 1 8190
+ 8186 8079
+ 5 8192
= 8193 8
+ 8186 1
+ 8074 8102
= 8195 8196
spec 8160 8056 8161
spec 8197 8068 8198
refl 8191
law 8200
subst 8194 8190 8070 8199 8201
+ 8187 1
+ 5 8195
= 8203 8204
spec 22 8183 5415
spec 8205 8068 8206
subst 8189 8191 8071 8202 8207
* 1 8177
* 5 8177
+ 8209 8210
* 5 8180
* 17 8180
+ 8212 8213
= 8214 1
+ 8184 8210
+ 8187 8213
= 8217 8203
= 8213 1
* 5 51
* 5 8176
+ 8220 8221
* 17 51
* 17 8179
+ 8223 8224
= 8225 1
+ 5 8221
+ 17 8224
= 8228 25
+ 8073 1
* 17 8230
+ 8076 70
= 8231 8232
* 112 8
+ 148 238
= 8234 8235
all 8236
spec 74 5 1594
spec 8237 8054 8238
spec 8233 364 8239
refl 8227
law 8241
subst 8229 8221 8067 8240 8242
+ 1 8224
= 8225 8244
spec 53 5 1594
refl 8222
law 8247
subst 8245 8220 5 8246 8248
subst 8226 8227 8068 8243 8249
* 17 216
+ 8223 70
= 8251 8252
spec 8237 51 8238
spec 8253 8176 8254
subst 8219 8222 8068 8250 8255
refl 8216
law 8257
subst 8218 8210 8068 8256 8258
+ 1 8213
= 8214 8260
= 8212 1
* 1 8176
+ 52 8263
* 5 8179
+ 8220 8265
= 8266 1
+ 1 8263
+ 5 8265
= 8269 8
* 5 8230
+ 8074 59
= 8271 8272
spec 74 1 1594
spec 73 8054 8274
spec 8273 364 8275
refl 8268
law 8277
subst 8270 8263 8183 8276 8278
+ 1 8265
= 8266 8280
spec 53 1 1594
refl 8264
law 8283
subst 8281 52 1 8282 8284
subst 8267 8268 8184 8279 8285
* 5 216
+ 8220 59
= 8287 8288
spec 73 51 8274
spec 8289 8176 8290
subst 8262 8264 8184 8286 8291
refl 8211
law 8293
subst 8261 8209 8184 8292 8294
subst 8215 8216 8185 8259 8295
* 1630 1
+ 59 70
= 8297 8298
spec 80 1 1594
spec 79 5 8300
spec 8299 8177 8301
subst 8182 8211 8185 8296 8302
subst 8182 8185 8071 8208 8303
* 13 1460
* 1630 1112
= 8306 8297
= 1112 1
+ 8176 51
+ 8179 51
= 8310 1
+ 51 364
+ 8054 8312
+ 8073 216
+ 51 8230
= 8314 8315
+ 8114 8
+ 8114 1
+ 5 8318
= 8317 8319
all 8320
spec 34 8054 1594
spec 8321 51 8322
spec 8316 364 8323
+ 364 51
+ 8054 8325
+ 512 51
+ 8073 8327
= 8328 8230
+ 1 512
= 2845 8330
spec 15 364 1594
spec 8331 51 8332
refl 8326
law 8334
subst 8329 8325 8312 8333 8335
+ 8179 1
+ 8073 2845
= 8337 8338
+ 8114 5
+ 8340 1
= 8341 8317
all 8342
spec 23 8054 1594
spec 8343 364 8344
spec 8339 51 8345
subst 8311 8326 8313 8336 8346
subst 8311 8313 8177 8324 8347
s 8176
= 1 8310
+ 8176 0
s 8351
+ 8179 0
s 8353
= 8354 193
add0 8176
law 8356
refl 8352
law 8358
subst 8355 8351 8176 8357 8359
addS 8176 0
law 8361
subst 8311 8352 8349 8360 8362
refl 8309
law 8364
subst 8350 8309 8349 8363 8365
= 1112 193
= 1111 1
+ 51 127
* 8369 364
* 8312 512
= 8371 1
+ 364 8054
spec 8331 8054 8332
+ 1173 8054
+ 934 8073
+ 1 8073
= 8376 8377
spec 56 364 1594
refl 8375
law 8380
subst 8378 1173 364 8379 8381
* 8312 1
* 364 1
+ 55 8384
= 8383 8385
spec 4653 127 4654
spec 8386 364 8387
subst 8372 8375 8373 8382 8388
subst 8372 8373 8176 8374 8389
* 1 512
= 1111 8391
= 563 1
+ 127 51
= 1787 7029
spec 15 127 1594
spec 8395 51 8396
= 1 8325
= 8325 1
s 1922
s 1923
= 8401 193
refl 8400
law 8403
subst 8402 1922 127 2032 8404
addS 127 0
law 8406
subst 8399 8400 561 8405 8407
refl 8394
law 8409
subst 8398 8394 561 8408 8410
subst 8393 8394 8369 8397 8411
refl 1459
law 8413
subst 8392 561 8369 8412 8414
subst 8368 8370 8176 8390 8415
refl 1460
law 8417
subst 8367 1459 8176 8416 8418
subst 8308 8349 8309 8366 8419
subst 8308 8309 8177 8348 8420
refl 8305
law 8422
subst 8307 1460 8177 8421 8423
= 8033 1117
refl 8029
law 8426
subst 8425 8 13 2745 8427
subst 8175 8305 8178 8424 8428
subst 8175 8178 8071 8304 8429
refl 8030
law 8431
subst 8174 8029 8071 8430 8432
subst 8066 8072 8064 8173 8433
subst 8065 8030 8064 8434 8432
+ 8061 8184
+ 8077 127
+ 8076 8437
+ 17 8438
+ 8439 8187
= 8440 1
+ 8056 8060
+ 8055 8442
+ 1 8443
+ 5 8444
+ 8075 8438
+ 8074 8446
+ 5 8447
+ 17 8448
= 8449 1
+ 5 8443
+ 1 8451
+ 17 8447
+ 5 8453
= 8454 8
= 8453 1
+ 5 8442
+ 8055 8457
+ 17 8446
+ 8074 8459
= 8460 8095
+ 17 8102
+ 8075 25
= 8462 8463
spec 1646 8056 1647
spec 8464 8060 8465
refl 8458
law 8467
subst 8461 8457 8062 8466 8468
+ 17 8095
+ 8074 25
= 8470 8471
spec 1646 8055 1647
spec 8472 8442 8473
subst 8456 8458 8063 8469 8474
refl 8452
law 8476
subst 8455 8451 8063 8475 8477
spec 32 8443 2757
subst 8450 8452 8064 8478 8479
+ 8060 8184
+ 5 8481
+ 8438 8187
+ 17 8483
= 8484 25
= 8483 1
+ 8056 8059
+ 8055 8487
+ 1 8488
+ 8057 8489
+ 8075 8437
+ 8074 8491
+ 5 8492
+ 8076 8493
= 8494 1
+ 8057 8488
+ 1 8496
+ 8076 8492
+ 5 8498
= 8499 8
= 8498 1
+ 8057 8487
+ 8055 8502
+ 8076 8491
+ 8074 8504
= 8505 8095
+ 8076 8102
+ 8076 1
+ 8075 8508
= 8507 8509
+ 8115 1
+ 5 8511
= 8118 8512
all 8513
spec 34 8057 1594
spec 8514 8056 8515
spec 8510 8059 8516
refl 8503
law 8518
subst 8506 8502 8442 8517 8519
+ 8076 8095
+ 8074 8508
= 8521 8522
spec 8514 8055 8515
spec 8523 8487 8524
subst 8501 8503 8443 8520 8525
refl 8497
law 8527
subst 8500 8496 8443 8526 8528
+ 8076 8
+ 5 8508
= 8530 8531
spec 8514 1 8515
spec 8532 8488 8533
subst 8495 8497 8444 8529 8534
+ 8059 8184
+ 8057 8536
+ 8437 8187
+ 8076 8538
= 8539 8508
= 8538 1
+ 8056 112
+ 8055 8542
+ 1 8543
+ 8058 8544
+ 8075 127
+ 8074 8546
+ 5 8547
+ 8077 8548
= 8549 1
+ 8058 8543
+ 1 8551
+ 8077 8547
+ 5 8553
= 8554 8
= 8553 1
+ 8058 8542
+ 8055 8557
+ 8077 8546
+ 8074 8559
= 8560 8095
+ 8077 8102
+ 8075 8111
= 8562 8563
* 112 519
+ 8565 8
+ 8565 1
+ 5 8567
= 8566 8568
all 8569
spec 34 8058 1594
spec 8570 8056 8571
spec 8564 112 8572
refl 8558
law 8574
subst 8561 8557 8487 8573 8575
+ 8077 8095
+ 8074 8111
= 8577 8578
spec 8570 8055 8571
spec 8579 8542 8580
subst 8556 8558 8488 8576 8581
refl 8552
law 8583
subst 8555 8551 8488 8582 8584
+ 8077 8
+ 5 8111
= 8586 8587
spec 8570 1 8571
spec 8588 8543 8589
subst 8550 8552 8489 8585 8590
+ 112 8184
+ 8058 8592
+ 127 8187
+ 8077 8594
= 8595 8111
= 8594 1
+ 112 8183
+ 1 8598
+ 127 8186
+ 5 8600
= 8601 8
= 8600 1
+ 112 8056
+ 8055 8604
+ 127 8075
+ 8074 8606
= 8607 8095
= 128 4902
spec 15 112 1594
spec 8609 8056 8610
refl 8605
law 8612
subst 8608 8604 8542 8611 8613
+ 127 8095
+ 8074 128
= 8615 8616
+ 364 8
+ 5 1787
= 8618 8619
all 8620
spec 34 112 1594
spec 8621 8055 8622
spec 8617 8056 8623
subst 8603 8605 8543 8614 8624
refl 8599
law 8626
subst 8602 8598 8543 8625 8627
+ 127 8
+ 5 128
= 8629 8630
spec 8621 1 8622
spec 8631 8183 8632
subst 8597 8599 8544 8628 8633
refl 8593
law 8635
subst 8596 8592 8544 8634 8636
+ 8437 1
+ 8077 128
= 8638 8639
+ 8565 5
+ 8641 1
= 8642 8566
all 8643
spec 23 8058 1594
spec 8644 112 8645
spec 8640 8184 8646
subst 8541 8593 8545 8637 8647
subst 8541 8545 8489 8591 8648
refl 8537
law 8650
subst 8540 8536 8489 8649 8651
+ 8438 1
+ 8076 8638
= 8653 8654
spec 8120 8059 8121
spec 8655 8184 8656
subst 8486 8537 8490 8652 8657
subst 8486 8490 8444 8535 8658
refl 8482
law 8660
subst 8485 8481 8444 8659 8661
+ 8439 1
+ 17 8653
= 8663 8664
spec 1666 8060 1667
spec 8665 8184 8666
subst 8441 8482 8445 8662 8667
subst 8441 8445 8064 8480 8668
+ 8061 6870
+ 8439 8046
= 8671 8663
= 8046 1
* 8177 1
* 8180 5
= 8675 1
* 8176 1
+ 55 8677
* 8179 5
+ 4630 8679
= 8680 1
+ 1 8677
+ 5 8679
= 8683 8
= 8679 1
* 8054 1
+ 8686 8384
* 8073 5
* 512 5
+ 8688 8689
= 8690 1
+ 8055 8384
+ 8074 8689
= 8693 8095
* 512 1
= 8695 8391
spec 66 364 1594
spec 8696 1 8697
refl 8692
law 8699
subst 8694 8384 8056 8698 8700
+ 1 8689
= 8690 8702
= 8688 1
* 127 8056
* 364 8075
= 8706 1
* 1 127
* 8708 364
* 8058 1
* 5 8384
= 8710 8711
spec 86 1 1594
spec 85 127 8713
spec 8712 364 8714
* 127 1
* 8716 364
* 364 5
* 8718 512
= 8719 8391
= 8384 8056
spec 66 127 1594
spec 8721 1 8722
refl 8717
law 8724
subst 8720 8716 8708 8723 8725
= 1 8719
* 8718 1
* 364 59
= 8728 8729
* 8689 1
* 512 59
= 8731 8732
all 8733
spec 86 127 1594
spec 8734 1 8735
spec 8730 364 8736
subst 8727 8717 8705 8737 8725
subst 8707 8717 8709 8726 8738
subst 8707 8709 8055 8715 8739
* 127 8384
* 364 8689
= 8742 8384
refl 8741
law 8744
subst 8743 8384 8056 8698 8745
* 8073 1
* 364 8695
= 8747 8748
spec 8734 364 8735
spec 8749 1 8750
subst 8704 8741 8705 8746 8751
subst 8704 8705 8055 8740 8752
refl 8687
law 8754
subst 8703 8686 8055 8753 8755
subst 8691 8692 8183 8701 8756
* 8179 1
+ 8747 8695
= 8758 8759
* 8340 1
* 8114 1
+ 8762 59
= 8761 8763
all 8764
spec 80 8054 1594
spec 8765 364 8766
spec 8760 1 8767
subst 8685 8687 8183 8757 8768
refl 8682
law 8770
subst 8684 8677 8183 8769 8771
+ 1 8679
= 8680 8773
spec 56 1 1594
refl 8678
law 8776
subst 8774 55 1 8775 8777
subst 8681 8682 8184 8772 8778
* 8180 1
+ 55 8758
= 8780 8781
spec 4653 8176 4654
spec 8782 1 8783
subst 8676 8678 8184 8779 8784
= 8046 64
subst 8786 1460 8177 8421 8049
subst 8673 8674 8184 8785 8787
refl 8670
law 8789
subst 8672 6870 8184 8788 8790
+ 1 8046
= 8052 8792
= 8043 1
= 8043 4902
= 8042 1
= 8042 70
refl 8036
law 8798
subst 8797 1460 8177 8421 8799
subst 8796 8210 8068 8256 8800
refl 8037
law 8802
subst 8795 8036 8068 8801 8803
subst 8794 8098 8061 8132 8804
+ 8037 6870
refl 8806
law 8807
subst 8793 8037 8061 8805 8808
subst 8053 8670 8436 8791 8809
subst 8053 8436 8064 8669 8810
subst 8053 8064 8030 8435 8811
subst 8045 6870 17 8051 8812
subst 8035 8037 512 8041 8813
mp 8031 8032 8814
intro 8815
mp 8028 1594 8816
intro 8817
gen 8818
mp 8022 1594 8819
intro 8820
dne 8821
mp 8019 1594 8822
intro 8823
gen 8824
mp 465 8014 8825
intro 8826
dne 8827
mp 479 8008 8828
intro 8829
intro 8830
intro 8831
gen 8832
gen 8833
gen 8834
gen 8835
gen 8836
mp 489 8001 8837
intro 8838
* 127 112
+ 8840 17
* 666 8841
+ 112 8842
= 8843 1
* 5 112
* 1 8845
* 17 112
* 1 8847
* 112 112
* 17 8849
* 1 8850
+ 17 8847
+ 5 8852
+ 8851 8853
+ 8848 8854
+ 8846 8855
+ 64 8856
* 5 8841
+ 8858 112
* 8859 561
+ 8860 17
= 1 8861
= 8861 1
+ 8851 8852
+ 8848 8864
+ 8846 8865
+ 64 8866
+ 8867 5
* 5 17
* 17 127
* 5 8870
* 112 127
* 5 8872
* 127 127
* 112 8874
* 5 8875
+ 112 8872
+ 8876 8877
+ 8873 8878
+ 8871 8879
+ 8869 8880
+ 8881 17
= 8882 1
+ 8866 5
+ 64 8884
+ 8880 17
+ 8869 8886
+ 8869 1
= 8887 8888
= 8886 1
+ 8865 5
+ 8846 8891
+ 8879 17
+ 8871 8893
+ 8871 1
= 8894 8895
= 8893 1
+ 8864 5
+ 8848 8898
+ 8878 17
+ 8873 8900
+ 8873 1
= 8901 8902
= 8900 1
+ 8852 5
+ 8851 8905
+ 8877 17
+ 8876 8907
+ 8876 1
= 8908 8909
= 8907 1
+ 5 8847
+ 17 8912
+ 112 25
= 8914 1663
all 8631
spec 34 17 1594
spec 8916 5 8917
spec 8915 8847 8918
+ 8847 5
+ 17 8920
+ 8872 17
+ 112 8922
= 8923 113
+ 8872 1
+ 1 8872
= 8925 8926
spec 15 8847 1594
spec 8927 5 8928
refl 8921
law 8930
subst 8924 8920 8912 8929 8931
+ 8877 1
+ 112 8925
= 8933 8934
+ 2365 1
= 8936 8629
all 8937
spec 23 17 1594
spec 8938 8847 8939
spec 8935 5 8940
subst 8911 8921 8913 8932 8941
subst 8911 8913 8853 8919 8942
refl 8906
law 8944
subst 8910 8905 8853 8943 8945
+ 8878 1
+ 8876 8933
= 8947 8948
* 364 364
* 127 8950
* 17 8951
+ 8952 5
+ 8953 1
+ 8952 8
= 8954 8955
all 8956
spec 23 8851 1594
spec 8957 8852 8958
spec 8949 5 8959
subst 8904 8906 8854 8946 8960
refl 8899
law 8962
subst 8903 8898 8854 8961 8963
+ 8879 1
+ 8873 8947
= 8965 8966
* 17 8054
+ 8968 5
+ 8969 1
+ 8968 8
= 8970 8971
all 8972
spec 23 8848 1594
spec 8973 8864 8974
spec 8967 5 8975
subst 8897 8899 8855 8964 8976
refl 8892
law 8978
subst 8896 8891 8855 8977 8979
+ 8880 1
+ 8871 8965
= 8981 8982
* 112 364
* 17 8984
+ 8985 5
+ 8986 1
+ 8985 8
= 8987 8988
all 8989
spec 23 8846 1594
spec 8990 8865 8991
spec 8983 5 8992
subst 8890 8892 8856 8980 8993
refl 8885
law 8995
subst 8889 8884 8856 8994 8996
+ 8881 1
+ 8869 8981
= 8998 8999
+ 8920 1
+ 8847 8
= 9001 9002
all 9003
spec 23 64 1594
spec 9004 8866 9005
spec 9000 5 9006
subst 8883 8885 8857 8997 9007
= 8861 42
= 8860 1
+ 8848 17
+ 64 9011
* 9012 1681
+ 8873 112
+ 8869 9014
* 9015 8369
= 9016 1
+ 64 8846
+ 9018 8865
+ 8869 8871
+ 9020 1
+ 8869 8895
= 9021 9022
spec 9004 8846 9005
spec 9023 8865 9024
* 64 1681
* 9011 1681
+ 9026 9027
* 8869 8369
* 9014 8369
+ 9029 9030
= 9031 1
+ 9018 9027
+ 9020 9030
= 9034 9021
= 9030 1
+ 8848 8851
+ 9037 8852
+ 8873 8876
+ 9039 1
+ 8873 8909
= 9040 9041
spec 8973 8851 8974
spec 9042 8852 9043
* 8848 1681
* 17 1681
+ 9045 9046
* 8873 8369
* 112 8369
+ 9048 9049
= 9050 1
+ 9037 9046
+ 9039 9049
= 9053 9040
= 9049 1
+ 8223 8847
* 112 51
+ 9057 8872
= 9058 8926
spec 53 17 1594
refl 9056
law 9061
subst 9059 8223 17 9060 9062
* 112 216
+ 9057 238
= 9064 9065
* 127 8
* 127 5
+ 9068 8716
= 9067 9069
all 9070
spec 74 17 1594
spec 9071 51 9072
spec 9066 112 9073
subst 9055 9056 8852 9063 9074
refl 9052
law 9076
subst 9054 9046 8852 9075 9077
+ 1 9049
= 9050 9079
= 9048 1
* 8848 51
* 8848 112
+ 9082 9083
* 8873 51
* 8873 127
+ 9085 9086
= 9087 1
+ 8848 9083
+ 8873 9086
= 9090 8902
= 9086 1
* 8847 112
* 1 9093
* 8872 127
* 5 9095
= 9096 59
* 8872 1
* 112 8716
= 9098 9099
* 9068 1
* 127 59
= 9101 9102
all 9103
spec 86 17 1594
spec 9104 112 9105
spec 9100 112 9106
refl 9094
law 9108
subst 9097 9093 8850 9107 9109
* 8873 1
* 5 9098
= 9111 9112
spec 85 8847 8713
spec 9113 112 9114
subst 9092 9094 8851 9110 9115
refl 9089
law 9117
subst 9091 9083 8851 9116 9118
+ 1 9086
= 9087 9120
spec 53 8848 1594
refl 9084
law 9123
subst 9121 9082 8848 9122 9124
subst 9088 9089 9037 9119 9125
* 8873 216
+ 9085 9111
= 9127 9128
* 8968 8
* 8968 5
* 8968 1
+ 9131 9132
= 9130 9133
all 9134
spec 74 8848 1594
spec 9135 51 9136
spec 9129 112 9137
subst 9081 9084 9037 9126 9138
refl 9047
law 9140
subst 9080 9045 9037 9139 9141
subst 9051 9052 9038 9078 9142
* 9014 1
+ 9111 238
= 9144 9145
* 8969 1
+ 9132 59
= 9147 9148
all 9149
spec 80 8848 1594
spec 9150 17 9151
spec 9146 1681 9152
subst 9036 9047 9038 9143 9153
subst 9036 9038 8865 9044 9154
refl 9033
law 9156
subst 9035 9027 8865 9155 9157
+ 1 9030
= 9031 9159
= 9029 1
* 64 51
* 64 112
+ 9162 9163
* 8869 51
* 8869 127
+ 9165 9166
= 9167 1
+ 64 9163
+ 8869 9166
= 9170 8888
* 8869 1
* 5 70
= 9172 9173
spec 85 5 8713
spec 9174 112 9175
refl 9169
law 9177
subst 9171 9163 8846 9176 9178
+ 1 9166
= 9167 9180
spec 53 64 1594
refl 9164
law 9183
subst 9181 9162 64 9182 9184
subst 9168 9169 9018 9179 9185
* 8869 216
+ 9165 9172
= 9187 9188
* 8847 8
* 8847 5
* 8847 1
+ 9191 9192
= 9190 9193
all 9194
spec 74 64 1594
spec 9195 51 9196
spec 9189 112 9197
subst 9161 9164 9018 9186 9198
refl 9028
law 9200
subst 9160 9026 9018 9199 9201
subst 9032 9033 9019 9158 9202
* 9015 1
+ 9172 9144
= 9204 9205
* 8920 1
+ 9192 59
= 9207 9208
all 9209
spec 80 64 1594
spec 9210 9011 9211
spec 9206 1681 9212
subst 9017 9028 9019 9203 9213
subst 9017 9019 8867 9025 9214
* 9012 283
* 9015 561
= 9217 9204
= 561 1
spec 8609 51 8610
= 1 8394
= 8394 1
= 8400 193
add0 112
law 9224
refl 1709
law 9226
subst 9223 1708 112 9225 9227
addS 112 0
law 9229
subst 9222 1709 283 9228 9230
refl 1652
law 9232
subst 9221 1652 283 9231 9233
subst 9219 1652 1681 9220 9234
refl 9216
law 9236
subst 9218 283 1681 9235 9237
* 1 561
= 8860 9239
= 8859 1
+ 64 8848
+ 9242 17
+ 8869 8873
+ 9244 1
+ 8869 8902
= 9245 9246
spec 9004 8848 9005
spec 9247 17 9248
= 8859 1655
= 8858 1
* 1 8912
* 5 25
+ 8869 59
= 9253 9254
spec 73 5 8274
spec 9255 8847 9256
= 8858 59
= 8841 1
= 8841 42
= 8716 8708
spec 66 112 1594
spec 9261 17 9262
refl 445
law 9264
subst 9260 348 8847 9263 9265
subst 9259 8920 8912 8929 9266
refl 448
law 9268
subst 9258 445 8912 9267 9269
subst 9251 9252 9242 9257 9270
refl 449
law 9272
subst 9250 448 9242 9271 9273
subst 9241 9243 9012 9249 9274
refl 450
law 9276
subst 9240 449 9012 9275 9277
subst 9010 9216 9013 9238 9278
subst 9010 9013 8867 9215 9279
refl 451
law 9281
subst 9009 450 8867 9280 9282
subst 8863 8868 8857 9008 9283
subst 8862 451 8857 9284 9282
+ 8851 8912
+ 8848 9286
+ 8846 9287
+ 64 9288
+ 17 9289
+ 17 8872
+ 8876 9291
+ 8873 9292
+ 8871 9293
+ 8869 9294
+ 112 9295
= 9296 1
+ 17 9288
+ 64 9298
+ 112 9294
+ 8869 9300
= 9301 8888
= 9300 1
+ 17 9287
+ 8846 9304
+ 112 9293
+ 8871 9306
= 9307 8895
= 9306 1
+ 17 9286
+ 8848 9310
+ 112 9292
+ 8873 9312
= 9313 8902
= 9312 1
+ 8851 8913
+ 112 9291
+ 8876 9317
= 9318 8909
refl 9316
law 9320
subst 9319 8913 8853 8919 9321
+ 112 8909
+ 8876 113
= 9323 9324
spec 8916 8851 8917
spec 9325 8912 9326
subst 9315 9316 8854 9322 9327
refl 9311
law 9329
subst 9314 9310 8854 9328 9330
+ 112 8902
+ 8873 113
= 9332 9333
spec 8916 8848 8917
spec 9334 9286 9335
subst 9309 9311 8855 9331 9336
refl 9305
law 9338
subst 9308 9304 8855 9337 9339
+ 112 8895
+ 8871 113
= 9341 9342
spec 8916 8846 8917
spec 9343 9287 9344
subst 9303 9305 8856 9340 9345
refl 9299
law 9347
subst 9302 9298 8856 9346 9348
+ 112 8888
+ 8869 113
= 9350 9351
spec 8916 64 8917
spec 9352 9288 9353
subst 9297 9299 8857 9349 9354
= 8843 113
= 8842 1
* 1 112
+ 1 9358
+ 51 9359
* 9360 8912
* 5 127
+ 5 9362
+ 51 9363
* 9364 9291
= 9365 1
+ 8846 9037
+ 64 9367
+ 8912 9368
+ 8871 9039
+ 8869 9370
+ 9291 9371
= 9372 1
+ 8851 8847
+ 8848 9374
+ 8846 9375
+ 64 9376
+ 5 9377
+ 8876 8872
+ 8873 9379
+ 8871 9380
+ 8869 9381
+ 17 9382
= 9383 1
+ 5 9376
+ 64 9385
+ 17 9381
+ 8869 9387
= 9388 8888
= 9387 1
+ 5 9375
+ 8846 9391
+ 17 9380
+ 8871 9393
= 9394 8895
= 9393 1
+ 5 9374
+ 8848 9397
+ 17 9379
+ 8873 9399
= 9400 8902
+ 17 8909
+ 8876 25
= 9402 9403
spec 1646 8851 1647
spec 9404 8847 9405
refl 9398
law 9407
subst 9401 9397 9286 9406 9408
+ 17 8902
+ 8873 25
= 9410 9411
spec 1646 8848 1647
spec 9412 9374 9413
subst 9396 9398 9287 9409 9414
refl 9392
law 9416
subst 9395 9391 9287 9415 9417
+ 17 8895
+ 8871 25
= 9419 9420
spec 1646 8846 1647
spec 9421 9375 9422
subst 9390 9392 9288 9418 9423
refl 9386
law 9425
subst 9389 9385 9288 9424 9426
+ 17 8888
+ 8869 25
= 9428 9429
spec 1646 64 1647
spec 9430 9376 9431
subst 9384 9386 9289 9427 9432
+ 8847 9368
+ 5 9434
+ 8872 9371
+ 17 9436
= 9437 25
= 9436 1
+ 8847 9367
+ 64 9440
+ 8872 9370
+ 8869 9442
= 9443 8888
= 9442 1
+ 8847 9037
+ 8846 9446
+ 8872 9039
+ 8871 9448
= 9449 8895
= 9448 1
+ 8847 8851
+ 8848 9452
+ 8872 8876
+ 8873 9454
= 9455 8902
spec 8927 8851 8928
refl 9453
law 9458
subst 9456 9452 9374 9457 9459
+ 8872 8902
+ 8873 8925
= 9461 9462
+ 8054 8
+ 8054 1
+ 5 9465
= 9464 9466
all 9467
spec 34 8847 1594
spec 9468 8848 9469
spec 9463 8851 9470
subst 9451 9453 9375 9460 9471
refl 9447
law 9473
subst 9450 9446 9375 9472 9474
+ 8872 8895
+ 8871 8925
= 9476 9477
spec 9468 8846 9469
spec 9478 9037 9479
subst 9445 9447 9376 9475 9480
refl 9441
law 9482
subst 9444 9440 9376 9481 9483
+ 8872 8888
+ 8869 8925
= 9485 9486
spec 9468 64 9469
spec 9487 9367 9488
subst 9439 9441 9377 9484 9489
refl 9435
law 9491
subst 9438 9434 9377 9490 9492
+ 9291 1
+ 17 8925
= 9494 9495
spec 1666 8847 1667
spec 9496 9368 9497
subst 9373 9435 9378 9493 9498
subst 9373 9378 9289 9433 9499
* 51 8912
* 9359 8912
+ 9501 9502
* 51 9291
* 9363 9291
+ 9504 9505
= 9506 1
+ 8912 9502
+ 9291 9505
= 9509 9494
= 9505 1
+ 8846 8851
+ 9242 9512
+ 8871 8876
+ 9244 9514
= 9515 1
+ 8848 9512
+ 64 9517
+ 8873 9514
+ 8869 9519
= 9520 8888
+ 8873 8895
+ 8871 8902
= 9522 9523
+ 8968 1
+ 5 9525
= 8971 9526
all 9527
spec 34 8848 1594
spec 9528 8846 9529
spec 9524 8851 9530
refl 9518
law 9532
subst 9521 9517 9367 9531 9533
spec 9247 9512 9248
subst 9516 9518 9368 9534 9535
* 9358 8912
+ 9252 9537
* 5 9291
* 9362 9291
+ 9539 9540
= 9541 1
+ 9242 9537
+ 9244 9540
= 9544 9245
= 9540 1
* 9358 5
* 9358 8847
+ 9547 9548
* 9362 17
* 9362 8872
+ 9550 9551
= 9552 1
+ 8846 9548
+ 8871 9551
= 9555 8895
= 9551 1
* 112 8847
* 1 9558
* 127 8872
* 5 9560
= 9561 59
= 9560 1
* 348 112
* 8840 127
= 9565 8708
refl 9564
law 9567
subst 9566 348 8847 9263 9568
= 1 9565
* 8840 1
* 127 238
= 9571 9572
all 8730
spec 86 112 1594
spec 9574 17 9575
spec 9573 112 9576
subst 9570 9564 9558 9577 9568
subst 9563 9564 9093 9569 9578
subst 9563 9093 8850 9107 9579
refl 9559
law 9581
subst 9562 9558 8850 9580 9582
* 9362 1
* 5 8716
= 9584 9585
spec 85 112 8713
spec 9586 8847 9587
subst 9557 9559 8851 9583 9588
refl 9554
law 9590
subst 9556 9548 8851 9589 9591
+ 1 9551
= 9552 9593
= 9550 1
* 1 148
* 5 146
= 9597 59
spec 9261 5 9262
refl 9596
law 9600
subst 9598 148 8845 9599 9601
spec 9586 5 9587
subst 9595 9596 8846 9602 9603
refl 9549
law 9605
subst 9594 9547 8846 9604 9606
subst 9553 9554 9512 9592 9607
* 9362 25
+ 9550 9584
= 9609 9610
* 17 364
* 9612 8
* 9612 5
* 9612 1
+ 9614 9615
= 9613 9616
all 9617
spec 74 9358 1594
spec 9618 5 9619
spec 9611 8847 9620
subst 9546 9549 9512 9608 9621
refl 9543
law 9623
subst 9545 9537 9512 9622 9624
+ 1 9540
= 9541 9626
refl 9538
law 9628
subst 9627 9252 9242 9257 9629
subst 9542 9543 9513 9625 9630
* 9363 1
+ 59 9584
= 9632 9633
spec 79 9358 8300
spec 9634 8912 9635
subst 9511 9538 9513 9631 9636
subst 9511 9513 9368 9536 9637
refl 9508
law 9639
subst 9510 9502 9368 9638 9640
+ 1 9505
= 9506 9642
= 9504 1
* 51 8847
+ 4630 9645
* 51 8872
+ 732 9647
= 9648 1
+ 5 9645
+ 17 9647
= 9651 25
spec 56 8847 1594
refl 9650
law 9654
subst 9652 9645 8847 9653 9655
+ 1 9647
= 9648 9657
refl 9646
law 9659
subst 9658 4630 5 4637 9660
subst 9649 9650 8912 9656 9661
* 51 25
+ 732 55
= 9663 9664
* 51 8
+ 4630 55
= 9666 9667
all 9668
spec 74 51 1594
spec 9669 5 9670
spec 9665 8847 9671
subst 9644 9646 8912 9662 9672
refl 9503
law 9674
subst 9643 9501 8912 9673 9675
subst 9507 9508 9369 9641 9676
* 9364 1
+ 55 9632
= 9678 9679
spec 4653 9359 4654
spec 9680 8912 9681
subst 9366 9503 9369 9677 9682
subst 9366 9369 9289 9500 9683
* 9360 445
* 9364 8841
= 9686 9678
refl 9685
law 9688
subst 9687 445 8912 9267 9689
* 1 8841
= 8842 9691
= 666 1
+ 9359 51
+ 9363 51
= 9695 1
+ 51 9358
+ 1 9697
spec 5404 9358 5406
+ 9358 51
+ 1 9700
+ 9362 51
+ 5 9702
= 9703 8
+ 9362 1
+ 1 9362
= 9705 9706
spec 15 9358 1594
spec 9707 51 9708
refl 9701
law 9710
subst 9704 9700 9697 9709 9711
+ 9363 1
+ 5 9705
= 9713 9714
spec 22 9358 5415
spec 9715 51 9716
subst 9696 9701 9698 9712 9717
subst 9696 9698 9360 9699 9718
s 9359
= 1 9695
+ 9359 0
s 9722
+ 9363 0
s 9724
= 9725 193
add0 9359
law 9727
refl 9723
law 9729
subst 9726 9722 9359 9728 9730
addS 9359 0
law 9732
subst 9696 9723 9720 9731 9733
refl 9694
law 9735
subst 9721 9694 9720 9734 9736
= 666 193
= 568 1
* 1681 1
* 8369 5
= 9741 1
+ 55 238
+ 4630 9068
= 9744 1
+ 1 238
+ 5 9068
= 9747 8
spec 9261 1 9262
refl 9746
law 9750
subst 9748 238 9358 9749 9751
+ 1 9068
= 9744 9753
refl 9743
law 9755
subst 9754 55 1 8775 9756
subst 9745 9746 9359 9752 9757
* 8369 1
+ 55 8716
= 9759 9760
spec 4653 112 4654
spec 9761 1 9762
subst 9742 9743 9359 9758 9763
= 568 64
refl 288
law 9766
subst 9765 283 1681 9235 9767
subst 9739 9740 9359 9764 9768
refl 444
law 9770
subst 9738 288 9359 9769 9771
subst 9693 9720 9694 9737 9772
subst 9693 9694 9360 9719 9773
refl 446
law 9775
subst 9692 444 9360 9774 9776
subst 9357 9685 9361 9690 9777
subst 9357 9361 9289 9684 9778
refl 447
law 9780
subst 9356 446 9289 9779 9781
subst 8844 9290 8857 9355 9782
subst 8844 8857 451 9285 9783
gen 9784
gen 9785
gen 9786
gen 9787
mp 456 8839 9788
intro 9789
imp 423 7629
all 9791
imp 9792 89
all 9793
imp 9794 89
imp 204 9795
all 9796
spec 9796 1 1594
spec 92 1 1594
mp 92 9798 9799
intro 9800
imp 287 7629
all 9802
imp 9803 89
all 9804
imp 9805 89
imp 379 9806
imp 9796 9807
all 9808
= 7 0
imp 9810 89
all 9811
imp 9812 89
imp 9813 434
all 9814
imp 9815 89
all 9816
imp 9817 89
imp 97 9818
ind 9796
* 6 112
s 9821
* 9822 1
* 303 0
s 9824
= 9823 9825
imp 9826 89
all 9827
imp 9828 89
imp 9813 9829
all 9830
spec 9816 0 1594
spec 181 1 1594
imp 97 186
imp 6273 9834
all 3166
spec 125 193 1594
spec 9836 0 9837
spec 9835 1 9838
mp 9813 9839 1594
mp 97 9840 3089
mp 180 9833 9841
intro 9842
dne 9843
intro 9844
gen 9845
mp 9831 9832 9846
intro 9847
intro 9848
mp 9819 9820 9849
spec 6829 5 6830
mp 102 9851 6832
mp 379 9852 1594
mp 204 1594 9853
= 7 561
imp 9855 89
all 9856
imp 9857 89
* 1112 17
s 9859
= 7639 9860
imp 9861 89
all 9862
imp 9863 89
imp 9858 9864
all 9865
imp 9866 89
all 9867
imp 9868 89
* 384 5
= 9870 7833
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
* 514 5
= 9877 7844
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 7620 9884
imp 1848 9885
imp 6379 9886
imp 6372 9887
imp 5947 6426
imp 229 9889
all 9890
* 685 5
s 7869
= 9892 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 379 9900
imp 6506 9901
imp 9891 9902
imp 6422 9903
all 9904
= 216 519
imp 9906 89
all 9907
imp 9908 89
= 59 690
imp 9910 89
all 9911
imp 9912 89
imp 363 9913
imp 229 9914
all 9915
* 752 5
* 1246 1
s 9918
= 9917 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 379 9926
imp 375 9927
imp 9916 9928
imp 9909 9929
all 9930
all 9931
spec 400 112 1594
spec 9932 17 9933
spec 9905 17 9934
spec 9888 5 9935
mp 359 9936 1594
mp 371 9937 1594
mp 4112 9938 4610
mp 750 9939 1594
= 7 563
imp 9941 89
all 9942
imp 9943 89
* 1827 17
s 9945
= 7969 9946
imp 9947 89
all 9948
imp 9949 89
imp 9944 9950
all 9951
imp 9952 89
all 9953
imp 9954 89
= 7 1810
imp 9956 89
all 9957
imp 9958 89
* 6645 1
* 3220 17
s 9961
= 9960 9962
imp 9963 89
all 9964
imp 9965 89
imp 9959 9966
all 9967
imp 9968 89
all 9969
imp 9970 89
* 127 9946
+ 9972 17
* 1827 9973
s 9974
= 7969 9975
imp 9976 89
all 9977
imp 9978 89
imp 9944 9979
all 9980
* 17 7833
+ 9982 1
spec 9969 9983 1594
* 752 1
= 9985 5
imp 9986 89
all 9987
imp 9988 89
s 8046
* 7688 9990
* 112 9990
+ 9992 5
* 1112 9993
s 9994
= 1 9975
* 1827 1
s 9997
* 127 9998
+ 9999 1
* 1827 10000
s 10001
* 7941 9998
= 10002 10003
* 3220 1
s 10005
* 5 10006
+ 10007 1
* 3220 10008
s 10009
* 3220 5
s 10011
* 10012 10006
= 10010 10013
all 10014
spec 411 1112 1594
spec 10015 112 10016
spec 10004 5 10017
refl 9995
law 10019
subst 9996 9995 9991 10018 10020
imp 5294 89
* 7941 9946
= 7969 10023
imp 10024 89
all 10025
imp 10026 89
* 3220 364
s 10028
= 9985 10029
imp 10030 89
all 10031
imp 10032 89
* 10029 5
= 9985 10034
imp 10035 89
all 10036
imp 10037 89
imp 10033 10038
= 7900 17
imp 10040 89
all 10041
imp 10042 89
= 7900 69
imp 10044 89
all 10045
imp 10046 89
imp 10043 10047
all 10048
* 193 512
s 10050
spec 249 10051 1594
spec 10049 7688 10052
spec 10039 9990 10053
= 9960 10029
imp 10055 89
all 10056
imp 10057 89
imp 7968 10058
spec 10059 1 1594
spec 209 127 7574
spec 252 1 1594
spec 251 127 10062
mp 9944 10063 1594
mp 1786 10061 10064
mp 10022 10065 1594
mp 1860 10060 10066
mp 7973 10054 10067
mp 10027 1594 10068
intro 10069
* 3220 112
s 10071
* 10029 10072
= 9960 10073
imp 10074 89
all 10075
imp 10076 89
subst 1925 1 127 1594 2025
* 3442 1
= 10079 5
imp 10080 89
all 10081
imp 10082 89
* 9990 7688
= 1 10023
* 7941 1
* 1 7941
= 10086 10087
spec 66 7688 1594
spec 10088 9990 10089
refl 9991
law 10091
subst 10085 9991 10084 10090 10092
* 3355 1
= 10094 9946
imp 10095 89
all 10096
imp 10097 89
= 10079 10072
imp 10099 89
all 10100
imp 10101 89
* 10072 5
= 10079 10103
imp 10104 89
all 10105
imp 10106 89
imp 10102 10107
* 5052 1
= 10109 17
imp 10110 89
all 10111
imp 10112 89
= 10109 69
imp 10114 89
all 10115
imp 10116 89
imp 10113 10117
all 10118
spec 249 3123 1594
spec 10119 9990 10120
spec 10108 7688 10121
* 3123 17
= 10123 9990
spec 10096 17 1594
mp 10124 10125 1594
intro 10126
mp 10098 10122 10127
subst 10083 10084 9991 10093 10128
subst 10077 127 1 10078 10129
mp 10027 1594 10130
intro 10131
mp 10022 10070 10132
intro 10133
dne 10134
subst 9989 9991 9995 10021 10135
intro 10136
gen 10137
mp 9981 9984 10138
intro 10139
mp 9971 1594 10140
intro 10141
gen 10142
mp 9873 1594 10143
intro 10144
dne 10145
mp 9955 1594 10146
intro 10147
gen 10148
mp 9876 9940 10149
intro 10150
dne 10151
mp 9869 1594 10152
intro 10153
gen 10154
mp 9794 9854 10155
intro 10156
dne 10157
intro 10158
intro 10159
gen 10160
mp 9809 9850 10161
mp 9797 9801 10162
intro 10163
intro 10164
gen 10165
gen 10166
mp 443 9790 10167
intro 10168
s 148
* 17 10170
+ 10171 5
* 112 10172
s 10173
= 10174 1
* 17 17
* 5 10176
* 1 10177
+ 4658 8869
+ 10178 10179
+ 51 10180
s 348
* 10182 10170
= 1 10183
= 10183 1
+ 51 8869
+ 51 4658
* 10186 10187
+ 51 8847
+ 51 8845
* 10189 10190
= 10191 1
+ 10178 8869
+ 10187 10193
* 5 8850
+ 10195 8847
+ 10190 10196
= 10197 1
+ 4658 10193
+ 51 10199
+ 8845 10196
+ 51 10201
= 10202 216
+ 10195 1
+ 8845 10204
+ 8845 1
+ 10195 10206
= 10205 10207
+ 8870 8
+ 8870 1
+ 5 10210
= 10209 10211
all 10212
spec 34 4658 1594
spec 10213 10178 10214
spec 10208 8869 10215
refl 10200
law 10217
subst 10203 10199 10180 10216 10218
+ 10190 1
+ 51 10206
= 10220 10221
spec 1697 4658 1698
spec 10222 10193 10223
subst 10198 10200 10181 10219 10224
* 51 10187
* 8869 10187
+ 10226 10227
* 51 10190
* 8847 10190
+ 10229 10230
= 10231 1
+ 10187 10227
+ 10190 10230
= 10234 10220
= 10230 1
+ 8869 10178
+ 8847 1
+ 1 8847
= 10238 10239
spec 15 8869 1594
spec 10240 10178 10241
* 8869 4658
+ 9165 10243
* 8847 51
* 8847 8845
+ 10245 10246
= 10247 1
+ 8869 10243
+ 8847 10246
= 10250 10238
= 10246 1
* 1 10176
* 5 10253
* 5 8849
* 17 10255
= 10256 1
* 64 10176
spec 9174 10176 9175
* 59 10176
* 69 8849
* 1 8849
= 10261 10262
= 70 4658
spec 66 5 1594
spec 10264 1 10265
refl 10260
law 10267
subst 10263 59 64 10266 10268
= 1 10261
* 148 1
* 112 59
= 10271 10272
all 10273
spec 86 5 1594
spec 10274 1 10275
spec 84 10176 10276
subst 10270 10260 10254 10277 10268
subst 10257 10260 10258 10269 10278
subst 10257 10258 10178 10259 10279
* 17 4658
* 5 10281
* 112 8845
* 17 10283
= 10284 70
= 10283 1
* 4658 17
* 8845 1
* 5 238
= 10288 10289
spec 85 17 8713
spec 10290 17 10291
* 70 17
* 148 112
= 10294 9358
= 238 9358
spec 66 17 1594
spec 10296 1 10297
refl 10293
law 10299
subst 10295 70 4658 10298 10300
= 1 10294
spec 9104 1 9105
spec 10273 17 10303
subst 10302 10293 10281 10304 10300
subst 10286 10293 10287 10301 10305
subst 10286 10287 10253 10292 10306
refl 10282
law 10308
subst 10285 10281 10253 10307 10309
* 17 238
= 9192 10311
spec 10274 17 10275
spec 10312 4658 10313
subst 10252 10282 10254 10310 10314
subst 10252 10254 10178 10280 10315
refl 10249
law 10317
subst 10251 10243 10178 10316 10318
+ 1 10246
= 10247 10320
spec 53 8869 1594
refl 10244
law 10323
subst 10321 9165 8869 10322 10324
subst 10248 10249 10237 10319 10325
* 8847 216
+ 10245 9192
= 10327 10328
* 8872 8
* 8872 5
+ 10331 9098
= 10330 10332
all 10333
spec 74 8869 1594
spec 10334 51 10335
spec 10329 4658 10336
subst 10236 10244 10237 10326 10337
subst 10236 10237 10193 10242 10338
refl 10233
law 10340
subst 10235 10227 10193 10339 10341
+ 1 10230
= 10231 10343
= 10229 1
* 51 51
* 51 4658
+ 10346 10347
* 51 8845
+ 10346 10349
= 10350 1
+ 51 10347
+ 51 10349
= 10353 216
spec 56 4658 1594
refl 10352
law 10356
subst 10354 10347 4658 10355 10357
+ 1 10349
= 10350 10359
spec 56 51 1594
refl 10348
law 10362
subst 10360 10346 51 10361 10363
subst 10351 10352 10187 10358 10364
* 51 216
+ 10346 55
= 10366 10367
spec 9669 51 9670
spec 10368 4658 10369
subst 10345 10348 10187 10365 10370
refl 10228
law 10372
subst 10344 10226 10187 10371 10373
subst 10232 10233 10194 10342 10374
* 10189 1
+ 55 9192
= 10376 10377
spec 4653 8869 4654
spec 10378 10187 10379
subst 10192 10228 10194 10375 10380
subst 10192 10194 10181 10225 10381
* 10186 402
* 10189 10170
= 10384 10376
= 10170 1
+ 4658 51
+ 1 8845
= 10206 10388
spec 15 4658 1594
spec 10389 51 10390
s 4658
+ 8845 51
= 1 10393
= 10393 1
+ 4658 0
s 10396
+ 8845 0
s 10398
= 10399 193
add0 4658
law 10401
refl 10397
law 10403
subst 10400 10396 4658 10402 10404
addS 4658 0
law 10406
subst 10395 10397 10392 10405 10407
refl 10387
law 10409
subst 10394 10387 10392 10408 10410
= 10170 193
refl 402
law 10413
subst 10412 70 4658 10298 10414
subst 10386 10392 10387 10411 10415
subst 10386 10387 10187 10391 10416
refl 10383
law 10418
subst 10385 402 10187 10417 10419
* 1 10170
= 10183 10421
= 10182 1
+ 8869 51
spec 10240 51 10241
s 8869
+ 8847 51
= 1 10427
= 10427 1
+ 8869 0
s 10430
+ 8847 0
s 10432
= 10433 193
add0 8869
law 10435
refl 10431
law 10437
subst 10434 10430 8869 10436 10438
addS 8869 0
law 10440
subst 10429 10431 10426 10439 10441
refl 10424
law 10443
subst 10428 10424 10426 10442 10444
= 10182 193
spec 10296 5 10297
refl 407
law 10448
subst 10446 69 8869 10447 10449
subst 10423 10426 10424 10445 10450
subst 10423 10424 10186 10425 10451
refl 408
law 10453
subst 10422 407 10186 10452 10454
subst 10185 10383 10188 10420 10455
subst 10185 10188 10181 10382 10456
subst 10184 408 10181 10457 10454
+ 10180 51
+ 8845 8847
+ 10195 10460
+ 10461 51
= 10462 1
+ 51 10179
+ 10178 10464
+ 10195 216
+ 51 10204
= 10466 10467
* 17 8875
+ 10469 8
+ 10469 1
+ 5 10471
= 10470 10472
all 10473
spec 34 10178 1594
spec 10474 51 10475
spec 10468 10179 10476
+ 10179 51
+ 10178 10478
+ 10460 51
+ 10195 10480
= 10481 10204
= 10480 1
+ 4658 10186
+ 8845 216
= 10485 10221
spec 10213 51 10214
spec 10486 8869 10487
+ 4658 10424
+ 8845 10427
= 10490 10206
refl 10489
law 10492
subst 10491 10424 10186 10425 10493
+ 10460 1
+ 8845 10238
= 10495 10496
+ 8870 5
+ 10498 1
= 10499 10209
all 10500
spec 23 4658 1594
spec 10501 8869 10502
spec 10497 51 10503
subst 10483 10489 10484 10494 10504
subst 10483 10484 10464 10488 10505
refl 10479
law 10507
subst 10482 10478 10464 10506 10508
+ 10461 1
+ 10195 10495
= 10510 10511
+ 10469 5
+ 10513 1
= 10514 10470
all 10515
spec 23 10178 1594
spec 10516 10179 10517
spec 10512 51 10518
subst 10463 10479 10465 10509 10519
subst 10463 10465 10181 10477 10520
s 10180
= 1 10462
+ 10180 0
s 10524
+ 10461 0
s 10526
= 10527 193
add0 10180
law 10529
refl 10525
law 10531
subst 10528 10524 10180 10530 10532
addS 10180 0
law 10534
subst 10463 10525 10522 10533 10535
refl 10459
law 10537
subst 10523 10459 10522 10536 10538
= 10174 193
= 10173 1
* 1 8869
+ 10542 5
+ 1 10543
* 17 10544
* 5 8847
+ 10546 17
+ 5 10547
* 112 10548
= 10549 1
* 17 10543
+ 70 10551
* 112 10547
+ 148 10553
= 10554 1
+ 4658 10551
+ 8845 10553
= 10557 10206
= 10553 1
* 17 10542
+ 10560 69
* 112 10546
+ 10562 348
= 10563 1
+ 10178 69
+ 10195 348
= 10566 10204
refl 10565
law 10568
subst 10567 69 8869 10447 10569
+ 1 348
= 10563 10571
= 10562 1
* 17 8869
* 1 10574
* 5 9558
= 10576 59
= 9558 1
* 8869 17
spec 10312 17 10313
* 69 17
= 9564 9358
refl 10581
law 10583
subst 10582 69 8869 10447 10584
= 1 9564
* 348 1
* 112 70
= 10587 10588
spec 9104 5 9105
spec 10589 17 10590
subst 10586 10581 10574 10591 10584
subst 10578 10581 10579 10585 10592
subst 10578 10579 10177 10580 10593
refl 10575
law 10595
subst 10577 10574 10177 10594 10596
* 4658 8869
spec 10290 8869 10291
* 70 8869
* 148 8847
= 10601 8848
refl 10600
law 10603
subst 10602 70 4658 10298 10604
= 1 10601
spec 10273 8869 10303
subst 10606 10600 10560 10607 10604
subst 10573 10600 10598 10605 10608
subst 10573 10598 10575 10599 10609
subst 10573 10575 10178 10597 10610
refl 10561
law 10612
subst 10572 10560 10178 10611 10613
subst 10564 10565 10193 10570 10614
+ 10546 1
* 112 10616
+ 10562 238
= 10617 10618
spec 9071 10542 9072
spec 10619 5 10620
subst 10559 10561 10193 10615 10621
refl 10556
law 10623
subst 10558 10551 10193 10622 10624
+ 1 10553
= 10554 10626
refl 10552
law 10628
subst 10627 70 4658 10298 10629
subst 10555 10556 10199 10625 10630
spec 9071 1 9072
spec 8236 10543 10632
subst 10550 10552 10199 10631 10633
subst 10550 10199 10180 10216 10634
= 10173 238
= 10172 1
+ 10543 1
+ 10547 5
= 10639 1
+ 10542 13
+ 10546 8
+ 5 10616
= 10642 10643
* 17 8872
+ 10645 8
+ 10645 1
+ 5 10647
= 10646 10648
all 10649
spec 34 10542 1594
spec 10650 1 10651
spec 10644 5 10652
+ 10542 8
+ 10546 18
= 10655 10616
refl 10654
law 10657
subst 10656 8 13 2745 10658
+ 10547 1
+ 10546 25
= 10660 10661
+ 10645 5
+ 10663 1
= 10664 10646
all 10665
spec 23 10542 1594
spec 10666 5 10667
spec 10662 1 10668
subst 10640 10654 10641 10659 10669
subst 10640 10641 10544 10653 10670
= 10172 13
= 10171 1
* 5 10187
* 17 10190
= 10675 1
+ 5 10542
spec 1747 10542 1748
* 5 4658
+ 8220 10679
* 17 8845
+ 8223 10681
= 10682 1
+ 5 10679
+ 17 10681
= 10685 25
= 10681 1
* 64 17
spec 9174 17 9175
* 59 17
* 69 112
= 10691 9358
refl 10690
law 10693
subst 10692 59 64 10266 10694
= 1 10691
spec 84 17 10276
subst 10696 10690 10679 10697 10694
subst 10687 10690 10688 10695 10698
subst 10687 10688 10542 10689 10699
refl 10684
law 10701
subst 10686 10679 10542 10700 10702
+ 1 10681
= 10682 10704
refl 10680
law 10706
subst 10705 8220 5 8246 10707
subst 10683 10684 10677 10703 10708
spec 8253 4658 8254
subst 10676 10680 10677 10709 10710
subst 10676 10677 10543 10678 10711
= 10171 70
refl 403
law 10714
subst 10713 402 10187 10417 10715
subst 10673 10674 10543 10712 10716
refl 404
law 10718
subst 10672 403 10543 10717 10719
subst 10637 10638 10544 10671 10720
refl 405
law 10722
subst 10636 404 10544 10721 10723
subst 10541 10545 10180 10635 10724
refl 406
law 10726
subst 10540 405 10180 10725 10727
subst 10175 10522 10459 10539 10728
subst 10175 10459 10181 10521 10729
subst 10175 10181 408 10458 10730
gen 10731
gen 10732
gen 10733
mp 412 10169 10734
intro 10735
* 1131 5
* 3123 1
s 10738
= 10737 10739
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
= 58 364
imp 10747 89
all 10748
spec 6378 193 1594
spec 220 1 1594
mp 220 10750 10751
= 113 127
imp 10753 89
all 10754
imp 10755 89
imp 635 186
imp 1206 10757
spec 9836 17 9837
spec 10758 112 10759
+ 193 5
= 10761 17
spec 421 5 1594
= 1732 1
= 1 1621
subst 10765 7 5397 5456 5454
+ 216 5
spec 1697 1 1698
spec 1696 5 10768
= 1732 42
refl 10761
law 10771
subst 10770 193 216 5664 10772
subst 10764 10767 5397 10769 10773
subst 10764 5397 7 10766 10774
subst 10764 7 17 1594 10775
mp 10762 10763 10776
intro 10777
mp 423 10760 10778
mp 10756 10779 1594
mp 7620 10752 10780
* 1445 5
s 10094
= 10782 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
* 1131 1
* 1130 1130
* 1130 10792
s 10793
= 10791 10794
imp 10795 89
all 10796
= 216 1130
imp 10798 89
all 10799
imp 10800 89
spec 346 380 1594
= 216 568
imp 10803 89
all 10804
imp 10805 89
imp 229 10806
imp 7781 10807
spec 236 168 1594
spec 10808 364 10809
mp 7777 10810 7812
mp 6422 10811 1594
mp 10801 10802 10812
* 1097 5
s 10079
= 10814 10815
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
* 561 17
* 561 1444
* 10823 10824
+ 10825 5
* 1445 10826
= 10827 10783
imp 10828 89
all 10829
imp 10830 89
* 283 5
* 283 1130
* 10832 10833
+ 10834 1
spec 10820 10835 1594
* 1131 10835
* 3123 10834
s 10838
= 10837 10839
spec 10829 10834 1594
= 10827 1
* 1131 10834
+ 10843 10791
* 1445 10825
+ 10845 10782
= 10846 1
+ 10843 10794
* 1444 1444
* 1444 10849
s 10850
+ 10845 10851
= 10852 1
* 513 10834
s 10854
+ 10843 10855
* 795 10825
s 10857
+ 10845 10858
= 10859 1
+ 1131 513
* 10861 10834
s 10862
+ 1445 795
* 10864 10825
s 10865
* 1 10825
s 10867
= 10866 10868
= 1 3355
= 3355 1
+ 283 168
* 10872 512
s 10873
+ 561 283
* 10875 519
s 10876
= 10877 1
+ 1130 513
s 10879
= 1 10864
+ 1445 1
+ 1444 1
s 10883
= 10882 10884
spec 11 1130 1594
spec 10885 513 10886
refl 10861
law 10888
subst 10881 10861 10880 10887 10889
= 10877 193
* 10875 1
+ 571 288
= 10892 10893
+ 563 5
* 10895 1
+ 7041 59
= 10896 10897
all 10898
spec 80 283 1594
spec 10899 168 10900
spec 10894 512 10901
refl 10874
law 10903
subst 10891 10873 10879 10902 10904
subst 10878 10880 10861 10890 10905
* 1 519
s 10907
= 3355 10908
s 1628
= 1 10875
addS 283 17
law 10912
refl 10872
law 10914
subst 10911 10872 10910 10913 10915
= 563 193
+ 561 112
= 1 10918
refl 1628
law 10920
subst 10919 1628 127 1594 10921
refl 561
law 10923
subst 10917 127 1628 10922 10924
subst 8393 10910 10872 10916 10925
refl 3123
law 10927
subst 10909 561 10872 10926 10928
subst 10871 10874 10861 10906 10929
subst 10870 3123 10861 10930 10928
refl 10863
law 10932
subst 10869 10861 3123 10931 10933
+ 10843 10854
s 10935
+ 10845 10857
s 10937
= 10938 193
= 1 10865
* 10864 1
* 1445 1
* 795 1
+ 10942 10943
= 10941 10944
+ 1097 5
* 10946 1
* 1097 1
+ 10948 59
= 10947 10949
all 10950
spec 80 1131 1594
spec 10951 513 10952
spec 10945 10834 10953
refl 10862
law 10955
subst 10940 10862 10935 10954 10956
refl 10936
law 10958
subst 10939 10935 10862 10957 10959
addS 10843 10854
law 10961
subst 10860 10936 10863 10960 10962
subst 10860 10863 10839 10934 10963
+ 10845 193
= 10852 10965
= 1 10857
= 10857 1
* 168 10832
* 512 10833
* 10969 10970
* 519 10824
* 1 10972
= 10973 10850
* 283 10823
= 1 10975
= 10975 1
* 168 5
* 283 10978
* 283 17
* 561 10980
= 10981 571
refl 10979
law 10983
subst 10982 10978 512 1594 10984
+ 10546 8845
+ 8869 10986
+ 5 10987
= 1 10981
= 10981 1
+ 5 8869
* 1681 10991
* 8369 8852
= 10993 1
+ 10991 10986
+ 8852 1
+ 17 10238
= 10996 10997
spec 1666 8869 1667
spec 10998 10986 10999
* 51 10991
* 112 10991
+ 11001 11002
* 51 8852
* 127 8852
+ 11004 11005
= 11006 1
+ 10991 11002
+ 8852 11005
= 11009 10996
= 11005 1
+ 8845 10546
+ 1 8870
= 10210 11013
spec 15 8845 1594
spec 11014 10546 11015
* 112 8869
+ 148 11017
* 127 8847
+ 146 11019
= 11020 1
+ 8845 11017
+ 8870 11019
= 11023 10210
= 11019 1
* 5 348
* 17 8840
= 11027 70
refl 11026
law 11029
subst 11028 348 8847 9263 11030
* 8845 17
* 8870 1
* 17 8716
= 11033 11034
spec 10274 112 10275
spec 11035 17 11036
* 148 17
* 146 112
= 11039 9358
refl 11038
law 11041
subst 11040 148 8845 9599 11042
= 1 11039
* 146 1
* 127 70
= 11045 11046
spec 9574 5 9575
spec 11047 17 11048
subst 11044 11038 11017 11049 11042
subst 11025 11038 11032 11043 11050
subst 11025 11032 11026 11037 11051
subst 11025 11026 10546 11031 11052
refl 11022
law 11054
subst 11024 11017 10546 11053 11055
+ 1 11019
= 11020 11057
refl 11018
law 11059
subst 11058 148 8845 9599 11060
subst 11021 11022 11012 11056 11061
* 127 25
+ 146 8716
= 11063 11064
* 364 8
+ 8718 8384
= 11066 11067
all 11068
spec 74 112 1594
spec 11069 5 11070
spec 11065 8869 11071
subst 11011 11018 11012 11062 11072
subst 11011 11012 10986 11016 11073
refl 11008
law 11075
subst 11010 11002 10986 11074 11076
+ 1 11005
= 11006 11078
= 11004 1
* 51 8869
+ 4630 11081
+ 732 9645
= 11083 1
+ 5 11081
+ 17 9645
= 11086 25
spec 56 8869 1594
refl 11085
law 11089
subst 11087 11081 8869 11088 11090
+ 1 9645
= 11083 11092
refl 11082
law 11094
subst 11093 4630 5 4637 11095
subst 11084 11085 10991 11091 11096
spec 9665 8869 9671
subst 11080 11082 10991 11097 11098
refl 11003
law 11100
subst 11079 11001 10991 11099 11101
subst 11007 11008 10995 11077 11102
spec 9761 10991 9762
subst 10994 11003 10995 11103 11104
subst 10994 10995 10988 11000 11105
* 1681 10978
* 8369 10980
= 11108 9759
= 10980 1
* 1638 5
* 1681 17
= 11112 1
+ 4630 69
+ 732 348
= 11115 1
+ 5 69
+ 17 348
= 11118 25
refl 11117
law 11120
subst 11119 69 8869 10447 11121
= 11115 10571
refl 11114
law 11124
subst 11123 4630 5 4637 11125
subst 11116 11117 10991 11122 11126
= 9740 9743
spec 4653 17 4654
spec 11128 5 11129
subst 11113 11114 10991 11127 11130
= 10980 4658
refl 10978
law 11133
subst 11132 168 1638 1722 11134
subst 11110 11111 10991 11131 11135
refl 11107
law 11137
subst 11109 10978 10991 11136 11138
* 1 10980
= 10981 11140
subst 11141 283 1681 9235 10984
subst 10990 11107 10992 11139 11142
subst 10990 10992 10988 11106 11143
subst 10989 10979 10988 11144 10984
+ 5 8845
* 1638 11146
+ 17 8870
* 1681 11148
= 11149 1
+ 8869 10546
+ 11146 11151
+ 8847 10645
+ 11148 11153
= 11154 1
+ 8845 11151
+ 5 11156
+ 8870 11153
+ 17 11158
= 11159 25
= 11158 1
+ 8869 11012
+ 8870 10645
+ 8847 11163
= 11164 10238
refl 11162
law 11166
subst 11165 11012 10986 11016 11167
+ 8870 10238
+ 8847 10210
= 11169 11170
+ 8984 8
+ 8984 1
+ 5 11173
= 11172 11174
all 11175
spec 34 8845 1594
spec 11176 8869 11177
spec 11171 10546 11178
subst 11161 11162 10987 11168 11179
refl 11157
law 11181
subst 11160 11156 10987 11180 11182
+ 11148 1
+ 17 10210
= 11184 11185
spec 1666 8845 1667
spec 11186 11151 11187
subst 11155 11157 10988 11183 11188
* 51 11146
* 17 11146
+ 11190 11191
* 51 11148
* 112 11148
+ 11193 11194
= 11195 1
+ 11146 11191
+ 11148 11194
= 11198 11184
= 11194 1
+ 69 10681
* 112 8870
+ 348 11202
= 11203 1
+ 8869 10681
+ 8847 11202
= 11206 10238
= 11202 1
* 8869 112
spec 10312 112 10313
* 348 127
= 11211 8708
refl 10691
law 11213
subst 11212 69 8869 10447 11214
= 1 11211
spec 10589 112 10590
subst 11216 10691 10681 11217 11214
subst 11208 10691 11209 11215 11218
subst 11208 11209 10546 11210 11219
refl 11205
law 11221
subst 11207 10681 10546 11220 11222
+ 1 11202
= 11203 11224
refl 11201
law 11226
subst 11225 69 8869 10447 11227
subst 11204 11205 11151 11223 11228
* 112 25
+ 348 238
= 11230 11231
spec 9071 5 9072
spec 11232 8845 11233
subst 11200 11201 11151 11229 11234
refl 11197
law 11236
subst 11199 11191 11151 11235 11237
+ 1 11194
= 11195 11239
= 11193 1
+ 4630 10349
* 51 8870
+ 732 11243
= 11244 1
+ 5 10349
+ 17 11243
= 11247 25
spec 56 8845 1594
refl 11246
law 11250
subst 11248 10349 8845 11249 11251
+ 1 11243
= 11244 11253
refl 11242
law 11255
subst 11254 4630 5 4637 11256
subst 11245 11246 11146 11252 11257
spec 9665 8845 9671
subst 11241 11242 11146 11258 11259
refl 11192
law 11261
subst 11240 11190 11146 11260 11262
subst 11196 11197 11152 11238 11263
spec 11128 11146 11129
subst 11150 11192 11152 11264 11265
subst 11150 11152 10988 11189 11266
* 1638 10832
* 1681 10823
= 11269 9740
= 10823 1
* 1681 5
* 8369 17
= 11273 1
+ 4630 148
+ 732 146
= 11276 1
+ 5 148
+ 17 146
= 11279 25
refl 11278
law 11281
subst 11280 148 8845 9599 11282
+ 1 146
= 11276 11284
refl 11275
law 11286
subst 11285 4630 5 4637 11287
subst 11277 11278 11146 11283 11288
spec 9761 5 9762
subst 11274 11275 11146 11289 11290
= 10823 4658
refl 10832
law 11293
subst 11292 283 1681 9235 11294
subst 11271 11272 11146 11291 11295
refl 11268
law 11297
subst 11270 10832 11146 11296 11298
* 1 10823
= 10975 11300
refl 10969
law 11302
subst 11301 168 1638 1722 11303
subst 10977 11268 11147 11299 11304
subst 10977 11147 10988 11267 11305
subst 10977 10988 10979 11145 11306
subst 10977 10979 1130 10985 11307
subst 10976 10969 1130 11308 11303
* 1444 1
= 11310 10850
= 1 10972
= 10972 1
* 512 283
* 11314 1130
* 519 561
* 11316 1444
* 1 1444
= 11317 11318
* 519 1
= 11320 10907
spec 66 512 1594
spec 11321 283 11322
refl 11315
law 11324
subst 11319 11314 1130 11323 11325
= 1 11317
* 11316 1
* 519 571
= 11328 11329
* 690 5
* 11331 1
* 690 59
= 11332 11333
all 11334
spec 86 512 1594
spec 11335 283 11336
spec 11330 1130 11337
subst 11327 11315 10970 11338 11325
subst 11313 11315 10792 11326 11339
refl 10970
law 11341
subst 11312 10970 10792 11340 11342
refl 10793
law 11344
subst 11311 10792 10970 11343 11345
subst 10974 1130 10969 11309 11346
* 10823 1
* 795 11348
* 10975 11320
= 11349 11350
* 3286 59
* 690 1
* 568 11353
= 11352 11354
all 11355
* 7037 59
* 5753 70
= 11357 11358
all 11359
all 11360
spec 354 168 1594
spec 11361 512 11362
spec 11356 10832 11363
spec 11351 10833 11364
subst 10968 10971 10793 11347 11365
refl 10854
law 11367
subst 10967 10854 10793 11366 11368
refl 10848
law 11370
subst 10966 10793 10854 11369 11371
subst 10853 10856 10839 10964 11372
+ 10845 1
= 10846 11374
refl 10844
law 11376
subst 11375 10791 10794 1594 11377
subst 10847 10848 10839 11373 11378
+ 10825 1
* 1445 11380
+ 10845 10942
= 11381 11382
* 1097 8
+ 10814 10948
= 11384 11385
all 11386
spec 74 1131 1594
spec 11387 10834 11388
spec 11383 1 11389
subst 10842 10844 10839 11379 11390
mp 10840 10841 11391
intro 11392
mp 10831 10836 11393
intro 11394
mp 10822 1594 11395
intro 11396
gen 11397
mp 10797 10813 11398
intro 11399
dne 11400
mp 10790 1594 11401
intro 11402
gen 11403
mp 10749 10781 11404
intro 11405
dne 11406
mp 10746 1594 11407
intro 11408
gen 11409
mp 378 1594 11410
intro 11411
dne 11412
intro 11413
intro 11414
intro 11415
intro 11416
gen 11417
gen 11418
gen 11419
gen 11420
mp 401 10736 11421
intro 11422
* 8840 69
= 11424 1
* 112 83
* 112 69
* 127 11427
= 11428 1
* 112 9173
* 146 148
= 1 11431
spec 11047 70 11048
refl 350
law 11434
subst 11432 350 11430 11433 11435
= 11428 8716
= 11427 1
* 17 148
= 1 11439
= 11439 1
= 11439 70
refl 9173
law 11443
subst 11442 70 4658 10298 11444
subst 11441 10679 10542 10700 11445
subst 11440 9173 10542 11446 11444
* 17 64
= 11017 1
* 1 69
= 11026 59
refl 11450
law 11452
subst 11451 69 8869 10447 11453
* 4658 5
spec 10290 5 10291
* 70 5
= 11038 4658
refl 11457
law 11459
subst 11458 70 4658 10298 11460
= 1 11038
spec 10273 5 10303
subst 11462 11457 11448 11463 11460
subst 11449 11457 11455 11461 11464
subst 11449 11455 11450 11456 11465
subst 11449 11450 10542 11454 11466
= 11427 238
refl 83
law 11469
subst 11468 59 64 10266 11470
subst 11438 11448 10542 11467 11471
subst 11438 10542 9173 11447 11472
refl 11426
law 11474
subst 11437 83 9173 11473 11475
subst 11429 11430 350 11436 11476
spec 9573 59 9576
subst 11425 11426 350 11477 11478
gen 11479
gen 11480
gen 11481
gen 11482
mp 355 11423 11483
intro 11484
spec 337 1 1594
mp 229 11486 1594
* 168 1
* 17 10176
s 11489
= 11488 11490
imp 11491 89
all 11492
imp 11493 89
s 59
* 6 11495
= 11496 341
spec 11492 11495 1594
s 64
* 193 11499
* 1 1
* 1 11501
s 11502
= 11500 11503
subst 4618 5 193 1594 4620
* 6 5
s 11506
* 839 11507
= 11508 1
+ 11501 11502
+ 11501 11510
+ 11501 11511
+ 1 11512
+ 1 11513
+ 1 11514
+ 51 11515
+ 51 11516
* 193 193
* 193 11518
s 11519
* 6 6
* 6 11521
s 11522
= 1 11523
= 11523 1
+ 11516 51
+ 339 340
+ 339 11527
+ 339 11528
+ 5 11529
+ 5 11530
+ 5 11531
+ 51 11532
+ 11533 51
= 11534 1
+ 11515 51
+ 51 11536
+ 11532 51
+ 51 11538
= 11539 216
= 11538 1
+ 51 11514
+ 1 11542
spec 5404 11514 5406
+ 11514 51
+ 1 11545
+ 11531 51
+ 5 11547
= 11548 8
= 11547 1
+ 51 11513
+ 1 11551
spec 5404 11513 5406
+ 11513 51
+ 1 11554
+ 11530 51
+ 5 11556
= 11557 8
= 11556 1
+ 51 11512
+ 1 11560
spec 5404 11512 5406
+ 11512 51
+ 1 11563
+ 11529 51
+ 5 11565
= 11566 8
= 11565 1
+ 51 11511
+ 11501 11569
+ 339 216
+ 339 1
+ 51 11572
= 11571 11573
+ 10176 8
+ 10176 1
+ 5 11576
= 11575 11577
all 11578
spec 34 11501 1594
spec 11579 51 11580
spec 11574 11511 11581
+ 11511 51
+ 11501 11583
+ 11528 51
+ 339 11585
= 11586 11572
= 11585 1
+ 51 11510
+ 11501 11589
spec 11574 11510 11581
+ 11510 51
+ 11501 11592
+ 11527 51
+ 339 11594
= 11595 11572
= 11594 1
+ 51 11502
+ 11501 11598
spec 11574 11502 11581
+ 11502 51
+ 11501 11601
+ 340 51
+ 339 11603
= 11604 11572
+ 340 1
+ 1 340
= 11606 11607
spec 15 11502 1594
spec 11608 51 11609
refl 11602
law 11611
subst 11605 11601 11598 11610 11612
+ 11527 1
+ 339 11606
= 11614 11615
+ 10176 5
+ 11617 1
= 11618 11575
all 11619
spec 23 11501 1594
spec 11620 11502 11621
spec 11616 51 11622
subst 11597 11602 11599 11613 11623
subst 11597 11599 11589 11600 11624
refl 11593
law 11626
subst 11596 11592 11589 11625 11627
+ 11528 1
+ 339 11614
= 11629 11630
spec 11620 11510 11621
spec 11631 51 11632
subst 11588 11593 11590 11628 11633
subst 11588 11590 11569 11591 11634
refl 11584
law 11636
subst 11587 11583 11569 11635 11637
+ 11529 1
+ 339 11629
= 11639 11640
spec 11620 11511 11621
spec 11641 51 11642
subst 11568 11584 11570 11638 11643
subst 11568 11570 11560 11582 11644
refl 11564
law 11646
subst 11567 11563 11560 11645 11647
+ 11530 1
+ 5 11639
= 11649 11650
spec 22 11512 5415
spec 11651 51 11652
subst 11559 11564 11561 11648 11653
subst 11559 11561 11551 11562 11654
refl 11555
law 11656
subst 11558 11554 11551 11655 11657
+ 11531 1
+ 5 11649
= 11659 11660
spec 22 11513 5415
spec 11661 51 11662
subst 11550 11555 11552 11658 11663
subst 11550 11552 11542 11553 11664
refl 11546
law 11666
subst 11549 11545 11542 11665 11667
+ 11532 1
+ 5 11659
= 11669 11670
spec 22 11514 5415
spec 11671 51 11672
subst 11541 11546 11543 11668 11673
subst 11541 11543 11516 11544 11674
refl 11537
law 11676
subst 11540 11536 11516 11675 11677
+ 11533 1
+ 51 11669
= 11679 11680
spec 1697 11515 1698
spec 11681 51 11682
subst 11535 11537 11517 11678 11683
s 11516
= 1 11534
+ 11516 0
s 11687
+ 11533 0
s 11689
= 11690 193
add0 11516
law 11692
refl 11688
law 11694
subst 11691 11687 11516 11693 11695
addS 11516 0
law 11697
subst 11535 11688 11685 11696 11698
refl 11526
law 11700
subst 11686 11526 11685 11699 11701
= 11523 193
= 11522 1
+ 1 11501
+ 1 11705
+ 51 11706
* 216 11707
+ 5 339
+ 5 11709
+ 51 11710
* 1693 11711
= 11712 1
+ 1 11511
+ 11707 11714
+ 5 11528
+ 11711 11716
= 11717 1
+ 11706 11714
+ 51 11719
+ 11710 11716
+ 51 11721
= 11722 216
= 11721 1
+ 11705 11714
+ 1 11725
+ 11709 11716
+ 5 11727
= 11728 8
= 11727 1
+ 11501 11714
+ 1 11731
+ 339 11716
+ 5 11733
= 11734 8
+ 339 8
+ 5 11572
= 11736 11737
spec 11579 1 11580
spec 11738 11511 11739
refl 11732
law 11741
subst 11735 11731 11513 11740 11742
+ 11709 1
= 11744 11737
spec 22 11501 5415
spec 11745 11714 11746
subst 11730 11732 11514 11743 11747
refl 11726
law 11749
subst 11729 11725 11514 11748 11750
+ 11710 1
+ 5 11744
= 11752 11753
spec 22 11705 5415
spec 11754 11714 11755
subst 11724 11726 11515 11751 11756
refl 11720
law 11758
subst 11723 11719 11515 11757 11759
+ 11711 1
+ 51 11752
= 11761 11762
spec 1697 11706 1698
spec 11763 11714 11764
subst 11718 11720 11516 11760 11765
* 51 11707
* 1 11707
+ 11767 11768
* 51 11711
* 5 11711
+ 11770 11771
= 11772 1
+ 11707 11768
+ 11711 11771
= 11775 11761
= 11771 1
* 1 11706
+ 52 11778
* 5 11710
+ 8220 11780
= 11781 1
+ 1 11778
+ 5 11780
= 11784 8
= 11780 1
* 1 11705
+ 11501 11787
* 5 11709
+ 339 11789
= 11790 11572
* 5 8
+ 339 59
= 11792 11793
spec 73 1 8274
spec 11794 11501 11795
refl 11788
law 11797
subst 11791 11787 11510 11796 11798
spec 11794 11705 11795
subst 11786 11788 11511 11799 11800
refl 11783
law 11802
subst 11785 11778 11511 11801 11803
+ 1 11780
= 11781 11805
refl 11779
law 11807
subst 11806 52 1 8282 11808
subst 11782 11783 11714 11804 11809
spec 8289 11706 8290
subst 11777 11779 11714 11810 11811
refl 11774
law 11813
subst 11776 11768 11714 11812 11814
+ 1 11771
= 11772 11816
= 11770 1
* 51 11706
+ 10346 11819
* 51 11710
+ 10346 11821
= 11822 1
+ 51 11819
+ 51 11821
= 11825 216
= 11821 1
* 51 11705
+ 55 11828
* 51 11709
+ 4630 11830
= 11831 1
+ 1 11828
+ 5 11830
= 11834 8
= 11830 1
* 51 11501
+ 55 11837
* 51 339
+ 4630 11839
= 11840 1
+ 1 11837
+ 5 11839
= 11843 8
spec 56 11501 1594
refl 11842
law 11846
subst 11844 11837 11501 11845 11847
+ 1 11839
= 11840 11849
refl 11838
law 11851
subst 11850 55 1 8775 11852
subst 11841 11842 11705 11848 11853
spec 9669 1 9670
spec 9668 11501 11855
subst 11836 11838 11705 11854 11856
refl 11833
law 11858
subst 11835 11828 11705 11857 11859
+ 1 11830
= 11831 11861
refl 11829
law 11863
subst 11862 55 1 8775 11864
subst 11832 11833 11706 11860 11865
spec 9668 11705 11855
subst 11827 11829 11706 11866 11867
refl 11824
law 11869
subst 11826 11819 11706 11868 11870
+ 1 11821
= 11822 11872
refl 11820
law 11874
subst 11873 10346 51 10361 11875
subst 11823 11824 11707 11871 11876
spec 10368 11706 10369
subst 11818 11820 11707 11877 11878
refl 11769
law 11880
subst 11817 11767 11707 11879 11881
subst 11773 11774 11715 11815 11882
spec 4653 1 4654
spec 4652 11707 11884
subst 11713 11769 11715 11883 11885
subst 11713 11715 11516 11766 11886
* 216 11518
* 1693 11521
= 11889 4650
= 11521 1
* 216 216
* 1693 1693
= 11893 1
+ 216 11705
spec 1696 11705 10768
* 1 216
+ 10366 11897
* 51 1693
* 5 1693
+ 11899 11900
= 11901 1
+ 216 11897
+ 1693 11900
= 11904 1694
= 11900 1
+ 52 11501
+ 8220 339
+ 1 339
= 11908 11909
refl 11907
law 11911
subst 11910 52 1 8282 11912
spec 8289 1 8290
subst 11906 11907 11705 11913 11914
refl 11903
law 11916
subst 11905 11897 11705 11915 11917
+ 1 11900
= 11901 11919
= 11899 1
+ 10346 4630
= 11922 1
+ 51 55
+ 51 4630
= 11925 216
refl 11924
law 11927
subst 11926 55 1 8775 11928
+ 1 4630
= 11922 11930
refl 10367
law 11932
subst 11931 10346 51 10361 11933
subst 11923 11924 216 11929 11934
spec 10368 1 10369
subst 11921 10367 216 11935 11936
refl 11898
law 11938
subst 11920 10366 216 11937 11939
subst 11902 11903 11895 11918 11940
spec 4652 216 11884
subst 11894 11898 11895 11941 11942
subst 11894 11895 11707 11896 11943
* 216 193
* 1693 6
= 11946 4650
refl 11945
law 11948
subst 11947 193 216 5664 11949
* 1 6
= 11521 11951
refl 11518
law 11953
subst 11952 193 216 5664 11954
subst 11891 11945 11892 11950 11955
subst 11891 11892 11707 11944 11956
refl 11888
law 11958
subst 11890 11518 11707 11957 11959
* 1 11521
= 11522 11961
refl 11519
law 11963
subst 11962 193 216 5664 11964
subst 11704 11888 11708 11960 11965
subst 11704 11708 11516 11887 11966
refl 11520
law 11968
subst 11703 11519 11516 11967 11969
subst 11525 11685 11526 11702 11970
subst 11525 11526 11517 11684 11971
subst 11524 11520 11517 11972 11969
+ 51 216
+ 51 11705
* 11974 11975
+ 51 1693
+ 51 11709
* 11977 11978
= 11979 1
+ 1 11714
+ 51 11981
+ 11975 11982
+ 5 11716
+ 51 11984
+ 11978 11985
= 11986 1
+ 11705 11982
+ 51 11988
+ 11709 11985
+ 51 11990
= 11991 216
= 11990 1
+ 11501 11982
+ 1 11994
+ 339 11985
+ 5 11996
= 11997 8
= 11996 1
+ 11501 11981
+ 51 12000
+ 339 11984
+ 51 12002
= 12003 216
= 12002 1
spec 11738 11714 11739
subst 12005 11732 11514 11743 12006
refl 12001
law 12008
subst 12004 12000 11514 12007 12009
spec 11574 11981 11581
subst 11999 12001 11542 12010 12011
refl 11995
law 12013
subst 11998 11994 11542 12012 12014
spec 11745 11982 11746
subst 11993 11995 11543 12015 12016
subst 11993 11543 11516 11544 12017
refl 11989
law 12019
subst 11992 11988 11516 12018 12020
+ 11978 1
+ 51 11744
= 12022 12023
spec 1697 11705 1698
spec 12024 11982 12025
subst 11987 11989 11517 12021 12026
* 51 11975
* 216 11975
+ 12028 12029
* 51 11978
* 1693 11978
+ 12031 12032
= 12033 1
+ 11975 12029
+ 11978 12032
= 12036 12022
= 12032 1
+ 1 11510
+ 11975 12039
+ 5 11527
+ 11978 12041
= 12042 1
+ 11705 12039
+ 51 12044
+ 11709 12041
+ 51 12046
= 12047 216
= 12046 1
+ 11501 12039
+ 1 12050
+ 339 12041
+ 5 12052
= 12053 8
spec 11738 11510 11739
refl 12051
law 12056
subst 12054 12050 11714 12055 12057
spec 11745 12039 11746
subst 12049 12051 11981 12058 12059
refl 12045
law 12061
subst 12048 12044 11981 12060 12062
spec 12024 12039 12025
subst 12043 12045 11982 12063 12064
* 1 11975
+ 12028 12066
* 5 11978
+ 12031 12068
= 12069 1
+ 11975 12066
+ 11978 12068
= 12072 12022
= 12068 1
+ 52 11787
+ 8220 11789
= 12076 1
+ 1 11787
+ 5 11789
= 12079 8
refl 12078
law 12081
subst 12080 11787 11510 11796 12082
+ 1 11789
= 12076 12084
refl 12075
law 12086
subst 12085 52 1 8282 12087
subst 12077 12078 12039 12083 12088
spec 8289 11705 8290
subst 12074 12075 12039 12089 12090
refl 12071
law 12092
subst 12073 12066 12039 12091 12093
+ 1 12068
= 12069 12095
= 12031 1
+ 10346 11828
+ 10346 11830
= 12099 1
+ 51 11828
+ 51 11830
= 12102 216
refl 12101
law 12104
subst 12103 11828 11705 11857 12105
= 12099 11861
refl 12098
law 12108
subst 12107 10346 51 10361 12109
subst 12100 12101 11975 12106 12110
spec 10368 11705 10369
subst 12097 12098 11975 12111 12112
refl 12067
law 12114
subst 12096 12028 11975 12113 12115
subst 12070 12071 12040 12094 12116
spec 4652 11975 11884
subst 12038 12067 12040 12117 12118
subst 12038 12040 11982 12065 12119
refl 12035
law 12121
subst 12037 12029 11982 12120 12122
+ 1 12032
= 12033 12124
refl 12030
law 12126
subst 12125 12028 11975 12113 12127
subst 12034 12035 11983 12123 12128
* 11977 1
+ 55 4650
= 12130 12131
spec 4653 216 4654
spec 12132 11975 12133
subst 11980 12030 11983 12129 12134
subst 11980 11983 11517 12027 12135
* 193 1
s 12137
* 11974 12138
* 11977 11507
= 12140 12130
= 11507 1
+ 11705 51
+ 11709 51
= 12144 1
+ 51 11501
+ 1 12146
spec 5404 11501 5406
+ 11501 51
+ 1 12149
+ 339 51
+ 5 12151
= 12152 8
= 11572 11909
spec 15 11501 1594
spec 12154 51 12155
refl 12150
law 12157
subst 12153 12149 12146 12156 12158
spec 11745 51 11746
subst 12145 12150 12147 12159 12160
subst 12145 12147 11975 12148 12161
s 11705
= 1 12144
+ 11705 0
s 12165
+ 11709 0
s 12167
= 12168 193
add0 11705
law 12170
refl 12166
law 12172
subst 12169 12165 11705 12171 12173
addS 11705 0
law 12175
subst 12145 12166 12163 12174 12176
refl 12143
law 12178
subst 12164 12143 12163 12177 12179
= 11507 193
= 11506 1
* 216 1
* 1693 5
= 12184 1
+ 55 11501
+ 4630 339
= 12187 11909
refl 12186
law 12189
subst 12188 55 1 8775 12190
spec 4652 1 11884
subst 12185 12186 11705 12191 12192
= 11506 64
refl 12137
law 12195
subst 12194 193 216 5664 12196
subst 12182 12183 11705 12193 12197
refl 12138
law 12199
subst 12181 12137 11705 12198 12200
subst 12142 12163 12143 12180 12201
subst 12142 12143 11975 12162 12202
refl 12139
law 12204
subst 12141 12138 11975 12203 12205
* 1 11507
= 11508 12207
s 193
= 839 1
+ 216 51
+ 1693 51
= 12212 1
+ 51 1672
+ 51 1746
= 12215 216
refl 12214
law 12217
subst 12216 1672 216 5647 12218
spec 1696 51 10768
subst 12213 12214 11974 12219 12220
s 216
= 1 12212
+ 216 0
s 12224
+ 1693 0
s 12226
= 12227 193
add0 216
law 12229
refl 12225
law 12231
subst 12228 12224 216 12230 12232
addS 216 0
law 12234
subst 12213 12225 12222 12233 12235
refl 12211
law 12237
subst 12223 12211 12222 12236 12238
= 839 193
refl 12209
law 12241
subst 12240 193 216 5664 12242
subst 12210 12222 12211 12239 12243
subst 12210 12211 11974 12221 12244
* 12209 12138
refl 12246
law 12247
subst 12208 12209 11974 12245 12248
subst 11509 12139 11976 12206 12249
subst 11509 11976 11517 12136 12250
subst 11509 11517 11520 11973 12251
subst 11504 193 5 11505 12252
mp 11497 11498 12253
intro 12254
mp 11494 1594 12255
intro 12256
gen 12257
mp 196 11487 12258
intro 12259
dne 12260
intro 12261
gen 12262
mp 347 11485 12263
intro 12264
spec 198 1 1594
imp 229 3084
spec 189 0 1594
spec 12267 1 12268
mp 229 12269 1594
subst 1925 1 0 1594 2025
mp 3083 12270 12271
intro 12272
mp 192 12266 12273
intro 12274
gen 12275
mp 338 12265 12276
intro 12277
imp 316 89
all 12279
= 6850 17
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
imp 616 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
* 193 5
spec 300 12291 1594
spec 12290 17 12292
imp 624 89
all 12294
imp 12295 89
spec 12294 1 1594
imp 6857 624
* 381 1
+ 12299 5
= 12300 512
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 5915 12305
imp 12306 89
imp 12307 6288
all 12308
= 309 519
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 307 12314
imp 12315 89
= 519 318
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 307 12321
imp 12322 89
imp 12316 12323
all 12324
all 12325
spec 329 112 1594
spec 12326 17 12327
spec 12309 5 12328
spec 12298 1 12329
mp 316 12330 1594
mp 325 12297 12331
intro 12332
mp 12296 1594 12333
intro 12334
gen 12335
mp 12280 12293 12336
intro 12337
dne 12338
gen 12339
gen 12340
gen 12341
mp 336 12278 12342
intro 12343
mp 315 1594 6980
intro 12345
dne 12346
mp 307 1594 12347
mp 313 1594 1594
intro 12349
intro 12350
mp 315 1594 12351
intro 12352
dne 12353
spec 464 1 1594
= 1 6993
subst 12356 309 127 1594 7001
subst 1921 309 318 7002 12357
mp 319 12355 12358
intro 12359
mp 466 1594 12360
intro 12361
gen 12362
mp 312 12354 12363
intro 12364
dne 12365
mp 322 12348 12366
intro 12367
intro 12368
gen 12369
gen 12370
gen 12371
gen 12372
mp 330 12344 12373
intro 12374
= 289 168
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 287 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 299 12385
all 12386
= 7 168
imp 12388 89
all 12389
imp 12390 89
+ 11488 5
= 12392 0
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
imp 12391 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
ind 299
+ 58 0
= 12404 0
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 220 12409
imp 12410 89
spec 12400 0 1594
mp 220 1594 10751
* 193 0
+ 12414 0
= 12415 0
spec 12406 0 1594
* 6 0
+ 12418 0
= 12419 1
mul0 193
law 12421
add0 12414
law 12423
subst 12420 12414 0 12422 12424
mp 12416 12417 12425
intro 12426
mp 12408 12413 12427
intro 12428
mp 12411 12412 12429
intro 12430
mp 12402 12403 12431
+ 571 5
= 12433 283
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
imp 9858 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
mp 293 1594 1594
intro 12444
intro 12445
mp 295 1594 12446
intro 12447
dne 12448
+ 7041 5
= 12450 561
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 9944 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
= 6 283
imp 12461 89
= 881 561
imp 12463 89
all 12464
imp 12465 89
+ 571 168
= 12467 283
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 12466 12472
imp 12473 89
spec 12458 6 1594
imp 1745 89
= 3189 5
imp 12477 89
all 12478
imp 12479 89
imp 12476 12480
imp 1568 12481
spec 210 6 1594
spec 12482 283 12483
mp 6256 12484 1594
mp 12462 12485 1594
mp 12466 1594 12486
+ 288 6
= 12488 168
spec 12469 1 1594
+ 568 168
= 12491 1
s 289
s 7024
= 12494 193
refl 12493
law 12496
subst 12495 289 17 1594 12497
addS 288 5
law 12499
subst 12492 12493 168 12498 12500
mp 12489 12490 12501
intro 12502
mp 12471 12487 12503
intro 12504
mp 12474 12475 12505
intro 12506
mp 12460 1594 12507
intro 12508
+ 571 0
= 12510 283
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 7781 12515
imp 12516 89
spec 12458 0 1594
spec 220 112 1594
mp 7781 1594 12519
* 283 193
+ 12521 0
= 12522 168
spec 12512 193 1594
+ 7468 0
= 12525 1
+ 288 283
= 7312 1
+ 64 1
+ 64 168
= 12529 12530
= 1 561
= 1 168
refl 6
law 12534
subst 12533 6 283 1594 12535
refl 283
law 12537
subst 12532 283 6 12536 12538
+ 58 6
refl 12540
law 12541
subst 12531 6 283 12539 12542
subst 12528 12488 168 12501 12543
mulS 283 1
law 12545
add0 12521
law 12547
subst 12526 12521 12527 12546 12548
subst 12526 12527 168 12544 12549
mp 12523 12524 12550
intro 12551
mp 12514 12520 12552
intro 12553
mp 12517 12518 12554
intro 12555
mp 12460 1594 12556
intro 12557
mp 12462 12509 12558
intro 12559
dne 12560
mp 12460 1594 12561
intro 12562
gen 12563
mp 292 12449 12564
intro 12565
dne 12566
intro 12567
mp 295 1594 7201
intro 12569
dne 12570
mp 287 12568 12571
mp 12443 1594 12572
intro 12573
gen 12574
mp 298 1594 12575
intro 12576
dne 12577
intro 12578
gen 12579
mp 12387 12432 12580
gen 12581
mp 301 12375 12582
intro 12583
= 8 283
imp 12585 89
all 12586
imp 12587 89
imp 12588 268
imp 229 12589
all 12590
imp 12591 272
imp 12592 89
imp 12593 89
imp 229 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 280 12599
all 12600
imp 3880 268
imp 229 12602
all 12603
imp 12604 200
imp 12605 89
imp 12606 89
imp 229 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
ind 280
= 59 168
imp 12614 89
all 12615
imp 12616 89
imp 3880 12617
imp 229 12618
all 12619
imp 102 89
imp 12620 12621
imp 12622 89
imp 12623 89
imp 220 12624
imp 12625 89
spec 12610 193 1594
spec 3811 1 3812
spec 3810 0 12628
mp 229 12629 1594
mp 3880 12630 1594
mp 3801 3802 12631
intro 12632
dne 12633
intro 12634
intro 12635
gen 12636
mp 12620 1594 12637
mp 102 12638 6832
intro 12639
mp 12623 12413 12640
intro 12641
mp 12626 12627 12642
intro 12643
mp 12612 12613 12644
= 8 561
imp 12646 89
all 12647
imp 12648 89
imp 12649 268
imp 229 12650
all 12651
imp 635 89
imp 12652 12653
imp 12654 89
imp 12655 89
imp 229 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
* 5 168
= 216 12662
imp 12663 89
all 12664
imp 12665 89
* 17 283
= 59 12667
imp 12668 89
all 12669
imp 12670 89
imp 12588 12671
imp 229 12672
all 12673
= 113 12662
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
imp 12674 12679
imp 12680 89
imp 12681 89
imp 12666 12682
imp 12683 89
spec 12659 11951 1594
= 216 168
imp 12686 89
all 12687
imp 12688 89
spec 236 1 1594
spec 235 6 12690
mp 229 12691 1594
spec 220 5 1594
mp 12689 12692 12693
mp 12666 1594 12694
imp 12533 89
= 70 112
imp 12697 89
all 12698
imp 12699 89
= 70 148
imp 12701 89
all 12702
imp 12703 89
imp 12700 12704
spec 249 1 1594
spec 248 5 12706
spec 12705 168 12707
imp 363 416
imp 229 12709
spec 12710 1 1594
mp 229 12711 1594
spec 251 17 10062
spec 209 168 7574
mp 12588 12714 1594
mp 12696 12715 1594
mp 287 12713 12716
mp 264 12712 12717
mp 268 12708 12718
mp 12671 1594 12719
intro 12720
= 64 12662
spec 12669 5 1594
= 4658 12667
subst 1925 1 168 1594 2025
* 1 283
= 288 12726
spec 66 168 1594
spec 12727 5 12728
subst 12724 168 1 12725 12729
mp 12722 12723 12730
intro 12731
mp 12671 1594 12732
intro 12733
mp 12696 12721 12734
intro 12735
dne 12736
intro 12737
intro 12738
gen 12739
mp 12674 1594 12740
= 8 12662
imp 12742 89
all 12743
imp 12744 89
spec 6061 1 6062
spec 7735 11951 12746
mp 121 12747 1594
spec 259 1 1594
spec 258 6 12749
mp 12689 12750 12693
mp 12745 12748 12751
mp 12678 12741 12752
intro 12753
mp 12681 12695 12754
intro 12755
mp 12684 12685 12756
intro 12757
intro 12758
mp 121 1594 1594
intro 12760
intro 12761
mp 273 1594 12762
intro 12763
dne 12764
mp 121 12759 12765
intro 12766
mp 271 1594 1594
intro 12768
intro 12769
mp 273 1594 12770
intro 12771
dne 12772
mp 271 12767 12773
intro 12774
mp 274 1594 1594
intro 12776
intro 12777
mp 276 1594 12778
intro 12779
dne 12780
mp 274 12775 12781
intro 12782
mp 276 1594 6217
intro 12784
dne 12785
mp 229 12783 12786
intro 12787
mp 277 12788 1594
mp 12661 1594 12789
intro 12790
gen 12791
mp 279 1594 12792
intro 12793
dne 12794
intro 12795
gen 12796
mp 12601 12645 12797
gen 12798
mp 282 12584 12799
intro 12800
+ 8223 1
= 12802 69
imp 12803 89
all 12804
imp 12805 89
= 25 8223
imp 12807 89
all 12808
imp 12809 89
= 113 9057
imp 12811 89
all 12812
imp 12813 89
+ 9057 1
= 12815 5
imp 12816 89
all 12817
imp 12818 89
imp 12819 121
imp 12814 12820
spec 7736 8220 7737
spec 12821 59 12822
= 5 8220
spec 7581 8220 7582
= 1 8223
refl 8220
law 12827
subst 12826 8220 5 8246 12828
mp 12824 12825 12829
mp 12810 12823 12830
= 12815 148
imp 12832 89
all 12833
imp 12834 89
imp 229 12835
imp 4112 12836
= 147 9068
imp 12838 89
all 12839
imp 12840 89
imp 108 12841
imp 1848 12842
all 12843
= 1787 112
imp 12845 89
all 12846
imp 12847 89
* 364 17
+ 12849 1
= 12850 148
imp 12851 89
all 12852
imp 12853 89
imp 108 12854
imp 12848 12855
all 12856
all 12857
spec 157 5 1594
spec 12858 5 12859
spec 12844 51 12860
spec 12837 1 12861
mp 6248 12862 6250
mp 229 12863 1594
mp 12806 12831 12864
intro 12865
gen 12866
gen 12867
mp 260 12801 12868
intro 12869
+ 1650 1
= 12871 1746
imp 12872 89
all 12873
imp 12874 89
= 8936 18
imp 12876 89
all 12877
imp 12878 89
imp 12879 7733
all 12880
spec 166 5 1594
spec 12881 1 12882
spec 164 51 12883
= 169 1746
imp 12885 89
all 12886
imp 12887 89
= 12871 168
imp 12889 89
all 12890
imp 12891 89
+ 1652 1
= 12893 283
imp 12894 89
all 12895
imp 12896 89
= 12893 5
imp 12898 89
all 12899
imp 12900 89
imp 1568 12901
imp 12897 12902
+ 8394 1
= 12904 17
imp 12905 89
all 12906
imp 12907 89
= 12904 5
imp 12909 89
all 12910
imp 12911 89
imp 108 12912
imp 12908 12913
all 12914
spec 125 1746 1594
spec 12915 6 12916
spec 12903 1672 12917
= 1746 6
imp 1751 12901
spec 110 1746 1594
spec 12920 6 12921
subst 12533 6 1693 1766 12535
subst 1751 1693 6 12923 1749
mp 12919 12922 12924
mp 12892 12918 12925
= 7 1746
imp 12927 89
all 12928
imp 12929 89
= 665 168
imp 12931 89
all 12932
imp 12933 89
imp 186 1568
imp 12934 12935
spec 3173 193 3174
spec 12936 1672 12937
mp 173 12938 1594
= 193 1672
imp 5645 186
spec 110 193 1594
spec 12941 1672 12942
subst 5648 1672 216 5647 5662
subst 5645 216 1672 12944 5664
mp 12940 12943 12945
mp 12930 12939 12946
mp 12888 12926 12947
mp 12875 12884 12948
intro 12949
gen 12950
gen 12951
mp 253 12870 12952
intro 12953
= 8716 348
imp 12955 89
all 12956
imp 12957 89
* 112 64
= 12959 69
spec 12956 64 1594
* 127 8869
= 12962 1
* 238 5
* 9068 17
= 12965 4658
refl 12964
law 12967
subst 12966 238 17 1594 12968
= 1 12965
spec 9574 1 9575
spec 9103 5 12971
subst 12970 12964 12959 12972 12968
subst 12963 12964 69 12969 12973
mp 12960 12961 12974
intro 12975
mp 12958 1594 12976
intro 12977
gen 12978
mp 241 1594 12979
intro 12980
dne 12981
intro 12982
gen 12983
gen 12984
gen 12985
mp 250 12954 12986
intro 12987
+ 10346 1
= 12989 69
imp 12990 89
all 12991
imp 12992 89
= 216 10346
imp 12994 89
all 12995
imp 12996 89
= 12989 5
imp 12998 89
all 12999
imp 13000 89
imp 13001 229
imp 12997 13002
spec 3811 10346 3812
spec 13003 59 13004
= 51 10346
= 51 1
imp 13007 229
spec 110 51 1594
spec 13008 10346 13009
= 1 10346
refl 10346
law 13012
subst 13011 10346 51 10361 13013
mp 13006 13010 13014
mp 12997 13005 13015
= 12989 148
imp 13017 89
all 13018
imp 13019 89
imp 229 13020
imp 493 13021
= 7792 9068
imp 13023 89
all 13024
imp 13025 89
imp 108 13026
imp 359 13027
all 13028
spec 7807 5 7808
spec 13029 51 13030
spec 13022 1 13031
mp 225 13032 1594
mp 229 13033 1594
mp 12993 13016 13034
intro 13035
intro 13036
gen 13037
gen 13038
mp 237 12988 13039
intro 13040
imp 97 220
spec 175 0 1594
spec 13042 1 13043
mp 97 13044 3089
gen 13045
mp 221 13041 13046
intro 13047
spec 6628 1 6629
mp 108 13049 1594
mp 187 13050 1594
mp 186 3176 13051
mp 204 13052 1594
mp 3159 3160 13053
intro 13054
dne 13055
intro 13056
intro 13057
gen 13058
gen 13059
mp 215 13048 13060
intro 13061
mp 192 12266 1594
= 562 112
imp 13064 89
all 13065
imp 13066 89
spec 13065 1 1594
+ 561 5
= 13069 1
= 1 133
refl 135
law 13072
subst 13071 135 17 1594 13073
subst 2783 17 135 13074 2892
= 13069 128
+ 51 1655
+ 112 193
+ 127 6
= 1 13079
= 13079 1
+ 112 216
+ 127 1693
= 13083 1
+ 51 2365
= 13085 216
spec 8609 1 8610
refl 1691
law 13088
subst 13086 113 1655 13087 13089
+ 127 216
+ 51 128
= 13091 13092
spec 8621 51 8622
spec 13093 1 13094
subst 13084 1691 13077 13090 13095
= 13079 128
refl 13078
law 13098
subst 13097 193 216 5664 13099
subst 13081 13082 13077 13096 13100
subst 13080 13078 13077 13101 13099
+ 8369 5
= 13103 1
+ 8369 1
= 13105 13092
spec 1697 112 1698
spec 13106 1 13107
subst 13104 1691 13077 13090 13108
= 13069 13
refl 665
law 13111
subst 13110 283 1681 9235 13112
subst 13070 1690 13077 13109 13113
subst 13070 13077 13078 13102 13114
subst 13076 193 5 11505 13115
subst 13070 135 17 13075 13116
mp 3161 13068 13117
intro 13118
mp 13067 1594 13119
intro 13120
gen 13121
mp 196 13063 13122
intro 13123
dne 13124
mp 3164 1594 13125
intro 13126
= 112 113
= 1 1708
refl 1706
law 13130
subst 13129 1706 17 1712 13131
subst 13128 0 1 12271 13132
subst 3596 25 5 1594 13133
mp 37 1594 13134
intro 13135
dne 13136
mp 3164 1594 13137
intro 13138
mp 192 13127 13139
intro 13140
dne 13141
mp 3164 1594 13142
intro 13143
gen 13144
mp 107 1594 13145
intro 13146
dne 13147
intro 13148
intro 13149
gen 13150
gen 13151
mp 211 13062 13152
intro 13153
imp 4700 89
all 13155
imp 13156 89
imp 1569 13157
all 13158
imp 206 13159
all 13160
imp 97 89
imp 13162 3880
all 13163
ind 206
mp 97 1594 3089
intro 13166
dne 13167
intro 13168
gen 13169
mp 13164 13165 13170
= 25 283
imp 13172 89
all 13173
imp 13174 89
spec 175 1 1594
spec 174 17 13176
imp 12653 363
spec 13178 1 1594
= 562 6
imp 13180 89
all 13181
imp 13182 89
imp 635 13183
spec 175 17 1594
spec 13184 1 13185
mp 121 13186 1594
subst 1620 193 5 11505 13187
mp 3164 1594 13188
intro 13189
mp 272 13179 13190
mp 264 13177 13191
subst 12649 193 5 11505 13192
mp 13175 1594 13193
intro 13194
gen 13195
mp 196 13063 13196
intro 13197
dne 13198
mp 13157 1594 13199
intro 13200
spec 97 6 1594
subst 12588 0 1 12271 13202
mp 13157 1594 13203
intro 13204
mp 192 13201 13205
intro 13206
dne 13207
intro 13208
gen 13209
intro 13210
gen 13211
mp 13161 13171 13212
mp 207 13154 13213
intro 13214
= 193 0
imp 13216 89
= 6 193
imp 13218 89
all 13219
imp 13220 89
imp 13217 13221
imp 198 13222
all 13223
= 0 0
imp 13225 89
= 0 193
imp 13227 89
all 13228
imp 13229 89
imp 13226 13230
ind 198
mp 13225 1594 3092
intro 13233
dne 13234
intro 13235
mp 13231 13232 13236
= 193 193
spec 13219 1 1594
refl 193
law 13240
mp 13238 13239 13241
intro 13242
intro 13243
intro 13244
gen 13245
mp 13224 13237 13246
mp 199 13215 13247
intro 13248
mp 186 3176 1594
spec 110 1 1594
spec 109 5 13251
subst 4618 5 1 1594 4620
mp 1925 13252 13253
mp 204 13250 13254
mp 3159 3160 13255
intro 13256
intro 13257
gen 13258
gen 13259
mp 190 13249 13260
intro 13261
nz 1
law 13263
= 5665 1752
+ 1 6
= 13266 5650
= 6 0
imp 13267 13268
+ 1 168
= 13270 13
= 168 5
imp 13271 13272
all 13273
spec 46 193 1594
spec 13274 0 13275
spec 13269 5 13276
= 1 1706
refl 1752
law 13279
subst 13278 1752 5 1756 13280
subst 5376 5 1752 13281 1594
subst 5639 5397 7 10766 5669
subst 5639 7 1752 13282 13283
mp 13265 13277 13284
mp 13216 13264 13285
mp 89 1594 13286
intro 13287
gen 13288
mp 179 1594 13289
intro 13290
dne 13291
intro 13292
gen 13293
mp 182 13262 13294
intro 13295
spec 12932 1 1594
+ 283 5
= 13298 193
= 1 135
refl 25
law 13301
subst 13300 25 5 1594 13302
subst 4618 5 25 13303 4620
= 13298 1
+ 51 42
s 25
= 1 1502
= 1502 1
+ 42 51
+ 5 112
+ 13311 51
= 13312 1
+ 1 1638
spec 5404 17 5406
+ 1 1650
+ 5 1652
= 13317 8
refl 13316
law 13319
subst 13318 1650 1638 1658 13320
+ 13311 1
= 13322 1644
spec 22 17 5415
spec 13323 51 13324
subst 13313 13316 13314 13321 13325
subst 13313 13314 13306 13315 13326
s 42
= 1 13312
+ 42 0
s 13330
+ 13311 0
s 13332
= 13333 193
add0 42
law 13335
refl 13331
law 13337
subst 13334 13330 42 13336 13338
addS 42 0
law 13340
subst 13313 13331 13328 13339 13341
refl 13310
law 13343
subst 13329 13310 13328 13342 13344
= 1502 193
spec 1656 1 1657
refl 13307
law 13348
subst 13346 25 42 13347 13349
subst 13309 13328 13310 13345 13350
subst 13309 13310 13306 13327 13351
subst 13308 13307 13306 13352 13349
+ 1681 5
= 13354 1
+ 51 135
= 13356 216
refl 1641
law 13358
subst 13357 25 42 13347 13359
spec 1692 1 1699
subst 13355 1641 13306 13360 13361
= 13298 13
refl 169
law 13364
subst 13363 168 1638 1722 13365
subst 13305 1740 13306 13362 13366
subst 13305 13306 13307 13353 13367
subst 13299 25 5 13304 13368
mp 170 13297 13369
intro 13370
mp 12934 1594 13371
intro 13372
gen 13373
mp 107 1594 13374
intro 13375
dne 13376
intro 13377
gen 13378
gen 13379
mp 176 13296 13380
intro 13381
spec 130 1 1594
+ 113 5
= 13384 18
= 8936 113
= 2365 112
imp 13386 13387
= 5723 8
= 5722 5
imp 13389 13390
all 13391
spec 40 113 1594
spec 13392 17 13393
spec 13388 5 13394
+ 2365 17
= 13396 1
+ 1 13311
+ 133 5
= 1 13399
= 13399 1
+ 17 127
+ 13402 5
= 13403 1
+ 5 1655
spec 32 112 2757
+ 17 2365
= 13407 25
refl 1644
law 13409
subst 13408 113 1655 13087 13410
+ 13402 1
+ 17 128
= 13412 13413
spec 1666 112 1667
spec 13414 1 13415
subst 13404 1644 13405 13411 13416
subst 13404 13405 13398 13406 13417
= 13399 13
spec 8609 5 8610
refl 159
law 13421
subst 13419 135 13311 13420 13422
subst 13401 13322 13398 13418 13423
subst 13400 159 13398 13424 13422
+ 1655 5
+ 5 127
+ 13427 17
= 13428 1
+ 1 135
+ 5 133
= 13431 8
refl 13430
law 13433
subst 13432 135 13311 13420 13434
+ 13427 1
= 13436 8630
spec 22 112 5415
spec 13437 5 13438
subst 13429 13430 13398 13435 13439
= 13396 42
refl 13384
law 13442
subst 13441 113 1655 13087 13443
subst 13397 13426 13398 13440 13444
subst 13397 13398 159 13425 13445
subst 13397 159 18 1594 13446
mp 13385 13395 13447
mp 114 13383 13448
intro 13449
mp 132 1594 13450
intro 13451
gen 13452
mp 162 1594 13453
intro 13454
dne 13455
intro 13456
gen 13457
gen 13458
gen 13459
mp 167 13382 13460
intro 13461
* 364 112
+ 13463 1
= 13464 146
imp 13465 89
all 13466
imp 13467 89
* 512 127
+ 13469 1
= 13470 13463
imp 13471 89
all 13472
imp 13473 89
+ 8845 8716
+ 13463 13475
= 13476 146
spec 13472 13475 1594
+ 8870 64
+ 13469 13479
= 13480 9358
= 1 8015
refl 475
law 13483
subst 13482 475 127 1594 13484
subst 4904 127 475 13485 5291
* 8015 5
+ 8870 13487
+ 13469 13488
* 8015 1
= 13489 13490
= 1 2365
refl 113
law 13493
subst 13492 113 17 1594 13494
subst 2783 17 113 13495 2892
= 13489 1
+ 8845 8984
+ 8056 13498
+ 64 13499
* 475 113
* 8015 2365
= 1 13502
= 13502 1
+ 5 364
* 13505 1655
+ 17 512
* 13507 13427
= 13508 1
+ 64 8845
+ 8056 8984
+ 13510 13511
+ 8869 8870
* 127 512
+ 8075 13514
+ 13513 13515
= 13516 1
+ 8845 13511
+ 64 13518
+ 8870 13515
+ 8869 13520
= 13521 8888
+ 8870 8102
+ 8075 10210
= 13523 13524
spec 11176 8056 11177
spec 13525 8984 13526
refl 13519
law 13528
subst 13522 13518 13499 13527 13529
+ 13513 1
+ 8869 10210
= 13531 13532
spec 9004 8845 9005
spec 13533 13511 13534
subst 13517 13519 13500 13530 13535
* 5 1655
* 364 1655
+ 13537 13538
* 17 13427
* 512 13427
+ 13540 13541
= 13542 1
+ 13510 13538
+ 13513 13541
= 13545 13531
= 13541 1
+ 8384 13463
+ 8689 13469
= 13549 1
+ 8056 13463
+ 8075 13469
= 13552 8102
spec 8696 112 8697
refl 13551
law 13555
subst 13553 13463 8984 13554 13556
+ 1 13469
= 13549 13558
refl 13548
law 13560
subst 13559 8384 8056 8698 13561
subst 13550 13551 13511 13557 13562
* 512 8
+ 8689 8695
= 13564 13565
* 519 8
* 519 5
+ 13568 11320
= 13567 13569
all 13570
spec 74 364 1594
spec 13571 1 13572
spec 13566 112 13573
subst 13547 13548 13511 13563 13574
refl 13544
law 13576
subst 13546 13538 13511 13575 13577
+ 1 13541
= 13542 13579
= 13540 1
+ 59 8845
+ 69 8870
= 13583 11013
refl 13582
law 13585
subst 13584 59 64 10266 13586
spec 8237 1 8238
spec 72 112 13588
subst 13581 13582 13510 13587 13589
refl 13539
law 13591
subst 13580 13537 13510 13590 13592
subst 13543 13544 13512 13578 13593
* 13507 1
+ 70 8695
= 13595 13596
* 135 1
+ 238 59
= 13598 13599
all 13600
spec 80 5 1594
spec 13601 364 13602
spec 13597 1655 13603
subst 13509 13539 13512 13594 13604
subst 13509 13512 13500 13536 13605
* 13505 113
* 13507 2365
= 13608 13595
refl 13607
law 13610
subst 13609 113 1655 13087 13611
* 1 2365
= 13502 13613
spec 8331 5 8332
refl 13501
law 13616
subst 13614 475 13505 13615 13617
subst 13504 13607 13506 13612 13618
subst 13504 13506 13500 13606 13619
subst 13503 13501 13500 13620 13617
+ 8056 8845
+ 64 13622
+ 8984 13623
+ 8075 8870
+ 8869 13625
+ 13514 13626
= 13627 1
+ 8984 13622
+ 64 13629
+ 13514 13625
+ 8869 13631
= 13632 8888
= 13631 1
+ 8984 8845
+ 8056 13635
+ 13514 8870
+ 8075 13637
= 13638 8102
+ 13514 1
+ 1 13514
= 13640 13641
spec 15 8984 1594
spec 13642 8845 13643
refl 13636
law 13645
subst 13639 13635 13498 13644 13646
+ 13514 8102
+ 8075 13640
= 13648 13649
* 364 519
+ 13651 8
+ 13651 1
+ 5 13653
= 13652 13654
all 13655
spec 34 8984 1594
spec 13656 8056 13657
spec 13650 8845 13658
subst 13634 13636 13499 13647 13659
refl 13630
law 13661
subst 13633 13629 13499 13660 13662
+ 13514 8888
+ 8869 13640
= 13664 13665
spec 13656 64 13657
spec 13666 13622 13667
subst 13628 13630 13500 13663 13668
* 475 1
+ 8845 13670
+ 8984 13671
+ 13514 13488
= 13673 13640
= 13488 1
+ 64 8056
+ 8845 13676
+ 8869 8075
+ 8870 13678
= 13679 1
+ 8845 8056
+ 64 13681
+ 8870 8075
+ 8869 13683
= 13684 8888
spec 11014 8056 11015
refl 13682
law 13687
subst 13685 13681 13622 13686 13688
+ 8870 8888
= 13690 13532
spec 11176 64 11177
spec 13691 8056 13692
subst 13680 13682 13623 13689 13693
= 13488 10210
= 13487 1
* 13505 1
* 13507 5
= 13698 1
+ 59 8384
+ 69 8689
= 13701 1
+ 64 8384
+ 8869 8689
= 13704 8888
refl 13703
law 13706
subst 13705 8384 8056 8698 13707
= 13701 8702
refl 13700
law 13710
subst 13709 59 64 10266 13711
subst 13702 13703 13676 13708 13712
spec 13597 1 13603
subst 13699 13700 13676 13713 13714
= 13487 64
refl 13670
law 13717
subst 13716 475 13505 13615 13718
subst 13696 13697 13676 13715 13719
refl 13671
law 13721
subst 13695 13670 13676 13720 13722
subst 13675 13677 13623 13694 13723
refl 13672
law 13725
subst 13674 13671 13623 13724 13726
+ 1 13488
= 13489 13728
+ 13463 13671
refl 13730
law 13731
subst 13729 13463 8984 13554 13732
subst 13497 13672 13624 13727 13733
subst 13497 13624 13500 13669 13734
subst 13497 13500 13501 13621 13735
subst 13491 113 17 13496 13736
subst 13481 475 127 13486 13737
mp 13477 13478 13738
intro 13739
mp 13474 1594 13740
intro 13741
gen 13742
mp 116 1594 13743
intro 13744
dne 13745
mp 13468 1594 13746
intro 13747
gen 13748
mp 131 1594 13749
intro 13750
dne 13751
intro 13752
intro 13753
gen 13754
gen 13755
gen 13756
gen 13757
mp 158 13462 13758
intro 13759
+ 364 112
+ 13761 1
= 13762 133
imp 13763 89
all 13764
imp 13765 89
+ 512 127
+ 13767 1
= 13768 13761
imp 13769 89
all 13770
imp 13771 89
+ 13761 8
= 13773 133
spec 13770 8 1594
+ 13767 18
= 13776 1655
+ 8015 1
= 13776 13778
= 13776 1
+ 112 364
+ 5 13781
+ 1 13782
+ 475 113
+ 8015 2365
= 1 13785
= 13785 1
+ 13505 1655
+ 13507 13427
= 13789 1
+ 1 13781
+ 5 13791
spec 32 13781 2757
+ 364 1655
+ 5 13794
+ 512 13427
+ 17 13796
= 13797 25
= 13796 1
+ 1 13761
+ 5 13767
= 13801 8
spec 8331 112 8332
refl 13800
law 13804
subst 13802 13761 13781 13803 13805
+ 512 8
+ 5 2845
= 13807 13808
+ 519 8
+ 5 2854
= 13810 13811
all 13812
spec 34 364 1594
spec 13813 1 13814
spec 13809 112 13815
subst 13799 13800 13791 13806 13816
refl 13795
law 13818
subst 13798 13794 13791 13817 13819
+ 13507 1
+ 17 2845
= 13821 13822
spec 1666 364 1667
spec 13823 1655 13824
subst 13790 13795 13792 13820 13825
subst 13790 13792 13783 13793 13826
+ 13505 113
+ 13507 2365
= 13829 13821
refl 13828
law 13831
subst 13830 113 1655 13087 13832
+ 1 2365
= 13785 13834
refl 13784
law 13836
subst 13835 475 13505 13615 13837
subst 13787 13828 13788 13833 13838
subst 13787 13788 13783 13827 13839
subst 13786 13784 13783 13840 13837
+ 13781 13
+ 127 512
+ 13843 1630
= 13844 1
+ 1 13505
+ 112 13846
+ 5 13507
+ 127 13848
= 13849 1
+ 112 13505
+ 1 13851
+ 127 13507
+ 5 13853
= 13854 8
+ 127 25
= 13856 13413
spec 8621 5 8622
spec 13857 364 13858
refl 13852
law 13860
subst 13855 13851 13782 13859 13861
spec 8631 13505 8632
subst 13850 13852 13783 13862 13863
+ 364 13
+ 112 13865
+ 512 1630
+ 127 13867
= 13868 128
= 13867 1
+ 1 475
+ 5 8015
= 13872 8
refl 13871
law 13874
subst 13873 475 13505 13615 13875
spec 13809 5 13815
subst 13870 13871 13846 13876 13877
refl 13866
law 13879
subst 13869 13865 13846 13878 13880
+ 13843 1
+ 127 2845
= 13882 13883
+ 475 1
= 13885 8618
all 13886
spec 23 112 1594
spec 13887 364 13888
spec 13884 13 13889
subst 13845 13866 13847 13881 13890
subst 13845 13847 13783 13864 13891
+ 13781 8
+ 13843 18
= 13894 13882
refl 13893
law 13896
subst 13895 8 13 2745 13897
+ 1 18
= 13776 13899
refl 13773
law 13901
subst 13900 13761 13781 13803 13902
subst 13780 13893 13842 13898 13903
subst 13780 13842 13783 13892 13904
subst 13780 13783 13784 13841 13905
subst 13779 113 17 13496 13906
subst 13777 475 127 13486 13907
mp 13774 13775 13908
intro 13909
mp 13772 1594 13910
intro 13911
gen 13912
mp 116 1594 13913
intro 13914
dne 13915
mp 13766 1594 13916
intro 13917
gen 13918
mp 131 1594 13919
intro 13920
dne 13921
intro 13922
intro 13923
gen 13924
gen 13925
gen 13926
gen 13927
mp 145 13760 13928
intro 13929
= 8629 17
spec 12846 8 1594
+ 364 18
= 13933 1
= 13933 13
= 1 5722
subst 13936 2365 112 1594 5859
subst 5294 112 2365 13937 5374
+ 1 13427
+ 5722 5
= 1 13940
= 13940 1
+ 6065 5
= 13943 1
+ 5 4902
spec 32 127 2757
+ 17 475
= 13947 25
spec 8395 1 8396
refl 8630
law 13950
subst 13948 128 4902 13949 13951
+ 6065 1
+ 17 1787
= 13953 13954
spec 1666 127 1667
spec 13955 1 13956
subst 13944 8630 13945 13952 13957
subst 13944 13945 13939 13946 13958
= 13940 13
spec 8395 5 8396
refl 8936
law 13962
subst 13960 2365 13427 13961 13963
subst 13942 13436 13939 13959 13964
subst 13941 8936 13939 13965 13963
+ 127 13
+ 364 1630
= 13968 1
+ 5 5722
= 13970 8
refl 13834
law 13972
subst 13971 2365 13427 13961 13973
all 13809
spec 34 127 1594
spec 13975 1 13976
spec 8620 5 13977
subst 13969 13834 13939 13974 13978
= 13933 1787
refl 8629
law 13981
subst 13980 8 13 2745 13982
subst 13934 13967 13939 13979 13983
subst 13934 13939 8936 13966 13984
subst 13935 2365 112 13938 13985
subst 13934 113 17 13496 13986
mp 13931 13932 13987
intro 13988
mp 12848 1594 13989
intro 13990
gen 13991
mp 116 1594 13992
intro 13993
dne 13994
mp 7733 1594 13995
intro 13996
gen 13997
mp 116 1594 13998
intro 13999
dne 14000
intro 14001
intro 14002
gen 14003
gen 14004
gen 14005
mp 126 13930 14006
intro 14007
= 1752 1
spec 106 0 1594
= 1706 1
subst 14011 5 1 1594 1756
mp 14009 14010 14012
intro 14013
intro 14014
gen 14015
gen 14016
mp 111 14008 14017
intro 14018
= 1672 193
spec 100 51 1594
= 1 6
subst 14022 193 216 5664 13241
subst 5649 216 193 14023 5647
mp 14020 14021 14024
intro 14025
gen 14026
mp 103 14019 14027
intro 14028
spec 95 1 1594
spec 3 1 1594
mp 3 14030 14031
intro 14032
gen 14033
mp 98 14029 14034
intro 14035
= 5650 1
spec 90 0 1594
mp 14037 14038 5654
intro 14039
gen 14040
mp 93 14036 14041
intro 14042
* 69 193
* 5 193
* 17 14045
= 14044 14046
imp 84 14047
all 14048
* 59 0
* 1 0
* 5 14051
= 14050 14052
ind 84
* 69 0
= 14055 1
* 5 0
* 17 0
= 14058 70
= 1 14057
mul0 1
law 14061
refl 14051
law 14063
subst 14060 14051 0 14062 14064
refl 14057
law 14066
subst 14059 0 14051 14065 14067
= 1 14058
mul0 5
law 14070
subst 14069 14057 0 14071 14067
subst 3083 14057 14052 14068 14072
mul0 59
law 14074
subst 14056 0 14052 14073 14075
mp 14053 14054 14076
* 348 6
= 14078 1
+ 82 69
* 348 5
+ 14081 348
= 14082 1
+ 83 69
+ 11427 348
= 14085 1
+ 59 5
* 17 14087
+ 69 17
* 112 14089
= 14090 238
* 17 6
= 1 14092
mulS 5 1
law 14094
refl 14045
law 14096
subst 14093 14045 14087 14095 14097
refl 14088
law 14099
subst 14091 14087 14045 14098 14100
= 1 14090
+ 69 1
* 112 14103
+ 11427 238
= 14104 14105
spec 9071 59 9072
spec 14106 5 14107
subst 14102 14088 14084 14108 14100
subst 14086 14088 14046 14101 14109
= 14082 10571
refl 14080
law 14112
subst 14111 82 83 1594 14113
subst 14083 14084 14046 14110 14114
mulS 69 1
law 14116
subst 14079 14080 14046 14115 14117
intro 14118
gen 14119
mp 14049 14077 14120
gen 14121
gen 14122
mp 87 14043 14123
intro 14124
* 1623 5
= 14126 1
* 1 18
* 5 1623
= 14129 1
+ 4658 64
+ 8845 8869
= 14132 1
+ 70 64
+ 148 8869
+ 148 1
= 14135 14136
spec 66 1 1594
spec 65 5 14138
refl 14134
law 14140
subst 14137 64 59 14139 14141
+ 1 8869
= 14132 14143
spec 65 17 14138
refl 14131
law 14146
subst 14144 4658 70 14145 14147
subst 14133 14134 77 14142 14148
* 5 113
+ 8845 59
= 14150 14151
spec 73 17 8274
spec 14152 5 14153
subst 14130 14131 77 14149 14154
* 1623 1
* 1 1623
= 14156 14157
spec 66 18 1594
spec 14158 1 14159
subst 14127 14128 77 14155 14160
gen 14161
gen 14162
gen 14163
mp 81 14125 14164
intro 14165
* 17 5665
* 17 193
+ 69 14168
= 14167 14169
imp 72 14170
all 14171
* 5 5650
+ 59 14057
= 14173 14174
ind 72
* 17 1752
= 14177 1
= 69 1
+ 59 0
+ 69 0
= 14181 14103
refl 14180
law 14183
subst 14182 0 14057 14072 14184
= 1 14181
add0 59
law 14187
subst 14186 14180 59 14188 14184
subst 14179 14180 14174 14185 14189
= 14177 70
refl 14173
law 14192
subst 14191 5650 1 5654 14193
subst 14178 59 14174 14190 14194
mp 14175 14176 14195
* 112 5638
= 14197 1
* 17 9
* 112 1520
= 14200 1
+ 68 17
* 112 18
+ 14203 112
= 14204 1
+ 71 17
+ 348 148
+ 14207 112
= 14208 1
+ 70 17
+ 69 14210
+ 148 112
+ 348 14212
+ 348 1
= 14213 14214
* 112 6
= 1 14216
mulS 17 1
law 14218
refl 14168
law 14220
subst 14217 14168 14210 14219 14221
refl 14211
law 14223
subst 14215 14210 14168 14222 14224
+ 14207 1
+ 348 14136
= 14226 14227
+ 8840 5
+ 14229 1
+ 8840 8
= 14230 14231
all 14232
spec 23 69 1594
spec 14233 70 14234
spec 14228 17 14235
subst 14209 14211 14169 14225 14236
= 14204 1655
refl 14202
law 14239
subst 14238 68 71 1594 14240
subst 14205 14206 14169 14237 14241
mulS 17 8
law 14243
subst 14201 14202 14169 14242 14244
= 14197 238
addS 5 1
law 14247
refl 14167
law 14249
subst 14246 5665 9 14248 14250
subst 14198 14199 14169 14245 14251
intro 14252
gen 14253
mp 14172 14196 14254
gen 14255
gen 14256
mp 75 14166 14257
intro 14258
= 14045 12291
imp 65 14260
all 14261
= 14051 48
ind 65
= 14057 1
* 0 5
= 1 14266
spec 49 1 1594
refl 48
law 14269
subst 14267 48 0 14268 14270
subst 14265 0 48 14271 14062
mp 14263 14264 14272
= 14092 1
= 14089 1
+ 64 5
* 6 17
= 1 14277
spec 62 1 1594
spec 61 5 14279
refl 12291
law 14281
subst 14278 12291 14276 14280 14282
= 14089 42
refl 14087
law 14285
subst 14284 59 64 1594 14286
subst 14275 14276 12291 14283 14287
subst 14274 14087 12291 14288 14095
intro 14289
gen 14290
mp 14262 14273 14291
gen 14292
mp 67 14259 14293
intro 14294
* 6 193
+ 14045 193
= 14296 14297
imp 61 14298
all 14299
+ 14051 0
= 12414 14301
ind 61
= 12418 1
+ 14057 0
= 1 14305
add0 14051
law 14307
refl 14301
law 14309
subst 14306 14301 14051 14308 14310
subst 3083 14051 14301 14311 14065
subst 14304 0 14301 14312 12422
mp 14302 14303 14313
* 168 6
= 14315 1
+ 10978 168
= 14317 1
+ 60 6
+ 69 5
+ 14320 168
= 14321 1
+ 60 5
s 14323
+ 14320 17
s 14325
= 14326 1
+ 14087 1
s 14328
+ 14089 5
s 14330
= 14331 1
+ 14087 193
+ 14089 6
= 14334 13266
refl 14333
law 14336
subst 14335 14087 14045 14098 14337
= 1 14334
addS 14087 1
law 14340
subst 14339 14333 14329 14341 14337
subst 14332 14333 14297 14338 14342
= 14326 193
+ 14320 1
+ 14103 5
= 14345 14346
+ 445 1
+ 14214 5
= 14348 14349
all 14350
spec 29 59 1594
spec 14351 1 14352
spec 14347 5 14353
refl 14324
law 14355
subst 14344 14323 14328 14354 14356
subst 14327 14329 14297 14343 14357
addS 60 5
law 14359
subst 14322 14324 14297 14358 14360
= 14317 13270
subst 14362 58 60 1594 12542
subst 14318 14319 14297 14361 14363
mulS 6 1
law 14365
subst 14316 12540 14297 14364 14366
intro 14367
gen 14368
mp 14300 14314 14369
gen 14370
mp 63 14295 14371
intro 14372
* 51 193
= 14374 193
imp 56 14375
all 14376
* 51 0
= 14378 0
ind 56
mul0 51
law 14381
mp 14379 14380 14382
* 51 6
= 14384 1
+ 55 51
+ 4630 51
= 14387 1
+ 55 0
s 14389
+ 4630 0
s 14391
= 14392 1
s 55
s 4630
= 14395 193
refl 14394
law 14397
subst 14396 55 1 1594 14398
= 14392 193
add0 55
law 14401
refl 14390
law 14403
subst 14400 14389 55 14402 14404
subst 14393 14394 193 14399 14405
addS 55 0
law 14407
subst 14388 14390 193 14406 14408
mulS 51 1
law 14410
subst 14385 14386 193 14409 14411
intro 14412
gen 14413
mp 14377 14383 14414
mp 57 14373 14415
intro 14416
= 8220 1
+ 14051 1
+ 14057 5
= 14420 1
= 14420 13
refl 14419
law 14423
subst 14422 14051 0 14062 14424
subst 14421 2 1 14031 14425
mulS 1 0
law 14427
subst 14418 14419 1 14426 14428
gen 14429
mp 54 14417 14430
intro 14431
* 0 193
= 14433 0
imp 49 14434
all 14435
* 0 0
= 14437 0
ind 49
mul0 0
law 14440
mp 14438 14439 14441
* 0 6
= 14443 1
+ 48 0
+ 14266 0
= 14446 1
add0 48
law 14448
subst 14447 48 0 1594 14449
mulS 0 1
law 14451
subst 14444 14445 0 14450 14452
intro 14453
gen 14454
mp 14436 14442 14455
mp 50 14432 14456
intro 14457
= 113 25
imp 14459 7023
= 128 8
= 127 5
imp 14461 14462
all 14463
spec 40 17 1594
spec 14464 5 14465
spec 14460 1 14466
= 13311 1
spec 14 5 5646
subst 14468 13 8 14469 1594
subst 2572 42 8 14470 13347
mp 36 14467 14471
intro 14472
gen 14473
gen 14474
gen 14475
mp 47 14458 14476
intro 14477
+ 17 193
= 14479 5665
imp 14480 37
imp 38 14481
all 14482
= 1752 5650
imp 14484 104
ind 38
subst 14011 5650 1 5654 1594
subst 1920 1752 1 14487 13281
intro 14488
mp 14485 14486 14489
= 13307 9
inj 25 8
law 14492
+ 112 6
= 14494 1
subst 14495 5665 9 14248 1594
= 1 14494
addS 17 1
law 14498
refl 14479
law 14500
subst 14497 14479 13307 14499 14501
subst 13309 14479 9 14496 14502
mp 14491 14493 14503
mp 36 1594 14504
intro 14505
intro 14506
gen 14507
mp 14483 14490 14508
gen 14509
gen 14510
mp 41 14478 14511
intro 14512
+ 112 18
= 14514 1
+ 1623 5
= 14516 1
spec 1664 1 1668
= 14516 13
refl 19
law 14520
subst 14519 18 1630 1674 14521
subst 14517 5413 31 14518 14522
= 1 14516
+ 1623 1
= 14525 8914
spec 8938 5 8939
spec 14526 1 14527
subst 14524 19 20 14528 14521
subst 14515 19 31 14523 14529
gen 14530
gen 14531
gen 14532
mp 35 14513 14533
intro 14534
+ 17 13
+ 135 17
= 1 14537
spec 8938 1 8939
spec 1665 5 14539
refl 26
law 14541
subst 14538 26 14536 14540 14542
= 14514 113
refl 20
law 14545
subst 14544 8 13 2745 14546
subst 14515 14536 26 14543 14547
subst 14517 20 26 14548 14528
gen 14549
gen 14550
gen 14551
mp 30 14535 14552
intro 14553
+ 18 193
+ 17 5665
= 14555 14556
imp 21 14557
all 14558
+ 8 0
+ 5 5650
= 14560 14561
ind 21
+ 18 0
= 14564 1
= 18 25
= 1 1752
refl 5650
law 14568
subst 14567 5650 1 5654 14569
subst 14566 1 5650 14570 2709
add0 8
law 14572
subst 14565 8 14561 14571 14573
mp 14562 14563 14574
+ 1623 6
= 14576 1
s 19
s 14516
= 14579 1
s 20
s 14514
= 14582 1
+ 17 9
+ 112 1520
= 14585 113
= 1 5638
subst 14587 5665 9 14248 5667
refl 14584
law 14589
subst 14586 9 5665 14588 14590
= 1 14585
addS 17 8
law 14593
subst 14592 14584 14581 14594 14590
subst 14583 14584 14556 14591 14595
= 14579 193
refl 14578
law 14598
subst 14597 19 20 1594 14599
subst 14580 14581 14556 14596 14600
addS 18 1
law 14602
subst 14577 14578 14556 14601 14603
intro 14604
gen 14605
mp 14559 14575 14606
gen 14607
gen 14608
mp 24 14554 14609
intro 14610
= 5665 10761
imp 14 14612
all 14613
= 5650 2
ind 14
+ 0 5
= 1 14617
refl 2
law 14619
subst 14618 2 1 14031 14620
subst 14009 1 2 14621 5654
mp 14615 14616 14622
= 1 1732
spec 11 1 1594
spec 10 5 14625
subst 14624 10761 5420 14626 10772
subst 5438 8 13 1594 5440
subst 5399 5420 10761 14627 14628
subst 5639 9 10761 14629 14248
intro 14630
gen 14631
mp 14614 14623 14632
gen 14633
mp 16 14611 14634
intro 14635
+ 6 193
s 5665
= 14637 14638
imp 10 14639
all 14640
+ 193 0
= 14642 5651
ind 10
+ 6 0
= 14645 1
subst 13218 1 5650 14570 13241
add0 193
law 14648
subst 14646 193 5651 14647 14649
mp 14643 14644 14650
+ 168 6
= 14652 1
s 7
s 1621
= 14655 1
s 9
s 1520
= 14658 193
refl 14657
law 14660
subst 14659 9 5665 14588 14661
= 14655 193
refl 14654
law 14664
subst 14663 7 9 1594 14665
subst 14656 14657 14638 14662 14666
addS 6 1
law 14668
subst 14653 14654 14638 14667 14669
intro 14670
gen 14671
mp 14641 14651 14672
gen 14673
mp 12 14636 14674
intro 14675
+ 0 193
= 14677 193
imp 3 14678
all 14679
+ 0 0
= 14681 0
ind 3
mp 14682 14683 4823
+ 0 6
= 14685 1
s 2
s 14617
= 14688 193
refl 14687
law 14690
subst 14689 2 1 1594 14691
addS 0 1
law 14693
subst 14686 14687 193 14692 14694
intro 14695
gen 14696
mp 14680 14684 14697
mp 4 14676 14698"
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
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → (n9 = n10))))) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n7) = n6)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8))))) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (n5 = n6))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n9 + n10) = (Nat.succ 0)) → False)) → False))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n7)) → False)) → False) → False)) → False) → (n7 = (Nat.succ 0)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → (n9 = n10))))) → (((Nat.succ n7) = n6) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (n8 = 0))))))))))))))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = (n5 + n7))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 + n1) + (Nat.succ 0)) = n2) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → (n9 = n10))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → (((Nat.succ (Nat.succ 0)) * n7) = n6)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)))) → (n7 = n8))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (n5 = n6))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, ((n9 + n10) = (Nat.succ 0))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n7)))) → (n7 = (Nat.succ 0)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = n10)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → (n9 = n10))))) → (((Nat.succ n7) = n6) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (n8 = 0))))))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))))))))))))) → (n6 = (n5 + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 + n1) + (Nat.succ 0)) = n2) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))))))))))))) :=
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
