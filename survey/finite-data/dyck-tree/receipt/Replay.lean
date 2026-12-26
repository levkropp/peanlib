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
= 137 82
imp 821 10
all 822
imp 823 10
imp 824 647
all 825
= 3 4
imp 827 10
all 828
imp 829 10
imp 321 10
imp 559 831
imp 498 832
imp 830 833
all 834
all 835
all 836
= 25 216
imp 838 10
all 839
imp 840 10
+ 221 14
= 40 842
imp 843 10
all 844
imp 845 10
imp 846 10
imp 841 847
imp 848 10
* 197 106
s 850
= 32 851
imp 852 10
all 853
imp 854 10
* 2 851
+ 856 6
= 26 857
imp 858 10
all 859
imp 860 10
imp 861 10
imp 855 862
imp 863 10
imp 864 321
imp 849 865
imp 830 866
all 867
all 868
= 84 6
imp 870 10
all 871
imp 872 10
imp 588 873
imp 869 874
imp 837 875
imp 578 876
imp 584 877
imp 569 878
imp 523 879
imp 437 880
imp 414 881
imp 399 882
all 883
all 884
all 885
all 886
all 887
all 888
all 889
all 890
imp 711 321
imp 696 892
all 893
all 894
= 32 14
imp 896 10
all 897
imp 898 10
imp 588 899
imp 869 900
imp 837 901
imp 578 902
imp 895 903
all 904
all 905
all 906
all 907
all 908
all 909
s 26
* 911 166
s 912
= 25 913
imp 914 10
all 915
imp 916 10
* 2 913
+ 918 14
= 120 919
imp 920 10
all 921
imp 922 10
imp 923 10
imp 917 924
imp 925 10
* 911 33
s 927
= 32 928
imp 929 10
all 930
imp 931 10
* 2 928
+ 933 6
= 40 934
imp 935 10
all 936
imp 937 10
imp 938 10
imp 932 939
imp 940 10
imp 941 321
imp 926 942
all 943
all 944
= 570 4
imp 946 10
all 947
imp 948 10
* 197 120
s 950
= 25 951
imp 952 10
all 953
imp 954 10
* 2 951
+ 956 14
= 127 957
imp 958 10
all 959
imp 960 10
imp 961 10
imp 955 962
imp 963 10
= 32 485
imp 965 10
all 966
imp 967 10
+ 490 6
= 166 969
imp 970 10
all 971
imp 972 10
imp 973 10
imp 968 974
imp 975 10
imp 976 831
imp 964 977
imp 149 978
all 979
all 980
all 981
+ 290 2
= 983 26
imp 984 10
all 985
imp 986 10
s 290
* 988 166
s 989
= 25 990
imp 991 10
all 992
imp 993 10
* 2 990
+ 995 14
= 120 996
imp 997 10
all 998
imp 999 10
imp 1000 10
imp 994 1001
imp 1002 10
* 988 33
s 1004
= 32 1005
imp 1006 10
all 1007
imp 1008 10
* 2 1005
+ 1010 6
= 40 1011
imp 1012 10
all 1013
imp 1014 10
imp 1015 10
imp 1009 1016
imp 1017 10
imp 1018 321
imp 1003 1019
imp 987 1020
all 1021
all 1022
= 84 4
imp 1024 10
all 1025
imp 1026 10
imp 1027 866
imp 1023 1028
imp 982 1029
imp 949 1030
imp 945 1031
all 1032
all 1033
all 1034
all 1035
all 1036
all 1037
all 1038
all 1039
= 570 40
imp 1041 10
all 1042
imp 1043 10
= 25 151
imp 1045 10
all 1046
imp 1047 10
+ 157 14
= 156 1049
imp 1050 10
all 1051
imp 1052 10
imp 1053 10
imp 1048 1054
imp 1055 10
= 32 168
imp 1057 10
all 1058
imp 1059 10
+ 173 6
= 120 1061
imp 1062 10
all 1063
imp 1064 10
imp 1065 10
imp 1060 1066
imp 1067 10
imp 1068 578
imp 1056 1069
imp 1044 1070
all 1071
all 1072
all 1073
+ 4 2
= 1075 106
imp 1076 10
all 1077
imp 1078 10
* 197 127
s 1080
= 25 1081
imp 1082 10
all 1083
imp 1084 10
* 2 1081
+ 1086 14
= 156 1087
imp 1088 10
all 1089
imp 1090 10
imp 1091 10
imp 1085 1092
imp 1093 10
= 32 199
imp 1095 10
all 1096
imp 1097 10
+ 204 6
= 120 1099
imp 1100 10
all 1101
imp 1102 10
imp 1103 10
imp 1098 1104
imp 1105 10
imp 1106 831
imp 1094 1107
imp 715 1108
all 1109
all 1110
all 1111
imp 559 899
imp 498 1113
imp 830 1114
imp 1112 1115
imp 1079 1116
imp 1074 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
all 1124
all 1125
all 1126
= 789 0
imp 1128 10
all 1129
imp 1130 10
imp 279 831
imp 212 1132
imp 441 1133
all 1134
all 1135
all 1136
+ 5 2
= 1138 106
imp 1139 10
all 1140
imp 1141 10
* 743 40
s 1143
= 25 1144
imp 1145 10
all 1146
imp 1147 10
* 2 1144
+ 1149 14
= 166 1150
imp 1151 10
all 1152
imp 1153 10
imp 1154 10
imp 1148 1155
imp 1156 10
* 743 26
s 1158
= 32 1159
imp 1160 10
all 1161
imp 1162 10
* 2 1159
+ 1164 6
= 33 1165
imp 1166 10
all 1167
imp 1168 10
imp 1169 10
imp 1163 1170
imp 1171 10
imp 1172 321
imp 1157 1173
imp 1142 1174
all 1175
all 1176
= 32 0
imp 1178 10
all 1179
imp 1180 10
imp 830 1133
all 1182
all 1183
all 1184
imp 559 321
imp 498 1186
imp 441 1187
all 1188
all 1189
imp 1190 321
imp 1185 1191
imp 1181 1192
imp 1177 1193
imp 1137 1194
imp 1131 1195
all 1196
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
* 24 127
s 1204
= 32 1205
imp 1206 10
all 1207
imp 1208 10
* 2 1205
+ 1210 6
= 156 1211
imp 1212 10
all 1213
imp 1214 10
imp 1215 10
imp 1209 1216
imp 1217 10
* 254 166
s 1219
= 32 1220
imp 1221 10
all 1222
imp 1223 10
* 2 1220
+ 1225 6
= 120 1226
imp 1227 10
all 1228
imp 1229 10
imp 1230 10
imp 1224 1231
imp 1232 10
imp 1218 1233
imp 30 1234
all 1235
all 1236
imp 49 1233
imp 30 1238
all 1239
all 1240
* 1 106
s 1242
= 32 1243
imp 1244 10
all 1245
imp 1246 10
* 2 1243
+ 1248 6
= 26 1249
imp 1250 10
all 1251
imp 1252 10
imp 1253 10
imp 1247 1254
imp 1255 10
imp 1256 321
imp 181 1257
imp 830 1258
imp 1241 1259
imp 1237 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
all 1270
= 6 82
imp 1272 666
imp 1273 10
imp 1274 10
+ 911 2
= 1276 166
imp 1277 10
all 1278
imp 1279 10
= 983 166
imp 1281 10
all 1282
imp 1283 10
v n15
* 911 1285
s 1286
= 1138 1287
imp 1288 10
all 1289
imp 1290 10
v n16
* 2 1287
+ 1293 4
= 1292 1294
imp 1295 10
all 1296
imp 1297 10
imp 1298 10
imp 1291 1299
imp 1300 10
v n13
* 911 1302
s 1303
= 3 1304
imp 1305 10
all 1306
imp 1307 10
v n14
* 2 1304
+ 1310 0
= 1309 1311
imp 1312 10
all 1313
imp 1314 10
imp 1315 10
imp 1308 1316
imp 1317 10
* 290 1285
s 1319
= 25 1320
imp 1321 10
all 1322
imp 1323 10
* 2 1320
+ 1325 14
= 1292 1326
imp 1327 10
all 1328
imp 1329 10
imp 1330 10
imp 1324 1331
imp 1332 10
* 290 1302
s 1334
= 32 1335
imp 1336 10
all 1337
imp 1338 10
* 2 1335
+ 1340 6
= 1309 1341
imp 1342 10
all 1343
imp 1344 10
imp 1345 10
imp 1339 1346
imp 1347 10
+ 740 83
= 33 1349
+ 789 83
= 26 1351
imp 1352 10
imp 1350 1353
imp 1354 10
imp 1355 10
imp 1348 1356
imp 1357 10
imp 1358 10
imp 1333 1359
imp 1360 10
imp 1361 10
imp 1318 1362
imp 1363 10
imp 1364 10
imp 1301 1365
imp 1366 10
imp 1367 10
imp 1284 1368
imp 1369 10
imp 1370 10
imp 1280 1371
imp 1372 10
imp 1373 10
all 1374
imp 1375 10
imp 1376 10
all 1377
imp 1378 10
imp 1379 10
all 1380
imp 1381 10
imp 1382 10
all 1383
imp 1384 10
imp 1385 10
all 1386
imp 1387 10
imp 1388 10
all 1389
imp 1390 10
imp 1275 1391
imp 196 1392
imp 181 1393
imp 624 1394
all 1395
all 1396
all 1397
imp 1398 376
all 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
imp 1406 10
imp 1271 1407
imp 1408 10
imp 1409 10
imp 1203 1410
imp 1411 10
imp 1412 10
imp 1127 1413
imp 1414 10
imp 1415 10
imp 1040 1416
imp 1417 10
imp 1418 10
imp 910 1419
imp 1420 10
imp 1421 10
imp 891 1422
imp 1423 10
imp 1424 10
imp 826 1425
imp 1426 10
imp 1427 10
imp 820 1428
imp 1429 10
imp 1430 10
imp 803 1431
imp 1432 10
imp 1433 10
imp 669 1434
imp 1435 10
imp 1436 10
imp 665 1437
imp 1438 10
imp 1439 10
imp 620 1440
imp 1441 10
imp 1442 10
imp 384 1443
imp 1444 10
imp 1445 10
imp 374 1446
imp 1447 10
imp 1448 10
imp 81 1449
imp 1450 10"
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
= 8 0
imp 1576 89
all 1577
imp 1578 89
imp 1579 191
all 1580
imp 1347 187
imp 1286 1582
imp 778 1583
all 1584
all 1585
all 1586
imp 905 104
imp 838 1588
imp 778 1589
all 1590
all 1591
imp 225 229
imp 1592 1593
imp 1587 1594
imp 204 1595
imp 1367 1596
imp 1357 1597
imp 1311 1598
imp 1225 1599
imp 1202 1600
imp 1187 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
all 1608
all 1609
imp 1473 104
imp 1458 1611
all 1612
all 1613
imp 225 379
imp 1592 1615
imp 1587 1616
imp 204 1617
imp 1614 1618
all 1619
all 1620
all 1621
all 1622
all 1623
all 1624
s 512
* 1626 757
s 1627
= 169 1628
imp 1629 89
all 1630
imp 1631 89
* 1 1628
+ 1633 17
= 785 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1632 1639
imp 1640 89
* 1626 519
s 1642
= 7 1643
imp 1644 89
all 1645
imp 1646 89
* 1 1643
+ 1648 5
= 690 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1647 1654
imp 1655 89
imp 1656 104
imp 1641 1657
all 1658
all 1659
= 113 127
imp 1661 89
all 1662
imp 1663 89
* 823 785
s 1665
= 169 1666
imp 1667 89
all 1668
imp 1669 89
* 1 1666
+ 1671 17
= 955 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1670 1677
imp 1678 89
= 7 1273
imp 1680 89
all 1681
imp 1682 89
+ 1278 5
= 757 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1683 1689
imp 1690 89
imp 1691 187
imp 1679 1692
imp 972 1693
all 1694
all 1695
all 1696
+ 563 1
= 1698 512
imp 1699 89
all 1700
imp 1701 89
s 563
* 1703 757
s 1704
= 169 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 17
= 785 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
* 1703 519
s 1719
= 7 1720
imp 1721 89
all 1722
imp 1723 89
* 1 1720
+ 1725 5
= 690 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1724 1731
imp 1732 89
imp 1733 104
imp 1718 1734
imp 1702 1735
all 1736
all 1737
imp 359 1589
imp 1738 1739
imp 1697 1740
imp 1664 1741
imp 1660 1742
all 1743
all 1744
all 1745
all 1746
all 1747
all 1748
all 1749
all 1750
= 113 690
imp 1752 89
all 1753
imp 1754 89
= 169 974
imp 1756 89
all 1757
imp 1758 89
+ 980 17
= 979 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1759 1765
imp 1766 89
= 7 780
imp 1768 89
all 1769
imp 1770 89
+ 786 5
= 785 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1771 1777
imp 1778 89
imp 1779 204
imp 1767 1780
imp 1755 1781
all 1782
all 1783
all 1784
= 128 364
imp 1786 89
all 1787
imp 1788 89
* 823 955
s 1790
= 169 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 17
= 979 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
= 7 1014
imp 1805 89
all 1806
imp 1807 89
+ 1019 5
= 785 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 1816 187
imp 1804 1817
imp 1477 1818
all 1819
all 1820
all 1821
imp 1347 379
imp 1286 1823
imp 778 1824
imp 1822 1825
imp 1789 1826
imp 1785 1827
all 1828
all 1829
all 1830
all 1831
all 1832
all 1833
all 1834
all 1835
all 1836
imp 1085 187
imp 1027 1838
imp 1229 1839
all 1840
all 1841
all 1842
= 562 364
imp 1844 89
all 1845
imp 1846 89
* 1504 690
s 1848
= 169 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 17
= 757 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
* 1504 512
s 1863
= 7 1864
imp 1865 89
all 1866
imp 1867 89
* 1 1864
+ 1869 5
= 519 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1868 1875
imp 1876 89
imp 1877 104
imp 1862 1878
imp 1847 1879
all 1880
all 1881
imp 778 1839
all 1883
all 1884
all 1885
imp 1347 104
imp 1286 1887
imp 1229 1888
all 1889
all 1890
imp 1891 104
imp 1886 1892
imp 423 1893
imp 1882 1894
imp 1843 1895
imp 375 1896
all 1897
all 1898
all 1899
all 1900
all 1901
all 1902
all 1903
* 168 955
s 1905
= 7 1906
imp 1907 89
all 1908
imp 1909 89
* 1 1906
+ 1911 5
= 979 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1910 1917
imp 1918 89
* 880 757
s 1920
= 7 1921
imp 1922 89
all 1923
imp 1924 89
* 1 1921
+ 1926 5
= 785 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1925 1932
imp 1933 89
imp 1919 1934
imp 683 1935
all 1936
all 1937
imp 699 1934
imp 683 1939
all 1940
all 1941
imp 822 104
imp 1000 1943
imp 778 1944
imp 1942 1945
imp 1938 1946
all 1947
all 1948
all 1949
all 1950
all 1951
all 1952
all 1953
all 1954
all 1955
all 1956
= 5 0
imp 1958 192
imp 1959 89
imp 1960 89
+ 1626 1
= 1962 757
imp 1963 89
all 1964
imp 1965 89
= 1698 757
imp 1967 89
all 1968
imp 1969 89
v n15
* 1626 1971
s 1972
= 562 1973
imp 1974 89
all 1975
imp 1976 89
v n16
* 1 1973
+ 1979 127
= 1978 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1977 1985
imp 1986 89
v n13
* 1626 1988
s 1989
= 665 1990
imp 1991 89
all 1992
imp 1993 89
v n14
* 1 1990
+ 1996 112
= 1995 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1994 2002
imp 2003 89
* 563 1971
s 2005
= 169 2006
imp 2007 89
all 2008
imp 2009 89
* 1 2006
+ 2011 17
= 1978 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2010 2017
imp 2018 89
* 563 1988
s 2020
= 7 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 5
= 1995 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
+ 135 51
= 519 2035
+ 25 51
= 512 2037
imp 2038 89
imp 2036 2039
imp 2040 89
imp 2041 89
imp 2034 2042
imp 2043 89
imp 2044 89
imp 2019 2045
imp 2046 89
imp 2047 89
imp 2004 2048
imp 2049 89
imp 2050 89
imp 1987 2051
imp 2052 89
imp 2053 89
imp 1970 2054
imp 2055 89
imp 2056 89
imp 1966 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 1961 2077
imp 1012 2078
imp 1000 2079
imp 1403 2080
all 2081
all 2082
all 2083
imp 2084 1164
all 2085
all 2086
all 2087
all 2088
all 2089
all 2090
all 2091
imp 2092 89
imp 1957 2093
imp 2094 89
imp 2095 89
imp 1904 2096
imp 2097 89
imp 2098 89
imp 1837 2099
imp 2100 89
imp 2101 89
imp 1751 2102
imp 2103 89
imp 2104 89
imp 1625 2105
imp 2106 89
imp 2107 89
imp 1610 2108
imp 2109 89
imp 2110 89
imp 1581 2111
imp 2112 89
imp 2113 89
imp 1575 2114
imp 2115 89
imp 2116 89
imp 1562 2117
imp 2118 89
imp 2119 89
imp 1431 2120
imp 2121 89
imp 2122 89
imp 1428 2123
imp 2124 89
imp 2125 89
imp 1399 2126
imp 2127 89
imp 2128 89
imp 1172 2129
imp 2130 89
imp 2131 89
imp 1163 2132
imp 2133 89
hyp
mp 716 2135 2135
mp 1163 2135 2135
mp 1172 2135 2135
mp 1399 2135 2135
mp 1428 2135 2135
mp 1431 2135 2135
mp 1562 2135 2135
mp 1575 2135 2135
mp 1581 2135 2135
mp 1610 2135 2135
mp 1625 2135 2135
mp 1751 2135 2135
mp 1837 2135 2135
mp 1904 2135 2135
mp 1957 2135 2135
mp 2092 2150 2135
intro 2151
mp 2095 2149 2152
intro 2153
mp 2098 2148 2154
intro 2155
mp 2101 2147 2156
intro 2157
mp 2104 2146 2158
intro 2159
mp 2107 2145 2160
intro 2161
mp 2110 2144 2162
intro 2163
mp 2113 2143 2164
intro 2165
mp 2116 2142 2166
intro 2167
mp 2119 2141 2168
intro 2169
mp 2122 2140 2170
intro 2171
mp 2125 2139 2172
intro 2173
mp 2128 2138 2174
intro 2175
mp 2131 2137 2176
intro 2177
mp 2134 2136 2178
intro 2179
intro 2180
= 113 112
imp 2182 89
all 2183
imp 2184 89
= 128 127
imp 2186 89
all 2187
imp 2188 89
= 665 1445
imp 2190 89
all 2191
imp 2192 89
+ 1450 112
= 690 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2193 2199
imp 2200 89
= 17 1
imp 1473 2202
imp 2201 2203
imp 2189 2204
+ 364 1
= 2206 364
imp 2207 89
all 2208
imp 2209 89
imp 2210 1127
all 2211
imp 1012 104
imp 1000 2213
imp 1403 2214
all 2215
all 2216
= 113 519
imp 2218 89
all 2219
imp 2220 89
imp 1501 104
imp 1489 2222
imp 2221 2223
all 2224
all 2225
imp 379 2226
all 2227
all 2228
= 7 6
imp 2230 89
all 2231
imp 2232 89
= 7 168
imp 2234 89
all 2235
imp 2236 89
imp 2237 2226
imp 1779 104
imp 1767 2239
imp 1755 2240
all 2241
all 2242
imp 379 2243
all 2244
spec 2245 193 2135
spec 2238 1 2246
spec 92 193 2135
mp 2233 2247 2248
gen 2249
intro 2250
all 2238
imp 2228 2252
all 2253
= 7 0
imp 2255 89
all 2256
imp 2257 89
imp 2258 2217
all 2259
ind 2228
spec 181 1 2135
= 169 0
imp 2263 89
all 2264
imp 2265 89
imp 97 186
imp 2266 2267
= 665 17
imp 2269 89
all 2270
imp 2271 89
imp 108 1568
imp 2272 2273
all 2274
spec 125 193 2135
spec 2275 0 2276
spec 2268 1 2277
mp 2258 2278 2135
spec 97 1 2135
mp 97 2279 2280
mp 180 2262 2281
intro 2282
dne 2283
intro 2284
gen 2285
mp 2260 2261 2286
* 1626 1978
s 2288
= 562 2289
imp 2290 89
all 2291
imp 2292 89
v n17
* 1 2289
+ 2295 127
= 2294 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2293 2301
imp 2302 89
* 1626 1995
s 2304
= 665 2305
imp 2306 89
all 2307
imp 2308 89
* 1 2305
+ 2310 112
= 1971 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2309 2316
imp 2317 89
* 563 1978
s 2319
= 169 2320
imp 2321 89
all 2322
imp 2323 89
* 1 2320
+ 2325 17
= 2294 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 2324 2331
imp 2332 89
* 563 1995
s 2334
= 7 2335
imp 2336 89
all 2337
imp 2338 89
* 1 2335
+ 2340 5
= 1971 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2339 2346
imp 2347 89
imp 2348 2042
imp 2349 89
imp 2350 89
imp 2333 2351
imp 2352 89
imp 2353 89
imp 2318 2354
imp 2355 89
imp 2356 89
imp 2303 2357
imp 2358 89
imp 2359 89
imp 1970 2360
imp 2361 89
imp 2362 89
imp 1966 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
= 128 690
imp 2383 89
all 2384
imp 2385 89
* 561 955
s 2387
= 665 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 112
= 979 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
* 561 757
s 2402
= 7 2403
imp 2404 89
all 2405
imp 2406 89
* 1 2403
+ 2408 5
= 785 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2407 2414
imp 2415 89
= 17 0
imp 2417 192
imp 2418 89
imp 2419 89
= 1962 785
imp 2421 89
all 2422
imp 2423 89
= 1698 785
imp 2425 89
all 2426
imp 2427 89
* 1626 2294
s 2429
= 562 2430
imp 2431 89
all 2432
imp 2433 89
v n18
* 1 2430
+ 2436 127
= 2435 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2434 2442
imp 2443 89
= 665 1973
imp 2445 89
all 2446
imp 2447 89
+ 1979 112
= 1978 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2448 2454
imp 2455 89
* 563 2294
s 2457
= 169 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 17
= 2435 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
= 7 2006
imp 2472 89
all 2473
imp 2474 89
+ 2011 5
= 1978 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
= 690 2035
imp 2484 2039
imp 2485 89
imp 2486 89
imp 2483 2487
imp 2488 89
imp 2489 89
imp 2471 2490
imp 2491 89
imp 2492 89
imp 2456 2493
imp 2494 89
imp 2495 89
imp 2444 2496
imp 2497 89
imp 2498 89
imp 2428 2499
imp 2500 89
imp 2501 89
imp 2424 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2420 2522
imp 2416 2523
imp 2401 2524
imp 2386 2525
= 2206 757
imp 2527 89
all 2528
imp 2529 89
* 563 979
s 2531
= 169 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 17
= 1988 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
* 563 785
s 2546
= 7 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 5
= 955 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
= 1962 955
imp 2561 89
all 2562
imp 2563 89
= 1698 955
imp 2565 89
all 2566
imp 2567 89
* 1626 2435
s 2569
= 562 2570
imp 2571 89
all 2572
imp 2573 89
v n19
* 1 2570
+ 2576 127
= 2575 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2574 2582
imp 2583 89
= 665 2289
imp 2585 89
all 2586
imp 2587 89
+ 2295 112
= 2294 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
* 563 2435
s 2597
= 169 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 17
= 2575 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
= 7 2320
imp 2612 89
all 2613
imp 2614 89
+ 2325 5
= 2294 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 2042
imp 2624 89
imp 2625 89
imp 2611 2626
imp 2627 89
imp 2628 89
imp 2596 2629
imp 2630 89
imp 2631 89
imp 2584 2632
imp 2633 89
imp 2634 89
imp 2568 2635
imp 2636 89
imp 2637 89
imp 2564 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 1961 2658
imp 2560 2659
imp 2545 2660
imp 2530 2661
all 2662
= 113 785
imp 2664 89
all 2665
imp 2666 89
* 283 1988
s 2668
= 169 2669
imp 2670 89
all 2671
imp 2672 89
* 1 2669
+ 2674 17
= 1995 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2673 2680
imp 2681 89
= 7 974
imp 2683 89
all 2684
imp 2685 89
+ 980 5
= 979 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2686 2692
imp 2693 89
* 1626 2575
s 2695
= 562 2696
imp 2697 89
all 2698
imp 2699 89
v n20
* 1 2696
+ 2702 127
= 2701 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2700 2708
imp 2709 89
= 665 2430
imp 2711 89
all 2712
imp 2713 89
+ 2436 112
= 2435 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
* 563 2575
s 2723
= 169 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 17
= 2701 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
= 7 2458
imp 2738 89
all 2739
imp 2740 89
+ 2463 5
= 2435 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2741 2747
imp 2748 89
imp 2749 2042
imp 2750 89
imp 2751 89
imp 2737 2752
imp 2753 89
imp 2754 89
imp 2722 2755
imp 2756 89
imp 2757 89
imp 2710 2758
imp 2759 89
imp 2760 89
imp 1970 2761
imp 2762 89
imp 2763 89
imp 1966 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 1961 2784
imp 2694 2785
imp 2682 2786
imp 2667 2787
all 2788
all 2789
spec 2790 17 2135
spec 2663 5 2791
spec 2526 1 2792
mp 2221 2793 2135
mp 1489 2794 2135
mp 1501 2795 2135
mp 1961 2796 2135
= 112 17
= 127 112
= 364 127
= 512 364
= 519 512
= 690 1
+ 133 51
= 2804 1
+ 112 17
+ 2806 51
= 2807 1
= 1 519
refl 512
law 2810
subst 2809 512 2037 2135 2811
+ 113 51
= 2813 2035
= 1 17
= 2206 1988
imp 2816 89
all 2817
imp 2818 89
+ 512 1
= 2820 1995
imp 2821 89
all 2822
imp 2823 89
= 7 1973
imp 2825 89
all 2826
imp 2827 89
+ 1979 5
= 1978 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2828 2834
imp 2835 89
imp 2836 2202
imp 2722 2837
imp 2824 2838
+ 519 1
= 2840 1971
imp 2841 89
all 2842
imp 2843 89
s 519
* 2845 2435
s 2846
= 169 2847
imp 2848 89
all 2849
imp 2850 89
* 1 2847
+ 2852 17
= 2575 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2851 2858
imp 2859 89
* 2845 1978
s 2861
= 7 2862
imp 2863 89
all 2864
imp 2865 89
* 1 2862
+ 2867 5
= 2294 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2866 2873
imp 2874 89
imp 2875 104
imp 2860 2876
imp 2844 2877
all 2878
= 7 785
imp 2880 89
all 2881
imp 2882 89
= 113 1978
imp 2884 89
all 2885
imp 2886 89
* 283 2575
s 2888
= 169 2889
imp 2890 89
all 2891
imp 2892 89
* 1 2889
+ 2894 17
= 2701 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2893 2900
imp 2901 89
* 283 2294
s 2903
= 7 2904
imp 2905 89
all 2906
imp 2907 89
* 1 2904
+ 2909 5
= 2435 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
imp 2917 104
imp 2902 2918
imp 2887 2919
all 2920
all 2921
imp 2883 2922
spec 2923 127 2135
mp 1970 2924 2135
spec 2879 5 2925
spec 2839 1 2926
= 1698 1988
imp 2928 89
all 2929
imp 2930 89
= 2206 563
imp 2932 89
all 2933
imp 2934 89
= 2820 1626
imp 2936 89
all 2937
imp 2938 89
= 1962 5
imp 2940 89
all 2941
imp 2942 89
= 2820 5
imp 2944 89
all 2945
imp 2946 89
imp 2943 2947
imp 2939 2948
= 2840 17
imp 2950 89
all 2951
imp 2952 89
= 2840 5
imp 2954 89
all 2955
imp 2956 89
imp 108 2957
imp 2953 2958
all 2959
spec 125 127 2135
spec 2960 561 2961
spec 2949 979 2962
spec 102 127 2135
mp 2935 2963 2964
+ 757 1
= 2966 1988
imp 2967 89
all 2968
imp 2969 89
+ 785 1
= 2971 5
imp 2972 89
all 2973
imp 2974 89
imp 2975 2943
imp 2424 2976
+ 2845 1
= 2978 17
imp 2979 89
all 2980
imp 2981 89
= 2978 5
imp 2983 89
all 2984
imp 2985 89
imp 108 2986
imp 2982 2987
all 2988
spec 125 561 2135
spec 2989 690 2990
spec 2977 979 2991
mp 1970 2992 2135
mp 2970 2993 2135
mp 2931 2965 2994
mp 2819 2927 2995
mp 2333 2996 2135
mp 2348 2997 2135
refl 5
law 2999
subst 2815 5 1 2998 3000
refl 2037
law 3002
subst 2814 1 5 3001 3003
subst 2808 2037 512 2812 3004
+ 42 51
= 3006 2807
= 1 127
= 2820 1988
imp 3009 89
all 3010
imp 3011 89
= 2840 1995
imp 3013 89
all 3014
imp 3015 89
* 2845 2294
s 3017
= 1698 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 364
= 2435 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
* 2845 1971
s 3032
= 7 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 5
= 1978 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
= 127 1
imp 3046 3047
imp 3031 3048
imp 3016 3049
+ 690 1
= 3051 1971
imp 3052 89
all 3053
imp 3054 89
s 690
* 3056 2435
s 3057
= 169 3058
imp 3059 89
all 3060
imp 3061 89
* 1 3058
+ 3063 17
= 2575 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3062 3069
imp 3070 89
* 3056 1978
s 3072
= 7 3073
imp 3074 89
all 3075
imp 3076 89
* 1 3073
+ 3078 5
= 2294 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3077 3084
imp 3085 89
imp 3086 104
imp 3071 3087
imp 3055 3088
all 3089
spec 2923 364 2135
mp 1966 3091 2135
spec 3090 112 3092
spec 3050 17 3093
= 1962 1988
imp 3095 89
all 3096
imp 3097 89
= 2840 2845
imp 3099 89
all 3100
imp 3101 89
imp 2986 2957
imp 3102 3103
= 3051 17
imp 3105 89
all 3106
imp 3107 89
= 3051 5
imp 3109 89
all 3110
imp 3111 89
imp 108 3112
imp 3108 3113
all 3114
spec 125 364 2135
spec 3115 563 3116
spec 3104 979 3117
spec 102 364 2135
mp 2939 3118 3119
= 2978 785
imp 3121 89
all 3122
imp 3123 89
imp 2975 2986
imp 3124 3125
+ 3056 1
= 3127 17
imp 3128 89
all 3129
imp 3130 89
= 3127 5
imp 3132 89
all 3133
imp 3134 89
imp 108 3135
imp 3131 3136
all 3137
spec 125 563 2135
spec 3138 690 3139
spec 3126 979 3140
mp 1966 3141 2135
mp 2970 3142 2135
mp 3098 3120 3143
mp 3012 3094 3144
mp 2303 3145 2135
mp 2318 3146 2135
refl 112
law 3148
subst 3008 112 17 3147 3149
refl 1563
law 3151
subst 3007 17 112 3150 3152
subst 2805 1563 512 3005 3153
subst 2803 2035 512 3154 2135
intro 3155
mp 2038 2135 2135
intro 3157
intro 3158
mp 2040 2135 3159
intro 3160
dne 3161
mp 2038 3156 3162
intro 3163
mp 2036 2135 2135
intro 3165
intro 3166
mp 2040 2135 3167
intro 3168
dne 3169
mp 2036 3164 3170
intro 3171
mp 2041 2135 2135
intro 3173
intro 3174
mp 2349 2135 3175
intro 3176
dne 3177
mp 2041 3172 3178
intro 3179
mp 2348 2135 2135
intro 3181
intro 3182
mp 2349 2135 3183
intro 3184
dne 3185
mp 2348 3180 3186
intro 3187
mp 2350 2135 2135
intro 3189
intro 3190
mp 2352 2135 3191
intro 3192
dne 3193
mp 2350 3188 3194
intro 3195
mp 2333 2135 2135
intro 3197
intro 3198
mp 2352 2135 3199
intro 3200
dne 3201
mp 2333 3196 3202
intro 3203
mp 2353 2135 2135
intro 3205
intro 3206
mp 2355 2135 3207
intro 3208
dne 3209
mp 2353 3204 3210
intro 3211
mp 2318 2135 2135
intro 3213
intro 3214
mp 2355 2135 3215
intro 3216
dne 3217
mp 2318 3212 3218
intro 3219
mp 2356 2135 2135
intro 3221
intro 3222
mp 2358 2135 3223
intro 3224
dne 3225
mp 2356 3220 3226
intro 3227
mp 2303 2135 2135
intro 3229
intro 3230
mp 2358 2135 3231
intro 3232
dne 3233
mp 2303 3228 3234
intro 3235
mp 2359 2135 2135
intro 3237
intro 3238
mp 2361 2135 3239
intro 3240
dne 3241
mp 2359 3236 3242
intro 3243
mp 1970 2135 2135
intro 3245
intro 3246
mp 2361 2135 3247
intro 3248
dne 3249
mp 1970 3244 3250
intro 3251
mp 2362 2135 2135
intro 3253
intro 3254
mp 2364 2135 3255
intro 3256
dne 3257
mp 2362 3252 3258
intro 3259
mp 1966 2135 2135
intro 3261
intro 3262
mp 2364 2135 3263
intro 3264
dne 3265
mp 1966 3260 3266
intro 3267
mp 2365 3268 2135
mp 2802 2135 3269
intro 3270
gen 3271
mp 2367 2135 3272
intro 3273
dne 3274
mp 2801 2135 3275
intro 3276
gen 3277
mp 2370 2135 3278
intro 3279
dne 3280
mp 2800 2135 3281
intro 3282
gen 3283
mp 2373 2135 3284
intro 3285
dne 3286
mp 2799 2135 3287
intro 3288
gen 3289
mp 2376 2135 3290
intro 3291
dne 3292
mp 2798 2135 3293
intro 3294
gen 3295
mp 2379 2135 3296
intro 3297
dne 3298
mp 37 2135 3299
intro 3300
gen 3301
mp 2382 2797 3302
intro 3303
dne 3304
mp 104 2135 3305
intro 3306
= 1 5
mp 191 2135 2135
intro 3309
intro 3310
mp 1959 2135 3311
intro 3312
dne 3313
refl 1
law 3315
subst 3308 1 0 3314 3316
mp 1958 2135 2135
intro 3318
intro 3319
mp 1959 2135 3320
intro 3321
dne 3322
subst 2202 0 1 3317 3323
mp 104 2135 3324
intro 3325
mp 1961 3307 3326
intro 3327
dne 3328
intro 3329
intro 3330
intro 3331
gen 3332
gen 3333
intro 3334
= 7 127
imp 3336 89
all 3337
imp 3338 89
= 113 757
imp 3340 89
all 3341
imp 3342 89
* 283 979
s 3344
= 169 3345
imp 3346 89
all 3347
imp 3348 89
* 1 3345
+ 3350 17
= 1988 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3349 3356
imp 3357 89
= 7 1231
imp 3359 89
all 3360
imp 3361 89
+ 1236 5
= 955 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3362 3368
imp 3369 89
imp 3370 104
imp 3358 3371
imp 3343 3372
all 3373
all 3374
imp 3339 3375
spec 3376 1 2135
imp 121 186
imp 750 3378
spec 2275 5 2276
spec 3379 17 3380
mp 379 3381 2135
= 665 6
imp 3383 89
all 3384
imp 3385 89
imp 3386 121
spec 252 5 2135
spec 3387 17 3388
mp 586 3389 2135
mp 375 3382 3390
mp 423 3377 3391
intro 3392
gen 3393
mp 2245 3335 3394
intro 3395
gen 3396
intro 3397
gen 3398
mp 2254 2287 3399
mp 2229 2251 3400
spec 2217 17 3401
spec 2212 5 3402
spec 2205 1 3403
spec 92 17 2135
mp 2185 3404 3405
mp 1144 3406 2135
mp 624 3407 2135
intro 3408
intro 3409
intro 3410
gen 3411
gen 3412
gen 3413
gen 3414
gen 3415
gen 3416
gen 3417
mp 2092 2181 3418
intro 3419
= 665 1849
imp 3421 89
all 3422
imp 3423 89
+ 1854 112
= 757 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3424 3430
imp 3431 89
= 7 1849
imp 3433 89
all 3434
imp 3435 89
+ 1854 5
= 757 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3436 3442
imp 3443 89
imp 3444 2202
imp 3432 3445
= 7 1705
imp 3447 89
all 3448
imp 3449 89
+ 1710 5
= 785 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3450 3456
imp 3457 89
imp 3458 104
imp 1718 3459
all 3460
imp 1489 3371
all 3462
all 3463
= 979 462
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 460 3469
imp 3470 89
= 979 617
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 616 3476
imp 3477 89
imp 3478 104
imp 3471 3479
all 3480
all 3481
all 3482
spec 630 519 2135
spec 3483 512 3484
spec 3464 168 3485
spec 3461 5 3486
spec 3446 1 3487
* 561 785
s 3489
= 7 3490
imp 3491 89
all 3492
imp 3493 89
* 1 3490
+ 3495 5
= 955 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
imp 3503 3444
imp 1847 3504
spec 1937 17 2135
spec 3505 5 3506
mp 778 3507 2135
mp 1000 3508 2135
mp 838 3488 3509
* 561 512
s 3511
= 7 3512
imp 3513 89
all 3514
imp 3515 89
* 1 3512
+ 3517 5
= 519 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3516 3523
imp 3524 89
imp 3525 3444
imp 1847 3526
spec 1941 17 2135
spec 3527 1 3528
mp 778 3529 2135
mp 822 3530 2135
mp 1085 3510 3531
intro 3532
intro 3533
intro 3534
intro 3535
intro 3536
gen 3537
gen 3538
gen 3539
gen 3540
gen 3541
gen 3542
gen 3543
gen 3544
gen 3545
gen 3546
mp 1957 3420 3547
intro 3548
* 880 519
s 3550
= 7 3551
imp 3552 89
all 3553
imp 3554 89
* 1 3551
+ 3556 5
= 690 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3555 3562
imp 3563 89
imp 3564 89
all 3565
imp 766 89
all 3567
imp 3568 89
= 785 318
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 307 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
all 3579
spec 335 512 2135
spec 3580 364 3581
spec 3569 193 3582
all 1348
imp 699 89
all 3585
imp 3586 89
= 757 318
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 307 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
all 3597
spec 335 364 2135
spec 3598 127 3599
spec 3587 6 3600
= 665 1523
imp 3602 89
all 3603
imp 3604 89
+ 1528 112
= 785 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3605 3611
imp 3612 89
* 1504 519
s 3614
= 7 3615
imp 3616 89
all 3617
imp 3618 89
* 1 3615
+ 3620 5
= 690 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3619 3626
imp 3627 89
imp 2202 89
imp 3628 3629
imp 3613 3630
imp 1847 3631
* 1703 785
s 3633
= 169 3634
imp 3635 89
all 3636
imp 3637 89
* 1 3634
+ 3639 17
= 955 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3638 3645
imp 3646 89
* 1703 690
s 3648
= 7 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 5
= 757 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
imp 3662 187
imp 3647 3663
imp 1702 3664
all 3665
spec 1821 17 2135
spec 3666 5 3667
spec 3632 1 3668
= 17 112
imp 3670 89
= 112 1
imp 3672 89
= 562 5
imp 3674 89
all 3675
imp 3676 89
imp 3673 3677
imp 635 3678
spec 210 17 2135
spec 3679 112 3680
imp 132 89
= 2206 5
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
= 8 364
imp 3688 89
all 3689
imp 3690 89
imp 3687 3691
spec 206 112 2135
spec 3692 17 3693
mp 3682 3694 2135
mp 1664 3681 3695
= 1 112
refl 17
law 3698
subst 3697 17 112 2135 3699
mp 2798 2135 3700
intro 3701
mp 3671 3696 3702
mp 778 3669 3703
mp 1286 3704 2135
mp 1347 3705 2135
= 562 512
imp 3707 89
all 3708
imp 3709 89
imp 3628 2202
imp 3613 3711
imp 3710 3712
= 1698 519
imp 3714 89
all 3715
imp 3716 89
imp 3662 104
imp 3647 3718
imp 3717 3719
all 3720
spec 3721 5 2135
spec 3713 1 3722
mp 1229 3723 2135
mp 1286 3724 2135
mp 1347 3725 2135
mp 104 3706 3726
mp 89 2135 3727
intro 3728
gen 3729
mp 3584 3601 3730
intro 3731
dne 3732
mp 89 2135 3733
intro 3734
gen 3735
mp 3566 3583 3736
intro 3737
dne 3738
intro 3739
dne 3740
mp 104 2135 3741
intro 3742
all 1086
spec 3569 6 3582
imp 1877 89
all 3746
spec 3587 168 3600
= 562 112
imp 3749 89
all 3750
imp 3751 89
= 1698 127
imp 3753 89
all 3754
imp 3755 89
= 665 1705
imp 3757 89
all 3758
imp 3759 89
+ 1710 112
= 785 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3760 3766
imp 3767 89
imp 1733 3629
imp 3768 3769
imp 3756 3770
= 1962 364
imp 3772 89
all 3773
imp 3774 89
s 1626
* 3776 785
s 3777
= 169 3778
imp 3779 89
all 3780
imp 3781 89
* 1 3778
+ 3783 17
= 955 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3782 3789
imp 3790 89
* 3776 690
s 3792
= 7 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 5
= 757 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
imp 3806 187
imp 3791 3807
imp 3775 3808
all 3809
imp 972 1818
all 3811
all 3812
spec 3813 112 2135
spec 3810 5 3814
spec 3771 1 3815
imp 2798 89
imp 3047 89
= 1698 5
imp 3819 89
all 3820
imp 3821 89
imp 3818 3822
imp 3686 3823
spec 210 112 2135
spec 3824 17 3825
mp 132 3826 2135
mp 3817 3827 2135
mp 3752 3816 3828
mp 1862 3829 2135
mp 1877 3830 2135
imp 1733 2202
imp 3768 3832
imp 1702 3833
= 1962 519
imp 3835 89
all 3836
imp 3837 89
imp 3806 104
imp 3791 3839
imp 3838 3840
all 3841
spec 3842 5 2135
spec 3834 1 3843
imp 635 3822
imp 3756 3845
= 1962 17
imp 3847 89
all 3848
imp 3849 89
imp 108 2943
imp 3850 3851
all 3852
spec 125 283 2135
spec 3853 17 3854
spec 3846 127 3855
mp 3752 3856 3828
= 113 283
imp 3858 89
all 3859
imp 3860 89
= 128 561
imp 3862 89
all 3863
imp 3864 89
imp 3677 635
imp 3865 3866
= 2206 17
imp 3868 89
all 3869
imp 3870 89
imp 108 3686
imp 3871 3872
all 3873
spec 125 17 2135
spec 3874 168 3875
spec 3867 127 3876
spec 102 17 2135
mp 3861 3877 3878
mp 1229 3879 2135
mp 1361 3857 3880
mp 1847 3844 3881
mp 1862 3882 2135
mp 1877 3883 2135
mp 104 3831 3884
mp 89 2135 3885
intro 3886
gen 3887
mp 3747 3748 3888
intro 3889
dne 3890
mp 89 2135 3891
intro 3892
gen 3893
mp 3744 3745 3894
intro 3895
dne 3896
intro 3897
dne 3898
mp 104 2135 3899
intro 3900
mp 200 3743 3901
intro 3902
dne 3903
mp 104 2135 3904
intro 3905
mp 104 2135 2135
intro 3907
mp 187 3906 3908
intro 3909
dne 3910
intro 3911
intro 3912
intro 3913
intro 3914
intro 3915
intro 3916
gen 3917
gen 3918
gen 3919
gen 3920
gen 3921
gen 3922
gen 3923
mp 1904 3549 3924
intro 3925
imp 3308 89
spec 210 1 2135
spec 209 5 3928
imp 3628 264
imp 3613 3930
imp 3710 3931
imp 3662 204
imp 3647 3933
imp 3717 3934
all 3935
spec 1784 168 2135
spec 3936 5 3937
spec 3932 1 3938
imp 3686 3677
imp 1847 3940
= 1698 17
imp 3942 89
all 3943
imp 3944 89
imp 108 3822
imp 3945 3946
all 3947
spec 125 168 2135
spec 3948 112 3949
spec 3941 127 3950
mp 778 3951 2135
mp 1789 3952 2135
mp 1229 3939 3953
mp 1286 3954 2135
mp 1347 3955 2135
mp 204 3929 3956
mp 778 3669 2135
mp 1286 3958 2135
mp 1347 3959 2135
subst 3308 1 5 2135 3316
mp 104 3960 3961
intro 3962
mp 3927 3957 3963
intro 3964
intro 3965
intro 3966
intro 3967
intro 3968
intro 3969
gen 3970
gen 3971
gen 3972
gen 3973
gen 3974
gen 3975
gen 3976
gen 3977
gen 3978
mp 1837 3926 3979
intro 3980
imp 1877 2202
imp 3432 3982
imp 1847 3983
spec 1737 5 2135
spec 3984 1 3985
* 2845 785
s 3987
= 169 3988
imp 3989 89
all 3990
imp 3991 89
* 1 3988
+ 3993 17
= 955 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3992 3999
imp 4000 89
* 2845 690
s 4002
= 7 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 5
= 757 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
imp 4016 104
imp 4001 4017
all 4018
all 4019
imp 778 1818
all 4021
all 4022
all 4023
imp 1691 104
imp 1679 4025
imp 1477 4026
all 4027
all 4028
= 216 364
imp 4030 89
all 4031
imp 4032 89
= 7 364
imp 4034 89
all 4035
imp 4036 89
imp 4033 4037
imp 4029 4038
imp 4024 4039
imp 3691 4040
imp 4020 4041
= 169 2388
imp 4043 89
all 4044
imp 4045 89
+ 2393 17
= 979 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4046 4052
imp 4053 89
imp 2416 104
imp 4054 4055
all 4056
all 4057
* 823 979
s 4059
= 169 4060
imp 4061 89
all 4062
imp 4063 89
* 1 4060
+ 4065 17
= 1988 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4064 4071
imp 4072 89
= 7 1666
imp 4074 89
all 4075
imp 4076 89
+ 1671 5
= 955 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 4077 4083
imp 4084 89
imp 4085 187
imp 4073 4086
imp 778 4087
all 4088
all 4089
all 4090
imp 1816 104
imp 1804 4092
imp 778 4093
all 4094
all 4095
imp 4096 1615
imp 4091 4097
imp 204 4098
imp 4058 4099
all 4100
* 561 979
s 4102
= 169 4103
imp 4104 89
all 4105
imp 4106 89
* 1 4103
+ 4108 17
= 1988 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4107 4114
imp 4115 89
= 955 1466
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 1464 4121
imp 4122 89
imp 4123 104
imp 4116 4124
all 4125
all 4126
* 823 1988
s 4128
= 169 4129
imp 4130 89
all 4131
imp 4132 89
* 1 4129
+ 4134 17
= 1995 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4133 4140
imp 4141 89
= 979 1340
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 1339 4147
imp 4148 89
imp 4149 187
imp 4142 4150
imp 778 4151
all 4152
all 4153
all 4154
= 955 898
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 897 4160
imp 4161 89
imp 4162 104
imp 4073 4163
imp 778 4164
all 4165
all 4166
imp 4167 1615
imp 4155 4168
imp 204 4169
imp 4127 4170
all 4171
all 4172
* 561 1988
s 4174
= 169 4175
imp 4176 89
all 4177
imp 4178 89
* 1 4175
+ 4180 17
= 1995 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4179 4186
imp 4187 89
imp 4188 1611
all 4189
all 4190
* 823 1995
s 4192
= 169 4193
imp 4194 89
all 4195
imp 4196 89
* 1 4193
+ 4198 17
= 1971 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4197 4204
imp 4205 89
imp 4206 1582
imp 778 4207
all 4208
all 4209
all 4210
imp 4142 1588
imp 778 4212
all 4213
all 4214
imp 4215 1615
imp 4211 4216
imp 204 4217
imp 4191 4218
all 4219
all 4220
all 4221
= 1971 1451
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 1449 4227
imp 4228 89
imp 4229 1611
all 4230
all 4231
= 1978 1279
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 1277 4237
imp 4238 89
imp 4239 1582
imp 778 4240
all 4241
all 4242
all 4243
= 1971 831
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 829 4249
imp 4250 89
imp 4251 1588
imp 778 4252
all 4253
all 4254
imp 4255 1615
imp 4244 4256
imp 204 4257
imp 4232 4258
all 4259
all 4260
all 4261
all 4262
spec 1624 519 2135
spec 4263 512 4264
spec 4222 364 4265
spec 4173 127 4266
spec 4101 112 4267
spec 4042 17 4268
mp 1660 4269 2135
mp 1664 4270 2135
mp 1697 4271 2135
mp 1738 4272 2135
mp 359 4273 2135
mp 778 3986 4274
mp 838 4275 2135
mp 905 4276 2135
intro 4277
intro 4278
intro 4279
intro 4280
intro 4281
intro 4282
intro 4283
gen 4284
gen 4285
gen 4286
gen 4287
gen 4288
gen 4289
gen 4290
gen 4291
mp 1751 3981 4292
intro 4293
mp 204 3929 2135
= 17 193
imp 4296 89
all 4297
imp 1958 89
spec 198 5 2135
= 0 5
= 0 1
imp 4302 89
imp 229 4303
spec 189 0 2135
spec 4304 5 4305
mp 225 4306 2135
subst 2815 5 0 2135 3000
mp 4301 4307 4308
intro 4309
mp 4299 4300 4310
= 7 1445
imp 4312 89
all 4313
imp 4314 89
+ 1450 5
= 690 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4315 4321
imp 4322 89
imp 4323 89
all 4324
spec 3569 17 3582
imp 1125 89
all 4327
spec 3587 112 3600
= 283 1
subst 3008 112 127 2135 3149
= 1 364
refl 127
law 4333
subst 4332 127 168 2135 4334
subst 4330 127 112 4331 4335
spec 92 168 2135
subst 3677 168 112 4336 4337
mp 778 3669 4338
* 6 757
s 4340
= 665 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 112
= 785 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
subst 4354 127 168 2135 2135
mp 1286 4339 4355
* 6 519
s 4357
= 169 4358
imp 4359 89
all 4360
imp 4361 89
* 1 4358
+ 4363 17
= 690 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4362 4369
imp 4370 89
subst 4371 127 168 2135 2135
mp 1347 4356 4372
= 665 1628
imp 4374 89
all 4375
imp 4376 89
+ 1633 112
= 785 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4377 4383
imp 4384 89
imp 1656 2202
imp 4385 4386
spec 4019 5 2135
spec 4387 1 4388
mp 1110 4389 2135
mp 1125 4390 2135
mp 104 4373 4391
mp 89 2135 4392
intro 4393
gen 4394
mp 4328 4329 4395
intro 4396
dne 4397
mp 89 2135 4398
intro 4399
gen 4400
mp 4325 4326 4401
intro 4402
dne 4403
mp 89 2135 4404
intro 4405
gen 4406
mp 4298 4311 4407
intro 4408
dne 4409
intro 4410
mp 3927 4295 4411
intro 4412
intro 4413
intro 4414
intro 4415
intro 4416
gen 4417
gen 4418
gen 4419
gen 4420
gen 4421
gen 4422
mp 1625 4294 4423
intro 4424
imp 4303 229
imp 97 4426
spec 210 0 2135
spec 4427 1 4428
mp 97 4429 2280
* 51 690
s 4431
= 7 4432
imp 4433 89
all 4434
imp 4435 89
* 1 4432
+ 4437 5
= 757 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4436 4443
imp 4444 89
imp 4445 89
all 4446
imp 1221 89
all 4448
imp 4449 89
= 955 318
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 307 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
all 4460
spec 335 519 2135
spec 4461 512 4462
spec 4450 0 4463
= 216 0
imp 4465 89
all 4466
imp 4467 89
spec 181 0 2135
= 216 51
imp 4470 89
all 4471
imp 4472 89
imp 229 229
imp 4473 4474
imp 108 229
imp 225 4476
all 4477
spec 125 51 2135
spec 4478 51 4479
spec 4475 0 4480
spec 220 0 2135
mp 4473 4481 4482
* 880 127
s 4484
= 216 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 0
= 364 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
* 880 512
s 4499
= 867 4500
imp 4501 89
all 4502
imp 4503 89
* 1 4500
+ 4505 51
= 519 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4504 4511
imp 4512 89
= 867 825
imp 4514 89
all 4515
imp 4516 89
+ 830 51
= 690 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
= 51 1
imp 905 4526
imp 4525 4527
imp 778 4528
spec 1881 51 2135
spec 4529 0 4530
subst 3339 0 5 4308 2135
mp 750 4531 4532
* 839 519
s 4534
= 867 4535
imp 4536 89
all 4537
imp 4538 89
* 1 4535
+ 4540 51
= 690 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4539 4546
imp 4547 89
* 866 512
s 4549
= 867 4550
imp 4551 89
all 4552
imp 4553 89
* 1 4550
+ 4555 51
= 519 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4554 4561
imp 4562 89
* 866 127
s 4564
= 216 4565
imp 4566 89
all 4567
imp 4568 89
* 1 4565
+ 4570 0
= 364 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4569 4576
imp 4577 89
imp 4578 89
imp 4563 4579
= 867 4432
imp 4581 89
all 4582
imp 4583 89
+ 4437 51
= 757 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4584 4590
imp 4591 89
* 51 757
s 4593
= 867 4594
imp 4595 89
all 4596
imp 4597 89
* 1 4594
+ 4599 51
= 785 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4598 4605
imp 4606 89
= 216 1369
imp 4608 89
all 4609
imp 4610 89
+ 1374 0
= 690 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4611 4617
imp 4618 89
= 7 1174
imp 4620 89
all 4621
imp 4622 89
+ 1179 5
= 512 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4623 4629
imp 4630 89
* 866 519
s 4632
= 867 4633
imp 4634 89
all 4635
imp 4636 89
* 1 4633
+ 4638 51
= 690 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4637 4644
imp 4645 89
* 866 364
s 4647
= 7 4648
imp 4649 89
all 4650
imp 4651 89
* 1 4648
+ 4653 5
= 512 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4652 4659
imp 4660 89
imp 4661 89
imp 4646 4662
imp 4663 89
imp 4631 4664
imp 4619 4665
imp 4607 4666
imp 359 4667
* 51 785
s 4669
= 867 4670
imp 4671 89
all 4672
imp 4673 89
* 1 4670
+ 4675 51
= 955 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4674 4681
imp 4682 89
= 169 4432
imp 4684 89
all 4685
imp 4686 89
+ 4437 17
= 757 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
= 7 935
imp 4696 89
all 4697
imp 4698 89
+ 940 5
= 519 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4699 4705
imp 4706 89
* 866 690
s 4708
= 881 4709
imp 4710 89
all 4711
imp 4712 89
* 1 4709
+ 4714 168
= 757 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
= 7 4550
imp 4723 89
all 4724
imp 4725 89
+ 4555 5
= 519 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4726 4732
imp 4733 89
imp 4734 89
imp 4722 4735
imp 4736 89
imp 4707 4737
imp 4695 4738
imp 4683 4739
imp 4033 4740
all 4741
spec 1094 0 2135
spec 4742 0 4743
spec 4668 0 4744
mp 493 4745 2135
= 7 4594
imp 4747 89
all 4748
imp 4749 89
+ 4599 5
= 785 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 4750 4756
imp 4757 89
imp 1919 770
imp 683 4759
all 4760
all 4761
= 216 3345
imp 4763 89
all 4764
imp 4765 89
+ 3350 0
= 1988 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
= 840 1273
imp 4775 89
all 4776
imp 4777 89
+ 1278 6
= 757 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4778 4784
imp 4785 89
imp 4786 89
imp 1679 4787
imp 4788 89
imp 1501 4789
imp 1489 4790
imp 4774 4791
imp 1477 4792
all 4793
all 4794
all 4795
= 867 3345
imp 4797 89
all 4798
imp 4799 89
+ 3350 51
= 1988 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4800 4806
imp 4807 89
= 881 1666
imp 4809 89
all 4810
imp 4811 89
+ 1671 168
= 955 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4812 4818
imp 4819 89
imp 1691 89
imp 4820 4821
imp 4822 89
imp 1501 4823
imp 1489 4824
imp 4808 4825
imp 1477 4826
all 4827
all 4828
all 4829
imp 1501 204
imp 1489 4831
imp 2221 4832
all 4833
all 4834
all 4835
imp 4758 1383
imp 359 4837
imp 4836 4838
imp 4830 4839
imp 4796 4840
imp 4762 4841
imp 1187 4842
imp 4619 4843
= 216 4432
imp 4845 89
all 4846
imp 4847 89
+ 4437 0
= 757 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4848 4854
imp 4855 89
* 168 979
s 4857
= 7 4858
imp 4859 89
all 4860
imp 4861 89
* 1 4858
+ 4863 5
= 1988 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4862 4869
imp 4870 89
imp 4871 770
imp 1206 4872
all 4873
all 4874
= 216 2669
imp 4876 89
all 4877
imp 4878 89
+ 2674 0
= 1995 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4886 89
= 840 1014
imp 4888 89
all 4889
imp 4890 89
+ 1019 6
= 785 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4891 4897
imp 4898 89
imp 4899 89
imp 1804 4900
imp 4901 89
imp 1779 4902
imp 1767 4903
imp 4887 4904
imp 1229 4905
all 4906
all 4907
all 4908
= 867 2669
imp 4910 89
all 4911
imp 4912 89
+ 2674 51
= 1995 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4913 4919
imp 4920 89
= 881 1791
imp 4922 89
all 4923
imp 4924 89
+ 1796 168
= 979 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4925 4931
imp 4932 89
imp 1816 89
imp 4933 4934
imp 4935 89
imp 1779 4936
imp 1767 4937
imp 4921 4938
imp 1229 4939
all 4940
all 4941
all 4942
imp 1361 1781
all 4944
all 4945
all 4946
= 7 4670
imp 4948 89
all 4949
imp 4950 89
+ 4675 5
= 955 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4951 4957
imp 4958 89
imp 4959 1383
imp 225 4960
imp 4947 4961
imp 4943 4962
imp 4909 4963
imp 4875 4964
imp 948 4965
imp 4856 4966
all 4967
= 216 4594
imp 4969 89
all 4970
imp 4971 89
+ 4599 0
= 785 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
= 690 1195
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 1193 4985
imp 4986 89
* 168 1988
s 4988
= 7 4989
imp 4990 89
all 4991
imp 4992 89
* 1 4989
+ 4994 5
= 1995 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4993 5000
imp 5001 89
imp 5002 770
imp 1206 5003
all 5004
all 5005
* 283 1995
s 5007
= 216 5008
imp 5009 89
all 5010
imp 5011 89
* 1 5008
+ 5013 0
= 1971 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5012 5019
imp 5020 89
= 955 1264
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 1263 5026
imp 5027 89
= 955 1294
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 1292 5033
imp 5034 89
imp 5035 89
imp 4073 5036
imp 5037 89
imp 5028 5038
imp 3358 5039
imp 5021 5040
imp 1229 5041
all 5042
all 5043
all 5044
= 867 5008
imp 5046 89
all 5047
imp 5048 89
+ 5013 51
= 1971 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5049 5055
imp 5056 89
= 881 4060
imp 5058 89
all 5059
imp 5060 89
+ 4065 168
= 1988 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5061 5067
imp 5068 89
= 955 1340
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 1339 5074
imp 5075 89
imp 5076 89
imp 5069 5077
imp 5078 89
imp 5028 5079
imp 3358 5080
imp 5057 5081
imp 1229 5082
all 5083
all 5084
all 5085
imp 5028 204
imp 3358 5087
imp 1361 5088
all 5089
all 5090
all 5091
* 51 955
s 5093
= 7 5094
imp 5095 89
all 5096
imp 5097 89
* 1 5094
+ 5099 5
= 979 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5098 5105
imp 5106 89
imp 5107 1383
imp 225 5108
imp 5092 5109
imp 5086 5110
imp 5045 5111
imp 5006 5112
imp 4987 5113
imp 4980 5114
all 5115
all 5116
= 216 4670
imp 5118 89
all 5119
imp 5120 89
+ 4675 0
= 955 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
* 168 1995
s 5130
= 7 5131
imp 5132 89
all 5133
imp 5134 89
* 1 5131
+ 5136 5
= 1971 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 5135 5142
imp 5143 89
imp 5144 770
imp 1206 5145
all 5146
all 5147
* 283 1971
s 5149
= 216 5150
imp 5151 89
all 5152
imp 5153 89
* 1 5150
+ 5155 0
= 1978 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5154 5161
imp 5162 89
imp 4142 1302
imp 5164 89
imp 1271 5165
imp 2682 5166
imp 5163 5167
imp 1229 5168
all 5169
all 5170
all 5171
= 867 5150
imp 5173 89
all 5174
imp 5175 89
+ 5155 51
= 1978 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5176 5182
imp 5183 89
= 881 4129
imp 5185 89
all 5186
imp 5187 89
+ 4134 168
= 1995 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
imp 5196 1348
imp 5197 89
imp 1271 5198
imp 2682 5199
imp 5184 5200
imp 1229 5201
all 5202
all 5203
all 5204
imp 2682 1362
imp 1361 5206
all 5207
all 5208
all 5209
* 51 979
s 5211
= 7 5212
imp 5213 89
all 5214
imp 5215 89
* 1 5212
+ 5217 5
= 1988 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 5216 5223
imp 5224 89
imp 5225 1383
imp 225 5226
imp 5210 5227
imp 5205 5228
imp 5172 5229
imp 5148 5230
imp 1202 5231
imp 5129 5232
all 5233
all 5234
all 5235
= 979 1180
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 1178 5241
imp 5242 89
* 168 1971
s 5244
= 7 5245
imp 5246 89
all 5247
imp 5248 89
* 1 5245
+ 5250 5
= 1978 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5249 5256
imp 5257 89
imp 5258 770
imp 1206 5259
all 5260
all 5261
* 283 1978
s 5263
= 216 5264
imp 5265 89
all 5266
imp 5267 89
* 1 5264
+ 5269 0
= 2294 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 5268 5275
imp 5276 89
= 1971 1252
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 1250 5282
imp 5283 89
= 1971 1279
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 1277 5289
imp 5290 89
imp 5291 1302
imp 5292 89
imp 1271 5293
imp 5284 5294
imp 5277 5295
imp 1229 5296
all 5297
all 5298
all 5299
= 867 5264
imp 5301 89
all 5302
imp 5303 89
+ 5269 51
= 2294 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5304 5310
imp 5311 89
= 1971 1328
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 1327 5317
imp 5318 89
imp 5319 1348
imp 5320 89
imp 1271 5321
imp 5284 5322
imp 5312 5323
imp 1229 5324
all 5325
all 5326
all 5327
imp 5284 1362
imp 1361 5329
all 5330
all 5331
all 5332
* 51 1988
s 5334
= 7 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 5
= 1995 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
imp 5348 1383
imp 225 5349
imp 5333 5350
imp 5328 5351
imp 5300 5352
imp 5262 5353
imp 1202 5354
imp 5243 5355
all 5356
all 5357
all 5358
all 5359
* 168 1978
s 5361
= 7 5362
imp 5363 89
all 5364
imp 5365 89
* 1 5362
+ 5367 5
= 2294 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5366 5373
imp 5374 89
imp 5375 770
imp 1206 5376
all 5377
all 5378
= 216 2904
imp 5380 89
all 5381
imp 5382 89
+ 2909 0
= 2435 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
imp 5391 1306
imp 1229 5392
all 5393
all 5394
all 5395
= 867 2904
imp 5397 89
all 5398
imp 5399 89
+ 2909 51
= 2435 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5400 5406
imp 5407 89
imp 5408 1352
imp 1229 5409
all 5410
all 5411
all 5412
* 51 1995
s 5414
= 7 5415
imp 5416 89
all 5417
imp 5418 89
* 1 5415
+ 5420 5
= 1971 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 5419 5426
imp 5427 89
imp 5428 1383
imp 225 5429
imp 1367 5430
imp 5413 5431
imp 5396 5432
imp 5379 5433
imp 1202 5434
imp 1187 5435
all 5436
all 5437
all 5438
all 5439
all 5440
= 2435 1214
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 1212 5446
imp 5447 89
imp 5448 770
imp 1206 5449
all 5450
all 5451
= 2575 1237
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 1235 5457
imp 5458 89
imp 5459 1306
imp 1229 5460
all 5461
all 5462
all 5463
= 2575 1316
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 1315 5469
imp 5470 89
imp 5471 1352
imp 1229 5472
all 5473
all 5474
all 5475
= 1978 1375
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 1373 5481
imp 5482 89
imp 5483 1383
imp 225 5484
imp 1367 5485
imp 5476 5486
imp 5464 5487
imp 5452 5488
imp 1202 5489
imp 1187 5490
all 5491
all 5492
all 5493
all 5494
all 5495
all 5496
spec 1398 690 2135
spec 5497 519 5498
spec 5441 512 5499
spec 5360 364 5500
spec 5236 127 5501
spec 5117 112 5502
spec 4968 17 5503
spec 4844 1 5504
mp 948 5505 2135
mp 731 5506 2135
mp 968 5507 2135
mp 1049 5508 2135
mp 1095 5509 2135
mp 1409 5510 2135
mp 493 5511 2135
mp 4445 5512 2135
subst 4758 1 51 5513 2135
mp 4592 4746 5514
mp 948 5515 2135
mp 731 5516 2135
mp 4563 2135 2135
intro 5518
intro 5519
mp 4580 5517 5520
intro 5521
dne 5522
subst 4548 0 5 4308 5523
mp 4513 4533 5524
* 839 364
s 5526
= 216 5527
imp 5528 89
all 5529
imp 5530 89
* 1 5527
+ 5532 0
= 512 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5531 5538
imp 5539 89
mp 4578 2135 2135
intro 5541
intro 5542
mp 4580 5517 5543
intro 5544
dne 5545
subst 5540 0 5 4308 5546
mp 4498 5525 5547
spec 92 51 2135
subst 229 51 0 5548 5549
mp 4468 4483 5550
mp 4468 4469 5551
mp 89 2135 5552
intro 5553
gen 5554
mp 4447 4464 5555
intro 5556
dne 5557
intro 5558
refl 0
law 5560
subst 191 0 1 2135 5561
mp 191 5559 5562
intro 5563
mp 4303 4430 5564
intro 5565
intro 5566
intro 5567
intro 5568
intro 5569
intro 5570
intro 5571
intro 5572
intro 5573
intro 5574
gen 5575
gen 5576
gen 5577
gen 5578
gen 5579
gen 5580
gen 5581
gen 5582
mp 1610 4425 5583
intro 5584
spec 214 1 2135
spec 213 0 5586
mp 1579 5587 2135
mp 97 5588 2280
intro 5589
gen 5590
mp 1581 5585 5591
intro 5592
+ 168 5
= 5594 1563
= 665 2807
imp 5596 89
spec 5597 5 2135
+ 283 17
= 5599 1
+ 5 17
+ 51 5601
= 1 2807
+ 5601 51
+ 17 112
+ 5605 51
= 5606 1
+ 51 17
+ 5 5608
+ 17 216
+ 51 25
= 5610 5611
+ 112 8
+ 5 113
= 5613 5614
all 5615
spec 34 5 2135
spec 5616 51 5617
spec 5612 17 5618
+ 17 51
+ 5 5620
+ 112 51
+ 17 5622
= 5623 25
+ 1 112
= 113 5625
spec 15 17 2135
spec 5626 51 5627
refl 5621
law 5629
subst 5624 5620 5608 5628 5630
+ 5605 1
+ 17 113
= 5632 5633
= 159 5613
all 5635
spec 23 5 2135
spec 5636 17 5637
spec 5634 51 5638
subst 5607 5621 5609 5631 5639
subst 5607 5609 5602 5619 5640
+ 1 51
= 2807 5642
spec 5626 5 5627
subst 5643 18 5601 5644 3152
subst 2808 5604 5602 5641 5645
subst 5603 1563 5602 5646 3152
+ 5608 5
+ 51 112
+ 5649 17
= 5650 1
+ 51 18
+ 51 2806
= 5653 216
refl 5652
law 5655
subst 5654 18 5601 5644 5656
+ 5649 1
+ 51 113
= 5658 5659
+ 51 5
+ 5661 1
+ 51 8
= 5662 5663
all 5664
spec 23 51 2135
spec 5665 17 5666
spec 5660 5 5667
subst 5651 5652 5602 5657 5668
= 5599 42
= 1 5622
= 5622 1
+ 17 0
s 5673
+ 112 0
s 5675
= 5676 193
add0 17
law 5678
refl 5674
law 5680
subst 5677 5673 17 5679 5681
addS 17 0
law 5683
subst 5672 5674 168 5682 5684
refl 5620
law 5686
subst 5671 5620 168 5685 5687
subst 4330 5620 5608 5628 5688
refl 5594
law 5690
subst 5670 168 5608 5689 5691
subst 5600 5648 5602 5669 5692
subst 5600 5602 1563 5647 5693
mp 5595 5598 5694
intro 5695
subst 3677 1563 1 2135 5696
mp 1568 2135 5697
+ 6 17
= 5699 1563
= 169 2807
imp 5701 89
spec 5702 17 2135
+ 168 112
= 5704 1
+ 5661 17
+ 5608 1
= 5707 5611
spec 5665 5 5666
spec 5708 17 5709
= 5704 5625
= 168 1
+ 5 51
= 25 42
spec 15 5 2135
spec 5714 51 5715
= 1 5620
= 5620 1
+ 5 0
s 5719
= 5674 193
add0 5
law 5722
refl 5720
law 5724
subst 5721 5719 5 5723 5725
addS 5 0
law 5727
subst 5718 5720 6 5726 5728
refl 5713
law 5730
subst 5717 5713 6 5729 5731
subst 5712 5713 5661 5716 5732
refl 5699
law 5734
subst 5711 6 5661 5733 5735
subst 5705 5706 5602 5710 5736
subst 5705 5602 1563 5647 5737
mp 5700 5703 5738
intro 5739
subst 1568 1563 1 2135 5740
mp 186 5698 5741
intro 5742
intro 5743
gen 5744
gen 5745
gen 5746
mp 1575 5593 5747
intro 5748
= 5 2206
imp 1501 5750
imp 1489 5751
all 5752
all 5753
imp 3691 5754
all 5755
= 665 1097
imp 5757 89
all 5758
imp 5759 89
+ 1102 112
= 757 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5760 5766
imp 5767 89
= 17 113
imp 1125 5769
imp 5768 5770
= 5 128
imp 1656 5772
imp 1641 5773
all 5774
spec 5755 112 2135
spec 92 112 2135
mp 2189 5776 5777
spec 5775 5 5778
spec 5771 1 5779
mp 1458 5780 2135
mp 1473 5781 2135
intro 5782
imp 1691 5750
imp 1679 5784
all 5785
all 5786
imp 4037 5787
imp 5755 5788
all 5789
= 2 127
imp 5791 89
all 5792
imp 5793 89
= 169 4594
imp 5795 89
all 5796
imp 5797 89
+ 4599 17
= 785 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5798 5804
imp 5805 89
imp 1382 5772
imp 5806 5807
all 5808
all 5809
imp 5794 5810
ind 5755
= 364 1
+ 127 0
+ 364 0
= 5815 2206
imp 4445 104
imp 4695 5817
imp 4758 104
imp 5806 5819
all 5820
spec 3464 0 3485
spec 5821 1 5822
spec 5818 0 5823
mp 1382 5824 2135
mp 4619 5825 2135
subst 3308 1 0 5826 3316
refl 5814
law 5828
subst 5816 0 1 5827 5829
= 1 5815
add0 127
law 5832
subst 5831 5814 127 5833 5829
subst 5813 5814 128 5830 5834
= 1698 4594
imp 5836 89
all 5837
imp 5838 89
+ 4599 364
= 785 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5839 5845
imp 5846 89
= 665 4670
imp 5848 89
all 5849
imp 5850 89
+ 4675 112
= 955 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5851 5857
imp 5858 89
imp 4959 2202
imp 5859 5860
= 169 5094
imp 5862 89
all 5863
imp 5864 89
+ 5099 17
= 979 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5865 5871
imp 5872 89
imp 5107 104
imp 5873 5874
all 5875
= 7 3345
imp 5877 89
all 5878
imp 5879 89
+ 3350 5
= 1988 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5880 5886
imp 5887 89
imp 5888 104
imp 3358 5889
all 5890
all 5891
= 1995 462
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 460 5897
imp 5898 89
= 1995 617
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 616 5904
imp 5905 89
imp 5906 104
imp 5899 5907
all 5908
all 5909
all 5910
spec 630 757 2135
spec 5911 690 5912
spec 5892 0 5913
spec 5876 5 5914
spec 5861 127 5915
mp 5806 5916 2135
mp 5847 5917 2135
subst 2202 127 128 5835 5918
intro 5919
intro 5920
gen 5921
gen 5922
intro 5923
mp 5811 5812 5924
= 7 2388
imp 5926 89
all 5927
imp 5928 89
+ 2393 5
= 979 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5929 5935
imp 5936 89
imp 5937 89
all 5938
imp 4871 89
all 5940
imp 5941 89
= 1995 318
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 307 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
all 5952
spec 335 785 2135
spec 5953 757 5954
spec 5942 17 5955
+ 512 5
= 17 5957
imp 2560 89
all 5959
imp 1919 89
all 5961
imp 5962 89
= 1988 318
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 307 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
all 5973
spec 335 757 2135
spec 5974 690 5975
spec 5963 112 5976
+ 519 17
= 112 5978
* 3776 1988
s 5980
= 1503 5981
imp 5982 89
all 5983
imp 5984 89
* 1 5981
+ 5986 135
= 1995 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5985 5992
imp 5993 89
* 3776 955
s 5995
= 1521 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 18
= 979 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
imp 6009 89
imp 5994 6010
imp 6011 89
imp 6012 89
all 6013
* 1626 955
s 6015
= 7 6016
imp 6017 89
all 6018
imp 6019 89
* 1 6016
+ 6021 5
= 979 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6020 6027
imp 6028 89
+ 127 5
s 6030
+ 6031 1
s 2845
* 6033 1995
s 6034
= 6032 6035
imp 6036 89
all 6037
imp 6038 89
* 1 6035
+ 6040 6030
= 1971 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6039 6046
imp 6047 89
* 6033 979
s 6049
= 1521 6050
imp 6051 89
all 6052
imp 6053 89
* 1 6050
+ 6055 18
= 1988 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6054 6061
imp 6062 89
imp 6063 89
imp 6048 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6029 6069
imp 2004 6070
imp 2424 6071
= 2978 955
imp 6073 89
all 6074
imp 6075 89
* 2845 1995
s 6077
= 169 6078
imp 6079 89
all 6080
imp 6081 89
* 1 6078
+ 6083 17
= 1971 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6082 6089
imp 6090 89
* 2845 979
s 6092
= 7 6093
imp 6094 89
all 6095
imp 6096 89
* 1 6093
+ 6098 5
= 1988 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6097 6104
imp 6105 89
s 3056
* 6107 1971
s 6108
= 1503 6109
imp 6110 89
all 6111
imp 6112 89
* 1 6109
+ 6114 135
= 1978 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6113 6120
imp 6121 89
* 6107 1988
s 6123
= 1521 6124
imp 6125 89
all 6126
imp 6127 89
* 1 6124
+ 6129 18
= 1995 6130
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 6128 6135
imp 6136 89
imp 6137 89
imp 6122 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6106 6143
imp 6091 6144
imp 6076 6145
all 6146
= 665 979
imp 6148 89
all 6149
imp 6150 89
= 169 5150
imp 6152 89
all 6153
imp 6154 89
+ 5155 17
= 1978 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6155 6161
imp 6162 89
= 7 2669
imp 6164 89
all 6165
imp 6166 89
+ 2674 5
= 1995 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6167 6173
imp 6174 89
* 1504 1978
s 6176
= 1503 6177
imp 6178 89
all 6179
imp 6180 89
* 1 6177
+ 6182 135
= 2294 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6181 6188
imp 6189 89
* 1504 1995
s 6191
= 1521 6192
imp 6193 89
all 6194
imp 6195 89
* 1 6192
+ 6197 18
= 1971 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6196 6203
imp 6204 89
imp 6205 89
imp 6190 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6175 6211
imp 6163 6212
imp 6151 6213
all 6214
all 6215
spec 6216 127 2135
spec 6147 5 6217
spec 6072 1 6218
mp 1970 6219 2135
mp 2545 6220 2135
mp 2560 6221 2135
+ 690 112
= 127 6223
= 135 1
+ 690 5
+ 6226 1
+ 757 17
+ 6228 5
= 6229 1
+ 690 8
+ 757 127
= 2966 6232
= 1 18
= 562 5996
imp 6235 89
all 6236
imp 6237 89
+ 6001 127
= 979 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6238 6244
imp 6245 89
s 2806
+ 6247 1
= 6248 6050
imp 6249 89
all 6250
imp 6251 89
+ 6055 2806
= 1988 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6252 6258
imp 6259 89
= 7 6050
imp 6261 89
all 6262
imp 6263 89
+ 6055 5
= 1988 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6264 6270
imp 6271 89
= 18 1
imp 6272 6273
imp 6260 6274
= 169 6124
imp 6276 89
all 6277
imp 6278 89
+ 6129 17
= 1995 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6279 6285
imp 6286 89
= 7 6124
imp 6288 89
all 6289
imp 6290 89
+ 6129 5
= 1995 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6291 6297
imp 6298 89
imp 6299 104
imp 6287 6300
all 6301
= 169 5008
imp 6303 89
all 6304
imp 6305 89
+ 5013 17
= 1971 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6306 6312
imp 6313 89
= 7 5008
imp 6315 89
all 6316
imp 6317 89
+ 5013 5
= 1971 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6318 6324
imp 6325 89
imp 6326 104
imp 6314 6327
all 6328
all 6329
= 1978 462
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 460 6335
imp 6336 89
= 1978 617
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 616 6342
imp 6343 89
imp 6344 104
imp 6337 6345
all 6346
all 6347
all 6348
spec 630 955 2135
spec 6349 785 6350
spec 6330 563 6351
spec 6302 8 6352
spec 6275 112 6353
mp 6009 6354 2135
mp 6246 6355 2135
refl 8
law 6357
subst 6234 8 112 6356 6358
refl 6223
law 6360
subst 6233 112 8 6359 6361
+ 5 690
+ 1 6363
+ 757 18
= 1 6365
= 6365 1
+ 690 13
+ 757 5601
= 6369 1
+ 1 6226
+ 5 6228
= 6372 8
+ 1 757
= 2966 6374
spec 15 690 2135
spec 6375 5 6376
refl 6371
law 6378
subst 6373 6226 6363 6377 6379
+ 757 8
+ 5 2966
= 6381 6382
+ 785 8
+ 5 2971
= 6384 6385
all 6386
spec 34 690 2135
spec 6387 1 6388
spec 6383 5 6389
subst 6370 6371 6364 6380 6390
= 6365 2966
spec 5714 1 5715
refl 6231
law 6394
subst 6392 8 13 6393 6395
subst 6367 6368 6364 6391 6396
subst 6366 6231 6364 6397 6395
+ 6363 1
+ 17 757
+ 6400 5
= 6401 1
+ 1 690
+ 5 6403
spec 5616 1 5617
spec 32 690 6405
+ 5 3051
+ 757 5
+ 17 6408
= 6409 25
spec 6375 1 6376
refl 6407
law 6412
subst 6410 3051 6403 6411 6413
+ 6400 1
+ 17 2966
= 6415 6416
spec 5636 690 5637
spec 6417 1 6418
subst 6402 6407 6404 6414 6419
subst 6402 6404 6364 6406 6420
= 6229 13
refl 6227
law 6423
subst 6422 6226 6363 6377 6424
subst 6230 6399 6364 6421 6425
subst 6230 6364 6231 6398 6426
subst 6230 6231 6223 6362 6427
= 13 6229
= 169 6016
imp 6430 89
all 6431
imp 6432 89
+ 6021 17
= 979 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6433 6439
imp 6440 89
= 562 6078
imp 6442 89
all 6443
imp 6444 89
+ 6083 127
= 1971 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6445 6451
imp 6452 89
= 112 2966
imp 6106 6454
imp 6453 6455
* 3056 1971
s 6457
= 169 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 17
= 1978 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
* 3056 1988
s 6472
= 7 6473
imp 6474 89
all 6475
imp 6476 89
* 1 6473
+ 6478 5
= 1995 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6477 6484
imp 6485 89
= 5 2971
imp 6486 6487
imp 6471 6488
all 6489
= 2820 785
imp 6491 89
all 6492
imp 6493 89
spec 3104 757 3117
mp 2939 6495 3119
mp 2424 6496 2135
mp 6494 2135 6497
spec 6490 17 6498
spec 6456 5 6499
mp 2004 6500 2135
mp 6441 6501 2135
subst 3697 17 6226 6502 3699
subst 6429 6226 17 6503 6424
subst 6225 6227 6223 6428 6504
= 1698 5981
imp 6506 89
all 6507
imp 6508 89
+ 5986 364
= 1995 6510
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6509 6515
imp 6516 89
= 1962 6035
imp 6518 89
all 6519
imp 6520 89
+ 6040 512
= 1971 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 6521 6527
imp 6528 89
= 7 6035
imp 6530 89
all 6531
imp 6532 89
+ 6040 5
= 1971 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6533 6539
imp 6540 89
imp 6541 5813
imp 6529 6542
= 169 6109
imp 6544 89
all 6545
imp 6546 89
+ 6114 17
= 1978 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6547 6553
imp 6554 89
= 7 6109
imp 6556 89
all 6557
imp 6558 89
+ 6114 5
= 1978 6560
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 6559 6565
imp 6566 89
imp 6567 104
imp 6555 6568
all 6569
= 169 5264
imp 6571 89
all 6572
imp 6573 89
+ 5269 17
= 2294 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6574 6580
imp 6581 89
= 7 5264
imp 6583 89
all 6584
imp 6585 89
+ 5269 5
= 2294 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6586 6592
imp 6593 89
imp 6594 104
imp 6582 6595
all 6596
all 6597
= 2435 462
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 460 6603
imp 6604 89
= 2435 617
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 616 6610
imp 6611 89
imp 6612 104
imp 6605 6613
all 6614
all 6615
all 6616
spec 630 1988 2135
spec 6617 979 6618
spec 6598 563 6619
spec 6570 127 6620
spec 6543 25 6621
mp 6517 6622 2135
mp 5994 6623 2135
subst 5813 25 6223 6505 6624
intro 6625
mp 6009 2135 2135
intro 6627
intro 6628
mp 6011 2135 6629
intro 6630
dne 6631
mp 6009 6626 6632
intro 6633
mp 5994 2135 2135
intro 6635
intro 6636
mp 6011 2135 6637
intro 6638
dne 6639
mp 5994 6634 6640
intro 6641
mp 6012 6642 2135
mp 6224 2135 6643
intro 6644
gen 6645
mp 6014 6222 6646
intro 6647
dne 6648
mp 5979 2135 6649
intro 6650
gen 6651
mp 5960 5977 6652
intro 6653
dne 6654
mp 5958 2135 6655
intro 6656
gen 6657
mp 5939 5956 6658
intro 6659
dne 6660
intro 6661
intro 6662
gen 6663
gen 6664
intro 6665
intro 6666
gen 6667
mp 5790 5925 6668
mp 5756 5783 6669
intro 6670
intro 6671
intro 6672
intro 6673
intro 6674
gen 6675
gen 6676
gen 6677
gen 6678
gen 6679
gen 6680
gen 6681
gen 6682
mp 1562 5749 6683
intro 6684
spec 213 51 5586
mp 770 6686 2135
mp 191 2135 5562
intro 6688
mp 4303 4430 6689
mp 229 6687 6690
intro 6691
intro 6692
gen 6693
mp 1431 6685 6694
intro 6695
imp 1012 89
all 6697
spec 3569 5 3582
imp 3525 89
all 6700
spec 3587 17 3600
= 169 17
imp 6703 89
all 6704
imp 6705 89
spec 181 5 2135
= 562 17
imp 6708 89
all 6709
imp 6710 89
imp 108 3677
imp 6711 6712
all 6713
spec 125 6 2135
spec 6714 1 6715
spec 2274 5 6716
= 881 1097
imp 6718 89
all 6719
imp 6720 89
+ 1102 168
= 757 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6721 6727
imp 6728 89
+ 823 1
= 6730 1628
imp 6731 89
all 6732
imp 6733 89
+ 1633 283
= 785 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6734 6740
imp 6741 89
imp 1656 5712
imp 6742 6743
spec 4019 6 2135
spec 6744 1 6745
= 6730 4341
imp 6747 89
all 6748
imp 6749 89
+ 4346 283
= 785 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6750 6756
imp 6757 89
= 881 1849
imp 6759 89
all 6760
imp 6761 89
+ 1854 168
= 757 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6762 6768
imp 6769 89
imp 6770 3746
* 561 690
s 6772
= 169 6773
imp 6774 89
all 6775
imp 6776 89
* 1 6773
+ 6778 17
= 757 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6777 6784
imp 6785 89
= 867 3490
imp 6787 89
all 6788
imp 6789 89
+ 3495 51
= 955 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6790 6796
imp 6797 89
* 563 955
s 6799
= 867 6800
imp 6801 89
all 6802
imp 6803 89
* 1 6800
+ 6805 51
= 979 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6804 6811
imp 6812 89
* 563 757
s 6814
= 665 6815
imp 6816 89
all 6817
imp 6818 89
* 1 6815
+ 6820 112
= 785 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6819 6826
imp 6827 89
* 563 519
s 6829
= 7 6830
imp 6831 89
all 6832
imp 6833 89
* 1 6830
+ 6835 5
= 690 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 6834 6841
imp 6842 89
= 6730 1705
imp 6844 89
all 6845
imp 6846 89
+ 1710 283
= 785 6848
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 6847 6853
imp 6854 89
imp 1733 89
imp 6855 6856
imp 6857 89
imp 6843 6858
imp 6828 6859
imp 6813 6860
imp 1702 6861
* 1626 979
s 6863
= 867 6864
imp 6865 89
all 6866
imp 6867 89
* 1 6864
+ 6869 51
= 1988 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6868 6875
imp 6876 89
* 1626 785
s 6878
= 169 6879
imp 6880 89
all 6881
imp 6882 89
* 1 6879
+ 6884 17
= 955 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 6883 6890
imp 6891 89
* 1626 690
s 6893
= 7 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 5
= 757 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
= 881 3778
imp 6908 89
all 6909
imp 6910 89
+ 3783 168
= 955 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 6911 6917
imp 6918 89
imp 3806 89
imp 6919 6920
imp 6921 89
imp 6907 6922
imp 6892 6923
imp 6877 6924
imp 3838 6925
all 6926
= 665 690
imp 6928 89
all 6929
imp 6930 89
imp 6931 4939
all 6932
all 6933
spec 6934 112 2135
spec 6927 5 6935
spec 6862 1 6936
spec 92 283 2135
subst 3822 283 127 2135 6938
mp 1847 6937 6939
= 7 6800
imp 6941 89
all 6942
imp 6943 89
+ 6805 5
= 979 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6944 6950
imp 6951 89
= 113 51
imp 6953 89
all 6954
imp 6955 89
imp 363 3672
imp 635 6957
spec 214 17 2135
spec 6958 51 6959
= 665 3490
imp 6961 89
all 6962
imp 6963 89
+ 3495 112
= 955 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
imp 6952 770
imp 1702 6973
= 169 519
imp 6975 89
all 6976
imp 6977 89
imp 6978 4872
all 6979
spec 6980 112 2135
spec 6974 17 6981
mp 1847 6982 6939
mp 6972 6983 2135
mp 6956 6960 6984
= 0 17
imp 6986 89
= 2 112
imp 6988 89
all 6989
imp 6990 89
spec 4427 17 4428
spec 97 17 2135
mp 6991 6992 6993
subst 191 0 17 2135 5561
mp 2417 2135 6995
intro 6996
mp 6987 6994 6997
mp 493 6985 6998
subst 6952 17 51 6999 2135
mp 6798 6940 7000
mp 6786 7001 2135
mp 3525 7002 2135
mp 6770 2135 2135
intro 7004
intro 7005
mp 6771 7003 7006
intro 7007
dne 7008
subst 6758 283 127 2135 7009
mp 6729 6746 7010
mp 1877 2135 2135
intro 7012
intro 7013
mp 6771 7003 7014
intro 7015
dne 7016
subst 4371 283 127 2135 7017
mp 1125 7011 7018
spec 92 6 2135
subst 1568 6 1 7019 7020
mp 186 6717 7021
= 2206 512
imp 7023 89
all 7024
imp 7025 89
imp 6843 264
imp 6828 7027
imp 7026 7028
= 2820 519
imp 7030 89
all 7031
imp 7032 89
imp 6907 204
imp 6892 7034
imp 7033 7035
all 7036
spec 1784 112 2135
spec 7037 5 7038
spec 7029 1 7039
imp 3822 3686
imp 2935 7041
= 2820 17
imp 7043 89
all 7044
imp 7045 89
imp 108 2947
imp 7046 7047
all 7048
spec 125 112 2135
spec 7049 283 7050
spec 7042 127 7051
spec 102 112 2135
mp 3865 7052 7053
mp 1847 7054 6939
mp 1789 7040 7055
mp 6786 7056 2135
mp 3525 7057 2135
mp 204 7022 7058
mp 6706 6707 7059
mp 89 2135 7060
intro 7061
gen 7062
mp 6701 6702 7063
intro 7064
dne 7065
mp 89 2135 7066
intro 7067
gen 7068
mp 6698 6699 7069
intro 7070
dne 7071
intro 7072
dne 7073
mp 191 2135 7074
intro 7075
mp 192 7076 3310
intro 7077
dne 7078
intro 7079
intro 7080
intro 7081
intro 7082
intro 7083
intro 7084
intro 7085
intro 7086
intro 7087
gen 7088
gen 7089
gen 7090
gen 7091
gen 7092
gen 7093
gen 7094
gen 7095
gen 7096
mp 1428 6696 7097
intro 7098
imp 4445 770
imp 493 7100
spec 1224 0 2135
spec 7101 1 7102
mp 225 7103 2135
mp 1382 7104 2135
mp 770 6686 7105
mp 229 7106 6690
mp 1383 2135 7107
intro 7108
* 866 112
s 7110
= 867 7111
imp 7112 89
all 7113
imp 7114 89
* 1 7111
+ 7116 51
= 127 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7115 7122
imp 7123 89
= 216 4648
imp 7125 89
all 7126
imp 7127 89
+ 4653 0
= 512 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7128 7134
imp 7135 89
= 216 4550
imp 7137 89
all 7138
imp 7139 89
+ 4555 0
= 519 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7140 7146
imp 7147 89
= 7 4565
imp 7149 89
all 7150
imp 7151 89
+ 4570 5
= 364 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7152 7158
imp 7159 89
imp 7160 1579
imp 7148 7161
imp 493 7162
= 169 4633
imp 7164 89
all 7165
imp 7166 89
+ 4638 17
= 690 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7167 7173
imp 7174 89
imp 4661 204
imp 7175 7176
imp 359 7177
all 7178
spec 1366 51 2135
spec 7179 0 7180
spec 7163 51 7181
mp 225 7182 2135
imp 7124 89
imp 7136 7184
= 7 718
imp 7186 89
all 7187
imp 7188 89
+ 723 5
= 364 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7189 7195
imp 7196 89
= 840 4565
imp 7198 89
all 7199
imp 7200 89
+ 4570 6
= 364 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 7201 7207
imp 7208 89
imp 7209 89
imp 7148 7210
imp 7211 89
imp 7197 7212
imp 948 7213
imp 4856 7214
imp 493 7215
= 169 1369
imp 7217 89
all 7218
imp 7219 89
+ 1374 17
= 690 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7220 7226
imp 7227 89
= 840 4648
imp 7229 89
all 7230
imp 7231 89
+ 4653 6
= 512 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 7232 7238
imp 7239 89
imp 7240 89
imp 7175 7241
imp 7242 89
imp 4631 7243
imp 7228 7244
imp 4980 7245
imp 359 7246
all 7247
spec 1310 0 2135
spec 7248 0 7249
spec 7216 0 7250
mp 225 7251 2135
subst 4445 1 0 2135 2135
mp 4619 7252 7253
mp 1187 7254 2135
mp 1202 7255 2135
mp 7136 2135 2135
intro 7257
intro 7258
mp 7185 7256 7259
intro 7260
dne 7261
mp 7136 7183 7262
mp 7124 2135 2135
intro 7264
intro 7265
mp 7185 7256 7266
intro 7267
dne 7268
mp 7124 7263 7269
mp 4468 4483 7270
mp 4468 4469 7271
intro 7272
dne 7273
mp 1383 2135 7274
intro 7275
mp 192 7109 7276
intro 7277
dne 7278
intro 7279
intro 7280
intro 7281
intro 7282
intro 7283
intro 7284
intro 7285
intro 7286
gen 7287
gen 7288
gen 7289
gen 7290
gen 7291
gen 7292
gen 7293
gen 7294
mp 1399 7099 7295
intro 7296
spec 1128 5 2135
spec 2204 1 7298
mp 1144 7299 2135
mp 624 7300 2135
intro 7301
intro 7302
intro 7303
gen 7304
gen 7305
gen 7306
gen 7307
gen 7308
gen 7309
gen 7310
mp 1172 7297 7311
intro 7312
* 866 17
= 7314 1
+ 5 5
+ 17 17
= 7317 1
imp 1473 372
imp 2201 7319
imp 1125 360
imp 1110 7321
all 7322
imp 1012 201
imp 1000 7324
all 7325
all 7326
imp 363 7327
imp 750 4759
all 7329
all 7330
imp 778 4792
all 7332
all 7333
all 7334
imp 778 4826
all 7336
all 7337
all 7338
imp 1501 201
imp 1489 7340
all 7341
all 7342
imp 204 7343
all 7344
imp 7339 7345
imp 7335 7346
imp 7331 7347
imp 1187 7348
imp 4619 7349
= 519 739
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 737 7355
imp 7356 89
imp 750 4872
all 7358
all 7359
= 785 815
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 813 7365
imp 7366 89
= 785 848
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 846 7372
imp 7373 89
imp 7374 89
imp 1804 7375
imp 7376 89
imp 7367 7377
imp 1767 7378
imp 4887 7379
imp 778 7380
all 7381
all 7382
all 7383
= 785 898
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 897 7389
imp 7390 89
imp 7391 89
imp 4933 7392
imp 7393 89
imp 7367 7394
imp 1767 7395
imp 4921 7396
imp 778 7397
all 7398
all 7399
all 7400
imp 7367 201
imp 1767 7402
all 7403
all 7404
imp 204 7405
all 7406
imp 7401 7407
imp 7384 7408
imp 7360 7409
imp 7357 7410
imp 4856 7411
all 7412
imp 750 5003
all 7414
all 7415
imp 4073 856
imp 7417 89
imp 822 7418
imp 3358 7419
imp 5021 7420
imp 778 7421
all 7422
all 7423
all 7424
imp 5069 906
imp 7426 89
imp 822 7427
imp 3358 7428
imp 5057 7429
imp 778 7430
all 7431
all 7432
all 7433
imp 3358 916
all 7435
all 7436
imp 204 7437
all 7438
imp 7434 7439
imp 7425 7440
imp 7416 7441
imp 746 7442
imp 4980 7443
all 7444
all 7445
= 955 724
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 722 7451
imp 7452 89
imp 750 5145
all 7454
all 7455
= 1995 802
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 800 7461
imp 7462 89
= 1995 831
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 829 7468
imp 7469 89
imp 7470 856
imp 7471 89
imp 822 7472
imp 7463 7473
imp 5163 7474
imp 778 7475
all 7476
all 7477
all 7478
= 1995 886
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 885 7484
imp 7485 89
imp 7486 906
imp 7487 89
imp 822 7488
imp 7463 7489
imp 5184 7490
imp 778 7491
all 7492
all 7493
all 7494
imp 7463 916
all 7496
all 7497
imp 204 7498
all 7499
imp 7495 7500
imp 7479 7501
imp 7456 7502
imp 746 7503
imp 7453 7504
all 7505
all 7506
all 7507
imp 750 5259
all 7509
all 7510
imp 5277 860
imp 778 7512
all 7513
all 7514
all 7515
imp 5312 910
imp 778 7517
all 7518
all 7519
all 7520
imp 7521 921
imp 7516 7522
imp 7511 7523
imp 746 7524
imp 731 7525
all 7526
all 7527
all 7528
all 7529
= 2294 759
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 756 7535
imp 7536 89
imp 7537 770
imp 750 7538
all 7539
all 7540
= 2435 787
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 784 7546
imp 7547 89
imp 7548 860
imp 778 7549
all 7550
all 7551
all 7552
= 2435 872
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 871 7558
imp 7559 89
imp 7560 910
imp 778 7561
all 7562
all 7563
all 7564
imp 7565 921
imp 7553 7566
imp 7541 7567
imp 746 7568
imp 731 7569
all 7570
all 7571
all 7572
all 7573
all 7574
spec 932 690 2135
spec 7575 519 7576
spec 7530 512 7577
spec 7508 364 7578
spec 7446 127 7579
spec 7413 112 7580
spec 7350 17 7581
mp 948 7582 2135
mp 731 7583 2135
mp 968 7584 2135
mp 1049 7585 2135
mp 1095 7586 2135
spec 7328 17 7587
mp 2185 7588 3405
spec 7323 5 7589
spec 7320 1 7590
mp 1144 7591 2135
mp 624 7592 2135
+ 1 1
= 7594 13
subst 2815 5 1 7301 3000
refl 7594
law 7597
subst 7595 1 5 7596 7598
subst 7318 8 17 7593 7599
+ 51 51
* 7601 5
* 7601 17
= 7603 1
* 51 5
+ 7605 7605
+ 732 732
= 7607 1
+ 5 7605
+ 17 732
= 7610 25
spec 56 5 2135
refl 7609
law 7613
subst 7611 7605 5 7612 7614
+ 1 732
= 7607 7616
refl 7606
law 7618
subst 7617 7605 5 7612 7619
subst 7608 7609 7316 7615 7620
* 7601 1
+ 55 55
= 7622 7623
* 5661 1
+ 55 59
= 7625 7626
all 7627
spec 80 51 2135
spec 7628 51 7629
spec 7624 5 7630
subst 7604 7606 7316 7621 7631
* 1 17
= 7314 7633
= 1 7601
= 7601 1
+ 51 0
s 7637
= 7638 193
add0 51
law 7640
refl 7638
law 7642
subst 7639 7637 51 7641 7643
addS 51 0
law 7645
subst 7636 7638 866 7644 7646
refl 7601
law 7648
subst 7635 7601 866 7647 7649
refl 1145
law 7651
subst 7634 866 7601 7650 7652
subst 7315 7602 7316 7632 7653
subst 7315 7316 17 7600 7654
intro 7655
intro 7656
intro 7657
intro 7658
intro 7659
intro 7660
intro 7661
intro 7662
gen 7663
gen 7664
gen 7665
gen 7666
gen 7667
gen 7668
gen 7669
gen 7670
gen 7671
mp 1163 7313 7672
intro 7673
= 8 168
imp 905 7675
imp 838 7676
all 7677
all 7678
imp 379 7679
imp 920 7680
all 7681
= 169 935
imp 7683 89
all 7684
imp 7685 89
+ 940 17
= 519 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7686 7692
imp 7693 89
imp 7197 1576
imp 7694 7695
all 7696
all 7697
imp 97 7698
ind 920
= 13 0
imp 1382 2202
imp 1443 7702
all 5818
imp 1000 2239
all 7705
all 7706
= 955 462
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 460 7712
imp 7713 89
= 955 617
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 616 7719
imp 7720 89
imp 7721 104
imp 7714 7722
all 7723
all 7724
all 7725
spec 630 512 2135
spec 7726 364 7727
spec 7707 0 7728
spec 7704 5 7729
spec 7703 0 7730
mp 7694 7731 2135
mp 948 7732 2135
subst 2815 5 0 7733 3000
= 2 0
= 169 1174
imp 7736 89
all 7737
imp 7738 89
+ 1179 17
= 512 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7739 7745
imp 7746 89
imp 4631 104
imp 7747 7748
imp 4707 104
imp 7694 7750
all 7751
imp 809 2213
all 7753
all 7754
= 757 462
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 460 7760
imp 7761 89
= 757 617
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 616 7767
imp 7768 89
imp 7769 104
imp 7762 7770
all 7771
all 7772
all 7773
spec 630 127 2135
spec 7774 112 7775
spec 7755 0 7776
spec 7752 1 7777
spec 7749 0 7778
mp 7197 7779 2135
mp 731 7780 2135
subst 3308 1 0 7781 3316
add0 0
law 7783
subst 7735 0 1 7782 7784
subst 7701 0 5 7734 7785
intro 7786
intro 7787
gen 7788
gen 7789
intro 7790
mp 7699 7700 7791
imp 3503 89
all 7793
spec 5963 17 5976
= 18 283
= 7 6815
imp 7797 89
all 7798
imp 7799 89
+ 6820 5
= 785 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7800 7806
imp 7807 89
imp 7808 89
all 7809
imp 964 89
all 7811
imp 7812 89
= 979 318
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 307 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
all 7823
spec 335 690 2135
spec 7824 519 7825
spec 7813 112 7826
= 2806 561
imp 6907 89
all 7829
spec 4450 127 4463
+ 127 112
= 7832 563
imp 2417 89
+ 1 127
= 7835 1626
= 1698 3778
imp 7837 89
all 7838
imp 7839 89
+ 3783 364
= 955 7841
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 7840 7846
imp 7847 89
* 6033 955
s 7849
= 1962 7850
imp 7851 89
all 7852
imp 7853 89
* 1 7850
+ 7855 512
= 979 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7854 7861
imp 7862 89
= 7 7850
imp 7864 89
all 7865
imp 7866 89
+ 7855 5
= 979 7868
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 7867 7873
imp 7874 89
imp 7875 5813
imp 7863 7876
* 6107 979
s 7878
= 169 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 17
= 1988 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
= 7 7879
imp 7893 89
all 7894
imp 7895 89
+ 7884 5
= 1988 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7896 7902
imp 7903 89
imp 7904 104
imp 7892 7905
all 7906
imp 6175 104
imp 2682 7908
all 7909
all 7910
= 1971 462
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 460 7916
imp 7917 89
= 1971 617
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 616 7923
imp 7924 89
imp 7925 104
imp 7918 7926
all 7927
all 7928
all 7929
spec 630 785 2135
spec 7930 757 7931
spec 7911 563 7932
spec 7907 127 7933
spec 7877 6 7934
mp 7848 7935 2135
= 2978 690
imp 7937 89
all 7938
imp 7939 89
* 2845 1988
s 7941
= 867 7942
imp 7943 89
all 7944
imp 7945 89
* 1 7942
+ 7947 51
= 1995 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7946 7953
imp 7954 89
* 2845 955
s 7956
= 665 7957
imp 7958 89
all 7959
imp 7960 89
* 1 7957
+ 7962 112
= 979 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7961 7968
imp 7969 89
* 2845 757
s 7971
= 7 7972
imp 7973 89
all 7974
imp 7975 89
* 1 7972
+ 7977 5
= 785 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7976 7983
imp 7984 89
= 6730 7850
imp 7986 89
all 7987
imp 7988 89
+ 7855 283
= 979 7990
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7989 7995
imp 7996 89
* 6033 757
s 7998
= 7 7999
imp 8000 89
all 8001
imp 8002 89
* 1 7999
+ 8004 5
= 785 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8003 8010
imp 8011 89
imp 8012 89
imp 7997 8013
imp 8014 89
imp 7985 8015
imp 7970 8016
imp 7955 8017
imp 7940 8018
= 3127 757
imp 8020 89
all 8021
imp 8022 89
* 3056 1995
s 8024
= 867 8025
imp 8026 89
all 8027
imp 8028 89
* 1 8025
+ 8030 51
= 1971 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8029 8036
imp 8037 89
* 3056 979
s 8039
= 169 8040
imp 8041 89
all 8042
imp 8043 89
* 1 8040
+ 8045 17
= 1988 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8044 8051
imp 8052 89
* 3056 785
s 8054
= 7 8055
imp 8056 89
all 8057
imp 8058 89
* 1 8055
+ 8060 5
= 955 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8059 8066
imp 8067 89
= 881 7879
imp 8069 89
all 8070
imp 8071 89
+ 7884 168
= 1988 8073
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 8072 8078
imp 8079 89
* 6107 785
s 8081
= 7 8082
imp 8083 89
all 8084
imp 8085 89
* 1 8082
+ 8087 5
= 955 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8086 8093
imp 8094 89
imp 8095 89
imp 8080 8096
imp 8097 89
imp 8068 8098
imp 8053 8099
imp 8038 8100
imp 8023 8101
all 8102
= 665 785
imp 8104 89
all 8105
imp 8106 89
= 7 1791
imp 8108 89
all 8109
imp 8110 89
+ 1796 5
= 979 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 8111 8117
imp 8118 89
imp 8119 89
imp 5196 8120
imp 8121 89
imp 2694 8122
imp 2682 8123
imp 5184 8124
imp 8107 8125
all 8126
all 8127
spec 8128 364 2135
spec 8103 5 8129
spec 8019 1 8130
mp 3838 8131 2135
= 7 7942
imp 8133 89
all 8134
imp 8135 89
+ 7947 5
= 1995 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8136 8142
imp 8143 89
= 665 6864
imp 8145 89
all 8146
imp 8147 89
+ 6869 112
= 1988 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 8148 8154
imp 8155 89
imp 8144 770
imp 7940 8157
= 169 757
imp 8159 89
all 8160
imp 8161 89
imp 8162 5145
all 8163
spec 8164 364 2135
spec 8158 17 8165
mp 3838 8166 2135
mp 8156 8167 2135
mp 6956 6960 8168
mp 493 8169 6998
subst 8144 17 51 8170 2135
mp 6877 8132 8171
mp 6892 8172 2135
mp 6907 8173 2135
mp 6919 2135 2135
intro 8175
intro 8176
mp 6921 8174 8177
intro 8178
dne 8179
mp 6919 7936 8180
subst 4332 127 6 8181 4334
= 169 1626
= 562 3793
imp 8184 89
all 8185
imp 8186 89
+ 3798 127
= 757 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8187 8193
imp 8194 89
= 1698 7999
imp 8196 89
all 8197
imp 8198 89
+ 8004 364
= 785 8200
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 8199 8205
imp 8206 89
imp 8012 3047
imp 8207 8208
= 169 8082
imp 8210 89
all 8211
imp 8212 89
+ 8087 17
= 955 8214
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 8213 8219
imp 8220 89
imp 8095 104
imp 8221 8222
all 8223
imp 2694 104
imp 1767 8225
all 8226
all 8227
= 1988 462
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 460 8233
imp 8234 89
= 1988 617
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 616 8240
imp 8241 89
imp 8242 104
imp 8235 8243
all 8244
all 8245
all 8246
spec 630 690 2135
spec 8247 519 8248
spec 8228 563 8249
spec 8224 112 8250
spec 8209 1 8251
mp 8195 8252 2135
mp 3806 2135 2135
intro 8254
intro 8255
mp 6921 8174 8256
intro 8257
dne 8258
mp 3806 8253 8259
subst 3008 112 1 8260 3149
= 5594 1
= 193 1626
= 25 512
imp 7985 8264
imp 7970 8265
= 8 519
imp 8068 8267
imp 8053 8268
all 8269
spec 3104 512 3117
mp 2939 8271 3119
mp 3838 8272 2135
mp 7033 2135 8273
spec 8270 5 8274
spec 8266 1 8275
mp 6892 8276 2135
mp 6907 8277 2135
subst 6234 8 364 8278 6358
refl 563
law 8280
subst 8263 364 8 8279 8281
+ 51 13
= 1 1520
= 1520 1
+ 13 51
= 5604 1
+ 1 5661
+ 5 216
= 8289 5663
spec 34 1 2135
spec 33 51 8291
spec 8290 5 8292
+ 1 5713
= 5621 8
refl 8294
law 8296
subst 8295 5713 5661 5716 8297
+ 5601 1
= 8299 31
spec 23 1 2135
spec 22 5 8301
spec 8300 51 8302
subst 8287 8294 8288 8298 8303
subst 8287 8288 8283 8293 8304
s 13
= 1 5604
+ 13 0
s 8308
+ 5601 0
s 8310
= 8311 193
add0 13
law 8313
refl 8309
law 8315
subst 8312 8308 13 8314 8316
addS 13 0
law 8318
subst 8287 8309 8306 8317 8319
refl 8286
law 8321
subst 8307 8286 8306 8320 8322
= 1520 193
refl 9
law 8325
subst 8324 8 13 6393 8326
subst 8285 8306 8286 8323 8327
subst 8285 8286 8283 8305 8328
subst 8284 9 8283 8329 8326
= 5648 1
= 5652 216
refl 5663
law 8333
subst 8332 8 13 6393 8334
spec 5708 1 5709
subst 8331 5663 8283 8335 8336
= 5594 13
refl 7
law 8339
subst 8338 6 5661 5733 8340
subst 8262 5662 8283 8337 8341
subst 8262 8283 9 8330 8342
subst 8262 9 563 8282 8343
subst 8183 1 112 8261 8344
subst 7836 6 127 8182 8345
mp 7833 2135 8346
intro 8347
spec 7877 5 7934
mp 7848 8349 2135
= 840 3793
imp 8351 89
all 8352
imp 8353 89
+ 3798 6
= 757 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 8354 8360
imp 8361 89
imp 8362 89
imp 3791 8363
= 216 6864
imp 8365 89
all 8366
imp 8367 89
+ 6869 0
= 1988 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8368 8374
imp 8375 89
= 216 7942
imp 8377 89
all 8378
imp 8379 89
+ 7947 0
= 1995 8381
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 8380 8386
imp 8387 89
= 665 7850
imp 8389 89
all 8390
imp 8391 89
+ 7855 112
= 979 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 8392 8398
imp 8399 89
= 840 7999
imp 8401 89
all 8402
imp 8403 89
+ 8004 6
= 785 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8404 8410
imp 8411 89
imp 8412 89
imp 8400 8413
imp 8414 89
imp 7985 8415
imp 7970 8416
imp 8388 8417
imp 7940 8418
= 216 8025
imp 8420 89
all 8421
imp 8422 89
+ 8030 0
= 1971 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8423 8429
imp 8430 89
= 840 8082
imp 8432 89
all 8433
imp 8434 89
+ 8087 6
= 955 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8435 8441
imp 8442 89
imp 8443 89
imp 7892 8444
imp 8445 89
imp 8068 8446
imp 8053 8447
imp 8431 8448
imp 8023 8449
all 8450
= 840 1791
imp 8452 89
all 8453
imp 8454 89
+ 1796 6
= 979 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 8455 8461
imp 8462 89
imp 8463 89
imp 4142 8464
imp 8465 89
imp 2694 8466
imp 2682 8467
imp 5163 8468
imp 8107 8469
all 8470
all 8471
spec 8472 364 2135
spec 8451 5 8473
spec 8419 1 8474
mp 3838 8475 2135
subst 8144 17 0 2135 2135
mp 8376 8476 8477
mp 6892 8478 2135
mp 6907 8479 2135
mp 3791 2135 2135
intro 8481
intro 8482
mp 8364 8480 8483
intro 8484
dne 8485
mp 3791 8350 8486
subst 4332 127 5 8487 4334
= 25 1626
spec 8209 193 8251
mp 8195 8490 2135
mp 8362 2135 2135
intro 8492
intro 8493
mp 8364 8480 8494
intro 8495
dne 8496
mp 8362 8491 8497
subst 3008 112 193 8498 3149
+ 17 6
= 8500 1
+ 17 5661
= 8502 1
spec 5612 1 5618
subst 8503 5663 8283 8335 8504
= 8500 25
= 6 1
spec 15 1 2135
spec 14 51 8508
= 1 5713
= 5713 1
+ 1 0
s 8512
= 5720 193
add0 1
law 8515
refl 8513
law 8517
subst 8514 8512 1 8516 8518
addS 1 0
law 8520
subst 8511 8513 193 8519 8521
refl 5642
law 8523
subst 8510 5642 193 8522 8524
subst 8507 5642 216 8509 8525
+ 5 193
refl 8527
law 8528
subst 8506 193 216 8526 8529
subst 8501 8289 8283 8505 8530
subst 8501 8283 9 8330 8531
subst 8501 9 563 8282 8532
subst 8489 193 112 8499 8533
subst 7836 5 127 8488 8534
mp 7833 2135 8535
intro 8536
mp 7834 8348 8537
intro 8538
dne 8539
mp 7833 2135 8540
intro 8541
gen 8542
mp 7830 7831 8543
intro 8544
dne 8545
mp 7828 2135 8546
intro 8547
gen 8548
mp 7810 7827 8549
intro 8550
dne 8551
mp 7796 2135 8552
intro 8553
gen 8554
mp 7794 7795 8555
intro 8556
dne 8557
intro 8558
intro 8559
gen 8560
gen 8561
intro 8562
intro 8563
gen 8564
mp 7682 7792 8565
intro 8566
intro 8567
intro 8568
intro 8569
intro 8570
gen 8571
gen 8572
gen 8573
gen 8574
gen 8575
gen 8576
gen 8577
mp 933 7674 8578
intro 8579
imp 363 268
imp 229 8581
all 8582
+ 364 17
+ 8584 1
= 8585 5
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 8583 8590
imp 8591 89
imp 8592 89
imp 229 8593
imp 8594 89
imp 8595 89
all 8596
+ 512 112
+ 8598 1
= 8599 5
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 271 8604
imp 8605 89
imp 8606 89
imp 229 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
spec 281 113 2135
spec 8612 5 8613
* 563 5
s 8615
= 562 8616
imp 8617 89
all 8618
imp 8619 89
* 1 8616
+ 8621 127
= 17 8622
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 8620 8627
imp 8628 89
imp 766 325
imp 6978 8630
all 8631
all 8632
imp 8633 89
imp 8629 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 699 650
imp 683 8643
all 8644
all 8645
imp 8646 89
all 8647
imp 3691 268
imp 229 8649
all 8650
imp 766 650
imp 6978 8652
all 8653
all 8654
imp 8655 89
all 8656
imp 8657 89
imp 2947 8658
imp 8651 8659
imp 229 8660
imp 1221 650
imp 511 8662
all 8663
all 8664
imp 8665 89
all 8666
imp 8667 89
imp 2957 8668
imp 271 8669
imp 229 8670
all 8671
= 955 521
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 518 8677
imp 8678 89
imp 8679 650
imp 511 8680
all 8681
all 8682
imp 8683 89
all 8684
imp 8685 89
imp 3112 8686
imp 271 8687
imp 229 8688
all 8689
all 8690
spec 663 127 2135
spec 8691 112 8692
spec 8672 17 8693
spec 8661 1 8694
mp 229 8695 2135
mp 8583 8696 2135
= 2206 8584
imp 8698 89
all 8699
imp 8700 89
= 2820 8598
imp 8702 89
all 8703
imp 8704 89
imp 8603 2947
imp 8705 8706
spec 2960 6030 2961
spec 8707 1 8708
= 6030 6030
spec 8699 5 2135
refl 6030
law 8712
mp 8710 8711 8713
intro 8714
mp 8701 8709 8715
mp 8589 8716 2135
mp 3686 8697 8717
* 1626 5
s 8719
= 1698 8720
imp 8721 89
all 8722
imp 8723 89
* 1 8720
+ 8725 364
= 17 8726
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8724 8731
imp 8732 89
= 169 690
imp 8734 89
all 8735
imp 8736 89
imp 1221 325
imp 8737 8738
all 8739
all 8740
imp 8741 89
imp 8733 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
* 563 112
s 8751
= 562 8752
imp 8753 89
all 8754
imp 8755 89
* 1 8752
+ 8757 127
= 5 8758
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 8756 8763
imp 8764 89
= 7 381
imp 8766 89
all 8767
imp 8768 89
* 1 381
+ 8770 5
= 127 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
= 112 8771
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8769 8783
imp 8784 89
imp 8778 8785
imp 6978 8786
all 8787
all 8788
imp 8789 89
imp 8765 8790
imp 8791 89
imp 8792 89
all 8793
imp 3691 416
imp 229 8795
all 8796
= 8 512
imp 8798 89
all 8799
imp 8800 89
imp 8801 497
imp 229 8802
all 8803
* 1626 127
s 8805
= 169 8806
imp 8807 89
all 8808
imp 8809 89
* 1 8806
+ 8811 17
= 5 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8810 8817
imp 8818 89
= 364 521
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 518 8824
imp 8825 89
imp 8826 535
imp 8737 8827
all 8828
all 8829
imp 8830 89
imp 8819 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 264 8836
imp 8804 8837
imp 493 8838
imp 264 368
imp 229 8840
all 8841
= 169 384
imp 8843 89
all 8844
imp 8845 89
+ 814 17
= 5 8847
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 8846 8852
imp 8853 89
= 512 692
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 689 8859
imp 8860 89
= 112 692
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 689 8866
imp 8867 89
imp 8861 8868
imp 511 8869
all 8870
all 8871
imp 8872 89
imp 8854 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 363 8878
imp 8842 8879
imp 359 8880
all 8881
spec 551 1 2135
spec 550 5 8883
spec 8882 112 8884
spec 8839 17 8885
mp 225 8886 2135
mp 8797 8887 2135
= 8599 17
imp 8889 89
all 8890
imp 8891 89
= 113 8598
imp 8893 89
all 8894
imp 8895 89
+ 519 127
= 128 8897
imp 8898 89
all 8899
imp 8900 89
+ 8897 1
= 8902 5
imp 8903 89
all 8904
imp 8905 89
imp 8906 635
imp 8901 8907
spec 3874 8584 3875
spec 8908 5 8909
+ 17 364
= 8911 8584
spec 8894 364 2135
spec 5626 364 5627
mp 8912 8913 8914
intro 8915
mp 8896 8910 8916
mp 8892 8917 2135
mp 117 8888 8918
* 2845 5
s 8920
= 1962 8921
imp 8922 89
all 8923
imp 8924 89
* 1 8921
+ 8926 512
= 17 8927
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8925 8932
imp 8933 89
imp 964 325
imp 8162 8935
all 8936
all 8937
imp 8938 89
imp 8934 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
spec 8945 1 2135
imp 766 8785
imp 6978 8949
all 8950
all 8951
imp 8952 89
imp 8765 8953
imp 8954 89
spec 8745 17 2135
mp 8765 2135 2135
= 364 1264
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 1263 8962
imp 8963 89
= 127 1264
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 1263 8969
imp 8970 89
imp 8964 8971
imp 6931 8972
= 364 692
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 689 8978
imp 8979 89
imp 8861 8980
imp 8162 8981
all 8982
spec 8983 5 2135
spec 8973 1 8984
mp 6978 8985 2135
imp 1779 8964
imp 6931 8987
imp 964 8861
imp 8162 8989
all 8990
spec 8991 5 2135
spec 8988 1 8992
mp 6978 8993 2135
mp 766 8994 2135
mp 8778 8986 8995
intro 8996
intro 8997
gen 8998
gen 8999
mp 8952 8957 9000
intro 9001
mp 8955 8956 9002
intro 9003
mp 8747 8948 9004
intro 9005
intro 9006
mp 8789 2135 2135
intro 9008
intro 9009
mp 8791 2135 9010
intro 9011
dne 9012
mp 8789 9007 9013
intro 9014
intro 8957
intro 9016
mp 8791 2135 9017
intro 9018
dne 9019
mp 8765 9015 9020
intro 9021
mp 8792 9022 2135
mp 8947 2135 9023
intro 9024
gen 9025
mp 8794 8919 9026
intro 9027
dne 9028
mp 8750 2135 9029
intro 9030
gen 9031
mp 8648 8718 9032
intro 9033
dne 9034
intro 9035
mp 8589 2135 2135
intro 9037
intro 9038
mp 8591 2135 9039
intro 9040
dne 9041
mp 8589 9036 9042
intro 9043
mp 8583 2135 2135
intro 9045
intro 9046
mp 8591 2135 9047
intro 9048
dne 9049
mp 8583 9044 9050
intro 9051
mp 8592 2135 2135
intro 9053
intro 9054
mp 8594 2135 9055
intro 9056
dne 9057
mp 8592 9052 9058
intro 9059
mp 229 2135 2135
intro 9061
intro 9062
mp 8594 2135 9063
intro 9064
dne 9065
mp 229 9060 9066
intro 9067
mp 8595 9068 2135
mp 8642 2135 9069
intro 9070
gen 9071
mp 8597 8614 9072
intro 9073
dne 9074
gen 9075
gen 9076
gen 9077
gen 9078
mp 716 8580 9079
intro 9080
imp 699 8785
imp 1206 9082
all 9083
all 9084
imp 9085 89
all 9086
imp 9087 89
imp 264 9088
all 9089
= 25 17
imp 9091 89
all 9092
imp 9093 89
spec 9089 5 2135
spec 92 5 2135
mp 9094 9095 9096
intro 9097
= 169 561
imp 9099 89
all 9100
imp 9101 89
imp 9102 9082
all 9103
all 9104
imp 9105 89
all 9106
imp 9107 89
imp 423 9108
imp 9089 9109
all 9110
= 2 17
imp 9112 89
all 9113
imp 9114 89
imp 2266 651
all 9116
all 9117
imp 9118 89
all 9119
imp 9120 89
imp 9115 9121
ind 9089
= 512 8771
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 8769 9128
imp 9129 89
= 0 318
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 307 9135
imp 9136 89
imp 9130 9137
imp 2266 9138
all 9139
all 9140
spec 9119 0 2135
= 665 0
imp 9143 89
all 9144
imp 9145 89
imp 97 1568
imp 9146 9147
spec 6714 0 6715
spec 9148 5 9149
mp 2266 9150 2135
spec 97 5 2135
mp 9115 9151 9152
mp 6706 6707 9153
intro 9154
dne 9155
intro 9156
intro 9157
gen 9158
gen 9159
mp 9141 9142 9160
intro 9161
intro 9162
mp 9122 9123 9163
mp 264 2135 2135
= 169 563
imp 9166 89
all 9167
imp 9168 89
imp 766 535
imp 9169 9170
all 9171
all 9172
imp 9173 89
all 9174
imp 9175 89
imp 1271 89
all 9177
spec 3587 5 3600
imp 8183 89
all 9180
imp 9181 89
imp 1221 8868
imp 9182 9183
all 9184
all 9185
imp 9186 89
all 9187
imp 9188 89
= 169 1460
imp 9190 89
all 9191
imp 9192 89
+ 1465 17
= 5 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9193 9199
imp 9200 89
imp 8980 8868
imp 683 9202
all 9203
all 9204
imp 9205 89
imp 9201 9206
imp 9207 89
imp 9208 89
all 9209
= 59 512
imp 9211 89
all 9212
imp 9213 89
imp 3691 9214
imp 229 9215
all 9216
= 169 1112
imp 9218 89
all 9219
imp 9220 89
+ 1117 17
= 5 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9221 9227
imp 9228 89
= 512 759
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 756 9234
imp 9235 89
= 112 759
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 756 9241
imp 9242 89
imp 9236 9243
imp 6978 9244
all 9245
all 9246
imp 9247 89
imp 9229 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 3691 9253
imp 9217 9254
imp 4033 9255
= 216 512
imp 9257 89
all 9258
imp 9259 89
= 59 519
imp 9261 89
all 9262
imp 9263 89
imp 264 9264
imp 229 9265
all 9266
= 5 802
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
imp 800 9272
imp 9273 89
= 519 1214
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
imp 1212 9279
imp 9280 89
= 112 1214
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
imp 1212 9286
imp 9287 89
imp 9281 9288
imp 511 9289
all 9290
all 9291
imp 9292 89
imp 9274 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 8801 9298
imp 9267 9299
imp 9260 9300
all 9301
= 690 521
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 518 9307
imp 9308 89
imp 9309 535
imp 511 9310
all 9311
all 9312
imp 9313 89
imp 507 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 264 9319
imp 500 9320
imp 493 9321
all 9322
all 9323
spec 551 5 2135
spec 9324 112 9325
spec 9302 17 9326
spec 9256 1 9327
mp 359 9328 2135
imp 8267 89
all 9330
imp 9331 89
imp 9332 9214
imp 229 9333
spec 9334 1 2135
mp 229 9335 2135
= 128 512
imp 9337 89
all 9338
imp 9339 89
= 25 364
imp 9341 89
all 9342
imp 9343 89
imp 3686 108
imp 9344 9345
spec 125 1 2135
spec 124 112 9347
spec 9346 364 9348
mp 363 9349 2135
mp 9340 9350 2135
mp 8801 9336 9351
intro 9352
intro 9353
gen 9354
mp 371 9329 9355
= 2840 127
imp 9357 89
all 9358
imp 9359 89
= 25 690
imp 9361 89
all 9362
imp 9363 89
imp 3112 108
imp 9364 9365
spec 124 512 9347
spec 9366 112 9367
= 8 690
imp 9369 89
all 9370
imp 9371 89
imp 4323 9372
= 8 757
imp 9374 89
all 9375
imp 9376 89
imp 766 9377
all 9378
= 8 785
imp 9380 89
all 9381
imp 9382 89
imp 3576 9383
all 9384
all 9385
spec 556 512 2135
spec 9386 364 9387
spec 9379 17 9388
spec 9373 1 9389
mp 1271 9390 2135
mp 9332 9368 9391
mp 9360 9392 2135
mp 363 9356 9393
= 169 2845
imp 9395 89
all 9396
imp 9397 89
imp 964 9243
imp 9398 9399
all 9400
all 9401
imp 9402 89
all 9403
imp 9404 89
spec 9403 1 2135
= 5 364
imp 9407 89
= 512 1494
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 1493 9413
imp 9414 89
= 127 1494
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 1493 9420
imp 9421 89
imp 9415 9422
imp 1477 9423
= 364 1214
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 1212 9429
imp 9430 89
imp 9281 9431
imp 8737 9432
all 9433
spec 9434 5 2135
spec 9424 1 9435
mp 683 9436 2135
imp 3370 9415
imp 1477 9438
imp 1919 9281
imp 8737 9440
all 9441
spec 9442 5 2135
spec 9439 1 9443
mp 683 9444 2135
mp 1221 9445 2135
mp 8980 9437 9446
intro 9447
imp 8264 89
all 9449
imp 9450 89
imp 3629 1568
imp 121 9452
spec 210 5 2135
spec 9453 364 9454
spec 3387 364 3388
mp 9182 9456 2135
mp 9451 9455 9457
mp 9408 9458 2135
mp 683 9448 9459
mp 8868 2135 9460
intro 9461
* 6 690
s 9463
= 169 9464
imp 9465 89
all 9466
imp 9467 89
* 1 9464
+ 9469 17
= 127 9470
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 9468 9475
imp 9476 89
subst 2815 5 364 2135 3000
= 7 1628
imp 9479 89
all 9480
imp 9481 89
+ 1633 5
= 785 9483
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 9482 9488
imp 9489 89
= 127 4009
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 4007 9495
imp 9496 89
= 562 1628
imp 9498 89
all 9499
imp 9500 89
+ 1633 127
= 785 9502
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9501 9507
imp 9508 89
= 1698 3988
imp 9510 89
all 9511
imp 9512 89
+ 3993 364
= 955 9514
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 9513 9519
imp 9520 89
= 7 3988
imp 9522 89
all 9523
imp 9524 89
+ 3993 5
= 955 9526
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 9525 9531
imp 9532 89
imp 9533 3047
imp 9521 9534
* 3056 955
s 9536
= 169 9537
imp 9538 89
all 9539
imp 9540 89
* 1 9537
+ 9542 17
= 979 9543
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 9541 9548
imp 9549 89
= 7 9537
imp 9551 89
all 9552
imp 9553 89
+ 9542 5
= 979 9555
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9554 9560
imp 9561 89
imp 9562 104
imp 9550 9563
all 9564
spec 5892 364 5913
spec 9565 112 9566
spec 9535 1 9567
mp 9509 9568 2135
mp 9490 9569 2135
subst 9497 112 1 9570 2135
intro 9571
* 6 785
s 9573
= 169 9574
imp 9575 89
all 9576
imp 9577 89
* 1 9574
+ 9579 17
= 955 9580
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 9578 9585
imp 9586 89
= 1 512
refl 364
law 9589
subst 9588 364 5 9478 9590
subst 9587 5 364 9591 2135
mp 9490 9572 9592
subst 9477 364 5 9478 9593
mp 8868 2135 9594
intro 9595
mp 9408 9462 9596
intro 9597
dne 9598
intro 9599
intro 9600
gen 9601
gen 9602
mp 9186 9406 9603
intro 9604
intro 9605
mp 9205 2135 2135
intro 9607
intro 9608
mp 9207 2135 9609
intro 9610
dne 9611
mp 9205 9606 9612
intro 9613
mp 9201 2135 2135
intro 9615
intro 9616
mp 9207 2135 9617
intro 9618
dne 9619
mp 9201 9614 9620
intro 9621
mp 9208 9622 2135
mp 9405 2135 9623
intro 9624
gen 9625
mp 9210 9394 9626
intro 9627
dne 9628
mp 9189 2135 9629
intro 9630
gen 9631
mp 9178 9179 9632
intro 9633
dne 9634
mp 9176 2135 9635
intro 9636
gen 9637
mp 9087 9165 9638
intro 9639
dne 9640
intro 9641
= 25 168
imp 9643 89
all 9644
imp 9645 89
imp 186 108
imp 9646 9647
spec 124 193 9347
spec 9648 17 9649
spec 102 1 2135
mp 102 9650 9651
mp 423 9652 2135
mp 264 9642 9653
intro 9654
intro 9655
gen 9656
mp 9111 9164 9657
mp 9090 9098 9658
intro 9659
intro 9660
intro 9661
gen 9662
gen 9663
gen 9664
gen 9665
mp 664 9081 9666
intro 9667
+ 470 5
= 9669 364
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 616 9674
imp 9675 89
+ 470 17
= 9677 364
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 460 9682
imp 9683 89
= 665 1460
imp 9685 89
all 9686
imp 9687 89
* 1460 1
+ 9689 112
= 9690 512
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 9688 9695
imp 9696 89
+ 9689 5
= 9698 512
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 1464 9703
imp 9704 89
imp 9705 2202
imp 9697 9706
* 1112 1
+ 9708 17
= 9709 519
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9221 9714
imp 9715 89
+ 9708 5
= 9717 519
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
imp 1116 9722
imp 9723 89
imp 9724 104
imp 9716 9725
all 9726
= 587 690
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 586 9732
imp 9733 89
= 289 690
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 287 9739
imp 9740 89
imp 9741 104
imp 9734 9742
all 9743
all 9744
spec 606 127 2135
spec 9745 302 9746
spec 9727 5 9747
spec 9707 1 9748
imp 1473 9705
* 514 1
+ 9751 5
= 9752 519
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 518 9757
imp 9758 89
imp 528 9759
all 9760
= 690 318
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
imp 307 9766
imp 9767 89
= 309 690
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 307 9773
imp 9774 89
imp 9768 9775
all 9776
all 9777
spec 611 127 2135
spec 9778 112 9779
spec 9761 17 9780
spec 9750 5 9781
mp 469 9782 2135
mp 9684 9749 9783
spec 9750 1 9781
mp 624 9785 2135
mp 9676 9784 9786
intro 9787
intro 9788
gen 9789
gen 9790
gen 9791
gen 9792
gen 9793
mp 631 9668 9794
intro 9795
mp 307 2135 2135
intro 9797
intro 9798
mp 324 2135 9799
intro 9800
dne 9801
mp 307 2135 9802
mp 322 2135 2135
intro 9804
intro 9805
mp 324 2135 9806
intro 9807
dne 9808
spec 9679 1 2135
* 428 5
+ 9811 17
= 9812 1
subst 4332 127 318 2135 4334
= 9812 42
= 470 461
spec 66 303 2135
spec 9816 1 9817
refl 309
law 9819
subst 9815 308 317 9818 9820
subst 9813 318 127 9814 9821
mp 310 9810 9822
intro 9823
mp 9681 2135 9824
intro 9825
gen 9826
mp 321 9809 9827
intro 9828
dne 9829
mp 313 9803 9830
intro 9831
intro 9832
gen 9833
gen 9834
gen 9835
gen 9836
mp 612 9796 9837
intro 9838
imp 573 89
all 9840
+ 568 17
= 569 9842
= 7835 5625
imp 9844 2799
+ 1 364
= 9846 13
= 364 5
imp 9847 9848
all 9849
spec 46 112 2135
spec 9850 17 9851
spec 9845 568 9852
* 563 17
+ 9854 127
= 9855 1
= 512 1
* 563 1
+ 9858 112
+ 9854 112
= 9859 9860
imp 264 2202
imp 121 9862
spec 214 5 2135
spec 9863 1 9864
= 665 563
imp 9866 89
all 9867
imp 9868 89
= 562 1626
imp 9870 89
all 9871
imp 9872 89
+ 8615 112
= 9874 512
+ 9858 127
= 9876 512
imp 9877 204
imp 9875 9878
imp 9873 9879
= 1698 2845
imp 9881 89
all 9882
imp 9883 89
+ 8719 127
= 9885 519
* 1626 1
+ 9887 364
= 9888 519
imp 9889 204
imp 9886 9890
imp 9884 9891
all 9892
= 1962 3056
imp 9894 89
all 9895
imp 9896 89
+ 8920 364
= 9898 690
* 2845 1
+ 9900 17
= 9901 690
imp 9902 204
imp 9899 9903
imp 9897 9904
all 9905
all 9906
s 757
= 562 9908
imp 9909 89
all 9910
imp 9911 89
* 3056 5
+ 9913 112
= 9914 757
* 3056 1
+ 9916 17
= 9917 757
imp 9918 204
imp 9915 9919
imp 9912 9920
all 9921
all 9922
all 9923
= 569 785
= 572 785
imp 9926 204
imp 9925 9927
imp 567 9928
all 9929
all 9930
all 9931
all 9932
spec 581 364 2135
spec 9933 127 9934
spec 9924 17 9935
spec 9907 112 9936
spec 9893 1 9937
spec 9880 5 9938
mp 9869 9939 2135
mp 573 9940 2135
mp 570 9941 2135
mp 108 9865 9942
= 1698 1626
imp 9944 89
all 9945
imp 9946 89
= 9855 512
= 9859 512
imp 9949 264
imp 9948 9950
imp 9947 9951
= 1962 2845
imp 9953 89
all 9954
imp 9955 89
+ 8719 364
= 9957 519
+ 9887 127
= 9959 519
imp 9960 204
imp 9958 9961
imp 9956 9962
all 9963
= 2978 3056
imp 9965 89
all 9966
imp 9967 89
+ 8920 512
= 9969 690
imp 9970 9903
imp 9968 9971
all 9972
all 9973
spec 9924 112 9935
spec 9974 17 9975
spec 9964 5 9976
spec 9952 1 9977
mp 567 9978 2135
mp 570 9979 2135
mp 573 9980 2135
mp 204 9943 9981
subst 2815 5 1 9982 3000
subst 3308 1 5 9983 3316
refl 9842
law 9985
subst 9861 5 1 9984 9986
= 1 9874
refl 572
law 9989
subst 9988 572 364 2135 9990
subst 9857 572 9842 9987 9991
subst 9856 364 9842 9992 2135
mp 9843 9853 9993
mp 2798 2135 9994
intro 9995
gen 9996
mp 9841 2135 9997
intro 9998
dne 9999
mp 37 2135 10000
intro 10001
gen 10002
mp 590 2135 10003
intro 10004
dne 10005
intro 10006
mp 598 2135 2135
intro 10008
intro 10009
mp 600 2135 10010
intro 10011
dne 10012
mp 598 10007 10013
intro 10014
mp 287 2135 2135
intro 10016
intro 10017
mp 600 2135 10018
intro 10019
dne 10020
mp 287 10015 10021
intro 10022
mp 601 10023 2135
intro 10024
mp 591 2135 2135
intro 10026
intro 10027
mp 593 2135 10028
intro 10029
dne 10030
mp 591 10025 10031
intro 10032
mp 586 2135 2135
intro 10034
intro 10035
mp 593 2135 10036
intro 10037
dne 10038
mp 586 10033 10039
intro 10040
mp 594 10041 2135
intro 10042
intro 10043
gen 10044
gen 10045
gen 10046
gen 10047
mp 607 9839 10048
intro 10049
s 9855
+ 10051 1
= 10052 9855
imp 10053 89
all 10054
imp 10055 89
spec 181 569 2135
+ 9874 1
= 10058 9855
imp 10059 89
all 10060
imp 10061 89
= 10052 9874
imp 10063 89
all 10064
imp 10065 89
* 1626 112
+ 10067 364
s 10068
+ 10069 1
* 1626 17
+ 10071 127
= 10070 10072
imp 10073 89
all 10074
imp 10075 89
+ 10072 1
= 10077 5
imp 10078 89
all 10079
imp 10080 89
= 10070 5
imp 10082 89
all 10083
imp 10084 89
imp 10081 10085
imp 10076 10086
* 2845 127
+ 10088 512
s 10089
+ 10090 1
= 10091 17
imp 10092 89
all 10093
imp 10094 89
= 10091 5
imp 10096 89
all 10097
imp 10098 89
imp 108 10099
imp 10095 10100
all 10101
s 569
spec 125 10103 2135
spec 10102 572 10104
spec 10087 569 10105
+ 9854 563
+ 10107 1
= 10108 9874
imp 10109 89
all 10110
imp 10111 89
= 10052 10107
imp 10113 89
all 10114
imp 10115 89
+ 10067 1626
= 10070 10117
imp 10118 89
all 10119
imp 10120 89
+ 10117 1
= 10122 5
imp 10123 89
all 10124
imp 10125 89
imp 10126 10085
imp 10121 10127
+ 568 561
spec 10102 10129 10104
spec 10128 572 10130
+ 9854 561
+ 10132 1
= 10133 10107
imp 10134 89
all 10135
imp 10136 89
= 10052 10132
imp 10138 89
all 10139
imp 10140 89
+ 10067 563
= 10070 10142
imp 10143 89
all 10144
imp 10145 89
+ 10142 1
= 10147 5
imp 10148 89
all 10149
imp 10150 89
imp 10151 10085
imp 10146 10152
+ 568 283
spec 10102 10154 10104
spec 10153 10129 10155
= 10103 10154
= 10051 1
imp 10158 10085
spec 110 10103 2135
spec 10159 10154 10160
= 1 10132
addS 568 112
law 10163
refl 10154
law 10165
subst 10162 10154 10103 10164 10166
mp 10157 10161 10167
mp 10141 10156 10168
+ 9854 1
= 10170 9854
imp 10171 89
all 10172
imp 10173 89
+ 10067 1
= 10175 10067
imp 10176 89
all 10177
imp 10178 89
+ 10067 5
= 10147 10180
imp 10181 89
all 10182
imp 10183 89
imp 3822 10184
imp 10179 10185
+ 10088 1
= 10187 10088
imp 10188 89
all 10189
imp 10190 89
+ 10088 17
+ 10192 1
+ 10088 5
= 10193 10194
imp 10195 89
all 10196
imp 10197 89
imp 108 10198
imp 10191 10199
all 10200
* 3056 364
+ 10202 1
= 10203 112
imp 10204 89
all 10205
imp 10206 89
+ 10202 17
+ 10208 1
= 10209 135
imp 10210 89
all 10211
imp 10212 89
imp 108 10213
imp 10207 10214
all 10215
all 10216
spec 144 568 2135
spec 10217 568 10218
spec 10201 283 10219
spec 10186 561 10220
spec 92 568 2135
mp 10174 10221 10222
mp 567 10223 2135
mp 10137 10169 10224
mp 10116 10131 10225
+ 8615 1
= 10227 9874
imp 10228 89
all 10229
imp 10230 89
= 10108 8615
imp 10232 89
all 10233
imp 10234 89
= 10122 10071
imp 10236 89
all 10237
imp 10238 89
+ 10071 1
= 10240 5
imp 10241 89
all 10242
imp 10243 89
imp 10244 10126
imp 10239 10245
+ 10088 2845
+ 10247 1
= 10248 17
imp 10249 89
all 10250
imp 10251 89
= 10248 5
imp 10253 89
all 10254
imp 10255 89
imp 108 10256
imp 10252 10257
all 10258
spec 125 10129 2135
spec 10259 571 10260
spec 10246 572 10261
* 563 168
+ 10263 1
= 10264 8615
imp 10265 89
all 10266
imp 10267 89
= 10108 10263
imp 10269 89
all 10270
imp 10271 89
* 1626 283
= 10122 10273
imp 10274 89
all 10275
imp 10276 89
+ 10273 1
= 10278 5
imp 10279 89
all 10280
imp 10281 89
imp 10282 10126
imp 10277 10283
* 561 6
spec 10259 10285 10260
spec 10284 571 10286
= 10129 10285
= 10107 1
imp 10289 10126
spec 110 10129 2135
spec 10290 10285 10291
= 1 10263
mulS 561 5
law 10294
refl 10285
law 10296
subst 10293 10285 10129 10295 10297
mp 10288 10292 10298
mp 10272 10287 10299
= 1698 563
imp 10301 89
all 10302
imp 10303 89
= 1962 1626
imp 10305 89
all 10306
imp 10307 89
= 10278 8719
imp 10309 89
all 10310
imp 10311 89
imp 1568 10312
imp 10308 10313
= 2978 2845
imp 10315 89
all 10316
imp 10317 89
* 2845 17
+ 10319 1
= 10320 8920
imp 10321 89
all 10322
imp 10323 89
imp 108 10324
imp 10318 10325
all 10326
= 3127 112
imp 10328 89
all 10329
imp 10330 89
* 3056 17
+ 10332 1
= 10333 148
imp 10334 89
all 10335
imp 10336 89
imp 108 10337
imp 10331 10338
all 10339
all 10340
spec 157 561 2135
spec 10341 561 10342
spec 10327 6 10343
spec 10314 1 10344
spec 92 561 2135
mp 10304 10345 10346
mp 186 10347 2135
mp 10268 10300 10348
mp 10235 10262 10349
= 572 572
spec 10229 17 2135
mp 10351 10352 9990
intro 10353
mp 10231 10350 10354
mp 10112 10226 10355
mp 10066 10106 10356
= 572 569
= 9874 1
imp 10359 10081
spec 110 572 2135
spec 10360 569 10361
= 1 9855
refl 569
law 10364
subst 10363 569 364 2135 10365
subst 10359 364 569 10366 2135
mp 10358 10362 10367
mp 10062 10357 10368
mp 10056 10057 10369
intro 10370
imp 204 89
spec 559 1 2135
spec 558 5 10373
mp 10372 10374 2135
mp 186 10371 10375
intro 10376
dne 10377
intro 10378
intro 10379
intro 10380
gen 10381
gen 10382
gen 10383
gen 10384
gen 10385
gen 10386
mp 582 10050 10387
intro 10388
imp 272 264
spec 206 5 2135
spec 10390 1 10391
mp 200 10392 2135
mp 204 3929 10393
imp 2202 121
spec 110 5 2135
spec 10395 1 10396
mp 104 10397 3961
mp 108 2135 10398
intro 10399
mp 3927 10394 10400
intro 10401
gen 10402
gen 10403
mp 560 10389 10404
intro 10405
+ 5 317
= 10407 127
spec 9342 317 2135
* 5 428
+ 17 10410
= 10411 1
spec 5714 317 5715
subst 10412 318 127 9814 10413
mp 10408 10409 10414
intro 10415
mp 9344 2135 10416
intro 10417
gen 10418
mp 321 9809 10419
intro 10420
dne 10421
intro 10422
gen 10423
gen 10424
gen 10425
gen 10426
mp 557 10406 10427
intro 10428
* 6 364
s 10430
* 10431 1
* 1460 17
s 10433
= 10432 10434
imp 10435 89
all 10436
imp 10437 89
imp 3339 10438
all 10439
imp 10440 89
all 10441
imp 204 368
imp 229 10443
all 10444
* 6 512
s 10446
* 10447 1
* 1131 17
s 10449
= 10448 10450
imp 10451 89
all 10452
imp 10453 89
imp 423 10454
all 10455
imp 10456 89
all 10457
imp 10458 89
imp 10445 10459
imp 359 10460
spec 442 17 2135
spec 10461 5 10462
mp 493 10463 2135
mp 500 10464 2135
+ 1465 112
= 5 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 9688 10471
imp 10472 89
imp 699 8868
imp 683 10474
all 10475
all 10476
imp 10477 89
imp 10473 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
s 9811
* 427 364
+ 10485 17
* 10484 10486
+ 364 10487
= 10488 462
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
imp 460 10493
imp 10494 89
* 1112 112
s 10496
* 1111 519
+ 10498 127
* 10497 10499
+ 519 10500
= 10501 521
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 518 10506
imp 10507 89
imp 528 10508
imp 511 10509
all 10510
all 10511
imp 10512 89
imp 10495 10513
imp 10514 89
s 308
* 302 127
+ 10517 5
* 10516 10518
+ 127 10519
spec 10481 10520 2135
= 25 427
imp 10522 89
all 10523
imp 10524 89
imp 121 3386
spec 175 5 2135
spec 10526 302 10527
= 128 427
imp 10529 89
all 10530
imp 10531 89
= 25 127
imp 10533 89
all 10534
imp 10535 89
imp 3686 121
imp 1361 10537
= 128 17
imp 10539 89
all 10540
imp 10541 89
imp 108 635
imp 10542 10543
all 10544
spec 125 5 2135
spec 10545 112 10546
spec 10538 302 10547
mp 10536 10548 2135
+ 717 1
= 10550 427
imp 10551 89
all 10552
imp 10553 89
= 128 717
imp 10555 89
all 10556
imp 10557 89
= 2206 1173
imp 10559 89
all 10560
imp 10561 89
+ 1173 1
= 10563 5
imp 10564 89
all 10565
imp 10566 89
imp 10567 3686
imp 10562 10568
spec 7049 1188 7050
spec 10569 302 10570
= 112 1188
imp 3047 3686
spec 110 112 2135
spec 10573 1188 10574
= 1 717
spec 56 112 2135
refl 1188
law 10578
subst 10576 1188 112 10577 10579
mp 10572 10575 10580
mp 10558 10571 10581
= 216 283
imp 10583 89
all 10584
imp 10585 89
= 216 561
imp 10587 89
all 10588
imp 10589 89
= 10563 568
imp 10591 89
all 10592
imp 10593 89
imp 3686 10594
imp 10590 10595
= 216 563
imp 10597 89
all 10598
imp 10599 89
+ 732 1
= 10601 8615
imp 10602 89
all 10603
imp 10604 89
imp 108 10605
imp 10600 10606
all 10607
= 10601 148
imp 10609 89
all 10610
imp 10611 89
imp 108 10612
imp 493 10613
all 10614
all 10615
spec 157 51 2135
spec 10616 168 10617
spec 10608 112 10618
spec 10596 112 10619
spec 220 17 2135
mp 10586 10620 10621
mp 2189 10622 5777
mp 10554 10582 10623
mp 10532 10549 10624
mp 10525 10528 10625
mp 460 2135 10626
* 1 10518
+ 10628 127
* 10629 303
+ 10630 5
= 10520 10631
spec 10490 10629 2135
s 470
* 10634 10486
+ 364 10635
* 1 10486
+ 10637 364
* 10638 428
+ 10639 17
= 10636 10640
s 9689
* 1459 512
+ 10643 5
* 10642 10644
+ 512 10645
* 1 10644
+ 10647 512
* 10648 1460
+ 10649 5
= 10646 10650
all 10651
s 9708
* 1111 17
+ 10654 5
* 10653 10655
+ 17 10656
* 1 10655
+ 10658 17
* 10659 1112
+ 10660 5
= 10657 10661
all 10662
all 10663
spec 455 302 2135
spec 10664 127 10665
spec 10652 5 10666
spec 10641 1 10667
mp 10632 10633 10668
intro 10669
mp 10492 10627 10670
intro 10671
mp 10495 2135 10672
= 9751 10500
imp 10674 89
all 10675
imp 10676 89
* 796 1
= 10678 5
imp 10679 89
all 10680
imp 10681 89
= 6226 802
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 800 10687
imp 10688 89
imp 10682 10689
imp 809 10690
+ 10643 112
* 10434 10692
* 6773 1
= 10694 5
imp 10695 89
all 10696
imp 10697 89
= 6408 6779
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 6777 10703
imp 10704 89
imp 10698 10705
imp 6786 10706
all 10707
* 780 1
= 10709 5
imp 10710 89
all 10711
imp 10712 89
+ 785 5
= 10714 993
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 992 10719
imp 10720 89
imp 10713 10721
imp 1000 10722
all 10723
all 10724
+ 955 5
= 10726 462
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 460 10731
imp 10732 89
imp 474 10733
imp 7714 10734
all 10735
all 10736
all 10737
spec 488 512 2135
spec 10738 364 10739
spec 10725 5 10740
spec 10708 1 10741
spec 10691 10693 10742
mp 528 10743 2135
= 9751 10497
imp 10745 89
all 10746
imp 10747 89
* 1643 127
s 10749
= 10678 10750
imp 10751 89
all 10752
imp 10753 89
* 10750 5
= 10678 10755
imp 10756 89
all 10757
imp 10758 89
imp 10754 10759
= 10694 17
imp 10761 89
all 10762
imp 10763 89
= 10694 69
imp 10765 89
all 10766
imp 10767 89
imp 10764 10768
all 10769
spec 249 10431 2135
spec 10770 10434 10771
spec 10760 10692 10772
= 7 512
imp 10774 89
all 10775
imp 10776 89
* 4358 1
= 10778 10750
imp 10779 89
all 10780
imp 10781 89
imp 10777 10782
spec 10783 5 2135
mp 511 10784 2135
mp 10748 10773 10785
mp 10677 10744 10786
intro 10787
intro 10788
gen 10789
gen 10790
mp 10512 10673 10791
intro 10792
mp 10515 10521 10793
intro 10794
mp 10483 2135 10795
intro 10796
gen 10797
mp 10442 10465 10798
intro 10799
dne 10800
intro 10801
intro 10802
intro 10803
gen 10804
gen 10805
gen 10806
gen 10807
mp 552 10429 10808
intro 10809
mp 460 2135 2135
intro 10811
intro 10812
mp 468 2135 10813
intro 10814
dne 10815
mp 460 2135 10816
mp 466 2135 2135
intro 10818
intro 10819
mp 468 2135 10820
intro 10821
dne 10822
+ 512 17
= 10824 10466
imp 10825 89
all 10826
imp 10827 89
= 9689 17
imp 10829 89
all 10830
+ 519 112
+ 1117 127
= 10832 10833
imp 10834 89
all 10835
imp 10836 89
* 8 1460
+ 10838 112
= 10824 10839
spec 10835 8 2135
* 18 1112
+ 10842 127
= 5625 10843
* 5 1460
+ 10845 112
subst 2809 512 10846 2135 2811
* 17 1112
+ 10848 127
+ 10849 1
= 10850 10843
* 1112 5
= 1 10852
refl 9689
law 10854
subst 10853 9689 17 2135 10855
subst 3697 17 9689 10856 3699
+ 10849 10852
= 10858 1
* 127 364
* 1 10860
* 1 364
* 5 10860
* 5 364
+ 10864 112
+ 10863 10865
+ 5 10866
+ 10862 10867
+ 10861 10868
+ 1 10869
= 1 10843
= 10843 1
+ 10863 10864
+ 5 10873
+ 10862 10874
+ 10861 10875
+ 1 10876
+ 10877 112
* 364 512
* 5 10879
* 5 512
* 17 10879
* 17 512
+ 10882 10883
+ 17 10884
+ 10881 10885
+ 10880 10886
+ 5 10887
+ 10888 127
= 10889 1
+ 10876 112
+ 1 10891
+ 10887 127
+ 5 10893
= 10894 8
= 10893 1
+ 10875 112
+ 10861 10897
+ 10886 127
+ 10880 10899
+ 10880 1
= 10900 10901
= 10899 1
+ 10874 112
+ 10862 10904
+ 10885 127
+ 10881 10906
+ 10881 1
= 10907 10908
= 10906 1
+ 10873 112
+ 5 10911
+ 10884 127
+ 17 10913
= 10914 25
+ 10884 1
+ 10883 1
+ 10882 10917
= 10916 10918
* 512 519
* 112 10920
+ 10921 5
+ 10922 1
+ 10921 8
= 10923 10924
all 10925
spec 23 10863 2135
spec 10926 10864 10927
spec 10919 112 10928
refl 10912
law 10930
subst 10915 10911 10866 10929 10931
+ 10885 1
+ 17 10916
= 10933 10934
spec 5636 10873 5637
spec 10935 112 10936
subst 10910 10912 10867 10932 10937
refl 10905
law 10939
subst 10909 10904 10867 10938 10940
+ 10886 1
+ 10881 10933
= 10942 10943
* 17 519
+ 10945 5
+ 10946 1
+ 10945 8
= 10947 10948
all 10949
spec 23 10862 2135
spec 10950 10874 10951
spec 10944 112 10952
subst 10903 10905 10868 10941 10953
refl 10898
law 10955
subst 10902 10897 10868 10954 10956
+ 10887 1
+ 10880 10942
= 10958 10959
* 17 10920
+ 10961 5
+ 10962 1
+ 10961 8
= 10963 10964
all 10965
spec 23 10861 2135
spec 10966 10875 10967
spec 10960 112 10968
subst 10896 10898 10869 10957 10969
refl 10892
law 10971
subst 10895 10891 10869 10970 10972
+ 10888 1
+ 5 10958
= 10974 10975
spec 22 10876 8301
spec 10976 112 10977
subst 10890 10892 10870 10973 10978
= 10843 7835
= 10842 1
+ 10860 364
+ 51 10982
* 13 10983
+ 10879 512
+ 51 10985
* 5601 10986
= 10987 1
+ 10861 10862
+ 1 10989
+ 10990 10874
+ 10880 10881
+ 5 10992
+ 10993 10885
= 10994 1
+ 10989 10874
+ 1 10996
+ 10992 10885
+ 5 10998
= 10999 8
+ 10992 1
+ 10880 10908
= 11001 11002
spec 10966 10862 10967
spec 11003 10874 11004
refl 10997
law 11006
subst 11000 10996 10876 11005 11007
+ 10993 1
+ 5 11001
= 11009 11010
spec 22 10989 8301
spec 11011 10874 11012
subst 10995 10997 10877 11008 11013
* 1 10983
* 5 10983
+ 11015 11016
* 5 10986
* 17 10986
+ 11018 11019
= 11020 1
+ 10990 11016
+ 10993 11019
= 11023 11009
= 11019 1
* 5 51
* 5 10982
+ 11026 11027
* 17 51
* 17 10985
+ 11029 11030
= 11031 1
+ 5 11027
+ 17 11030
= 11034 25
+ 10879 1
* 17 11036
+ 10882 70
= 11037 11038
* 112 8
+ 148 238
= 11040 11041
all 11042
spec 74 5 2135
spec 11043 10860 11044
spec 11039 364 11045
refl 11033
law 11047
subst 11035 11027 10873 11046 11048
+ 1 11030
= 11031 11050
spec 53 5 2135
refl 11028
law 11053
subst 11051 11026 5 11052 11054
subst 11032 11033 10874 11049 11055
* 17 216
+ 11029 70
= 11057 11058
spec 11043 51 11044
spec 11059 10982 11060
subst 11025 11028 10874 11056 11061
refl 11022
law 11063
subst 11024 11016 10874 11062 11064
+ 1 11019
= 11020 11066
= 11018 1
* 1 10982
+ 52 11069
* 5 10985
+ 11026 11071
= 11072 1
+ 1 11069
+ 5 11071
= 11075 8
* 5 11036
+ 10880 59
= 11077 11078
spec 74 1 2135
spec 73 10860 11080
spec 11079 364 11081
refl 11074
law 11083
subst 11076 11069 10989 11082 11084
+ 1 11071
= 11072 11086
spec 53 1 2135
refl 11070
law 11089
subst 11087 52 1 11088 11090
subst 11073 11074 10990 11085 11091
* 5 216
+ 11026 59
= 11093 11094
spec 73 51 11080
spec 11095 10982 11096
subst 11068 11070 10990 11092 11097
refl 11017
law 11099
subst 11067 11015 10990 11098 11100
subst 11021 11022 10991 11065 11101
* 5601 1
+ 59 70
= 11103 11104
spec 80 1 2135
spec 79 5 11106
spec 11105 10983 11107
subst 10988 11017 10991 11102 11108
subst 10988 10991 10877 11014 11109
* 13 1460
* 5601 1112
= 11112 11103
= 1112 1
+ 10982 51
+ 10985 51
= 11116 1
+ 51 364
+ 10860 11118
+ 10879 216
+ 51 11036
= 11120 11121
+ 10920 8
+ 10920 1
+ 5 11124
= 11123 11125
all 11126
spec 34 10860 2135
spec 11127 51 11128
spec 11122 364 11129
+ 364 51
+ 10860 11131
+ 512 51
+ 10879 11133
= 11134 11036
+ 1 512
= 2820 11136
spec 15 364 2135
spec 11137 51 11138
refl 11132
law 11140
subst 11135 11131 11118 11139 11141
+ 10985 1
+ 10879 2820
= 11143 11144
+ 10920 5
+ 11146 1
= 11147 11123
all 11148
spec 23 10860 2135
spec 11149 364 11150
spec 11145 51 11151
subst 11117 11132 11119 11142 11152
subst 11117 11119 10983 11130 11153
s 10982
= 1 11116
+ 10982 0
s 11157
+ 10985 0
s 11159
= 11160 193
add0 10982
law 11162
refl 11158
law 11164
subst 11161 11157 10982 11163 11165
addS 10982 0
law 11167
subst 11117 11158 11155 11166 11168
refl 11115
law 11170
subst 11156 11115 11155 11169 11171
= 1112 193
= 1111 1
+ 51 127
* 11175 364
* 11118 512
= 11177 1
+ 364 10860
spec 11137 10860 11138
+ 1173 10860
+ 934 10879
+ 1 10879
= 11182 11183
spec 56 364 2135
refl 11181
law 11186
subst 11184 1173 364 11185 11187
* 11118 1
* 364 1
+ 55 11190
= 11189 11191
spec 7628 127 7629
spec 11192 364 11193
subst 11178 11181 11179 11188 11194
subst 11178 11179 10982 11180 11195
* 1 512
= 1111 11197
= 563 1
+ 127 51
= 2206 9846
spec 15 127 2135
spec 11201 51 11202
= 1 11131
= 11131 1
s 5814
s 5815
= 11207 193
refl 11206
law 11209
subst 11208 5814 127 5833 11210
addS 127 0
law 11212
subst 11205 11206 561 11211 11213
refl 11200
law 11215
subst 11204 11200 561 11214 11216
subst 11199 11200 11175 11203 11217
refl 1459
law 11219
subst 11198 561 11175 11218 11220
subst 11174 11176 10982 11196 11221
refl 1460
law 11223
subst 11173 1459 10982 11222 11224
subst 11114 11155 11115 11172 11225
subst 11114 11115 10983 11154 11226
refl 11111
law 11228
subst 11113 1460 10983 11227 11229
= 10842 1117
refl 10838
law 11232
subst 11231 8 13 6393 11233
subst 10981 11111 10984 11230 11234
subst 10981 10984 10877 11110 11235
refl 10839
law 11237
subst 10980 10838 10877 11236 11238
subst 10872 10878 10870 10979 11239
subst 10871 10839 10870 11240 11238
+ 10867 10990
+ 10883 127
+ 10882 11243
+ 17 11244
+ 11245 10993
= 11246 1
+ 10862 10866
+ 10861 11248
+ 1 11249
+ 5 11250
+ 10881 11244
+ 10880 11252
+ 5 11253
+ 17 11254
= 11255 1
+ 5 11249
+ 1 11257
+ 17 11253
+ 5 11259
= 11260 8
= 11259 1
+ 5 11248
+ 10861 11263
+ 17 11252
+ 10880 11265
= 11266 10901
+ 17 10908
+ 10881 25
= 11268 11269
spec 5616 10862 5617
spec 11270 10866 11271
refl 11264
law 11273
subst 11267 11263 10868 11272 11274
+ 17 10901
+ 10880 25
= 11276 11277
spec 5616 10861 5617
spec 11278 11248 11279
subst 11262 11264 10869 11275 11280
refl 11258
law 11282
subst 11261 11257 10869 11281 11283
spec 32 11249 6405
subst 11256 11258 10870 11284 11285
+ 10866 10990
+ 5 11287
+ 11244 10993
+ 17 11289
= 11290 25
= 11289 1
+ 10862 10865
+ 10861 11293
+ 1 11294
+ 10863 11295
+ 10881 11243
+ 10880 11297
+ 5 11298
+ 10882 11299
= 11300 1
+ 10863 11294
+ 1 11302
+ 10882 11298
+ 5 11304
= 11305 8
= 11304 1
+ 10863 11293
+ 10861 11308
+ 10882 11297
+ 10880 11310
= 11311 10901
+ 10882 10908
+ 10882 1
+ 10881 11314
= 11313 11315
+ 10921 1
+ 5 11317
= 10924 11318
all 11319
spec 34 10863 2135
spec 11320 10862 11321
spec 11316 10865 11322
refl 11309
law 11324
subst 11312 11308 11248 11323 11325
+ 10882 10901
+ 10880 11314
= 11327 11328
spec 11320 10861 11321
spec 11329 11293 11330
subst 11307 11309 11249 11326 11331
refl 11303
law 11333
subst 11306 11302 11249 11332 11334
+ 10882 8
+ 5 11314
= 11336 11337
spec 11320 1 11321
spec 11338 11294 11339
subst 11301 11303 11250 11335 11340
+ 10865 10990
+ 10863 11342
+ 11243 10993
+ 10882 11344
= 11345 11314
= 11344 1
+ 10862 112
+ 10861 11348
+ 1 11349
+ 10864 11350
+ 10881 127
+ 10880 11352
+ 5 11353
+ 10883 11354
= 11355 1
+ 10864 11349
+ 1 11357
+ 10883 11353
+ 5 11359
= 11360 8
= 11359 1
+ 10864 11348
+ 10861 11363
+ 10883 11352
+ 10880 11365
= 11366 10901
+ 10883 10908
+ 10881 10917
= 11368 11369
* 112 519
+ 11371 8
+ 11371 1
+ 5 11373
= 11372 11374
all 11375
spec 34 10864 2135
spec 11376 10862 11377
spec 11370 112 11378
refl 11364
law 11380
subst 11367 11363 11293 11379 11381
+ 10883 10901
+ 10880 10917
= 11383 11384
spec 11376 10861 11377
spec 11385 11348 11386
subst 11362 11364 11294 11382 11387
refl 11358
law 11389
subst 11361 11357 11294 11388 11390
+ 10883 8
+ 5 10917
= 11392 11393
spec 11376 1 11377
spec 11394 11349 11395
subst 11356 11358 11295 11391 11396
+ 112 10990
+ 10864 11398
+ 127 10993
+ 10883 11400
= 11401 10917
= 11400 1
+ 112 10989
+ 1 11404
+ 127 10992
+ 5 11406
= 11407 8
= 11406 1
+ 112 10862
+ 10861 11410
+ 127 10881
+ 10880 11412
= 11413 10901
= 128 7835
spec 15 112 2135
spec 11415 10862 11416
refl 11411
law 11418
subst 11414 11410 11348 11417 11419
+ 127 10901
+ 10880 128
= 11421 11422
+ 364 8
+ 5 2206
= 11424 11425
all 11426
spec 34 112 2135
spec 11427 10861 11428
spec 11423 10862 11429
subst 11409 11411 11349 11420 11430
refl 11405
law 11432
subst 11408 11404 11349 11431 11433
+ 127 8
+ 5 128
= 11435 11436
spec 11427 1 11428
spec 11437 10989 11438
subst 11403 11405 11350 11434 11439
refl 11399
law 11441
subst 11402 11398 11350 11440 11442
+ 11243 1
+ 10883 128
= 11444 11445
+ 11371 5
+ 11447 1
= 11448 11372
all 11449
spec 23 10864 2135
spec 11450 112 11451
spec 11446 10990 11452
subst 11347 11399 11351 11443 11453
subst 11347 11351 11295 11397 11454
refl 11343
law 11456
subst 11346 11342 11295 11455 11457
+ 11244 1
+ 10882 11444
= 11459 11460
spec 10926 10865 10927
spec 11461 10990 11462
subst 11292 11343 11296 11458 11463
subst 11292 11296 11250 11341 11464
refl 11288
law 11466
subst 11291 11287 11250 11465 11467
+ 11245 1
+ 17 11459
= 11469 11470
spec 5636 10866 5637
spec 11471 10990 11472
subst 11247 11288 11251 11468 11473
subst 11247 11251 10870 11286 11474
+ 10867 9689
+ 11245 10852
= 11477 11469
= 10852 1
* 10983 1
* 10986 5
= 11481 1
* 10982 1
+ 55 11483
* 10985 5
+ 7605 11485
= 11486 1
+ 1 11483
+ 5 11485
= 11489 8
= 11485 1
* 10860 1
+ 11492 11190
* 10879 5
* 512 5
+ 11494 11495
= 11496 1
+ 10861 11190
+ 10880 11495
= 11499 10901
* 512 1
= 11501 11197
spec 66 364 2135
spec 11502 1 11503
refl 11498
law 11505
subst 11500 11190 10862 11504 11506
+ 1 11495
= 11496 11508
= 11494 1
* 127 10862
* 364 10881
= 11512 1
* 1 127
* 11514 364
* 10864 1
* 5 11190
= 11516 11517
spec 86 1 2135
spec 85 127 11519
spec 11518 364 11520
* 127 1
* 11522 364
* 364 5
* 11524 512
= 11525 11197
= 11190 10862
spec 66 127 2135
spec 11527 1 11528
refl 11523
law 11530
subst 11526 11522 11514 11529 11531
= 1 11525
* 11524 1
* 364 59
= 11534 11535
* 11495 1
* 512 59
= 11537 11538
all 11539
spec 86 127 2135
spec 11540 1 11541
spec 11536 364 11542
subst 11533 11523 11511 11543 11531
subst 11513 11523 11515 11532 11544
subst 11513 11515 10861 11521 11545
* 127 11190
* 364 11495
= 11548 11190
refl 11547
law 11550
subst 11549 11190 10862 11504 11551
* 10879 1
* 364 11501
= 11553 11554
spec 11540 364 11541
spec 11555 1 11556
subst 11510 11547 11511 11552 11557
subst 11510 11511 10861 11546 11558
refl 11493
law 11560
subst 11509 11492 10861 11559 11561
subst 11497 11498 10989 11507 11562
* 10985 1
+ 11553 11501
= 11564 11565
* 11146 1
* 10920 1
+ 11568 59
= 11567 11569
all 11570
spec 80 10860 2135
spec 11571 364 11572
spec 11566 1 11573
subst 11491 11493 10989 11563 11574
refl 11488
law 11576
subst 11490 11483 10989 11575 11577
+ 1 11485
= 11486 11579
spec 56 1 2135
refl 11484
law 11582
subst 11580 55 1 11581 11583
subst 11487 11488 10990 11578 11584
* 10986 1
+ 55 11564
= 11586 11587
spec 7628 10982 7629
spec 11588 1 11589
subst 11482 11484 10990 11585 11590
= 10852 64
subst 11592 1460 10983 11227 10855
subst 11479 11480 10990 11591 11593
refl 11476
law 11595
subst 11478 9689 10990 11594 11596
+ 1 10852
= 10858 11598
= 10849 1
= 10849 7835
= 10848 1
= 10848 70
refl 10845
law 11604
subst 11603 1460 10983 11227 11605
subst 11602 11016 10874 11062 11606
refl 10846
law 11608
subst 11601 10845 10874 11607 11609
subst 11600 10904 10867 10938 11610
+ 10846 9689
refl 11612
law 11613
subst 11599 10846 10867 11611 11614
subst 10859 11476 11242 11597 11615
subst 10859 11242 10870 11475 11616
subst 10859 10870 10839 11241 11617
subst 10851 9689 17 10857 11618
subst 10844 10846 512 10847 11619
mp 10840 10841 11620
intro 11621
mp 10837 2135 11622
intro 11623
gen 11624
mp 10831 2135 11625
intro 11626
dne 11627
mp 10828 2135 11628
intro 11629
gen 11630
mp 465 10823 11631
intro 11632
dne 11633
mp 479 10817 11634
intro 11635
intro 11636
intro 11637
gen 11638
gen 11639
gen 11640
gen 11641
gen 11642
mp 489 10810 11643
intro 11644
* 127 112
+ 11646 17
* 666 11647
+ 112 11648
= 11649 1
* 5 112
* 1 11651
* 17 112
* 1 11653
* 112 112
* 17 11655
* 1 11656
+ 17 11653
+ 5 11658
+ 11657 11659
+ 11654 11660
+ 11652 11661
+ 64 11662
* 5 11647
+ 11664 112
* 11665 561
+ 11666 17
= 1 11667
= 11667 1
+ 11657 11658
+ 11654 11670
+ 11652 11671
+ 64 11672
+ 11673 5
* 5 17
* 17 127
* 5 11676
* 112 127
* 5 11678
* 127 127
* 112 11680
* 5 11681
+ 112 11678
+ 11682 11683
+ 11679 11684
+ 11677 11685
+ 11675 11686
+ 11687 17
= 11688 1
+ 11672 5
+ 64 11690
+ 11686 17
+ 11675 11692
+ 11675 1
= 11693 11694
= 11692 1
+ 11671 5
+ 11652 11697
+ 11685 17
+ 11677 11699
+ 11677 1
= 11700 11701
= 11699 1
+ 11670 5
+ 11654 11704
+ 11684 17
+ 11679 11706
+ 11679 1
= 11707 11708
= 11706 1
+ 11658 5
+ 11657 11711
+ 11683 17
+ 11682 11713
+ 11682 1
= 11714 11715
= 11713 1
+ 5 11653
+ 17 11718
+ 112 25
= 11720 5633
all 11437
spec 34 17 2135
spec 11722 5 11723
spec 11721 11653 11724
+ 11653 5
+ 17 11726
+ 11678 17
+ 112 11728
= 11729 113
+ 11678 1
+ 1 11678
= 11731 11732
spec 15 11653 2135
spec 11733 5 11734
refl 11727
law 11736
subst 11730 11726 11718 11735 11737
+ 11683 1
+ 112 11731
= 11739 11740
+ 6030 1
= 11742 11435
all 11743
spec 23 17 2135
spec 11744 11653 11745
spec 11741 5 11746
subst 11717 11727 11719 11738 11747
subst 11717 11719 11659 11725 11748
refl 11712
law 11750
subst 11716 11711 11659 11749 11751
+ 11684 1
+ 11682 11739
= 11753 11754
* 364 364
* 127 11756
* 17 11757
+ 11758 5
+ 11759 1
+ 11758 8
= 11760 11761
all 11762
spec 23 11657 2135
spec 11763 11658 11764
spec 11755 5 11765
subst 11710 11712 11660 11752 11766
refl 11705
law 11768
subst 11709 11704 11660 11767 11769
+ 11685 1
+ 11679 11753
= 11771 11772
* 17 10860
+ 11774 5
+ 11775 1
+ 11774 8
= 11776 11777
all 11778
spec 23 11654 2135
spec 11779 11670 11780
spec 11773 5 11781
subst 11703 11705 11661 11770 11782
refl 11698
law 11784
subst 11702 11697 11661 11783 11785
+ 11686 1
+ 11677 11771
= 11787 11788
* 112 364
* 17 11790
+ 11791 5
+ 11792 1
+ 11791 8
= 11793 11794
all 11795
spec 23 11652 2135
spec 11796 11671 11797
spec 11789 5 11798
subst 11696 11698 11662 11786 11799
refl 11691
law 11801
subst 11695 11690 11662 11800 11802
+ 11687 1
+ 11675 11787
= 11804 11805
+ 11726 1
+ 11653 8
= 11807 11808
all 11809
spec 23 64 2135
spec 11810 11672 11811
spec 11806 5 11812
subst 11689 11691 11663 11803 11813
= 11667 42
= 11666 1
+ 11654 17
+ 64 11817
* 11818 5649
+ 11679 112
+ 11675 11820
* 11821 11175
= 11822 1
+ 64 11652
+ 11824 11671
+ 11675 11677
+ 11826 1
+ 11675 11701
= 11827 11828
spec 11810 11652 11811
spec 11829 11671 11830
* 64 5649
* 11817 5649
+ 11832 11833
* 11675 11175
* 11820 11175
+ 11835 11836
= 11837 1
+ 11824 11833
+ 11826 11836
= 11840 11827
= 11836 1
+ 11654 11657
+ 11843 11658
+ 11679 11682
+ 11845 1
+ 11679 11715
= 11846 11847
spec 11779 11657 11780
spec 11848 11658 11849
* 11654 5649
* 17 5649
+ 11851 11852
* 11679 11175
* 112 11175
+ 11854 11855
= 11856 1
+ 11843 11852
+ 11845 11855
= 11859 11846
= 11855 1
+ 11029 11653
* 112 51
+ 11863 11678
= 11864 11732
spec 53 17 2135
refl 11862
law 11867
subst 11865 11029 17 11866 11868
* 112 216
+ 11863 238
= 11870 11871
* 127 8
* 127 5
+ 11874 11522
= 11873 11875
all 11876
spec 74 17 2135
spec 11877 51 11878
spec 11872 112 11879
subst 11861 11862 11658 11869 11880
refl 11858
law 11882
subst 11860 11852 11658 11881 11883
+ 1 11855
= 11856 11885
= 11854 1
* 11654 51
* 11654 112
+ 11888 11889
* 11679 51
* 11679 127
+ 11891 11892
= 11893 1
+ 11654 11889
+ 11679 11892
= 11896 11708
= 11892 1
* 11653 112
* 1 11899
* 11678 127
* 5 11901
= 11902 59
* 11678 1
* 112 11522
= 11904 11905
* 11874 1
* 127 59
= 11907 11908
all 11909
spec 86 17 2135
spec 11910 112 11911
spec 11906 112 11912
refl 11900
law 11914
subst 11903 11899 11656 11913 11915
* 11679 1
* 5 11904
= 11917 11918
spec 85 11653 11519
spec 11919 112 11920
subst 11898 11900 11657 11916 11921
refl 11895
law 11923
subst 11897 11889 11657 11922 11924
+ 1 11892
= 11893 11926
spec 53 11654 2135
refl 11890
law 11929
subst 11927 11888 11654 11928 11930
subst 11894 11895 11843 11925 11931
* 11679 216
+ 11891 11917
= 11933 11934
* 11774 8
* 11774 5
* 11774 1
+ 11937 11938
= 11936 11939
all 11940
spec 74 11654 2135
spec 11941 51 11942
spec 11935 112 11943
subst 11887 11890 11843 11932 11944
refl 11853
law 11946
subst 11886 11851 11843 11945 11947
subst 11857 11858 11844 11884 11948
* 11820 1
+ 11917 238
= 11950 11951
* 11775 1
+ 11938 59
= 11953 11954
all 11955
spec 80 11654 2135
spec 11956 17 11957
spec 11952 5649 11958
subst 11842 11853 11844 11949 11959
subst 11842 11844 11671 11850 11960
refl 11839
law 11962
subst 11841 11833 11671 11961 11963
+ 1 11836
= 11837 11965
= 11835 1
* 64 51
* 64 112
+ 11968 11969
* 11675 51
* 11675 127
+ 11971 11972
= 11973 1
+ 64 11969
+ 11675 11972
= 11976 11694
* 11675 1
* 5 70
= 11978 11979
spec 85 5 11519
spec 11980 112 11981
refl 11975
law 11983
subst 11977 11969 11652 11982 11984
+ 1 11972
= 11973 11986
spec 53 64 2135
refl 11970
law 11989
subst 11987 11968 64 11988 11990
subst 11974 11975 11824 11985 11991
* 11675 216
+ 11971 11978
= 11993 11994
* 11653 8
* 11653 5
* 11653 1
+ 11997 11998
= 11996 11999
all 12000
spec 74 64 2135
spec 12001 51 12002
spec 11995 112 12003
subst 11967 11970 11824 11992 12004
refl 11834
law 12006
subst 11966 11832 11824 12005 12007
subst 11838 11839 11825 11964 12008
* 11821 1
+ 11978 11950
= 12010 12011
* 11726 1
+ 11998 59
= 12013 12014
all 12015
spec 80 64 2135
spec 12016 11817 12017
spec 12012 5649 12018
subst 11823 11834 11825 12009 12019
subst 11823 11825 11673 11831 12020
* 11818 283
* 11821 561
= 12023 12010
= 561 1
spec 11415 51 11416
= 1 11200
= 11200 1
= 11206 193
add0 112
law 12030
refl 5676
law 12032
subst 12029 5675 112 12031 12033
addS 112 0
law 12035
subst 12028 5676 283 12034 12036
refl 5622
law 12038
subst 12027 5622 283 12037 12039
subst 12025 5622 5649 12026 12040
refl 12022
law 12042
subst 12024 283 5649 12041 12043
* 1 561
= 11666 12045
= 11665 1
+ 64 11654
+ 12048 17
+ 11675 11679
+ 12050 1
+ 11675 11708
= 12051 12052
spec 11810 11654 11811
spec 12053 17 12054
= 11665 5625
= 11664 1
* 1 11718
* 5 25
+ 11675 59
= 12059 12060
spec 73 5 11080
spec 12061 11653 12062
= 11664 59
= 11647 1
= 11647 42
= 11522 11514
spec 66 112 2135
spec 12067 17 12068
refl 445
law 12070
subst 12066 348 11653 12069 12071
subst 12065 11726 11718 11735 12072
refl 448
law 12074
subst 12064 445 11718 12073 12075
subst 12057 12058 12048 12063 12076
refl 449
law 12078
subst 12056 448 12048 12077 12079
subst 12047 12049 11818 12055 12080
refl 450
law 12082
subst 12046 449 11818 12081 12083
subst 11816 12022 11819 12044 12084
subst 11816 11819 11673 12021 12085
refl 451
law 12087
subst 11815 450 11673 12086 12088
subst 11669 11674 11663 11814 12089
subst 11668 451 11663 12090 12088
+ 11657 11718
+ 11654 12092
+ 11652 12093
+ 64 12094
+ 17 12095
+ 17 11678
+ 11682 12097
+ 11679 12098
+ 11677 12099
+ 11675 12100
+ 112 12101
= 12102 1
+ 17 12094
+ 64 12104
+ 112 12100
+ 11675 12106
= 12107 11694
= 12106 1
+ 17 12093
+ 11652 12110
+ 112 12099
+ 11677 12112
= 12113 11701
= 12112 1
+ 17 12092
+ 11654 12116
+ 112 12098
+ 11679 12118
= 12119 11708
= 12118 1
+ 11657 11719
+ 112 12097
+ 11682 12123
= 12124 11715
refl 12122
law 12126
subst 12125 11719 11659 11725 12127
+ 112 11715
+ 11682 113
= 12129 12130
spec 11722 11657 11723
spec 12131 11718 12132
subst 12121 12122 11660 12128 12133
refl 12117
law 12135
subst 12120 12116 11660 12134 12136
+ 112 11708
+ 11679 113
= 12138 12139
spec 11722 11654 11723
spec 12140 12092 12141
subst 12115 12117 11661 12137 12142
refl 12111
law 12144
subst 12114 12110 11661 12143 12145
+ 112 11701
+ 11677 113
= 12147 12148
spec 11722 11652 11723
spec 12149 12093 12150
subst 12109 12111 11662 12146 12151
refl 12105
law 12153
subst 12108 12104 11662 12152 12154
+ 112 11694
+ 11675 113
= 12156 12157
spec 11722 64 11723
spec 12158 12094 12159
subst 12103 12105 11663 12155 12160
= 11649 113
= 11648 1
* 1 112
+ 1 12164
+ 51 12165
* 12166 11718
* 5 127
+ 5 12168
+ 51 12169
* 12170 12097
= 12171 1
+ 11652 11843
+ 64 12173
+ 11718 12174
+ 11677 11845
+ 11675 12176
+ 12097 12177
= 12178 1
+ 11657 11653
+ 11654 12180
+ 11652 12181
+ 64 12182
+ 5 12183
+ 11682 11678
+ 11679 12185
+ 11677 12186
+ 11675 12187
+ 17 12188
= 12189 1
+ 5 12182
+ 64 12191
+ 17 12187
+ 11675 12193
= 12194 11694
= 12193 1
+ 5 12181
+ 11652 12197
+ 17 12186
+ 11677 12199
= 12200 11701
= 12199 1
+ 5 12180
+ 11654 12203
+ 17 12185
+ 11679 12205
= 12206 11708
+ 17 11715
+ 11682 25
= 12208 12209
spec 5616 11657 5617
spec 12210 11653 12211
refl 12204
law 12213
subst 12207 12203 12092 12212 12214
+ 17 11708
+ 11679 25
= 12216 12217
spec 5616 11654 5617
spec 12218 12180 12219
subst 12202 12204 12093 12215 12220
refl 12198
law 12222
subst 12201 12197 12093 12221 12223
+ 17 11701
+ 11677 25
= 12225 12226
spec 5616 11652 5617
spec 12227 12181 12228
subst 12196 12198 12094 12224 12229
refl 12192
law 12231
subst 12195 12191 12094 12230 12232
+ 17 11694
+ 11675 25
= 12234 12235
spec 5616 64 5617
spec 12236 12182 12237
subst 12190 12192 12095 12233 12238
+ 11653 12174
+ 5 12240
+ 11678 12177
+ 17 12242
= 12243 25
= 12242 1
+ 11653 12173
+ 64 12246
+ 11678 12176
+ 11675 12248
= 12249 11694
= 12248 1
+ 11653 11843
+ 11652 12252
+ 11678 11845
+ 11677 12254
= 12255 11701
= 12254 1
+ 11653 11657
+ 11654 12258
+ 11678 11682
+ 11679 12260
= 12261 11708
spec 11733 11657 11734
refl 12259
law 12264
subst 12262 12258 12180 12263 12265
+ 11678 11708
+ 11679 11731
= 12267 12268
+ 10860 8
+ 10860 1
+ 5 12271
= 12270 12272
all 12273
spec 34 11653 2135
spec 12274 11654 12275
spec 12269 11657 12276
subst 12257 12259 12181 12266 12277
refl 12253
law 12279
subst 12256 12252 12181 12278 12280
+ 11678 11701
+ 11677 11731
= 12282 12283
spec 12274 11652 12275
spec 12284 11843 12285
subst 12251 12253 12182 12281 12286
refl 12247
law 12288
subst 12250 12246 12182 12287 12289
+ 11678 11694
+ 11675 11731
= 12291 12292
spec 12274 64 12275
spec 12293 12173 12294
subst 12245 12247 12183 12290 12295
refl 12241
law 12297
subst 12244 12240 12183 12296 12298
+ 12097 1
+ 17 11731
= 12300 12301
spec 5636 11653 5637
spec 12302 12174 12303
subst 12179 12241 12184 12299 12304
subst 12179 12184 12095 12239 12305
* 51 11718
* 12165 11718
+ 12307 12308
* 51 12097
* 12169 12097
+ 12310 12311
= 12312 1
+ 11718 12308
+ 12097 12311
= 12315 12300
= 12311 1
+ 11652 11657
+ 12048 12318
+ 11677 11682
+ 12050 12320
= 12321 1
+ 11654 12318
+ 64 12323
+ 11679 12320
+ 11675 12325
= 12326 11694
+ 11679 11701
+ 11677 11708
= 12328 12329
+ 11774 1
+ 5 12331
= 11777 12332
all 12333
spec 34 11654 2135
spec 12334 11652 12335
spec 12330 11657 12336
refl 12324
law 12338
subst 12327 12323 12173 12337 12339
spec 12053 12318 12054
subst 12322 12324 12174 12340 12341
* 12164 11718
+ 12058 12343
* 5 12097
* 12168 12097
+ 12345 12346
= 12347 1
+ 12048 12343
+ 12050 12346
= 12350 12051
= 12346 1
* 12164 5
* 12164 11653
+ 12353 12354
* 12168 17
* 12168 11678
+ 12356 12357
= 12358 1
+ 11652 12354
+ 11677 12357
= 12361 11701
= 12357 1
* 112 11653
* 1 12364
* 127 11678
* 5 12366
= 12367 59
= 12366 1
* 348 112
* 11646 127
= 12371 11514
refl 12370
law 12373
subst 12372 348 11653 12069 12374
= 1 12371
* 11646 1
* 127 238
= 12377 12378
all 11536
spec 86 112 2135
spec 12380 17 12381
spec 12379 112 12382
subst 12376 12370 12364 12383 12374
subst 12369 12370 11899 12375 12384
subst 12369 11899 11656 11913 12385
refl 12365
law 12387
subst 12368 12364 11656 12386 12388
* 12168 1
* 5 11522
= 12390 12391
spec 85 112 11519
spec 12392 11653 12393
subst 12363 12365 11657 12389 12394
refl 12360
law 12396
subst 12362 12354 11657 12395 12397
+ 1 12357
= 12358 12399
= 12356 1
* 1 148
* 5 146
= 12403 59
spec 12067 5 12068
refl 12402
law 12406
subst 12404 148 11651 12405 12407
spec 12392 5 12393
subst 12401 12402 11652 12408 12409
refl 12355
law 12411
subst 12400 12353 11652 12410 12412
subst 12359 12360 12318 12398 12413
* 12168 25
+ 12356 12390
= 12415 12416
* 17 364
* 12418 8
* 12418 5
* 12418 1
+ 12420 12421
= 12419 12422
all 12423
spec 74 12164 2135
spec 12424 5 12425
spec 12417 11653 12426
subst 12352 12355 12318 12414 12427
refl 12349
law 12429
subst 12351 12343 12318 12428 12430
+ 1 12346
= 12347 12432
refl 12344
law 12434
subst 12433 12058 12048 12063 12435
subst 12348 12349 12319 12431 12436
* 12169 1
+ 59 12390
= 12438 12439
spec 79 12164 11106
spec 12440 11718 12441
subst 12317 12344 12319 12437 12442
subst 12317 12319 12174 12342 12443
refl 12314
law 12445
subst 12316 12308 12174 12444 12446
+ 1 12311
= 12312 12448
= 12310 1
* 51 11653
+ 7605 12451
* 51 11678
+ 732 12453
= 12454 1
+ 5 12451
+ 17 12453
= 12457 25
spec 56 11653 2135
refl 12456
law 12460
subst 12458 12451 11653 12459 12461
+ 1 12453
= 12454 12463
refl 12452
law 12465
subst 12464 7605 5 7612 12466
subst 12455 12456 11718 12462 12467
* 51 25
+ 732 55
= 12469 12470
* 51 8
+ 7605 55
= 12472 12473
all 12474
spec 74 51 2135
spec 12475 5 12476
spec 12471 11653 12477
subst 12450 12452 11718 12468 12478
refl 12309
law 12480
subst 12449 12307 11718 12479 12481
subst 12313 12314 12175 12447 12482
* 12170 1
+ 55 12438
= 12484 12485
spec 7628 12165 7629
spec 12486 11718 12487
subst 12172 12309 12175 12483 12488
subst 12172 12175 12095 12306 12489
* 12166 445
* 12170 11647
= 12492 12484
refl 12491
law 12494
subst 12493 445 11718 12073 12495
* 1 11647
= 11648 12497
= 666 1
+ 12165 51
+ 12169 51
= 12501 1
+ 51 12164
+ 1 12503
spec 8290 12164 8292
+ 12164 51
+ 1 12506
+ 12168 51
+ 5 12508
= 12509 8
+ 12168 1
+ 1 12168
= 12511 12512
spec 15 12164 2135
spec 12513 51 12514
refl 12507
law 12516
subst 12510 12506 12503 12515 12517
+ 12169 1
+ 5 12511
= 12519 12520
spec 22 12164 8301
spec 12521 51 12522
subst 12502 12507 12504 12518 12523
subst 12502 12504 12166 12505 12524
s 12165
= 1 12501
+ 12165 0
s 12528
+ 12169 0
s 12530
= 12531 193
add0 12165
law 12533
refl 12529
law 12535
subst 12532 12528 12165 12534 12536
addS 12165 0
law 12538
subst 12502 12529 12526 12537 12539
refl 12500
law 12541
subst 12527 12500 12526 12540 12542
= 666 193
= 568 1
* 5649 1
* 11175 5
= 12547 1
+ 55 238
+ 7605 11874
= 12550 1
+ 1 238
+ 5 11874
= 12553 8
spec 12067 1 12068
refl 12552
law 12556
subst 12554 238 12164 12555 12557
+ 1 11874
= 12550 12559
refl 12549
law 12561
subst 12560 55 1 11581 12562
subst 12551 12552 12165 12558 12563
* 11175 1
+ 55 11522
= 12565 12566
spec 7628 112 7629
spec 12567 1 12568
subst 12548 12549 12165 12564 12569
= 568 64
refl 288
law 12572
subst 12571 283 5649 12041 12573
subst 12545 12546 12165 12570 12574
refl 444
law 12576
subst 12544 288 12165 12575 12577
subst 12499 12526 12500 12543 12578
subst 12499 12500 12166 12525 12579
refl 446
law 12581
subst 12498 444 12166 12580 12582
subst 12163 12491 12167 12496 12583
subst 12163 12167 12095 12490 12584
refl 447
law 12586
subst 12162 446 12095 12585 12587
subst 11650 12096 11663 12161 12588
subst 11650 11663 451 12091 12589
gen 12590
gen 12591
gen 12592
gen 12593
mp 456 11645 12594
intro 12595
imp 423 10438
all 12597
imp 12598 89
all 12599
imp 12600 89
imp 204 12601
all 12602
spec 12602 1 2135
spec 92 1 2135
mp 92 12604 12605
intro 12606
imp 287 10438
all 12608
imp 12609 89
all 12610
imp 12611 89
imp 379 12612
imp 12602 12613
all 12614
imp 2258 434
all 12616
imp 12617 89
all 12618
imp 12619 89
imp 97 12620
ind 12602
* 6 112
s 12623
* 12624 1
* 303 0
s 12626
= 12625 12627
imp 12628 89
all 12629
imp 12630 89
imp 2258 12631
all 12632
spec 12618 0 2135
mp 12633 12634 2286
intro 12635
intro 12636
mp 12621 12622 12637
spec 9648 5 9649
mp 102 12639 9651
mp 379 12640 2135
mp 204 2135 12641
= 7 561
imp 12643 89
all 12644
imp 12645 89
* 1112 17
s 12647
= 10448 12648
imp 12649 89
all 12650
imp 12651 89
imp 12646 12652
all 12653
imp 12654 89
all 12655
imp 12656 89
* 384 5
= 12658 10642
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
all 12663
* 514 5
= 12665 10653
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 3339 12672
imp 2189 12673
imp 9217 12674
imp 4033 12675
imp 8801 9264
imp 229 12677
all 12678
* 685 5
s 10678
= 12680 12681
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 379 12688
imp 9344 12689
imp 12679 12690
imp 9260 12691
all 12692
= 216 519
imp 12694 89
all 12695
imp 12696 89
= 59 690
imp 12698 89
all 12699
imp 12700 89
imp 363 12701
imp 229 12702
all 12703
* 752 5
* 1246 1
s 12706
= 12705 12707
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 379 12714
imp 375 12715
imp 12704 12716
imp 12697 12717
all 12718
all 12719
spec 400 112 2135
spec 12720 17 12721
spec 12693 17 12722
spec 12676 5 12723
mp 359 12724 2135
mp 371 12725 2135
mp 2185 12726 3405
mp 750 12727 2135
= 7 563
imp 12729 89
all 12730
imp 12731 89
* 1643 17
s 12733
= 10778 12734
imp 12735 89
all 12736
imp 12737 89
imp 12732 12738
all 12739
imp 12740 89
all 12741
imp 12742 89
= 7 1626
imp 12744 89
all 12745
imp 12746 89
* 9464 1
* 4003 17
s 12749
= 12748 12750
imp 12751 89
all 12752
imp 12753 89
imp 12747 12754
all 12755
imp 12756 89
all 12757
imp 12758 89
* 127 12734
+ 12760 17
* 1643 12761
s 12762
= 10778 12763
imp 12764 89
all 12765
imp 12766 89
imp 12732 12767
all 12768
* 17 10642
+ 12770 1
spec 12757 12771 2135
* 752 1
= 12773 5
imp 12774 89
all 12775
imp 12776 89
s 10852
* 10497 12778
* 112 12778
+ 12780 5
* 1112 12781
s 12782
= 1 12763
* 1643 1
s 12785
* 127 12786
+ 12787 1
* 1643 12788
s 12789
* 10750 12786
= 12790 12791
* 4003 1
s 12793
* 5 12794
+ 12795 1
* 4003 12796
s 12797
* 4003 5
s 12799
* 12800 12794
= 12798 12801
all 12802
spec 411 1112 2135
spec 12803 112 12804
spec 12792 5 12805
refl 12783
law 12807
subst 12784 12783 12779 12806 12808
imp 3008 89
* 10750 12734
= 10778 12811
imp 12812 89
all 12813
imp 12814 89
* 4003 364
s 12816
= 12773 12817
imp 12818 89
all 12819
imp 12820 89
* 12817 5
= 12773 12822
imp 12823 89
all 12824
imp 12825 89
imp 12821 12826
= 10709 17
imp 12828 89
all 12829
imp 12830 89
= 10709 69
imp 12832 89
all 12833
imp 12834 89
imp 12831 12835
all 12836
* 193 512
s 12838
spec 249 12839 2135
spec 12837 10497 12840
spec 12827 12778 12841
= 12748 12817
imp 12843 89
all 12844
imp 12845 89
imp 10777 12846
spec 12847 1 2135
spec 209 127 3928
spec 252 1 2135
spec 251 127 12850
mp 12732 12851 2135
mp 3691 12849 12852
mp 12810 12853 2135
mp 4037 12848 12854
mp 10782 12842 12855
mp 12815 2135 12856
intro 12857
* 4003 112
s 12859
* 12817 12860
= 12748 12861
imp 12862 89
all 12863
imp 12864 89
subst 3308 1 127 2135 3316
* 6894 1
= 12867 5
imp 12868 89
all 12869
imp 12870 89
* 12778 10497
= 1 12811
* 10750 1
* 1 10750
= 12874 12875
spec 66 10497 2135
spec 12876 12778 12877
refl 12779
law 12879
subst 12873 12779 12872 12878 12880
* 6830 1
= 12882 12734
imp 12883 89
all 12884
imp 12885 89
= 12867 12860
imp 12887 89
all 12888
imp 12889 89
* 12860 5
= 12867 12891
imp 12892 89
all 12893
imp 12894 89
imp 12890 12895
* 7972 1
= 12897 17
imp 12898 89
all 12899
imp 12900 89
= 12897 69
imp 12902 89
all 12903
imp 12904 89
imp 12901 12905
all 12906
spec 249 3512 2135
spec 12907 12778 12908
spec 12896 10497 12909
* 3512 17
= 12911 12778
spec 12884 17 2135
mp 12912 12913 2135
intro 12914
mp 12886 12910 12915
subst 12871 12872 12779 12881 12916
subst 12865 127 1 12866 12917
mp 12815 2135 12918
intro 12919
mp 12810 12858 12920
intro 12921
dne 12922
subst 12777 12779 12783 12809 12923
intro 12924
gen 12925
mp 12769 12772 12926
intro 12927
mp 12759 2135 12928
intro 12929
gen 12930
mp 12661 2135 12931
intro 12932
dne 12933
mp 12743 2135 12934
intro 12935
gen 12936
mp 12664 12728 12937
intro 12938
dne 12939
mp 12657 2135 12940
intro 12941
gen 12942
mp 12600 12642 12943
intro 12944
dne 12945
intro 12946
intro 12947
gen 12948
mp 12615 12638 12949
mp 12603 12607 12950
intro 12951
intro 12952
gen 12953
gen 12954
mp 443 12596 12955
intro 12956
s 148
* 17 12958
+ 12959 5
* 112 12960
s 12961
= 12962 1
* 17 17
* 5 12964
* 1 12965
+ 7633 11675
+ 12966 12967
+ 51 12968
s 348
* 12970 12958
= 1 12971
= 12971 1
+ 51 11675
+ 51 7633
* 12974 12975
+ 51 11653
+ 51 11651
* 12977 12978
= 12979 1
+ 12966 11675
+ 12975 12981
* 5 11656
+ 12983 11653
+ 12978 12984
= 12985 1
+ 7633 12981
+ 51 12987
+ 11651 12984
+ 51 12989
= 12990 216
+ 12983 1
+ 11651 12992
+ 11651 1
+ 12983 12994
= 12993 12995
+ 11676 8
+ 11676 1
+ 5 12998
= 12997 12999
all 13000
spec 34 7633 2135
spec 13001 12966 13002
spec 12996 11675 13003
refl 12988
law 13005
subst 12991 12987 12968 13004 13006
+ 12978 1
+ 51 12994
= 13008 13009
spec 5665 7633 5666
spec 13010 12981 13011
subst 12986 12988 12969 13007 13012
* 51 12975
* 11675 12975
+ 13014 13015
* 51 12978
* 11653 12978
+ 13017 13018
= 13019 1
+ 12975 13015
+ 12978 13018
= 13022 13008
= 13018 1
+ 11675 12966
+ 11653 1
+ 1 11653
= 13026 13027
spec 15 11675 2135
spec 13028 12966 13029
* 11675 7633
+ 11971 13031
* 11653 51
* 11653 11651
+ 13033 13034
= 13035 1
+ 11675 13031
+ 11653 13034
= 13038 13026
= 13034 1
* 1 12964
* 5 13041
* 5 11655
* 17 13043
= 13044 1
* 64 12964
spec 11980 12964 11981
* 59 12964
* 69 11655
* 1 11655
= 13049 13050
= 70 7633
spec 66 5 2135
spec 13052 1 13053
refl 13048
law 13055
subst 13051 59 64 13054 13056
= 1 13049
* 148 1
* 112 59
= 13059 13060
all 13061
spec 86 5 2135
spec 13062 1 13063
spec 84 12964 13064
subst 13058 13048 13042 13065 13056
subst 13045 13048 13046 13057 13066
subst 13045 13046 12966 13047 13067
* 17 7633
* 5 13069
* 112 11651
* 17 13071
= 13072 70
= 13071 1
* 7633 17
* 11651 1
* 5 238
= 13076 13077
spec 85 17 11519
spec 13078 17 13079
* 70 17
* 148 112
= 13082 12164
= 238 12164
spec 66 17 2135
spec 13084 1 13085
refl 13081
law 13087
subst 13083 70 7633 13086 13088
= 1 13082
spec 11910 1 11911
spec 13061 17 13091
subst 13090 13081 13069 13092 13088
subst 13074 13081 13075 13089 13093
subst 13074 13075 13041 13080 13094
refl 13070
law 13096
subst 13073 13069 13041 13095 13097
* 17 238
= 11998 13099
spec 13062 17 13063
spec 13100 7633 13101
subst 13040 13070 13042 13098 13102
subst 13040 13042 12966 13068 13103
refl 13037
law 13105
subst 13039 13031 12966 13104 13106
+ 1 13034
= 13035 13108
spec 53 11675 2135
refl 13032
law 13111
subst 13109 11971 11675 13110 13112
subst 13036 13037 13025 13107 13113
* 11653 216
+ 13033 11998
= 13115 13116
* 11678 8
* 11678 5
+ 13119 11904
= 13118 13120
all 13121
spec 74 11675 2135
spec 13122 51 13123
spec 13117 7633 13124
subst 13024 13032 13025 13114 13125
subst 13024 13025 12981 13030 13126
refl 13021
law 13128
subst 13023 13015 12981 13127 13129
+ 1 13018
= 13019 13131
= 13017 1
* 51 51
* 51 7633
+ 13134 13135
* 51 11651
+ 13134 13137
= 13138 1
+ 51 13135
+ 51 13137
= 13141 216
spec 56 7633 2135
refl 13140
law 13144
subst 13142 13135 7633 13143 13145
+ 1 13137
= 13138 13147
spec 56 51 2135
refl 13136
law 13150
subst 13148 13134 51 13149 13151
subst 13139 13140 12975 13146 13152
* 51 216
+ 13134 55
= 13154 13155
spec 12475 51 12476
spec 13156 7633 13157
subst 13133 13136 12975 13153 13158
refl 13016
law 13160
subst 13132 13014 12975 13159 13161
subst 13020 13021 12982 13130 13162
* 12977 1
+ 55 11998
= 13164 13165
spec 7628 11675 7629
spec 13166 12975 13167
subst 12980 13016 12982 13163 13168
subst 12980 12982 12969 13013 13169
* 12974 402
* 12977 12958
= 13172 13164
= 12958 1
+ 7633 51
+ 1 11651
= 12994 13176
spec 15 7633 2135
spec 13177 51 13178
s 7633
+ 11651 51
= 1 13181
= 13181 1
+ 7633 0
s 13184
+ 11651 0
s 13186
= 13187 193
add0 7633
law 13189
refl 13185
law 13191
subst 13188 13184 7633 13190 13192
addS 7633 0
law 13194
subst 13183 13185 13180 13193 13195
refl 13175
law 13197
subst 13182 13175 13180 13196 13198
= 12958 193
refl 402
law 13201
subst 13200 70 7633 13086 13202
subst 13174 13180 13175 13199 13203
subst 13174 13175 12975 13179 13204
refl 13171
law 13206
subst 13173 402 12975 13205 13207
* 1 12958
= 12971 13209
= 12970 1
+ 11675 51
spec 13028 51 13029
s 11675
+ 11653 51
= 1 13215
= 13215 1
+ 11675 0
s 13218
+ 11653 0
s 13220
= 13221 193
add0 11675
law 13223
refl 13219
law 13225
subst 13222 13218 11675 13224 13226
addS 11675 0
law 13228
subst 13217 13219 13214 13227 13229
refl 13212
law 13231
subst 13216 13212 13214 13230 13232
= 12970 193
spec 13084 5 13085
refl 407
law 13236
subst 13234 69 11675 13235 13237
subst 13211 13214 13212 13233 13238
subst 13211 13212 12974 13213 13239
refl 408
law 13241
subst 13210 407 12974 13240 13242
subst 12973 13171 12976 13208 13243
subst 12973 12976 12969 13170 13244
subst 12972 408 12969 13245 13242
+ 12968 51
+ 11651 11653
+ 12983 13248
+ 13249 51
= 13250 1
+ 51 12967
+ 12966 13252
+ 12983 216
+ 51 12992
= 13254 13255
* 17 11681
+ 13257 8
+ 13257 1
+ 5 13259
= 13258 13260
all 13261
spec 34 12966 2135
spec 13262 51 13263
spec 13256 12967 13264
+ 12967 51
+ 12966 13266
+ 13248 51
+ 12983 13268
= 13269 12992
= 13268 1
+ 7633 12974
+ 11651 216
= 13273 13009
spec 13001 51 13002
spec 13274 11675 13275
+ 7633 13212
+ 11651 13215
= 13278 12994
refl 13277
law 13280
subst 13279 13212 12974 13213 13281
+ 13248 1
+ 11651 13026
= 13283 13284
+ 11676 5
+ 13286 1
= 13287 12997
all 13288
spec 23 7633 2135
spec 13289 11675 13290
spec 13285 51 13291
subst 13271 13277 13272 13282 13292
subst 13271 13272 13252 13276 13293
refl 13267
law 13295
subst 13270 13266 13252 13294 13296
+ 13249 1
+ 12983 13283
= 13298 13299
+ 13257 5
+ 13301 1
= 13302 13258
all 13303
spec 23 12966 2135
spec 13304 12967 13305
spec 13300 51 13306
subst 13251 13267 13253 13297 13307
subst 13251 13253 12969 13265 13308
s 12968
= 1 13250
+ 12968 0
s 13312
+ 13249 0
s 13314
= 13315 193
add0 12968
law 13317
refl 13313
law 13319
subst 13316 13312 12968 13318 13320
addS 12968 0
law 13322
subst 13251 13313 13310 13321 13323
refl 13247
law 13325
subst 13311 13247 13310 13324 13326
= 12962 193
= 12961 1
* 1 11675
+ 13330 5
+ 1 13331
* 17 13332
* 5 11653
+ 13334 17
+ 5 13335
* 112 13336
= 13337 1
* 17 13331
+ 70 13339
* 112 13335
+ 148 13341
= 13342 1
+ 7633 13339
+ 11651 13341
= 13345 12994
= 13341 1
* 17 13330
+ 13348 69
* 112 13334
+ 13350 348
= 13351 1
+ 12966 69
+ 12983 348
= 13354 12992
refl 13353
law 13356
subst 13355 69 11675 13235 13357
+ 1 348
= 13351 13359
= 13350 1
* 17 11675
* 1 13362
* 5 12364
= 13364 59
= 12364 1
* 11675 17
spec 13100 17 13101
* 69 17
= 12370 12164
refl 13369
law 13371
subst 13370 69 11675 13235 13372
= 1 12370
* 348 1
* 112 70
= 13375 13376
spec 11910 5 11911
spec 13377 17 13378
subst 13374 13369 13362 13379 13372
subst 13366 13369 13367 13373 13380
subst 13366 13367 12965 13368 13381
refl 13363
law 13383
subst 13365 13362 12965 13382 13384
* 7633 11675
spec 13078 11675 13079
* 70 11675
* 148 11653
= 13389 11654
refl 13388
law 13391
subst 13390 70 7633 13086 13392
= 1 13389
spec 13061 11675 13091
subst 13394 13388 13348 13395 13392
subst 13361 13388 13386 13393 13396
subst 13361 13386 13363 13387 13397
subst 13361 13363 12966 13385 13398
refl 13349
law 13400
subst 13360 13348 12966 13399 13401
subst 13352 13353 12981 13358 13402
+ 13334 1
* 112 13404
+ 13350 238
= 13405 13406
spec 11877 13330 11878
spec 13407 5 13408
subst 13347 13349 12981 13403 13409
refl 13344
law 13411
subst 13346 13339 12981 13410 13412
+ 1 13341
= 13342 13414
refl 13340
law 13416
subst 13415 70 7633 13086 13417
subst 13343 13344 12987 13413 13418
spec 11877 1 11878
spec 11042 13331 13420
subst 13338 13340 12987 13419 13421
subst 13338 12987 12968 13004 13422
= 12961 238
= 12960 1
+ 13331 1
+ 13335 5
= 13427 1
+ 13330 13
+ 13334 8
+ 5 13404
= 13430 13431
* 17 11678
+ 13433 8
+ 13433 1
+ 5 13435
= 13434 13436
all 13437
spec 34 13330 2135
spec 13438 1 13439
spec 13432 5 13440
+ 13330 8
+ 13334 18
= 13443 13404
refl 13442
law 13445
subst 13444 8 13 6393 13446
+ 13335 1
+ 13334 25
= 13448 13449
+ 13433 5
+ 13451 1
= 13452 13434
all 13453
spec 23 13330 2135
spec 13454 5 13455
spec 13450 1 13456
subst 13428 13442 13429 13447 13457
subst 13428 13429 13332 13441 13458
= 12960 13
= 12959 1
* 5 12975
* 17 12978
= 13463 1
+ 5 13330
spec 5714 13330 5715
* 5 7633
+ 11026 13467
* 17 11651
+ 11029 13469
= 13470 1
+ 5 13467
+ 17 13469
= 13473 25
= 13469 1
* 64 17
spec 11980 17 11981
* 59 17
* 69 112
= 13479 12164
refl 13478
law 13481
subst 13480 59 64 13054 13482
= 1 13479
spec 84 17 13064
subst 13484 13478 13467 13485 13482
subst 13475 13478 13476 13483 13486
subst 13475 13476 13330 13477 13487
refl 13472
law 13489
subst 13474 13467 13330 13488 13490
+ 1 13469
= 13470 13492
refl 13468
law 13494
subst 13493 11026 5 11052 13495
subst 13471 13472 13465 13491 13496
spec 11059 7633 11060
subst 13464 13468 13465 13497 13498
subst 13464 13465 13331 13466 13499
= 12959 70
refl 403
law 13502
subst 13501 402 12975 13205 13503
subst 13461 13462 13331 13500 13504
refl 404
law 13506
subst 13460 403 13331 13505 13507
subst 13425 13426 13332 13459 13508
refl 405
law 13510
subst 13424 404 13332 13509 13511
subst 13329 13333 12968 13423 13512
refl 406
law 13514
subst 13328 405 12968 13513 13515
subst 12963 13310 13247 13327 13516
subst 12963 13247 12969 13309 13517
subst 12963 12969 408 13246 13518
gen 13519
gen 13520
gen 13521
mp 412 12957 13522
intro 13523
* 1131 5
* 3512 1
s 13526
= 13525 13527
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
= 58 364
imp 13535 89
all 13536
spec 9216 193 2135
spec 220 1 2135
mp 220 13538 13539
imp 635 186
imp 1206 13541
spec 2275 17 2276
spec 13542 112 13543
+ 193 5
= 13545 17
spec 421 5 2135
= 5699 1
= 1 5594
subst 13549 7 8283 8342 8340
+ 216 5
spec 5665 1 5666
spec 5664 5 13552
= 5699 42
refl 13545
law 13555
subst 13554 193 216 8526 13556
subst 13548 13551 8283 13553 13557
subst 13548 8283 7 13550 13558
subst 13548 7 17 2135 13559
mp 13546 13547 13560
intro 13561
mp 423 13544 13562
mp 1664 13563 2135
mp 3339 13540 13564
* 1445 5
s 12882
= 13566 13567
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
* 1131 1
* 1130 1130
* 1130 13576
s 13577
= 13575 13578
imp 13579 89
all 13580
= 216 1130
imp 13582 89
all 13583
imp 13584 89
spec 346 380 2135
= 216 568
imp 13587 89
all 13588
imp 13589 89
imp 229 13590
imp 10590 13591
spec 236 168 2135
spec 13592 364 13593
mp 10586 13594 10621
mp 9260 13595 2135
mp 13585 13586 13596
* 1097 5
s 12867
= 13598 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
* 561 17
* 561 1444
* 13607 13608
+ 13609 5
* 1445 13610
= 13611 13567
imp 13612 89
all 13613
imp 13614 89
* 283 5
* 283 1130
* 13616 13617
+ 13618 1
spec 13604 13619 2135
* 1131 13619
* 3512 13618
s 13622
= 13621 13623
spec 13613 13618 2135
= 13611 1
* 1131 13618
+ 13627 13575
* 1445 13609
+ 13629 13566
= 13630 1
+ 13627 13578
* 1444 1444
* 1444 13633
s 13634
+ 13629 13635
= 13636 1
* 513 13618
s 13638
+ 13627 13639
* 795 13609
s 13641
+ 13629 13642
= 13643 1
+ 1131 513
* 13645 13618
s 13646
+ 1445 795
* 13648 13609
s 13649
* 1 13609
s 13651
= 13650 13652
= 1 6830
= 6830 1
+ 283 168
* 13656 512
s 13657
+ 561 283
* 13659 519
s 13660
= 13661 1
+ 1130 513
s 13663
= 1 13648
+ 1445 1
+ 1444 1
s 13667
= 13666 13668
spec 11 1130 2135
spec 13669 513 13670
refl 13645
law 13672
subst 13665 13645 13664 13671 13673
= 13661 193
* 13659 1
+ 571 288
= 13676 13677
+ 563 5
* 13679 1
+ 9858 59
= 13680 13681
all 13682
spec 80 283 2135
spec 13683 168 13684
spec 13678 512 13685
refl 13658
law 13687
subst 13675 13657 13663 13686 13688
subst 13662 13664 13645 13674 13689
* 1 519
s 13691
= 6830 13692
s 5599
= 1 13659
addS 283 17
law 13696
refl 13656
law 13698
subst 13695 13656 13694 13697 13699
= 563 193
+ 561 112
= 1 13702
refl 5599
law 13704
subst 13703 5599 127 2135 13705
refl 561
law 13707
subst 13701 127 5599 13706 13708
subst 11199 13694 13656 13700 13709
refl 3512
law 13711
subst 13693 561 13656 13710 13712
subst 13655 13658 13645 13690 13713
subst 13654 3512 13645 13714 13712
refl 13647
law 13716
subst 13653 13645 3512 13715 13717
+ 13627 13638
s 13719
+ 13629 13641
s 13721
= 13722 193
= 1 13649
* 13648 1
* 1445 1
* 795 1
+ 13726 13727
= 13725 13728
+ 1097 5
* 13730 1
* 1097 1
+ 13732 59
= 13731 13733
all 13734
spec 80 1131 2135
spec 13735 513 13736
spec 13729 13618 13737
refl 13646
law 13739
subst 13724 13646 13719 13738 13740
refl 13720
law 13742
subst 13723 13719 13646 13741 13743
addS 13627 13638
law 13745
subst 13644 13720 13647 13744 13746
subst 13644 13647 13623 13718 13747
+ 13629 193
= 13636 13749
= 1 13641
= 13641 1
* 168 13616
* 512 13617
* 13753 13754
* 519 13608
* 1 13756
= 13757 13634
* 283 13607
= 1 13759
= 13759 1
* 168 5
* 283 13762
* 283 17
* 561 13764
= 13765 571
refl 13763
law 13767
subst 13766 13762 512 2135 13768
+ 13334 11651
+ 11675 13770
+ 5 13771
= 1 13765
= 13765 1
+ 5 11675
* 5649 13775
* 11175 11658
= 13777 1
+ 13775 13770
+ 11658 1
+ 17 13026
= 13780 13781
spec 5636 11675 5637
spec 13782 13770 13783
* 51 13775
* 112 13775
+ 13785 13786
* 51 11658
* 127 11658
+ 13788 13789
= 13790 1
+ 13775 13786
+ 11658 13789
= 13793 13780
= 13789 1
+ 11651 13334
+ 1 11676
= 12998 13797
spec 15 11651 2135
spec 13798 13334 13799
* 112 11675
+ 148 13801
* 127 11653
+ 146 13803
= 13804 1
+ 11651 13801
+ 11676 13803
= 13807 12998
= 13803 1
* 5 348
* 17 11646
= 13811 70
refl 13810
law 13813
subst 13812 348 11653 12069 13814
* 11651 17
* 11676 1
* 17 11522
= 13817 13818
spec 13062 112 13063
spec 13819 17 13820
* 148 17
* 146 112
= 13823 12164
refl 13822
law 13825
subst 13824 148 11651 12405 13826
= 1 13823
* 146 1
* 127 70
= 13829 13830
spec 12380 5 12381
spec 13831 17 13832
subst 13828 13822 13801 13833 13826
subst 13809 13822 13816 13827 13834
subst 13809 13816 13810 13821 13835
subst 13809 13810 13334 13815 13836
refl 13806
law 13838
subst 13808 13801 13334 13837 13839
+ 1 13803
= 13804 13841
refl 13802
law 13843
subst 13842 148 11651 12405 13844
subst 13805 13806 13796 13840 13845
* 127 25
+ 146 11522
= 13847 13848
* 364 8
+ 11524 11190
= 13850 13851
all 13852
spec 74 112 2135
spec 13853 5 13854
spec 13849 11675 13855
subst 13795 13802 13796 13846 13856
subst 13795 13796 13770 13800 13857
refl 13792
law 13859
subst 13794 13786 13770 13858 13860
+ 1 13789
= 13790 13862
= 13788 1
* 51 11675
+ 7605 13865
+ 732 12451
= 13867 1
+ 5 13865
+ 17 12451
= 13870 25
spec 56 11675 2135
refl 13869
law 13873
subst 13871 13865 11675 13872 13874
+ 1 12451
= 13867 13876
refl 13866
law 13878
subst 13877 7605 5 7612 13879
subst 13868 13869 13775 13875 13880
spec 12471 11675 12477
subst 13864 13866 13775 13881 13882
refl 13787
law 13884
subst 13863 13785 13775 13883 13885
subst 13791 13792 13779 13861 13886
spec 12567 13775 12568
subst 13778 13787 13779 13887 13888
subst 13778 13779 13772 13784 13889
* 5649 13762
* 11175 13764
= 13892 12565
= 13764 1
* 5608 5
* 5649 17
= 13896 1
+ 7605 69
+ 732 348
= 13899 1
+ 5 69
+ 17 348
= 13902 25
refl 13901
law 13904
subst 13903 69 11675 13235 13905
= 13899 13359
refl 13898
law 13908
subst 13907 7605 5 7612 13909
subst 13900 13901 13775 13906 13910
= 12546 12549
spec 7628 17 7629
spec 13912 5 13913
subst 13897 13898 13775 13911 13914
= 13764 7633
refl 13762
law 13917
subst 13916 168 5608 5689 13918
subst 13894 13895 13775 13915 13919
refl 13891
law 13921
subst 13893 13762 13775 13920 13922
* 1 13764
= 13765 13924
subst 13925 283 5649 12041 13768
subst 13774 13891 13776 13923 13926
subst 13774 13776 13772 13890 13927
subst 13773 13763 13772 13928 13768
+ 5 11651
* 5608 13930
+ 17 11676
* 5649 13932
= 13933 1
+ 11675 13334
+ 13930 13935
+ 11653 13433
+ 13932 13937
= 13938 1
+ 11651 13935
+ 5 13940
+ 11676 13937
+ 17 13942
= 13943 25
= 13942 1
+ 11675 13796
+ 11676 13433
+ 11653 13947
= 13948 13026
refl 13946
law 13950
subst 13949 13796 13770 13800 13951
+ 11676 13026
+ 11653 12998
= 13953 13954
+ 11790 8
+ 11790 1
+ 5 13957
= 13956 13958
all 13959
spec 34 11651 2135
spec 13960 11675 13961
spec 13955 13334 13962
subst 13945 13946 13771 13952 13963
refl 13941
law 13965
subst 13944 13940 13771 13964 13966
+ 13932 1
+ 17 12998
= 13968 13969
spec 5636 11651 5637
spec 13970 13935 13971
subst 13939 13941 13772 13967 13972
* 51 13930
* 17 13930
+ 13974 13975
* 51 13932
* 112 13932
+ 13977 13978
= 13979 1
+ 13930 13975
+ 13932 13978
= 13982 13968
= 13978 1
+ 69 13469
* 112 11676
+ 348 13986
= 13987 1
+ 11675 13469
+ 11653 13986
= 13990 13026
= 13986 1
* 11675 112
spec 13100 112 13101
* 348 127
= 13995 11514
refl 13479
law 13997
subst 13996 69 11675 13235 13998
= 1 13995
spec 13377 112 13378
subst 14000 13479 13469 14001 13998
subst 13992 13479 13993 13999 14002
subst 13992 13993 13334 13994 14003
refl 13989
law 14005
subst 13991 13469 13334 14004 14006
+ 1 13986
= 13987 14008
refl 13985
law 14010
subst 14009 69 11675 13235 14011
subst 13988 13989 13935 14007 14012
* 112 25
+ 348 238
= 14014 14015
spec 11877 5 11878
spec 14016 11651 14017
subst 13984 13985 13935 14013 14018
refl 13981
law 14020
subst 13983 13975 13935 14019 14021
+ 1 13978
= 13979 14023
= 13977 1
+ 7605 13137
* 51 11676
+ 732 14027
= 14028 1
+ 5 13137
+ 17 14027
= 14031 25
spec 56 11651 2135
refl 14030
law 14034
subst 14032 13137 11651 14033 14035
+ 1 14027
= 14028 14037
refl 14026
law 14039
subst 14038 7605 5 7612 14040
subst 14029 14030 13930 14036 14041
spec 12471 11651 12477
subst 14025 14026 13930 14042 14043
refl 13976
law 14045
subst 14024 13974 13930 14044 14046
subst 13980 13981 13936 14022 14047
spec 13912 13930 13913
subst 13934 13976 13936 14048 14049
subst 13934 13936 13772 13973 14050
* 5608 13616
* 5649 13607
= 14053 12546
= 13607 1
* 5649 5
* 11175 17
= 14057 1
+ 7605 148
+ 732 146
= 14060 1
+ 5 148
+ 17 146
= 14063 25
refl 14062
law 14065
subst 14064 148 11651 12405 14066
+ 1 146
= 14060 14068
refl 14059
law 14070
subst 14069 7605 5 7612 14071
subst 14061 14062 13930 14067 14072
spec 12567 5 12568
subst 14058 14059 13930 14073 14074
= 13607 7633
refl 13616
law 14077
subst 14076 283 5649 12041 14078
subst 14055 14056 13930 14075 14079
refl 14052
law 14081
subst 14054 13616 13930 14080 14082
* 1 13607
= 13759 14084
refl 13753
law 14086
subst 14085 168 5608 5689 14087
subst 13761 14052 13931 14083 14088
subst 13761 13931 13772 14051 14089
subst 13761 13772 13763 13929 14090
subst 13761 13763 1130 13769 14091
subst 13760 13753 1130 14092 14087
* 1444 1
= 14094 13634
= 1 13756
= 13756 1
* 512 283
* 14098 1130
* 519 561
* 14100 1444
* 1 1444
= 14101 14102
* 519 1
= 14104 13691
spec 66 512 2135
spec 14105 283 14106
refl 14099
law 14108
subst 14103 14098 1130 14107 14109
= 1 14101
* 14100 1
* 519 571
= 14112 14113
* 690 5
* 14115 1
* 690 59
= 14116 14117
all 14118
spec 86 512 2135
spec 14119 283 14120
spec 14114 1130 14121
subst 14111 14099 13754 14122 14109
subst 14097 14099 13576 14110 14123
refl 13754
law 14125
subst 14096 13754 13576 14124 14126
refl 13577
law 14128
subst 14095 13576 13754 14127 14129
subst 13758 1130 13753 14093 14130
* 13607 1
* 795 14132
* 13759 14104
= 14133 14134
* 6772 59
* 690 1
* 568 14137
= 14136 14138
all 14139
* 9854 59
* 8615 70
= 14141 14142
all 14143
all 14144
spec 354 168 2135
spec 14145 512 14146
spec 14140 13616 14147
spec 14135 13617 14148
subst 13752 13755 13577 14131 14149
refl 13638
law 14151
subst 13751 13638 13577 14150 14152
refl 13632
law 14154
subst 13750 13577 13638 14153 14155
subst 13637 13640 13623 13748 14156
+ 13629 1
= 13630 14158
refl 13628
law 14160
subst 14159 13575 13578 2135 14161
subst 13631 13632 13623 14157 14162
+ 13609 1
* 1445 14164
+ 13629 13726
= 14165 14166
* 1097 8
+ 13598 13732
= 14168 14169
all 14170
spec 74 1131 2135
spec 14171 13618 14172
spec 14167 1 14173
subst 13626 13628 13623 14163 14174
mp 13624 13625 14175
intro 14176
mp 13615 13620 14177
intro 14178
mp 13606 2135 14179
intro 14180
gen 14181
mp 13581 13597 14182
intro 14183
dne 14184
mp 13574 2135 14185
intro 14186
gen 14187
mp 13537 13565 14188
intro 14189
dne 14190
mp 13534 2135 14191
intro 14192
gen 14193
mp 378 2135 14194
intro 14195
dne 14196
intro 14197
intro 14198
intro 14199
intro 14200
gen 14201
gen 14202
gen 14203
gen 14204
mp 401 13524 14205
intro 14206
* 11646 69
= 14208 1
* 112 83
* 112 69
* 127 14211
= 14212 1
* 112 11979
* 146 148
= 1 14215
spec 13831 70 13832
refl 350
law 14218
subst 14216 350 14214 14217 14219
= 14212 11522
= 14211 1
* 17 148
= 1 14223
= 14223 1
= 14223 70
refl 11979
law 14227
subst 14226 70 7633 13086 14228
subst 14225 13467 13330 13488 14229
subst 14224 11979 13330 14230 14228
* 17 64
= 13801 1
* 1 69
= 13810 59
refl 14234
law 14236
subst 14235 69 11675 13235 14237
* 7633 5
spec 13078 5 13079
* 70 5
= 13822 7633
refl 14241
law 14243
subst 14242 70 7633 13086 14244
= 1 13822
spec 13061 5 13091
subst 14246 14241 14232 14247 14244
subst 14233 14241 14239 14245 14248
subst 14233 14239 14234 14240 14249
subst 14233 14234 13330 14238 14250
= 14211 238
refl 83
law 14253
subst 14252 59 64 13054 14254
subst 14222 14232 13330 14251 14255
subst 14222 13330 11979 14231 14256
refl 14210
law 14258
subst 14221 83 11979 14257 14259
subst 14213 14214 350 14220 14260
spec 12379 59 12382
subst 14209 14210 350 14261 14262
gen 14263
gen 14264
gen 14265
gen 14266
mp 355 14207 14267
intro 14268
spec 337 1 2135
mp 229 14270 2135
* 168 1
* 17 12964
s 14273
= 14272 14274
imp 14275 89
all 14276
imp 14277 89
s 59
* 6 14279
= 14280 341
spec 14276 14279 2135
s 64
* 193 14283
* 1 1
* 1 14285
s 14286
= 14284 14287
subst 2815 5 193 2135 3000
* 6 5
s 14290
* 839 14291
= 14292 1
+ 14285 14286
+ 14285 14294
+ 14285 14295
+ 1 14296
+ 1 14297
+ 1 14298
+ 51 14299
+ 51 14300
* 193 193
* 193 14302
s 14303
* 6 6
* 6 14305
s 14306
= 1 14307
= 14307 1
+ 14300 51
+ 339 340
+ 339 14311
+ 339 14312
+ 5 14313
+ 5 14314
+ 5 14315
+ 51 14316
+ 14317 51
= 14318 1
+ 14299 51
+ 51 14320
+ 14316 51
+ 51 14322
= 14323 216
= 14322 1
+ 51 14298
+ 1 14326
spec 8290 14298 8292
+ 14298 51
+ 1 14329
+ 14315 51
+ 5 14331
= 14332 8
= 14331 1
+ 51 14297
+ 1 14335
spec 8290 14297 8292
+ 14297 51
+ 1 14338
+ 14314 51
+ 5 14340
= 14341 8
= 14340 1
+ 51 14296
+ 1 14344
spec 8290 14296 8292
+ 14296 51
+ 1 14347
+ 14313 51
+ 5 14349
= 14350 8
= 14349 1
+ 51 14295
+ 14285 14353
+ 339 216
+ 339 1
+ 51 14356
= 14355 14357
+ 12964 8
+ 12964 1
+ 5 14360
= 14359 14361
all 14362
spec 34 14285 2135
spec 14363 51 14364
spec 14358 14295 14365
+ 14295 51
+ 14285 14367
+ 14312 51
+ 339 14369
= 14370 14356
= 14369 1
+ 51 14294
+ 14285 14373
spec 14358 14294 14365
+ 14294 51
+ 14285 14376
+ 14311 51
+ 339 14378
= 14379 14356
= 14378 1
+ 51 14286
+ 14285 14382
spec 14358 14286 14365
+ 14286 51
+ 14285 14385
+ 340 51
+ 339 14387
= 14388 14356
+ 340 1
+ 1 340
= 14390 14391
spec 15 14286 2135
spec 14392 51 14393
refl 14386
law 14395
subst 14389 14385 14382 14394 14396
+ 14311 1
+ 339 14390
= 14398 14399
+ 12964 5
+ 14401 1
= 14402 14359
all 14403
spec 23 14285 2135
spec 14404 14286 14405
spec 14400 51 14406
subst 14381 14386 14383 14397 14407
subst 14381 14383 14373 14384 14408
refl 14377
law 14410
subst 14380 14376 14373 14409 14411
+ 14312 1
+ 339 14398
= 14413 14414
spec 14404 14294 14405
spec 14415 51 14416
subst 14372 14377 14374 14412 14417
subst 14372 14374 14353 14375 14418
refl 14368
law 14420
subst 14371 14367 14353 14419 14421
+ 14313 1
+ 339 14413
= 14423 14424
spec 14404 14295 14405
spec 14425 51 14426
subst 14352 14368 14354 14422 14427
subst 14352 14354 14344 14366 14428
refl 14348
law 14430
subst 14351 14347 14344 14429 14431
+ 14314 1
+ 5 14423
= 14433 14434
spec 22 14296 8301
spec 14435 51 14436
subst 14343 14348 14345 14432 14437
subst 14343 14345 14335 14346 14438
refl 14339
law 14440
subst 14342 14338 14335 14439 14441
+ 14315 1
+ 5 14433
= 14443 14444
spec 22 14297 8301
spec 14445 51 14446
subst 14334 14339 14336 14442 14447
subst 14334 14336 14326 14337 14448
refl 14330
law 14450
subst 14333 14329 14326 14449 14451
+ 14316 1
+ 5 14443
= 14453 14454
spec 22 14298 8301
spec 14455 51 14456
subst 14325 14330 14327 14452 14457
subst 14325 14327 14300 14328 14458
refl 14321
law 14460
subst 14324 14320 14300 14459 14461
+ 14317 1
+ 51 14453
= 14463 14464
spec 5665 14299 5666
spec 14465 51 14466
subst 14319 14321 14301 14462 14467
s 14300
= 1 14318
+ 14300 0
s 14471
+ 14317 0
s 14473
= 14474 193
add0 14300
law 14476
refl 14472
law 14478
subst 14475 14471 14300 14477 14479
addS 14300 0
law 14481
subst 14319 14472 14469 14480 14482
refl 14310
law 14484
subst 14470 14310 14469 14483 14485
= 14307 193
= 14306 1
+ 1 14285
+ 1 14489
+ 51 14490
* 216 14491
+ 5 339
+ 5 14493
+ 51 14494
* 5661 14495
= 14496 1
+ 1 14295
+ 14491 14498
+ 5 14312
+ 14495 14500
= 14501 1
+ 14490 14498
+ 51 14503
+ 14494 14500
+ 51 14505
= 14506 216
= 14505 1
+ 14489 14498
+ 1 14509
+ 14493 14500
+ 5 14511
= 14512 8
= 14511 1
+ 14285 14498
+ 1 14515
+ 339 14500
+ 5 14517
= 14518 8
+ 339 8
+ 5 14356
= 14520 14521
spec 14363 1 14364
spec 14522 14295 14523
refl 14516
law 14525
subst 14519 14515 14297 14524 14526
+ 14493 1
= 14528 14521
spec 22 14285 8301
spec 14529 14498 14530
subst 14514 14516 14298 14527 14531
refl 14510
law 14533
subst 14513 14509 14298 14532 14534
+ 14494 1
+ 5 14528
= 14536 14537
spec 22 14489 8301
spec 14538 14498 14539
subst 14508 14510 14299 14535 14540
refl 14504
law 14542
subst 14507 14503 14299 14541 14543
+ 14495 1
+ 51 14536
= 14545 14546
spec 5665 14490 5666
spec 14547 14498 14548
subst 14502 14504 14300 14544 14549
* 51 14491
* 1 14491
+ 14551 14552
* 51 14495
* 5 14495
+ 14554 14555
= 14556 1
+ 14491 14552
+ 14495 14555
= 14559 14545
= 14555 1
* 1 14490
+ 52 14562
* 5 14494
+ 11026 14564
= 14565 1
+ 1 14562
+ 5 14564
= 14568 8
= 14564 1
* 1 14489
+ 14285 14571
* 5 14493
+ 339 14573
= 14574 14356
* 5 8
+ 339 59
= 14576 14577
spec 73 1 11080
spec 14578 14285 14579
refl 14572
law 14581
subst 14575 14571 14294 14580 14582
spec 14578 14489 14579
subst 14570 14572 14295 14583 14584
refl 14567
law 14586
subst 14569 14562 14295 14585 14587
+ 1 14564
= 14565 14589
refl 14563
law 14591
subst 14590 52 1 11088 14592
subst 14566 14567 14498 14588 14593
spec 11095 14490 11096
subst 14561 14563 14498 14594 14595
refl 14558
law 14597
subst 14560 14552 14498 14596 14598
+ 1 14555
= 14556 14600
= 14554 1
* 51 14490
+ 13134 14603
* 51 14494
+ 13134 14605
= 14606 1
+ 51 14603
+ 51 14605
= 14609 216
= 14605 1
* 51 14489
+ 55 14612
* 51 14493
+ 7605 14614
= 14615 1
+ 1 14612
+ 5 14614
= 14618 8
= 14614 1
* 51 14285
+ 55 14621
* 51 339
+ 7605 14623
= 14624 1
+ 1 14621
+ 5 14623
= 14627 8
spec 56 14285 2135
refl 14626
law 14630
subst 14628 14621 14285 14629 14631
+ 1 14623
= 14624 14633
refl 14622
law 14635
subst 14634 55 1 11581 14636
subst 14625 14626 14489 14632 14637
spec 12475 1 12476
spec 12474 14285 14639
subst 14620 14622 14489 14638 14640
refl 14617
law 14642
subst 14619 14612 14489 14641 14643
+ 1 14614
= 14615 14645
refl 14613
law 14647
subst 14646 55 1 11581 14648
subst 14616 14617 14490 14644 14649
spec 12474 14489 14639
subst 14611 14613 14490 14650 14651
refl 14608
law 14653
subst 14610 14603 14490 14652 14654
+ 1 14605
= 14606 14656
refl 14604
law 14658
subst 14657 13134 51 13149 14659
subst 14607 14608 14491 14655 14660
spec 13156 14490 13157
subst 14602 14604 14491 14661 14662
refl 14553
law 14664
subst 14601 14551 14491 14663 14665
subst 14557 14558 14499 14599 14666
spec 7628 1 7629
spec 7627 14491 14668
subst 14497 14553 14499 14667 14669
subst 14497 14499 14300 14550 14670
* 216 14302
* 5661 14305
= 14673 7625
= 14305 1
* 216 216
* 5661 5661
= 14677 1
+ 216 14489
spec 5664 14489 13552
* 1 216
+ 13154 14681
* 51 5661
* 5 5661
+ 14683 14684
= 14685 1
+ 216 14681
+ 5661 14684
= 14688 5662
= 14684 1
+ 52 14285
+ 11026 339
+ 1 339
= 14692 14693
refl 14691
law 14695
subst 14694 52 1 11088 14696
spec 11095 1 11096
subst 14690 14691 14489 14697 14698
refl 14687
law 14700
subst 14689 14681 14489 14699 14701
+ 1 14684
= 14685 14703
= 14683 1
+ 13134 7605
= 14706 1
+ 51 55
+ 51 7605
= 14709 216
refl 14708
law 14711
subst 14710 55 1 11581 14712
+ 1 7605
= 14706 14714
refl 13155
law 14716
subst 14715 13134 51 13149 14717
subst 14707 14708 216 14713 14718
spec 13156 1 13157
subst 14705 13155 216 14719 14720
refl 14682
law 14722
subst 14704 13154 216 14721 14723
subst 14686 14687 14679 14702 14724
spec 7627 216 14668
subst 14678 14682 14679 14725 14726
subst 14678 14679 14491 14680 14727
* 216 193
* 5661 6
= 14730 7625
refl 14729
law 14732
subst 14731 193 216 8526 14733
* 1 6
= 14305 14735
refl 14302
law 14737
subst 14736 193 216 8526 14738
subst 14675 14729 14676 14734 14739
subst 14675 14676 14491 14728 14740
refl 14672
law 14742
subst 14674 14302 14491 14741 14743
* 1 14305
= 14306 14745
refl 14303
law 14747
subst 14746 193 216 8526 14748
subst 14488 14672 14492 14744 14749
subst 14488 14492 14300 14671 14750
refl 14304
law 14752
subst 14487 14303 14300 14751 14753
subst 14309 14469 14310 14486 14754
subst 14309 14310 14301 14468 14755
subst 14308 14304 14301 14756 14753
+ 51 216
+ 51 14489
* 14758 14759
+ 51 5661
+ 51 14493
* 14761 14762
= 14763 1
+ 1 14498
+ 51 14765
+ 14759 14766
+ 5 14500
+ 51 14768
+ 14762 14769
= 14770 1
+ 14489 14766
+ 51 14772
+ 14493 14769
+ 51 14774
= 14775 216
= 14774 1
+ 14285 14766
+ 1 14778
+ 339 14769
+ 5 14780
= 14781 8
= 14780 1
+ 14285 14765
+ 51 14784
+ 339 14768
+ 51 14786
= 14787 216
= 14786 1
spec 14522 14498 14523
subst 14789 14516 14298 14527 14790
refl 14785
law 14792
subst 14788 14784 14298 14791 14793
spec 14358 14765 14365
subst 14783 14785 14326 14794 14795
refl 14779
law 14797
subst 14782 14778 14326 14796 14798
spec 14529 14766 14530
subst 14777 14779 14327 14799 14800
subst 14777 14327 14300 14328 14801
refl 14773
law 14803
subst 14776 14772 14300 14802 14804
+ 14762 1
+ 51 14528
= 14806 14807
spec 5665 14489 5666
spec 14808 14766 14809
subst 14771 14773 14301 14805 14810
* 51 14759
* 216 14759
+ 14812 14813
* 51 14762
* 5661 14762
+ 14815 14816
= 14817 1
+ 14759 14813
+ 14762 14816
= 14820 14806
= 14816 1
+ 1 14294
+ 14759 14823
+ 5 14311
+ 14762 14825
= 14826 1
+ 14489 14823
+ 51 14828
+ 14493 14825
+ 51 14830
= 14831 216
= 14830 1
+ 14285 14823
+ 1 14834
+ 339 14825
+ 5 14836
= 14837 8
spec 14522 14294 14523
refl 14835
law 14840
subst 14838 14834 14498 14839 14841
spec 14529 14823 14530
subst 14833 14835 14765 14842 14843
refl 14829
law 14845
subst 14832 14828 14765 14844 14846
spec 14808 14823 14809
subst 14827 14829 14766 14847 14848
* 1 14759
+ 14812 14850
* 5 14762
+ 14815 14852
= 14853 1
+ 14759 14850
+ 14762 14852
= 14856 14806
= 14852 1
+ 52 14571
+ 11026 14573
= 14860 1
+ 1 14571
+ 5 14573
= 14863 8
refl 14862
law 14865
subst 14864 14571 14294 14580 14866
+ 1 14573
= 14860 14868
refl 14859
law 14870
subst 14869 52 1 11088 14871
subst 14861 14862 14823 14867 14872
spec 11095 14489 11096
subst 14858 14859 14823 14873 14874
refl 14855
law 14876
subst 14857 14850 14823 14875 14877
+ 1 14852
= 14853 14879
= 14815 1
+ 13134 14612
+ 13134 14614
= 14883 1
+ 51 14612
+ 51 14614
= 14886 216
refl 14885
law 14888
subst 14887 14612 14489 14641 14889
= 14883 14645
refl 14882
law 14892
subst 14891 13134 51 13149 14893
subst 14884 14885 14759 14890 14894
spec 13156 14489 13157
subst 14881 14882 14759 14895 14896
refl 14851
law 14898
subst 14880 14812 14759 14897 14899
subst 14854 14855 14824 14878 14900
spec 7627 14759 14668
subst 14822 14851 14824 14901 14902
subst 14822 14824 14766 14849 14903
refl 14819
law 14905
subst 14821 14813 14766 14904 14906
+ 1 14816
= 14817 14908
refl 14814
law 14910
subst 14909 14812 14759 14897 14911
subst 14818 14819 14767 14907 14912
* 14761 1
+ 55 7625
= 14914 14915
spec 7628 216 7629
spec 14916 14759 14917
subst 14764 14814 14767 14913 14918
subst 14764 14767 14301 14811 14919
* 193 1
s 14921
* 14758 14922
* 14761 14291
= 14924 14914
= 14291 1
+ 14489 51
+ 14493 51
= 14928 1
+ 51 14285
+ 1 14930
spec 8290 14285 8292
+ 14285 51
+ 1 14933
+ 339 51
+ 5 14935
= 14936 8
= 14356 14693
spec 15 14285 2135
spec 14938 51 14939
refl 14934
law 14941
subst 14937 14933 14930 14940 14942
spec 14529 51 14530
subst 14929 14934 14931 14943 14944
subst 14929 14931 14759 14932 14945
s 14489
= 1 14928
+ 14489 0
s 14949
+ 14493 0
s 14951
= 14952 193
add0 14489
law 14954
refl 14950
law 14956
subst 14953 14949 14489 14955 14957
addS 14489 0
law 14959
subst 14929 14950 14947 14958 14960
refl 14927
law 14962
subst 14948 14927 14947 14961 14963
= 14291 193
= 14290 1
* 216 1
* 5661 5
= 14968 1
+ 55 14285
+ 7605 339
= 14971 14693
refl 14970
law 14973
subst 14972 55 1 11581 14974
spec 7627 1 14668
subst 14969 14970 14489 14975 14976
= 14290 64
refl 14921
law 14979
subst 14978 193 216 8526 14980
subst 14966 14967 14489 14977 14981
refl 14922
law 14983
subst 14965 14921 14489 14982 14984
subst 14926 14947 14927 14964 14985
subst 14926 14927 14759 14946 14986
refl 14923
law 14988
subst 14925 14922 14759 14987 14989
* 1 14291
= 14292 14991
s 193
= 839 1
+ 216 51
+ 5661 51
= 14996 1
+ 51 5642
+ 51 5713
= 14999 216
refl 14998
law 15001
subst 15000 5642 216 8509 15002
spec 5664 51 13552
subst 14997 14998 14758 15003 15004
s 216
= 1 14996
+ 216 0
s 15008
+ 5661 0
s 15010
= 15011 193
add0 216
law 15013
refl 15009
law 15015
subst 15012 15008 216 15014 15016
addS 216 0
law 15018
subst 14997 15009 15006 15017 15019
refl 14995
law 15021
subst 15007 14995 15006 15020 15022
= 839 193
refl 14993
law 15025
subst 15024 193 216 8526 15026
subst 14994 15006 14995 15023 15027
subst 14994 14995 14758 15005 15028
* 14993 14922
refl 15030
law 15031
subst 14992 14993 14758 15029 15032
subst 14293 14923 14760 14990 15033
subst 14293 14760 14301 14920 15034
subst 14293 14301 14304 14757 15035
subst 14288 193 5 14289 15036
mp 14281 14282 15037
intro 15038
mp 14278 2135 15039
intro 15040
gen 15041
mp 196 14271 15042
intro 15043
dne 15044
intro 15045
gen 15046
mp 347 14269 15047
intro 15048
spec 198 1 2135
spec 4304 1 4305
mp 229 15051 2135
subst 3308 1 0 2135 3316
mp 4302 15052 15053
intro 15054
mp 192 15050 15055
intro 15056
gen 15057
mp 338 15049 15058
intro 15059
imp 316 89
all 15061
= 9669 17
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
imp 616 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
* 193 5
spec 300 15073 2135
spec 15072 17 15074
imp 624 89
all 15076
imp 15077 89
spec 15076 1 2135
imp 9676 624
* 381 1
+ 15081 5
= 15082 512
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 8769 15087
imp 15088 89
imp 15089 9130
all 15090
= 309 519
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
imp 307 15096
imp 15097 89
= 519 318
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 307 15103
imp 15104 89
imp 15098 15105
all 15106
all 15107
spec 329 112 2135
spec 15108 17 15109
spec 15091 5 15110
spec 15080 1 15111
mp 316 15112 2135
mp 325 15079 15113
intro 15114
mp 15078 2135 15115
intro 15116
gen 15117
mp 15062 15075 15118
intro 15119
dne 15120
gen 15121
gen 15122
gen 15123
mp 336 15060 15124
intro 15125
mp 315 2135 9799
intro 15127
dne 15128
mp 307 2135 15129
mp 313 2135 2135
intro 15131
intro 15132
mp 315 2135 15133
intro 15134
dne 15135
spec 464 1 2135
= 1 9812
subst 15138 309 127 2135 9820
subst 5813 309 318 9821 15139
mp 319 15137 15140
intro 15141
mp 466 2135 15142
intro 15143
gen 15144
mp 312 15136 15145
intro 15146
dne 15147
mp 322 15130 15148
intro 15149
intro 15150
gen 15151
gen 15152
gen 15153
gen 15154
mp 330 15126 15155
intro 15156
= 289 168
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 287 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 299 15167
all 15168
+ 14272 5
= 15170 0
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 2237 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
ind 299
+ 58 0
= 15182 0
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 220 15187
imp 15188 89
spec 15178 0 2135
mp 220 2135 13539
* 193 0
+ 15192 0
= 15193 0
spec 15184 0 2135
* 6 0
+ 15196 0
= 15197 1
mul0 193
law 15199
add0 15192
law 15201
subst 15198 15192 0 15200 15202
mp 15194 15195 15203
intro 15204
mp 15186 15191 15205
intro 15206
mp 15189 15190 15207
intro 15208
mp 15180 15181 15209
+ 571 5
= 15211 283
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 12646 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
mp 293 2135 2135
intro 15222
intro 15223
mp 295 2135 15224
intro 15225
dne 15226
+ 9858 5
= 15228 561
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
imp 12732 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
= 6 283
imp 15239 89
= 881 561
imp 15241 89
all 15242
imp 15243 89
+ 571 168
= 15245 283
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
imp 15244 15250
imp 15251 89
spec 15236 6 2135
imp 5712 89
= 6730 5
imp 15255 89
all 15256
imp 15257 89
imp 15254 15258
imp 1568 15259
spec 210 6 2135
spec 15260 283 15261
mp 9102 15262 2135
mp 15240 15263 2135
mp 15244 2135 15264
+ 288 6
= 15266 168
spec 15247 1 2135
+ 568 168
= 15269 1
s 289
s 9842
= 15272 193
refl 15271
law 15274
subst 15273 289 17 2135 15275
addS 288 5
law 15277
subst 15270 15271 168 15276 15278
mp 15267 15268 15279
intro 15280
mp 15249 15265 15281
intro 15282
mp 15252 15253 15283
intro 15284
mp 15238 2135 15285
intro 15286
+ 571 0
= 15288 283
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
imp 10590 15293
imp 15294 89
spec 15236 0 2135
spec 220 112 2135
mp 10590 2135 15297
* 283 193
+ 15299 0
= 15300 168
spec 15290 193 2135
+ 10285 0
= 15303 1
+ 288 283
= 10129 1
+ 64 1
+ 64 168
= 15307 15308
= 1 561
= 1 168
refl 6
law 15312
subst 15311 6 283 2135 15313
refl 283
law 15315
subst 15310 283 6 15314 15316
+ 58 6
refl 15318
law 15319
subst 15309 6 283 15317 15320
subst 15306 15266 168 15279 15321
mulS 283 1
law 15323
add0 15299
law 15325
subst 15304 15299 15305 15324 15326
subst 15304 15305 168 15322 15327
mp 15301 15302 15328
intro 15329
mp 15292 15298 15330
intro 15331
mp 15295 15296 15332
intro 15333
mp 15238 2135 15334
intro 15335
mp 15240 15287 15336
intro 15337
dne 15338
mp 15238 2135 15339
intro 15340
gen 15341
mp 292 15227 15342
intro 15343
dne 15344
intro 15345
mp 295 2135 10018
intro 15347
dne 15348
mp 287 15346 15349
mp 15221 2135 15350
intro 15351
gen 15352
mp 298 2135 15353
intro 15354
dne 15355
intro 15356
gen 15357
mp 15169 15210 15358
gen 15359
mp 301 15157 15360
intro 15361
= 8 283
imp 15363 89
all 15364
imp 15365 89
imp 15366 268
imp 229 15367
all 15368
imp 15369 272
imp 15370 89
imp 15371 89
imp 229 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 280 15377
all 15378
imp 1579 268
imp 229 15380
all 15381
imp 15382 200
imp 15383 89
imp 15384 89
imp 229 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
ind 280
= 59 168
imp 15392 89
all 15393
imp 15394 89
imp 1579 15395
imp 229 15396
all 15397
imp 102 89
imp 15398 15399
imp 15400 89
imp 15401 89
imp 220 15402
imp 15403 89
spec 15388 193 2135
spec 4478 1 4479
spec 4477 0 15406
mp 229 15407 2135
mp 1579 15408 2135
mp 4468 4469 15409
intro 15410
dne 15411
intro 15412
intro 15413
gen 15414
mp 15398 2135 15415
mp 102 15416 9651
intro 15417
mp 15401 15191 15418
intro 15419
mp 15404 15405 15420
intro 15421
mp 15390 15391 15422
= 8 561
imp 15424 89
all 15425
imp 15426 89
imp 15427 268
imp 229 15428
all 15429
imp 635 89
imp 15430 15431
imp 15432 89
imp 15433 89
imp 229 15434
imp 15435 89
imp 15436 89
all 15437
imp 15438 89
* 5 168
= 216 15440
imp 15441 89
all 15442
imp 15443 89
* 17 283
= 59 15445
imp 15446 89
all 15447
imp 15448 89
imp 15366 15449
imp 229 15450
all 15451
= 113 15440
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
imp 15452 15457
imp 15458 89
imp 15459 89
imp 15444 15460
imp 15461 89
spec 15437 14735 2135
= 216 168
imp 15464 89
all 15465
imp 15466 89
spec 236 1 2135
spec 235 6 15468
mp 229 15469 2135
spec 220 5 2135
mp 15467 15470 15471
mp 15444 2135 15472
imp 15311 89
= 70 112
imp 15475 89
all 15476
imp 15477 89
= 70 148
imp 15479 89
all 15480
imp 15481 89
imp 15478 15482
spec 249 1 2135
spec 248 5 15484
spec 15483 168 15485
imp 363 416
imp 229 15487
spec 15488 1 2135
mp 229 15489 2135
spec 251 17 12850
spec 209 168 3928
mp 15366 15492 2135
mp 15474 15493 2135
mp 287 15491 15494
mp 264 15490 15495
mp 268 15486 15496
mp 15449 2135 15497
intro 15498
= 64 15440
spec 15447 5 2135
= 7633 15445
subst 3308 1 168 2135 3316
* 1 283
= 288 15504
spec 66 168 2135
spec 15505 5 15506
subst 15502 168 1 15503 15507
mp 15500 15501 15508
intro 15509
mp 15449 2135 15510
intro 15511
mp 15474 15499 15512
intro 15513
dne 15514
intro 15515
intro 15516
gen 15517
mp 15452 2135 15518
= 8 15440
imp 15520 89
all 15521
imp 15522 89
spec 3874 1 3875
spec 10544 14735 15524
mp 121 15525 2135
spec 259 1 2135
spec 258 6 15527
mp 15467 15528 15471
mp 15523 15526 15529
mp 15456 15519 15530
intro 15531
mp 15459 15473 15532
intro 15533
mp 15462 15463 15534
intro 15535
intro 15536
mp 121 2135 2135
intro 15538
intro 15539
mp 273 2135 15540
intro 15541
dne 15542
mp 121 15537 15543
intro 15544
mp 271 2135 2135
intro 15546
intro 15547
mp 273 2135 15548
intro 15549
dne 15550
mp 271 15545 15551
intro 15552
mp 274 2135 2135
intro 15554
intro 15555
mp 276 2135 15556
intro 15557
dne 15558
mp 274 15553 15559
intro 15560
mp 276 2135 9063
intro 15562
dne 15563
mp 229 15561 15564
intro 15565
mp 277 15566 2135
mp 15439 2135 15567
intro 15568
gen 15569
mp 279 2135 15570
intro 15571
dne 15572
intro 15573
gen 15574
mp 15379 15423 15575
gen 15576
mp 282 15362 15577
intro 15578
+ 11029 1
= 15580 69
imp 15581 89
all 15582
imp 15583 89
= 25 11029
imp 15585 89
all 15586
imp 15587 89
= 113 11863
imp 15589 89
all 15590
imp 15591 89
+ 11863 1
= 15593 5
imp 15594 89
all 15595
imp 15596 89
imp 15597 121
imp 15592 15598
spec 10545 11026 10546
spec 15599 59 15600
= 5 11026
spec 10395 11026 10396
= 1 11029
refl 11026
law 15605
subst 15604 11026 5 11052 15606
mp 15602 15603 15607
mp 15588 15601 15608
= 15593 148
imp 15610 89
all 15611
imp 15612 89
imp 229 15613
imp 2185 15614
= 147 11874
imp 15616 89
all 15617
imp 15618 89
imp 108 15619
imp 2189 15620
all 15621
= 2206 112
imp 15623 89
all 15624
imp 15625 89
* 364 17
+ 15627 1
= 15628 148
imp 15629 89
all 15630
imp 15631 89
imp 108 15632
imp 15626 15633
all 15634
all 15635
spec 157 5 2135
spec 15636 5 15637
spec 15622 51 15638
spec 15615 1 15639
mp 9094 15640 9096
mp 229 15641 2135
mp 15584 15609 15642
intro 15643
gen 15644
gen 15645
mp 260 15579 15646
intro 15647
+ 5620 1
= 15649 5713
imp 15650 89
all 15651
imp 15652 89
= 11742 18
imp 15654 89
all 15655
imp 15656 89
imp 15657 10542
all 15658
spec 166 5 2135
spec 15659 1 15660
spec 164 51 15661
= 169 5713
imp 15663 89
all 15664
imp 15665 89
= 15649 168
imp 15667 89
all 15668
imp 15669 89
+ 5622 1
= 15671 283
imp 15672 89
all 15673
imp 15674 89
= 15671 5
imp 15676 89
all 15677
imp 15678 89
imp 1568 15679
imp 15675 15680
+ 11200 1
= 15682 17
imp 15683 89
all 15684
imp 15685 89
= 15682 5
imp 15687 89
all 15688
imp 15689 89
imp 108 15690
imp 15686 15691
all 15692
spec 125 5713 2135
spec 15693 6 15694
spec 15681 5642 15695
= 5713 6
imp 5718 15679
spec 110 5713 2135
spec 15698 6 15699
subst 15311 6 5661 5733 15313
subst 5718 5661 6 15701 5716
mp 15697 15700 15702
mp 15670 15696 15703
= 7 5713
imp 15705 89
all 15706
imp 15707 89
= 665 168
imp 15709 89
all 15710
imp 15711 89
imp 186 1568
imp 15712 15713
spec 6714 193 6715
spec 15714 5642 15715
mp 173 15716 2135
= 193 5642
imp 8507 186
spec 110 193 2135
spec 15719 5642 15720
subst 8510 5642 216 8509 8524
subst 8507 216 5642 15722 8526
mp 15718 15721 15723
mp 15708 15717 15724
mp 15666 15704 15725
mp 15653 15662 15726
intro 15727
gen 15728
gen 15729
mp 253 15648 15730
intro 15731
= 11522 348
imp 15733 89
all 15734
imp 15735 89
* 112 64
= 15737 69
spec 15734 64 2135
* 127 11675
= 15740 1
* 238 5
* 11874 17
= 15743 7633
refl 15742
law 15745
subst 15744 238 17 2135 15746
= 1 15743
spec 12380 1 12381
spec 11909 5 15749
subst 15748 15742 15737 15750 15746
subst 15741 15742 69 15747 15751
mp 15738 15739 15752
intro 15753
mp 15736 2135 15754
intro 15755
gen 15756
mp 241 2135 15757
intro 15758
dne 15759
intro 15760
gen 15761
gen 15762
gen 15763
mp 250 15732 15764
intro 15765
+ 13134 1
= 15767 69
imp 15768 89
all 15769
imp 15770 89
= 216 13134
imp 15772 89
all 15773
imp 15774 89
= 15767 5
imp 15776 89
all 15777
imp 15778 89
imp 15779 229
imp 15775 15780
spec 4478 13134 4479
spec 15781 59 15782
= 51 13134
imp 4526 229
spec 110 51 2135
spec 15785 13134 15786
= 1 13134
refl 13134
law 15789
subst 15788 13134 51 13149 15790
mp 15784 15787 15791
mp 15775 15783 15792
= 15767 148
imp 15794 89
all 15795
imp 15796 89
imp 229 15797
imp 493 15798
= 10601 11874
imp 15800 89
all 15801
imp 15802 89
imp 108 15803
imp 359 15804
all 15805
spec 10616 5 10617
spec 15806 51 15807
spec 15799 1 15808
mp 225 15809 2135
mp 229 15810 2135
mp 15771 15793 15811
intro 15812
intro 15813
gen 15814
gen 15815
mp 237 15766 15816
intro 15817
imp 97 220
spec 175 0 2135
spec 15819 1 15820
mp 97 15821 2280
gen 15822
mp 221 15818 15823
intro 15824
spec 9453 1 9454
mp 108 15826 2135
mp 187 15827 2135
mp 186 6717 15828
mp 204 15829 2135
mp 6706 6707 15830
intro 15831
dne 15832
intro 15833
intro 15834
gen 15835
gen 15836
mp 215 15825 15837
intro 15838
mp 192 15050 2135
spec 3750 1 2135
+ 561 5
= 15842 1
= 1 133
refl 135
law 15845
subst 15844 135 17 2135 15846
subst 3697 17 135 15847 3699
= 15842 128
+ 51 5625
+ 112 193
+ 127 6
= 1 15852
= 15852 1
+ 112 216
+ 127 5661
= 15856 1
+ 51 6030
= 15858 216
spec 11415 1 11416
refl 5659
law 15861
subst 15859 113 5625 15860 15862
+ 127 216
+ 51 128
= 15864 15865
spec 11427 51 11428
spec 15866 1 15867
subst 15857 5659 15850 15863 15868
= 15852 128
refl 15851
law 15871
subst 15870 193 216 8526 15872
subst 15854 15855 15850 15869 15873
subst 15853 15851 15850 15874 15872
+ 11175 5
= 15876 1
+ 11175 1
= 15878 15865
spec 5665 112 5666
spec 15879 1 15880
subst 15877 5659 15850 15863 15881
= 15842 13
refl 665
law 15884
subst 15883 283 5649 12041 15885
subst 15843 5658 15850 15882 15886
subst 15843 15850 15851 15875 15887
subst 15849 193 5 14289 15888
subst 15843 135 17 15848 15889
mp 2269 15841 15890
intro 15891
mp 3752 2135 15892
intro 15893
gen 15894
mp 196 15840 15895
intro 15896
dne 15897
mp 2272 2135 15898
intro 15899
= 112 113
= 1 5675
refl 5673
law 15903
subst 15902 5673 17 5679 15904
subst 15901 0 1 15053 15905
subst 3672 25 5 2135 15906
mp 37 2135 15907
intro 15908
dne 15909
mp 2272 2135 15910
intro 15911
mp 192 15900 15912
intro 15913
dne 15914
mp 2272 2135 15915
intro 15916
gen 15917
mp 107 2135 15918
intro 15919
dne 15920
intro 15921
intro 15922
gen 15923
gen 15924
mp 211 15839 15925
intro 15926
imp 7675 89
all 15928
imp 15929 89
imp 1569 15930
all 15931
imp 206 15932
all 15933
imp 97 89
imp 15935 1579
all 15936
ind 206
mp 97 2135 2280
intro 15939
dne 15940
intro 15941
gen 15942
mp 15937 15938 15943
= 25 283
imp 15945 89
all 15946
imp 15947 89
spec 175 1 2135
spec 174 17 15949
imp 15431 363
spec 15951 1 2135
= 562 6
imp 15953 89
all 15954
imp 15955 89
imp 635 15956
spec 175 17 2135
spec 15957 1 15958
mp 121 15959 2135
subst 3677 193 5 14289 15960
mp 2272 2135 15961
intro 15962
mp 272 15952 15963
mp 264 15950 15964
subst 15427 193 5 14289 15965
mp 15948 2135 15966
intro 15967
gen 15968
mp 196 15840 15969
intro 15970
dne 15971
mp 15930 2135 15972
intro 15973
spec 97 6 2135
subst 15366 0 1 15053 15975
mp 15930 2135 15976
intro 15977
mp 192 15974 15978
intro 15979
dne 15980
intro 15981
gen 15982
intro 15983
gen 15984
mp 15934 15944 15985
mp 207 15927 15986
intro 15987
= 193 0
imp 15989 89
= 6 193
imp 15991 89
all 15992
imp 15993 89
imp 15990 15994
imp 198 15995
all 15996
= 0 0
imp 15998 89
= 0 193
imp 16000 89
all 16001
imp 16002 89
imp 15999 16003
ind 198
mp 15998 2135 5561
intro 16006
dne 16007
intro 16008
mp 16004 16005 16009
= 193 193
spec 15992 1 2135
refl 193
law 16013
mp 16011 16012 16014
intro 16015
intro 16016
intro 16017
gen 16018
mp 15997 16010 16019
mp 199 15988 16020
intro 16021
mp 186 6717 2135
spec 110 1 2135
spec 109 5 16024
subst 2815 5 1 2135 3000
mp 3308 16025 16026
mp 204 16023 16027
mp 6706 6707 16028
intro 16029
intro 16030
gen 16031
gen 16032
mp 190 16022 16033
intro 16034
nz 1
law 16036
= 8527 5719
+ 1 6
= 16039 8512
= 6 0
imp 16040 16041
+ 1 168
= 16043 13
= 168 5
imp 16044 16045
all 16046
spec 46 193 2135
spec 16047 0 16048
spec 16042 5 16049
= 1 5673
refl 5719
law 16052
subst 16051 5719 5 5723 16053
subst 8262 5 5719 16054 2135
subst 8501 8283 7 13550 8531
subst 8501 7 5719 16055 16056
mp 16038 16050 16057
mp 15989 16037 16058
mp 89 2135 16059
intro 16060
gen 16061
mp 179 2135 16062
intro 16063
dne 16064
intro 16065
gen 16066
mp 182 16035 16067
intro 16068
spec 15710 1 2135
+ 283 5
= 16071 193
= 1 135
refl 25
law 16074
subst 16073 25 5 2135 16075
subst 2815 5 25 16076 3000
= 16071 1
+ 51 42
s 25
= 1 1502
= 1502 1
+ 5 112
+ 16083 51
= 16084 1
+ 1 5608
spec 8290 17 8292
+ 1 5620
+ 5 5622
= 16089 8
refl 16088
law 16091
subst 16090 5620 5608 5628 16092
+ 16083 1
= 16094 5614
spec 22 17 8301
spec 16095 51 16096
subst 16085 16088 16086 16093 16097
subst 16085 16086 16079 16087 16098
s 42
= 1 16084
+ 42 0
s 16102
+ 16083 0
s 16104
= 16105 193
add0 42
law 16107
refl 16103
law 16109
subst 16106 16102 42 16108 16110
addS 42 0
law 16112
subst 16085 16103 16100 16111 16113
refl 3006
law 16115
subst 16101 3006 16100 16114 16116
= 1502 193
spec 5626 1 5627
refl 16080
law 16120
subst 16118 25 42 16119 16121
subst 16082 16100 3006 16117 16122
subst 16082 3006 16079 16099 16123
subst 16081 16080 16079 16124 16121
+ 5649 5
= 16126 1
+ 51 135
= 16128 216
refl 5611
law 16130
subst 16129 25 42 16119 16131
spec 5660 1 5667
subst 16127 5611 16079 16132 16133
= 16071 13
refl 169
law 16136
subst 16135 168 5608 5689 16137
subst 16078 5707 16079 16134 16138
subst 16078 16079 16080 16125 16139
subst 16072 25 5 16077 16140
mp 170 16070 16141
intro 16142
mp 15712 2135 16143
intro 16144
gen 16145
mp 107 2135 16146
intro 16147
dne 16148
intro 16149
gen 16150
gen 16151
mp 176 16069 16152
intro 16153
spec 130 1 2135
+ 113 5
= 16156 18
= 11742 113
= 6030 112
imp 16158 16159
= 8585 8
= 8584 5
imp 16161 16162
all 16163
spec 40 113 2135
spec 16164 17 16165
spec 16160 5 16166
+ 6030 17
= 16168 1
+ 1 16083
+ 133 5
= 1 16171
= 16171 1
+ 17 127
+ 16174 5
= 16175 1
+ 5 5625
spec 32 112 6405
+ 17 6030
= 16179 25
refl 5614
law 16181
subst 16180 113 5625 15860 16182
+ 16174 1
+ 17 128
= 16184 16185
spec 5636 112 5637
spec 16186 1 16187
subst 16176 5614 16177 16183 16188
subst 16176 16177 16170 16178 16189
= 16171 13
spec 11415 5 11416
refl 159
law 16193
subst 16191 135 16083 16192 16194
subst 16173 16094 16170 16190 16195
subst 16172 159 16170 16196 16194
+ 5625 5
+ 5 127
+ 16199 17
= 16200 1
+ 1 135
+ 5 133
= 16203 8
refl 16202
law 16205
subst 16204 135 16083 16192 16206
+ 16199 1
= 16208 11436
spec 22 112 8301
spec 16209 5 16210
subst 16201 16202 16170 16207 16211
= 16168 42
refl 16156
law 16214
subst 16213 113 5625 15860 16215
subst 16169 16198 16170 16212 16216
subst 16169 16170 159 16197 16217
subst 16169 159 18 2135 16218
mp 16157 16167 16219
mp 114 16155 16220
intro 16221
mp 132 2135 16222
intro 16223
gen 16224
mp 162 2135 16225
intro 16226
dne 16227
intro 16228
gen 16229
gen 16230
gen 16231
mp 167 16154 16232
intro 16233
* 364 112
+ 16235 1
= 16236 146
imp 16237 89
all 16238
imp 16239 89
* 512 127
+ 16241 1
= 16242 16235
imp 16243 89
all 16244
imp 16245 89
+ 11651 11522
+ 16235 16247
= 16248 146
spec 16244 16247 2135
+ 11676 64
+ 16241 16251
= 16252 12164
= 1 10824
refl 475
law 16255
subst 16254 475 127 2135 16256
subst 4332 127 475 16257 4334
* 10824 5
+ 11676 16259
+ 16241 16260
* 10824 1
= 16261 16262
= 1 6030
refl 113
law 16265
subst 16264 113 17 2135 16266
subst 3697 17 113 16267 3699
= 16261 1
+ 11651 11790
+ 10862 16270
+ 64 16271
* 475 113
* 10824 6030
= 1 16274
= 16274 1
+ 5 364
* 16277 5625
+ 17 512
* 16279 16199
= 16280 1
+ 64 11651
+ 10862 11790
+ 16282 16283
+ 11675 11676
* 127 512
+ 10881 16286
+ 16285 16287
= 16288 1
+ 11651 16283
+ 64 16290
+ 11676 16287
+ 11675 16292
= 16293 11694
+ 11676 10908
+ 10881 12998
= 16295 16296
spec 13960 10862 13961
spec 16297 11790 16298
refl 16291
law 16300
subst 16294 16290 16271 16299 16301
+ 16285 1
+ 11675 12998
= 16303 16304
spec 11810 11651 11811
spec 16305 16283 16306
subst 16289 16291 16272 16302 16307
* 5 5625
* 364 5625
+ 16309 16310
* 17 16199
* 512 16199
+ 16312 16313
= 16314 1
+ 16282 16310
+ 16285 16313
= 16317 16303
= 16313 1
+ 11190 16235
+ 11495 16241
= 16321 1
+ 10862 16235
+ 10881 16241
= 16324 10908
spec 11502 112 11503
refl 16323
law 16327
subst 16325 16235 11790 16326 16328
+ 1 16241
= 16321 16330
refl 16320
law 16332
subst 16331 11190 10862 11504 16333
subst 16322 16323 16283 16329 16334
* 512 8
+ 11495 11501
= 16336 16337
* 519 8
* 519 5
+ 16340 14104
= 16339 16341
all 16342
spec 74 364 2135
spec 16343 1 16344
spec 16338 112 16345
subst 16319 16320 16283 16335 16346
refl 16316
law 16348
subst 16318 16310 16283 16347 16349
+ 1 16313
= 16314 16351
= 16312 1
+ 59 11651
+ 69 11676
= 16355 13797
refl 16354
law 16357
subst 16356 59 64 13054 16358
spec 11043 1 11044
spec 72 112 16360
subst 16353 16354 16282 16359 16361
refl 16311
law 16363
subst 16352 16309 16282 16362 16364
subst 16315 16316 16284 16350 16365
* 16279 1
+ 70 11501
= 16367 16368
* 135 1
+ 238 59
= 16370 16371
all 16372
spec 80 5 2135
spec 16373 364 16374
spec 16369 5625 16375
subst 16281 16311 16284 16366 16376
subst 16281 16284 16272 16308 16377
* 16277 113
* 16279 6030
= 16380 16367
refl 16379
law 16382
subst 16381 113 5625 15860 16383
* 1 6030
= 16274 16385
spec 11137 5 11138
refl 16273
law 16388
subst 16386 475 16277 16387 16389
subst 16276 16379 16278 16384 16390
subst 16276 16278 16272 16378 16391
subst 16275 16273 16272 16392 16389
+ 10862 11651
+ 64 16394
+ 11790 16395
+ 10881 11676
+ 11675 16397
+ 16286 16398
= 16399 1
+ 11790 16394
+ 64 16401
+ 16286 16397
+ 11675 16403
= 16404 11694
= 16403 1
+ 11790 11651
+ 10862 16407
+ 16286 11676
+ 10881 16409
= 16410 10908
+ 16286 1
+ 1 16286
= 16412 16413
spec 15 11790 2135
spec 16414 11651 16415
refl 16408
law 16417
subst 16411 16407 16270 16416 16418
+ 16286 10908
+ 10881 16412
= 16420 16421
* 364 519
+ 16423 8
+ 16423 1
+ 5 16425
= 16424 16426
all 16427
spec 34 11790 2135
spec 16428 10862 16429
spec 16422 11651 16430
subst 16406 16408 16271 16419 16431
refl 16402
law 16433
subst 16405 16401 16271 16432 16434
+ 16286 11694
+ 11675 16412
= 16436 16437
spec 16428 64 16429
spec 16438 16394 16439
subst 16400 16402 16272 16435 16440
* 475 1
+ 11651 16442
+ 11790 16443
+ 16286 16260
= 16445 16412
= 16260 1
+ 64 10862
+ 11651 16448
+ 11675 10881
+ 11676 16450
= 16451 1
+ 11651 10862
+ 64 16453
+ 11676 10881
+ 11675 16455
= 16456 11694
spec 13798 10862 13799
refl 16454
law 16459
subst 16457 16453 16394 16458 16460
+ 11676 11694
= 16462 16304
spec 13960 64 13961
spec 16463 10862 16464
subst 16452 16454 16395 16461 16465
= 16260 12998
= 16259 1
* 16277 1
* 16279 5
= 16470 1
+ 59 11190
+ 69 11495
= 16473 1
+ 64 11190
+ 11675 11495
= 16476 11694
refl 16475
law 16478
subst 16477 11190 10862 11504 16479
= 16473 11508
refl 16472
law 16482
subst 16481 59 64 13054 16483
subst 16474 16475 16448 16480 16484
spec 16369 1 16375
subst 16471 16472 16448 16485 16486
= 16259 64
refl 16442
law 16489
subst 16488 475 16277 16387 16490
subst 16468 16469 16448 16487 16491
refl 16443
law 16493
subst 16467 16442 16448 16492 16494
subst 16447 16449 16395 16466 16495
refl 16444
law 16497
subst 16446 16443 16395 16496 16498
+ 1 16260
= 16261 16500
+ 16235 16443
refl 16502
law 16503
subst 16501 16235 11790 16326 16504
subst 16269 16444 16396 16499 16505
subst 16269 16396 16272 16441 16506
subst 16269 16272 16273 16393 16507
subst 16263 113 17 16268 16508
subst 16253 475 127 16258 16509
mp 16249 16250 16510
intro 16511
mp 16246 2135 16512
intro 16513
gen 16514
mp 116 2135 16515
intro 16516
dne 16517
mp 16240 2135 16518
intro 16519
gen 16520
mp 131 2135 16521
intro 16522
dne 16523
intro 16524
intro 16525
gen 16526
gen 16527
gen 16528
gen 16529
mp 158 16234 16530
intro 16531
+ 364 112
+ 16533 1
= 16534 133
imp 16535 89
all 16536
imp 16537 89
+ 512 127
+ 16539 1
= 16540 16533
imp 16541 89
all 16542
imp 16543 89
+ 16533 8
= 16545 133
spec 16542 8 2135
+ 16539 18
= 16548 5625
+ 10824 1
= 16548 16550
= 16548 1
+ 112 364
+ 5 16553
+ 1 16554
+ 475 113
+ 10824 6030
= 1 16557
= 16557 1
+ 16277 5625
+ 16279 16199
= 16561 1
+ 1 16553
+ 5 16563
spec 32 16553 6405
+ 364 5625
+ 5 16566
+ 512 16199
+ 17 16568
= 16569 25
= 16568 1
+ 1 16533
+ 5 16539
= 16573 8
spec 11137 112 11138
refl 16572
law 16576
subst 16574 16533 16553 16575 16577
+ 512 8
+ 5 2820
= 16579 16580
+ 519 8
+ 5 2840
= 16582 16583
all 16584
spec 34 364 2135
spec 16585 1 16586
spec 16581 112 16587
subst 16571 16572 16563 16578 16588
refl 16567
law 16590
subst 16570 16566 16563 16589 16591
+ 16279 1
+ 17 2820
= 16593 16594
spec 5636 364 5637
spec 16595 5625 16596
subst 16562 16567 16564 16592 16597
subst 16562 16564 16555 16565 16598
+ 16277 113
+ 16279 6030
= 16601 16593
refl 16600
law 16603
subst 16602 113 5625 15860 16604
+ 1 6030
= 16557 16606
refl 16556
law 16608
subst 16607 475 16277 16387 16609
subst 16559 16600 16560 16605 16610
subst 16559 16560 16555 16599 16611
subst 16558 16556 16555 16612 16609
+ 16553 13
+ 127 512
+ 16615 5601
= 16616 1
+ 1 16277
+ 112 16618
+ 5 16279
+ 127 16620
= 16621 1
+ 112 16277
+ 1 16623
+ 127 16279
+ 5 16625
= 16626 8
+ 127 25
= 16628 16185
spec 11427 5 11428
spec 16629 364 16630
refl 16624
law 16632
subst 16627 16623 16554 16631 16633
spec 11437 16277 11438
subst 16622 16624 16555 16634 16635
+ 364 13
+ 112 16637
+ 512 5601
+ 127 16639
= 16640 128
= 16639 1
+ 1 475
+ 5 10824
= 16644 8
refl 16643
law 16646
subst 16645 475 16277 16387 16647
spec 16581 5 16587
subst 16642 16643 16618 16648 16649
refl 16638
law 16651
subst 16641 16637 16618 16650 16652
+ 16615 1
+ 127 2820
= 16654 16655
+ 475 1
= 16657 11424
all 16658
spec 23 112 2135
spec 16659 364 16660
spec 16656 13 16661
subst 16617 16638 16619 16653 16662
subst 16617 16619 16555 16636 16663
+ 16553 8
+ 16615 18
= 16666 16654
refl 16665
law 16668
subst 16667 8 13 6393 16669
+ 1 18
= 16548 16671
refl 16545
law 16673
subst 16672 16533 16553 16575 16674
subst 16552 16665 16614 16670 16675
subst 16552 16614 16555 16664 16676
subst 16552 16555 16556 16613 16677
subst 16551 113 17 16268 16678
subst 16549 475 127 16258 16679
mp 16546 16547 16680
intro 16681
mp 16544 2135 16682
intro 16683
gen 16684
mp 116 2135 16685
intro 16686
dne 16687
mp 16538 2135 16688
intro 16689
gen 16690
mp 131 2135 16691
intro 16692
dne 16693
intro 16694
intro 16695
gen 16696
gen 16697
gen 16698
gen 16699
mp 145 16532 16700
intro 16701
= 11435 17
spec 15624 8 2135
+ 364 18
= 16705 1
= 16705 13
= 1 8584
subst 16708 6030 112 2135 8713
subst 3008 112 6030 16709 3149
+ 1 16199
+ 8584 5
= 1 16712
= 16712 1
+ 8911 5
= 16715 1
+ 5 7835
spec 32 127 6405
+ 17 475
= 16719 25
spec 11201 1 11202
refl 11436
law 16722
subst 16720 128 7835 16721 16723
+ 8911 1
+ 17 2206
= 16725 16726
spec 5636 127 5637
spec 16727 1 16728
subst 16716 11436 16717 16724 16729
subst 16716 16717 16711 16718 16730
= 16712 13
spec 11201 5 11202
refl 11742
law 16734
subst 16732 6030 16199 16733 16735
subst 16714 16208 16711 16731 16736
subst 16713 11742 16711 16737 16735
+ 127 13
+ 364 5601
= 16740 1
+ 5 8584
= 16742 8
refl 16606
law 16744
subst 16743 6030 16199 16733 16745
all 16581
spec 34 127 2135
spec 16747 1 16748
spec 11426 5 16749
subst 16741 16606 16711 16746 16750
= 16705 2206
refl 11435
law 16753
subst 16752 8 13 6393 16754
subst 16706 16739 16711 16751 16755
subst 16706 16711 11742 16738 16756
subst 16707 6030 112 16710 16757
subst 16706 113 17 16268 16758
mp 16703 16704 16759
intro 16760
mp 15626 2135 16761
intro 16762
gen 16763
mp 116 2135 16764
intro 16765
dne 16766
mp 10542 2135 16767
intro 16768
gen 16769
mp 116 2135 16770
intro 16771
dne 16772
intro 16773
intro 16774
gen 16775
gen 16776
gen 16777
mp 126 16702 16778
intro 16779
= 5719 1
spec 106 0 2135
= 5673 1
subst 16783 5 1 2135 5723
mp 16781 16782 16784
intro 16785
intro 16786
gen 16787
gen 16788
mp 111 16780 16789
intro 16790
= 5642 193
spec 100 51 2135
= 1 6
subst 16794 193 216 8526 16014
subst 8511 216 193 16795 8509
mp 16792 16793 16796
intro 16797
gen 16798
mp 103 16791 16799
intro 16800
spec 95 1 2135
spec 3 1 2135
mp 3 16802 16803
intro 16804
gen 16805
mp 98 16801 16806
intro 16807
= 8512 1
spec 90 0 2135
mp 16809 16810 8516
intro 16811
gen 16812
mp 93 16808 16813
intro 16814
* 69 193
* 5 193
* 17 16817
= 16816 16818
imp 84 16819
all 16820
* 59 0
* 1 0
* 5 16823
= 16822 16824
ind 84
* 69 0
= 16827 1
* 5 0
* 17 0
= 16830 70
= 1 16829
mul0 1
law 16833
refl 16823
law 16835
subst 16832 16823 0 16834 16836
refl 16829
law 16838
subst 16831 0 16823 16837 16839
= 1 16830
mul0 5
law 16842
subst 16841 16829 0 16843 16839
subst 4302 16829 16824 16840 16844
mul0 59
law 16846
subst 16828 0 16824 16845 16847
mp 16825 16826 16848
* 348 6
= 16850 1
+ 82 69
* 348 5
+ 16853 348
= 16854 1
+ 83 69
+ 14211 348
= 16857 1
+ 59 5
* 17 16859
+ 69 17
* 112 16861
= 16862 238
* 17 6
= 1 16864
mulS 5 1
law 16866
refl 16817
law 16868
subst 16865 16817 16859 16867 16869
refl 16860
law 16871
subst 16863 16859 16817 16870 16872
= 1 16862
+ 69 1
* 112 16875
+ 14211 238
= 16876 16877
spec 11877 59 11878
spec 16878 5 16879
subst 16874 16860 16856 16880 16872
subst 16858 16860 16818 16873 16881
= 16854 13359
refl 16852
law 16884
subst 16883 82 83 2135 16885
subst 16855 16856 16818 16882 16886
mulS 69 1
law 16888
subst 16851 16852 16818 16887 16889
intro 16890
gen 16891
mp 16821 16849 16892
gen 16893
gen 16894
mp 87 16815 16895
intro 16896
* 2806 5
= 16898 1
* 1 18
* 5 2806
= 16901 1
+ 7633 64
+ 11651 11675
= 16904 1
+ 70 64
+ 148 11675
+ 148 1
= 16907 16908
spec 66 1 2135
spec 65 5 16910
refl 16906
law 16912
subst 16909 64 59 16911 16913
+ 1 11675
= 16904 16915
spec 65 17 16910
refl 16903
law 16918
subst 16916 7633 70 16917 16919
subst 16905 16906 77 16914 16920
* 5 113
+ 11651 59
= 16922 16923
spec 73 17 11080
spec 16924 5 16925
subst 16902 16903 77 16921 16926
* 2806 1
* 1 2806
= 16928 16929
spec 66 18 2135
spec 16930 1 16931
subst 16899 16900 77 16927 16932
gen 16933
gen 16934
gen 16935
mp 81 16897 16936
intro 16937
* 17 8527
* 17 193
+ 69 16940
= 16939 16941
imp 72 16942
all 16943
* 5 8512
+ 59 16829
= 16945 16946
ind 72
* 17 5719
= 16949 1
= 69 1
+ 59 0
+ 69 0
= 16953 16875
refl 16952
law 16955
subst 16954 0 16829 16844 16956
= 1 16953
add0 59
law 16959
subst 16958 16952 59 16960 16956
subst 16951 16952 16946 16957 16961
= 16949 70
refl 16945
law 16964
subst 16963 8512 1 8516 16965
subst 16950 59 16946 16962 16966
mp 16947 16948 16967
* 112 8500
= 16969 1
* 17 9
* 112 1520
= 16972 1
+ 68 17
* 112 18
+ 16975 112
= 16976 1
+ 71 17
+ 348 148
+ 16979 112
= 16980 1
+ 70 17
+ 69 16982
+ 148 112
+ 348 16984
+ 348 1
= 16985 16986
* 112 6
= 1 16988
mulS 17 1
law 16990
refl 16940
law 16992
subst 16989 16940 16982 16991 16993
refl 16983
law 16995
subst 16987 16982 16940 16994 16996
+ 16979 1
+ 348 16908
= 16998 16999
+ 11646 5
+ 17001 1
+ 11646 8
= 17002 17003
all 17004
spec 23 69 2135
spec 17005 70 17006
spec 17000 17 17007
subst 16981 16983 16941 16997 17008
= 16976 5625
refl 16974
law 17011
subst 17010 68 71 2135 17012
subst 16977 16978 16941 17009 17013
mulS 17 8
law 17015
subst 16973 16974 16941 17014 17016
= 16969 238
addS 5 1
law 17019
refl 16939
law 17021
subst 17018 8527 9 17020 17022
subst 16970 16971 16941 17017 17023
intro 17024
gen 17025
mp 16944 16968 17026
gen 17027
gen 17028
mp 75 16938 17029
intro 17030
= 16817 15073
imp 65 17032
all 17033
= 16823 48
ind 65
= 16829 1
* 0 5
= 1 17038
spec 49 1 2135
refl 48
law 17041
subst 17039 48 0 17040 17042
subst 17037 0 48 17043 16834
mp 17035 17036 17044
= 16864 1
= 16861 1
+ 64 5
* 6 17
= 1 17049
spec 62 1 2135
spec 61 5 17051
refl 15073
law 17053
subst 17050 15073 17048 17052 17054
= 16861 42
refl 16859
law 17057
subst 17056 59 64 2135 17058
subst 17047 17048 15073 17055 17059
subst 17046 16859 15073 17060 16867
intro 17061
gen 17062
mp 17034 17045 17063
gen 17064
mp 67 17031 17065
intro 17066
* 6 193
+ 16817 193
= 17068 17069
imp 61 17070
all 17071
+ 16823 0
= 15192 17073
ind 61
= 15196 1
+ 16829 0
= 1 17077
add0 16823
law 17079
refl 17073
law 17081
subst 17078 17073 16823 17080 17082
subst 4302 16823 17073 17083 16837
subst 17076 0 17073 17084 15200
mp 17074 17075 17085
* 168 6
= 17087 1
+ 13762 168
= 17089 1
+ 60 6
+ 69 5
+ 17092 168
= 17093 1
+ 60 5
s 17095
+ 17092 17
s 17097
= 17098 1
+ 16859 1
s 17100
+ 16861 5
s 17102
= 17103 1
+ 16859 193
+ 16861 6
= 17106 16039
refl 17105
law 17108
subst 17107 16859 16817 16870 17109
= 1 17106
addS 16859 1
law 17112
subst 17111 17105 17101 17113 17109
subst 17104 17105 17069 17110 17114
= 17098 193
+ 17092 1
+ 16875 5
= 17117 17118
+ 445 1
+ 16986 5
= 17120 17121
all 17122
spec 29 59 2135
spec 17123 1 17124
spec 17119 5 17125
refl 17096
law 17127
subst 17116 17095 17100 17126 17128
subst 17099 17101 17069 17115 17129
addS 60 5
law 17131
subst 17094 17096 17069 17130 17132
= 17089 16043
subst 17134 58 60 2135 15320
subst 17090 17091 17069 17133 17135
mulS 6 1
law 17137
subst 17088 15318 17069 17136 17138
intro 17139
gen 17140
mp 17072 17086 17141
gen 17142
mp 63 17067 17143
intro 17144
* 51 193
= 17146 193
imp 56 17147
all 17148
* 51 0
= 17150 0
ind 56
mul0 51
law 17153
mp 17151 17152 17154
* 51 6
= 17156 1
+ 55 51
+ 7605 51
= 17159 1
+ 55 0
s 17161
+ 7605 0
s 17163
= 17164 1
s 55
s 7605
= 17167 193
refl 17166
law 17169
subst 17168 55 1 2135 17170
= 17164 193
add0 55
law 17173
refl 17162
law 17175
subst 17172 17161 55 17174 17176
subst 17165 17166 193 17171 17177
addS 55 0
law 17179
subst 17160 17162 193 17178 17180
mulS 51 1
law 17182
subst 17157 17158 193 17181 17183
intro 17184
gen 17185
mp 17149 17155 17186
mp 57 17145 17187
intro 17188
= 11026 1
+ 16823 1
+ 16829 5
= 17192 1
= 17192 13
refl 17191
law 17195
subst 17194 16823 0 16834 17196
subst 17193 2 1 16803 17197
mulS 1 0
law 17199
subst 17190 17191 1 17198 17200
gen 17201
mp 54 17189 17202
intro 17203
* 0 193
= 17205 0
imp 49 17206
all 17207
* 0 0
= 17209 0
ind 49
mul0 0
law 17212
mp 17210 17211 17213
* 0 6
= 17215 1
+ 48 0
+ 17038 0
= 17218 1
add0 48
law 17220
subst 17219 48 0 2135 17221
mulS 0 1
law 17223
subst 17216 17217 0 17222 17224
intro 17225
gen 17226
mp 17208 17214 17227
mp 50 17204 17228
intro 17229
= 113 25
imp 17231 2798
= 128 8
= 127 5
imp 17233 17234
all 17235
spec 40 17 2135
spec 17236 5 17237
spec 17232 1 17238
= 16083 1
spec 14 5 8508
subst 17240 13 8 17241 2135
subst 6225 42 8 17242 16119
mp 36 17239 17243
intro 17244
gen 17245
gen 17246
gen 17247
mp 47 17230 17248
intro 17249
+ 17 193
= 17251 8527
imp 17252 37
imp 38 17253
all 17254
= 5719 8512
imp 17256 104
ind 38
subst 16783 8512 1 8516 2135
subst 2202 5719 1 17259 16054
intro 17260
mp 17257 17258 17261
= 16080 9
inj 25 8
law 17264
+ 112 6
= 17266 1
subst 17267 8527 9 17020 2135
= 1 17266
addS 17 1
law 17270
refl 17251
law 17272
subst 17269 17251 16080 17271 17273
subst 16082 17251 9 17268 17274
mp 17263 17265 17275
mp 36 2135 17276
intro 17277
intro 17278
gen 17279
mp 17255 17262 17280
gen 17281
gen 17282
mp 41 17250 17283
intro 17284
+ 112 18
= 17286 1
+ 2806 5
= 17288 1
spec 5634 1 5638
= 17288 13
refl 19
law 17292
subst 17291 18 5601 5644 17293
subst 17289 8299 31 17290 17294
= 1 17288
+ 2806 1
= 17297 11720
spec 11744 5 11745
spec 17298 1 17299
subst 17296 19 20 17300 17293
subst 17287 19 31 17295 17301
gen 17302
gen 17303
gen 17304
mp 35 17285 17305
intro 17306
+ 17 13
+ 135 17
= 1 17309
spec 11744 1 11745
spec 5635 5 17311
refl 26
law 17313
subst 17310 26 17308 17312 17314
= 17286 113
refl 20
law 17317
subst 17316 8 13 6393 17318
subst 17287 17308 26 17315 17319
subst 17289 20 26 17320 17300
gen 17321
gen 17322
gen 17323
mp 30 17307 17324
intro 17325
+ 18 193
+ 17 8527
= 17327 17328
imp 21 17329
all 17330
+ 8 0
+ 5 8512
= 17332 17333
ind 21
+ 18 0
= 17336 1
= 18 25
= 1 5719
refl 8512
law 17340
subst 17339 8512 1 8516 17341
subst 17338 1 8512 17342 6358
add0 8
law 17344
subst 17337 8 17333 17343 17345
mp 17334 17335 17346
+ 2806 6
= 17348 1
s 19
s 17288
= 17351 1
s 20
s 17286
= 17354 1
+ 17 9
+ 112 1520
= 17357 113
= 1 8500
subst 17359 8527 9 17020 8529
refl 17356
law 17361
subst 17358 9 8527 17360 17362
= 1 17357
addS 17 8
law 17365
subst 17364 17356 17353 17366 17362
subst 17355 17356 17328 17363 17367
= 17351 193
refl 17350
law 17370
subst 17369 19 20 2135 17371
subst 17352 17353 17328 17368 17372
addS 18 1
law 17374
subst 17349 17350 17328 17373 17375
intro 17376
gen 17377
mp 17331 17347 17378
gen 17379
gen 17380
mp 24 17326 17381
intro 17382
= 8527 13545
imp 14 17384
all 17385
= 8512 2
ind 14
+ 0 5
= 1 17389
refl 2
law 17391
subst 17390 2 1 16803 17392
subst 16781 1 2 17393 8516
mp 17387 17388 17394
= 1 5699
spec 11 1 2135
spec 10 5 17397
subst 17396 13545 8306 17398 13556
subst 8324 8 13 2135 8326
subst 8285 8306 13545 17399 17400
subst 8501 9 13545 17401 17020
intro 17402
gen 17403
mp 17386 17395 17404
gen 17405
mp 16 17383 17406
intro 17407
+ 6 193
s 8527
= 17409 17410
imp 10 17411
all 17412
+ 193 0
= 17414 8513
ind 10
+ 6 0
= 17417 1
subst 15991 1 8512 17342 16014
add0 193
law 17420
subst 17418 193 8513 17419 17421
mp 17415 17416 17422
+ 168 6
= 17424 1
s 7
s 5594
= 17427 1
s 9
s 1520
= 17430 193
refl 17429
law 17432
subst 17431 9 8527 17360 17433
= 17427 193
refl 17426
law 17436
subst 17435 7 9 2135 17437
subst 17428 17429 17410 17434 17438
addS 6 1
law 17440
subst 17425 17426 17410 17439 17441
intro 17442
gen 17443
mp 17413 17423 17444
gen 17445
mp 12 17408 17446
intro 17447
+ 0 193
= 17449 193
imp 3 17450
all 17451
+ 0 0
= 17453 0
ind 3
mp 17454 17455 7784
+ 0 6
= 17457 1
s 2
s 17389
= 17460 193
refl 17459
law 17462
subst 17461 2 1 2135 17463
addS 0 1
law 17465
subst 17458 17459 193 17464 17466
intro 17467
gen 17468
mp 17452 17456 17469
mp 4 17448 17470"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 6 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → (n9 = n10))))) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n7) = n6)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8))))) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (n5 = n6))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n9 + n10) = (Nat.succ 0)) → False)) → False))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n7)) → False)) → False) → False)) → False) → (n7 = (Nat.succ 0)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → (n9 = n10))))) → (((Nat.succ n7) = n6) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (n8 = 0))))))))))))))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = (n5 + n7))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 + n1) + (Nat.succ 0)) = n2) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n9 + n10) = (Nat.succ 0)) → False)) → False))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))) → (((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n7) → False)) → False))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7))))) → (((∀ n6 : Nat, (((n5 + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → ((n7 = n8) → False))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7)))))) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9))))) → (((∀ n8 : Nat, (((n5 + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n10)) → False)) → False) → False)) → False) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False))))))) → (((∀ n9 : Nat, (((n5 + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)) → False)) → False) → False)) → False) → ((n10 = n11) → False))))))) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n7) → False)) → False)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)) → False)) → False) → False)) → False) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8)))))) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)) → False)) → False) → False)) → False) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8)))))) → (n5 = n6)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)) → False)) → False) → False)) → False))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)) → False)) → False) → False)) → False))))) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n7) * n5))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((n7 + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((n8 = 0) → ((n9 = 0) → False)) → False) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n10) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = n7) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n11) * n3))) + n15)) → False)) → False) → False)) → False) → ((((n8 = ((n12 + n14) + (Nat.succ 0))) → ((n9 = ((n13 + n15) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (n5 = n6))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → (n9 = n10))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → (((Nat.succ (Nat.succ 0)) * n7) = n6)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)))) → (n7 = n8))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (n5 = n6))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, ((n9 + n10) = (Nat.succ 0))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n7)))) → (n7 = (Nat.succ 0)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (Nat.succ n11))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (Nat.succ n10))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = n10)))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → (n9 = n10))))) → (((Nat.succ n7) = n6) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (n8 = 0))))))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))))))))))))) → (n6 = (n5 + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 + n1) + (Nat.succ 0)) = n2) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = 0)) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, ((n9 + n10) = (Nat.succ 0))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))) → ((∃ n8 : Nat, ((n7 + n8) = n6)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n7)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)))) → (n8 = n9)))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (∃ n8 : Nat, (((Nat.succ 0) + n8) = n7)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → (n6 = n7))))) → ((∃ n6 : Nat, ((n5 + n6) = n4)) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n5)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → ((n7 = n8) → False))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)))) → (n6 = n7)))))) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n4))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)))) → (n8 = n9))))) → ((∃ n8 : Nat, ((n5 + n8) = n4)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n10)))) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n9)))) → (n8 = n9)))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)))) → (n6 = n7)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = n10)))))))) → ((∃ n9 : Nat, ((n5 + n9) = n4)) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)))) → ((n10 = n11) → False))))))) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n5)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n7))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)))) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n8)))) → (n7 = n8)))))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)))) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → (n7 = n8)))))) → (n5 = n6)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)))))))) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n7) * n5))) + n9)))) → (n8 = n9)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, ((n7 + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((((n8 = 0) ∧ (n9 = 0)) → False) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n10) + n16) = n7)) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = n7)) ∧ (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n11) * n3))) + n15)))) ∧ ((n8 = ((n12 + n14) + (Nat.succ 0))) ∧ (n9 = ((n13 + n15) + (Nat.succ 0))))))))))))))))))))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (n5 = n6)))))))))))))))))))))))))) :=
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
