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
  peanis_table% "v n6
v n0
+ 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 3 9
v n4
= 10 11
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 9 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
= 14 11
imp 25 5
all 26
imp 27 5
v n1
+ 11 29
v n3
= 30 31
imp 28 32
+ 11 1
= 34 3
imp 35 5
all 36
imp 37 5
= 29 19
imp 38 39
imp 40 5
imp 33 41
imp 42 5
s 29
+ 44 1
= 45 11
imp 46 5
all 47
imp 48 5
= 29 2
imp 50 5
imp 49 51
imp 52 5
imp 53 5
all 54
imp 55 5
= 45 31
imp 57 5
all 58
imp 59 5
= 29 14
imp 61 5
imp 60 62
imp 63 5
imp 64 5
all 65
imp 66 5
imp 67 5
imp 56 68
imp 43 69
imp 24 70
all 71
all 72
all 73
all 74
all 75
all 76"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 11 9
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 20
+ 135 0
= 136 9
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 10 8
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 0 1
imp 150 83
s 0
= 8 152
imp 153 83
all 154
imp 155 83
imp 151 156
all 157
imp 97 83
= 11 20
imp 160 83
all 161
imp 162 83
imp 159 163
all 164
all 165
imp 93 83
= 136 8
imp 168 83
all 169
imp 170 83
imp 167 171
imp 97 172
all 173
all 174
= 28 101
imp 176 83
all 177
imp 178 83
imp 179 160
imp 106 150
imp 181 83
imp 180 182
imp 183 83
imp 184 180
all 185
all 186
all 187
= 10 20
imp 189 83
all 190
imp 191 83
imp 159 192
all 193
all 194
imp 171 83
imp 196 163
all 197
all 198
= 101 8
= 20 0
+ 101 20
= 202 11
imp 201 203
imp 200 204
all 205
all 206
all 207
all 208
+ 54 0
= 152 210
all 211
* 1 20
+ 213 0
= 8 214
imp 93 215
all 216
all 217
all 218
v n6
v n5
+ 220 221
= 222 20
+ 116 101
= 224 8
* 220 0
+ 226 116
* 221 0
+ 228 101
+ 227 229
+ 70 8
= 230 231
imp 225 232
imp 223 233
all 234
all 235
all 236
all 237
all 238
all 239
all 240
= 28 21
imp 242 83
all 243
imp 244 83
all 245
all 246
s 202
+ 248 0
= 249 124
imp 250 83
all 251
imp 252 83
imp 171 253
all 254
all 255
all 256
imp 184 181
all 258
all 259
all 260
= 124 20
imp 121 262
= 102 116
imp 264 83
all 265
imp 266 83
= 8 1
imp 267 268
imp 269 83
imp 263 270
imp 271 83
= 10 101
imp 273 83
all 274
imp 275 83
= 8 117
imp 277 83
imp 276 278
imp 279 83
imp 280 83
all 281
imp 282 83
= 117 8
imp 284 83
all 285
imp 286 83
imp 276 83
imp 287 288
imp 289 83
imp 283 290
imp 272 291
all 292
all 293
all 294
all 295
hyp
spec 148 0 297
+ 221 0
= 299 8
imp 300 83
all 301
imp 302 83
= 10 221
imp 304 83
all 305
imp 306 83
= 136 220
imp 308 83
all 309
imp 310 83
+ 220 0
= 312 8
imp 313 83
all 314
imp 315 83
imp 316 171
imp 311 317
s 101
+ 319 0
= 320 20
imp 321 83
all 322
imp 323 83
= 320 8
imp 325 83
all 326
imp 327 83
imp 97 328
imp 324 329
all 330
spec 114 152 297
spec 331 116 332
spec 318 0 333
imp 307 83
imp 316 335
= 10 116
imp 337 83
all 338
imp 339 83
= 8 312
imp 341 83
imp 340 342
imp 343 83
imp 344 83
all 345
imp 346 83
= 312 221
imp 348 83
all 349
imp 350 83
+ 221 20
= 352 116
imp 351 353
= 299 220
imp 355 83
all 356
imp 357 83
= 20 1
imp 358 359
imp 360 83
imp 354 361
imp 362 83
v n7
+ 364 0
= 365 220
imp 366 83
all 367
imp 368 83
+ 220 101
= 370 221
imp 369 371
= 312 364
imp 373 83
all 374
imp 375 83
= 101 1
imp 376 377
imp 378 83
imp 372 379
imp 380 83
= 8 365
imp 382 83
imp 307 383
imp 384 83
imp 385 83
all 386
imp 387 83
= 365 8
imp 389 83
all 390
imp 391 83
= 10 220
imp 393 83
all 394
imp 395 83
imp 396 83
imp 392 397
imp 398 83
imp 388 399
imp 381 400
v n8
+ 402 0
= 403 364
imp 404 83
all 405
imp 406 83
+ 364 8
= 408 220
imp 407 409
= 365 402
imp 411 83
all 412
imp 413 83
imp 414 268
imp 415 83
imp 410 416
imp 417 83
= 8 403
imp 419 83
imp 276 420
imp 421 83
imp 422 83
all 423
imp 424 83
= 403 8
imp 426 83
all 427
imp 428 83
= 10 364
imp 430 83
all 431
imp 432 83
imp 433 83
imp 429 434
imp 435 83
imp 425 436
imp 418 437
all 438
v n9
+ 440 0
= 441 101
imp 442 83
all 443
imp 444 83
+ 402 8
= 446 20
imp 445 447
= 102 440
imp 449 83
all 450
imp 451 83
imp 452 268
imp 453 83
imp 448 454
imp 455 83
= 8 441
imp 457 83
imp 276 458
imp 459 83
imp 460 83
all 461
imp 462 83
= 441 8
imp 464 83
all 465
imp 466 83
imp 467 288
imp 468 83
imp 463 469
imp 456 470
all 471
all 472
spec 295 221 297
spec 473 116 474
spec 439 20 475
spec 401 0 476
mp 363 477 297
mp 347 478 297
mp 307 297 297
intro 480
intro 481
mp 336 479 482
intro 483
dne 484
mp 307 334 485
imp 340 83
imp 303 487
= 8 299
imp 489 83
imp 276 490
imp 491 83
imp 492 83
all 493
imp 494 83
= 299 116
imp 496 83
all 497
imp 498 83
+ 116 8
= 500 101
imp 499 501
= 117 221
imp 503 83
all 504
imp 505 83
imp 506 268
imp 507 83
imp 502 508
imp 509 83
imp 336 83
imp 347 511
imp 363 512
+ 220 8
= 514 221
imp 369 515
imp 376 268
imp 517 83
imp 516 518
imp 519 83
imp 276 383
imp 521 83
imp 522 83
all 523
imp 524 83
imp 525 399
imp 520 526
all 527
= 403 101
imp 529 83
all 530
imp 531 83
= 408 20
imp 532 533
= 102 402
imp 535 83
all 536
imp 537 83
imp 538 268
imp 539 83
imp 534 540
imp 541 83
imp 429 288
imp 543 83
imp 425 544
imp 542 545
all 546
all 547
spec 295 116 297
spec 548 101 549
spec 528 8 550
spec 513 0 551
mp 510 552 297
mp 495 553 297
mp 303 297 297
intro 555
intro 556
mp 488 554 557
intro 558
dne 559
mp 303 486 560
mp 147 298 561
intro 562
intro 563
intro 564
intro 565
gen 566
gen 567
gen 568
gen 569
gen 570
gen 571
intro 572
= 299 20
imp 574 83
all 575
imp 576 83
= 136 116
imp 578 83
all 579
imp 580 83
imp 581 83
imp 577 582
imp 583 83
imp 506 83
= 122 101
= 0 20
refl 8
law 588
subst 587 8 117 297 589
= 312 514
imp 591 83
all 592
imp 593 83
spec 246 116 297
spec 594 0 595
subst 316 117 8 590 596
mp 577 297 597
+ 220 116
= 10 599
imp 600 83
all 601
imp 602 83
+ 220 20
s 604
+ 605 0
= 606 514
imp 607 83
all 608
imp 609 83
imp 171 610
+ 364 20
s 612
+ 613 0
= 614 408
imp 615 83
all 616
imp 617 83
imp 171 618
all 619
spec 256 116 297
spec 620 0 621
spec 611 20 622
mp 276 623 297
subst 603 117 8 590 624
subst 328 122 101 297 625
mp 581 598 626
intro 627
intro 628
imp 499 586
imp 506 359
imp 631 83
imp 630 632
imp 633 83
imp 351 496
imp 358 150
imp 636 83
imp 635 637
imp 638 83
imp 639 635
= 28 220
imp 641 83
all 642
imp 643 83
= 11 221
imp 644 645
= 312 20
imp 647 83
all 648
imp 649 83
imp 650 150
imp 651 83
imp 646 652
imp 653 83
imp 654 646
all 655
spec 187 101 297
spec 656 116 657
spec 640 20 658
mp 634 659 297
s 221
+ 661 0
= 662 116
imp 663 83
all 664
imp 665 83
= 299 661
imp 667 83
all 668
imp 669 83
s 220
= 312 671
imp 672 83
all 673
imp 674 83
+ 671 0
= 676 8
imp 677 83
all 678
imp 679 83
imp 680 316
imp 675 681
= 365 20
imp 683 83
all 684
imp 685 83
imp 97 392
imp 686 687
all 688
s 116
spec 114 116 297
spec 689 690 691
spec 682 101 692
spec 91 116 297
mp 670 693 694
imp 303 83
imp 696 307
spec 194 101 297
spec 697 116 698
mp 585 699 297
mp 666 695 700
mp 499 660 701
mp 586 629 702
mp 584 297 703
intro 704
= 10 1
imp 706 83
all 707
imp 708 83
= 136 1
imp 710 83
all 711
imp 712 83
imp 86 171
imp 713 714
spec 331 1 332
spec 715 0 716
imp 639 636
imp 654 651
all 719
spec 260 101 297
spec 720 116 721
spec 718 20 722
mp 634 723 297
mp 506 724 297
subst 171 20 1 725 297
mp 709 717 726
spec 86 0 297
mp 86 727 728
mp 147 298 729
intro 730
dne 731
mp 584 297 732
intro 733
mp 585 705 734
intro 735
dne 736
intro 737
mp 277 297 297
intro 739
intro 740
mp 279 297 741
intro 742
dne 743
mp 277 738 744
intro 745
mp 276 297 297
intro 747
intro 748
mp 279 297 749
intro 750
dne 751
mp 276 746 752
mp 584 297 753
intro 754
gen 755
mp 282 297 756
intro 757
dne 758
intro 759
intro 760
gen 761
gen 762
gen 763
gen 764
mp 296 573 765
intro 766
mp 181 297 297
intro 768
intro 769
mp 183 297 770
intro 771
dne 772
mp 106 773 297
intro 774
intro 775
gen 776
gen 777
gen 778
mp 261 767 779
intro 780
+ 124 0
= 782 202
imp 783 83
all 784
imp 785 83
imp 786 83
= 123 8
imp 788 83
all 789
imp 790 83
imp 791 83
= 10 122
imp 793 83
all 794
imp 795 83
imp 792 796
spec 194 28 297
spec 797 21 798
+ 8 202
s 800
+ 801 0
= 802 800
imp 803 83
all 804
imp 805 83
+ 0 21
spec 148 807 297
+ 135 124
+ 809 0
= 810 800
imp 811 83
all 812
imp 813 83
= 802 809
imp 815 83
all 816
imp 817 83
+ 20 224
s 819
+ 820 0
+ 319 122
= 821 822
imp 823 83
all 824
imp 825 83
+ 822 0
= 827 8
imp 828 83
all 829
imp 830 83
= 821 8
imp 832 83
all 833
imp 834 83
imp 831 835
imp 826 836
+ 221 116
+ 101 838
s 839
+ 840 0
= 841 20
imp 842 83
all 843
imp 844 83
= 841 8
imp 846 83
all 847
imp 848 83
imp 97 849
imp 845 850
all 851
+ 9 28
s 807
spec 114 854 297
spec 852 853 855
spec 837 807 856
+ 854 1
= 858 853
spec 816 1 297
+ 801 1
= 861 0
* 54 8
* 54 20
+ 864 54
+ 863 865
+ 55 866
= 0 809
= 809 0
+ 213 54
+ 863 870
+ 51 871
* 1 8
+ 864 1
+ 873 874
+ 55 875
+ 872 876
+ 871 875
= 878 866
+ 1 54
= 880 54
* 1 101
+ 882 54
+ 864 883
* 54 101
+ 885 1
+ 213 886
+ 884 887
+ 885 54
+ 864 889
= 888 890
+ 51 884
+ 55 887
+ 892 893
+ 55 890
= 894 895
imp 891 896
imp 881 897
* 1 116
+ 899 54
+ 885 900
* 54 116
+ 902 1
+ 882 903
+ 901 904
= 905 8
+ 51 901
+ 55 904
+ 907 908
+ 55 8
= 909 910
imp 906 911
imp 881 912
all 913
= 880 20
* 1 221
+ 916 54
+ 902 917
* 54 221
+ 919 1
+ 899 920
+ 918 921
= 922 8
+ 51 918
+ 55 921
+ 924 925
= 926 231
imp 923 927
imp 915 928
all 929
all 930
* 1 220
+ 932 54
+ 919 933
+ 934 101
= 935 8
+ 51 934
+ 55 101
+ 937 938
= 939 231
imp 936 940
imp 915 941
all 942
all 943
all 944
+ 51 116
+ 946 938
= 947 231
imp 225 948
imp 915 949
all 950
all 951
all 952
all 953
+ 1 221
= 955 20
+ 946 229
= 957 231
imp 225 958
imp 956 959
all 960
all 961
all 962
all 963
all 964
spec 240 1 297
spec 965 54 966
spec 954 871 967
spec 945 875 968
spec 931 54 969
spec 914 866 970
spec 898 0 971
spec 6 54 297
mp 881 972 973
+ 870 874
= 975 865
+ 54 1
= 977 54
+ 883 886
= 979 889
+ 55 883
+ 51 886
+ 981 982
+ 55 889
= 983 984
imp 980 985
imp 978 986
+ 900 903
= 988 8
+ 55 900
+ 51 903
+ 990 991
= 992 910
imp 989 993
imp 978 994
all 995
= 977 20
+ 917 920
= 998 8
+ 55 917
+ 51 920
+ 1000 1001
= 1002 231
imp 999 1003
imp 997 1004
all 1005
all 1006
+ 933 101
= 1008 8
+ 55 933
+ 51 101
+ 1010 1011
= 1012 231
imp 1009 1013
imp 997 1014
all 1015
all 1016
all 1017
+ 55 116
+ 1019 1011
= 1020 231
imp 225 1021
imp 997 1022
all 1023
all 1024
all 1025
all 1026
+ 54 221
= 1028 20
+ 1019 229
= 1030 231
imp 225 1031
imp 1029 1032
all 1033
all 1034
all 1035
all 1036
all 1037
spec 240 54 297
spec 1038 1 1039
spec 1027 870 1040
spec 1018 874 1041
spec 1007 54 1042
spec 996 865 1043
spec 987 8 1044
spec 3 54 297
mp 978 1045 1046
+ 51 54
+ 55 1
+ 1048 1049
+ 55 54
= 1050 1051
imp 978 1052
imp 881 1053
= 977 8
= 1050 910
imp 1055 1056
imp 881 1057
all 1058
= 1050 231
imp 1055 1060
imp 915 1061
all 1062
all 1063
+ 54 101
= 1065 8
+ 1048 938
= 1067 231
imp 1066 1068
imp 915 1069
all 1070
all 1071
all 1072
spec 954 54 967
spec 1073 1 1074
spec 1064 54 1075
spec 1059 54 1076
spec 1054 20 1077
mp 881 1078 973
mp 978 1079 1046
mp 976 1047 1080
mp 879 974 1081
= 28 876
= 9 872
+ 873 884
= 135 1085
= 124 0
+ 1085 0
= 809 1088
imp 1087 1089
imp 1086 1090
= 319 8
= 122 0
= 822 11
imp 1093 1094
imp 1092 1095
all 1096
= 690 8
+ 690 20
= 1099 11
imp 201 1100
imp 1098 1101
all 1102
all 1103
spec 208 9 297
spec 1104 28 1105
spec 1097 872 1106
spec 1091 876 1107
= 135 0
+ 54 8
+ 54 20
= 1111 0
+ 873 870
+ 51 1113
+ 213 1
+ 863 1115
+ 51 1116
+ 1114 1117
+ 1113 1116
= 1119 871
+ 1 1
= 1121 1
+ 213 883
+ 882 1
+ 864 1124
+ 1123 1125
= 1126 884
+ 51 1123
+ 51 1125
+ 1128 1129
= 1130 892
imp 1127 1131
imp 1122 1132
+ 882 900
+ 899 1
+ 885 1135
+ 1134 1136
= 1137 8
+ 51 1134
+ 51 1136
+ 1139 1140
+ 51 8
= 1141 1142
imp 1138 1143
imp 1122 1144
all 1145
= 1121 20
+ 899 917
+ 916 1
+ 902 1149
+ 1148 1150
= 1151 8
+ 51 1148
+ 51 1150
+ 1153 1154
= 1155 231
imp 1152 1156
imp 1147 1157
all 1158
all 1159
+ 916 933
+ 1161 101
= 1162 8
+ 51 1161
+ 1164 1011
= 1165 231
imp 1163 1166
imp 1147 1167
all 1168
all 1169
all 1170
+ 946 1011
= 1172 231
imp 225 1173
imp 1147 1174
all 1175
all 1176
all 1177
all 1178
spec 965 1 966
spec 1179 1113 1180
spec 1171 1116 1181
spec 1160 1 1182
spec 1146 871 1183
spec 1133 0 1184
spec 3 1 297
mp 1122 1185 1186
+ 870 1115
= 1188 870
+ 883 1124
= 1190 883
+ 51 883
+ 55 1124
+ 1192 1193
= 1194 981
imp 1191 1195
imp 881 1196
+ 900 1135
= 1198 8
+ 51 900
+ 55 1135
+ 1200 1201
= 1202 910
imp 1199 1203
imp 881 1204
all 1205
+ 917 1149
= 1207 8
+ 51 917
+ 55 1149
+ 1209 1210
= 1211 231
imp 1208 1212
imp 915 1213
all 1214
all 1215
+ 51 933
+ 1217 938
= 1218 231
imp 1009 1219
imp 915 1220
all 1221
all 1222
all 1223
spec 954 870 967
spec 1224 1115 1225
spec 1216 54 1226
spec 1206 870 1227
spec 1197 8 1228
mp 881 1229 973
+ 51 1
+ 1048 1231
= 1232 1048
imp 978 1233
imp 1122 1234
= 1232 1142
imp 1055 1236
imp 1122 1237
all 1238
= 1232 231
imp 1055 1240
imp 1147 1241
all 1242
all 1243
+ 1048 1011
= 1245 231
imp 1066 1246
imp 1147 1247
all 1248
all 1249
all 1250
spec 1179 54 1180
spec 1251 1 1252
spec 1244 1 1253
spec 1239 54 1254
spec 1235 20 1255
mp 1122 1256 1186
mp 978 1257 1046
mp 1189 1230 1258
mp 1120 1187 1259
= 8 1117
= 54 1114
+ 873 1123
= 54 1263
+ 1263 0
= 1111 1265
imp 201 1266
imp 1264 1267
= 54 8
= 101 0
= 1065 11
imp 1270 1271
imp 1269 1272
all 1273
= 1111 11
imp 201 1275
imp 1269 1276
all 1277
all 1278
spec 208 54 297
spec 1279 8 1280
spec 1274 1114 1281
spec 1268 1117 1282
= 54 1113
= 54 0
+ 873 0
= 54 1286
imp 1285 1287
spec 218 0 297
spec 217 54 1289
spec 1288 1113 1290
= 54 870
= 54 214
imp 1285 1293
+ 882 0
= 8 1295
imp 93 1296
all 1297
spec 218 8 297
spec 1298 54 1299
spec 1294 870 1300
= 54 54
= 54 1295
imp 1285 1303
+ 899 0
= 8 1305
imp 93 1306
all 1307
spec 218 20 297
spec 1308 54 1309
spec 1304 54 1310
refl 54
law 1312
mp 1302 1311 1313
mp 1292 1301 1314
mp 1284 1291 1315
mp 1262 1283 1316
+ 873 1125
= 0 1318
= 1318 0
+ 1 8
spec 6 8 297
+ 1 1116
+ 1 1125
= 1324 5
= 1125 0
+ 8 1
add0 8
law 1328
+ 8 1115
+ 20 1124
= 1331 28
= 1124 0
add0 1
law 1334
= 1124 2
spec 52 20 297
refl 1115
law 1338
subst 1336 213 1 1337 1339
subst 1333 1121 1 1335 1340
refl 1330
law 1342
subst 1332 1115 1 1341 1343
+ 0 1124
= 1125 1345
spec 56 8 297
refl 1116
law 1348
subst 1346 863 8 1347 1349
subst 1326 1330 1327 1344 1350
subst 1326 1327 8 1329 1351
refl 1323
law 1353
subst 1325 1116 8 1352 1354
+ 0 1125
= 1318 1356
spec 52 0 297
refl 1117
law 1359
subst 1357 51 1 1358 1360
subst 1320 1323 1321 1355 1361
subst 1320 1321 8 1322 1362
subst 1319 1117 8 1363 1360
mp 1261 1317 1364
subst 1112 1118 872 1260 1365
spec 211 8 297
subst 1109 1110 872 1366 1367
mp 1084 1108 1368
+ 51 875
+ 873 1115
+ 55 1371
+ 1370 1372
+ 875 1371
= 1374 875
+ 213 1124
+ 887 1376
= 1377 887
+ 51 887
+ 55 1376
+ 1379 1380
= 1381 893
imp 1378 1382
imp 881 1383
+ 882 1135
+ 904 1385
= 1386 8
+ 51 904
+ 55 1385
+ 1388 1389
= 1390 910
imp 1387 1391
imp 881 1392
all 1393
+ 899 1149
+ 921 1395
= 1396 8
+ 51 921
+ 55 1395
+ 1398 1399
= 1400 231
imp 1397 1401
imp 915 1402
all 1403
all 1404
* 54 220
+ 1406 1
+ 916 1407
+ 1408 101
= 1409 8
+ 51 1408
+ 1411 938
= 1412 231
imp 1410 1413
imp 915 1414
all 1415
all 1416
all 1417
spec 954 875 967
spec 1418 1371 1419
spec 1405 54 1420
spec 1394 875 1421
spec 1384 0 1422
mp 881 1423 973
+ 874 1115
= 1425 874
+ 886 1124
= 1427 886
+ 51 1124
+ 982 1429
= 1430 982
imp 1428 1431
imp 1122 1432
+ 903 1135
= 1434 8
+ 51 1135
+ 991 1436
= 1437 1142
imp 1435 1438
imp 1122 1439
all 1440
+ 920 1149
= 1442 8
+ 51 1149
+ 1001 1444
= 1445 231
imp 1443 1446
imp 1147 1447
all 1448
all 1449
+ 1407 101
= 1451 8
+ 51 1407
+ 1453 1011
= 1454 231
imp 1452 1455
imp 1147 1456
all 1457
all 1458
all 1459
spec 1179 874 1180
spec 1460 1115 1461
spec 1450 1 1462
spec 1441 874 1463
spec 1433 8 1464
mp 1122 1465 1186
+ 1049 1231
= 1467 1049
imp 1122 1468
imp 978 1469
= 1121 8
= 1467 910
imp 1471 1472
imp 978 1473
all 1474
= 1467 231
imp 1471 1476
imp 997 1477
all 1478
all 1479
+ 1 101
= 1481 8
+ 1049 1011
= 1483 231
imp 1482 1484
imp 997 1485
all 1486
all 1487
all 1488
spec 1027 1 1040
spec 1489 1 1490
spec 1480 54 1491
spec 1475 1 1492
spec 1470 20 1493
mp 978 1494 1046
mp 1122 1495 1186
mp 1426 1466 1496
mp 1375 1424 1497
= 0 1372
= 20 1370
+ 873 887
= 101 1501
+ 1501 0
= 124 1503
imp 93 1504
imp 1502 1505
= 116 8
= 122 11
imp 201 1508
imp 1507 1509
all 1510
= 221 8
= 352 11
imp 201 1513
imp 1512 1514
all 1515
all 1516
spec 208 20 297
spec 1517 0 1518
spec 1511 1370 1519
spec 1506 1372 1520
= 0 1501
= 1501 0
+ 1 20
spec 6 20 297
+ 1 875
+ 1 887
= 1527 5
= 887 0
+ 1 874
+ 1 886
= 1531 5
= 886 0
+ 20 1
add0 20
law 1535
= 886 2
spec 56 20 297
refl 874
law 1539
subst 1537 864 20 1538 1540
subst 1533 1534 20 1536 1541
refl 1530
law 1543
subst 1532 874 20 1542 1544
+ 0 886
= 887 1546
spec 52 8 297
refl 875
law 1549
subst 1547 873 1 1548 1550
subst 1529 1530 1524 1545 1551
subst 1529 1524 20 1525 1552
refl 1526
law 1554
subst 1528 875 20 1553 1555
+ 0 887
= 1501 1557
refl 1370
law 1559
subst 1558 51 1 1358 1560
subst 1523 1526 1524 1556 1561
subst 1523 1524 20 1525 1562
subst 1522 1370 20 1563 1560
mp 1500 1521 1564
+ 863 1376
= 0 1566
= 1566 0
add0 0
law 1569
+ 0 1371
+ 8 1376
= 1572 11
= 1376 0
+ 1 1115
+ 1 1124
= 1576 5
refl 1575
law 1578
subst 1577 1115 1 1341 1579
= 1376 1345
refl 1371
law 1582
subst 1581 873 1 1548 1583
subst 1574 1575 1121 1580 1584
subst 1574 1121 1 1335 1585
refl 1571
law 1587
subst 1573 1371 1 1586 1588
+ 0 1376
= 1566 1590
spec 56 0 297
refl 1372
law 1593
subst 1591 55 0 1592 1594
subst 1568 1571 2 1589 1595
subst 1568 2 0 1570 1596
subst 1567 1372 0 1597 1594
mp 1499 1565 1598
subst 1087 1373 876 1498 1599
mp 1083 1369 1600
subst 869 877 867 1082 1601
refl 853
law 1603
subst 868 853 867 1602 1604
+ 51 1371
+ 867 1606
+ 866 1371
= 1608 866
+ 890 1376
= 1610 890
+ 51 1376
+ 895 1612
= 1613 895
imp 1611 1614
imp 978 1615
+ 902 54
+ 885 1617
+ 1618 1385
= 1619 8
+ 55 1618
+ 51 1385
+ 1621 1622
= 1623 910
imp 1620 1624
imp 978 1625
all 1626
+ 919 54
+ 902 1628
+ 1629 1395
= 1630 8
+ 55 1629
+ 51 1395
+ 1632 1633
= 1634 231
imp 1631 1635
imp 997 1636
all 1637
all 1638
+ 1406 54
+ 919 1640
+ 1641 101
= 1642 8
+ 55 1641
+ 1644 1011
= 1645 231
imp 1643 1646
imp 997 1647
all 1648
all 1649
all 1650
spec 1027 866 1040
spec 1651 1371 1652
spec 1639 54 1653
spec 1627 866 1654
spec 1616 0 1655
mp 978 1656 1046
+ 865 1115
= 1658 865
+ 889 1124
= 1660 889
+ 984 1429
= 1662 984
imp 1661 1663
imp 978 1664
+ 1617 1135
= 1666 8
+ 55 1617
+ 1668 1436
= 1669 910
imp 1667 1670
imp 978 1671
all 1672
+ 1628 1149
= 1674 8
+ 55 1628
+ 1676 1444
= 1677 231
imp 1675 1678
imp 997 1679
all 1680
all 1681
+ 1640 101
= 1683 8
+ 55 1640
+ 1685 1011
= 1686 231
imp 1684 1687
imp 997 1688
all 1689
all 1690
all 1691
spec 1027 865 1040
spec 1692 1115 1693
spec 1682 54 1694
spec 1673 865 1695
spec 1665 8 1696
mp 978 1697 1046
+ 1051 1231
= 1699 1051
imp 978 1700
imp 978 1701
= 1699 910
imp 1055 1703
imp 978 1704
all 1705
= 1699 231
imp 1055 1707
imp 997 1708
all 1709
all 1710
+ 1051 1011
= 1712 231
imp 1066 1713
imp 997 1714
all 1715
all 1716
all 1717
spec 1027 54 1040
spec 1718 1 1719
spec 1711 54 1720
spec 1706 54 1721
spec 1702 20 1722
mp 978 1723 1046
mp 978 1724 1046
mp 1659 1698 1725
mp 1609 1657 1726
= 1 1606
= 854 867
+ 863 890
= 801 1730
= 1 0
+ 1730 0
= 861 1733
imp 1732 1734
imp 1731 1735
= 820 8
+ 820 1
= 1738 11
imp 1732 1739
imp 1737 1740
all 1741
= 840 8
+ 840 20
= 1744 11
imp 201 1745
imp 1743 1746
all 1747
all 1748
spec 208 854 297
spec 1749 1 1750
spec 1742 867 1751
spec 1736 1606 1752
= 801 0
+ 54 807
+ 54 800
= 1756 0
+ 863 874
+ 55 1758
+ 1114 1759
+ 1113 1758
= 1761 866
+ 864 886
+ 1123 1763
= 1764 890
+ 55 1763
+ 1128 1766
= 1767 895
imp 1765 1768
imp 881 1769
+ 885 903
+ 1134 1771
= 1772 8
+ 55 1771
+ 1139 1774
= 1775 910
imp 1773 1776
imp 881 1777
all 1778
+ 902 920
+ 1148 1780
= 1781 8
+ 55 1780
+ 1153 1783
= 1784 231
imp 1782 1785
imp 915 1786
all 1787
all 1788
+ 1164 938
= 1790 231
imp 1163 1791
imp 915 1792
all 1793
all 1794
all 1795
spec 954 1113 967
spec 1796 1758 1797
spec 1789 54 1798
spec 1779 866 1799
spec 1770 0 1800
mp 881 1801 973
+ 55 886
+ 1192 1803
= 1804 984
imp 980 1805
imp 881 1806
+ 55 903
+ 1200 1808
= 1809 910
imp 989 1810
imp 881 1811
all 1812
+ 55 920
+ 1209 1814
= 1815 231
imp 999 1816
imp 915 1817
all 1818
all 1819
spec 1224 874 1225
spec 1820 54 1821
spec 1813 865 1822
spec 1807 8 1823
mp 881 1824 973
mp 976 1825 1080
mp 1762 1802 1826
= 807 1759
= 800 0
= 1756 1265
imp 1829 1830
imp 1264 1831
= 819 0
+ 54 819
= 1834 11
imp 1833 1835
imp 1269 1836
all 1837
spec 1279 807 1280
spec 1838 1114 1839
spec 1832 1759 1840
mp 1262 1841 1316
+ 51 1758
+ 1372 1843
+ 1371 1758
= 1845 1758
+ 1376 1763
= 1847 1763
+ 51 1763
+ 1380 1849
= 1850 1766
imp 1848 1851
imp 978 1852
+ 1385 1771
= 1854 8
+ 51 1771
+ 1389 1856
= 1857 910
imp 1855 1858
imp 978 1859
all 1860
+ 1395 1780
= 1862 8
+ 51 1780
+ 1399 1864
= 1865 231
imp 1863 1866
imp 997 1867
all 1868
all 1869
+ 932 1
+ 916 1871
+ 1872 101
= 1873 8
+ 55 1872
+ 1875 1011
= 1876 231
imp 1874 1877
imp 997 1878
all 1879
all 1880
all 1881
spec 1027 1371 1040
spec 1882 1758 1883
spec 1870 54 1884
spec 1861 1758 1885
spec 1853 0 1886
mp 978 1887 1046
+ 1115 874
= 1889 874
+ 1124 886
= 1891 886
+ 1429 1803
= 1893 1803
imp 1892 1894
imp 881 1895
+ 1135 903
= 1897 8
+ 1436 1808
= 1899 910
imp 1898 1900
imp 881 1901
all 1902
+ 1149 920
= 1904 8
+ 1444 1814
= 1906 231
imp 1905 1907
imp 915 1908
all 1909
all 1910
+ 1871 101
= 1912 8
+ 51 1871
+ 1914 938
= 1915 231
imp 1913 1916
imp 915 1917
all 1918
all 1919
all 1920
spec 954 1115 967
spec 1921 874 1922
spec 1911 54 1923
spec 1903 874 1924
spec 1896 8 1925
mp 881 1926 973
+ 1231 1049
= 1928 1049
imp 1122 1929
imp 881 1930
= 1928 910
imp 1471 1932
imp 881 1933
all 1934
= 1928 231
imp 1471 1936
imp 915 1937
all 1938
all 1939
+ 1231 938
= 1941 231
imp 1482 1942
imp 915 1943
all 1944
all 1945
all 1946
spec 954 1 967
spec 1947 1 1948
spec 1940 54 1949
spec 1935 1 1950
spec 1931 20 1951
mp 881 1952 973
mp 1122 1953 1186
mp 1890 1927 1954
mp 1846 1888 1955
= 21 1843
= 8 1566
= 202 0
+ 1566 0
= 800 1960
imp 1959 1961
imp 1958 1962
= 224 0
= 819 11
imp 1964 1965
imp 40 1966
all 1967
spec 208 0 297
spec 207 21 1969
spec 1968 1372 1970
spec 1963 1843 1971
mp 1499 1972 1598
+ 1370 1117
+ 875 1116
= 1975 1758
+ 887 1125
= 1977 1763
+ 1379 1129
= 1979 1849
imp 1978 1980
imp 1122 1981
+ 904 1136
= 1983 8
+ 1388 1140
= 1985 1142
imp 1984 1986
imp 1122 1987
all 1988
+ 921 1150
= 1990 8
+ 1398 1154
= 1992 231
imp 1991 1993
imp 1147 1994
all 1995
all 1996
+ 1411 1011
= 1998 231
imp 1410 1999
imp 1147 2000
all 2001
all 2002
all 2003
spec 1179 875 1180
spec 2004 1116 2005
spec 1997 1 2006
spec 1989 1758 2007
spec 1982 0 2008
mp 1122 2009 1186
+ 982 1193
= 2011 1803
imp 1428 2012
imp 881 2013
+ 991 1201
= 2015 910
imp 1435 2016
imp 881 2017
all 2018
+ 1001 1210
= 2020 231
imp 1443 2021
imp 915 2022
all 2023
all 2024
+ 1453 938
= 2026 231
imp 1452 2027
imp 915 2028
all 2029
all 2030
all 2031
spec 954 874 967
spec 2032 1115 2033
spec 2025 54 2034
spec 2019 874 2035
spec 2014 8 2036
mp 881 2037 973
mp 1426 2038 1496
mp 1976 2010 2039
= 202 1503
imp 201 2041
imp 1502 2042
= 224 11
imp 1270 2044
imp 1507 2045
all 2046
spec 1517 8 1518
spec 2047 1370 2048
spec 2043 1117 2049
mp 1500 2050 1564
mp 1261 2051 1364
subst 1959 1974 1843 2040 2052
mp 1957 1973 2053
subst 1829 1844 1759 1956 2054
mp 1828 1842 2055
subst 1757 1760 867 1827 2056
spec 211 807 297
subst 1754 1755 867 2057 2058
mp 1729 1753 2059
= 1 1371
= 1 1286
imp 1732 2062
spec 217 1 1289
spec 2063 1371 2064
= 1 1115
= 1 214
imp 1732 2067
spec 1298 1 1299
spec 2068 1115 2069
= 1 1
= 1 1295
imp 1732 2072
spec 1308 1 1309
spec 2073 1 2074
refl 1
law 2076
mp 2071 2075 2077
mp 2066 2070 2078
mp 2061 2065 2079
mp 1728 2060 2080
subst 862 1607 867 1727 2081
subst 862 867 853 1605 2082
mp 859 860 2083
intro 2084
mp 818 857 2085
= 827 21
imp 2087 83
all 2088
imp 2089 83
imp 791 2090
imp 324 2091
+ 690 0
= 2093 101
imp 2094 83
all 2095
imp 2096 83
+ 1099 0
= 2098 124
imp 2099 83
all 2100
imp 2101 83
imp 97 2102
imp 2097 2103
all 2104
= 662 101
imp 2106 83
all 2107
imp 2108 83
+ 661 20
+ 2110 0
= 2111 124
imp 2112 83
all 2113
imp 2114 83
imp 97 2115
imp 2109 2116
all 2117
all 2118
spec 133 9 297
spec 2119 0 2120
spec 2105 28 2121
spec 2092 21 2122
mp 171 2123 297
mp 786 2124 297
mp 814 2086 2125
mp 806 808 2126
intro 2127
mp 787 799 2128
intro 2129
gen 2130
gen 2131
gen 2132
mp 257 781 2133
intro 2134
s 21
+ 2136 0
= 2137 20
imp 2138 83
all 2139
imp 2140 83
imp 2141 83
= 249 8
imp 2143 83
all 2144
imp 2145 83
imp 2146 83
= 11 202
imp 2148 83
all 2149
imp 2150 83
imp 2147 2151
spec 198 11 297
spec 2152 8 2153
= 136 20
imp 2155 83
all 2156
imp 2157 83
spec 148 8 297
= 136 2136
imp 2160 83
all 2161
imp 2162 83
= 320 248
imp 2164 83
all 2165
imp 2166 83
imp 2146 328
imp 2167 2168
= 2093 20
imp 2170 83
all 2171
imp 2172 83
= 2093 8
imp 2174 83
all 2175
imp 2176 83
imp 97 2177
imp 2173 2178
all 2179
spec 114 9 297
spec 2180 12 2181
spec 2169 8 2182
spec 2161 0 297
+ 135 8
= 2185 0
+ 863 54
+ 55 2187
= 0 2136
= 2136 0
+ 54 11
+ 54 21
= 2192 0
+ 873 54
+ 51 2194
+ 863 1
+ 55 2196
+ 2195 2197
+ 2194 2196
= 2199 2187
+ 51 870
+ 55 874
+ 2201 2202
+ 55 865
= 2203 2204
imp 976 2205
imp 881 2206
= 979 8
= 1804 910
imp 2208 2209
imp 881 2210
all 2211
= 1809 231
imp 989 2213
imp 915 2214
all 2215
all 2216
+ 917 101
= 2218 8
+ 1209 938
= 2220 231
imp 2219 2221
imp 915 2222
all 2223
all 2224
all 2225
spec 954 2194 967
spec 2226 2196 2227
spec 2217 54 2228
spec 2212 2187 2229
spec 2207 0 2230
mp 881 2231 973
spec 1054 8 1077
mp 881 2233 973
mp 978 2234 1046
mp 2200 2232 2235
= 11 2197
= 54 2195
= 21 0
+ 1113 0
= 2192 2240
imp 2239 2241
imp 1284 2242
+ 54 202
= 2244 11
imp 1959 2245
imp 1269 2246
all 2247
spec 1279 11 1280
spec 2248 2195 2249
spec 2243 2197 2250
= 54 2194
spec 1288 2194 1290
spec 1294 54 1300
mp 1302 2254 1313
mp 2252 2253 2255
mp 2238 2251 2256
+ 51 2196
+ 873 1
+ 55 2259
+ 2258 2260
+ 2196 2259
= 2262 2196
+ 51 874
+ 55 1115
+ 2264 2265
= 2266 2202
imp 1426 2267
imp 881 2268
= 1427 8
= 2011 910
imp 2270 2271
imp 881 2272
all 2273
= 2015 231
imp 1435 2275
imp 915 2276
all 2277
all 2278
+ 920 101
= 2280 8
+ 1001 938
= 2282 231
imp 2281 2283
imp 915 2284
all 2285
all 2286
all 2287
spec 954 2196 967
spec 2288 2259 2289
spec 2279 54 2290
spec 2274 2196 2291
spec 2269 0 2292
mp 881 2293 973
spec 1470 8 1493
mp 978 2295 1046
mp 1122 2296 1186
mp 2263 2294 2297
= 0 2260
= 8 2258
= 20 875
+ 875 0
= 21 2302
imp 93 2303
imp 2301 2304
all 1511
spec 208 8 297
spec 2306 0 2307
spec 206 2258 2308
spec 2305 2260 2309
= 0 875
= 875 0
+ 1 2196
= 1530 5
= 874 0
= 874 2
refl 2196
law 2317
subst 2316 863 8 1347 2318
subst 2315 1327 8 1329 2319
refl 2313
law 2321
subst 2314 2196 8 2320 2322
+ 0 874
= 875 2324
refl 2258
law 2326
subst 2325 51 1 1358 2327
subst 2312 2313 1321 2323 2328
subst 2312 1321 8 1322 2329
subst 2311 2258 8 2330 2327
mp 2300 2310 2331
= 0 1116
= 1116 0
+ 0 2259
= 1330 11
= 1115 0
= 1115 2
refl 2259
law 2339
subst 2338 873 1 1548 2340
subst 2337 1121 1 1335 2341
refl 2335
law 2343
subst 2336 2259 1 2342 2344
+ 0 1115
= 1116 2346
refl 2260
law 2348
subst 2347 55 0 1592 2349
subst 2334 2335 2 2345 2350
subst 2334 2 0 1570 2351
subst 2333 2260 0 2352 2349
mp 2299 2332 2353
subst 2239 2261 2197 2298 2354
mp 2237 2257 2355
subst 2193 2198 2188 2236 2356
spec 211 11 297
subst 2190 2191 2188 2357 2358
refl 12
law 2360
subst 2189 12 2188 2359 2361
+ 51 2187
+ 2363 2260
+ 2187 2259
= 2365 2187
+ 51 865
+ 2367 2265
= 2368 2204
imp 1659 2369
imp 881 2370
= 1660 8
+ 51 889
+ 2373 1193
= 2374 910
imp 2372 2375
imp 881 2376
all 2377
+ 51 1617
+ 2379 1201
= 2380 231
imp 1667 2381
imp 915 2382
all 2383
all 2384
+ 1628 101
= 2386 8
+ 51 1628
+ 2388 938
= 2389 231
imp 2387 2390
imp 915 2391
all 2392
all 2393
all 2394
spec 954 2187 967
spec 2395 2259 2396
spec 2385 54 2397
spec 2378 2187 2398
spec 2371 0 2399
mp 881 2400 973
spec 1702 8 1722
mp 978 2402 1046
mp 978 2403 1046
mp 2366 2401 2404
= 9 2363
+ 873 865
= 135 2407
+ 2407 0
= 2185 2409
imp 93 2410
imp 2408 2411
+ 319 20
= 2413 11
imp 201 2414
imp 1092 2415
all 2416
spec 1104 0 1105
spec 2417 2363 2418
spec 2412 2260 2419
+ 2195 2258
+ 2201 2264
= 2422 2367
imp 976 2423
imp 1122 2424
+ 1192 982
= 2426 1142
imp 2208 2427
imp 1122 2428
all 2429
+ 1200 991
= 2431 231
imp 989 2432
imp 1147 2433
all 2434
all 2435
+ 1209 1011
= 2437 231
imp 2219 2438
imp 1147 2439
all 2440
all 2441
all 2442
spec 1179 2194 1180
spec 2443 2196 2444
spec 2436 1 2445
spec 2430 2187 2446
spec 2425 0 2447
mp 1122 2448 1186
mp 2200 2449 2235
= 1111 2240
imp 201 2451
imp 1284 2452
spec 1274 2195 1281
spec 2453 2258 2454
mp 2238 2455 2256
mp 2300 2456 2331
subst 1112 2421 2363 2450 2457
subst 1109 1110 2363 2458 1367
mp 2406 2420 2459
mp 2299 2460 2353
subst 2186 2364 2188 2405 2461
subst 2186 2188 12 2362 2462
mp 13 2184 2463
intro 2464
mp 2163 2183 2465
mp 2141 2466 297
mp 2158 2159 2467
intro 2468
mp 2142 2154 2469
gen 2470
gen 2471
mp 247 2135 2472
intro 2473
* 364 8
+ 2475 221
* 220 8
+ 2477 116
+ 2476 2478
= 2479 0
* 222 0
+ 2481 224
+ 364 220
* 2483 8
+ 2484 838
= 2485 0
+ 70 224
* 101 8
+ 2488 838
+ 2488 0
= 2489 2490
refl 2487
law 2492
subst 2491 224 8 297 2493
+ 64 838
= 2485 2495
refl 2482
law 2497
subst 2496 222 20 297 2498
subst 2486 2487 231 2494 2499
* 0 221
* 0 220
+ 101 116
+ 2502 2503
+ 2501 2504
= 0 2485
+ 2501 2502
+ 2507 2503
* 8 220
* 8 364
+ 2509 2510
+ 2511 0
+ 2510 0
+ 2509 2513
= 2512 2514
* 20 364
+ 2516 8
+ 2517 0
+ 2516 11
= 2518 2519
all 2520
spec 26 2501 297
spec 2521 2502 2522
spec 2515 2503 2523
+ 2507 224
+ 2511 838
= 2526 2512
+ 0 221
= 299 2528
spec 18 116 297
spec 2529 101 2530
refl 2525
law 2532
subst 2527 224 2503 2531 2533
+ 0 838
= 2485 2535
= 2484 0
+ 221 220
* 2538 0
+ 220 364
* 2540 8
= 2541 0
+ 228 226
+ 2477 2475
= 2544 0
+ 2501 226
+ 2509 2475
+ 2509 0
= 2547 2548
* 364 0
* 0 364
= 2550 2551
spec 66 220 297
spec 2552 0 2553
refl 2546
law 2555
subst 2549 226 2502 2554 2556
+ 0 2475
= 2544 2558
= 226 2502
spec 66 221 297
spec 2560 0 2561
refl 2543
law 2563
subst 2559 228 2501 2562 2564
subst 2545 2546 2507 2557 2565
* 2540 0
+ 226 2550
= 2567 2568
* 408 0
+ 2550 59
= 2570 2571
all 2572
spec 80 221 297
spec 2573 220 2574
spec 2569 0 2575
subst 2542 2543 2507 2566 2576
= 2484 64
+ 0 364
= 365 2579
spec 18 220 297
spec 2580 221 2581
refl 2481
law 2583
subst 2578 222 2538 2582 2584
subst 2537 2539 2507 2577 2585
subst 2536 2481 2507 2586 2498
subst 2486 2525 2508 2534 2587
subst 2486 2508 2505 2524 2588
subst 2506 2482 2505 2589 2498
+ 2502 116
+ 2501 101
+ 2591 2592
+ 2510 221
+ 2509 116
+ 2594 2595
= 2596 0
+ 2501 2503
+ 2502 2598
+ 2510 2548
= 2600 2514
* 20 402
+ 2602 11
+ 2602 0
+ 8 2604
= 2603 2605
all 2606
spec 37 2502 297
spec 2607 2501 2608
spec 2601 2503 2609
+ 116 2592
+ 2502 2611
+ 221 2595
+ 2510 2613
= 2614 2513
= 2613 0
+ 2501 224
+ 2509 838
= 2618 2548
refl 2617
law 2620
subst 2619 224 2503 2531 2621
+ 221 2548
+ 2509 299
= 2623 2624
+ 220 11
+ 8 312
= 2626 2627
all 2628
spec 37 116 297
spec 2629 2501 2630
spec 2625 101 2631
subst 2616 2617 2598 2622 2632
refl 2612
law 2634
subst 2615 2611 2598 2633 2635
+ 2594 0
+ 2510 299
= 2637 2638
+ 2602 8
+ 2640 0
= 2641 2603
all 2642
spec 26 2502 297
spec 2643 116 2644
spec 2639 2592 2645
subst 2597 2612 2599 2636 2646
subst 2597 2599 2505 2610 2647
+ 2591 229
+ 2594 2478
= 2650 2637
+ 0 116
= 2478 2652
refl 229
law 2654
subst 2653 228 2501 2562 2655
refl 2649
law 2657
subst 2651 229 2592 2656 2658
+ 0 2478
= 2479 2660
= 2476 2528
refl 227
law 2663
subst 2662 226 2502 2554 2664
refl 230
law 2666
subst 2661 227 2591 2665 2667
subst 2480 2649 2593 2659 2668
subst 2480 2593 2505 2648 2669
subst 2480 2505 2482 2590 2670
subst 2480 2482 231 2500 2671
intro 2672
intro 2673
gen 2674
gen 2675
gen 2676
gen 2677
gen 2678
gen 2679
gen 2680
mp 241 2474 2681
intro 2682
+ 882 8
= 0 2684
= 2684 0
spec 6 0 297
= 2684 16
refl 214
law 2689
subst 2688 213 1 1337 2690
subst 2686 5 0 2687 2691
subst 2685 214 0 2692 2690
subst 201 0 214 2693 297
intro 2694
gen 2695
gen 2696
gen 2697
mp 219 2683 2698
intro 2699
= 9 0
+ 0 54
spec 18 0 297
spec 17 54 2703
+ 8 54
= 0 2705
= 2705 0
s 2
s 1327
= 2709 152
refl 2708
law 2711
subst 2710 2 0 1570 2712
addS 0 1
law 2714
subst 2707 2708 152 2713 2715
refl 2702
law 2717
subst 2706 2702 152 2716 2718
subst 2701 2702 210 2704 2719
gen 2720
mp 212 2700 2721
intro 2722
+ 8 20
+ 20 101
= 2725 28
refl 2724
law 2727
subst 2726 20 0 297 2728
+ 0 101
= 224 2730
refl 202
law 2732
subst 2731 101 8 297 2733
subst 1964 2724 11 2729 2734
intro 2735
intro 2736
gen 2737
gen 2738
gen 2739
gen 2740
mp 209 2723 2741
intro 2742
imp 163 83
spec 194 0 297
spec 193 8 2745
mp 2744 2746 297
mp 171 297 2747
intro 2748
dne 2749
intro 2750
gen 2751
gen 2752
mp 199 2743 2753
intro 2754
= 0 8
imp 2756 83
spec 174 0 297
spec 173 8 2758
imp 110 83
= 11 101
imp 2761 83
all 2762
imp 2763 83
imp 2760 2764
spec 165 8 297
spec 2765 0 2766
mp 159 2767 297
mp 163 2759 2768
imp 201 110
spec 99 8 297
spec 2770 0 2771
refl 0
law 2773
subst 2756 0 8 297 2774
mp 93 2772 2775
mp 97 297 2776
intro 2777
mp 2757 2769 2778
intro 2779
gen 2780
gen 2781
mp 195 2755 2782
intro 2783
mp 180 297 297
intro 2785
intro 2786
mp 183 297 2787
intro 2788
dne 2789
mp 179 2790 297
intro 2791
intro 2792
gen 2793
gen 2794
gen 2795
mp 188 2784 2796
intro 2797
spec 157 0 297
mp 151 2799 297
spec 2095 0 297
+ 690 8
= 2802 0
= 0 101
= 0 122
refl 124
law 2806
subst 2805 124 20 297 2807
refl 20
law 2809
subst 2804 20 124 2808 2810
= 2802 117
subst 587 8 152 297 589
+ 54 2730
+ 101 152
+ 116 9
= 0 2816
= 2816 0
+ 101 210
+ 116 1110
= 2820 0
+ 54 102
+ 54 500
= 2823 210
= 117 2652
spec 18 101 297
spec 2825 0 2826
refl 2822
law 2828
subst 2824 102 2730 2827 2829
+ 116 210
+ 54 117
= 2831 2832
+ 221 11
+ 8 299
= 2834 2835
all 2836
spec 37 101 297
spec 2837 54 2838
spec 2833 0 2839
subst 2821 2822 2814 2830 2840
= 2816 117
refl 2815
law 2843
subst 2842 152 210 2720 2844
subst 2818 2819 2814 2841 2845
subst 2817 2815 2814 2846 2844
+ 1065 0
+ 54 116
+ 2849 8
= 2850 0
+ 2849 0
= 2852 2832
+ 1110 0
= 2854 2191
all 2855
spec 26 54 297
spec 2856 101 2857
spec 2853 0 2858
subst 2851 2822 2814 2830 2859
= 2802 16
= 690 0
+ 101 54
spec 2825 54 2826
+ 116 54
= 0 2865
= 2865 0
+ 101 1
s 2868
+ 116 1
s 2870
= 2871 152
add0 101
law 2873
refl 2869
law 2875
subst 2872 2868 101 2874 2876
addS 101 1
law 2878
subst 2867 2869 319 2877 2879
refl 2863
law 2881
subst 2866 2863 319 2880 2882
subst 2862 2863 1065 2864 2883
refl 320
law 2885
subst 2861 319 1065 2884 2886
subst 2803 2848 2814 2860 2887
subst 2803 2814 2815 2847 2888
subst 2812 152 8 2813 2889
subst 2803 124 20 2811 2890
mp 321 2801 2891
intro 2892
mp 2097 297 2893
intro 2894
gen 2895
mp 155 2800 2896
intro 2897
dne 2898
mp 324 297 2899
intro 2900
= 101 102
subst 2756 0 1 297 2774
= 0 2868
refl 1534
law 2905
subst 2904 1534 20 1536 2906
subst 2902 1 0 2903 2907
subst 1270 28 8 297 2908
mp 40 297 2909
intro 2910
dne 2911
mp 324 297 2912
intro 2913
mp 151 2901 2914
intro 2915
dne 2916
mp 324 297 2917
intro 2918
gen 2919
mp 96 297 2920
intro 2921
dne 2922
intro 2923
intro 2924
gen 2925
gen 2926
mp 175 2798 2927
intro 2928
= 11 135
imp 2930 83
all 2931
imp 2932 83
imp 196 2933
all 2934
imp 165 2935
all 2936
imp 86 83
= 11 1
imp 2939 83
all 2940
imp 2941 83
imp 2938 2942
all 2943
ind 165
mp 86 297 728
intro 2946
dne 2947
intro 2948
gen 2949
mp 2944 2945 2950
= 28 319
imp 2952 83
all 2953
imp 2954 83
= 11 690
imp 2956 83
all 2957
imp 2958 83
spec 142 0 297
spec 141 20 2960
imp 287 83
= 11 116
imp 2963 83
all 2964
imp 2965 83
imp 2962 2966
spec 2967 0 297
= 2093 9
imp 2969 83
all 2970
imp 2971 83
imp 287 2972
spec 142 20 297
spec 2973 0 2974
mp 110 2975 297
subst 2177 152 8 2813 2976
mp 324 297 2977
intro 2978
mp 2760 2968 2979
mp 2764 2961 2980
subst 2959 152 8 2813 2981
mp 2955 297 2982
intro 2983
gen 2984
mp 155 2800 2985
intro 2986
dne 2987
mp 2933 297 2988
intro 2989
= 11 319
imp 2991 83
all 2992
imp 2993 83
spec 86 9 297
subst 2994 1 0 2903 2995
mp 2933 297 2996
intro 2997
mp 151 2990 2998
intro 2999
dne 3000
intro 3001
gen 3002
intro 3003
gen 3004
mp 2937 2951 3005
mp 166 2929 3006
intro 3007
= 152 1
imp 3009 83
= 9 152
imp 3011 83
all 3012
imp 3013 83
imp 3010 3014
imp 157 3015
all 3016
imp 2071 83
= 1 152
imp 3019 83
all 3020
imp 3021 83
imp 3018 3022
ind 157
mp 2071 297 2077
intro 3025
dne 3026
intro 3027
mp 3023 3024 3028
= 152 152
spec 3012 0 297
refl 152
law 3032
mp 3030 3031 3033
intro 3034
intro 3035
intro 3036
gen 3037
mp 3017 3029 3038
mp 158 3008 3039
intro 3040
nz 0
law 3042
+ 8 152
= 3044 1327
+ 0 9
= 3046 2
= 9 1
imp 3047 3048
+ 0 135
= 3050 16
= 135 8
imp 3051 3052
all 3053
spec 49 152 297
spec 3054 1 3055
spec 3049 8 3056
+ 20 9
= 3058 0
= 0 1534
refl 1327
law 3061
subst 3060 1327 8 1329 3062
subst 2186 8 1327 3063 297
+ 54 16
= 0 2185
+ 1111 8
= 3067 0
= 2192 210
= 28 45
spec 18 8 297
spec 3070 0 3071
refl 2191
law 3073
subst 3069 11 16 3072 3074
+ 1111 0
+ 54 28
= 3076 3077
spec 2856 8 2857
spec 3078 0 3079
subst 3068 2191 3065 3075 3080
= 2185 16
spec 3070 54 3071
+ 20 54
= 0 3084
= 3084 0
s 1534
= 3087 152
refl 2709
law 3089
subst 3088 1327 8 1329 3090
addS 8 1
law 3092
subst 3086 2709 9 3091 3093
refl 2705
law 3095
subst 3085 2705 9 3094 3096
subst 1109 2705 1110 3083 3097
refl 10
law 3099
subst 3082 9 1110 3098 3100
subst 2186 2854 3065 3081 3101
subst 3066 10 3065 3102 3100
+ 8 210
+ 20 1110
= 3105 0
+ 20 210
= 3107 3077
+ 101 11
+ 8 102
= 3109 3110
all 3111
spec 37 8 297
spec 3112 54 3113
spec 3108 0 3114
subst 3106 2191 3065 3075 3115
= 3058 28
refl 3044
law 3118
subst 3117 152 210 2720 3119
subst 3059 3104 3065 3116 3120
subst 3059 3065 10 3103 3121
subst 3059 10 1327 3064 3122
mp 3045 3057 3123
mp 3009 3043 3124
mp 83 297 3125
intro 3126
gen 3127
mp 146 297 3128
intro 3129
dne 3130
intro 3131
gen 3132
mp 149 3041 3133
intro 3134
= 320 135
imp 3136 83
all 3137
imp 3138 83
spec 3137 0 297
+ 319 8
= 3141 152
= 0 124
refl 28
law 3144
subst 3143 28 8 297 3145
subst 587 8 28 3146 589
= 3141 0
+ 54 45
s 28
s 124
= 0 3151
= 3151 0
+ 45 54
+ 8 101
+ 3155 54
= 3156 0
+ 0 1111
= 3104 2191
spec 37 0 297
spec 36 54 3160
spec 3159 20 3161
+ 0 3084
+ 8 2863
= 3164 11
= 102 2730
spec 18 20 297
spec 3166 54 3167
refl 3163
law 3169
subst 3165 3084 1111 3168 3170
+ 3155 0
= 3172 3110
spec 26 0 297
spec 25 20 3174
spec 3173 54 3175
subst 3157 3163 3158 3171 3176
subst 3157 3158 3149 3162 3177
s 45
= 0 3156
+ 45 1
s 3181
+ 3155 1
s 3183
= 3184 152
add0 45
law 3186
refl 3182
law 3188
subst 3185 3181 45 3187 3189
addS 45 1
law 3191
subst 3157 3182 3179 3190 3192
refl 3154
law 3194
subst 3180 3154 3179 3193 3195
= 3151 152
spec 3166 0 3167
refl 3150
law 3199
subst 3197 28 45 3198 3200
subst 3153 3179 3154 3196 3201
subst 3153 3154 3149 3178 3202
subst 3152 3150 3149 3203 3200
+ 1065 8
= 3205 0
+ 54 124
= 3207 210
refl 3077
law 3209
subst 3208 28 45 3198 3210
= 2848 2822
spec 2856 20 2857
spec 3212 0 3213
subst 3206 3077 3149 3211 3214
= 3141 16
= 319 0
= 0 2863
= 2863 0
= 2869 152
refl 3087
law 3221
subst 3220 1534 20 1536 3222
addS 20 1
law 3224
subst 3219 3087 135 3223 3225
refl 3084
law 3227
subst 3218 3084 135 3226 3228
subst 3217 3084 1111 3168 3229
refl 136
law 3231
subst 3216 135 1111 3230 3232
subst 3148 3076 3149 3215 3233
subst 3148 3149 3150 3204 3234
subst 3142 28 8 3147 3235
mp 137 3140 3236
intro 3237
mp 3139 297 3238
intro 3239
gen 3240
mp 96 297 3241
intro 3242
dne 3243
intro 3244
gen 3245
gen 3246
mp 143 3135 3247
intro 3248
+ 221 101
+ 3250 0
= 3251 122
imp 3252 83
all 3253
imp 3254 83
+ 599 0
= 3256 3250
imp 3257 83
all 3258
imp 3259 83
+ 3250 11
= 3261 122
spec 3258 11 297
+ 599 21
= 3264 2730
+ 221 8
= 0 221
= 0 604
refl 3266
law 3269
subst 3268 3266 116 297 3270
refl 116
law 3272
subst 3267 116 3266 3271 3273
+ 604 0
= 3264 3275
= 0 500
refl 102
law 3278
subst 3277 102 20 297 3279
subst 2804 20 102 3280 2810
= 3264 0
+ 101 221
+ 8 3283
+ 0 3284
+ 3266 102
+ 604 500
= 0 3287
= 3287 0
+ 8 221
+ 3290 2730
+ 20 220
+ 8 116
+ 3292 3293
= 3294 0
+ 0 3283
+ 8 3296
spec 3112 0 3113
spec 35 3283 3298
+ 221 2730
+ 8 3300
+ 220 3293
+ 20 3302
= 3303 28
= 3302 0
+ 0 3250
+ 8 599
= 3307 11
+ 0 220
= 312 3309
spec 18 221 297
spec 3310 101 3311
refl 3306
law 3313
subst 3308 3250 3283 3312 3314
+ 364 11
+ 8 365
= 3316 3317
all 3318
spec 37 221 297
spec 3319 0 3320
spec 2628 101 3321
subst 3305 3306 3296 3315 3322
refl 3301
law 3324
subst 3304 3300 3296 3323 3325
+ 3292 0
+ 20 312
= 3327 3328
= 782 3109
all 3330
spec 26 8 297
spec 3331 221 3332
spec 3329 2730 3333
subst 3295 3301 3297 3326 3334
subst 3295 3297 3285 3299 3335
+ 3290 102
+ 3292 500
= 3338 3327
refl 3337
law 3340
subst 3339 102 2730 2827 3341
+ 0 500
= 3287 3343
spec 3310 8 3311
refl 3286
law 3346
subst 3344 3266 3290 3345 3347
subst 3289 3337 3291 3342 3348
subst 3289 3291 3285 3336 3349
subst 3288 3286 3285 3350 3347
+ 3283 16
+ 116 220
+ 3353 2724
= 3354 0
+ 0 3290
+ 101 3356
+ 8 3292
+ 116 3358
= 3359 0
+ 101 3290
+ 0 3361
+ 116 3292
+ 8 3363
= 3364 11
+ 116 28
+ 20 117
= 3366 3367
spec 2837 8 2838
spec 3368 221 3369
refl 3362
law 3371
subst 3365 3361 3284 3370 3372
+ 116 11
+ 8 117
= 3374 3375
spec 2837 0 2838
spec 3376 3290 3377
subst 3360 3362 3285 3373 3378
+ 221 16
+ 101 3380
+ 220 2724
+ 116 3382
= 3383 117
= 3382 0
+ 0 3266
+ 8 604
= 3387 11
refl 3386
law 3389
subst 3388 3266 3290 3345 3390
spec 2628 8 3321
subst 3385 3386 3356 3391 3392
refl 3381
law 3394
subst 3384 3380 3356 3393 3395
+ 3353 0
+ 116 312
= 3397 3398
+ 3266 0
= 3400 2834
all 3401
spec 26 101 297
spec 3402 221 3403
spec 3399 16 3404
subst 3355 3381 3357 3396 3405
subst 3355 3357 3285 3379 3406
+ 3283 11
+ 3353 21
= 3409 3397
refl 3408
law 3411
subst 3410 11 16 3072 3412
= 3264 807
refl 3261
law 3415
subst 3414 3250 3283 3312 3416
subst 3282 3408 3352 3413 3417
subst 3282 3352 3285 3407 3418
subst 3282 3285 3286 3351 3419
subst 3276 102 20 3281 3420
subst 3265 3266 116 3274 3421
mp 3262 3263 3422
intro 3423
mp 3260 297 3424
intro 3425
gen 3426
mp 105 297 3427
intro 3428
dne 3429
mp 3255 297 3430
intro 3431
gen 3432
mp 120 297 3433
intro 3434
dne 3435
intro 3436
intro 3437
gen 3438
gen 3439
gen 3440
gen 3441
mp 134 3249 3442
intro 3443
= 117 20
imp 3445 83
all 3446
imp 3447 83
= 299 101
imp 3449 83
all 3450
imp 3451 83
= 3374 20
spec 3450 11 297
+ 221 21
= 3455 0
= 3455 16
= 0 116
= 0 352
refl 500
law 3460
subst 3459 500 101 297 3461
refl 101
law 3463
subst 3458 101 500 3462 3464
+ 0 3293
+ 500 0
+ 352 8
= 0 3468
= 3468 0
+ 3293 0
+ 20 221
+ 3472 8
= 3473 0
+ 8 2652
spec 35 116 3298
+ 20 3266
= 3477 28
spec 2529 0 2530
refl 3375
law 3480
subst 3478 117 2652 3479 3481
+ 3472 0
+ 20 299
= 3483 3484
spec 3331 116 3332
spec 3485 0 3486
subst 3474 3375 3475 3482 3487
subst 3474 3475 3466 3476 3488
= 3468 16
spec 2529 8 2530
refl 3467
law 3492
subst 3490 500 3293 3491 3493
subst 3470 3471 3466 3489 3494
subst 3469 3467 3466 3495 3493
+ 116 16
+ 221 2724
= 3498 0
+ 8 352
= 3500 11
refl 3343
law 3502
subst 3501 500 3293 3491 3503
spec 2629 0 2630
spec 2836 8 3505
subst 3499 3343 3466 3504 3506
= 3455 299
refl 3374
law 3509
subst 3508 11 16 3072 3510
subst 3456 3497 3466 3507 3511
subst 3456 3466 3467 3496 3512
subst 3457 500 101 3465 3513
subst 3456 102 20 3281 3514
mp 3453 3454 3515
intro 3516
mp 3452 297 3517
intro 3518
gen 3519
mp 105 297 3520
intro 3521
dne 3522
mp 3448 297 3523
intro 3524
gen 3525
mp 105 297 3526
intro 3527
dne 3528
intro 3529
intro 3530
gen 3531
gen 3532
gen 3533
mp 115 3444 3534
intro 3535
= 1327 0
spec 95 1 297
= 1534 0
subst 3539 8 0 297 1329
mp 3537 3538 3540
intro 3541
intro 3542
gen 3543
gen 3544
mp 100 3536 3545
intro 3546
= 2702 152
spec 89 54 297
= 0 9
subst 3550 152 210 2720 3033
subst 2707 210 152 3551 2704
mp 3548 3549 3552
intro 3553
gen 3554
mp 92 3547 3555
intro 3556
spec 84 0 297
mp 6 3558 2687
intro 3559
gen 3560
mp 87 3557 3561
intro 3562
* 202 8
= 3564 0
* 0 21
* 8 202
= 3567 0
* 0 20
+ 3569 64
* 8 101
* 8 20
+ 3571 3572
= 3573 0
+ 70 64
+ 2488 3572
= 3576 2490
spec 66 0 297
spec 65 8 3578
refl 3575
law 3580
subst 3577 64 59 3579 3581
+ 0 3572
= 3573 3583
spec 65 20 3578
refl 3570
law 3586
subst 3584 3569 70 3585 3587
subst 3574 3575 77 3582 3588
* 8 102
+ 3571 59
= 3590 3591
spec 74 0 297
spec 73 20 3593
spec 3592 8 3594
subst 3568 3570 77 3589 3595
* 202 0
* 0 202
= 3597 3598
spec 66 21 297
spec 3599 0 3600
subst 3565 3566 77 3596 3601
gen 3602
gen 3603
gen 3604
mp 81 3563 3605
intro 3606
* 20 3044
* 20 152
+ 69 3609
= 3608 3610
imp 72 3611
all 3612
* 8 2
* 8 1
+ 59 3615
= 3614 3616
ind 72
* 20 1327
= 3619 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3623 3624
* 20 1
= 0 3626
mul0 8
law 3628
refl 3615
law 3630
subst 3627 3615 1 3629 3631
refl 3622
law 3633
subst 3625 1 3615 3632 3634
= 0 3623
add0 59
law 3637
subst 3636 3622 59 3638 3634
subst 3621 3622 3616 3635 3639
= 3619 70
refl 3614
law 3642
subst 3641 2 0 1570 3643
subst 3620 59 3616 3640 3644
mp 3617 3618 3645
* 101 3058
= 3647 0
* 20 12
* 101 2136
= 3650 0
+ 68 20
* 101 21
+ 3653 101
= 3654 0
+ 71 20
* 101 20
+ 3657 2488
+ 3658 101
= 3659 0
+ 70 20
+ 69 3661
+ 2488 101
+ 3657 3663
+ 3657 0
= 3664 3665
* 101 9
= 0 3667
mulS 20 0
law 3669
refl 3609
law 3671
subst 3668 3609 3661 3670 3672
refl 3662
law 3674
subst 3666 3661 3609 3673 3675
+ 3658 0
+ 3657 2490
= 3677 3678
* 116 101
+ 3680 8
+ 3681 0
+ 3680 11
= 3682 3683
all 3684
spec 26 69 297
spec 3685 70 3686
spec 3679 20 3687
subst 3660 3662 3610 3676 3688
= 3654 2730
refl 3652
law 3691
subst 3690 68 71 297 3692
subst 3655 3656 3610 3689 3693
mulS 20 11
law 3695
subst 3651 3652 3610 3694 3696
* 101 0
= 3647 3698
addS 8 0
law 3700
refl 3608
law 3702
subst 3699 3044 12 3701 3703
subst 3648 3649 3610 3697 3704
intro 3705
gen 3706
mp 3613 3646 3707
gen 3708
gen 3709
mp 75 3607 3710
intro 3711
* 8 152
* 152 8
= 3713 3714
imp 65 3715
all 3716
* 0 1
= 3718 51
ind 65
= 3615 0
= 0 873
refl 51
law 3723
subst 3722 51 1 1358 3724
mul0 0
law 3726
subst 3721 1 51 3725 3727
mp 3719 3720 3728
* 20 9
= 3730 0
+ 59 8
+ 69 20
= 3733 0
+ 64 8
* 9 20
= 0 3736
spec 62 0 297
spec 61 8 3738
refl 3714
law 3740
subst 3737 3714 3735 3739 3741
= 3733 45
refl 3732
law 3744
subst 3743 59 64 297 3745
subst 3734 3735 3714 3742 3746
mulS 8 0
law 3748
subst 3731 3732 3714 3747 3749
intro 3750
gen 3751
mp 3717 3729 3752
gen 3753
mp 67 3712 3754
intro 3755
* 9 152
+ 3713 152
= 3757 3758
imp 61 3759
all 3760
* 152 1
+ 3718 1
= 3762 3763
ind 61
* 9 1
= 3766 0
+ 3615 1
= 0 3768
add0 3718
law 3770
refl 3763
law 3772
subst 3769 3763 3718 3771 3773
= 0 3615
refl 3718
law 3776
subst 3775 3718 1 3727 3777
subst 1732 3718 3763 3774 3778
mul0 152
law 3780
subst 3767 1 3763 3779 3781
mp 3764 3765 3782
* 135 9
= 3784 0
+ 58 9
* 135 8
+ 3787 135
= 3788 0
+ 60 9
+ 69 8
+ 3791 135
= 3792 0
+ 60 8
s 3794
+ 3791 20
s 3796
= 3797 0
+ 3732 0
s 3799
+ 3733 8
s 3801
= 3802 0
+ 3732 152
+ 3733 9
= 3805 3046
= 0 3730
refl 3713
law 3808
subst 3807 3713 3732 3749 3809
refl 3804
law 3811
subst 3806 3732 3713 3810 3812
= 0 3805
addS 3732 0
law 3815
subst 3814 3804 3800 3816 3812
subst 3803 3804 3758 3813 3817
= 3797 152
+ 3791 0
+ 3624 8
= 3820 3821
+ 3657 8
+ 3823 0
+ 3665 8
= 3824 3825
all 3826
spec 32 59 297
spec 3827 0 3828
spec 3822 8 3829
refl 3795
law 3831
subst 3819 3794 3799 3830 3832
subst 3798 3800 3758 3818 3833
addS 60 8
law 3835
subst 3793 3795 3758 3834 3836
= 3788 3050
refl 3786
law 3839
subst 3838 58 60 297 3840
subst 3789 3790 3758 3837 3841
mulS 9 0
law 3843
subst 3785 3786 3758 3842 3844
intro 3845
gen 3846
mp 3761 3783 3847
gen 3848
mp 63 3756 3849
intro 3850
* 54 152
= 3852 152
imp 56 3853
all 3854
* 54 1
= 3856 1
ind 56
mul0 54
law 3859
mp 3857 3858 3860
* 54 9
= 3862 0
= 2187 0
s 1049
s 2196
= 3866 0
s 55
s 863
= 3869 152
refl 3868
law 3871
subst 3870 55 0 297 3872
= 3866 152
add0 55
law 3875
refl 3865
law 3877
subst 3874 1049 55 3876 3878
subst 3867 3868 152 3873 3879
addS 55 1
law 3881
subst 3864 3865 152 3880 3882
mulS 54 0
law 3884
subst 3863 1051 152 3883 3885
intro 3886
gen 3887
mp 3855 3861 3888
mp 57 3851 3889
intro 3890
* 1 152
= 3892 1
imp 52 3893
all 3894
* 1 1
= 3896 1
ind 52
mul0 1
law 3899
mp 3897 3898 3900
* 1 9
= 3902 0
= 2259 0
add0 51
law 3905
subst 3904 51 1 297 3906
mulS 1 0
law 3908
subst 3903 1231 1 3907 3909
intro 3910
gen 3911
mp 3895 3901 3912
mp 53 3891 3913
intro 3914
= 102 28
= 101 20
imp 3916 3917
= 117 11
imp 3919 1507
all 3920
spec 43 20 297
spec 3921 8 3922
spec 3918 0 3923
= 3155 0
spec 17 8 2703
subst 3925 16 11 3926 297
subst 1087 45 11 3927 3198
mp 39 3924 3928
intro 3929
gen 3930
gen 3931
gen 3932
mp 50 3915 3933
intro 3934
+ 20 152
= 3936 3044
imp 3937 40
imp 41 3938
all 3939
= 1327 2
imp 3941 93
ind 41
subst 3539 2 0 1570 297
subst 201 1327 0 3944 3063
intro 3945
mp 3942 3943 3946
= 3150 12
inj 28 11
law 3949
+ 101 9
= 3951 0
subst 3952 3044 12 3701 297
= 0 3951
addS 20 0
law 3955
refl 3936
law 3957
subst 3954 3936 3150 3956 3958
subst 3153 3936 12 3953 3959
mp 3948 3950 3960
mp 39 297 3961
intro 3962
intro 3963
gen 3964
mp 3940 3947 3965
gen 3966
gen 3967
mp 44 3935 3968
intro 3969
+ 101 21
= 3971 0
+ 202 8
= 3973 0
+ 2724 0
+ 2725 0
+ 20 102
= 3976 3977
spec 3331 20 3332
spec 3978 0 3979
= 3973 16
spec 3166 8 3167
refl 22
law 3983
subst 3981 21 2724 3982 3984
subst 3974 3975 34 3980 3985
= 0 3973
+ 202 0
+ 101 28
= 3988 3989
= 3467 3374
all 3991
spec 26 20 297
spec 3992 8 3993
spec 3990 0 3994
subst 3987 22 23 3995 3984
subst 3972 22 34 3986 3996
gen 3997
gen 3998
gen 3999
mp 38 3970 4000
intro 4001
+ 20 16
+ 124 20
= 0 4004
spec 3992 0 3993
spec 3330 8 4006
refl 29
law 4008
subst 4005 29 4003 4007 4009
= 3971 102
refl 23
law 4012
subst 4011 11 16 3072 4013
subst 3972 4003 29 4010 4014
subst 3974 23 29 4015 3995
gen 4016
gen 4017
gen 4018
mp 33 4002 4019
intro 4020
+ 21 152
+ 20 3044
= 4022 4023
imp 24 4024
all 4025
+ 11 1
+ 8 2
= 4027 4028
ind 24
+ 21 1
= 4031 0
= 21 28
= 0 1327
refl 2
law 4035
subst 4034 2 0 1570 4036
refl 11
law 4038
subst 4033 0 2 4037 4039
add0 11
law 4041
subst 4032 11 4028 4040 4042
mp 4029 4030 4043
+ 202 9
= 4045 0
s 22
s 3973
= 4048 0
s 23
s 3971
= 4051 0
+ 20 12
+ 101 2136
= 4054 102
= 0 3058
subst 4056 3044 12 3701 3119
refl 4053
law 4058
subst 4055 12 3044 4057 4059
= 0 4054
addS 20 11
law 4062
subst 4061 4053 4050 4063 4059
subst 4052 4053 4023 4060 4064
= 4048 152
refl 4047
law 4067
subst 4066 22 23 297 4068
subst 4049 4050 4023 4065 4069
addS 21 0
law 4071
subst 4046 4047 4023 4070 4072
intro 4073
gen 4074
mp 4026 4044 4075
gen 4076
gen 4077
mp 27 4021 4078
intro 4079
+ 152 8
= 3044 4081
imp 17 4082
all 4083
= 2 5
ind 17
= 0 1321
refl 5
law 4088
subst 4087 5 0 2687 4089
subst 3537 0 5 4090 1570
mp 4085 4086 4091
s 16
+ 9 20
= 0 4094
spec 14 0 297
spec 13 8 4096
refl 4081
law 4098
subst 4095 4081 4093 4097 4099
= 2136 152
subst 4101 11 16 297 2361
subst 2190 4093 4081 4100 4102
subst 3059 12 4081 4103 3701
intro 4104
gen 4105
mp 4084 4092 4106
gen 4107
mp 19 4080 4108
intro 4109
+ 9 152
s 3044
= 4111 4112
imp 13 4113
all 4114
+ 152 1
= 4116 2708
ind 13
+ 9 1
= 4119 0
subst 3011 0 2 4037 3033
add0 152
law 4122
subst 4120 152 2708 4121 4123
mp 4117 4118 4124
+ 135 9
= 4126 0
s 10
s 2185
= 4129 0
s 12
s 2136
= 4132 152
refl 4131
law 4134
subst 4133 12 3044 4057 4135
= 4129 152
refl 4128
law 4138
subst 4137 10 12 297 4139
subst 4130 4131 4112 4136 4140
addS 9 0
law 4142
subst 4127 4128 4112 4141 4143
intro 4144
gen 4145
mp 4115 4125 4146
gen 4147
mp 15 4110 4148
intro 4149
+ 1 152
= 4151 152
imp 6 4152
all 4153
ind 6
mp 1122 4155 1335
+ 1 9
= 4157 0
s 5
s 1321
= 4160 152
refl 4159
law 4162
subst 4161 5 0 297 4163
addS 1 0
law 4165
subst 4158 4159 152 4164 4166
intro 4167
gen 4168
mp 4154 4156 4169
mp 7 4150 4170
intro 4171
gen 1570
mp 4 4172 4173"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((n1 + n4) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((n5 = (n0 + n6)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((n5 = (n1 + n6)) → False)) → False) → False)) → False) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (n3 = 0))) → ((((∃ n6 : Nat, ((n1 + n6) = n2)) → ((n1 + n4) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (n4 = 0))) → ((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (n5 = (n0 + n6)))) → ((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (n5 = (n1 + n6)))) → False)))))))))) :=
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
