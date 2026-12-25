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
+ 11 1
= 25 3
imp 26 5
all 27
imp 28 5
v n3
v n1
+ 30 31
= 32 11
imp 29 33
= 14 11
imp 35 5
all 36
imp 37 5
= 31 19
imp 38 39
imp 40 5
imp 34 41
imp 42 5
= 2 11
imp 44 5
all 45
imp 46 5
s 31
+ 48 1
= 49 11
imp 50 5
all 51
imp 52 5
= 31 2
imp 54 5
imp 53 55
imp 56 5
imp 57 5
all 58
imp 59 5
= 25 31
imp 61 5
all 62
imp 63 5
imp 64 5
imp 60 65
imp 66 5
= 49 30
imp 68 5
all 69
imp 70 5
= 31 25
imp 72 5
imp 71 73
imp 74 5
imp 75 5
all 76
imp 77 5
imp 67 78
imp 78 67
imp 80 5
imp 79 81
imp 82 5
imp 47 83
imp 43 84
imp 24 85
all 86
all 87
all 88
all 89
all 90
all 91"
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
= 101 8
= 20 0
+ 101 20
= 198 11
imp 197 199
imp 196 200
all 201
all 202
all 203
all 204
+ 54 0
= 152 206
all 207
* 1 20
+ 209 0
= 8 210
imp 93 211
all 212
all 213
all 214
v n6
v n5
+ 216 217
= 218 20
+ 116 101
= 220 8
* 216 0
+ 222 116
* 217 0
+ 224 101
+ 223 225
+ 70 8
= 226 227
imp 221 228
imp 219 229
all 230
all 231
all 232
all 233
all 234
all 235
all 236
s 198
+ 238 0
= 239 124
imp 240 83
all 241
imp 242 83
imp 243 171
all 244
all 245
all 246
= 124 20
imp 121 248
= 102 116
imp 250 83
all 251
imp 252 83
= 8 1
imp 253 254
imp 255 83
imp 249 256
imp 257 83
= 117 8
imp 259 83
all 260
imp 261 83
= 10 101
imp 263 83
all 264
imp 265 83
= 8 117
imp 267 83
imp 266 268
imp 269 83
imp 270 83
all 271
imp 272 83
imp 266 273
imp 262 274
imp 258 275
all 276
all 277
all 278
all 279
imp 171 83
imp 281 163
all 282
all 283
= 28 21
imp 285 83
all 286
imp 287 83
all 288
all 289
imp 171 243
all 291
all 292
all 293
imp 184 181
all 295
all 296
all 297
imp 266 83
imp 262 299
imp 300 83
imp 273 301
imp 258 302
all 303
all 304
all 305
all 306
= 10 116
imp 308 83
all 309
imp 310 83
+ 216 0
= 8 312
imp 313 83
imp 311 314
imp 315 83
imp 316 83
all 317
imp 318 83
imp 262 83
imp 319 320
imp 321 83
imp 273 322
imp 322 273
hyp
= 10 217
imp 326 83
all 327
imp 328 83
= 117 217
imp 330 83
all 331
imp 332 83
= 124 116
imp 333 334
+ 217 0
= 336 116
imp 337 83
all 338
imp 339 83
imp 340 254
imp 341 83
imp 335 342
imp 343 83
= 336 216
imp 345 83
all 346
imp 347 83
= 122 217
imp 348 349
= 312 217
imp 351 83
all 352
imp 353 83
= 20 1
imp 354 355
imp 356 83
imp 350 357
imp 358 83
= 336 8
imp 360 83
all 361
imp 362 83
= 10 216
imp 364 83
all 365
imp 366 83
= 8 336
imp 368 83
imp 311 369
imp 370 83
imp 371 83
all 372
imp 373 83
imp 367 374
imp 363 375
imp 359 376
v n7
= 312 378
imp 379 83
all 380
imp 381 83
+ 217 8
= 383 216
imp 382 384
+ 378 0
= 386 216
imp 387 83
all 388
imp 389 83
imp 390 254
imp 391 83
imp 385 392
imp 393 83
= 312 8
imp 395 83
all 396
imp 397 83
= 10 378
imp 399 83
all 400
imp 401 83
imp 266 314
imp 403 83
imp 404 83
all 405
imp 406 83
imp 402 407
imp 398 408
imp 394 409
all 410
= 386 101
imp 412 83
all 413
imp 414 83
+ 216 8
= 416 20
imp 415 417
= 102 378
imp 419 83
all 420
imp 421 83
imp 422 254
imp 423 83
imp 418 424
imp 425 83
= 386 8
imp 427 83
all 428
imp 429 83
= 8 386
imp 431 83
imp 266 432
imp 433 83
imp 434 83
all 435
imp 436 83
imp 266 437
imp 430 438
imp 426 439
all 440
all 441
spec 279 101 325
spec 442 116 443
spec 411 8 444
spec 377 0 445
mp 344 446 325
mp 262 447 325
imp 329 83
imp 398 449
+ 217 20
= 451 116
imp 354 452
imp 348 355
imp 454 83
imp 453 455
imp 456 83
+ 216 101
= 458 217
imp 390 459
= 101 1
imp 382 461
imp 462 83
imp 460 463
imp 464 83
imp 329 432
imp 466 83
imp 467 83
all 468
imp 469 83
imp 367 83
imp 430 471
imp 472 83
imp 470 473
imp 465 474
v n8
+ 476 0
= 477 378
imp 478 83
all 479
imp 480 83
+ 378 8
= 482 216
imp 481 483
= 386 476
imp 485 83
all 486
imp 487 83
imp 488 254
imp 489 83
imp 484 490
imp 491 83
= 8 477
imp 493 83
imp 266 494
imp 495 83
imp 496 83
all 497
imp 498 83
= 477 8
imp 500 83
all 501
imp 502 83
imp 402 83
imp 503 504
imp 505 83
imp 499 506
imp 492 507
all 508
v n9
+ 510 0
= 511 101
imp 512 83
all 513
imp 514 83
+ 476 8
= 516 20
imp 515 517
= 102 510
imp 519 83
all 520
imp 521 83
imp 522 254
imp 523 83
imp 518 524
imp 525 83
= 8 511
imp 527 83
imp 266 528
imp 529 83
imp 530 83
all 531
imp 532 83
= 511 8
imp 534 83
all 535
imp 536 83
imp 537 299
imp 538 83
imp 533 539
imp 526 540
all 541
all 542
spec 306 217 325
spec 543 116 544
spec 509 20 545
spec 475 0 546
mp 457 547 325
mp 319 548 325
mp 329 325 325
intro 550
intro 551
mp 450 549 552
intro 553
dne 554
mp 329 448 555
intro 556
mp 262 325 325
intro 558
intro 559
mp 321 325 560
intro 561
dne 562
mp 262 557 563
intro 564
mp 319 325 325
intro 566
intro 567
mp 321 325 568
intro 569
dne 570
mp 319 565 571
intro 572
mp 322 573 325
intro 574
mp 324 325 575
imp 367 470
imp 430 577
imp 465 578
imp 402 499
imp 503 580
imp 492 581
all 582
imp 266 533
imp 537 584
imp 526 585
all 586
all 587
spec 279 217 325
spec 588 116 589
spec 583 20 590
spec 579 0 591
mp 457 592 325
= 312 116
imp 594 83
all 595
imp 596 83
= 386 217
imp 598 83
all 599
imp 600 83
imp 363 430
imp 601 602
= 477 20
imp 604 83
all 605
imp 606 83
imp 97 503
imp 607 608
all 609
spec 114 217 325
spec 610 101 611
spec 603 0 612
mp 597 613 325
imp 262 449
imp 363 471
imp 616 83
imp 374 617
imp 359 618
imp 398 504
imp 620 83
imp 407 621
imp 394 622
all 623
imp 430 299
imp 625 83
imp 437 626
imp 426 627
all 628
all 629
spec 306 101 325
spec 630 116 631
spec 624 8 632
spec 619 0 633
mp 344 634 325
mp 273 635 325
mp 615 636 560
intro 637
dne 638
mp 262 614 639
mp 398 593 640
mp 615 636 552
intro 642
dne 643
mp 329 641 644
mp 319 325 645
mp 262 646 639
intro 647
intro 648
mp 323 576 649
intro 650
intro 651
intro 652
intro 653
gen 654
gen 655
gen 656
gen 657
gen 658
gen 659
intro 660
= 336 20
imp 662 83
all 663
imp 664 83
= 136 116
imp 666 83
all 667
imp 668 83
imp 669 83
imp 665 670
imp 671 83
imp 333 83
= 122 101
= 0 20
refl 8
law 676
subst 675 8 117 325 677
= 312 416
imp 679 83
all 680
imp 681 83
spec 289 116 325
spec 682 0 683
subst 398 117 8 678 684
mp 665 325 685
s 101
+ 687 0
= 688 8
imp 689 83
all 690
imp 691 83
+ 216 116
= 10 693
imp 694 83
all 695
imp 696 83
+ 216 20
s 698
+ 699 0
= 700 416
imp 701 83
all 702
imp 703 83
imp 171 704
+ 378 20
s 706
+ 707 0
= 708 482
imp 709 83
all 710
imp 711 83
imp 171 712
all 713
spec 293 116 325
spec 714 0 715
spec 705 20 716
mp 266 717 325
subst 697 117 8 678 718
subst 692 122 101 325 719
mp 669 686 720
intro 721
intro 722
imp 340 674
imp 333 355
imp 725 83
imp 724 726
imp 727 83
imp 354 337
imp 348 150
imp 730 83
imp 729 731
imp 732 83
imp 733 729
= 28 216
imp 735 83
all 736
imp 737 83
= 11 217
imp 738 739
= 312 20
imp 741 83
all 742
imp 743 83
imp 744 150
imp 745 83
imp 740 746
imp 747 83
imp 748 740
all 749
spec 187 101 325
spec 750 116 751
spec 734 20 752
mp 728 753 325
s 217
+ 755 0
= 756 116
imp 757 83
all 758
imp 759 83
= 336 755
imp 761 83
all 762
imp 763 83
s 216
= 312 765
imp 766 83
all 767
imp 768 83
+ 765 0
= 770 8
imp 771 83
all 772
imp 773 83
imp 774 398
imp 769 775
= 386 20
imp 777 83
all 778
imp 779 83
imp 97 430
imp 780 781
all 782
s 116
spec 114 116 325
spec 783 784 785
spec 776 101 786
spec 91 116 325
mp 764 787 788
imp 363 83
imp 790 329
spec 194 101 325
spec 791 116 792
mp 673 793 325
mp 760 789 794
mp 340 754 795
mp 674 723 796
mp 672 325 797
intro 798
spec 148 0 325
= 10 1
imp 801 83
all 802
imp 803 83
= 136 1
imp 805 83
all 806
imp 807 83
imp 86 171
imp 808 809
= 688 20
imp 811 83
all 812
imp 813 83
imp 97 692
imp 814 815
all 816
spec 114 152 325
spec 817 1 818
spec 810 0 819
imp 733 730
imp 748 745
all 822
spec 297 101 325
spec 823 116 824
spec 821 20 825
mp 728 826 325
mp 333 827 325
subst 171 20 1 828 325
mp 804 820 829
spec 86 0 325
mp 86 830 831
mp 147 800 832
intro 833
dne 834
mp 672 325 835
intro 836
mp 673 799 837
intro 838
dne 839
intro 840
mp 267 325 325
intro 842
intro 843
mp 269 325 844
intro 845
dne 846
mp 267 841 847
intro 848
mp 266 325 325
intro 850
intro 851
mp 269 325 852
intro 853
dne 854
mp 266 849 855
mp 672 325 856
intro 857
gen 858
mp 272 325 859
intro 860
dne 861
intro 862
intro 863
gen 864
gen 865
gen 866
gen 867
mp 307 661 868
intro 869
mp 181 325 325
intro 871
intro 872
mp 183 325 873
intro 874
dne 875
mp 106 876 325
intro 877
intro 878
gen 879
gen 880
gen 881
mp 298 870 882
intro 883
+ 124 0
= 885 198
imp 886 83
all 887
imp 888 83
imp 889 83
= 123 8
imp 891 83
all 892
imp 893 83
imp 894 83
= 10 122
imp 896 83
all 897
imp 898 83
imp 895 899
spec 194 28 325
spec 900 21 901
+ 8 198
s 903
+ 904 0
= 905 903
imp 906 83
all 907
imp 908 83
+ 0 21
spec 148 910 325
+ 135 124
+ 912 0
= 913 903
imp 914 83
all 915
imp 916 83
= 905 912
imp 918 83
all 919
imp 920 83
+ 20 220
s 922
+ 923 0
+ 687 122
= 924 925
imp 926 83
all 927
imp 928 83
+ 925 0
= 930 8
imp 931 83
all 932
imp 933 83
= 924 8
imp 935 83
all 936
imp 937 83
imp 934 938
imp 929 939
+ 217 116
+ 101 941
s 942
+ 943 0
= 944 20
imp 945 83
all 946
imp 947 83
= 944 8
imp 949 83
all 950
imp 951 83
imp 97 952
imp 948 953
all 954
+ 9 28
s 910
spec 114 957 325
spec 955 956 958
spec 940 910 959
+ 957 1
= 961 956
spec 919 1 325
+ 904 1
= 964 0
* 54 8
* 54 20
+ 967 54
+ 966 968
+ 55 969
= 0 912
= 912 0
+ 209 54
+ 966 973
+ 51 974
* 1 8
+ 967 1
+ 976 977
+ 55 978
+ 975 979
+ 974 978
= 981 969
+ 1 54
= 983 54
* 1 101
+ 985 54
+ 967 986
* 54 101
+ 988 1
+ 209 989
+ 987 990
+ 988 54
+ 967 992
= 991 993
+ 51 987
+ 55 990
+ 995 996
+ 55 993
= 997 998
imp 994 999
imp 984 1000
* 1 116
+ 1002 54
+ 988 1003
* 54 116
+ 1005 1
+ 985 1006
+ 1004 1007
= 1008 8
+ 51 1004
+ 55 1007
+ 1010 1011
+ 55 8
= 1012 1013
imp 1009 1014
imp 984 1015
all 1016
= 983 20
* 1 217
+ 1019 54
+ 1005 1020
* 54 217
+ 1022 1
+ 1002 1023
+ 1021 1024
= 1025 8
+ 51 1021
+ 55 1024
+ 1027 1028
= 1029 227
imp 1026 1030
imp 1018 1031
all 1032
all 1033
* 1 216
+ 1035 54
+ 1022 1036
+ 1037 101
= 1038 8
+ 51 1037
+ 55 101
+ 1040 1041
= 1042 227
imp 1039 1043
imp 1018 1044
all 1045
all 1046
all 1047
+ 51 116
+ 1049 1041
= 1050 227
imp 221 1051
imp 1018 1052
all 1053
all 1054
all 1055
all 1056
+ 1 217
= 1058 20
+ 1049 225
= 1060 227
imp 221 1061
imp 1059 1062
all 1063
all 1064
all 1065
all 1066
all 1067
spec 236 1 325
spec 1068 54 1069
spec 1057 974 1070
spec 1048 978 1071
spec 1034 54 1072
spec 1017 969 1073
spec 1001 0 1074
spec 6 54 325
mp 984 1075 1076
+ 973 977
= 1078 968
+ 54 1
= 1080 54
+ 986 989
= 1082 992
+ 55 986
+ 51 989
+ 1084 1085
+ 55 992
= 1086 1087
imp 1083 1088
imp 1081 1089
+ 1003 1006
= 1091 8
+ 55 1003
+ 51 1006
+ 1093 1094
= 1095 1013
imp 1092 1096
imp 1081 1097
all 1098
= 1080 20
+ 1020 1023
= 1101 8
+ 55 1020
+ 51 1023
+ 1103 1104
= 1105 227
imp 1102 1106
imp 1100 1107
all 1108
all 1109
+ 1036 101
= 1111 8
+ 55 1036
+ 51 101
+ 1113 1114
= 1115 227
imp 1112 1116
imp 1100 1117
all 1118
all 1119
all 1120
+ 55 116
+ 1122 1114
= 1123 227
imp 221 1124
imp 1100 1125
all 1126
all 1127
all 1128
all 1129
+ 54 217
= 1131 20
+ 1122 225
= 1133 227
imp 221 1134
imp 1132 1135
all 1136
all 1137
all 1138
all 1139
all 1140
spec 236 54 325
spec 1141 1 1142
spec 1130 973 1143
spec 1121 977 1144
spec 1110 54 1145
spec 1099 968 1146
spec 1090 8 1147
spec 3 54 325
mp 1081 1148 1149
+ 51 54
+ 55 1
+ 1151 1152
+ 55 54
= 1153 1154
imp 1081 1155
imp 984 1156
= 1080 8
= 1153 1013
imp 1158 1159
imp 984 1160
all 1161
= 1153 227
imp 1158 1163
imp 1018 1164
all 1165
all 1166
+ 54 101
= 1168 8
+ 1151 1041
= 1170 227
imp 1169 1171
imp 1018 1172
all 1173
all 1174
all 1175
spec 1057 54 1070
spec 1176 1 1177
spec 1167 54 1178
spec 1162 54 1179
spec 1157 20 1180
mp 984 1181 1076
mp 1081 1182 1149
mp 1079 1150 1183
mp 982 1077 1184
= 28 979
= 9 975
+ 976 987
= 135 1188
= 124 0
+ 1188 0
= 912 1191
imp 1190 1192
imp 1189 1193
= 687 8
= 122 0
= 925 11
imp 1196 1197
imp 1195 1198
all 1199
= 784 8
+ 784 20
= 1202 11
imp 197 1203
imp 1201 1204
all 1205
all 1206
spec 204 9 325
spec 1207 28 1208
spec 1200 975 1209
spec 1194 979 1210
= 135 0
+ 54 8
+ 54 20
= 1214 0
+ 976 973
+ 51 1216
+ 209 1
+ 966 1218
+ 51 1219
+ 1217 1220
+ 1216 1219
= 1222 974
+ 1 1
= 1224 1
+ 209 986
+ 985 1
+ 967 1227
+ 1226 1228
= 1229 987
+ 51 1226
+ 51 1228
+ 1231 1232
= 1233 995
imp 1230 1234
imp 1225 1235
+ 985 1003
+ 1002 1
+ 988 1238
+ 1237 1239
= 1240 8
+ 51 1237
+ 51 1239
+ 1242 1243
+ 51 8
= 1244 1245
imp 1241 1246
imp 1225 1247
all 1248
= 1224 20
+ 1002 1020
+ 1019 1
+ 1005 1252
+ 1251 1253
= 1254 8
+ 51 1251
+ 51 1253
+ 1256 1257
= 1258 227
imp 1255 1259
imp 1250 1260
all 1261
all 1262
+ 1019 1036
+ 1264 101
= 1265 8
+ 51 1264
+ 1267 1114
= 1268 227
imp 1266 1269
imp 1250 1270
all 1271
all 1272
all 1273
+ 1049 1114
= 1275 227
imp 221 1276
imp 1250 1277
all 1278
all 1279
all 1280
all 1281
spec 1068 1 1069
spec 1282 1216 1283
spec 1274 1219 1284
spec 1263 1 1285
spec 1249 974 1286
spec 1236 0 1287
spec 3 1 325
mp 1225 1288 1289
+ 973 1218
= 1291 973
+ 986 1227
= 1293 986
+ 51 986
+ 55 1227
+ 1295 1296
= 1297 1084
imp 1294 1298
imp 984 1299
+ 1003 1238
= 1301 8
+ 51 1003
+ 55 1238
+ 1303 1304
= 1305 1013
imp 1302 1306
imp 984 1307
all 1308
+ 1020 1252
= 1310 8
+ 51 1020
+ 55 1252
+ 1312 1313
= 1314 227
imp 1311 1315
imp 1018 1316
all 1317
all 1318
+ 51 1036
+ 1320 1041
= 1321 227
imp 1112 1322
imp 1018 1323
all 1324
all 1325
all 1326
spec 1057 973 1070
spec 1327 1218 1328
spec 1319 54 1329
spec 1309 973 1330
spec 1300 8 1331
mp 984 1332 1076
+ 51 1
+ 1151 1334
= 1335 1151
imp 1081 1336
imp 1225 1337
= 1335 1245
imp 1158 1339
imp 1225 1340
all 1341
= 1335 227
imp 1158 1343
imp 1250 1344
all 1345
all 1346
+ 1151 1114
= 1348 227
imp 1169 1349
imp 1250 1350
all 1351
all 1352
all 1353
spec 1282 54 1283
spec 1354 1 1355
spec 1347 1 1356
spec 1342 54 1357
spec 1338 20 1358
mp 1225 1359 1289
mp 1081 1360 1149
mp 1292 1333 1361
mp 1223 1290 1362
= 8 1220
= 54 1217
+ 976 1226
= 54 1366
+ 1366 0
= 1214 1368
imp 197 1369
imp 1367 1370
= 54 8
= 101 0
= 1168 11
imp 1373 1374
imp 1372 1375
all 1376
= 1214 11
imp 197 1378
imp 1372 1379
all 1380
all 1381
spec 204 54 325
spec 1382 8 1383
spec 1377 1217 1384
spec 1371 1220 1385
= 54 1216
= 54 0
+ 976 0
= 54 1389
imp 1388 1390
spec 214 0 325
spec 213 54 1392
spec 1391 1216 1393
= 54 973
= 54 210
imp 1388 1396
+ 985 0
= 8 1398
imp 93 1399
all 1400
spec 214 8 325
spec 1401 54 1402
spec 1397 973 1403
= 54 54
= 54 1398
imp 1388 1406
+ 1002 0
= 8 1408
imp 93 1409
all 1410
spec 214 20 325
spec 1411 54 1412
spec 1407 54 1413
refl 54
law 1415
mp 1405 1414 1416
mp 1395 1404 1417
mp 1387 1394 1418
mp 1365 1386 1419
+ 976 1228
= 0 1421
= 1421 0
+ 1 8
spec 6 8 325
+ 1 1219
+ 1 1228
= 1427 5
= 1228 0
+ 8 1
add0 8
law 1431
+ 8 1218
+ 20 1227
= 1434 28
= 1227 0
add0 1
law 1437
= 1227 2
spec 52 20 325
refl 1218
law 1441
subst 1439 209 1 1440 1442
subst 1436 1224 1 1438 1443
refl 1433
law 1445
subst 1435 1218 1 1444 1446
+ 0 1227
= 1228 1448
spec 56 8 325
refl 1219
law 1451
subst 1449 966 8 1450 1452
subst 1429 1433 1430 1447 1453
subst 1429 1430 8 1432 1454
refl 1426
law 1456
subst 1428 1219 8 1455 1457
+ 0 1228
= 1421 1459
spec 52 0 325
refl 1220
law 1462
subst 1460 51 1 1461 1463
subst 1423 1426 1424 1458 1464
subst 1423 1424 8 1425 1465
subst 1422 1220 8 1466 1463
mp 1364 1420 1467
subst 1215 1221 975 1363 1468
spec 207 8 325
subst 1212 1213 975 1469 1470
mp 1187 1211 1471
+ 51 978
+ 976 1218
+ 55 1474
+ 1473 1475
+ 978 1474
= 1477 978
+ 209 1227
+ 990 1479
= 1480 990
+ 51 990
+ 55 1479
+ 1482 1483
= 1484 996
imp 1481 1485
imp 984 1486
+ 985 1238
+ 1007 1488
= 1489 8
+ 51 1007
+ 55 1488
+ 1491 1492
= 1493 1013
imp 1490 1494
imp 984 1495
all 1496
+ 1002 1252
+ 1024 1498
= 1499 8
+ 51 1024
+ 55 1498
+ 1501 1502
= 1503 227
imp 1500 1504
imp 1018 1505
all 1506
all 1507
* 54 216
+ 1509 1
+ 1019 1510
+ 1511 101
= 1512 8
+ 51 1511
+ 1514 1041
= 1515 227
imp 1513 1516
imp 1018 1517
all 1518
all 1519
all 1520
spec 1057 978 1070
spec 1521 1474 1522
spec 1508 54 1523
spec 1497 978 1524
spec 1487 0 1525
mp 984 1526 1076
+ 977 1218
= 1528 977
+ 989 1227
= 1530 989
+ 51 1227
+ 1085 1532
= 1533 1085
imp 1531 1534
imp 1225 1535
+ 1006 1238
= 1537 8
+ 51 1238
+ 1094 1539
= 1540 1245
imp 1538 1541
imp 1225 1542
all 1543
+ 1023 1252
= 1545 8
+ 51 1252
+ 1104 1547
= 1548 227
imp 1546 1549
imp 1250 1550
all 1551
all 1552
+ 1510 101
= 1554 8
+ 51 1510
+ 1556 1114
= 1557 227
imp 1555 1558
imp 1250 1559
all 1560
all 1561
all 1562
spec 1282 977 1283
spec 1563 1218 1564
spec 1553 1 1565
spec 1544 977 1566
spec 1536 8 1567
mp 1225 1568 1289
+ 1152 1334
= 1570 1152
imp 1225 1571
imp 1081 1572
= 1224 8
= 1570 1013
imp 1574 1575
imp 1081 1576
all 1577
= 1570 227
imp 1574 1579
imp 1100 1580
all 1581
all 1582
+ 1 101
= 1584 8
+ 1152 1114
= 1586 227
imp 1585 1587
imp 1100 1588
all 1589
all 1590
all 1591
spec 1130 1 1143
spec 1592 1 1593
spec 1583 54 1594
spec 1578 1 1595
spec 1573 20 1596
mp 1081 1597 1149
mp 1225 1598 1289
mp 1529 1569 1599
mp 1478 1527 1600
= 0 1475
= 20 1473
+ 976 990
= 101 1604
+ 1604 0
= 124 1606
imp 93 1607
imp 1605 1608
= 116 8
= 122 11
imp 197 1611
imp 1610 1612
all 1613
= 217 8
= 451 11
imp 197 1616
imp 1615 1617
all 1618
all 1619
spec 204 20 325
spec 1620 0 1621
spec 1614 1473 1622
spec 1609 1475 1623
= 0 1604
= 1604 0
+ 1 20
spec 6 20 325
+ 1 978
+ 1 990
= 1630 5
= 990 0
+ 1 977
+ 1 989
= 1634 5
= 989 0
+ 20 1
add0 20
law 1638
= 989 2
spec 56 20 325
refl 977
law 1642
subst 1640 967 20 1641 1643
subst 1636 1637 20 1639 1644
refl 1633
law 1646
subst 1635 977 20 1645 1647
+ 0 989
= 990 1649
spec 52 8 325
refl 978
law 1652
subst 1650 976 1 1651 1653
subst 1632 1633 1627 1648 1654
subst 1632 1627 20 1628 1655
refl 1629
law 1657
subst 1631 978 20 1656 1658
+ 0 990
= 1604 1660
refl 1473
law 1662
subst 1661 51 1 1461 1663
subst 1626 1629 1627 1659 1664
subst 1626 1627 20 1628 1665
subst 1625 1473 20 1666 1663
mp 1603 1624 1667
+ 966 1479
= 0 1669
= 1669 0
add0 0
law 1672
+ 0 1474
+ 8 1479
= 1675 11
= 1479 0
+ 1 1218
+ 1 1227
= 1679 5
refl 1678
law 1681
subst 1680 1218 1 1444 1682
= 1479 1448
refl 1474
law 1685
subst 1684 976 1 1651 1686
subst 1677 1678 1224 1683 1687
subst 1677 1224 1 1438 1688
refl 1674
law 1690
subst 1676 1474 1 1689 1691
+ 0 1479
= 1669 1693
spec 56 0 325
refl 1475
law 1696
subst 1694 55 0 1695 1697
subst 1671 1674 2 1692 1698
subst 1671 2 0 1673 1699
subst 1670 1475 0 1700 1697
mp 1602 1668 1701
subst 1190 1476 979 1601 1702
mp 1186 1472 1703
subst 972 980 970 1185 1704
refl 956
law 1706
subst 971 956 970 1705 1707
+ 51 1474
+ 970 1709
+ 969 1474
= 1711 969
+ 993 1479
= 1713 993
+ 51 1479
+ 998 1715
= 1716 998
imp 1714 1717
imp 1081 1718
+ 1005 54
+ 988 1720
+ 1721 1488
= 1722 8
+ 55 1721
+ 51 1488
+ 1724 1725
= 1726 1013
imp 1723 1727
imp 1081 1728
all 1729
+ 1022 54
+ 1005 1731
+ 1732 1498
= 1733 8
+ 55 1732
+ 51 1498
+ 1735 1736
= 1737 227
imp 1734 1738
imp 1100 1739
all 1740
all 1741
+ 1509 54
+ 1022 1743
+ 1744 101
= 1745 8
+ 55 1744
+ 1747 1114
= 1748 227
imp 1746 1749
imp 1100 1750
all 1751
all 1752
all 1753
spec 1130 969 1143
spec 1754 1474 1755
spec 1742 54 1756
spec 1730 969 1757
spec 1719 0 1758
mp 1081 1759 1149
+ 968 1218
= 1761 968
+ 992 1227
= 1763 992
+ 1087 1532
= 1765 1087
imp 1764 1766
imp 1081 1767
+ 1720 1238
= 1769 8
+ 55 1720
+ 1771 1539
= 1772 1013
imp 1770 1773
imp 1081 1774
all 1775
+ 1731 1252
= 1777 8
+ 55 1731
+ 1779 1547
= 1780 227
imp 1778 1781
imp 1100 1782
all 1783
all 1784
+ 1743 101
= 1786 8
+ 55 1743
+ 1788 1114
= 1789 227
imp 1787 1790
imp 1100 1791
all 1792
all 1793
all 1794
spec 1130 968 1143
spec 1795 1218 1796
spec 1785 54 1797
spec 1776 968 1798
spec 1768 8 1799
mp 1081 1800 1149
+ 1154 1334
= 1802 1154
imp 1081 1803
imp 1081 1804
= 1802 1013
imp 1158 1806
imp 1081 1807
all 1808
= 1802 227
imp 1158 1810
imp 1100 1811
all 1812
all 1813
+ 1154 1114
= 1815 227
imp 1169 1816
imp 1100 1817
all 1818
all 1819
all 1820
spec 1130 54 1143
spec 1821 1 1822
spec 1814 54 1823
spec 1809 54 1824
spec 1805 20 1825
mp 1081 1826 1149
mp 1081 1827 1149
mp 1762 1801 1828
mp 1712 1760 1829
= 1 1709
= 957 970
+ 966 993
= 904 1833
= 1 0
+ 1833 0
= 964 1836
imp 1835 1837
imp 1834 1838
= 923 8
+ 923 1
= 1841 11
imp 1835 1842
imp 1840 1843
all 1844
= 943 8
+ 943 20
= 1847 11
imp 197 1848
imp 1846 1849
all 1850
all 1851
spec 204 957 325
spec 1852 1 1853
spec 1845 970 1854
spec 1839 1709 1855
= 904 0
+ 54 910
+ 54 903
= 1859 0
+ 966 977
+ 55 1861
+ 1217 1862
+ 1216 1861
= 1864 969
+ 967 989
+ 1226 1866
= 1867 993
+ 55 1866
+ 1231 1869
= 1870 998
imp 1868 1871
imp 984 1872
+ 988 1006
+ 1237 1874
= 1875 8
+ 55 1874
+ 1242 1877
= 1878 1013
imp 1876 1879
imp 984 1880
all 1881
+ 1005 1023
+ 1251 1883
= 1884 8
+ 55 1883
+ 1256 1886
= 1887 227
imp 1885 1888
imp 1018 1889
all 1890
all 1891
+ 1267 1041
= 1893 227
imp 1266 1894
imp 1018 1895
all 1896
all 1897
all 1898
spec 1057 1216 1070
spec 1899 1861 1900
spec 1892 54 1901
spec 1882 969 1902
spec 1873 0 1903
mp 984 1904 1076
+ 55 989
+ 1295 1906
= 1907 1087
imp 1083 1908
imp 984 1909
+ 55 1006
+ 1303 1911
= 1912 1013
imp 1092 1913
imp 984 1914
all 1915
+ 55 1023
+ 1312 1917
= 1918 227
imp 1102 1919
imp 1018 1920
all 1921
all 1922
spec 1327 977 1328
spec 1923 54 1924
spec 1916 968 1925
spec 1910 8 1926
mp 984 1927 1076
mp 1079 1928 1183
mp 1865 1905 1929
= 910 1862
= 903 0
= 1859 1368
imp 1932 1933
imp 1367 1934
= 922 0
+ 54 922
= 1937 11
imp 1936 1938
imp 1372 1939
all 1940
spec 1382 910 1383
spec 1941 1217 1942
spec 1935 1862 1943
mp 1365 1944 1419
+ 51 1861
+ 1475 1946
+ 1474 1861
= 1948 1861
+ 1479 1866
= 1950 1866
+ 51 1866
+ 1483 1952
= 1953 1869
imp 1951 1954
imp 1081 1955
+ 1488 1874
= 1957 8
+ 51 1874
+ 1492 1959
= 1960 1013
imp 1958 1961
imp 1081 1962
all 1963
+ 1498 1883
= 1965 8
+ 51 1883
+ 1502 1967
= 1968 227
imp 1966 1969
imp 1100 1970
all 1971
all 1972
+ 1035 1
+ 1019 1974
+ 1975 101
= 1976 8
+ 55 1975
+ 1978 1114
= 1979 227
imp 1977 1980
imp 1100 1981
all 1982
all 1983
all 1984
spec 1130 1474 1143
spec 1985 1861 1986
spec 1973 54 1987
spec 1964 1861 1988
spec 1956 0 1989
mp 1081 1990 1149
+ 1218 977
= 1992 977
+ 1227 989
= 1994 989
+ 1532 1906
= 1996 1906
imp 1995 1997
imp 984 1998
+ 1238 1006
= 2000 8
+ 1539 1911
= 2002 1013
imp 2001 2003
imp 984 2004
all 2005
+ 1252 1023
= 2007 8
+ 1547 1917
= 2009 227
imp 2008 2010
imp 1018 2011
all 2012
all 2013
+ 1974 101
= 2015 8
+ 51 1974
+ 2017 1041
= 2018 227
imp 2016 2019
imp 1018 2020
all 2021
all 2022
all 2023
spec 1057 1218 1070
spec 2024 977 2025
spec 2014 54 2026
spec 2006 977 2027
spec 1999 8 2028
mp 984 2029 1076
+ 1334 1152
= 2031 1152
imp 1225 2032
imp 984 2033
= 2031 1013
imp 1574 2035
imp 984 2036
all 2037
= 2031 227
imp 1574 2039
imp 1018 2040
all 2041
all 2042
+ 1334 1041
= 2044 227
imp 1585 2045
imp 1018 2046
all 2047
all 2048
all 2049
spec 1057 1 1070
spec 2050 1 2051
spec 2043 54 2052
spec 2038 1 2053
spec 2034 20 2054
mp 984 2055 1076
mp 1225 2056 1289
mp 1993 2030 2057
mp 1949 1991 2058
= 21 1946
= 8 1669
= 198 0
+ 1669 0
= 903 2063
imp 2062 2064
imp 2061 2065
= 220 0
= 922 11
imp 2067 2068
imp 40 2069
all 2070
spec 204 0 325
spec 203 21 2072
spec 2071 1475 2073
spec 2066 1946 2074
mp 1602 2075 1701
+ 1473 1220
+ 978 1219
= 2078 1861
+ 990 1228
= 2080 1866
+ 1482 1232
= 2082 1952
imp 2081 2083
imp 1225 2084
+ 1007 1239
= 2086 8
+ 1491 1243
= 2088 1245
imp 2087 2089
imp 1225 2090
all 2091
+ 1024 1253
= 2093 8
+ 1501 1257
= 2095 227
imp 2094 2096
imp 1250 2097
all 2098
all 2099
+ 1514 1114
= 2101 227
imp 1513 2102
imp 1250 2103
all 2104
all 2105
all 2106
spec 1282 978 1283
spec 2107 1219 2108
spec 2100 1 2109
spec 2092 1861 2110
spec 2085 0 2111
mp 1225 2112 1289
+ 1085 1296
= 2114 1906
imp 1531 2115
imp 984 2116
+ 1094 1304
= 2118 1013
imp 1538 2119
imp 984 2120
all 2121
+ 1104 1313
= 2123 227
imp 1546 2124
imp 1018 2125
all 2126
all 2127
+ 1556 1041
= 2129 227
imp 1555 2130
imp 1018 2131
all 2132
all 2133
all 2134
spec 1057 977 1070
spec 2135 1218 2136
spec 2128 54 2137
spec 2122 977 2138
spec 2117 8 2139
mp 984 2140 1076
mp 1529 2141 1599
mp 2079 2113 2142
= 198 1606
imp 197 2144
imp 1605 2145
= 220 11
imp 1373 2147
imp 1610 2148
all 2149
spec 1620 8 1621
spec 2150 1473 2151
spec 2146 1220 2152
mp 1603 2153 1667
mp 1364 2154 1467
subst 2062 2077 1946 2143 2155
mp 2060 2076 2156
subst 1932 1947 1862 2059 2157
mp 1931 1945 2158
subst 1860 1863 970 1930 2159
spec 207 910 325
subst 1857 1858 970 2160 2161
mp 1832 1856 2162
= 1 1474
= 1 1389
imp 1835 2165
spec 213 1 1392
spec 2166 1474 2167
= 1 1218
= 1 210
imp 1835 2170
spec 1401 1 1402
spec 2171 1218 2172
= 1 1
= 1 1398
imp 1835 2175
spec 1411 1 1412
spec 2176 1 2177
refl 1
law 2179
mp 2174 2178 2180
mp 2169 2173 2181
mp 2164 2168 2182
mp 1831 2163 2183
subst 965 1710 970 1830 2184
subst 965 970 956 1708 2185
mp 962 963 2186
intro 2187
mp 921 960 2188
= 930 21
imp 2190 83
all 2191
imp 2192 83
imp 894 2193
imp 814 2194
+ 784 0
= 2196 101
imp 2197 83
all 2198
imp 2199 83
+ 1202 0
= 2201 124
imp 2202 83
all 2203
imp 2204 83
imp 97 2205
imp 2200 2206
all 2207
= 756 101
imp 2209 83
all 2210
imp 2211 83
+ 755 20
+ 2213 0
= 2214 124
imp 2215 83
all 2216
imp 2217 83
imp 97 2218
imp 2212 2219
all 2220
all 2221
spec 133 9 325
spec 2222 0 2223
spec 2208 28 2224
spec 2195 21 2225
mp 171 2226 325
mp 889 2227 325
mp 917 2189 2228
mp 909 911 2229
intro 2230
mp 890 902 2231
intro 2232
gen 2233
gen 2234
gen 2235
mp 294 884 2236
intro 2237
s 21
+ 2239 0
= 2240 20
imp 2241 83
all 2242
imp 2243 83
imp 2244 83
= 239 8
imp 2246 83
all 2247
imp 2248 83
imp 2249 83
= 11 198
imp 2251 83
all 2252
imp 2253 83
imp 2250 2254
spec 283 11 325
spec 2255 8 2256
= 136 20
imp 2258 83
all 2259
imp 2260 83
spec 148 8 325
= 136 2239
imp 2263 83
all 2264
imp 2265 83
= 688 238
imp 2267 83
all 2268
imp 2269 83
imp 2249 692
imp 2270 2271
= 2196 20
imp 2273 83
all 2274
imp 2275 83
= 2196 8
imp 2277 83
all 2278
imp 2279 83
imp 97 2280
imp 2276 2281
all 2282
spec 114 9 325
spec 2283 12 2284
spec 2272 8 2285
spec 2264 0 325
+ 135 8
= 2288 0
+ 966 54
+ 55 2290
= 0 2239
= 2239 0
+ 54 11
+ 54 21
= 2295 0
+ 976 54
+ 51 2297
+ 966 1
+ 55 2299
+ 2298 2300
+ 2297 2299
= 2302 2290
+ 51 973
+ 55 977
+ 2304 2305
+ 55 968
= 2306 2307
imp 1079 2308
imp 984 2309
= 1082 8
= 1907 1013
imp 2311 2312
imp 984 2313
all 2314
= 1912 227
imp 1092 2316
imp 1018 2317
all 2318
all 2319
+ 1020 101
= 2321 8
+ 1312 1041
= 2323 227
imp 2322 2324
imp 1018 2325
all 2326
all 2327
all 2328
spec 1057 2297 1070
spec 2329 2299 2330
spec 2320 54 2331
spec 2315 2290 2332
spec 2310 0 2333
mp 984 2334 1076
spec 1157 8 1180
mp 984 2336 1076
mp 1081 2337 1149
mp 2303 2335 2338
= 11 2300
= 54 2298
= 21 0
+ 1216 0
= 2295 2343
imp 2342 2344
imp 1387 2345
+ 54 198
= 2347 11
imp 2062 2348
imp 1372 2349
all 2350
spec 1382 11 1383
spec 2351 2298 2352
spec 2346 2300 2353
= 54 2297
spec 1391 2297 1393
spec 1397 54 1403
mp 1405 2357 1416
mp 2355 2356 2358
mp 2341 2354 2359
+ 51 2299
+ 976 1
+ 55 2362
+ 2361 2363
+ 2299 2362
= 2365 2299
+ 51 977
+ 55 1218
+ 2367 2368
= 2369 2305
imp 1529 2370
imp 984 2371
= 1530 8
= 2114 1013
imp 2373 2374
imp 984 2375
all 2376
= 2118 227
imp 1538 2378
imp 1018 2379
all 2380
all 2381
+ 1023 101
= 2383 8
+ 1104 1041
= 2385 227
imp 2384 2386
imp 1018 2387
all 2388
all 2389
all 2390
spec 1057 2299 1070
spec 2391 2362 2392
spec 2382 54 2393
spec 2377 2299 2394
spec 2372 0 2395
mp 984 2396 1076
spec 1573 8 1596
mp 1081 2398 1149
mp 1225 2399 1289
mp 2366 2397 2400
= 0 2363
= 8 2361
= 20 978
+ 978 0
= 21 2405
imp 93 2406
imp 2404 2407
all 1614
spec 204 8 325
spec 2409 0 2410
spec 202 2361 2411
spec 2408 2363 2412
= 0 978
= 978 0
+ 1 2299
= 1633 5
= 977 0
= 977 2
refl 2299
law 2420
subst 2419 966 8 1450 2421
subst 2418 1430 8 1432 2422
refl 2416
law 2424
subst 2417 2299 8 2423 2425
+ 0 977
= 978 2427
refl 2361
law 2429
subst 2428 51 1 1461 2430
subst 2415 2416 1424 2426 2431
subst 2415 1424 8 1425 2432
subst 2414 2361 8 2433 2430
mp 2403 2413 2434
= 0 1219
= 1219 0
+ 0 2362
= 1433 11
= 1218 0
= 1218 2
refl 2362
law 2442
subst 2441 976 1 1651 2443
subst 2440 1224 1 1438 2444
refl 2438
law 2446
subst 2439 2362 1 2445 2447
+ 0 1218
= 1219 2449
refl 2363
law 2451
subst 2450 55 0 1695 2452
subst 2437 2438 2 2448 2453
subst 2437 2 0 1673 2454
subst 2436 2363 0 2455 2452
mp 2402 2435 2456
subst 2342 2364 2300 2401 2457
mp 2340 2360 2458
subst 2296 2301 2291 2339 2459
spec 207 11 325
subst 2293 2294 2291 2460 2461
refl 12
law 2463
subst 2292 12 2291 2462 2464
+ 51 2290
+ 2466 2363
+ 2290 2362
= 2468 2290
+ 51 968
+ 2470 2368
= 2471 2307
imp 1762 2472
imp 984 2473
= 1763 8
+ 51 992
+ 2476 1296
= 2477 1013
imp 2475 2478
imp 984 2479
all 2480
+ 51 1720
+ 2482 1304
= 2483 227
imp 1770 2484
imp 1018 2485
all 2486
all 2487
+ 1731 101
= 2489 8
+ 51 1731
+ 2491 1041
= 2492 227
imp 2490 2493
imp 1018 2494
all 2495
all 2496
all 2497
spec 1057 2290 1070
spec 2498 2362 2499
spec 2488 54 2500
spec 2481 2290 2501
spec 2474 0 2502
mp 984 2503 1076
spec 1805 8 1825
mp 1081 2505 1149
mp 1081 2506 1149
mp 2469 2504 2507
= 9 2466
+ 976 968
= 135 2510
+ 2510 0
= 2288 2512
imp 93 2513
imp 2511 2514
+ 687 20
= 2516 11
imp 197 2517
imp 1195 2518
all 2519
spec 1207 0 1208
spec 2520 2466 2521
spec 2515 2363 2522
+ 2298 2361
+ 2304 2367
= 2525 2470
imp 1079 2526
imp 1225 2527
+ 1295 1085
= 2529 1245
imp 2311 2530
imp 1225 2531
all 2532
+ 1303 1094
= 2534 227
imp 1092 2535
imp 1250 2536
all 2537
all 2538
+ 1312 1114
= 2540 227
imp 2322 2541
imp 1250 2542
all 2543
all 2544
all 2545
spec 1282 2297 1283
spec 2546 2299 2547
spec 2539 1 2548
spec 2533 2290 2549
spec 2528 0 2550
mp 1225 2551 1289
mp 2303 2552 2338
= 1214 2343
imp 197 2554
imp 1387 2555
spec 1377 2298 1384
spec 2556 2361 2557
mp 2341 2558 2359
mp 2403 2559 2434
subst 1215 2524 2466 2553 2560
subst 1212 1213 2466 2561 1470
mp 2509 2523 2562
mp 2402 2563 2456
subst 2289 2467 2291 2508 2564
subst 2289 2291 12 2465 2565
mp 13 2287 2566
intro 2567
mp 2266 2286 2568
mp 2244 2569 325
mp 2261 2262 2570
intro 2571
mp 2245 2257 2572
gen 2573
gen 2574
mp 290 2238 2575
intro 2576
imp 163 83
spec 194 0 325
spec 193 8 2579
mp 2578 2580 325
mp 171 325 2581
intro 2582
dne 2583
intro 2584
gen 2585
gen 2586
mp 284 2577 2587
intro 2588
= 20 336
imp 2590 83
imp 311 2591
imp 2592 83
imp 2593 83
all 2594
imp 2595 83
spec 2594 0 325
s 383
+ 2598 0
+ 217 101
= 2599 2600
imp 2601 83
all 2602
imp 2603 83
imp 704 171
imp 712 171
all 2606
spec 246 116 325
spec 2607 0 2608
spec 2605 20 2609
= 700 8
imp 2611 83
all 2612
imp 2613 83
= 0 2600
refl 122
law 2616
subst 2615 122 101 325 2617
= 0 383
refl 117
law 2620
subst 2619 117 8 325 2621
subst 329 8 117 2622 325
subst 2614 101 122 2618 2623
mp 2604 2610 2624
mp 266 325 2625
mp 267 2626 2622
intro 2627
mp 270 2597 2628
intro 2629
mp 2596 325 2630
intro 2631
gen 2632
mp 261 325 2633
intro 2634
dne 2635
intro 2636
imp 340 118
imp 333 150
imp 2639 83
imp 2638 2640
imp 2641 83
imp 2642 2638
= 28 217
imp 2644 83
all 2645
imp 2646 83
= 11 116
imp 2647 2648
imp 665 150
imp 2650 83
imp 2649 2651
imp 2652 83
imp 2653 2649
all 2654
spec 187 20 325
spec 2655 101 2656
spec 2643 8 2657
mp 258 2658 325
= 117 784
imp 2660 83
all 2661
imp 2662 83
= 756 8
imp 2664 83
all 2665
imp 2666 83
imp 2667 363
imp 764 2668
imp 97 398
imp 744 2670
all 2671
spec 114 101 325
spec 2672 687 2673
spec 2669 20 2674
spec 91 101 325
mp 2663 2675 2676
= 2196 9
imp 2678 83
all 2679
imp 2680 83
= 756 135
imp 2682 83
all 2683
imp 2684 83
imp 171 2667
imp 2685 2686
= 770 20
imp 2688 83
all 2689
imp 2690 83
imp 97 774
imp 2691 2692
all 2693
spec 114 687 325
spec 2694 152 2695
spec 2687 20 2696
= 756 9
imp 2698 83
all 2699
imp 2700 83
imp 363 2701
spec 142 101 325
spec 2702 0 2703
mp 262 2704 325
mp 2681 2697 2705
mp 266 2706 325
mp 2200 2677 2707
mp 121 2659 2708
mp 248 2637 2709
intro 2710
intro 2711
intro 2712
gen 2713
gen 2714
gen 2715
gen 2716
mp 280 2589 2717
intro 2718
+ 124 20
s 2720
+ 2721 0
= 2722 2720
imp 2723 83
all 2724
imp 2725 83
spec 148 29 325
+ 238 8
+ 2728 0
= 2729 2720
imp 2730 83
all 2731
imp 2732 83
= 2722 2728
imp 2734 83
all 2735
imp 2736 83
+ 122 101
s 2738
+ 2739 0
s 220
+ 2741 20
= 2740 2742
imp 2743 83
all 2744
imp 2745 83
+ 2742 0
= 2747 8
imp 2748 83
all 2749
imp 2750 83
= 2740 8
imp 2752 83
all 2753
imp 2754 83
imp 2751 2755
imp 2746 2756
+ 2600 116
s 2758
+ 2759 0
= 2760 20
imp 2761 83
all 2762
imp 2763 83
= 2760 8
imp 2765 83
all 2766
imp 2767 83
imp 97 2768
imp 2764 2769
all 2770
s 29
spec 114 2772 325
spec 2771 2240 2773
spec 2757 29 2774
+ 2772 1
= 2776 2240
spec 2735 1 325
+ 2721 1
= 2779 0
= 0 2728
= 2728 0
+ 51 969
+ 2783 1475
+ 51 993
+ 2785 1483
= 2786 998
imp 1714 2787
imp 984 2788
+ 51 1721
+ 2790 1492
= 2791 1013
imp 1723 2792
imp 984 2793
all 2794
+ 51 1732
+ 2796 1502
= 2797 227
imp 1734 2798
imp 1018 2799
all 2800
all 2801
+ 51 1744
+ 2803 1041
= 2804 227
imp 1746 2805
imp 1018 2806
all 2807
all 2808
all 2809
spec 1057 969 1070
spec 2810 1474 2811
spec 2802 54 2812
spec 2795 969 2813
spec 2789 0 2814
mp 984 2815 1076
mp 1712 2816 1829
= 2239 2783
+ 976 993
= 238 2819
+ 2819 0
= 2728 2821
imp 93 2822
imp 2820 2823
= 2741 8
= 2742 11
imp 197 2826
imp 2825 2827
all 2828
s 941
= 2830 8
+ 2830 20
= 2832 11
imp 197 2833
imp 2831 2834
all 2835
all 2836
spec 204 2239 325
spec 2837 0 2838
spec 2829 2783 2839
spec 2824 1475 2840
= 238 0
= 2347 0
+ 1217 1946
+ 1231 1952
= 2845 2785
imp 1868 2846
imp 1225 2847
+ 1242 1959
= 2849 1245
imp 1876 2850
imp 1225 2851
all 2852
+ 1256 1967
= 2854 227
imp 1885 2855
imp 1250 2856
all 2857
all 2858
spec 1274 1861 1284
spec 2859 1 2860
spec 2853 969 2861
spec 2848 0 2862
mp 1225 2863 1289
mp 1865 2864 1929
= 2347 1368
imp 2062 2866
imp 1367 2867
+ 54 220
= 2869 11
imp 2067 2870
imp 1372 2871
all 2872
spec 1382 21 1383
spec 2873 1217 2874
spec 2868 1946 2875
mp 1365 2876 1419
mp 2060 2877 2156
subst 2843 2844 2783 2865 2878
spec 207 21 325
subst 2842 2295 2783 2879 2880
mp 2818 2841 2881
mp 1602 2882 1701
subst 2782 2784 970 2817 2883
refl 2240
law 2885
subst 2781 2240 970 2884 2886
= 2772 970
= 2721 1833
= 2779 1836
imp 1835 2890
imp 2889 2891
= 2739 8
+ 2739 1
= 2894 11
imp 1835 2895
imp 2893 2896
all 2897
= 2759 8
+ 2759 20
= 2900 11
imp 197 2901
imp 2899 2902
all 2903
all 2904
spec 204 2772 325
spec 2905 1 2906
spec 2898 970 2907
spec 2892 1709 2908
= 2721 0
+ 54 29
+ 54 2720
= 2912 0
= 29 1862
= 2720 0
= 2912 1368
imp 2915 2916
imp 1367 2917
= 2738 0
+ 54 2738
= 2920 11
imp 2919 2921
imp 1372 2922
all 2923
spec 1382 29 1383
spec 2924 1217 2925
spec 2918 1862 2926
mp 1365 2927 1419
+ 979 1220
+ 996 1232
= 2930 1869
imp 2081 2931
imp 1081 2932
+ 1011 1243
= 2934 1013
imp 2087 2935
imp 1081 2936
all 2937
+ 1028 1257
= 2939 227
imp 2094 2940
imp 1100 2941
all 2942
all 2943
+ 55 1511
+ 2945 1114
= 2946 227
imp 1513 2947
imp 1100 2948
all 2949
all 2950
all 2951
spec 1130 978 1143
spec 2952 1219 2953
spec 2944 54 2954
spec 2938 1861 2955
spec 2933 0 2956
mp 1081 2957 1149
mp 2079 2958 2142
+ 966 990
= 124 2960
+ 2960 0
= 2720 2962
imp 197 2963
imp 2961 2964
= 122 8
= 2738 11
imp 1373 2967
imp 2966 2968
all 2969
= 2600 8
+ 2600 20
= 2972 11
imp 197 2973
imp 2971 2974
all 2975
all 2976
spec 204 28 325
spec 2977 8 2978
spec 2970 979 2979
spec 2965 1220 2980
mp 1186 2981 1703
mp 1364 2982 1467
subst 2915 2929 1862 2959 2983
mp 2914 2928 2984
subst 2913 1863 970 1930 2985
spec 207 29 325
subst 2910 2911 970 2986 2987
mp 2888 2909 2988
mp 1831 2989 2183
subst 2780 1710 970 1830 2990
subst 2780 970 2240 2887 2991
mp 2777 2778 2992
intro 2993
mp 2737 2775 2994
+ 2741 0
= 2996 122
imp 2997 83
all 2998
imp 2999 83
+ 122 8
= 2747 3001
imp 3002 83
all 3003
imp 3004 83
imp 97 3005
imp 3000 3006
+ 2830 0
= 3008 2600
imp 3009 83
all 3010
imp 3011 83
+ 2832 0
+ 2600 8
= 3013 3014
imp 3015 83
all 3016
imp 3017 83
imp 97 3018
imp 3012 3019
all 3020
s 218
+ 3022 0
= 3023 101
imp 3024 83
all 3025
imp 3026 83
+ 3022 20
+ 3028 0
= 3029 124
imp 3030 83
all 3031
imp 3032 83
imp 97 3033
imp 3027 3034
all 3035
all 3036
spec 133 2239 325
spec 3037 28 3038
spec 3021 0 3039
spec 3007 8 3040
mp 243 3041 325
mp 163 3042 325
mp 2733 2995 3043
mp 2726 2727 3044
intro 3045
mp 2578 2580 3046
intro 3047
gen 3048
gen 3049
gen 3050
mp 247 2719 3051
intro 3052
* 378 8
+ 3054 217
* 216 8
+ 3056 116
+ 3055 3057
= 3058 0
* 218 0
+ 3060 220
+ 378 216
* 3062 8
+ 3063 941
= 3064 0
+ 70 220
* 101 8
+ 3067 941
+ 3067 0
= 3068 3069
refl 3066
law 3071
subst 3070 220 8 325 3072
+ 64 941
= 3064 3074
refl 3061
law 3076
subst 3075 218 20 325 3077
subst 3065 3066 227 3073 3078
* 0 217
* 0 216
+ 101 116
+ 3081 3082
+ 3080 3083
= 0 3064
+ 3080 3081
+ 3086 3082
* 8 216
* 8 378
+ 3088 3089
+ 3090 0
+ 3089 0
+ 3088 3092
= 3091 3093
* 20 378
+ 3095 8
+ 3096 0
+ 3095 11
= 3097 3098
all 3099
spec 26 3080 325
spec 3100 3081 3101
spec 3094 3082 3102
+ 3086 220
+ 3090 941
= 3105 3091
+ 0 217
= 336 3107
spec 18 116 325
spec 3108 101 3109
refl 3104
law 3111
subst 3106 220 3082 3110 3112
+ 0 941
= 3064 3114
= 3063 0
+ 217 216
* 3117 0
+ 216 378
* 3119 8
= 3120 0
+ 224 222
+ 3056 3054
= 3123 0
+ 3080 222
+ 3088 3054
+ 3088 0
= 3126 3127
* 378 0
* 0 378
= 3129 3130
spec 66 216 325
spec 3131 0 3132
refl 3125
law 3134
subst 3128 222 3081 3133 3135
+ 0 3054
= 3123 3137
= 222 3081
spec 66 217 325
spec 3139 0 3140
refl 3122
law 3142
subst 3138 224 3080 3141 3143
subst 3124 3125 3086 3136 3144
* 3119 0
+ 222 3129
= 3146 3147
* 482 0
+ 3129 59
= 3149 3150
all 3151
spec 80 217 325
spec 3152 216 3153
spec 3148 0 3154
subst 3121 3122 3086 3145 3155
= 3063 64
+ 0 378
= 386 3158
spec 18 216 325
spec 3159 217 3160
refl 3060
law 3162
subst 3157 218 3117 3161 3163
subst 3116 3118 3086 3156 3164
subst 3115 3060 3086 3165 3077
subst 3065 3104 3087 3113 3166
subst 3065 3087 3084 3103 3167
subst 3085 3061 3084 3168 3077
+ 3081 116
+ 3080 101
+ 3170 3171
+ 3089 217
+ 3088 116
+ 3173 3174
= 3175 0
+ 3080 3082
+ 3081 3177
+ 3089 3127
= 3179 3093
* 20 476
+ 3181 11
+ 3181 0
+ 8 3183
= 3182 3184
all 3185
spec 37 3081 325
spec 3186 3080 3187
spec 3180 3082 3188
+ 116 3171
+ 3081 3190
+ 217 3174
+ 3089 3192
= 3193 3092
= 3192 0
+ 3080 220
+ 3088 941
= 3197 3127
refl 3196
law 3199
subst 3198 220 3082 3110 3200
+ 217 3127
+ 3088 336
= 3202 3203
+ 216 11
+ 8 312
= 3205 3206
all 3207
spec 37 116 325
spec 3208 3080 3209
spec 3204 101 3210
subst 3195 3196 3177 3201 3211
refl 3191
law 3213
subst 3194 3190 3177 3212 3214
+ 3173 0
+ 3089 336
= 3216 3217
+ 3181 8
+ 3219 0
= 3220 3182
all 3221
spec 26 3081 325
spec 3222 116 3223
spec 3218 3171 3224
subst 3176 3191 3178 3215 3225
subst 3176 3178 3084 3189 3226
+ 3170 225
+ 3173 3057
= 3229 3216
+ 0 116
= 3057 3231
refl 225
law 3233
subst 3232 224 3080 3141 3234
refl 3228
law 3236
subst 3230 225 3171 3235 3237
+ 0 3057
= 3058 3239
= 3055 3107
refl 223
law 3242
subst 3241 222 3081 3133 3243
refl 226
law 3245
subst 3240 223 3170 3244 3246
subst 3059 3228 3172 3238 3247
subst 3059 3172 3084 3227 3248
subst 3059 3084 3061 3169 3249
subst 3059 3061 227 3079 3250
intro 3251
intro 3252
gen 3253
gen 3254
gen 3255
gen 3256
gen 3257
gen 3258
gen 3259
mp 237 3053 3260
intro 3261
+ 985 8
= 0 3263
= 3263 0
spec 6 0 325
= 3263 16
refl 210
law 3268
subst 3267 209 1 1440 3269
subst 3265 5 0 3266 3270
subst 3264 210 0 3271 3269
subst 197 0 210 3272 325
intro 3273
gen 3274
gen 3275
gen 3276
mp 215 3262 3277
intro 3278
= 9 0
+ 0 54
spec 18 0 325
spec 17 54 3282
+ 8 54
= 0 3284
= 3284 0
s 2
s 1430
= 3288 152
refl 3287
law 3290
subst 3289 2 0 1673 3291
addS 0 1
law 3293
subst 3286 3287 152 3292 3294
refl 3281
law 3296
subst 3285 3281 152 3295 3297
subst 3280 3281 206 3283 3298
gen 3299
mp 208 3279 3300
intro 3301
+ 8 20
+ 20 101
= 3304 28
refl 3303
law 3306
subst 3305 20 0 325 3307
+ 0 101
= 220 3309
refl 198
law 3311
subst 3310 101 8 325 3312
subst 2067 3303 11 3308 3313
intro 3314
intro 3315
gen 3316
gen 3317
gen 3318
gen 3319
mp 205 3302 3320
intro 3321
= 0 8
imp 3323 83
spec 174 0 325
spec 173 8 3325
imp 110 83
= 11 101
imp 3328 83
all 3329
imp 3330 83
imp 3327 3331
spec 165 8 325
spec 3332 0 3333
mp 159 3334 325
mp 163 3326 3335
imp 197 110
spec 99 8 325
spec 3337 0 3338
refl 0
law 3340
subst 3323 0 8 325 3341
mp 93 3339 3342
mp 97 325 3343
intro 3344
mp 3324 3336 3345
intro 3346
gen 3347
gen 3348
mp 195 3322 3349
intro 3350
mp 180 325 325
intro 3352
intro 3353
mp 183 325 3354
intro 3355
dne 3356
mp 179 3357 325
intro 3358
intro 3359
gen 3360
gen 3361
gen 3362
mp 188 3351 3363
intro 3364
spec 157 0 325
mp 151 3366 325
spec 2198 0 325
+ 784 8
= 3369 0
= 0 101
= 0 122
refl 124
law 3373
subst 3372 124 20 325 3374
refl 20
law 3376
subst 3371 20 124 3375 3377
= 3369 117
subst 675 8 152 325 677
+ 54 3309
+ 101 152
+ 116 9
= 0 3383
= 3383 0
+ 101 206
+ 116 1213
= 3387 0
+ 54 102
+ 116 8
+ 54 3390
= 3391 206
= 117 3231
spec 18 101 325
spec 3393 0 3394
refl 3389
law 3396
subst 3392 102 3309 3395 3397
+ 116 206
+ 54 117
= 3399 3400
+ 217 11
+ 8 336
= 3402 3403
all 3404
spec 37 101 325
spec 3405 54 3406
spec 3401 0 3407
subst 3388 3389 3381 3398 3408
= 3383 117
refl 3382
law 3411
subst 3410 152 206 3299 3412
subst 3385 3386 3381 3409 3413
subst 3384 3382 3381 3414 3412
+ 1168 0
+ 54 116
+ 3417 8
= 3418 0
+ 3417 0
= 3420 3400
+ 1213 0
= 3422 2294
all 3423
spec 26 54 325
spec 3424 101 3425
spec 3421 0 3426
subst 3419 3389 3381 3398 3427
= 3369 16
= 784 0
+ 101 54
spec 3393 54 3394
+ 116 54
= 0 3433
= 3433 0
+ 101 1
s 3436
+ 116 1
s 3438
= 3439 152
add0 101
law 3441
refl 3437
law 3443
subst 3440 3436 101 3442 3444
addS 101 1
law 3446
subst 3435 3437 687 3445 3447
refl 3431
law 3449
subst 3434 3431 687 3448 3450
subst 3430 3431 1168 3432 3451
refl 688
law 3453
subst 3429 687 1168 3452 3454
subst 3370 3416 3381 3428 3455
subst 3370 3381 3382 3415 3456
subst 3379 152 8 3380 3457
subst 3370 124 20 3378 3458
mp 811 3368 3459
intro 3460
mp 2200 325 3461
intro 3462
gen 3463
mp 155 3367 3464
intro 3465
dne 3466
mp 814 325 3467
intro 3468
= 101 102
subst 3323 0 1 325 3341
= 0 3436
refl 1637
law 3473
subst 3472 1637 20 1639 3474
subst 3470 1 0 3471 3475
subst 1373 28 8 325 3476
mp 40 325 3477
intro 3478
dne 3479
mp 814 325 3480
intro 3481
mp 151 3469 3482
intro 3483
dne 3484
mp 814 325 3485
intro 3486
gen 3487
mp 96 325 3488
intro 3489
dne 3490
intro 3491
intro 3492
gen 3493
gen 3494
mp 175 3365 3495
intro 3496
= 11 135
imp 3498 83
all 3499
imp 3500 83
imp 281 3501
all 3502
imp 165 3503
all 3504
imp 86 83
= 11 1
imp 3507 83
all 3508
imp 3509 83
imp 3506 3510
all 3511
ind 165
mp 86 325 831
intro 3514
dne 3515
intro 3516
gen 3517
mp 3512 3513 3518
= 28 687
imp 3520 83
all 3521
imp 3522 83
= 11 784
imp 3524 83
all 3525
imp 3526 83
spec 142 0 325
spec 141 20 3528
imp 2648 83
all 3530
imp 3531 83
imp 320 3532
spec 3533 0 325
imp 262 2681
spec 142 20 325
spec 3535 0 3536
mp 110 3537 325
subst 2280 152 8 3380 3538
mp 814 325 3539
intro 3540
mp 3327 3534 3541
mp 3331 3529 3542
subst 3527 152 8 3380 3543
mp 3523 325 3544
intro 3545
gen 3546
mp 155 3367 3547
intro 3548
dne 3549
mp 3501 325 3550
intro 3551
= 11 687
imp 3553 83
all 3554
imp 3555 83
spec 86 9 325
subst 3556 1 0 3471 3557
mp 3501 325 3558
intro 3559
mp 151 3552 3560
intro 3561
dne 3562
intro 3563
gen 3564
intro 3565
gen 3566
mp 3505 3519 3567
mp 166 3497 3568
intro 3569
= 152 1
imp 3571 83
= 9 152
imp 3573 83
all 3574
imp 3575 83
imp 3572 3576
imp 157 3577
all 3578
imp 2174 83
= 1 152
imp 3581 83
all 3582
imp 3583 83
imp 3580 3584
ind 157
mp 2174 325 2180
intro 3587
dne 3588
intro 3589
mp 3585 3586 3590
= 152 152
spec 3574 0 325
refl 152
law 3594
mp 3592 3593 3595
intro 3596
intro 3597
intro 3598
gen 3599
mp 3579 3591 3600
mp 158 3570 3601
intro 3602
nz 0
law 3604
+ 8 152
= 3606 1430
+ 0 9
= 3608 2
= 9 1
imp 3609 3610
+ 0 135
= 3612 16
= 135 8
imp 3613 3614
all 3615
spec 49 152 325
spec 3616 1 3617
spec 3611 8 3618
+ 20 9
= 3620 0
= 0 1637
refl 1430
law 3623
subst 3622 1430 8 1432 3624
subst 2289 8 1430 3625 325
+ 54 16
= 0 2288
+ 1214 8
= 3629 0
= 2295 206
= 28 45
spec 18 8 325
spec 3632 0 3633
refl 2294
law 3635
subst 3631 11 16 3634 3636
+ 1214 0
+ 54 28
= 3638 3639
spec 3424 8 3425
spec 3640 0 3641
subst 3630 2294 3627 3637 3642
= 2288 16
spec 3632 54 3633
+ 20 54
= 0 3646
= 3646 0
s 1637
= 3649 152
refl 3288
law 3651
subst 3650 1430 8 1432 3652
addS 8 1
law 3654
subst 3648 3288 9 3653 3655
refl 3284
law 3657
subst 3647 3284 9 3656 3658
subst 1212 3284 1213 3645 3659
refl 10
law 3661
subst 3644 9 1213 3660 3662
subst 2289 3422 3627 3643 3663
subst 3628 10 3627 3664 3662
+ 8 206
+ 20 1213
= 3667 0
+ 20 206
= 3669 3639
+ 101 11
+ 8 102
= 3671 3672
all 3673
spec 37 8 325
spec 3674 54 3675
spec 3670 0 3676
subst 3668 2294 3627 3637 3677
= 3620 28
refl 3606
law 3680
subst 3679 152 206 3299 3681
subst 3621 3666 3627 3678 3682
subst 3621 3627 10 3665 3683
subst 3621 10 1430 3626 3684
mp 3607 3619 3685
mp 3571 3605 3686
mp 83 325 3687
intro 3688
gen 3689
mp 146 325 3690
intro 3691
dne 3692
intro 3693
gen 3694
mp 149 3603 3695
intro 3696
= 688 135
imp 3698 83
all 3699
imp 3700 83
spec 3699 0 325
+ 687 8
= 3703 152
= 0 124
refl 28
law 3706
subst 3705 28 8 325 3707
subst 675 8 28 3708 677
= 3703 0
+ 54 45
s 28
s 124
= 0 3713
= 3713 0
+ 45 54
+ 8 101
+ 3717 54
= 3718 0
+ 0 1214
= 3666 2294
spec 37 0 325
spec 36 54 3722
spec 3721 20 3723
+ 0 3646
+ 8 3431
= 3726 11
= 102 3309
spec 18 20 325
spec 3728 54 3729
refl 3725
law 3731
subst 3727 3646 1214 3730 3732
+ 3717 0
= 3734 3672
spec 26 0 325
spec 25 20 3736
spec 3735 54 3737
subst 3719 3725 3720 3733 3738
subst 3719 3720 3711 3724 3739
s 45
= 0 3718
+ 45 1
s 3743
+ 3717 1
s 3745
= 3746 152
add0 45
law 3748
refl 3744
law 3750
subst 3747 3743 45 3749 3751
addS 45 1
law 3753
subst 3719 3744 3741 3752 3754
refl 3716
law 3756
subst 3742 3716 3741 3755 3757
= 3713 152
spec 3728 0 3729
refl 3712
law 3761
subst 3759 28 45 3760 3762
subst 3715 3741 3716 3758 3763
subst 3715 3716 3711 3740 3764
subst 3714 3712 3711 3765 3762
+ 1168 8
= 3767 0
+ 54 124
= 3769 206
refl 3639
law 3771
subst 3770 28 45 3760 3772
= 3416 3389
spec 3424 20 3425
spec 3774 0 3775
subst 3768 3639 3711 3773 3776
= 3703 16
= 687 0
= 0 3431
= 3431 0
= 3437 152
refl 3649
law 3783
subst 3782 1637 20 1639 3784
addS 20 1
law 3786
subst 3781 3649 135 3785 3787
refl 3646
law 3789
subst 3780 3646 135 3788 3790
subst 3779 3646 1214 3730 3791
refl 136
law 3793
subst 3778 135 1214 3792 3794
subst 3710 3638 3711 3777 3795
subst 3710 3711 3712 3766 3796
subst 3704 28 8 3709 3797
mp 137 3702 3798
intro 3799
mp 3701 325 3800
intro 3801
gen 3802
mp 96 325 3803
intro 3804
dne 3805
intro 3806
gen 3807
gen 3808
mp 143 3697 3809
intro 3810
+ 2600 0
= 3812 122
imp 3813 83
all 3814
imp 3815 83
+ 693 0
= 3817 2600
imp 3818 83
all 3819
imp 3820 83
+ 2600 11
= 3822 122
spec 3819 11 325
+ 693 21
= 3825 3309
= 0 217
= 0 698
refl 383
law 3829
subst 3828 383 116 325 3830
refl 116
law 3832
subst 3827 116 383 3831 3833
+ 698 0
= 3825 3835
= 0 3390
refl 102
law 3838
subst 3837 102 20 325 3839
subst 3371 20 102 3840 3377
= 3825 0
+ 101 217
+ 8 3843
+ 0 3844
+ 383 102
+ 698 3390
= 0 3847
= 3847 0
+ 8 217
+ 3850 3309
+ 20 216
+ 8 116
+ 3852 3853
= 3854 0
+ 0 3843
+ 8 3856
spec 3674 0 3675
spec 35 3843 3858
+ 217 3309
+ 8 3860
+ 216 3853
+ 20 3862
= 3863 28
= 3862 0
+ 0 2600
+ 8 693
= 3867 11
+ 0 216
= 312 3869
spec 18 217 325
spec 3870 101 3871
refl 3866
law 3873
subst 3868 2600 3843 3872 3874
+ 378 11
+ 8 386
= 3876 3877
all 3878
spec 37 217 325
spec 3879 0 3880
spec 3207 101 3881
subst 3865 3866 3856 3875 3882
refl 3861
law 3884
subst 3864 3860 3856 3883 3885
+ 3852 0
+ 20 312
= 3887 3888
= 885 3671
all 3890
spec 26 8 325
spec 3891 217 3892
spec 3889 3309 3893
subst 3855 3861 3857 3886 3894
subst 3855 3857 3845 3859 3895
+ 3850 102
+ 3852 3390
= 3898 3887
refl 3897
law 3900
subst 3899 102 3309 3395 3901
+ 0 3390
= 3847 3903
spec 3870 8 3871
refl 3846
law 3906
subst 3904 383 3850 3905 3907
subst 3849 3897 3851 3902 3908
subst 3849 3851 3845 3896 3909
subst 3848 3846 3845 3910 3907
+ 3843 16
+ 116 216
+ 3913 3303
= 3914 0
+ 0 3850
+ 101 3916
+ 8 3852
+ 116 3918
= 3919 0
+ 101 3850
+ 0 3921
+ 116 3852
+ 8 3923
= 3924 11
+ 116 28
+ 20 117
= 3926 3927
spec 3405 8 3406
spec 3928 217 3929
refl 3922
law 3931
subst 3925 3921 3844 3930 3932
+ 116 11
+ 8 117
= 3934 3935
spec 3405 0 3406
spec 3936 3850 3937
subst 3920 3922 3845 3933 3938
+ 217 16
+ 101 3940
+ 216 3303
+ 116 3942
= 3943 117
= 3942 0
+ 0 383
+ 8 698
= 3947 11
refl 3946
law 3949
subst 3948 383 3850 3905 3950
spec 3207 8 3881
subst 3945 3946 3916 3951 3952
refl 3941
law 3954
subst 3944 3940 3916 3953 3955
+ 3913 0
+ 116 312
= 3957 3958
+ 383 0
= 3960 3402
all 3961
spec 26 101 325
spec 3962 217 3963
spec 3959 16 3964
subst 3915 3941 3917 3956 3965
subst 3915 3917 3845 3939 3966
+ 3843 11
+ 3913 21
= 3969 3957
refl 3968
law 3971
subst 3970 11 16 3634 3972
= 3825 910
refl 3822
law 3975
subst 3974 2600 3843 3872 3976
subst 3842 3968 3912 3973 3977
subst 3842 3912 3845 3967 3978
subst 3842 3845 3846 3911 3979
subst 3836 102 20 3841 3980
subst 3826 383 116 3834 3981
mp 3823 3824 3982
intro 3983
mp 3821 325 3984
intro 3985
gen 3986
mp 105 325 3987
intro 3988
dne 3989
mp 3816 325 3990
intro 3991
gen 3992
mp 120 325 3993
intro 3994
dne 3995
intro 3996
intro 3997
gen 3998
gen 3999
gen 4000
gen 4001
mp 134 3811 4002
intro 4003
= 117 20
imp 4005 83
all 4006
imp 4007 83
= 336 101
imp 4009 83
all 4010
imp 4011 83
= 3934 20
spec 4010 11 325
+ 217 21
= 4015 0
= 4015 16
= 0 116
= 0 451
refl 3390
law 4020
subst 4019 3390 101 325 4021
refl 101
law 4023
subst 4018 101 3390 4022 4024
+ 0 3853
+ 3390 0
+ 451 8
= 0 4028
= 4028 0
+ 3853 0
+ 20 217
+ 4032 8
= 4033 0
+ 8 3231
spec 35 116 3858
+ 20 383
= 4037 28
spec 3108 0 3109
refl 3935
law 4040
subst 4038 117 3231 4039 4041
+ 4032 0
+ 20 336
= 4043 4044
spec 3891 116 3892
spec 4045 0 4046
subst 4034 3935 4035 4042 4047
subst 4034 4035 4026 4036 4048
= 4028 16
spec 3108 8 3109
refl 4027
law 4052
subst 4050 3390 3853 4051 4053
subst 4030 4031 4026 4049 4054
subst 4029 4027 4026 4055 4053
+ 116 16
+ 217 3303
= 4058 0
+ 8 451
= 4060 11
refl 3903
law 4062
subst 4061 3390 3853 4051 4063
spec 3208 0 3209
spec 3404 8 4065
subst 4059 3903 4026 4064 4066
= 4015 336
refl 3934
law 4069
subst 4068 11 16 3634 4070
subst 4016 4057 4026 4067 4071
subst 4016 4026 4027 4056 4072
subst 4017 3390 101 4025 4073
subst 4016 102 20 3841 4074
mp 4013 4014 4075
intro 4076
mp 4012 325 4077
intro 4078
gen 4079
mp 105 325 4080
intro 4081
dne 4082
mp 4008 325 4083
intro 4084
gen 4085
mp 105 325 4086
intro 4087
dne 4088
intro 4089
intro 4090
gen 4091
gen 4092
gen 4093
mp 115 4004 4094
intro 4095
= 1430 0
spec 95 1 325
= 1637 0
subst 4099 8 0 325 1432
mp 4097 4098 4100
intro 4101
intro 4102
gen 4103
gen 4104
mp 100 4096 4105
intro 4106
= 3281 152
spec 89 54 325
= 0 9
subst 4110 152 206 3299 3595
subst 3286 206 152 4111 3283
mp 4108 4109 4112
intro 4113
gen 4114
mp 92 4107 4115
intro 4116
spec 84 0 325
mp 6 4118 3266
intro 4119
gen 4120
mp 87 4117 4121
intro 4122
* 198 8
= 4124 0
* 0 21
* 8 198
= 4127 0
* 0 20
+ 4129 64
* 8 101
* 8 20
+ 4131 4132
= 4133 0
+ 70 64
+ 3067 4132
= 4136 3069
spec 66 0 325
spec 65 8 4138
refl 4135
law 4140
subst 4137 64 59 4139 4141
+ 0 4132
= 4133 4143
spec 65 20 4138
refl 4130
law 4146
subst 4144 4129 70 4145 4147
subst 4134 4135 77 4142 4148
* 8 102
+ 4131 59
= 4150 4151
spec 74 0 325
spec 73 20 4153
spec 4152 8 4154
subst 4128 4130 77 4149 4155
* 198 0
* 0 198
= 4157 4158
spec 66 21 325
spec 4159 0 4160
subst 4125 4126 77 4156 4161
gen 4162
gen 4163
gen 4164
mp 81 4123 4165
intro 4166
* 20 3606
* 20 152
+ 69 4169
= 4168 4170
imp 72 4171
all 4172
* 8 2
* 8 1
+ 59 4175
= 4174 4176
ind 72
* 20 1430
= 4179 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4183 4184
* 20 1
= 0 4186
mul0 8
law 4188
refl 4175
law 4190
subst 4187 4175 1 4189 4191
refl 4182
law 4193
subst 4185 1 4175 4192 4194
= 0 4183
add0 59
law 4197
subst 4196 4182 59 4198 4194
subst 4181 4182 4176 4195 4199
= 4179 70
refl 4174
law 4202
subst 4201 2 0 1673 4203
subst 4180 59 4176 4200 4204
mp 4177 4178 4205
* 101 3620
= 4207 0
* 20 12
* 101 2239
= 4210 0
+ 68 20
* 101 21
+ 4213 101
= 4214 0
+ 71 20
* 101 20
+ 4217 3067
+ 4218 101
= 4219 0
+ 70 20
+ 69 4221
+ 3067 101
+ 4217 4223
+ 4217 0
= 4224 4225
* 101 9
= 0 4227
mulS 20 0
law 4229
refl 4169
law 4231
subst 4228 4169 4221 4230 4232
refl 4222
law 4234
subst 4226 4221 4169 4233 4235
+ 4218 0
+ 4217 3069
= 4237 4238
* 116 101
+ 4240 8
+ 4241 0
+ 4240 11
= 4242 4243
all 4244
spec 26 69 325
spec 4245 70 4246
spec 4239 20 4247
subst 4220 4222 4170 4236 4248
= 4214 3309
refl 4212
law 4251
subst 4250 68 71 325 4252
subst 4215 4216 4170 4249 4253
mulS 20 11
law 4255
subst 4211 4212 4170 4254 4256
* 101 0
= 4207 4258
addS 8 0
law 4260
refl 4168
law 4262
subst 4259 3606 12 4261 4263
subst 4208 4209 4170 4257 4264
intro 4265
gen 4266
mp 4173 4206 4267
gen 4268
gen 4269
mp 75 4167 4270
intro 4271
* 8 152
* 152 8
= 4273 4274
imp 65 4275
all 4276
* 0 1
= 4278 51
ind 65
= 4175 0
= 0 976
refl 51
law 4283
subst 4282 51 1 1461 4284
mul0 0
law 4286
subst 4281 1 51 4285 4287
mp 4279 4280 4288
* 20 9
= 4290 0
+ 59 8
+ 69 20
= 4293 0
+ 64 8
* 9 20
= 0 4296
spec 62 0 325
spec 61 8 4298
refl 4274
law 4300
subst 4297 4274 4295 4299 4301
= 4293 45
refl 4292
law 4304
subst 4303 59 64 325 4305
subst 4294 4295 4274 4302 4306
mulS 8 0
law 4308
subst 4291 4292 4274 4307 4309
intro 4310
gen 4311
mp 4277 4289 4312
gen 4313
mp 67 4272 4314
intro 4315
* 9 152
+ 4273 152
= 4317 4318
imp 61 4319
all 4320
* 152 1
+ 4278 1
= 4322 4323
ind 61
* 9 1
= 4326 0
+ 4175 1
= 0 4328
add0 4278
law 4330
refl 4323
law 4332
subst 4329 4323 4278 4331 4333
= 0 4175
refl 4278
law 4336
subst 4335 4278 1 4287 4337
subst 1835 4278 4323 4334 4338
mul0 152
law 4340
subst 4327 1 4323 4339 4341
mp 4324 4325 4342
* 135 9
= 4344 0
+ 58 9
* 135 8
+ 4347 135
= 4348 0
+ 60 9
+ 69 8
+ 4351 135
= 4352 0
+ 60 8
s 4354
+ 4351 20
s 4356
= 4357 0
+ 4292 0
s 4359
+ 4293 8
s 4361
= 4362 0
+ 4292 152
+ 4293 9
= 4365 3608
= 0 4290
refl 4273
law 4368
subst 4367 4273 4292 4309 4369
refl 4364
law 4371
subst 4366 4292 4273 4370 4372
= 0 4365
addS 4292 0
law 4375
subst 4374 4364 4360 4376 4372
subst 4363 4364 4318 4373 4377
= 4357 152
+ 4351 0
+ 4184 8
= 4380 4381
+ 4217 8
+ 4383 0
+ 4225 8
= 4384 4385
all 4386
spec 32 59 325
spec 4387 0 4388
spec 4382 8 4389
refl 4355
law 4391
subst 4379 4354 4359 4390 4392
subst 4358 4360 4318 4378 4393
addS 60 8
law 4395
subst 4353 4355 4318 4394 4396
= 4348 3612
refl 4346
law 4399
subst 4398 58 60 325 4400
subst 4349 4350 4318 4397 4401
mulS 9 0
law 4403
subst 4345 4346 4318 4402 4404
intro 4405
gen 4406
mp 4321 4343 4407
gen 4408
mp 63 4316 4409
intro 4410
* 54 152
= 4412 152
imp 56 4413
all 4414
* 54 1
= 4416 1
ind 56
mul0 54
law 4419
mp 4417 4418 4420
* 54 9
= 4422 0
= 2290 0
s 1152
s 2299
= 4426 0
s 55
s 966
= 4429 152
refl 4428
law 4431
subst 4430 55 0 325 4432
= 4426 152
add0 55
law 4435
refl 4425
law 4437
subst 4434 1152 55 4436 4438
subst 4427 4428 152 4433 4439
addS 55 1
law 4441
subst 4424 4425 152 4440 4442
mulS 54 0
law 4444
subst 4423 1154 152 4443 4445
intro 4446
gen 4447
mp 4415 4421 4448
mp 57 4411 4449
intro 4450
* 1 152
= 4452 1
imp 52 4453
all 4454
* 1 1
= 4456 1
ind 52
mul0 1
law 4459
mp 4457 4458 4460
* 1 9
= 4462 0
= 2362 0
add0 51
law 4465
subst 4464 51 1 325 4466
mulS 1 0
law 4468
subst 4463 1334 1 4467 4469
intro 4470
gen 4471
mp 4455 4461 4472
mp 53 4451 4473
intro 4474
= 102 28
= 101 20
imp 4476 4477
= 117 11
imp 4479 1610
all 4480
spec 43 20 325
spec 4481 8 4482
spec 4478 0 4483
= 3717 0
spec 17 8 3282
subst 4485 16 11 4486 325
subst 1190 45 11 4487 3760
mp 39 4484 4488
intro 4489
gen 4490
gen 4491
gen 4492
mp 50 4475 4493
intro 4494
+ 20 152
= 4496 3606
imp 4497 40
imp 41 4498
all 4499
= 1430 2
imp 4501 93
ind 41
subst 4099 2 0 1673 325
subst 197 1430 0 4504 3625
intro 4505
mp 4502 4503 4506
= 3712 12
inj 28 11
law 4509
+ 101 9
= 4511 0
subst 4512 3606 12 4261 325
= 0 4511
addS 20 0
law 4515
refl 4496
law 4517
subst 4514 4496 3712 4516 4518
subst 3715 4496 12 4513 4519
mp 4508 4510 4520
mp 39 325 4521
intro 4522
intro 4523
gen 4524
mp 4500 4507 4525
gen 4526
gen 4527
mp 44 4495 4528
intro 4529
+ 101 21
= 4531 0
+ 198 8
= 4533 0
+ 3303 0
+ 3304 0
+ 20 102
= 4536 4537
spec 3891 20 3892
spec 4538 0 4539
= 4533 16
spec 3728 8 3729
refl 22
law 4543
subst 4541 21 3303 4542 4544
subst 4534 4535 34 4540 4545
= 0 4533
+ 198 0
+ 101 28
= 4548 4549
= 4027 3934
all 4551
spec 26 20 325
spec 4552 8 4553
spec 4550 0 4554
subst 4547 22 23 4555 4544
subst 4532 22 34 4546 4556
gen 4557
gen 4558
gen 4559
mp 38 4530 4560
intro 4561
+ 20 16
= 0 2720
spec 4552 0 4553
spec 3890 8 4565
refl 29
law 4567
subst 4564 29 4563 4566 4568
= 4531 102
refl 23
law 4571
subst 4570 11 16 3634 4572
subst 4532 4563 29 4569 4573
subst 4534 23 29 4574 4555
gen 4575
gen 4576
gen 4577
mp 33 4562 4578
intro 4579
+ 21 152
+ 20 3606
= 4581 4582
imp 24 4583
all 4584
+ 11 1
+ 8 2
= 4586 4587
ind 24
+ 21 1
= 4590 0
= 21 28
= 0 1430
refl 2
law 4594
subst 4593 2 0 1673 4595
refl 11
law 4597
subst 4592 0 2 4596 4598
add0 11
law 4600
subst 4591 11 4587 4599 4601
mp 4588 4589 4602
+ 198 9
= 4604 0
s 22
s 4533
= 4607 0
s 23
s 4531
= 4610 0
+ 20 12
+ 101 2239
= 4613 102
= 0 3620
subst 4615 3606 12 4261 3681
refl 4612
law 4617
subst 4614 12 3606 4616 4618
= 0 4613
addS 20 11
law 4621
subst 4620 4612 4609 4622 4618
subst 4611 4612 4582 4619 4623
= 4607 152
refl 4606
law 4626
subst 4625 22 23 325 4627
subst 4608 4609 4582 4624 4628
addS 21 0
law 4630
subst 4605 4606 4582 4629 4631
intro 4632
gen 4633
mp 4585 4603 4634
gen 4635
gen 4636
mp 27 4580 4637
intro 4638
+ 152 8
= 3606 4640
imp 17 4641
all 4642
= 2 5
ind 17
= 0 1424
refl 5
law 4647
subst 4646 5 0 3266 4648
subst 4097 0 5 4649 1673
mp 4644 4645 4650
s 16
+ 9 20
= 0 4653
spec 14 0 325
spec 13 8 4655
refl 4640
law 4657
subst 4654 4640 4652 4656 4658
= 2239 152
subst 4660 11 16 325 2464
subst 2293 4652 4640 4659 4661
subst 3621 12 4640 4662 4261
intro 4663
gen 4664
mp 4643 4651 4665
gen 4666
mp 19 4639 4667
intro 4668
+ 9 152
s 3606
= 4670 4671
imp 13 4672
all 4673
+ 152 1
= 4675 3287
ind 13
+ 9 1
= 4678 0
subst 3573 0 2 4596 3595
add0 152
law 4681
subst 4679 152 3287 4680 4682
mp 4676 4677 4683
+ 135 9
= 4685 0
s 10
s 2288
= 4688 0
s 12
s 2239
= 4691 152
refl 4690
law 4693
subst 4692 12 3606 4616 4694
= 4688 152
refl 4687
law 4697
subst 4696 10 12 325 4698
subst 4689 4690 4671 4695 4699
addS 9 0
law 4701
subst 4686 4687 4671 4700 4702
intro 4703
gen 4704
mp 4674 4684 4705
gen 4706
mp 15 4669 4707
intro 4708
+ 1 152
= 4710 152
imp 6 4711
all 4712
ind 6
mp 1225 4714 1438
+ 1 9
= 4716 0
s 5
s 1424
= 4719 152
refl 4718
law 4721
subst 4720 5 0 325 4722
addS 1 0
law 4724
subst 4717 4718 152 4723 4725
intro 4726
gen 4727
mp 4713 4715 4728
mp 7 4709 4729
intro 4730
gen 1673
mp 4 4731 4732"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 7 result1
    (link Peanis.Theory.pa target part1.rest 3 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → ((n2 + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n6 : Nat, (((n0 + n6) = n2) → False)) → False) → (((((((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((n5 = (n0 + n6)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n2 + n6) = n5) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((n5 = (n2 + n6)) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((n5 = (n2 + n6)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((n5 = (n0 + n6)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n2 + n6) = n5) → False)) → False) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (n3 = 0))) → ((((∃ n6 : Nat, ((n2 + n6) = n1)) → ((n2 + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n2)) → (n4 = 0))) → ((∃ n6 : Nat, ((n0 + n6) = n2)) → ((((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (n5 = (n0 + n6)))) ∧ (∃ n6 : Nat, ((n2 + n6) = n5))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (n5 = (n2 + n6))))) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (n5 = (n2 + n6)))) → ((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (n5 = (n0 + n6)))) ∧ (∃ n6 : Nat, ((n2 + n6) = n5)))))))))))))) :=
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
