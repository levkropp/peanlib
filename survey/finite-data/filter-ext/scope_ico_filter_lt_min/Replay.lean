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
  peanis_table% "v n7
v n0
+ 0 1
v n6
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
+ 3 9
v n5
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
= 29 11
imp 28 30
+ 11 1
= 32 3
imp 33 5
all 34
imp 35 5
v n4
= 29 37
imp 36 38
imp 39 5
imp 31 40
imp 41 5
v n2
= 2 43
imp 44 5
all 45
imp 46 5
+ 3 43
= 48 29
imp 47 49
+ 43 1
= 51 0
imp 52 5
all 53
imp 54 5
= 43 19
imp 55 56
imp 57 5
imp 50 58
imp 59 5
s 29
+ 61 1
= 62 11
imp 63 5
all 64
imp 65 5
= 29 2
imp 67 5
imp 66 68
imp 69 5
imp 70 5
all 71
imp 72 5
imp 66 5
imp 73 74
imp 75 5
= 62 37
imp 77 5
all 78
imp 79 5
imp 80 68
imp 81 5
imp 82 5
all 83
imp 84 5
imp 76 85
imp 85 76
imp 87 5
imp 86 88
imp 89 5
imp 60 90
imp 42 91
imp 24 92
all 93
all 94
all 95
all 96
all 97
all 98
all 99"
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
= 0 20
imp 106 308
= 0 8
imp 179 310
imp 311 83
imp 309 312
imp 313 83
imp 314 311
all 315
all 316
all 317
imp 314 309
all 319
all 320
all 321
= 8 101
imp 121 323
= 8 20
imp 253 325
imp 326 83
imp 324 327
imp 328 83
= 10 116
imp 330 83
all 331
imp 332 83
imp 333 299
imp 334 83
imp 192 335
imp 335 192
imp 337 83
imp 336 338
imp 339 83
imp 329 340
all 341
all 342
all 343
all 344
v n7
+ 346 0
= 8 347
imp 348 83
imp 333 349
imp 350 83
imp 351 83
all 352
imp 353 83
= 10 217
imp 355 83
all 356
imp 357 83
imp 358 349
imp 359 83
imp 360 83
all 361
imp 362 83
imp 358 83
imp 363 364
imp 365 83
imp 354 366
imp 366 354
hyp
= 347 8
imp 370 83
all 371
imp 372 83
= 347 20
imp 374 83
all 375
imp 376 83
+ 216 20
= 378 8
imp 377 379
= 28 346
imp 381 83
all 382
imp 383 83
= 20 1
imp 384 385
imp 386 83
imp 380 387
imp 388 83
v n8
+ 390 0
= 391 101
imp 392 83
all 393
imp 394 83
+ 346 101
= 396 20
imp 395 397
= 102 390
imp 399 83
all 400
imp 401 83
= 101 1
imp 402 403
imp 404 83
imp 398 405
imp 406 83
= 391 8
imp 408 83
all 409
imp 410 83
= 8 391
imp 412 83
imp 358 413
imp 414 83
imp 415 83
all 416
imp 417 83
imp 266 418
imp 411 419
imp 407 420
v n9
+ 422 0
= 423 116
imp 424 83
all 425
imp 426 83
+ 390 8
= 428 101
imp 427 429
= 117 422
imp 431 83
all 432
imp 433 83
imp 434 254
imp 435 83
imp 430 436
imp 437 83
= 423 8
imp 439 83
all 440
imp 441 83
= 8 423
imp 443 83
imp 266 444
imp 445 83
imp 446 83
all 447
imp 448 83
imp 333 449
imp 442 450
imp 438 451
all 452
v n10
+ 454 0
= 455 101
imp 456 83
all 457
imp 458 83
+ 422 8
= 460 20
imp 459 461
= 102 454
imp 463 83
all 464
imp 465 83
imp 466 254
imp 467 83
imp 462 468
imp 469 83
= 455 8
imp 471 83
all 472
imp 473 83
= 8 455
imp 475 83
imp 266 476
imp 477 83
imp 478 83
all 479
imp 480 83
imp 266 481
imp 474 482
imp 470 483
all 484
all 485
spec 279 216 369
spec 486 8 487
spec 453 20 488
spec 421 0 489
mp 389 490 369
= 10 216
imp 492 83
all 493
imp 494 83
imp 495 83
imp 373 496
= 347 216
imp 498 83
all 499
imp 500 83
+ 216 101
= 502 217
imp 501 503
+ 216 0
= 505 346
imp 506 83
all 507
imp 508 83
imp 509 403
imp 510 83
imp 504 511
imp 512 83
= 391 346
imp 514 83
all 515
imp 516 83
+ 346 116
= 518 216
imp 517 519
= 347 390
imp 521 83
all 522
imp 523 83
= 116 1
imp 524 525
imp 526 83
imp 520 527
imp 528 83
imp 495 413
imp 530 83
imp 531 83
all 532
imp 533 83
= 10 346
imp 535 83
all 536
imp 537 83
imp 538 83
imp 411 539
imp 540 83
imp 534 541
imp 529 542
= 423 390
imp 544 83
all 545
imp 546 83
= 428 346
imp 547 548
= 391 422
imp 550 83
all 551
imp 552 83
imp 553 254
imp 554 83
imp 549 555
imp 556 83
= 10 390
imp 558 83
all 559
imp 560 83
imp 561 83
imp 442 562
imp 563 83
imp 449 564
imp 557 565
all 566
imp 474 299
imp 568 83
imp 481 569
imp 470 570
all 571
all 572
spec 306 216 369
spec 573 217 574
spec 567 101 575
spec 543 0 576
mp 513 577 369
mp 363 578 369
mp 373 369 369
intro 580
intro 581
mp 497 579 582
intro 583
dne 584
mp 373 491 585
imp 495 364
imp 587 83
imp 192 588
imp 588 192
imp 590 83
imp 589 591
= 505 217
imp 593 83
all 594
imp 595 83
= 8 217
imp 596 597
+ 217 0
= 599 216
imp 600 83
all 601
imp 602 83
= 8 116
imp 603 604
imp 605 83
imp 598 606
imp 607 83
= 20 216
imp 501 609
= 20 217
imp 509 611
imp 612 83
imp 610 613
imp 614 83
imp 538 496
imp 616 83
imp 266 617
imp 617 266
imp 619 83
imp 618 620
imp 621 83
imp 615 622
= 8 346
imp 517 624
= 8 216
imp 524 626
imp 627 83
imp 625 628
imp 629 83
imp 561 539
imp 631 83
imp 192 632
imp 632 192
imp 634 83
imp 633 635
imp 636 83
imp 630 637
all 638
= 423 101
imp 640 83
all 641
imp 642 83
= 8 390
imp 643 644
= 102 422
imp 646 83
all 647
imp 648 83
imp 649 325
imp 650 83
imp 645 651
imp 652 83
= 10 422
imp 654 83
all 655
imp 656 83
imp 657 299
imp 658 83
imp 192 659
imp 659 192
imp 661 83
imp 660 662
imp 663 83
imp 653 664
all 665
all 666
spec 344 217 369
spec 667 116 668
spec 639 8 669
spec 623 0 670
mp 608 671 369
mp 590 369 369
intro 673
intro 674
mp 592 672 675
intro 676
dne 677
mp 495 369 369
intro 679
intro 680
mp 497 579 681
intro 682
dne 683
mp 495 369 684
mp 358 685 369
intro 686
mp 588 678 687
mp 192 586 688
intro 689
mp 358 369 369
intro 691
intro 692
mp 365 369 693
intro 694
dne 695
mp 358 690 696
intro 697
mp 363 369 369
intro 699
intro 700
mp 365 369 701
intro 702
dne 703
mp 363 698 704
intro 705
mp 366 706 369
intro 707
mp 368 369 708
imp 538 534
imp 411 710
imp 529 711
imp 561 449
imp 442 713
imp 557 714
all 715
spec 486 217 487
spec 716 101 717
spec 712 0 718
mp 513 719 369
imp 192 83
imp 373 721
imp 411 299
imp 723 83
imp 418 724
imp 407 725
imp 333 83
imp 442 727
imp 728 83
imp 449 729
imp 438 730
all 731
spec 573 8 574
spec 732 20 733
spec 726 0 734
mp 389 735 369
mp 354 736 369
mp 722 737 582
intro 738
dne 739
mp 373 720 740
mp 495 741 369
mp 363 369 742
mp 358 743 369
intro 744
intro 745
mp 587 369 693
intro 747
dne 748
mp 358 746 749
intro 750
mp 587 369 681
intro 752
dne 753
mp 495 751 754
intro 755
mp 588 756 369
intro 757
mp 589 369 369
intro 759
intro 760
mp 592 672 761
intro 762
dne 763
mp 192 369 369
intro 765
intro 766
mp 722 737 767
intro 768
dne 769
mp 192 764 770
mp 588 758 771
intro 772
mp 367 709 773
intro 774
intro 775
intro 776
intro 777
gen 778
gen 779
gen 780
gen 781
gen 782
gen 783
gen 784
intro 785
imp 121 83
= 136 116
imp 788 83
all 789
imp 790 83
imp 262 171
imp 791 792
s 101
+ 794 0
= 795 20
imp 796 83
all 797
imp 798 83
= 795 8
imp 800 83
all 801
imp 802 83
imp 97 803
imp 799 804
all 805
spec 114 152 369
spec 806 20 807
spec 793 101 808
mp 266 809 369
= 795 116
imp 811 83
all 812
imp 813 83
= 102 794
imp 815 83
all 816
imp 817 83
s 116
= 117 819
imp 820 83
all 821
imp 822 83
+ 819 0
= 824 8
imp 825 83
all 826
imp 827 83
imp 828 262
imp 823 829
= 599 20
imp 831 83
all 832
imp 833 83
= 599 8
imp 835 83
all 836
imp 837 83
imp 97 838
imp 834 839
all 840
spec 114 20 369
spec 841 135 842
spec 830 101 843
spec 91 20 369
mp 818 844 845
imp 838 83
imp 847 358
spec 194 101 369
spec 848 20 849
mp 787 850 369
mp 814 846 851
mp 253 810 852
mp 333 369 853
mp 266 854 369
intro 855
intro 856
subst 171 8 20 369 369
mp 266 857 858
intro 859
mp 336 369 860
refl 8
law 862
subst 308 8 20 369 863
mp 266 369 369
intro 865
intro 866
mp 334 369 867
intro 868
dne 869
subst 171 20 8 864 870
intro 871
mp 337 861 872
intro 873
intro 874
= 599 116
imp 876 83
all 877
imp 878 83
= 0 116
imp 879 880
= 117 217
imp 882 83
all 883
imp 884 83
= 0 101
imp 885 886
imp 887 83
imp 881 888
imp 889 83
imp 890 887
= 505 20
imp 892 83
all 893
imp 894 83
= 0 217
imp 895 896
= 28 216
imp 898 83
all 899
imp 900 83
imp 901 310
imp 902 83
imp 897 903
imp 904 83
imp 905 902
all 906
spec 317 101 369
spec 907 20 908
spec 891 8 909
mp 329 910 369
mp 253 911 852
mp 325 875 912
mp 340 369 913
intro 914
mp 333 369 369
= 136 217
imp 917 83
all 918
imp 919 83
imp 838 171
imp 920 921
spec 806 101 807
spec 922 20 923
mp 333 924 369
mp 121 925 369
mp 266 916 926
intro 927
intro 928
subst 171 8 101 369 369
mp 333 929 930
intro 931
mp 336 369 932
subst 308 8 101 369 863
intro 916
intro 935
mp 334 369 936
intro 937
dne 938
subst 171 101 8 934 939
intro 940
mp 337 933 941
intro 942
intro 943
imp 890 881
imp 905 897
all 946
spec 321 101 369
spec 947 20 948
spec 945 8 949
mp 329 950 369
mp 121 951 369
mp 323 944 952
mp 340 369 953
intro 954
mp 787 915 955
intro 956
dne 957
intro 958
gen 959
gen 960
gen 961
gen 962
mp 345 786 963
intro 964
mp 309 369 369
intro 966
intro 967
mp 313 369 968
intro 969
dne 970
mp 106 971 369
intro 972
intro 973
gen 974
gen 975
gen 976
mp 322 965 977
intro 978
mp 311 369 369
intro 980
intro 981
mp 313 369 982
intro 983
dne 984
mp 179 985 369
intro 986
intro 987
gen 988
gen 989
gen 990
mp 318 979 991
intro 992
imp 791 83
imp 834 994
imp 995 83
imp 885 83
= 122 101
= 505 8
imp 999 83
all 1000
imp 1001 83
subst 308 8 117 369 863
+ 216 8
= 505 1004
imp 1005 83
all 1006
imp 1007 83
spec 289 116 369
spec 1008 0 1009
subst 1002 117 8 1003 1010
mp 834 369 1011
+ 216 116
= 10 1013
imp 1014 83
all 1015
imp 1016 83
s 378
+ 1018 0
= 1019 1004
imp 1020 83
all 1021
imp 1022 83
imp 171 1023
+ 346 20
s 1025
+ 1026 0
+ 346 8
= 1027 1028
imp 1029 83
all 1030
imp 1031 83
imp 171 1032
all 1033
spec 293 116 369
spec 1034 0 1035
spec 1024 20 1036
mp 266 1037 369
subst 1017 117 8 1003 1038
subst 803 122 101 369 1039
mp 791 1012 1040
intro 1041
intro 1042
imp 879 998
imp 885 385
imp 1045 83
imp 1044 1046
imp 1047 83
imp 596 876
imp 603 150
imp 1050 83
imp 1049 1051
imp 1052 83
imp 1053 1049
= 11 217
imp 901 1055
imp 895 150
imp 1057 83
imp 1056 1058
imp 1059 83
imp 1060 1056
all 1061
spec 187 101 369
spec 1062 116 1063
spec 1054 20 1064
mp 1048 1065 369
s 217
+ 1067 0
= 1068 116
imp 1069 83
all 1070
imp 1071 83
= 599 1067
imp 1073 83
all 1074
imp 1075 83
s 216
= 505 1077
imp 1078 83
all 1079
imp 1080 83
+ 1077 0
= 1082 8
imp 1083 83
all 1084
imp 1085 83
imp 1086 1002
imp 1081 1087
imp 97 373
imp 377 1089
all 1090
spec 114 116 369
spec 1091 819 1092
spec 1088 101 1093
spec 91 116 369
mp 1076 1094 1095
spec 848 116 849
mp 997 1097 369
mp 1072 1096 1098
mp 879 1066 1099
mp 998 1043 1100
mp 996 369 1101
intro 1102
spec 148 0 369
= 10 1
imp 1105 83
all 1106
imp 1107 83
= 136 1
imp 1109 83
all 1110
imp 1111 83
imp 86 171
imp 1112 1113
spec 806 1 807
spec 1114 0 1115
imp 1053 1050
imp 1060 1057
all 1118
spec 297 101 369
spec 1119 116 1120
spec 1117 20 1121
mp 1048 1122 369
mp 885 1123 369
subst 171 20 1 1124 369
mp 1108 1116 1125
spec 86 0 369
mp 86 1126 1127
mp 147 1104 1128
intro 1129
dne 1130
mp 996 369 1131
intro 1132
mp 997 1103 1133
intro 1134
dne 1135
intro 1136
mp 267 369 369
intro 1138
intro 1139
mp 269 369 1140
intro 1141
dne 1142
mp 267 1137 1143
intro 1144
mp 269 369 867
intro 1146
dne 1147
mp 266 1145 1148
mp 996 369 1149
intro 1150
gen 1151
mp 272 369 1152
intro 1153
dne 1154
intro 1155
intro 1156
gen 1157
gen 1158
gen 1159
gen 1160
mp 307 993 1161
intro 1162
mp 181 369 369
intro 1164
intro 1165
mp 183 369 1166
intro 1167
dne 1168
mp 106 1169 369
intro 1170
intro 1171
gen 1172
gen 1173
gen 1174
mp 298 1163 1175
intro 1176
+ 124 0
= 1178 198
imp 1179 83
all 1180
imp 1181 83
imp 1182 83
= 123 8
imp 1184 83
all 1185
imp 1186 83
imp 1187 83
= 10 122
imp 1189 83
all 1190
imp 1191 83
imp 1188 1192
spec 194 28 369
spec 1193 21 1194
+ 8 198
s 1196
+ 1197 0
= 1198 1196
imp 1199 83
all 1200
imp 1201 83
+ 0 21
spec 148 1203 369
+ 135 124
+ 1205 0
= 1206 1196
imp 1207 83
all 1208
imp 1209 83
= 1198 1205
imp 1211 83
all 1212
imp 1213 83
+ 20 220
s 1215
+ 1216 0
+ 794 122
= 1217 1218
imp 1219 83
all 1220
imp 1221 83
+ 1218 0
= 1223 8
imp 1224 83
all 1225
imp 1226 83
= 1217 8
imp 1228 83
all 1229
imp 1230 83
imp 1227 1231
imp 1222 1232
+ 217 116
+ 101 1234
s 1235
+ 1236 0
= 1237 20
imp 1238 83
all 1239
imp 1240 83
= 1237 8
imp 1242 83
all 1243
imp 1244 83
imp 97 1245
imp 1241 1246
all 1247
+ 9 28
s 1203
spec 114 1250 369
spec 1248 1249 1251
spec 1233 1203 1252
+ 1250 1
= 1254 1249
spec 1212 1 369
+ 1197 1
= 1257 0
* 54 8
* 54 20
+ 1260 54
+ 1259 1261
+ 55 1262
= 0 1205
= 1205 0
+ 209 54
+ 1259 1266
+ 51 1267
* 1 8
+ 1260 1
+ 1269 1270
+ 55 1271
+ 1268 1272
+ 1267 1271
= 1274 1262
+ 1 54
= 1276 54
* 1 101
+ 1278 54
+ 1260 1279
* 54 101
+ 1281 1
+ 209 1282
+ 1280 1283
+ 1281 54
+ 1260 1285
= 1284 1286
+ 51 1280
+ 55 1283
+ 1288 1289
+ 55 1286
= 1290 1291
imp 1287 1292
imp 1277 1293
* 1 116
+ 1295 54
+ 1281 1296
* 54 116
+ 1298 1
+ 1278 1299
+ 1297 1300
= 1301 8
+ 51 1297
+ 55 1300
+ 1303 1304
+ 55 8
= 1305 1306
imp 1302 1307
imp 1277 1308
all 1309
= 1276 20
* 1 217
+ 1312 54
+ 1298 1313
* 54 217
+ 1315 1
+ 1295 1316
+ 1314 1317
= 1318 8
+ 51 1314
+ 55 1317
+ 1320 1321
= 1322 227
imp 1319 1323
imp 1311 1324
all 1325
all 1326
* 1 216
+ 1328 54
+ 1315 1329
+ 1330 101
= 1331 8
+ 51 1330
+ 55 101
+ 1333 1334
= 1335 227
imp 1332 1336
imp 1311 1337
all 1338
all 1339
all 1340
+ 51 116
+ 1342 1334
= 1343 227
imp 221 1344
imp 1311 1345
all 1346
all 1347
all 1348
all 1349
+ 1 217
= 1351 20
+ 1342 225
= 1353 227
imp 221 1354
imp 1352 1355
all 1356
all 1357
all 1358
all 1359
all 1360
spec 236 1 369
spec 1361 54 1362
spec 1350 1267 1363
spec 1341 1271 1364
spec 1327 54 1365
spec 1310 1262 1366
spec 1294 0 1367
spec 6 54 369
mp 1277 1368 1369
+ 1266 1270
= 1371 1261
+ 54 1
= 1373 54
+ 1279 1282
= 1375 1285
+ 55 1279
+ 51 1282
+ 1377 1378
+ 55 1285
= 1379 1380
imp 1376 1381
imp 1374 1382
+ 1296 1299
= 1384 8
+ 55 1296
+ 51 1299
+ 1386 1387
= 1388 1306
imp 1385 1389
imp 1374 1390
all 1391
= 1373 20
+ 1313 1316
= 1394 8
+ 55 1313
+ 51 1316
+ 1396 1397
= 1398 227
imp 1395 1399
imp 1393 1400
all 1401
all 1402
+ 1329 101
= 1404 8
+ 55 1329
+ 51 101
+ 1406 1407
= 1408 227
imp 1405 1409
imp 1393 1410
all 1411
all 1412
all 1413
+ 55 116
+ 1415 1407
= 1416 227
imp 221 1417
imp 1393 1418
all 1419
all 1420
all 1421
all 1422
+ 54 217
= 1424 20
+ 1415 225
= 1426 227
imp 221 1427
imp 1425 1428
all 1429
all 1430
all 1431
all 1432
all 1433
spec 236 54 369
spec 1434 1 1435
spec 1423 1266 1436
spec 1414 1270 1437
spec 1403 54 1438
spec 1392 1261 1439
spec 1383 8 1440
spec 3 54 369
mp 1374 1441 1442
+ 51 54
+ 55 1
+ 1444 1445
+ 55 54
= 1446 1447
imp 1374 1448
imp 1277 1449
= 1373 8
= 1446 1306
imp 1451 1452
imp 1277 1453
all 1454
= 1446 227
imp 1451 1456
imp 1311 1457
all 1458
all 1459
+ 54 101
= 1461 8
+ 1444 1334
= 1463 227
imp 1462 1464
imp 1311 1465
all 1466
all 1467
all 1468
spec 1350 54 1363
spec 1469 1 1470
spec 1460 54 1471
spec 1455 54 1472
spec 1450 20 1473
mp 1277 1474 1369
mp 1374 1475 1442
mp 1372 1443 1476
mp 1275 1370 1477
= 28 1272
= 9 1268
+ 1269 1280
= 135 1481
= 124 0
+ 1481 0
= 1205 1484
imp 1483 1485
imp 1482 1486
= 794 8
= 122 0
= 1218 11
imp 1489 1490
imp 1488 1491
all 1492
= 819 8
+ 819 20
= 1495 11
imp 197 1496
imp 1494 1497
all 1498
all 1499
spec 204 9 369
spec 1500 28 1501
spec 1493 1268 1502
spec 1487 1272 1503
= 135 0
+ 54 8
+ 54 20
= 1507 0
+ 1269 1266
+ 51 1509
+ 209 1
+ 1259 1511
+ 51 1512
+ 1510 1513
+ 1509 1512
= 1515 1267
+ 1 1
= 1517 1
+ 209 1279
+ 1278 1
+ 1260 1520
+ 1519 1521
= 1522 1280
+ 51 1519
+ 51 1521
+ 1524 1525
= 1526 1288
imp 1523 1527
imp 1518 1528
+ 1278 1296
+ 1295 1
+ 1281 1531
+ 1530 1532
= 1533 8
+ 51 1530
+ 51 1532
+ 1535 1536
+ 51 8
= 1537 1538
imp 1534 1539
imp 1518 1540
all 1541
= 1517 20
+ 1295 1313
+ 1312 1
+ 1298 1545
+ 1544 1546
= 1547 8
+ 51 1544
+ 51 1546
+ 1549 1550
= 1551 227
imp 1548 1552
imp 1543 1553
all 1554
all 1555
+ 1312 1329
+ 1557 101
= 1558 8
+ 51 1557
+ 1560 1407
= 1561 227
imp 1559 1562
imp 1543 1563
all 1564
all 1565
all 1566
+ 1342 1407
= 1568 227
imp 221 1569
imp 1543 1570
all 1571
all 1572
all 1573
all 1574
spec 1361 1 1362
spec 1575 1509 1576
spec 1567 1512 1577
spec 1556 1 1578
spec 1542 1267 1579
spec 1529 0 1580
spec 3 1 369
mp 1518 1581 1582
+ 1266 1511
= 1584 1266
+ 1279 1520
= 1586 1279
+ 51 1279
+ 55 1520
+ 1588 1589
= 1590 1377
imp 1587 1591
imp 1277 1592
+ 1296 1531
= 1594 8
+ 51 1296
+ 55 1531
+ 1596 1597
= 1598 1306
imp 1595 1599
imp 1277 1600
all 1601
+ 1313 1545
= 1603 8
+ 51 1313
+ 55 1545
+ 1605 1606
= 1607 227
imp 1604 1608
imp 1311 1609
all 1610
all 1611
+ 51 1329
+ 1613 1334
= 1614 227
imp 1405 1615
imp 1311 1616
all 1617
all 1618
all 1619
spec 1350 1266 1363
spec 1620 1511 1621
spec 1612 54 1622
spec 1602 1266 1623
spec 1593 8 1624
mp 1277 1625 1369
+ 51 1
+ 1444 1627
= 1628 1444
imp 1374 1629
imp 1518 1630
= 1628 1538
imp 1451 1632
imp 1518 1633
all 1634
= 1628 227
imp 1451 1636
imp 1543 1637
all 1638
all 1639
+ 1444 1407
= 1641 227
imp 1462 1642
imp 1543 1643
all 1644
all 1645
all 1646
spec 1575 54 1576
spec 1647 1 1648
spec 1640 1 1649
spec 1635 54 1650
spec 1631 20 1651
mp 1518 1652 1582
mp 1374 1653 1442
mp 1585 1626 1654
mp 1516 1583 1655
= 8 1513
= 54 1510
+ 1269 1519
= 54 1659
+ 1659 0
= 1507 1661
imp 197 1662
imp 1660 1663
= 54 8
= 101 0
= 1461 11
imp 1666 1667
imp 1665 1668
all 1669
= 1507 11
imp 197 1671
imp 1665 1672
all 1673
all 1674
spec 204 54 369
spec 1675 8 1676
spec 1670 1510 1677
spec 1664 1513 1678
= 54 1509
= 54 0
+ 1269 0
= 54 1682
imp 1681 1683
spec 214 0 369
spec 213 54 1685
spec 1684 1509 1686
= 54 1266
= 54 210
imp 1681 1689
+ 1278 0
= 8 1691
imp 93 1692
all 1693
spec 214 8 369
spec 1694 54 1695
spec 1690 1266 1696
= 54 54
= 54 1691
imp 1681 1699
+ 1295 0
= 8 1701
imp 93 1702
all 1703
spec 214 20 369
spec 1704 54 1705
spec 1700 54 1706
refl 54
law 1708
mp 1698 1707 1709
mp 1688 1697 1710
mp 1680 1687 1711
mp 1658 1679 1712
+ 1269 1521
= 0 1714
= 1714 0
+ 1 8
spec 6 8 369
+ 1 1512
+ 1 1521
= 1720 5
= 1521 0
+ 8 1
add0 8
law 1724
+ 8 1511
+ 20 1520
= 1727 28
= 1520 0
add0 1
law 1730
= 1520 2
spec 52 20 369
refl 1511
law 1734
subst 1732 209 1 1733 1735
subst 1729 1517 1 1731 1736
refl 1726
law 1738
subst 1728 1511 1 1737 1739
+ 0 1520
= 1521 1741
spec 56 8 369
refl 1512
law 1744
subst 1742 1259 8 1743 1745
subst 1722 1726 1723 1740 1746
subst 1722 1723 8 1725 1747
refl 1719
law 1749
subst 1721 1512 8 1748 1750
+ 0 1521
= 1714 1752
spec 52 0 369
refl 1513
law 1755
subst 1753 51 1 1754 1756
subst 1716 1719 1717 1751 1757
subst 1716 1717 8 1718 1758
subst 1715 1513 8 1759 1756
mp 1657 1713 1760
subst 1508 1514 1268 1656 1761
spec 207 8 369
subst 1505 1506 1268 1762 1763
mp 1480 1504 1764
+ 51 1271
+ 1269 1511
+ 55 1767
+ 1766 1768
+ 1271 1767
= 1770 1271
+ 209 1520
+ 1283 1772
= 1773 1283
+ 51 1283
+ 55 1772
+ 1775 1776
= 1777 1289
imp 1774 1778
imp 1277 1779
+ 1278 1531
+ 1300 1781
= 1782 8
+ 51 1300
+ 55 1781
+ 1784 1785
= 1786 1306
imp 1783 1787
imp 1277 1788
all 1789
+ 1295 1545
+ 1317 1791
= 1792 8
+ 51 1317
+ 55 1791
+ 1794 1795
= 1796 227
imp 1793 1797
imp 1311 1798
all 1799
all 1800
* 54 216
+ 1802 1
+ 1312 1803
+ 1804 101
= 1805 8
+ 51 1804
+ 1807 1334
= 1808 227
imp 1806 1809
imp 1311 1810
all 1811
all 1812
all 1813
spec 1350 1271 1363
spec 1814 1767 1815
spec 1801 54 1816
spec 1790 1271 1817
spec 1780 0 1818
mp 1277 1819 1369
+ 1270 1511
= 1821 1270
+ 1282 1520
= 1823 1282
+ 51 1520
+ 1378 1825
= 1826 1378
imp 1824 1827
imp 1518 1828
+ 1299 1531
= 1830 8
+ 51 1531
+ 1387 1832
= 1833 1538
imp 1831 1834
imp 1518 1835
all 1836
+ 1316 1545
= 1838 8
+ 51 1545
+ 1397 1840
= 1841 227
imp 1839 1842
imp 1543 1843
all 1844
all 1845
+ 1803 101
= 1847 8
+ 51 1803
+ 1849 1407
= 1850 227
imp 1848 1851
imp 1543 1852
all 1853
all 1854
all 1855
spec 1575 1270 1576
spec 1856 1511 1857
spec 1846 1 1858
spec 1837 1270 1859
spec 1829 8 1860
mp 1518 1861 1582
+ 1445 1627
= 1863 1445
imp 1518 1864
imp 1374 1865
= 1517 8
= 1863 1306
imp 1867 1868
imp 1374 1869
all 1870
= 1863 227
imp 1867 1872
imp 1393 1873
all 1874
all 1875
+ 1 101
= 1877 8
+ 1445 1407
= 1879 227
imp 1878 1880
imp 1393 1881
all 1882
all 1883
all 1884
spec 1423 1 1436
spec 1885 1 1886
spec 1876 54 1887
spec 1871 1 1888
spec 1866 20 1889
mp 1374 1890 1442
mp 1518 1891 1582
mp 1822 1862 1892
mp 1771 1820 1893
= 0 1768
= 20 1766
+ 1269 1283
= 101 1897
+ 1897 0
= 124 1899
imp 93 1900
imp 1898 1901
= 116 8
= 122 11
imp 197 1904
imp 1903 1905
all 1906
= 217 8
+ 217 20
= 1909 11
imp 197 1910
imp 1908 1911
all 1912
all 1913
spec 204 20 369
spec 1914 0 1915
spec 1907 1766 1916
spec 1902 1768 1917
= 0 1897
= 1897 0
+ 1 20
spec 6 20 369
+ 1 1271
+ 1 1283
= 1924 5
= 1283 0
+ 1 1270
+ 1 1282
= 1928 5
= 1282 0
+ 20 1
add0 20
law 1932
= 1282 2
spec 56 20 369
refl 1270
law 1936
subst 1934 1260 20 1935 1937
subst 1930 1931 20 1933 1938
refl 1927
law 1940
subst 1929 1270 20 1939 1941
+ 0 1282
= 1283 1943
spec 52 8 369
refl 1271
law 1946
subst 1944 1269 1 1945 1947
subst 1926 1927 1921 1942 1948
subst 1926 1921 20 1922 1949
refl 1923
law 1951
subst 1925 1271 20 1950 1952
+ 0 1283
= 1897 1954
refl 1766
law 1956
subst 1955 51 1 1754 1957
subst 1920 1923 1921 1953 1958
subst 1920 1921 20 1922 1959
subst 1919 1766 20 1960 1957
mp 1896 1918 1961
+ 1259 1772
= 0 1963
= 1963 0
add0 0
law 1966
+ 0 1767
+ 8 1772
= 1969 11
= 1772 0
+ 1 1511
+ 1 1520
= 1973 5
refl 1972
law 1975
subst 1974 1511 1 1737 1976
= 1772 1741
refl 1767
law 1979
subst 1978 1269 1 1945 1980
subst 1971 1972 1517 1977 1981
subst 1971 1517 1 1731 1982
refl 1968
law 1984
subst 1970 1767 1 1983 1985
+ 0 1772
= 1963 1987
spec 56 0 369
refl 1768
law 1990
subst 1988 55 0 1989 1991
subst 1965 1968 2 1986 1992
subst 1965 2 0 1967 1993
subst 1964 1768 0 1994 1991
mp 1895 1962 1995
subst 1483 1769 1272 1894 1996
mp 1479 1765 1997
subst 1265 1273 1263 1478 1998
refl 1249
law 2000
subst 1264 1249 1263 1999 2001
+ 51 1767
+ 1263 2003
+ 1262 1767
= 2005 1262
+ 1286 1772
= 2007 1286
+ 51 1772
+ 1291 2009
= 2010 1291
imp 2008 2011
imp 1374 2012
+ 1298 54
+ 1281 2014
+ 2015 1781
= 2016 8
+ 55 2015
+ 51 1781
+ 2018 2019
= 2020 1306
imp 2017 2021
imp 1374 2022
all 2023
+ 1315 54
+ 1298 2025
+ 2026 1791
= 2027 8
+ 55 2026
+ 51 1791
+ 2029 2030
= 2031 227
imp 2028 2032
imp 1393 2033
all 2034
all 2035
+ 1802 54
+ 1315 2037
+ 2038 101
= 2039 8
+ 55 2038
+ 2041 1407
= 2042 227
imp 2040 2043
imp 1393 2044
all 2045
all 2046
all 2047
spec 1423 1262 1436
spec 2048 1767 2049
spec 2036 54 2050
spec 2024 1262 2051
spec 2013 0 2052
mp 1374 2053 1442
+ 1261 1511
= 2055 1261
+ 1285 1520
= 2057 1285
+ 1380 1825
= 2059 1380
imp 2058 2060
imp 1374 2061
+ 2014 1531
= 2063 8
+ 55 2014
+ 2065 1832
= 2066 1306
imp 2064 2067
imp 1374 2068
all 2069
+ 2025 1545
= 2071 8
+ 55 2025
+ 2073 1840
= 2074 227
imp 2072 2075
imp 1393 2076
all 2077
all 2078
+ 2037 101
= 2080 8
+ 55 2037
+ 2082 1407
= 2083 227
imp 2081 2084
imp 1393 2085
all 2086
all 2087
all 2088
spec 1423 1261 1436
spec 2089 1511 2090
spec 2079 54 2091
spec 2070 1261 2092
spec 2062 8 2093
mp 1374 2094 1442
+ 1447 1627
= 2096 1447
imp 1374 2097
imp 1374 2098
= 2096 1306
imp 1451 2100
imp 1374 2101
all 2102
= 2096 227
imp 1451 2104
imp 1393 2105
all 2106
all 2107
+ 1447 1407
= 2109 227
imp 1462 2110
imp 1393 2111
all 2112
all 2113
all 2114
spec 1423 54 1436
spec 2115 1 2116
spec 2108 54 2117
spec 2103 54 2118
spec 2099 20 2119
mp 1374 2120 1442
mp 1374 2121 1442
mp 2056 2095 2122
mp 2006 2054 2123
= 1 2003
= 1250 1263
+ 1259 1286
= 1197 2127
= 1 0
+ 2127 0
= 1257 2130
imp 2129 2131
imp 2128 2132
= 1216 8
+ 1216 1
= 2135 11
imp 2129 2136
imp 2134 2137
all 2138
= 1236 8
+ 1236 20
= 2141 11
imp 197 2142
imp 2140 2143
all 2144
all 2145
spec 204 1250 369
spec 2146 1 2147
spec 2139 1263 2148
spec 2133 2003 2149
= 1197 0
+ 54 1203
+ 54 1196
= 2153 0
+ 1259 1270
+ 55 2155
+ 1510 2156
+ 1509 2155
= 2158 1262
+ 1260 1282
+ 1519 2160
= 2161 1286
+ 55 2160
+ 1524 2163
= 2164 1291
imp 2162 2165
imp 1277 2166
+ 1281 1299
+ 1530 2168
= 2169 8
+ 55 2168
+ 1535 2171
= 2172 1306
imp 2170 2173
imp 1277 2174
all 2175
+ 1298 1316
+ 1544 2177
= 2178 8
+ 55 2177
+ 1549 2180
= 2181 227
imp 2179 2182
imp 1311 2183
all 2184
all 2185
+ 1560 1334
= 2187 227
imp 1559 2188
imp 1311 2189
all 2190
all 2191
all 2192
spec 1350 1509 1363
spec 2193 2155 2194
spec 2186 54 2195
spec 2176 1262 2196
spec 2167 0 2197
mp 1277 2198 1369
+ 55 1282
+ 1588 2200
= 2201 1380
imp 1376 2202
imp 1277 2203
+ 55 1299
+ 1596 2205
= 2206 1306
imp 1385 2207
imp 1277 2208
all 2209
+ 55 1316
+ 1605 2211
= 2212 227
imp 1395 2213
imp 1311 2214
all 2215
all 2216
spec 1620 1270 1621
spec 2217 54 2218
spec 2210 1261 2219
spec 2204 8 2220
mp 1277 2221 1369
mp 1372 2222 1476
mp 2159 2199 2223
= 1203 2156
= 1196 0
= 2153 1661
imp 2226 2227
imp 1660 2228
= 1215 0
+ 54 1215
= 2231 11
imp 2230 2232
imp 1665 2233
all 2234
spec 1675 1203 1676
spec 2235 1510 2236
spec 2229 2156 2237
mp 1658 2238 1712
+ 51 2155
+ 1768 2240
+ 1767 2155
= 2242 2155
+ 1772 2160
= 2244 2160
+ 51 2160
+ 1776 2246
= 2247 2163
imp 2245 2248
imp 1374 2249
+ 1781 2168
= 2251 8
+ 51 2168
+ 1785 2253
= 2254 1306
imp 2252 2255
imp 1374 2256
all 2257
+ 1791 2177
= 2259 8
+ 51 2177
+ 1795 2261
= 2262 227
imp 2260 2263
imp 1393 2264
all 2265
all 2266
+ 1328 1
+ 1312 2268
+ 2269 101
= 2270 8
+ 55 2269
+ 2272 1407
= 2273 227
imp 2271 2274
imp 1393 2275
all 2276
all 2277
all 2278
spec 1423 1767 1436
spec 2279 2155 2280
spec 2267 54 2281
spec 2258 2155 2282
spec 2250 0 2283
mp 1374 2284 1442
+ 1511 1270
= 2286 1270
+ 1520 1282
= 2288 1282
+ 1825 2200
= 2290 2200
imp 2289 2291
imp 1277 2292
+ 1531 1299
= 2294 8
+ 1832 2205
= 2296 1306
imp 2295 2297
imp 1277 2298
all 2299
+ 1545 1316
= 2301 8
+ 1840 2211
= 2303 227
imp 2302 2304
imp 1311 2305
all 2306
all 2307
+ 2268 101
= 2309 8
+ 51 2268
+ 2311 1334
= 2312 227
imp 2310 2313
imp 1311 2314
all 2315
all 2316
all 2317
spec 1350 1511 1363
spec 2318 1270 2319
spec 2308 54 2320
spec 2300 1270 2321
spec 2293 8 2322
mp 1277 2323 1369
+ 1627 1445
= 2325 1445
imp 1518 2326
imp 1277 2327
= 2325 1306
imp 1867 2329
imp 1277 2330
all 2331
= 2325 227
imp 1867 2333
imp 1311 2334
all 2335
all 2336
+ 1627 1334
= 2338 227
imp 1878 2339
imp 1311 2340
all 2341
all 2342
all 2343
spec 1350 1 1363
spec 2344 1 2345
spec 2337 54 2346
spec 2332 1 2347
spec 2328 20 2348
mp 1277 2349 1369
mp 1518 2350 1582
mp 2287 2324 2351
mp 2243 2285 2352
= 21 2240
= 8 1963
= 198 0
+ 1963 0
= 1196 2357
imp 2356 2358
imp 2355 2359
= 220 0
= 1215 11
imp 2361 2362
imp 40 2363
all 2364
spec 204 0 369
spec 203 21 2366
spec 2365 1768 2367
spec 2360 2240 2368
mp 1895 2369 1995
+ 1766 1513
+ 1271 1512
= 2372 2155
+ 1283 1521
= 2374 2160
+ 1775 1525
= 2376 2246
imp 2375 2377
imp 1518 2378
+ 1300 1532
= 2380 8
+ 1784 1536
= 2382 1538
imp 2381 2383
imp 1518 2384
all 2385
+ 1317 1546
= 2387 8
+ 1794 1550
= 2389 227
imp 2388 2390
imp 1543 2391
all 2392
all 2393
+ 1807 1407
= 2395 227
imp 1806 2396
imp 1543 2397
all 2398
all 2399
all 2400
spec 1575 1271 1576
spec 2401 1512 2402
spec 2394 1 2403
spec 2386 2155 2404
spec 2379 0 2405
mp 1518 2406 1582
+ 1378 1589
= 2408 2200
imp 1824 2409
imp 1277 2410
+ 1387 1597
= 2412 1306
imp 1831 2413
imp 1277 2414
all 2415
+ 1397 1606
= 2417 227
imp 1839 2418
imp 1311 2419
all 2420
all 2421
+ 1849 1334
= 2423 227
imp 1848 2424
imp 1311 2425
all 2426
all 2427
all 2428
spec 1350 1270 1363
spec 2429 1511 2430
spec 2422 54 2431
spec 2416 1270 2432
spec 2411 8 2433
mp 1277 2434 1369
mp 1822 2435 1892
mp 2373 2407 2436
= 198 1899
imp 197 2438
imp 1898 2439
= 220 11
imp 1666 2441
imp 1903 2442
all 2443
spec 1914 8 1915
spec 2444 1766 2445
spec 2440 1513 2446
mp 1896 2447 1961
mp 1657 2448 1760
subst 2356 2371 2240 2437 2449
mp 2354 2370 2450
subst 2226 2241 2156 2353 2451
mp 2225 2239 2452
subst 2154 2157 1263 2224 2453
spec 207 1203 369
subst 2151 2152 1263 2454 2455
mp 2126 2150 2456
= 1 1767
= 1 1682
imp 2129 2459
spec 213 1 1685
spec 2460 1767 2461
= 1 1511
= 1 210
imp 2129 2464
spec 1694 1 1695
spec 2465 1511 2466
= 1 1
= 1 1691
imp 2129 2469
spec 1704 1 1705
spec 2470 1 2471
refl 1
law 2473
mp 2468 2472 2474
mp 2463 2467 2475
mp 2458 2462 2476
mp 2125 2457 2477
subst 1258 2004 1263 2124 2478
subst 1258 1263 1249 2002 2479
mp 1255 1256 2480
intro 2481
mp 1214 1253 2482
= 1223 21
imp 2484 83
all 2485
imp 2486 83
imp 1187 2487
imp 799 2488
= 824 101
imp 2490 83
all 2491
imp 2492 83
+ 1495 0
= 2494 124
imp 2495 83
all 2496
imp 2497 83
imp 97 2498
imp 2493 2499
all 2500
= 1068 101
imp 2502 83
all 2503
imp 2504 83
+ 1067 20
+ 2506 0
= 2507 124
imp 2508 83
all 2509
imp 2510 83
imp 97 2511
imp 2505 2512
all 2513
all 2514
spec 133 9 369
spec 2515 0 2516
spec 2501 28 2517
spec 2489 21 2518
mp 171 2519 369
mp 1182 2520 369
mp 1210 2483 2521
mp 1202 1204 2522
intro 2523
mp 1183 1195 2524
intro 2525
gen 2526
gen 2527
gen 2528
mp 294 1177 2529
intro 2530
s 21
+ 2532 0
= 2533 20
imp 2534 83
all 2535
imp 2536 83
imp 2537 83
= 239 8
imp 2539 83
all 2540
imp 2541 83
imp 2542 83
= 11 198
imp 2544 83
all 2545
imp 2546 83
imp 2543 2547
spec 283 11 369
spec 2548 8 2549
= 136 20
imp 2551 83
all 2552
imp 2553 83
spec 148 8 369
= 136 2532
imp 2556 83
all 2557
imp 2558 83
= 795 238
imp 2560 83
all 2561
imp 2562 83
imp 2542 803
imp 2563 2564
= 824 20
imp 2566 83
all 2567
imp 2568 83
imp 97 828
imp 2569 2570
all 2571
spec 114 9 369
spec 2572 12 2573
spec 2565 8 2574
spec 2557 0 369
+ 135 8
= 2577 0
+ 1259 54
+ 55 2579
= 0 2532
= 2532 0
+ 54 11
+ 54 21
= 2584 0
+ 1269 54
+ 51 2586
+ 1259 1
+ 55 2588
+ 2587 2589
+ 2586 2588
= 2591 2579
+ 51 1266
+ 55 1270
+ 2593 2594
+ 55 1261
= 2595 2596
imp 1372 2597
imp 1277 2598
= 1375 8
= 2201 1306
imp 2600 2601
imp 1277 2602
all 2603
= 2206 227
imp 1385 2605
imp 1311 2606
all 2607
all 2608
+ 1313 101
= 2610 8
+ 1605 1334
= 2612 227
imp 2611 2613
imp 1311 2614
all 2615
all 2616
all 2617
spec 1350 2586 1363
spec 2618 2588 2619
spec 2609 54 2620
spec 2604 2579 2621
spec 2599 0 2622
mp 1277 2623 1369
spec 1450 8 1473
mp 1277 2625 1369
mp 1374 2626 1442
mp 2592 2624 2627
= 11 2589
= 54 2587
= 21 0
+ 1509 0
= 2584 2632
imp 2631 2633
imp 1680 2634
+ 54 198
= 2636 11
imp 2356 2637
imp 1665 2638
all 2639
spec 1675 11 1676
spec 2640 2587 2641
spec 2635 2589 2642
= 54 2586
spec 1684 2586 1686
spec 1690 54 1696
mp 1698 2646 1709
mp 2644 2645 2647
mp 2630 2643 2648
+ 51 2588
+ 1269 1
+ 55 2651
+ 2650 2652
+ 2588 2651
= 2654 2588
+ 51 1270
+ 55 1511
+ 2656 2657
= 2658 2594
imp 1822 2659
imp 1277 2660
= 1823 8
= 2408 1306
imp 2662 2663
imp 1277 2664
all 2665
= 2412 227
imp 1831 2667
imp 1311 2668
all 2669
all 2670
+ 1316 101
= 2672 8
+ 1397 1334
= 2674 227
imp 2673 2675
imp 1311 2676
all 2677
all 2678
all 2679
spec 1350 2588 1363
spec 2680 2651 2681
spec 2671 54 2682
spec 2666 2588 2683
spec 2661 0 2684
mp 1277 2685 1369
spec 1866 8 1889
mp 1374 2687 1442
mp 1518 2688 1582
mp 2655 2686 2689
= 0 2652
= 8 2650
= 20 1271
+ 1271 0
= 21 2694
imp 93 2695
imp 2693 2696
all 1907
spec 204 8 369
spec 2698 0 2699
spec 202 2650 2700
spec 2697 2652 2701
= 0 1271
= 1271 0
+ 1 2588
= 1927 5
= 1270 0
= 1270 2
refl 2588
law 2709
subst 2708 1259 8 1743 2710
subst 2707 1723 8 1725 2711
refl 2705
law 2713
subst 2706 2588 8 2712 2714
+ 0 1270
= 1271 2716
refl 2650
law 2718
subst 2717 51 1 1754 2719
subst 2704 2705 1717 2715 2720
subst 2704 1717 8 1718 2721
subst 2703 2650 8 2722 2719
mp 2692 2702 2723
= 0 1512
= 1512 0
+ 0 2651
= 1726 11
= 1511 0
= 1511 2
refl 2651
law 2731
subst 2730 1269 1 1945 2732
subst 2729 1517 1 1731 2733
refl 2727
law 2735
subst 2728 2651 1 2734 2736
+ 0 1511
= 1512 2738
refl 2652
law 2740
subst 2739 55 0 1989 2741
subst 2726 2727 2 2737 2742
subst 2726 2 0 1967 2743
subst 2725 2652 0 2744 2741
mp 2691 2724 2745
subst 2631 2653 2589 2690 2746
mp 2629 2649 2747
subst 2585 2590 2580 2628 2748
spec 207 11 369
subst 2582 2583 2580 2749 2750
refl 12
law 2752
subst 2581 12 2580 2751 2753
+ 51 2579
+ 2755 2652
+ 2579 2651
= 2757 2579
+ 51 1261
+ 2759 2657
= 2760 2596
imp 2056 2761
imp 1277 2762
= 2057 8
+ 51 1285
+ 2765 1589
= 2766 1306
imp 2764 2767
imp 1277 2768
all 2769
+ 51 2014
+ 2771 1597
= 2772 227
imp 2064 2773
imp 1311 2774
all 2775
all 2776
+ 2025 101
= 2778 8
+ 51 2025
+ 2780 1334
= 2781 227
imp 2779 2782
imp 1311 2783
all 2784
all 2785
all 2786
spec 1350 2579 1363
spec 2787 2651 2788
spec 2777 54 2789
spec 2770 2579 2790
spec 2763 0 2791
mp 1277 2792 1369
spec 2099 8 2119
mp 1374 2794 1442
mp 1374 2795 1442
mp 2758 2793 2796
= 9 2755
+ 1269 1261
= 135 2799
+ 2799 0
= 2577 2801
imp 93 2802
imp 2800 2803
+ 794 20
= 2805 11
imp 197 2806
imp 1488 2807
all 2808
spec 1500 0 1501
spec 2809 2755 2810
spec 2804 2652 2811
+ 2587 2650
+ 2593 2656
= 2814 2759
imp 1372 2815
imp 1518 2816
+ 1588 1378
= 2818 1538
imp 2600 2819
imp 1518 2820
all 2821
+ 1596 1387
= 2823 227
imp 1385 2824
imp 1543 2825
all 2826
all 2827
+ 1605 1407
= 2829 227
imp 2611 2830
imp 1543 2831
all 2832
all 2833
all 2834
spec 1575 2586 1576
spec 2835 2588 2836
spec 2828 1 2837
spec 2822 2579 2838
spec 2817 0 2839
mp 1518 2840 1582
mp 2592 2841 2627
= 1507 2632
imp 197 2843
imp 1680 2844
spec 1670 2587 1677
spec 2845 2650 2846
mp 2630 2847 2648
mp 2692 2848 2723
subst 1508 2813 2755 2842 2849
subst 1505 1506 2755 2850 1763
mp 2798 2812 2851
mp 2691 2852 2745
subst 2578 2756 2580 2797 2853
subst 2578 2580 12 2754 2854
mp 13 2576 2855
intro 2856
mp 2559 2575 2857
mp 2537 2858 369
mp 2554 2555 2859
intro 2860
mp 2538 2550 2861
gen 2862
gen 2863
mp 290 2531 2864
intro 2865
imp 163 83
spec 194 0 369
spec 193 8 2868
mp 2867 2869 369
mp 171 369 2870
intro 2871
dne 2872
intro 2873
gen 2874
gen 2875
mp 284 2866 2876
intro 2877
= 20 599
imp 2879 83
imp 333 2880
imp 2881 83
imp 2882 83
all 2883
imp 2884 83
spec 2883 0 369
+ 217 8
s 2887
+ 2888 0
+ 217 101
= 2889 2890
imp 2891 83
all 2892
imp 2893 83
imp 1023 171
imp 1032 171
all 2896
spec 246 116 369
spec 2897 0 2898
spec 2895 20 2899
= 1019 8
imp 2901 83
all 2902
imp 2903 83
= 0 2890
refl 122
law 2906
subst 2905 122 101 369 2907
= 0 2887
refl 117
law 2910
subst 2909 117 8 369 2911
subst 358 8 117 2912 369
subst 2904 101 122 2908 2913
mp 2894 2900 2914
mp 266 369 2915
mp 267 2916 2912
intro 2917
mp 270 2886 2918
intro 2919
mp 2885 369 2920
intro 2921
gen 2922
mp 261 369 2923
intro 2924
dne 2925
intro 2926
imp 879 118
imp 885 150
imp 2929 83
imp 2928 2930
imp 2931 83
imp 2932 2928
= 28 217
imp 2934 83
all 2935
imp 2936 83
= 11 116
imp 2937 2938
imp 834 150
imp 2940 83
imp 2939 2941
imp 2942 83
imp 2943 2939
all 2944
spec 187 20 369
spec 2945 101 2946
spec 2933 8 2947
mp 258 2948 369
= 1068 8
imp 2950 83
all 2951
imp 2952 83
imp 2953 838
imp 1076 2954
imp 97 1002
imp 895 2956
all 2957
spec 114 101 369
spec 2958 794 2959
spec 2955 20 2960
spec 91 101 369
mp 823 2961 2962
= 824 9
imp 2964 83
all 2965
imp 2966 83
= 1068 135
imp 2968 83
all 2969
imp 2970 83
imp 171 2953
imp 2971 2972
= 1082 20
imp 2974 83
all 2975
imp 2976 83
imp 97 1086
imp 2977 2978
all 2979
spec 114 794 369
spec 2980 152 2981
spec 2973 20 2982
= 1068 9
imp 2984 83
all 2985
imp 2986 83
imp 838 2987
spec 142 101 369
spec 2988 0 2989
mp 262 2990 369
mp 2967 2983 2991
mp 266 2992 369
mp 2493 2963 2993
mp 121 2949 2994
mp 248 2927 2995
intro 2996
intro 2997
intro 2998
gen 2999
gen 3000
gen 3001
gen 3002
mp 280 2878 3003
intro 3004
+ 124 20
s 3006
+ 3007 0
= 3008 3006
imp 3009 83
all 3010
imp 3011 83
spec 148 29 369
+ 238 8
+ 3014 0
= 3015 3006
imp 3016 83
all 3017
imp 3018 83
= 3008 3014
imp 3020 83
all 3021
imp 3022 83
+ 122 101
s 3024
+ 3025 0
s 220
+ 3027 20
= 3026 3028
imp 3029 83
all 3030
imp 3031 83
+ 3028 0
= 3033 8
imp 3034 83
all 3035
imp 3036 83
= 3026 8
imp 3038 83
all 3039
imp 3040 83
imp 3037 3041
imp 3032 3042
+ 2890 116
s 3044
+ 3045 0
= 3046 20
imp 3047 83
all 3048
imp 3049 83
= 3046 8
imp 3051 83
all 3052
imp 3053 83
imp 97 3054
imp 3050 3055
all 3056
s 29
spec 114 3058 369
spec 3057 2533 3059
spec 3043 29 3060
+ 3058 1
= 3062 2533
spec 3021 1 369
+ 3007 1
= 3065 0
= 0 3014
= 3014 0
+ 51 1262
+ 3069 1768
+ 51 1286
+ 3071 1776
= 3072 1291
imp 2008 3073
imp 1277 3074
+ 51 2015
+ 3076 1785
= 3077 1306
imp 2017 3078
imp 1277 3079
all 3080
+ 51 2026
+ 3082 1795
= 3083 227
imp 2028 3084
imp 1311 3085
all 3086
all 3087
+ 51 2038
+ 3089 1334
= 3090 227
imp 2040 3091
imp 1311 3092
all 3093
all 3094
all 3095
spec 1350 1262 1363
spec 3096 1767 3097
spec 3088 54 3098
spec 3081 1262 3099
spec 3075 0 3100
mp 1277 3101 1369
mp 2006 3102 2123
= 2532 3069
+ 1269 1286
= 238 3105
+ 3105 0
= 3014 3107
imp 93 3108
imp 3106 3109
= 3027 8
= 3028 11
imp 197 3112
imp 3111 3113
all 3114
s 1234
= 3116 8
+ 3116 20
= 3118 11
imp 197 3119
imp 3117 3120
all 3121
all 3122
spec 204 2532 369
spec 3123 0 3124
spec 3115 3069 3125
spec 3110 1768 3126
= 238 0
= 2636 0
+ 1510 2240
+ 1524 2246
= 3131 3071
imp 2162 3132
imp 1518 3133
+ 1535 2253
= 3135 1538
imp 2170 3136
imp 1518 3137
all 3138
+ 1549 2261
= 3140 227
imp 2179 3141
imp 1543 3142
all 3143
all 3144
spec 1567 2155 1577
spec 3145 1 3146
spec 3139 1262 3147
spec 3134 0 3148
mp 1518 3149 1582
mp 2159 3150 2223
= 2636 1661
imp 2356 3152
imp 1660 3153
+ 54 220
= 3155 11
imp 2361 3156
imp 1665 3157
all 3158
spec 1675 21 1676
spec 3159 1510 3160
spec 3154 2240 3161
mp 1658 3162 1712
mp 2354 3163 2450
subst 3129 3130 3069 3151 3164
spec 207 21 369
subst 3128 2584 3069 3165 3166
mp 3104 3127 3167
mp 1895 3168 1995
subst 3068 3070 1263 3103 3169
refl 2533
law 3171
subst 3067 2533 1263 3170 3172
= 3058 1263
= 3007 2127
= 3065 2130
imp 2129 3176
imp 3175 3177
= 3025 8
+ 3025 1
= 3180 11
imp 2129 3181
imp 3179 3182
all 3183
= 3045 8
+ 3045 20
= 3186 11
imp 197 3187
imp 3185 3188
all 3189
all 3190
spec 204 3058 369
spec 3191 1 3192
spec 3184 1263 3193
spec 3178 2003 3194
= 3007 0
+ 54 29
+ 54 3006
= 3198 0
= 29 2156
= 3006 0
= 3198 1661
imp 3201 3202
imp 1660 3203
= 3024 0
+ 54 3024
= 3206 11
imp 3205 3207
imp 1665 3208
all 3209
spec 1675 29 1676
spec 3210 1510 3211
spec 3204 2156 3212
mp 1658 3213 1712
+ 1272 1513
+ 1289 1525
= 3216 2163
imp 2375 3217
imp 1374 3218
+ 1304 1536
= 3220 1306
imp 2381 3221
imp 1374 3222
all 3223
+ 1321 1550
= 3225 227
imp 2388 3226
imp 1393 3227
all 3228
all 3229
+ 55 1804
+ 3231 1407
= 3232 227
imp 1806 3233
imp 1393 3234
all 3235
all 3236
all 3237
spec 1423 1271 1436
spec 3238 1512 3239
spec 3230 54 3240
spec 3224 2155 3241
spec 3219 0 3242
mp 1374 3243 1442
mp 2373 3244 2436
+ 1259 1283
= 124 3246
+ 3246 0
= 3006 3248
imp 197 3249
imp 3247 3250
= 122 8
= 3024 11
imp 1666 3253
imp 3252 3254
all 3255
= 2890 8
+ 2890 20
= 3258 11
imp 197 3259
imp 3257 3260
all 3261
all 3262
spec 204 28 369
spec 3263 8 3264
spec 3256 1272 3265
spec 3251 1513 3266
mp 1479 3267 1997
mp 1657 3268 1760
subst 3201 3215 2156 3245 3269
mp 3200 3214 3270
subst 3199 2157 1263 2224 3271
spec 207 29 369
subst 3196 3197 1263 3272 3273
mp 3174 3195 3274
mp 2125 3275 2477
subst 3066 2004 1263 2124 3276
subst 3066 1263 2533 3173 3277
mp 3063 3064 3278
intro 3279
mp 3023 3061 3280
+ 3027 0
= 3282 122
imp 3283 83
all 3284
imp 3285 83
+ 122 8
= 3033 3287
imp 3288 83
all 3289
imp 3290 83
imp 97 3291
imp 3286 3292
+ 3116 0
= 3294 2890
imp 3295 83
all 3296
imp 3297 83
+ 3118 0
+ 2890 8
= 3299 3300
imp 3301 83
all 3302
imp 3303 83
imp 97 3304
imp 3298 3305
all 3306
s 218
+ 3308 0
= 3309 101
imp 3310 83
all 3311
imp 3312 83
+ 3308 20
+ 3314 0
= 3315 124
imp 3316 83
all 3317
imp 3318 83
imp 97 3319
imp 3313 3320
all 3321
all 3322
spec 133 2532 369
spec 3323 28 3324
spec 3307 0 3325
spec 3293 8 3326
mp 243 3327 369
mp 163 3328 369
mp 3019 3281 3329
mp 3012 3013 3330
intro 3331
mp 2867 2869 3332
intro 3333
gen 3334
gen 3335
gen 3336
mp 247 3005 3337
intro 3338
* 346 8
+ 3340 217
* 216 8
+ 3342 116
+ 3341 3343
= 3344 0
* 218 0
+ 3346 220
+ 346 216
* 3348 8
+ 3349 1234
= 3350 0
+ 70 220
* 101 8
+ 3353 1234
+ 3353 0
= 3354 3355
refl 3352
law 3357
subst 3356 220 8 369 3358
+ 64 1234
= 3350 3360
refl 3347
law 3362
subst 3361 218 20 369 3363
subst 3351 3352 227 3359 3364
* 0 217
* 0 216
+ 101 116
+ 3367 3368
+ 3366 3369
= 0 3350
+ 3366 3367
+ 3372 3368
* 8 216
* 8 346
+ 3374 3375
+ 3376 0
+ 3375 0
+ 3374 3378
= 3377 3379
* 20 346
+ 3381 8
+ 3382 0
+ 3381 11
= 3383 3384
all 3385
spec 26 3366 369
spec 3386 3367 3387
spec 3380 3368 3388
+ 3372 220
+ 3376 1234
= 3391 3377
+ 0 217
= 599 3393
spec 18 116 369
spec 3394 101 3395
refl 3390
law 3397
subst 3392 220 3368 3396 3398
+ 0 1234
= 3350 3400
= 3349 0
+ 217 216
* 3403 0
+ 216 346
* 3405 8
= 3406 0
+ 224 222
+ 3342 3340
= 3409 0
+ 3366 222
+ 3374 3340
+ 3374 0
= 3412 3413
* 346 0
* 0 346
= 3415 3416
spec 66 216 369
spec 3417 0 3418
refl 3411
law 3420
subst 3414 222 3367 3419 3421
+ 0 3340
= 3409 3423
= 222 3367
spec 66 217 369
spec 3425 0 3426
refl 3408
law 3428
subst 3424 224 3366 3427 3429
subst 3410 3411 3372 3422 3430
* 3405 0
+ 222 3415
= 3432 3433
* 1028 0
+ 3415 59
= 3435 3436
all 3437
spec 80 217 369
spec 3438 216 3439
spec 3434 0 3440
subst 3407 3408 3372 3431 3441
= 3349 64
+ 0 346
= 347 3444
spec 18 216 369
spec 3445 217 3446
refl 3346
law 3448
subst 3443 218 3403 3447 3449
subst 3402 3404 3372 3442 3450
subst 3401 3346 3372 3451 3363
subst 3351 3390 3373 3399 3452
subst 3351 3373 3370 3389 3453
subst 3371 3347 3370 3454 3363
+ 3367 116
+ 3366 101
+ 3456 3457
+ 3375 217
+ 3374 116
+ 3459 3460
= 3461 0
+ 3366 3368
+ 3367 3463
+ 3375 3413
= 3465 3379
* 20 390
+ 3467 11
+ 3467 0
+ 8 3469
= 3468 3470
all 3471
spec 37 3367 369
spec 3472 3366 3473
spec 3466 3368 3474
+ 116 3457
+ 3367 3476
+ 217 3460
+ 3375 3478
= 3479 3378
= 3478 0
+ 3366 220
+ 3374 1234
= 3483 3413
refl 3482
law 3485
subst 3484 220 3368 3396 3486
+ 217 3413
+ 3374 599
= 3488 3489
+ 216 11
+ 8 505
= 3491 3492
all 3493
spec 37 116 369
spec 3494 3366 3495
spec 3490 101 3496
subst 3481 3482 3463 3487 3497
refl 3477
law 3499
subst 3480 3476 3463 3498 3500
+ 3459 0
+ 3375 599
= 3502 3503
+ 3467 8
+ 3505 0
= 3506 3468
all 3507
spec 26 3367 369
spec 3508 116 3509
spec 3504 3457 3510
subst 3462 3477 3464 3501 3511
subst 3462 3464 3370 3475 3512
+ 3456 225
+ 3459 3343
= 3515 3502
+ 0 116
= 3343 3517
refl 225
law 3519
subst 3518 224 3366 3427 3520
refl 3514
law 3522
subst 3516 225 3457 3521 3523
+ 0 3343
= 3344 3525
= 3341 3393
refl 223
law 3528
subst 3527 222 3367 3419 3529
refl 226
law 3531
subst 3526 223 3456 3530 3532
subst 3345 3514 3458 3524 3533
subst 3345 3458 3370 3513 3534
subst 3345 3370 3347 3455 3535
subst 3345 3347 227 3365 3536
intro 3537
intro 3538
gen 3539
gen 3540
gen 3541
gen 3542
gen 3543
gen 3544
gen 3545
mp 237 3339 3546
intro 3547
+ 1278 8
= 0 3549
= 3549 0
spec 6 0 369
= 3549 16
refl 210
law 3554
subst 3553 209 1 1733 3555
subst 3551 5 0 3552 3556
subst 3550 210 0 3557 3555
subst 197 0 210 3558 369
intro 3559
gen 3560
gen 3561
gen 3562
mp 215 3548 3563
intro 3564
= 9 0
+ 0 54
spec 18 0 369
spec 17 54 3568
+ 8 54
= 0 3570
= 3570 0
s 2
s 1723
= 3574 152
refl 3573
law 3576
subst 3575 2 0 1967 3577
addS 0 1
law 3579
subst 3572 3573 152 3578 3580
refl 3567
law 3582
subst 3571 3567 152 3581 3583
subst 3566 3567 206 3569 3584
gen 3585
mp 208 3565 3586
intro 3587
+ 8 20
+ 20 101
= 3590 28
refl 3589
law 3592
subst 3591 20 0 369 3593
+ 0 101
= 220 3595
refl 198
law 3597
subst 3596 101 8 369 3598
subst 2361 3589 11 3594 3599
intro 3600
intro 3601
gen 3602
gen 3603
gen 3604
gen 3605
mp 205 3588 3606
intro 3607
imp 310 83
spec 174 0 369
spec 173 8 3610
imp 110 83
= 11 101
imp 3613 83
all 3614
imp 3615 83
imp 3612 3616
spec 165 8 369
spec 3617 0 3618
mp 159 3619 369
mp 163 3611 3620
imp 197 110
spec 99 8 369
spec 3622 0 3623
refl 0
law 3625
subst 310 0 8 369 3626
mp 93 3624 3627
mp 97 369 3628
intro 3629
mp 3609 3621 3630
intro 3631
gen 3632
gen 3633
mp 195 3608 3634
intro 3635
mp 180 369 369
intro 3637
intro 3638
mp 183 369 3639
intro 3640
dne 3641
mp 179 3642 369
intro 3643
intro 3644
gen 3645
gen 3646
gen 3647
mp 188 3636 3648
intro 3649
spec 157 0 369
mp 151 3651 369
spec 2491 0 369
+ 819 8
= 3654 0
= 0 122
refl 124
law 3657
subst 3656 124 20 369 3658
refl 20
law 3660
subst 886 20 124 3659 3661
= 3654 117
subst 308 8 152 369 863
+ 54 3595
+ 101 152
+ 116 9
= 0 3667
= 3667 0
+ 101 206
+ 116 1506
= 3671 0
+ 54 102
+ 116 8
+ 54 3674
= 3675 206
= 117 3517
spec 18 101 369
spec 3677 0 3678
refl 3673
law 3680
subst 3676 102 3595 3679 3681
+ 116 206
+ 54 117
= 3683 3684
+ 217 11
+ 8 599
= 3686 3687
all 3688
spec 37 101 369
spec 3689 54 3690
spec 3685 0 3691
subst 3672 3673 3665 3682 3692
= 3667 117
refl 3666
law 3695
subst 3694 152 206 3585 3696
subst 3669 3670 3665 3693 3697
subst 3668 3666 3665 3698 3696
+ 1461 0
+ 54 116
+ 3701 8
= 3702 0
+ 3701 0
= 3704 3684
+ 1506 0
= 3706 2583
all 3707
spec 26 54 369
spec 3708 101 3709
spec 3705 0 3710
subst 3703 3673 3665 3682 3711
= 3654 16
= 819 0
+ 101 54
spec 3677 54 3678
+ 116 54
= 0 3717
= 3717 0
+ 101 1
s 3720
+ 116 1
s 3722
= 3723 152
add0 101
law 3725
refl 3721
law 3727
subst 3724 3720 101 3726 3728
addS 101 1
law 3730
subst 3719 3721 794 3729 3731
refl 3715
law 3733
subst 3718 3715 794 3732 3734
subst 3714 3715 1461 3716 3735
refl 795
law 3737
subst 3713 794 1461 3736 3738
subst 3655 3700 3665 3712 3739
subst 3655 3665 3666 3699 3740
subst 3663 152 8 3664 3741
subst 3655 124 20 3662 3742
mp 796 3653 3743
intro 3744
mp 2493 369 3745
intro 3746
gen 3747
mp 155 3652 3748
intro 3749
dne 3750
mp 799 369 3751
intro 3752
= 101 102
subst 310 0 1 369 3626
= 0 3720
refl 1931
law 3757
subst 3756 1931 20 1933 3758
subst 3754 1 0 3755 3759
subst 1666 28 8 369 3760
mp 40 369 3761
intro 3762
dne 3763
mp 799 369 3764
intro 3765
mp 151 3753 3766
intro 3767
dne 3768
mp 799 369 3769
intro 3770
gen 3771
mp 96 369 3772
intro 3773
dne 3774
intro 3775
intro 3776
gen 3777
gen 3778
mp 175 3650 3779
intro 3780
= 11 135
imp 3782 83
all 3783
imp 3784 83
imp 281 3785
all 3786
imp 165 3787
all 3788
imp 86 83
= 11 1
imp 3791 83
all 3792
imp 3793 83
imp 3790 3794
all 3795
ind 165
mp 86 369 1127
intro 3798
dne 3799
intro 3800
gen 3801
mp 3796 3797 3802
= 28 794
imp 3804 83
all 3805
imp 3806 83
= 11 819
imp 3808 83
all 3809
imp 3810 83
spec 142 0 369
spec 141 20 3812
imp 262 83
imp 2938 83
all 3815
imp 3816 83
imp 3814 3817
spec 3818 0 369
imp 262 2967
spec 142 20 369
spec 3820 0 3821
mp 110 3822 369
subst 828 152 8 3664 3823
mp 799 369 3824
intro 3825
mp 3612 3819 3826
mp 3616 3813 3827
subst 3811 152 8 3664 3828
mp 3807 369 3829
intro 3830
gen 3831
mp 155 3652 3832
intro 3833
dne 3834
mp 3785 369 3835
intro 3836
= 11 794
imp 3838 83
all 3839
imp 3840 83
spec 86 9 369
subst 3841 1 0 3755 3842
mp 3785 369 3843
intro 3844
mp 151 3837 3845
intro 3846
dne 3847
intro 3848
gen 3849
intro 3850
gen 3851
mp 3789 3803 3852
mp 166 3781 3853
intro 3854
= 152 1
imp 3856 83
= 9 152
imp 3858 83
all 3859
imp 3860 83
imp 3857 3861
imp 157 3862
all 3863
imp 2468 83
= 1 152
imp 3866 83
all 3867
imp 3868 83
imp 3865 3869
ind 157
mp 2468 369 2474
intro 3872
dne 3873
intro 3874
mp 3870 3871 3875
= 152 152
spec 3859 0 369
refl 152
law 3879
mp 3877 3878 3880
intro 3881
intro 3882
intro 3883
gen 3884
mp 3864 3876 3885
mp 158 3855 3886
intro 3887
nz 0
law 3889
+ 8 152
= 3891 1723
+ 0 9
= 3893 2
= 9 1
imp 3894 3895
+ 0 135
= 3897 16
= 135 8
imp 3898 3899
all 3900
spec 49 152 369
spec 3901 1 3902
spec 3896 8 3903
+ 20 9
= 3905 0
= 0 1931
refl 1723
law 3908
subst 3907 1723 8 1725 3909
subst 2578 8 1723 3910 369
+ 54 16
= 0 2577
+ 1507 8
= 3914 0
= 2584 206
= 28 45
spec 18 8 369
spec 3917 0 3918
refl 2583
law 3920
subst 3916 11 16 3919 3921
+ 1507 0
+ 54 28
= 3923 3924
spec 3708 8 3709
spec 3925 0 3926
subst 3915 2583 3912 3922 3927
= 2577 16
spec 3917 54 3918
+ 20 54
= 0 3931
= 3931 0
s 1931
= 3934 152
refl 3574
law 3936
subst 3935 1723 8 1725 3937
addS 8 1
law 3939
subst 3933 3574 9 3938 3940
refl 3570
law 3942
subst 3932 3570 9 3941 3943
subst 1505 3570 1506 3930 3944
refl 10
law 3946
subst 3929 9 1506 3945 3947
subst 2578 3706 3912 3928 3948
subst 3913 10 3912 3949 3947
+ 8 206
+ 20 1506
= 3952 0
+ 20 206
= 3954 3924
+ 101 11
+ 8 102
= 3956 3957
all 3958
spec 37 8 369
spec 3959 54 3960
spec 3955 0 3961
subst 3953 2583 3912 3922 3962
= 3905 28
refl 3891
law 3965
subst 3964 152 206 3585 3966
subst 3906 3951 3912 3963 3967
subst 3906 3912 10 3950 3968
subst 3906 10 1723 3911 3969
mp 3892 3904 3970
mp 3856 3890 3971
mp 83 369 3972
intro 3973
gen 3974
mp 146 369 3975
intro 3976
dne 3977
intro 3978
gen 3979
mp 149 3888 3980
intro 3981
= 795 135
imp 3983 83
all 3984
imp 3985 83
spec 3984 0 369
+ 794 8
= 3988 152
= 0 124
refl 28
law 3991
subst 3990 28 8 369 3992
subst 308 8 28 3993 863
= 3988 0
+ 54 45
s 28
s 124
= 0 3998
= 3998 0
+ 45 54
+ 8 101
+ 4002 54
= 4003 0
+ 0 1507
= 3951 2583
spec 37 0 369
spec 36 54 4007
spec 4006 20 4008
+ 0 3931
+ 8 3715
= 4011 11
= 102 3595
spec 18 20 369
spec 4013 54 4014
refl 4010
law 4016
subst 4012 3931 1507 4015 4017
+ 4002 0
= 4019 3957
spec 26 0 369
spec 25 20 4021
spec 4020 54 4022
subst 4004 4010 4005 4018 4023
subst 4004 4005 3996 4009 4024
s 45
= 0 4003
+ 45 1
s 4028
+ 4002 1
s 4030
= 4031 152
add0 45
law 4033
refl 4029
law 4035
subst 4032 4028 45 4034 4036
addS 45 1
law 4038
subst 4004 4029 4026 4037 4039
refl 4001
law 4041
subst 4027 4001 4026 4040 4042
= 3998 152
spec 4013 0 4014
refl 3997
law 4046
subst 4044 28 45 4045 4047
subst 4000 4026 4001 4043 4048
subst 4000 4001 3996 4025 4049
subst 3999 3997 3996 4050 4047
+ 1461 8
= 4052 0
+ 54 124
= 4054 206
refl 3924
law 4056
subst 4055 28 45 4045 4057
= 3700 3673
spec 3708 20 3709
spec 4059 0 4060
subst 4053 3924 3996 4058 4061
= 3988 16
= 794 0
= 0 3715
= 3715 0
= 3721 152
refl 3934
law 4068
subst 4067 1931 20 1933 4069
addS 20 1
law 4071
subst 4066 3934 135 4070 4072
refl 3931
law 4074
subst 4065 3931 135 4073 4075
subst 4064 3931 1507 4015 4076
refl 136
law 4078
subst 4063 135 1507 4077 4079
subst 3995 3923 3996 4062 4080
subst 3995 3996 3997 4051 4081
subst 3989 28 8 3994 4082
mp 137 3987 4083
intro 4084
mp 3986 369 4085
intro 4086
gen 4087
mp 96 369 4088
intro 4089
dne 4090
intro 4091
gen 4092
gen 4093
mp 143 3982 4094
intro 4095
+ 2890 0
= 4097 122
imp 4098 83
all 4099
imp 4100 83
+ 1013 0
= 4102 2890
imp 4103 83
all 4104
imp 4105 83
+ 2890 11
= 4107 122
spec 4104 11 369
+ 1013 21
= 4110 3595
= 0 378
refl 2887
law 4113
subst 4112 2887 116 369 4114
refl 116
law 4116
subst 896 116 2887 4115 4117
+ 378 0
= 4110 4119
= 0 3674
refl 102
law 4122
subst 4121 102 20 369 4123
subst 886 20 102 4124 3661
= 4110 0
+ 101 217
+ 8 4127
+ 0 4128
+ 2887 102
+ 378 3674
= 0 4131
= 4131 0
+ 8 217
+ 4134 3595
+ 20 216
+ 8 116
+ 4136 4137
= 4138 0
+ 0 4127
+ 8 4140
spec 3959 0 3960
spec 35 4127 4142
+ 217 3595
+ 8 4144
+ 216 4137
+ 20 4146
= 4147 28
= 4146 0
+ 0 2890
+ 8 1013
= 4151 11
+ 0 216
= 505 4153
spec 18 217 369
spec 4154 101 4155
refl 4150
law 4157
subst 4152 2890 4127 4156 4158
+ 346 11
+ 8 347
= 4160 4161
all 4162
spec 37 217 369
spec 4163 0 4164
spec 3493 101 4165
subst 4149 4150 4140 4159 4166
refl 4145
law 4168
subst 4148 4144 4140 4167 4169
+ 4136 0
+ 20 505
= 4171 4172
= 1178 3956
all 4174
spec 26 8 369
spec 4175 217 4176
spec 4173 3595 4177
subst 4139 4145 4141 4170 4178
subst 4139 4141 4129 4143 4179
+ 4134 102
+ 4136 3674
= 4182 4171
refl 4181
law 4184
subst 4183 102 3595 3679 4185
+ 0 3674
= 4131 4187
spec 4154 8 4155
refl 4130
law 4190
subst 4188 2887 4134 4189 4191
subst 4133 4181 4135 4186 4192
subst 4133 4135 4129 4180 4193
subst 4132 4130 4129 4194 4191
+ 4127 16
+ 116 216
+ 4197 3589
= 4198 0
+ 0 4134
+ 101 4200
+ 8 4136
+ 116 4202
= 4203 0
+ 101 4134
+ 0 4205
+ 116 4136
+ 8 4207
= 4208 11
+ 116 28
+ 20 117
= 4210 4211
spec 3689 8 3690
spec 4212 217 4213
refl 4206
law 4215
subst 4209 4205 4128 4214 4216
+ 116 11
+ 8 117
= 4218 4219
spec 3689 0 3690
spec 4220 4134 4221
subst 4204 4206 4129 4217 4222
+ 217 16
+ 101 4224
+ 216 3589
+ 116 4226
= 4227 117
= 4226 0
+ 0 2887
+ 8 378
= 4231 11
refl 4230
law 4233
subst 4232 2887 4134 4189 4234
spec 3493 8 4165
subst 4229 4230 4200 4235 4236
refl 4225
law 4238
subst 4228 4224 4200 4237 4239
+ 4197 0
+ 116 505
= 4241 4242
+ 2887 0
= 4244 3686
all 4245
spec 26 101 369
spec 4246 217 4247
spec 4243 16 4248
subst 4199 4225 4201 4240 4249
subst 4199 4201 4129 4223 4250
+ 4127 11
+ 4197 21
= 4253 4241
refl 4252
law 4255
subst 4254 11 16 3919 4256
= 4110 1203
refl 4107
law 4259
subst 4258 2890 4127 4156 4260
subst 4126 4252 4196 4257 4261
subst 4126 4196 4129 4251 4262
subst 4126 4129 4130 4195 4263
subst 4120 102 20 4125 4264
subst 4111 2887 116 4118 4265
mp 4108 4109 4266
intro 4267
mp 4106 369 4268
intro 4269
gen 4270
mp 105 369 4271
intro 4272
dne 4273
mp 4101 369 4274
intro 4275
gen 4276
mp 120 369 4277
intro 4278
dne 4279
intro 4280
intro 4281
gen 4282
gen 4283
gen 4284
gen 4285
mp 134 4096 4286
intro 4287
= 117 20
imp 4289 83
all 4290
imp 4291 83
= 599 101
imp 4293 83
all 4294
imp 4295 83
= 4218 20
spec 4294 11 369
+ 217 21
= 4299 0
= 4299 16
= 0 1909
refl 3674
law 4303
subst 4302 3674 101 369 4304
refl 101
law 4306
subst 880 101 3674 4305 4307
+ 0 4137
+ 3674 0
+ 1909 8
= 0 4311
= 4311 0
+ 4137 0
+ 20 217
+ 4315 8
= 4316 0
+ 8 3517
spec 35 116 4142
+ 20 2887
= 4320 28
spec 3394 0 3395
refl 4219
law 4323
subst 4321 117 3517 4322 4324
+ 4315 0
+ 20 599
= 4326 4327
spec 4175 116 4176
spec 4328 0 4329
subst 4317 4219 4318 4325 4330
subst 4317 4318 4309 4319 4331
= 4311 16
spec 3394 8 3395
refl 4310
law 4335
subst 4333 3674 4137 4334 4336
subst 4313 4314 4309 4332 4337
subst 4312 4310 4309 4338 4336
+ 116 16
+ 217 3589
= 4341 0
+ 8 1909
= 4343 11
refl 4187
law 4345
subst 4344 3674 4137 4334 4346
spec 3494 0 3495
spec 3688 8 4348
subst 4342 4187 4309 4347 4349
= 4299 599
refl 4218
law 4352
subst 4351 11 16 3919 4353
subst 4300 4340 4309 4350 4354
subst 4300 4309 4310 4339 4355
subst 4301 3674 101 4308 4356
subst 4300 102 20 4125 4357
mp 4297 4298 4358
intro 4359
mp 4296 369 4360
intro 4361
gen 4362
mp 105 369 4363
intro 4364
dne 4365
mp 4292 369 4366
intro 4367
gen 4368
mp 105 369 4369
intro 4370
dne 4371
intro 4372
intro 4373
gen 4374
gen 4375
gen 4376
mp 115 4288 4377
intro 4378
= 1723 0
spec 95 1 369
= 1931 0
subst 4382 8 0 369 1725
mp 4380 4381 4383
intro 4384
intro 4385
gen 4386
gen 4387
mp 100 4379 4388
intro 4389
= 3567 152
spec 89 54 369
= 0 9
subst 4393 152 206 3585 3880
subst 3572 206 152 4394 3569
mp 4391 4392 4395
intro 4396
gen 4397
mp 92 4390 4398
intro 4399
spec 84 0 369
mp 6 4401 3552
intro 4402
gen 4403
mp 87 4400 4404
intro 4405
* 198 8
= 4407 0
* 0 21
* 8 198
= 4410 0
* 0 20
+ 4412 64
* 8 101
* 8 20
+ 4414 4415
= 4416 0
+ 70 64
+ 3353 4415
= 4419 3355
spec 66 0 369
spec 65 8 4421
refl 4418
law 4423
subst 4420 64 59 4422 4424
+ 0 4415
= 4416 4426
spec 65 20 4421
refl 4413
law 4429
subst 4427 4412 70 4428 4430
subst 4417 4418 77 4425 4431
* 8 102
+ 4414 59
= 4433 4434
spec 74 0 369
spec 73 20 4436
spec 4435 8 4437
subst 4411 4413 77 4432 4438
* 198 0
* 0 198
= 4440 4441
spec 66 21 369
spec 4442 0 4443
subst 4408 4409 77 4439 4444
gen 4445
gen 4446
gen 4447
mp 81 4406 4448
intro 4449
* 20 3891
* 20 152
+ 69 4452
= 4451 4453
imp 72 4454
all 4455
* 8 2
* 8 1
+ 59 4458
= 4457 4459
ind 72
* 20 1723
= 4462 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4466 4467
* 20 1
= 0 4469
mul0 8
law 4471
refl 4458
law 4473
subst 4470 4458 1 4472 4474
refl 4465
law 4476
subst 4468 1 4458 4475 4477
= 0 4466
add0 59
law 4480
subst 4479 4465 59 4481 4477
subst 4464 4465 4459 4478 4482
= 4462 70
refl 4457
law 4485
subst 4484 2 0 1967 4486
subst 4463 59 4459 4483 4487
mp 4460 4461 4488
* 101 3905
= 4490 0
* 20 12
* 101 2532
= 4493 0
+ 68 20
* 101 21
+ 4496 101
= 4497 0
+ 71 20
* 101 20
+ 4500 3353
+ 4501 101
= 4502 0
+ 70 20
+ 69 4504
+ 3353 101
+ 4500 4506
+ 4500 0
= 4507 4508
* 101 9
= 0 4510
mulS 20 0
law 4512
refl 4452
law 4514
subst 4511 4452 4504 4513 4515
refl 4505
law 4517
subst 4509 4504 4452 4516 4518
+ 4501 0
+ 4500 3355
= 4520 4521
* 116 101
+ 4523 8
+ 4524 0
+ 4523 11
= 4525 4526
all 4527
spec 26 69 369
spec 4528 70 4529
spec 4522 20 4530
subst 4503 4505 4453 4519 4531
= 4497 3595
refl 4495
law 4534
subst 4533 68 71 369 4535
subst 4498 4499 4453 4532 4536
mulS 20 11
law 4538
subst 4494 4495 4453 4537 4539
* 101 0
= 4490 4541
addS 8 0
law 4543
refl 4451
law 4545
subst 4542 3891 12 4544 4546
subst 4491 4492 4453 4540 4547
intro 4548
gen 4549
mp 4456 4489 4550
gen 4551
gen 4552
mp 75 4450 4553
intro 4554
* 8 152
* 152 8
= 4556 4557
imp 65 4558
all 4559
* 0 1
= 4561 51
ind 65
= 4458 0
= 0 1269
refl 51
law 4566
subst 4565 51 1 1754 4567
mul0 0
law 4569
subst 4564 1 51 4568 4570
mp 4562 4563 4571
* 20 9
= 4573 0
+ 59 8
+ 69 20
= 4576 0
+ 64 8
* 9 20
= 0 4579
spec 62 0 369
spec 61 8 4581
refl 4557
law 4583
subst 4580 4557 4578 4582 4584
= 4576 45
refl 4575
law 4587
subst 4586 59 64 369 4588
subst 4577 4578 4557 4585 4589
mulS 8 0
law 4591
subst 4574 4575 4557 4590 4592
intro 4593
gen 4594
mp 4560 4572 4595
gen 4596
mp 67 4555 4597
intro 4598
* 9 152
+ 4556 152
= 4600 4601
imp 61 4602
all 4603
* 152 1
+ 4561 1
= 4605 4606
ind 61
* 9 1
= 4609 0
+ 4458 1
= 0 4611
add0 4561
law 4613
refl 4606
law 4615
subst 4612 4606 4561 4614 4616
= 0 4458
refl 4561
law 4619
subst 4618 4561 1 4570 4620
subst 2129 4561 4606 4617 4621
mul0 152
law 4623
subst 4610 1 4606 4622 4624
mp 4607 4608 4625
* 135 9
= 4627 0
+ 58 9
* 135 8
+ 4630 135
= 4631 0
+ 60 9
+ 69 8
+ 4634 135
= 4635 0
+ 60 8
s 4637
+ 4634 20
s 4639
= 4640 0
+ 4575 0
s 4642
+ 4576 8
s 4644
= 4645 0
+ 4575 152
+ 4576 9
= 4648 3893
= 0 4573
refl 4556
law 4651
subst 4650 4556 4575 4592 4652
refl 4647
law 4654
subst 4649 4575 4556 4653 4655
= 0 4648
addS 4575 0
law 4658
subst 4657 4647 4643 4659 4655
subst 4646 4647 4601 4656 4660
= 4640 152
+ 4634 0
+ 4467 8
= 4663 4664
+ 4500 8
+ 4666 0
+ 4508 8
= 4667 4668
all 4669
spec 32 59 369
spec 4670 0 4671
spec 4665 8 4672
refl 4638
law 4674
subst 4662 4637 4642 4673 4675
subst 4641 4643 4601 4661 4676
addS 60 8
law 4678
subst 4636 4638 4601 4677 4679
= 4631 3897
refl 4629
law 4682
subst 4681 58 60 369 4683
subst 4632 4633 4601 4680 4684
mulS 9 0
law 4686
subst 4628 4629 4601 4685 4687
intro 4688
gen 4689
mp 4604 4626 4690
gen 4691
mp 63 4599 4692
intro 4693
* 54 152
= 4695 152
imp 56 4696
all 4697
* 54 1
= 4699 1
ind 56
mul0 54
law 4702
mp 4700 4701 4703
* 54 9
= 4705 0
= 2579 0
s 1445
s 2588
= 4709 0
s 55
s 1259
= 4712 152
refl 4711
law 4714
subst 4713 55 0 369 4715
= 4709 152
add0 55
law 4718
refl 4708
law 4720
subst 4717 1445 55 4719 4721
subst 4710 4711 152 4716 4722
addS 55 1
law 4724
subst 4707 4708 152 4723 4725
mulS 54 0
law 4727
subst 4706 1447 152 4726 4728
intro 4729
gen 4730
mp 4698 4704 4731
mp 57 4694 4732
intro 4733
* 1 152
= 4735 1
imp 52 4736
all 4737
* 1 1
= 4739 1
ind 52
mul0 1
law 4742
mp 4740 4741 4743
* 1 9
= 4745 0
= 2651 0
add0 51
law 4748
subst 4747 51 1 369 4749
mulS 1 0
law 4751
subst 4746 1627 1 4750 4752
intro 4753
gen 4754
mp 4738 4744 4755
mp 53 4734 4756
intro 4757
= 102 28
= 101 20
imp 4759 4760
= 117 11
imp 4762 1903
all 4763
spec 43 20 369
spec 4764 8 4765
spec 4761 0 4766
= 4002 0
spec 17 8 3568
subst 4768 16 11 4769 369
subst 1483 45 11 4770 4045
mp 39 4767 4771
intro 4772
gen 4773
gen 4774
gen 4775
mp 50 4758 4776
intro 4777
+ 20 152
= 4779 3891
imp 4780 40
imp 41 4781
all 4782
= 1723 2
imp 4784 93
ind 41
subst 4382 2 0 1967 369
subst 197 1723 0 4787 3910
intro 4788
mp 4785 4786 4789
= 3997 12
inj 28 11
law 4792
+ 101 9
= 4794 0
subst 4795 3891 12 4544 369
= 0 4794
addS 20 0
law 4798
refl 4779
law 4800
subst 4797 4779 3997 4799 4801
subst 4000 4779 12 4796 4802
mp 4791 4793 4803
mp 39 369 4804
intro 4805
intro 4806
gen 4807
mp 4783 4790 4808
gen 4809
gen 4810
mp 44 4778 4811
intro 4812
+ 101 21
= 4814 0
+ 198 8
= 4816 0
+ 3589 0
+ 3590 0
+ 20 102
= 4819 4820
spec 4175 20 4176
spec 4821 0 4822
= 4816 16
spec 4013 8 4014
refl 22
law 4826
subst 4824 21 3589 4825 4827
subst 4817 4818 34 4823 4828
= 0 4816
+ 198 0
+ 101 28
= 4831 4832
= 4310 4218
all 4834
spec 26 20 369
spec 4835 8 4836
spec 4833 0 4837
subst 4830 22 23 4838 4827
subst 4815 22 34 4829 4839
gen 4840
gen 4841
gen 4842
mp 38 4813 4843
intro 4844
+ 20 16
= 0 3006
spec 4835 0 4836
spec 4174 8 4848
refl 29
law 4850
subst 4847 29 4846 4849 4851
= 4814 102
refl 23
law 4854
subst 4853 11 16 3919 4855
subst 4815 4846 29 4852 4856
subst 4817 23 29 4857 4838
gen 4858
gen 4859
gen 4860
mp 33 4845 4861
intro 4862
+ 21 152
+ 20 3891
= 4864 4865
imp 24 4866
all 4867
+ 11 1
+ 8 2
= 4869 4870
ind 24
+ 21 1
= 4873 0
= 21 28
= 0 1723
refl 2
law 4877
subst 4876 2 0 1967 4878
refl 11
law 4880
subst 4875 0 2 4879 4881
add0 11
law 4883
subst 4874 11 4870 4882 4884
mp 4871 4872 4885
+ 198 9
= 4887 0
s 22
s 4816
= 4890 0
s 23
s 4814
= 4893 0
+ 20 12
+ 101 2532
= 4896 102
= 0 3905
subst 4898 3891 12 4544 3966
refl 4895
law 4900
subst 4897 12 3891 4899 4901
= 0 4896
addS 20 11
law 4904
subst 4903 4895 4892 4905 4901
subst 4894 4895 4865 4902 4906
= 4890 152
refl 4889
law 4909
subst 4908 22 23 369 4910
subst 4891 4892 4865 4907 4911
addS 21 0
law 4913
subst 4888 4889 4865 4912 4914
intro 4915
gen 4916
mp 4868 4886 4917
gen 4918
gen 4919
mp 27 4863 4920
intro 4921
+ 152 8
= 3891 4923
imp 17 4924
all 4925
= 2 5
ind 17
= 0 1717
refl 5
law 4930
subst 4929 5 0 3552 4931
subst 4380 0 5 4932 1967
mp 4927 4928 4933
s 16
+ 9 20
= 0 4936
spec 14 0 369
spec 13 8 4938
refl 4923
law 4940
subst 4937 4923 4935 4939 4941
= 2532 152
subst 4943 11 16 369 2753
subst 2582 4935 4923 4942 4944
subst 3906 12 4923 4945 4544
intro 4946
gen 4947
mp 4926 4934 4948
gen 4949
mp 19 4922 4950
intro 4951
+ 9 152
s 3891
= 4953 4954
imp 13 4955
all 4956
+ 152 1
= 4958 3573
ind 13
+ 9 1
= 4961 0
subst 3858 0 2 4879 3880
add0 152
law 4964
subst 4962 152 3573 4963 4965
mp 4959 4960 4966
+ 135 9
= 4968 0
s 10
s 2577
= 4971 0
s 12
s 2532
= 4974 152
refl 4973
law 4976
subst 4975 12 3891 4899 4977
= 4971 152
refl 4970
law 4980
subst 4979 10 12 369 4981
subst 4972 4973 4954 4978 4982
addS 9 0
law 4984
subst 4969 4970 4954 4983 4985
intro 4986
gen 4987
mp 4957 4967 4988
gen 4989
mp 15 4952 4990
intro 4991
+ 1 152
= 4993 152
imp 6 4994
all 4995
ind 6
mp 1518 4997 1731
+ 1 9
= 4999 0
s 5
s 1717
= 5002 152
refl 5001
law 5004
subst 5003 5 0 369 5005
addS 1 0
law 5007
subst 5000 5001 152 5006 5008
intro 5009
gen 5010
mp 4996 4998 5011
mp 7 4992 5012
intro 5013
gen 1967
mp 4 5014 5015"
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
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 7 result1
    (link Peanis.Theory.pa target part1.rest 3 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n2) → False)) → False) → (n5 = n1)) → ((((∀ n7 : Nat, (((n2 + n7) = n1) → False)) → False) → (n5 = n2)) → False)) → False) → ((((((∀ n7 : Nat, (((n0 + n7) = n5) → False)) → False) → ((n0 + n4) = n5)) → ((((∀ n7 : Nat, (((n5 + n7) = n0) → False)) → False) → (n4 = 0)) → False)) → False) → (((((((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((n6 = (n0 + n7)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((n6 = (n0 + n7)) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((n6 = (n0 + n7)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((n6 = (n0 + n7)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, ((n0 + n7) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (n3 = 0))) → ((((∃ n7 : Nat, ((n1 + n7) = n2)) → (n5 = n1)) ∧ ((∃ n7 : Nat, ((n2 + n7) = n1)) → (n5 = n2))) → ((((∃ n7 : Nat, ((n0 + n7) = n5)) → ((n0 + n4) = n5)) ∧ ((∃ n7 : Nat, ((n5 + n7) = n0)) → (n4 = 0))) → ((((∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) ∧ (n6 = (n0 + n7)))) ∧ (∃ n7 : Nat, (((Nat.succ n6) + n7) = n2))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (n6 = (n0 + n7))))) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (n6 = (n0 + n7)))) → ((∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) ∧ (n6 = (n0 + n7)))) ∧ (∃ n7 : Nat, (((Nat.succ n6) + n7) = n2))))))))))))))) :=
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
