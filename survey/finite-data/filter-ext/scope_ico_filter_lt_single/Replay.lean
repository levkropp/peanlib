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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 3 9
v n2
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
s 0
+ 25 1
= 26 3
imp 27 5
all 28
imp 29 5
s 9
+ 31 1
= 32 3
imp 33 5
all 34
imp 35 5
= 9 2
imp 37 5
imp 36 38
imp 39 5
imp 40 5
all 41
imp 42 5
= 32 25
imp 44 5
all 45
imp 46 5
imp 47 5
imp 43 48
imp 49 5
= 1 3
imp 50 51
imp 51 50
imp 53 5
imp 52 54
imp 55 5
imp 30 56
imp 24 57
all 58
all 59
all 60
all 61"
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
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 11 9
imp 93 83
all 94
imp 95 83
all 96
= 8 0
= 28 8
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 0
= 107 20
imp 108 83
all 109
imp 110 83
= 107 8
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 0
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 20
+ 127 0
+ 106 8
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
+ 129 0
= 140 21
imp 141 83
all 142
imp 143 83
imp 144 111
all 145
all 146
all 147
s 20
+ 149 0
= 150 9
imp 151 83
all 152
imp 153 83
imp 102 154
all 155
all 156
= 10 8
imp 158 83
all 159
imp 160 83
imp 161 83
all 162
= 0 1
imp 164 83
s 0
= 8 166
imp 167 83
all 168
imp 169 83
imp 165 170
all 171
imp 102 83
= 11 20
imp 174 83
all 175
imp 176 83
imp 173 177
all 178
all 179
imp 98 83
= 150 8
imp 182 83
all 183
imp 184 83
imp 181 185
imp 102 186
all 187
all 188
imp 177 98
imp 102 190
all 191
all 192
imp 154 102
all 194
all 195
= 28 106
imp 197 83
all 198
imp 199 83
imp 200 174
imp 111 164
imp 202 83
imp 201 203
imp 204 83
imp 205 201
all 206
all 207
all 208
= 10 20
imp 210 83
all 211
imp 212 83
imp 173 213
all 214
all 215
imp 185 83
imp 217 177
all 218
all 219
= 106 8
= 20 0
+ 106 20
= 223 11
imp 222 224
imp 221 225
all 226
all 227
all 228
all 229
+ 54 0
= 166 231
all 232
* 1 20
+ 234 0
= 8 235
imp 98 236
all 237
all 238
all 239
v n6
v n5
+ 241 242
= 243 20
+ 121 106
= 245 8
* 241 0
+ 247 121
* 242 0
+ 249 106
+ 248 250
+ 70 8
= 251 252
imp 246 253
imp 244 254
all 255
all 256
all 257
all 258
all 259
all 260
all 261
= 28 21
imp 263 83
all 264
imp 265 83
all 266
all 267
s 223
+ 269 0
= 270 129
imp 271 83
all 272
imp 273 83
imp 185 274
all 275
all 276
all 277
imp 205 202
all 279
all 280
all 281
= 129 20
imp 126 283
= 107 121
imp 285 83
all 286
imp 287 83
= 8 1
imp 288 289
imp 290 83
imp 284 291
imp 292 83
= 10 106
imp 294 83
all 295
imp 296 83
= 8 122
imp 298 83
imp 297 299
imp 300 83
imp 301 83
all 302
imp 303 83
= 122 8
imp 305 83
all 306
imp 307 83
imp 297 83
imp 308 309
imp 310 83
imp 304 311
imp 293 312
all 313
all 314
all 315
all 316
imp 274 185
all 318
all 319
all 320
imp 297 304
imp 308 322
imp 293 323
all 324
all 325
all 326
all 327
= 0 106
s 121
= 10 330
imp 331 83
all 332
imp 333 83
imp 334 83
imp 304 335
imp 336 83
imp 329 337
imp 337 329
hyp
= 11 121
imp 341 83
all 342
imp 343 83
spec 192 0 340
spec 191 106 345
spec 195 0 340
spec 194 106 347
mp 334 348 340
mp 344 346 349
+ 242 0
= 351 121
imp 352 83
all 353
imp 354 83
= 127 106
imp 355 356
= 122 242
imp 358 83
all 359
imp 360 83
= 20 1
imp 361 362
imp 363 83
imp 357 364
imp 365 83
= 10 121
imp 367 83
all 368
imp 369 83
= 8 351
imp 371 83
imp 370 372
imp 373 83
imp 374 83
all 375
imp 376 83
= 351 8
imp 378 83
all 379
imp 380 83
imp 370 83
imp 381 382
imp 383 83
imp 377 384
imp 366 385
+ 241 0
= 387 242
imp 388 83
all 389
imp 390 83
+ 242 8
= 392 121
imp 391 393
= 351 241
imp 395 83
all 396
imp 397 83
imp 398 289
imp 399 83
imp 394 400
imp 401 83
= 8 387
imp 403 83
imp 297 404
imp 405 83
imp 406 83
all 407
imp 408 83
= 387 8
imp 410 83
all 411
imp 412 83
= 10 242
imp 414 83
all 415
imp 416 83
imp 417 83
imp 413 418
imp 419 83
imp 409 420
imp 402 421
all 422
v n7
+ 424 0
= 425 106
imp 426 83
all 427
imp 428 83
+ 241 8
= 430 20
imp 429 431
= 107 424
imp 433 83
all 434
imp 435 83
imp 436 289
imp 437 83
imp 432 438
imp 439 83
= 8 425
imp 441 83
imp 297 442
imp 443 83
imp 444 83
all 445
imp 446 83
= 425 8
imp 448 83
all 449
imp 450 83
imp 451 309
imp 452 83
imp 447 453
imp 440 454
all 455
all 456
spec 316 106 340
spec 457 20 458
spec 423 8 459
spec 386 0 460
mp 293 461 340
mp 304 462 340
mp 308 340 340
intro 464
intro 465
mp 310 463 466
intro 467
dne 468
mp 308 350 469
intro 470
mp 334 340 340
intro 472
intro 473
mp 336 340 474
intro 475
dne 476
mp 334 471 477
intro 478
mp 304 340 340
intro 480
intro 481
mp 336 340 482
intro 483
dne 484
mp 304 479 485
intro 486
mp 337 487 340
intro 488
mp 339 340 489
imp 370 377
imp 381 491
imp 366 492
imp 417 409
imp 413 494
imp 402 495
all 496
imp 297 447
imp 451 498
imp 440 499
all 500
all 501
spec 327 106 340
spec 502 20 503
spec 497 8 504
spec 493 0 505
mp 293 506 340
= 106 0
= 121 0
imp 509 381
spec 104 106 340
spec 510 0 511
= 0 8
refl 0
law 514
subst 513 0 106 340 515
mp 508 512 516
mp 308 507 517
subst 370 106 0 516 340
mp 297 518 519
mp 304 340 520
s 242
= 10 522
imp 523 83
all 524
imp 525 83
s 106
spec 86 527 340
subst 526 106 0 516 528
mp 334 521 529
intro 530
intro 531
mp 338 490 532
intro 533
intro 534
intro 535
gen 536
gen 537
gen 538
gen 539
intro 540
= 20 351
imp 542 83
imp 370 543
imp 544 83
imp 545 83
all 546
imp 547 83
spec 546 0 340
s 392
+ 550 0
+ 242 106
= 551 552
imp 553 83
all 554
imp 555 83
+ 241 20
s 557
+ 558 0
= 559 430
imp 560 83
all 561
imp 562 83
imp 563 185
+ 424 20
s 565
+ 566 0
+ 424 8
= 567 568
imp 569 83
all 570
imp 571 83
imp 572 185
all 573
spec 320 121 340
spec 574 0 575
spec 564 20 576
= 559 8
imp 578 83
all 579
imp 580 83
= 0 552
refl 127
law 583
subst 582 127 106 340 584
= 0 392
refl 122
law 587
subst 586 122 8 340 588
subst 417 8 122 589 340
subst 581 106 127 585 590
mp 556 577 591
mp 297 340 592
mp 298 593 589
intro 594
mp 301 549 595
intro 596
mp 548 340 597
intro 598
gen 599
mp 307 340 600
intro 601
dne 602
intro 603
imp 355 123
imp 361 164
imp 606 83
imp 605 607
imp 608 83
imp 609 605
= 28 242
imp 611 83
all 612
imp 613 83
imp 614 341
= 351 20
imp 616 83
all 617
imp 618 83
imp 619 164
imp 620 83
imp 615 621
imp 622 83
imp 623 615
all 624
spec 208 20 340
spec 625 106 626
spec 610 8 627
mp 293 628 340
+ 330 0
= 630 106
imp 631 83
all 632
imp 633 83
= 122 330
imp 635 83
all 636
imp 637 83
= 351 522
imp 639 83
all 640
imp 641 83
+ 522 0
= 643 8
imp 644 83
all 645
imp 646 83
imp 647 381
imp 642 648
= 387 20
imp 650 83
all 651
imp 652 83
imp 102 413
imp 653 654
all 655
spec 119 106 340
spec 656 527 657
spec 649 20 658
spec 96 106 340
mp 638 659 660
= 630 9
imp 662 83
all 663
imp 664 83
= 643 149
imp 666 83
all 667
imp 668 83
imp 185 647
imp 669 670
s 241
+ 672 0
= 673 20
imp 674 83
all 675
imp 676 83
= 673 8
imp 678 83
all 679
imp 680 83
imp 102 681
imp 677 682
all 683
spec 119 527 340
spec 684 166 685
spec 671 20 686
= 643 9
imp 688 83
all 689
imp 690 83
imp 381 691
spec 156 106 340
spec 692 0 693
mp 308 694 340
mp 665 687 695
mp 297 696 340
mp 634 661 697
mp 126 629 698
mp 283 604 699
intro 700
intro 701
intro 702
gen 703
gen 704
gen 705
gen 706
mp 328 541 707
intro 708
imp 177 83
spec 215 0 340
spec 214 8 711
+ 129 20
s 713
+ 714 0
= 715 713
imp 716 83
all 717
imp 718 83
spec 162 29 340
+ 269 8
+ 721 0
= 722 713
imp 723 83
all 724
imp 725 83
= 715 721
imp 727 83
all 728
imp 729 83
+ 127 106
s 731
+ 732 0
s 245
+ 734 20
= 733 735
imp 736 83
all 737
imp 738 83
+ 735 0
= 740 8
imp 741 83
all 742
imp 743 83
= 733 8
imp 745 83
all 746
imp 747 83
imp 744 748
imp 739 749
+ 552 121
s 751
+ 752 0
= 753 20
imp 754 83
all 755
imp 756 83
= 753 8
imp 758 83
all 759
imp 760 83
imp 102 761
imp 757 762
all 763
s 21
+ 765 0
s 29
spec 119 767 340
spec 764 766 768
spec 750 29 769
+ 767 1
= 771 766
spec 728 1 340
+ 714 1
= 774 0
* 54 8
* 54 20
+ 777 54
+ 776 778
+ 55 779
= 0 721
= 721 0
+ 51 779
* 1 8
+ 234 1
+ 784 785
+ 55 786
+ 783 787
+ 779 786
= 789 779
+ 1 54
= 791 54
* 54 106
+ 793 54
+ 777 794
* 1 106
+ 796 1
+ 234 797
+ 795 798
= 799 795
+ 51 795
+ 55 798
+ 801 802
+ 55 795
= 803 804
imp 800 805
imp 792 806
* 54 121
+ 808 54
+ 793 809
* 1 121
+ 811 1
+ 796 812
+ 810 813
= 814 8
+ 51 810
+ 55 813
+ 816 817
+ 55 8
= 818 819
imp 815 820
imp 792 821
all 822
= 791 20
* 54 242
+ 825 54
+ 808 826
* 1 242
+ 828 1
+ 811 829
+ 827 830
= 831 8
+ 51 827
+ 55 830
+ 833 834
= 835 252
imp 832 836
imp 824 837
all 838
all 839
* 54 241
+ 841 54
+ 825 842
+ 843 106
= 844 8
+ 51 843
+ 55 106
+ 846 847
= 848 252
imp 845 849
imp 824 850
all 851
all 852
all 853
+ 51 121
+ 855 847
= 856 252
imp 246 857
imp 824 858
all 859
all 860
all 861
all 862
+ 1 242
= 864 20
+ 855 250
= 866 252
imp 246 867
imp 865 868
all 869
all 870
all 871
all 872
all 873
spec 261 1 340
spec 874 54 875
spec 863 779 876
spec 854 786 877
spec 840 54 878
spec 823 779 879
spec 807 0 880
spec 6 54 340
mp 792 881 882
+ 778 785
= 884 778
+ 54 1
= 886 54
+ 794 797
= 888 794
+ 55 794
+ 51 797
+ 890 891
= 892 890
imp 889 893
imp 887 894
+ 809 812
= 896 8
+ 55 809
+ 51 812
+ 898 899
= 900 819
imp 897 901
imp 887 902
all 903
= 886 20
+ 826 829
= 906 8
+ 55 826
+ 51 829
+ 908 909
= 910 252
imp 907 911
imp 905 912
all 913
all 914
+ 842 106
= 916 8
+ 55 842
+ 51 106
+ 918 919
= 920 252
imp 917 921
imp 905 922
all 923
all 924
all 925
+ 55 121
+ 927 919
= 928 252
imp 246 929
imp 905 930
all 931
all 932
all 933
all 934
+ 54 242
= 936 20
+ 927 250
= 938 252
imp 246 939
imp 937 940
all 941
all 942
all 943
all 944
all 945
spec 261 54 340
spec 946 1 947
spec 935 778 948
spec 926 785 949
spec 915 54 950
spec 904 778 951
spec 895 8 952
spec 3 54 340
mp 887 953 954
+ 55 54
+ 51 1
+ 956 957
= 958 956
imp 887 959
imp 887 960
= 886 8
= 958 819
imp 962 963
imp 887 964
all 965
= 958 252
imp 962 967
imp 905 968
all 969
all 970
+ 54 106
= 972 8
+ 956 919
= 974 252
imp 973 975
imp 905 976
all 977
all 978
all 979
spec 935 54 948
spec 980 1 981
spec 971 54 982
spec 966 54 983
spec 961 20 984
mp 887 985 954
mp 887 986 954
mp 885 955 987
mp 790 883 988
= 0 787
= 765 783
+ 784 795
= 269 992
+ 992 0
= 721 994
imp 98 995
imp 993 996
= 734 8
= 735 11
imp 222 999
imp 998 1000
all 1001
+ 242 121
s 1003
= 1004 8
+ 1004 20
= 1006 11
imp 222 1007
imp 1005 1008
all 1009
all 1010
spec 229 765 340
spec 1011 0 1012
spec 1002 783 1013
spec 997 787 1014
= 269 0
+ 54 21
+ 54 223
= 1018 0
+ 234 54
+ 784 1020
+ 51 1021
+ 777 1
+ 776 1023
+ 51 1024
+ 1022 1025
+ 1021 1024
= 1027 779
+ 1 1
= 1029 1
+ 796 54
+ 234 1031
+ 793 1
+ 777 1033
+ 1032 1034
= 1035 795
+ 51 1032
+ 51 1034
+ 1037 1038
= 1039 801
imp 1036 1040
imp 1030 1041
+ 811 54
+ 796 1043
+ 808 1
+ 793 1045
+ 1044 1046
= 1047 8
+ 51 1044
+ 51 1046
+ 1049 1050
+ 51 8
= 1051 1052
imp 1048 1053
imp 1030 1054
all 1055
= 1029 20
+ 828 54
+ 811 1058
+ 825 1
+ 808 1060
+ 1059 1061
= 1062 8
+ 51 1059
+ 51 1061
+ 1064 1065
= 1066 252
imp 1063 1067
imp 1057 1068
all 1069
all 1070
* 1 241
+ 1072 54
+ 828 1073
+ 1074 106
= 1075 8
+ 51 1074
+ 1077 919
= 1078 252
imp 1076 1079
imp 1057 1080
all 1081
all 1082
all 1083
+ 855 919
= 1085 252
imp 246 1086
imp 1057 1087
all 1088
all 1089
all 1090
all 1091
spec 874 1 875
spec 1092 1021 1093
spec 1084 1024 1094
spec 1071 1 1095
spec 1056 779 1096
spec 1042 0 1097
spec 3 1 340
mp 1030 1098 1099
+ 1020 1023
= 1101 778
+ 1031 1033
= 1103 794
+ 51 1031
+ 55 1033
+ 1105 1106
= 1107 890
imp 1104 1108
imp 792 1109
+ 1043 1045
= 1111 8
+ 51 1043
+ 55 1045
+ 1113 1114
= 1115 819
imp 1112 1116
imp 792 1117
all 1118
+ 1058 1060
= 1120 8
+ 51 1058
+ 55 1060
+ 1122 1123
= 1124 252
imp 1121 1125
imp 824 1126
all 1127
all 1128
+ 1073 106
= 1130 8
+ 51 1073
+ 1132 847
= 1133 252
imp 1131 1134
imp 824 1135
all 1136
all 1137
all 1138
spec 863 1020 876
spec 1139 1023 1140
spec 1129 54 1141
spec 1119 778 1142
spec 1110 8 1143
mp 792 1144 882
+ 51 54
+ 55 1
+ 1146 1147
= 1148 956
imp 887 1149
imp 792 1150
= 1148 819
imp 962 1152
imp 792 1153
all 1154
= 1148 252
imp 962 1156
imp 824 1157
all 1158
all 1159
+ 1146 847
= 1161 252
imp 973 1162
imp 824 1163
all 1164
all 1165
all 1166
spec 863 54 876
spec 1167 1 1168
spec 1160 54 1169
spec 1155 54 1170
spec 1151 20 1171
mp 792 1172 882
mp 887 1173 954
mp 1102 1145 1174
mp 1028 1100 1175
= 21 1025
= 54 1022
+ 784 1032
= 54 1179
= 223 0
+ 1179 0
= 1018 1182
imp 1181 1183
imp 1180 1184
= 54 8
= 245 0
+ 54 245
= 1188 11
imp 1187 1189
imp 1186 1190
all 1191
+ 54 20
= 1193 11
imp 222 1194
imp 1186 1195
all 1196
all 1197
spec 229 54 340
spec 1198 21 1199
spec 1192 1022 1200
spec 1185 1025 1201
= 54 1021
= 54 0
+ 784 0
= 54 1205
imp 1204 1206
spec 239 0 340
spec 238 54 1208
spec 1207 1021 1209
= 54 1020
= 54 235
imp 1204 1212
+ 796 0
= 8 1214
imp 98 1215
all 1216
spec 239 8 340
spec 1217 54 1218
spec 1213 1020 1219
= 54 54
= 54 1214
imp 1204 1222
+ 811 0
= 8 1224
imp 98 1225
all 1226
spec 239 20 340
spec 1227 54 1228
spec 1223 54 1229
refl 54
law 1231
mp 1221 1230 1232
mp 1211 1220 1233
mp 1203 1210 1234
mp 1178 1202 1235
+ 784 1023
+ 51 1237
+ 776 785
+ 51 1239
+ 1238 1240
+ 1237 1239
= 1242 1024
+ 234 1033
+ 777 797
+ 1244 1245
= 1246 1034
+ 51 1244
+ 51 1245
+ 1248 1249
= 1250 1038
imp 1247 1251
imp 1030 1252
+ 796 1045
+ 793 812
+ 1254 1255
= 1256 8
+ 51 1254
+ 51 1255
+ 1258 1259
= 1260 1052
imp 1257 1261
imp 1030 1262
all 1263
+ 811 1060
+ 808 829
+ 1265 1266
= 1267 8
+ 51 1265
+ 51 1266
+ 1269 1270
= 1271 252
imp 1268 1272
imp 1057 1273
all 1274
all 1275
+ 841 1
+ 828 1277
+ 1278 106
= 1279 8
+ 51 1278
+ 1281 919
= 1282 252
imp 1280 1283
imp 1057 1284
all 1285
all 1286
all 1287
spec 1092 1237 1093
spec 1288 1239 1289
spec 1276 1 1290
spec 1264 1024 1291
spec 1253 0 1292
mp 1030 1293 1099
+ 1023 785
= 1295 1023
+ 1033 797
= 1297 1033
+ 51 1033
+ 55 797
+ 1299 1300
= 1301 1106
imp 1298 1302
imp 792 1303
+ 1045 812
= 1305 8
+ 51 1045
+ 55 812
+ 1307 1308
= 1309 819
imp 1306 1310
imp 792 1311
all 1312
+ 1060 829
= 1314 8
+ 51 1060
+ 55 829
+ 1316 1317
= 1318 252
imp 1315 1319
imp 824 1320
all 1321
all 1322
+ 1277 106
= 1324 8
+ 51 1277
+ 1326 847
= 1327 252
imp 1325 1328
imp 824 1329
all 1330
all 1331
all 1332
spec 863 1023 876
spec 1333 785 1334
spec 1323 54 1335
spec 1313 1023 1336
spec 1304 8 1337
mp 792 1338 882
+ 1147 957
= 1340 1147
imp 1030 1341
imp 887 1342
= 1029 8
= 1340 819
imp 1344 1345
imp 887 1346
all 1347
= 1340 252
imp 1344 1349
imp 905 1350
all 1351
all 1352
+ 1 106
= 1354 8
+ 1147 919
= 1356 252
imp 1355 1357
imp 905 1358
all 1359
all 1360
all 1361
spec 935 1 948
spec 1362 1 1363
spec 1353 54 1364
spec 1348 1 1365
spec 1343 20 1366
mp 887 1367 954
mp 1030 1368 1099
mp 1296 1339 1369
mp 1243 1294 1370
= 8 1240
= 20 1238
+ 784 1244
= 106 1374
+ 1374 0
= 223 1376
imp 222 1377
imp 1375 1378
= 121 8
= 245 11
imp 508 1381
imp 1380 1382
all 1383
= 242 8
+ 242 20
= 1386 11
imp 222 1387
imp 1385 1388
all 1389
all 1390
spec 229 20 340
spec 1391 8 1392
spec 1384 1238 1393
spec 1379 1240 1394
= 0 1374
= 1374 0
+ 1 20
spec 6 20 340
+ 1 1237
+ 1 1244
= 1401 5
= 1244 0
+ 1 1023
+ 1 1033
= 1405 5
= 1033 0
+ 20 1
add0 20
law 1409
= 1033 2
spec 56 20 340
refl 1023
law 1413
subst 1411 777 20 1412 1414
subst 1407 1408 20 1410 1415
refl 1404
law 1417
subst 1406 1023 20 1416 1418
+ 0 1033
= 1244 1420
spec 52 8 340
refl 1237
law 1423
subst 1421 784 1 1422 1424
subst 1403 1404 1398 1419 1425
subst 1403 1398 20 1399 1426
refl 1400
law 1428
subst 1402 1237 20 1427 1429
+ 0 1244
= 1374 1431
spec 52 0 340
refl 1238
law 1434
subst 1432 51 1 1433 1435
subst 1397 1400 1398 1430 1436
subst 1397 1398 20 1399 1437
subst 1396 1238 20 1438 1435
mp 1373 1395 1439
+ 784 1245
= 0 1441
= 1441 0
+ 1 8
spec 6 8 340
+ 1 1239
+ 1 1245
= 1447 5
= 1245 0
+ 8 1
add0 8
law 1451
+ 8 785
+ 20 797
= 1454 28
= 797 0
add0 1
law 1457
= 797 2
spec 52 20 340
refl 785
law 1461
subst 1459 234 1 1460 1462
subst 1456 1029 1 1458 1463
refl 1453
law 1465
subst 1455 785 1 1464 1466
+ 0 797
= 1245 1468
spec 56 8 340
refl 1239
law 1471
subst 1469 776 8 1470 1472
subst 1449 1453 1450 1467 1473
subst 1449 1450 8 1452 1474
refl 1446
law 1476
subst 1448 1239 8 1475 1477
+ 0 1245
= 1441 1479
refl 1240
law 1481
subst 1480 51 1 1433 1482
subst 1443 1446 1444 1478 1483
subst 1443 1444 8 1445 1484
subst 1442 1240 8 1485 1482
mp 1372 1440 1486
subst 1181 1241 1025 1371 1487
mp 1177 1236 1488
subst 1019 1026 783 1176 1489
spec 232 21 340
subst 1016 1017 783 1490 1491
mp 991 1015 1492
+ 776 798
= 0 1494
= 1494 0
add0 0
law 1497
+ 0 786
+ 8 798
= 1500 11
= 798 0
+ 1 785
+ 1 797
= 1504 5
refl 1503
law 1506
subst 1505 785 1 1464 1507
= 798 1468
refl 786
law 1510
subst 1509 784 1 1422 1511
subst 1502 1503 1029 1508 1512
subst 1502 1029 1 1458 1513
refl 1499
law 1515
subst 1501 786 1 1514 1516
+ 0 798
= 1494 1518
spec 56 0 340
refl 787
law 1521
subst 1519 55 0 1520 1522
subst 1496 1499 2 1517 1523
subst 1496 2 0 1498 1524
subst 1495 787 0 1525 1522
mp 990 1493 1526
subst 782 788 780 989 1527
refl 766
law 1529
subst 781 766 780 1528 1530
+ 51 786
+ 780 1532
+ 51 798
+ 804 1534
= 1535 804
imp 800 1536
imp 887 1537
+ 55 810
+ 51 813
+ 1539 1540
= 1541 819
imp 815 1542
imp 887 1543
all 1544
+ 55 827
+ 51 830
+ 1546 1547
= 1548 252
imp 832 1549
imp 905 1550
all 1551
all 1552
+ 55 843
+ 1554 919
= 1555 252
imp 845 1556
imp 905 1557
all 1558
all 1559
all 1560
spec 935 779 948
spec 1561 786 1562
spec 1553 54 1563
spec 1545 779 1564
spec 1538 0 1565
mp 887 1566 954
mp 790 1567 988
= 1 1532
= 767 780
+ 776 795
= 714 1571
= 1 0
+ 1571 0
= 774 1574
imp 1573 1575
imp 1572 1576
= 732 8
+ 732 1
= 1579 11
imp 1573 1580
imp 1578 1581
all 1582
= 752 8
+ 752 20
= 1585 11
imp 222 1586
imp 1584 1587
all 1588
all 1589
spec 229 767 340
spec 1590 1 1591
spec 1583 780 1592
spec 1577 1532 1593
= 714 0
+ 54 29
+ 54 713
= 1597 0
+ 55 1024
+ 1022 1599
+ 55 1034
+ 1037 1601
= 1602 804
imp 1036 1603
imp 792 1604
+ 55 1046
+ 1049 1606
= 1607 819
imp 1048 1608
imp 792 1609
all 1610
+ 55 1061
+ 1064 1612
= 1613 252
imp 1063 1614
imp 824 1615
all 1616
all 1617
+ 1077 847
= 1619 252
imp 1076 1620
imp 824 1621
all 1622
all 1623
all 1624
spec 863 1021 876
spec 1625 1024 1626
spec 1618 54 1627
spec 1611 779 1628
spec 1605 0 1629
mp 792 1630 882
mp 1028 1631 1175
= 29 1599
= 713 0
= 1597 1182
imp 1634 1635
imp 1180 1636
= 731 0
+ 54 731
= 1639 11
imp 1638 1640
imp 1186 1641
all 1642
spec 1198 29 1199
spec 1643 1022 1644
spec 1637 1599 1645
mp 1178 1646 1235
+ 55 1237
+ 1648 1240
+ 55 1244
+ 1650 1249
= 1651 1601
imp 1247 1652
imp 887 1653
+ 55 1254
+ 1655 1259
= 1656 819
imp 1257 1657
imp 887 1658
all 1659
+ 55 1265
+ 1661 1270
= 1662 252
imp 1268 1663
imp 905 1664
all 1665
all 1666
+ 55 1278
+ 1668 919
= 1669 252
imp 1280 1670
imp 905 1671
all 1672
all 1673
all 1674
spec 935 1237 948
spec 1675 1239 1676
spec 1667 54 1677
spec 1660 1024 1678
spec 1654 0 1679
mp 887 1680 954
mp 1243 1681 1370
= 28 1648
+ 776 1244
= 129 1684
+ 1684 0
= 713 1686
imp 222 1687
imp 1685 1688
= 127 8
= 731 11
imp 508 1691
imp 1690 1692
all 1693
= 552 8
+ 552 20
= 1696 11
imp 222 1697
imp 1695 1698
all 1699
all 1700
spec 229 28 340
spec 1701 8 1702
spec 1694 1648 1703
spec 1689 1240 1704
= 129 0
+ 1238 787
+ 1237 786
= 1708 1237
+ 1244 798
= 1710 1244
+ 1248 802
= 1712 1650
imp 1711 1713
imp 792 1714
+ 1254 813
= 1716 8
+ 1258 817
= 1718 819
imp 1717 1719
imp 792 1720
all 1721
+ 1265 830
= 1723 8
+ 1269 834
= 1725 252
imp 1724 1726
imp 824 1727
all 1728
all 1729
+ 1281 847
= 1731 252
imp 1280 1732
imp 824 1733
all 1734
all 1735
all 1736
spec 863 1237 876
spec 1737 786 1738
spec 1730 54 1739
spec 1722 1237 1740
spec 1715 0 1741
mp 792 1742 882
+ 1299 891
= 1744 1299
imp 1298 1745
imp 1030 1746
+ 1307 899
= 1748 1052
imp 1306 1749
imp 1030 1750
all 1751
+ 1316 909
= 1753 252
imp 1315 1754
imp 1057 1755
all 1756
all 1757
+ 1326 919
= 1759 252
imp 1325 1760
imp 1057 1761
all 1762
all 1763
all 1764
spec 1092 1023 1093
spec 1765 785 1766
spec 1758 1 1767
spec 1752 1023 1768
spec 1747 8 1769
mp 1030 1770 1099
mp 1296 1771 1369
mp 1709 1743 1772
= 129 1376
imp 98 1774
imp 1375 1775
= 127 11
imp 222 1777
imp 1380 1778
all 1779
spec 1391 0 1392
spec 1780 1238 1781
spec 1776 787 1782
mp 1373 1783 1439
mp 990 1784 1526
subst 1706 1707 1648 1773 1785
mp 1683 1705 1786
mp 1372 1787 1486
subst 1634 1649 1599 1682 1788
mp 1633 1647 1789
subst 1598 1600 780 1632 1790
spec 232 29 340
subst 1595 1596 780 1791 1792
mp 1570 1594 1793
= 1 786
= 1 1205
imp 1573 1796
spec 238 1 1208
spec 1797 786 1798
= 1 785
= 1 235
imp 1573 1801
spec 1217 1 1218
spec 1802 785 1803
= 1 1
= 1 1214
imp 1573 1806
spec 1227 1 1228
spec 1807 1 1808
refl 1
law 1810
mp 1805 1809 1811
mp 1800 1804 1812
mp 1795 1799 1813
mp 1569 1794 1814
subst 775 1533 780 1568 1815
subst 775 780 766 1531 1816
mp 772 773 1817
intro 1818
mp 730 770 1819
+ 734 0
= 1821 127
imp 1822 83
all 1823
imp 1824 83
+ 127 8
= 740 1826
imp 1827 83
all 1828
imp 1829 83
imp 102 1830
imp 1825 1831
+ 1004 0
= 1833 552
imp 1834 83
all 1835
imp 1836 83
+ 1006 0
+ 552 8
= 1838 1839
imp 1840 83
all 1841
imp 1842 83
imp 102 1843
imp 1837 1844
all 1845
s 243
+ 1847 0
= 1848 106
imp 1849 83
all 1850
imp 1851 83
+ 1847 20
+ 1853 0
= 1854 129
imp 1855 83
all 1856
imp 1857 83
imp 102 1858
imp 1852 1859
all 1860
all 1861
spec 138 765 340
spec 1862 28 1863
spec 1846 0 1864
spec 1832 8 1865
mp 274 1866 340
mp 177 1867 340
mp 726 1820 1868
mp 719 720 1869
intro 1870
mp 710 712 1871
intro 1872
gen 1873
gen 1874
gen 1875
mp 321 709 1876
intro 1877
= 150 121
imp 1879 83
all 1880
imp 1881 83
imp 1882 83
imp 619 1883
imp 1884 83
imp 361 83
= 0 20
refl 8
law 1888
subst 1887 8 122 340 1889
= 387 430
imp 1891 83
all 1892
imp 1893 83
spec 267 121 340
spec 1894 0 1895
subst 413 122 8 1890 1896
mp 619 340 1897
+ 527 0
= 1899 8
imp 1900 83
all 1901
imp 1902 83
+ 241 121
= 10 1904
imp 1905 83
all 1906
imp 1907 83
imp 185 563
imp 185 572
all 1910
spec 277 121 340
spec 1911 0 1912
spec 1909 20 1913
mp 297 1914 340
subst 1908 122 8 1890 1915
subst 1903 127 106 340 1916
mp 1882 1898 1917
intro 1918
intro 1919
imp 391 352
imp 398 164
imp 1922 83
imp 1921 1923
imp 1924 83
imp 1925 1921
= 28 241
imp 1927 83
all 1928
imp 1929 83
= 11 242
imp 1930 1931
imp 653 164
imp 1933 83
imp 1932 1934
imp 1935 83
imp 1936 1932
all 1937
spec 208 106 340
spec 1938 121 1939
spec 1926 20 1940
mp 366 1941 340
= 643 121
imp 1943 83
all 1944
imp 1945 83
= 387 672
imp 1947 83
all 1948
imp 1949 83
imp 681 413
imp 1950 1951
= 425 20
imp 1953 83
all 1954
imp 1955 83
imp 102 451
imp 1956 1957
all 1958
spec 119 121 340
spec 1959 330 1960
spec 1952 106 1961
spec 96 121 340
mp 642 1962 1963
imp 381 83
imp 1965 417
spec 215 106 340
spec 1966 121 1967
mp 1886 1968 340
mp 1946 1964 1969
mp 355 1942 1970
mp 356 1920 1971
mp 1885 340 1972
intro 1973
spec 162 0 340
= 10 1
imp 1976 83
all 1977
imp 1978 83
= 150 1
imp 1980 83
all 1981
imp 1982 83
imp 91 185
imp 1983 1984
= 1899 20
imp 1986 83
all 1987
imp 1988 83
imp 102 1903
imp 1989 1990
all 1991
spec 119 166 340
spec 1992 1 1993
spec 1985 0 1994
imp 1925 1922
imp 1936 1933
all 1997
spec 281 106 340
spec 1998 121 1999
spec 1996 20 2000
mp 366 2001 340
mp 361 2002 340
subst 185 20 1 2003 340
mp 1979 1995 2004
spec 91 0 340
mp 91 2005 2006
mp 161 1975 2007
intro 2008
dne 2009
mp 1885 340 2010
intro 2011
mp 1886 1974 2012
intro 2013
dne 2014
intro 2015
mp 298 340 340
intro 2017
intro 2018
mp 300 340 2019
intro 2020
dne 2021
mp 298 2016 2022
intro 2023
mp 297 340 340
intro 2025
intro 2026
mp 300 340 2027
intro 2028
dne 2029
mp 297 2024 2030
mp 1885 340 2031
intro 2032
gen 2033
mp 303 340 2034
intro 2035
dne 2036
intro 2037
intro 2038
gen 2039
gen 2040
gen 2041
gen 2042
mp 317 1878 2043
intro 2044
mp 202 340 340
intro 2046
intro 2047
mp 204 340 2048
intro 2049
dne 2050
mp 111 2051 340
intro 2052
intro 2053
gen 2054
gen 2055
gen 2056
mp 282 2045 2057
intro 2058
= 140 223
imp 2060 83
all 2061
imp 2062 83
imp 2063 83
= 128 8
imp 2065 83
all 2066
imp 2067 83
imp 2068 83
= 10 127
imp 2070 83
all 2071
imp 2072 83
imp 2069 2073
spec 215 28 340
spec 2074 21 2075
+ 8 223
s 2077
+ 2078 0
= 2079 2077
imp 2080 83
all 2081
imp 2082 83
+ 0 21
spec 162 2084 340
+ 149 129
+ 2086 0
= 2087 2077
imp 2088 83
all 2089
imp 2090 83
= 2079 2086
imp 2092 83
all 2093
imp 2094 83
+ 20 245
s 2096
+ 2097 0
+ 527 127
= 2098 2099
imp 2100 83
all 2101
imp 2102 83
+ 2099 0
= 2104 8
imp 2105 83
all 2106
imp 2107 83
= 2098 8
imp 2109 83
all 2110
imp 2111 83
imp 2108 2112
imp 2103 2113
+ 106 1003
s 2115
+ 2116 0
= 2117 20
imp 2118 83
all 2119
imp 2120 83
= 2117 8
imp 2122 83
all 2123
imp 2124 83
imp 102 2125
imp 2121 2126
all 2127
+ 9 28
s 2084
spec 119 2130 340
spec 2128 2129 2131
spec 2114 2084 2132
+ 2130 1
= 2134 2129
spec 2093 1 340
+ 2078 1
= 2137 0
= 0 2086
= 2086 0
+ 776 1020
+ 51 2141
+ 2142 1648
+ 2141 1237
= 2144 779
+ 777 1031
+ 2146 1244
= 2147 795
+ 51 2146
+ 2149 1650
= 2150 804
imp 2148 2151
imp 792 2152
+ 793 1043
+ 2154 1254
= 2155 8
+ 51 2154
+ 2157 1655
= 2158 819
imp 2156 2159
imp 792 2160
all 2161
+ 808 1058
+ 2163 1265
= 2164 8
+ 51 2163
+ 2166 1661
= 2167 252
imp 2165 2168
imp 824 2169
all 2170
all 2171
+ 825 1073
+ 2173 106
= 2174 8
+ 51 2173
+ 2176 847
= 2177 252
imp 2175 2178
imp 824 2179
all 2180
all 2181
all 2182
spec 863 2141 876
spec 2183 1237 2184
spec 2172 54 2185
spec 2162 779 2186
spec 2153 0 2187
mp 792 2188 882
+ 55 1031
+ 2190 1299
= 2191 890
imp 1104 2192
imp 887 2193
+ 55 1043
+ 2195 1307
= 2196 819
imp 1112 2197
imp 887 2198
all 2199
+ 55 1058
+ 2201 1316
= 2202 252
imp 1121 2203
imp 905 2204
all 2205
all 2206
+ 55 1073
+ 2208 919
= 2209 252
imp 1131 2210
imp 905 2211
all 2212
all 2213
all 2214
spec 935 1020 948
spec 2215 1023 2216
spec 2207 54 2217
spec 2200 778 2218
spec 2194 8 2219
mp 887 2220 954
mp 1102 2221 1174
mp 2145 2189 2222
= 9 2142
+ 784 2146
= 149 2225
+ 2225 0
= 2086 2227
imp 1706 2228
imp 2226 2229
= 527 8
= 127 0
= 2099 11
imp 2232 2233
imp 2231 2234
all 2235
= 330 8
+ 330 20
= 2238 11
imp 222 2239
imp 2237 2240
all 2241
all 2242
spec 229 9 340
spec 2243 28 2244
spec 2236 2142 2245
spec 2230 1648 2246
= 149 0
+ 54 8
= 1193 0
+ 1022 1240
+ 1021 1239
= 2252 2141
+ 1032 1245
= 2254 2146
+ 1037 1249
= 2256 2149
imp 2255 2257
imp 1030 2258
+ 1044 1255
= 2260 8
+ 1049 1259
= 2262 1052
imp 2261 2263
imp 1030 2264
all 2265
+ 1059 1266
= 2267 8
+ 1064 1270
= 2269 252
imp 2268 2270
imp 1057 2271
all 2272
all 2273
spec 1084 1239 1094
spec 2274 1 2275
spec 2266 2141 2276
spec 2259 0 2277
mp 1030 2278 1099
+ 1020 785
= 2280 1020
+ 1031 797
= 2282 1031
+ 1105 1300
= 2284 2190
imp 2283 2285
imp 792 2286
+ 1043 812
= 2288 8
+ 1113 1308
= 2290 819
imp 2289 2291
imp 792 2292
all 2293
+ 1058 829
= 2295 8
+ 1122 1317
= 2297 252
imp 2296 2298
imp 824 2299
all 2300
all 2301
spec 1139 785 1140
spec 2302 54 2303
spec 2294 1020 2304
spec 2287 8 2305
mp 792 2306 882
+ 1146 957
= 2308 1146
imp 887 2309
imp 1030 2310
= 2308 1052
imp 962 2312
imp 1030 2313
all 2314
= 2308 252
imp 962 2316
imp 1057 2317
all 2318
all 2319
+ 1146 919
= 2321 252
imp 973 2322
imp 1057 2323
all 2324
all 2325
all 2326
spec 1092 54 1093
spec 2327 1 2328
spec 2320 1 2329
spec 2315 54 2330
spec 2311 20 2331
mp 1030 2332 1099
mp 887 2333 954
mp 2281 2307 2334
mp 2253 2279 2335
= 1193 1182
imp 222 2337
imp 1180 2338
= 972 11
imp 508 2340
imp 1186 2341
all 2342
spec 1198 8 1199
spec 2343 1022 2344
spec 2339 1240 2345
mp 1178 2346 1235
mp 1372 2347 1486
subst 2250 2251 2142 2336 2348
spec 232 8 340
subst 2248 2249 2142 2349 2350
mp 2224 2247 2351
mp 1683 2352 1786
subst 2140 2143 780 2223 2353
refl 2129
law 2355
subst 2139 2129 780 2354 2356
= 2130 780
= 2078 1571
= 2137 1574
imp 1573 2360
imp 2359 2361
= 2097 8
+ 2097 1
= 2364 11
imp 1573 2365
imp 2363 2366
all 2367
= 2116 8
+ 2116 20
= 2370 11
imp 222 2371
imp 2369 2372
all 2373
all 2374
spec 229 2130 340
spec 2375 1 2376
spec 2368 780 2377
spec 2362 1532 2378
= 2078 0
+ 54 2084
+ 54 2077
= 2382 0
= 2084 1599
= 2077 0
= 2382 1182
imp 2385 2386
imp 1180 2387
= 2096 0
+ 54 2096
= 2390 11
imp 2389 2391
imp 1186 2392
all 2393
spec 1198 2084 1199
spec 2394 1022 2395
spec 2388 1599 2396
mp 1178 2397 1235
+ 787 1025
+ 786 1024
= 2400 1024
+ 798 1034
= 2402 1034
+ 802 1038
= 2404 1601
imp 2403 2405
imp 887 2406
+ 813 1046
= 2408 8
+ 817 1050
= 2410 819
imp 2409 2411
imp 887 2412
all 2413
+ 830 1061
= 2415 8
+ 834 1065
= 2417 252
imp 2416 2418
imp 905 2419
all 2420
all 2421
+ 1072 1
+ 828 2423
+ 2424 106
= 2425 8
+ 55 2424
+ 2427 919
= 2428 252
imp 2426 2429
imp 905 2430
all 2431
all 2432
all 2433
spec 935 786 948
spec 2434 1024 2435
spec 2422 54 2436
spec 2414 1024 2437
spec 2407 0 2438
mp 887 2439 954
+ 785 1023
= 2441 1023
+ 797 1033
= 2443 1033
+ 891 1106
= 2445 1106
imp 2444 2446
imp 792 2447
+ 812 1045
= 2449 8
+ 899 1114
= 2451 819
imp 2450 2452
imp 792 2453
all 2454
+ 829 1060
= 2456 8
+ 909 1123
= 2458 252
imp 2457 2459
imp 824 2460
all 2461
all 2462
+ 2423 106
= 2464 8
+ 51 2423
+ 2466 847
= 2467 252
imp 2465 2468
imp 824 2469
all 2470
all 2471
all 2472
spec 863 785 876
spec 2473 1023 2474
spec 2463 54 2475
spec 2455 1023 2476
spec 2448 8 2477
mp 792 2478 882
+ 957 1147
= 2480 1147
imp 1030 2481
imp 792 2482
= 2480 819
imp 1344 2484
imp 792 2485
all 2486
= 2480 252
imp 1344 2488
imp 824 2489
all 2490
all 2491
+ 957 847
= 2493 252
imp 1355 2494
imp 824 2495
all 2496
all 2497
all 2498
spec 863 1 876
spec 2499 1 2500
spec 2492 54 2501
spec 2487 1 2502
spec 2483 20 2503
mp 792 2504 882
mp 1030 2505 1099
mp 2442 2479 2506
mp 2401 2440 2507
= 8 1494
+ 1494 0
= 2077 2510
imp 1181 2511
imp 2509 2512
= 2096 11
imp 1187 2514
imp 40 2515
all 2516
spec 229 0 340
spec 228 21 2518
spec 2517 787 2519
spec 2513 1025 2520
mp 990 2521 1526
mp 1177 2522 1488
subst 2385 2399 1599 2508 2523
mp 2384 2398 2524
subst 2383 1600 780 1632 2525
spec 232 2084 340
subst 2380 2381 780 2526 2527
mp 2358 2379 2528
mp 1569 2529 1814
subst 2138 1533 780 1568 2530
subst 2138 780 2129 2357 2531
mp 2135 2136 2532
intro 2533
mp 2095 2133 2534
= 2104 21
imp 2536 83
all 2537
imp 2538 83
imp 2068 2539
imp 1989 2540
+ 2238 0
= 2542 129
imp 2543 83
all 2544
imp 2545 83
imp 102 2546
imp 634 2547
all 2548
= 643 106
imp 2550 83
all 2551
imp 2552 83
+ 522 20
+ 2554 0
= 2555 129
imp 2556 83
all 2557
imp 2558 83
imp 102 2559
imp 2553 2560
all 2561
all 2562
spec 138 9 340
spec 2563 0 2564
spec 2549 28 2565
spec 2541 21 2566
mp 185 2567 340
mp 2063 2568 340
mp 2091 2535 2569
mp 2083 2085 2570
intro 2571
mp 2064 2076 2572
intro 2573
gen 2574
gen 2575
gen 2576
mp 278 2059 2577
intro 2578
= 766 20
imp 2580 83
all 2581
imp 2582 83
imp 2583 83
= 270 8
imp 2585 83
all 2586
imp 2587 83
imp 2588 83
= 11 223
imp 2590 83
all 2591
imp 2592 83
imp 2589 2593
spec 219 11 340
spec 2594 8 2595
= 150 20
imp 2597 83
all 2598
imp 2599 83
spec 162 8 340
= 150 765
imp 2602 83
all 2603
imp 2604 83
= 1899 269
imp 2606 83
all 2607
imp 2608 83
imp 2588 1903
imp 2609 2610
= 630 20
imp 2612 83
all 2613
imp 2614 83
= 630 8
imp 2616 83
all 2617
imp 2618 83
imp 102 2619
imp 2615 2620
all 2621
spec 119 9 340
spec 2622 12 2623
spec 2611 8 2624
spec 2603 0 340
+ 149 8
= 2627 0
+ 776 54
+ 55 2629
= 0 765
= 765 0
+ 54 11
= 1017 0
+ 784 54
+ 51 2635
+ 776 1
+ 55 2637
+ 2636 2638
+ 2635 2637
= 2640 2629
+ 51 1020
+ 55 1023
+ 2642 2643
+ 55 778
= 2644 2645
imp 1102 2646
imp 792 2647
= 1103 8
= 1107 819
imp 2649 2650
imp 792 2651
all 2652
= 1115 252
imp 1112 2654
imp 824 2655
all 2656
all 2657
+ 1058 106
= 2659 8
+ 1122 847
= 2661 252
imp 2660 2662
imp 824 2663
all 2664
all 2665
all 2666
spec 863 2635 876
spec 2667 2637 2668
spec 2658 54 2669
spec 2653 2629 2670
spec 2648 0 2671
mp 792 2672 882
spec 1151 8 1171
mp 792 2674 882
mp 887 2675 954
mp 2641 2673 2676
= 11 2638
= 54 2636
= 21 0
+ 1021 0
= 1017 2681
imp 2680 2682
imp 1203 2683
= 1018 11
imp 1181 2685
imp 1186 2686
all 2687
spec 1198 11 1199
spec 2688 2636 2689
spec 2684 2638 2690
= 54 2635
spec 1207 2635 1209
spec 1213 54 1219
mp 1221 2694 1232
mp 2692 2693 2695
mp 2679 2691 2696
+ 51 2637
+ 784 1
+ 55 2699
+ 2698 2700
+ 2637 2699
= 2702 2637
+ 51 1023
+ 55 785
+ 2704 2705
= 2706 2643
imp 1296 2707
imp 792 2708
= 1297 8
= 1301 819
imp 2710 2711
imp 792 2712
all 2713
= 1309 252
imp 1306 2715
imp 824 2716
all 2717
all 2718
+ 1060 106
= 2720 8
+ 1316 847
= 2722 252
imp 2721 2723
imp 824 2724
all 2725
all 2726
all 2727
spec 863 2637 876
spec 2728 2699 2729
spec 2719 54 2730
spec 2714 2637 2731
spec 2709 0 2732
mp 792 2733 882
spec 1343 8 1366
mp 887 2735 954
mp 1030 2736 1099
mp 2703 2734 2737
= 0 2700
= 8 2698
= 20 1237
+ 1237 0
= 21 2742
imp 98 2743
imp 2741 2744
all 1780
spec 229 8 340
spec 2746 0 2747
spec 227 2698 2748
spec 2745 2700 2749
= 0 1237
= 1237 0
+ 1 2637
= 1404 5
= 1023 0
= 1023 2
refl 2637
law 2757
subst 2756 776 8 1470 2758
subst 2755 1450 8 1452 2759
refl 2753
law 2761
subst 2754 2637 8 2760 2762
+ 0 1023
= 1237 2764
refl 2698
law 2766
subst 2765 51 1 1433 2767
subst 2752 2753 1444 2763 2768
subst 2752 1444 8 1445 2769
subst 2751 2698 8 2770 2767
mp 2740 2750 2771
= 0 1239
= 1239 0
+ 0 2699
= 1453 11
= 785 0
= 785 2
refl 2699
law 2779
subst 2778 784 1 1422 2780
subst 2777 1029 1 1458 2781
refl 2775
law 2783
subst 2776 2699 1 2782 2784
+ 0 785
= 1239 2786
refl 2700
law 2788
subst 2787 55 0 1520 2789
subst 2774 2775 2 2785 2790
subst 2774 2 0 1498 2791
subst 2773 2700 0 2792 2789
mp 2739 2772 2793
subst 2680 2701 2638 2738 2794
mp 2678 2697 2795
subst 2634 2639 2630 2677 2796
spec 232 11 340
subst 2632 2633 2630 2797 2798
refl 12
law 2800
subst 2631 12 2630 2799 2801
+ 51 2629
+ 2803 2700
+ 2629 2699
= 2805 2629
+ 51 778
+ 2807 2705
= 2808 2645
imp 885 2809
imp 792 2810
= 888 8
+ 51 794
+ 2813 1300
= 2814 819
imp 2812 2815
imp 792 2816
all 2817
+ 51 809
+ 2819 1308
= 2820 252
imp 897 2821
imp 824 2822
all 2823
all 2824
+ 826 106
= 2826 8
+ 51 826
+ 2828 847
= 2829 252
imp 2827 2830
imp 824 2831
all 2832
all 2833
all 2834
spec 863 2629 876
spec 2835 2699 2836
spec 2825 54 2837
spec 2818 2629 2838
spec 2811 0 2839
mp 792 2840 882
spec 961 8 984
mp 887 2842 954
mp 887 2843 954
mp 2806 2841 2844
= 9 2803
+ 784 778
= 149 2847
+ 2847 0
= 2627 2849
imp 98 2850
imp 2848 2851
+ 527 20
= 2853 11
imp 222 2854
imp 2231 2855
all 2856
spec 2243 0 2244
spec 2857 2803 2858
spec 2852 2700 2859
+ 2636 2698
+ 2642 2704
= 2862 2807
imp 1102 2863
imp 1030 2864
+ 1105 1299
= 2866 1052
imp 2649 2867
imp 1030 2868
all 2869
+ 1113 1307
= 2871 252
imp 1112 2872
imp 1057 2873
all 2874
all 2875
+ 1122 919
= 2877 252
imp 2660 2878
imp 1057 2879
all 2880
all 2881
all 2882
spec 1092 2635 1093
spec 2883 2637 2884
spec 2876 1 2885
spec 2870 2629 2886
spec 2865 0 2887
mp 1030 2888 1099
mp 2641 2889 2676
= 1193 2681
imp 222 2891
imp 1203 2892
spec 2343 2636 2344
spec 2893 2698 2894
mp 2679 2895 2696
mp 2740 2896 2771
subst 2250 2861 2803 2890 2897
subst 2248 2249 2803 2898 2350
mp 2846 2860 2899
mp 2739 2900 2793
subst 2628 2804 2630 2845 2901
subst 2628 2630 12 2802 2902
mp 13 2626 2903
intro 2904
mp 2605 2625 2905
mp 2583 2906 340
mp 2600 2601 2907
intro 2908
mp 2584 2596 2909
gen 2910
gen 2911
mp 268 2579 2912
intro 2913
* 424 8
+ 2915 242
* 241 8
+ 2917 121
+ 2916 2918
= 2919 0
* 243 0
+ 2921 245
+ 424 241
* 2923 8
+ 2924 1003
= 2925 0
+ 70 245
* 106 8
+ 2928 1003
+ 2928 0
= 2929 2930
refl 2927
law 2932
subst 2931 245 8 340 2933
+ 64 1003
= 2925 2935
refl 2922
law 2937
subst 2936 243 20 340 2938
subst 2926 2927 252 2934 2939
* 0 242
* 0 241
+ 106 121
+ 2942 2943
+ 2941 2944
= 0 2925
+ 2941 2942
+ 2947 2943
* 8 241
* 8 424
+ 2949 2950
+ 2951 0
+ 2950 0
+ 2949 2953
= 2952 2954
* 20 424
+ 2956 8
+ 2957 0
+ 2956 11
= 2958 2959
all 2960
spec 26 2941 340
spec 2961 2942 2962
spec 2955 2943 2963
+ 2947 245
+ 2951 1003
= 2966 2952
+ 0 242
= 351 2968
spec 18 121 340
spec 2969 106 2970
refl 2965
law 2972
subst 2967 245 2943 2971 2973
+ 0 1003
= 2925 2975
= 2924 0
+ 242 241
* 2978 0
+ 241 424
* 2980 8
= 2981 0
+ 249 247
+ 2917 2915
= 2984 0
+ 2941 247
+ 2949 2915
+ 2949 0
= 2987 2988
* 424 0
* 0 424
= 2990 2991
spec 66 241 340
spec 2992 0 2993
refl 2986
law 2995
subst 2989 247 2942 2994 2996
+ 0 2915
= 2984 2998
= 247 2942
spec 66 242 340
spec 3000 0 3001
refl 2983
law 3003
subst 2999 249 2941 3002 3004
subst 2985 2986 2947 2997 3005
* 2980 0
+ 247 2990
= 3007 3008
* 568 0
+ 2990 59
= 3010 3011
all 3012
spec 80 242 340
spec 3013 241 3014
spec 3009 0 3015
subst 2982 2983 2947 3006 3016
= 2924 64
+ 0 424
= 425 3019
spec 18 241 340
spec 3020 242 3021
refl 2921
law 3023
subst 3018 243 2978 3022 3024
subst 2977 2979 2947 3017 3025
subst 2976 2921 2947 3026 2938
subst 2926 2965 2948 2974 3027
subst 2926 2948 2945 2964 3028
subst 2946 2922 2945 3029 2938
+ 2942 121
+ 2941 106
+ 3031 3032
+ 2950 242
+ 2949 121
+ 3034 3035
= 3036 0
+ 2941 2943
+ 2942 3038
+ 2950 2988
= 3040 2954
v n8
* 20 3042
+ 3043 11
+ 3043 0
+ 8 3045
= 3044 3046
all 3047
spec 37 2942 340
spec 3048 2941 3049
spec 3041 2943 3050
+ 121 3032
+ 2942 3052
+ 242 3035
+ 2950 3054
= 3055 2953
= 3054 0
+ 2941 245
+ 2949 1003
= 3059 2988
refl 3058
law 3061
subst 3060 245 2943 2971 3062
+ 242 2988
+ 2949 351
= 3064 3065
+ 241 11
+ 8 387
= 3067 3068
all 3069
spec 37 121 340
spec 3070 2941 3071
spec 3066 106 3072
subst 3057 3058 3038 3063 3073
refl 3053
law 3075
subst 3056 3052 3038 3074 3076
+ 3034 0
+ 2950 351
= 3078 3079
+ 3043 8
+ 3081 0
= 3082 3044
all 3083
spec 26 2942 340
spec 3084 121 3085
spec 3080 3032 3086
subst 3037 3053 3039 3077 3087
subst 3037 3039 2945 3051 3088
+ 3031 250
+ 3034 2918
= 3091 3078
+ 0 121
= 2918 3093
refl 250
law 3095
subst 3094 249 2941 3002 3096
refl 3090
law 3098
subst 3092 250 3032 3097 3099
+ 0 2918
= 2919 3101
= 2916 2968
refl 248
law 3104
subst 3103 247 2942 2994 3105
refl 251
law 3107
subst 3102 248 3031 3106 3108
subst 2920 3090 3033 3100 3109
subst 2920 3033 2945 3089 3110
subst 2920 2945 2922 3030 3111
subst 2920 2922 252 2940 3112
intro 3113
intro 3114
gen 3115
gen 3116
gen 3117
gen 3118
gen 3119
gen 3120
gen 3121
mp 262 2914 3122
intro 3123
+ 796 8
= 0 3125
= 3125 0
spec 6 0 340
= 3125 16
refl 235
law 3130
subst 3129 234 1 1460 3131
subst 3127 5 0 3128 3132
subst 3126 235 0 3133 3131
subst 222 0 235 3134 340
intro 3135
gen 3136
gen 3137
gen 3138
mp 240 3124 3139
intro 3140
= 9 0
+ 0 54
spec 18 0 340
spec 17 54 3144
+ 8 54
= 0 3146
= 3146 0
s 2
s 1450
= 3150 166
refl 3149
law 3152
subst 3151 2 0 1498 3153
addS 0 1
law 3155
subst 3148 3149 166 3154 3156
refl 3143
law 3158
subst 3147 3143 166 3157 3159
subst 3142 3143 231 3145 3160
gen 3161
mp 233 3141 3162
intro 3163
+ 8 20
+ 20 106
= 3166 28
refl 3165
law 3168
subst 3167 20 0 340 3169
+ 0 106
= 245 3171
refl 223
law 3173
subst 3172 106 8 340 3174
subst 1187 3165 11 3170 3175
intro 3176
intro 3177
gen 3178
gen 3179
gen 3180
gen 3181
mp 230 3164 3182
intro 3183
mp 710 712 340
mp 185 340 3185
intro 3186
dne 3187
intro 3188
gen 3189
gen 3190
mp 220 3184 3191
intro 3192
imp 513 83
spec 188 0 340
spec 187 8 3195
imp 115 83
= 11 106
imp 3198 83
all 3199
imp 3200 83
imp 3197 3201
spec 179 8 340
spec 3202 0 3203
mp 173 3204 340
mp 177 3196 3205
imp 222 115
spec 104 8 340
spec 3207 0 3208
subst 513 0 8 340 515
mp 98 3209 3210
mp 102 340 3211
intro 3212
mp 3194 3206 3213
intro 3214
gen 3215
gen 3216
mp 216 3193 3217
intro 3218
mp 201 340 340
intro 3220
intro 3221
mp 204 340 3222
intro 3223
dne 3224
mp 200 3225 340
intro 3226
intro 3227
gen 3228
gen 3229
gen 3230
mp 209 3219 3231
intro 3232
+ 20 54
+ 3234 0
= 3235 3146
imp 3236 83
all 3237
imp 3238 83
+ 121 8
+ 3240 0
= 3241 21
imp 3242 83
all 3243
imp 3244 83
= 122 20
imp 3246 83
all 3247
imp 3248 83
imp 3245 3249
all 3250
spec 147 8 340
spec 3251 0 3252
spec 145 54 3253
= 150 3146
imp 3255 83
all 3256
imp 3257 83
= 3235 149
imp 3259 83
all 3260
imp 3261 83
+ 106 54
+ 3263 0
= 3264 527
imp 3265 83
all 3266
imp 3267 83
= 3264 8
imp 3269 83
all 3270
imp 3271 83
imp 1903 3272
imp 3268 3273
+ 121 54
+ 3275 0
= 3276 20
imp 3277 83
all 3278
imp 3279 83
= 3276 8
imp 3281 83
all 3282
imp 3283 83
imp 102 3284
imp 3280 3285
all 3286
spec 119 3146 340
spec 3287 9 3288
spec 3274 3143 3289
= 3146 9
= 3234 0
imp 3292 3272
spec 104 3146 340
spec 3293 9 3294
= 0 149
= 28 45
spec 18 8 340
spec 3297 54 3298
= 0 3234
s 1408
= 3301 166
refl 3150
law 3303
subst 3302 1450 8 1452 3304
addS 8 1
law 3306
subst 3292 3150 9 3305 3307
refl 3146
law 3309
subst 3300 3146 9 3308 3310
subst 2248 3146 2249 3299 3311
refl 9
law 3313
subst 3296 9 2249 3312 3314
subst 3292 2249 9 3315 3299
mp 3291 3295 3316
mp 3262 3290 3317
= 10 3146
imp 3319 83
all 3320
imp 3321 83
= 1899 149
imp 3323 83
all 3324
imp 3325 83
imp 185 1903
imp 3326 3327
spec 2622 166 2623
spec 3328 3143 3329
mp 154 3330 340
= 166 3143
imp 3142 185
spec 104 166 340
spec 3333 3143 3334
subst 3147 3143 231 3145 3159
subst 3142 231 3143 3336 3161
mp 3332 3335 3337
mp 3322 3331 3338
mp 3258 3318 3339
mp 3239 3254 3340
intro 3341
gen 3342
gen 3343
mp 196 3233 3344
intro 3345
spec 2622 0 2623
spec 1991 8 3347
imp 222 83
imp 3349 1903
imp 115 3350
spec 188 8 340
spec 3351 0 3352
mp 102 3353 340
mp 181 3354 340
mp 185 3348 3355
mp 177 3356 340
mp 2600 2601 3357
intro 3358
dne 3359
intro 3360
intro 3361
gen 3362
gen 3363
mp 193 3346 3364
intro 3365
spec 171 0 340
mp 165 3367 340
spec 632 0 340
+ 330 8
= 3370 0
= 0 127
refl 129
law 3373
subst 3372 129 20 340 3374
refl 20
law 3376
subst 329 20 129 3375 3377
= 3370 122
subst 1887 8 166 340 1889
+ 54 3171
+ 106 166
+ 121 9
= 0 3383
= 3383 0
+ 106 231
+ 121 2249
= 3387 0
+ 54 107
+ 54 3240
= 3390 231
= 122 3093
spec 18 106 340
spec 3392 0 3393
refl 3389
law 3395
subst 3391 107 3171 3394 3396
+ 121 231
+ 54 122
= 3398 3399
+ 242 11
+ 8 351
= 3401 3402
all 3403
spec 37 106 340
spec 3404 54 3405
spec 3400 0 3406
subst 3388 3389 3381 3397 3407
= 3383 122
refl 3382
law 3410
subst 3409 166 231 3161 3411
subst 3385 3386 3381 3408 3412
subst 3384 3382 3381 3413 3411
+ 972 0
+ 54 121
+ 3416 8
= 3417 0
+ 3416 0
= 3419 3399
+ 2249 0
= 3421 2633
all 3422
spec 26 54 340
spec 3423 106 3424
spec 3420 0 3425
subst 3418 3389 3381 3397 3426
= 3370 16
= 330 0
spec 3392 54 3393
= 0 3275
= 3275 0
+ 106 1
s 3433
+ 121 1
s 3435
= 3436 166
add0 106
law 3438
refl 3434
law 3440
subst 3437 3433 106 3439 3441
addS 106 1
law 3443
subst 3432 3434 527 3442 3444
refl 3263
law 3446
subst 3431 3263 527 3445 3447
subst 3429 3263 972 3430 3448
refl 1899
law 3450
subst 3428 527 972 3449 3451
subst 3371 3415 3381 3427 3452
subst 3371 3381 3382 3414 3453
subst 3379 166 8 3380 3454
subst 3371 129 20 3378 3455
mp 1986 3369 3456
intro 3457
mp 634 340 3458
intro 3459
gen 3460
mp 169 3368 3461
intro 3462
dne 3463
mp 1989 340 3464
intro 3465
= 106 107
subst 513 0 1 340 515
= 0 3433
refl 1408
law 3470
subst 3469 1408 20 1410 3471
subst 3467 1 0 3468 3472
subst 508 28 8 340 3473
mp 40 340 3474
intro 3475
dne 3476
mp 1989 340 3477
intro 3478
mp 165 3466 3479
intro 3480
dne 3481
mp 1989 340 3482
intro 3483
gen 3484
mp 101 340 3485
intro 3486
dne 3487
intro 3488
intro 3489
gen 3490
gen 3491
mp 189 3366 3492
intro 3493
= 11 149
imp 3495 83
all 3496
imp 3497 83
imp 217 3498
all 3499
imp 179 3500
all 3501
imp 91 83
= 11 1
imp 3504 83
all 3505
imp 3506 83
imp 3503 3507
all 3508
ind 179
mp 91 340 2006
intro 3511
dne 3512
intro 3513
gen 3514
mp 3509 3510 3515
= 28 527
imp 3517 83
all 3518
imp 3519 83
= 11 330
imp 3521 83
all 3522
imp 3523 83
spec 156 0 340
spec 155 20 3525
imp 308 83
imp 3527 344
spec 3528 0 340
imp 308 665
spec 156 20 340
spec 3530 0 3531
mp 115 3532 340
subst 2619 166 8 3380 3533
mp 1989 340 3534
intro 3535
mp 3197 3529 3536
mp 3201 3526 3537
subst 3524 166 8 3380 3538
mp 3520 340 3539
intro 3540
gen 3541
mp 169 3368 3542
intro 3543
dne 3544
mp 3498 340 3545
intro 3546
= 11 527
imp 3548 83
all 3549
imp 3550 83
spec 91 9 340
subst 3551 1 0 3468 3552
mp 3498 340 3553
intro 3554
mp 165 3547 3555
intro 3556
dne 3557
intro 3558
gen 3559
intro 3560
gen 3561
mp 3502 3516 3562
mp 180 3494 3563
intro 3564
= 166 1
imp 3566 83
= 9 166
imp 3568 83
all 3569
imp 3570 83
imp 3567 3571
imp 171 3572
all 3573
imp 1805 83
= 1 166
imp 3576 83
all 3577
imp 3578 83
imp 3575 3579
ind 171
mp 1805 340 1811
intro 3582
dne 3583
intro 3584
mp 3580 3581 3585
= 166 166
spec 3569 0 340
refl 166
law 3589
mp 3587 3588 3590
intro 3591
intro 3592
intro 3593
gen 3594
mp 3574 3586 3595
mp 172 3565 3596
intro 3597
nz 0
law 3599
+ 8 166
= 3601 1450
+ 0 9
= 3603 2
= 9 1
imp 3604 3605
+ 0 149
= 3607 16
= 149 8
imp 3608 3609
all 3610
spec 49 166 340
spec 3611 1 3612
spec 3606 8 3613
+ 20 9
= 3615 0
= 0 1408
refl 1450
law 3618
subst 3617 1450 8 1452 3619
subst 2628 8 1450 3620 340
+ 54 16
= 0 2627
+ 1193 8
= 3624 0
= 1017 231
spec 3297 0 3298
refl 2633
law 3628
subst 3626 11 16 3627 3629
+ 1193 0
+ 54 28
= 3631 3632
spec 3423 8 3424
spec 3633 0 3634
subst 3625 2633 3622 3630 3635
= 2627 16
refl 10
law 3638
subst 3637 9 2249 3312 3639
subst 2628 3421 3622 3636 3640
subst 3623 10 3622 3641 3639
+ 8 231
+ 20 2249
= 3644 0
+ 20 231
= 3646 3632
+ 106 11
+ 8 107
= 3648 3649
all 3650
spec 37 8 340
spec 3651 54 3652
spec 3647 0 3653
subst 3645 2633 3622 3630 3654
= 3615 28
refl 3601
law 3657
subst 3656 166 231 3161 3658
subst 3616 3643 3622 3655 3659
subst 3616 3622 10 3642 3660
subst 3616 10 1450 3621 3661
mp 3602 3614 3662
mp 3566 3600 3663
mp 83 340 3664
intro 3665
gen 3666
mp 160 340 3667
intro 3668
dne 3669
intro 3670
gen 3671
mp 163 3598 3672
intro 3673
spec 3324 0 340
+ 527 8
= 3676 166
= 0 129
refl 28
law 3679
subst 3678 28 8 340 3680
subst 1887 8 28 3681 1889
= 3676 0
+ 54 45
s 28
s 129
= 0 3686
= 3686 0
+ 45 54
+ 8 106
+ 3690 54
= 3691 0
+ 0 1193
= 3643 2633
spec 37 0 340
spec 36 54 3695
spec 3694 20 3696
+ 0 3234
+ 8 3263
= 3699 11
= 107 3171
spec 18 20 340
spec 3701 54 3702
refl 3698
law 3704
subst 3700 3234 1193 3703 3705
+ 3690 0
= 3707 3649
spec 26 0 340
spec 25 20 3709
spec 3708 54 3710
subst 3692 3698 3693 3706 3711
subst 3692 3693 3684 3697 3712
s 45
= 0 3691
+ 45 1
s 3716
+ 3690 1
s 3718
= 3719 166
add0 45
law 3721
refl 3717
law 3723
subst 3720 3716 45 3722 3724
addS 45 1
law 3726
subst 3692 3717 3714 3725 3727
refl 3689
law 3729
subst 3715 3689 3714 3728 3730
= 3686 166
spec 3701 0 3702
refl 3685
law 3734
subst 3732 28 45 3733 3735
subst 3688 3714 3689 3731 3736
subst 3688 3689 3684 3713 3737
subst 3687 3685 3684 3738 3735
+ 972 8
= 3740 0
+ 54 129
= 3742 231
refl 3632
law 3744
subst 3743 28 45 3733 3745
= 3415 3389
spec 3423 20 3424
spec 3747 0 3748
subst 3741 3632 3684 3746 3749
= 3676 16
= 527 0
= 0 3263
= 3263 0
= 3434 166
refl 3301
law 3756
subst 3755 1408 20 1410 3757
addS 20 1
law 3759
subst 3754 3301 149 3758 3760
refl 3234
law 3762
subst 3753 3234 149 3761 3763
subst 3752 3234 1193 3703 3764
refl 150
law 3766
subst 3751 149 1193 3765 3767
subst 3683 3631 3684 3750 3768
subst 3683 3684 3685 3739 3769
subst 3677 28 8 3682 3770
mp 151 3675 3771
intro 3772
mp 3326 340 3773
intro 3774
gen 3775
mp 101 340 3776
intro 3777
dne 3778
intro 3779
gen 3780
gen 3781
mp 157 3674 3782
intro 3783
spec 124 0 340
+ 107 8
= 3786 21
= 3241 107
= 3240 106
imp 3788 3789
+ 1386 0
= 3791 11
= 1386 8
imp 3792 3793
all 3794
spec 43 107 340
spec 3795 20 3796
spec 3790 8 3797
+ 3240 20
= 3799 0
+ 0 3690
= 0 1826
= 1826 0
+ 20 121
+ 3804 8
= 3805 0
+ 8 3171
spec 3651 0 3652
spec 35 106 3808
+ 20 3240
= 3810 28
refl 3649
law 3812
subst 3811 107 3171 3394 3813
+ 3804 0
+ 20 122
= 3815 3816
= 140 3648
all 3818
spec 26 8 340
spec 3819 106 3820
spec 3817 0 3821
subst 3806 3649 3807 3814 3822
subst 3806 3807 3801 3809 3823
= 1826 16
spec 3392 8 3393
refl 140
law 3827
subst 3825 129 3690 3826 3828
subst 3803 3707 3801 3824 3829
subst 3802 140 3801 3830 3828
+ 3171 8
+ 8 121
+ 3833 20
= 3834 0
+ 0 129
+ 8 127
= 3837 11
refl 3836
law 3839
subst 3838 129 3690 3826 3840
+ 3833 0
+ 8 122
= 3842 3843
spec 25 106 3709
spec 3844 8 3845
subst 3835 3836 3801 3841 3846
= 3799 45
refl 3786
law 3849
subst 3848 107 3171 3394 3850
subst 3800 3832 3801 3847 3851
subst 3800 3801 140 3831 3852
subst 3800 140 21 340 3853
mp 3787 3798 3854
mp 108 3785 3855
intro 3856
mp 126 340 3857
intro 3858
gen 3859
mp 143 340 3860
intro 3861
dne 3862
intro 3863
gen 3864
gen 3865
gen 3866
mp 148 3784 3867
intro 3868
+ 552 0
= 3870 127
imp 3871 83
all 3872
imp 3873 83
+ 1904 0
= 3875 552
imp 3876 83
all 3877
imp 3878 83
+ 552 11
= 3880 127
spec 3877 11 340
+ 1904 21
= 3883 3171
= 0 242
= 0 557
refl 392
law 3887
subst 3886 392 121 340 3888
refl 121
law 3890
subst 3885 121 392 3889 3891
+ 557 0
= 3883 3893
= 0 3240
refl 107
law 3896
subst 3895 107 20 340 3897
subst 329 20 107 3898 3377
= 3883 0
+ 106 242
+ 8 3901
+ 0 3902
+ 392 107
+ 557 3240
= 0 3905
= 3905 0
+ 8 242
+ 3908 3171
+ 20 241
+ 3910 3833
= 3911 0
+ 0 3901
+ 8 3913
spec 35 3901 3808
+ 242 3171
+ 8 3916
+ 241 3833
+ 20 3918
= 3919 28
= 3918 0
+ 0 552
+ 8 1904
= 3923 11
+ 0 241
= 387 3925
spec 18 242 340
spec 3926 106 3927
refl 3922
law 3929
subst 3924 552 3901 3928 3930
+ 424 11
+ 8 425
= 3932 3933
all 3934
spec 37 242 340
spec 3935 0 3936
spec 3069 106 3937
subst 3921 3922 3913 3931 3938
refl 3917
law 3940
subst 3920 3916 3913 3939 3941
+ 3910 0
+ 20 387
= 3943 3944
spec 3819 242 3820
spec 3945 3171 3946
subst 3912 3917 3914 3942 3947
subst 3912 3914 3903 3915 3948
+ 3908 107
+ 3910 3240
= 3951 3943
refl 3950
law 3953
subst 3952 107 3171 3394 3954
+ 0 3240
= 3905 3956
spec 3926 8 3927
refl 3904
law 3959
subst 3957 392 3908 3958 3960
subst 3907 3950 3909 3955 3961
subst 3907 3909 3903 3949 3962
subst 3906 3904 3903 3963 3960
+ 3901 16
+ 121 241
+ 3966 3165
= 3967 0
+ 0 3908
+ 106 3969
+ 8 3910
+ 121 3971
= 3972 0
+ 106 3908
+ 0 3974
+ 121 3910
+ 8 3976
= 3977 11
+ 121 28
= 3979 3816
spec 3404 8 3405
spec 3980 242 3981
refl 3975
law 3983
subst 3978 3974 3902 3982 3984
+ 121 11
= 3986 3843
spec 3404 0 3405
spec 3987 3908 3988
subst 3973 3975 3903 3985 3989
+ 242 16
+ 106 3991
+ 241 3165
+ 121 3993
= 3994 122
= 3993 0
+ 0 392
+ 8 557
= 3998 11
refl 3997
law 4000
subst 3999 392 3908 3958 4001
spec 3069 8 3937
subst 3996 3997 3969 4002 4003
refl 3992
law 4005
subst 3995 3991 3969 4004 4006
+ 3966 0
+ 121 387
= 4008 4009
+ 392 0
= 4011 3401
all 4012
spec 26 106 340
spec 4013 242 4014
spec 4010 16 4015
subst 3968 3992 3970 4007 4016
subst 3968 3970 3903 3990 4017
+ 3901 11
+ 3966 21
= 4020 4008
refl 4019
law 4022
subst 4021 11 16 3627 4023
= 3883 2084
refl 3880
law 4026
subst 4025 552 3901 3928 4027
subst 3900 4019 3965 4024 4028
subst 3900 3965 3903 4018 4029
subst 3900 3903 3904 3964 4030
subst 3894 107 20 3899 4031
subst 3884 392 121 3892 4032
mp 3881 3882 4033
intro 4034
mp 3879 340 4035
intro 4036
gen 4037
mp 110 340 4038
intro 4039
dne 4040
mp 3874 340 4041
intro 4042
gen 4043
mp 125 340 4044
intro 4045
dne 4046
intro 4047
intro 4048
gen 4049
gen 4050
gen 4051
gen 4052
mp 139 3869 4053
intro 4054
= 351 106
imp 4056 83
all 4057
imp 4058 83
= 3986 20
spec 4057 11 340
+ 242 21
= 4062 0
= 4062 16
= 0 121
= 0 1386
refl 3240
law 4067
subst 4066 3240 106 340 4068
refl 106
law 4070
subst 4065 106 3240 4069 4071
+ 0 3833
+ 1386 8
= 0 4074
= 4074 0
+ 20 242
+ 4077 8
= 4078 0
+ 8 3093
spec 35 121 3808
+ 20 392
= 4082 28
spec 2969 0 2970
refl 3843
law 4085
subst 4083 122 3093 4084 4086
+ 4077 0
+ 20 351
= 4088 4089
spec 3819 121 3820
spec 4090 0 4091
subst 4079 3843 4080 4087 4092
subst 4079 4080 4073 4081 4093
= 4074 16
spec 2969 8 2970
refl 3241
law 4097
subst 4095 3240 3833 4096 4098
subst 4076 3842 4073 4094 4099
subst 4075 3241 4073 4100 4098
+ 121 16
+ 242 3165
= 4103 0
+ 8 1386
= 4105 11
refl 3956
law 4107
subst 4106 3240 3833 4096 4108
spec 3070 0 3071
spec 3403 8 4110
subst 4104 3956 4073 4109 4111
= 4062 351
refl 3986
law 4114
subst 4113 11 16 3627 4115
subst 4063 4102 4073 4112 4116
subst 4063 4073 3241 4101 4117
subst 4064 3240 106 4072 4118
subst 4063 107 20 3899 4119
mp 4060 4061 4120
intro 4121
mp 4059 340 4122
intro 4123
gen 4124
mp 110 340 4125
intro 4126
dne 4127
mp 3249 340 4128
intro 4129
gen 4130
mp 110 340 4131
intro 4132
dne 4133
intro 4134
intro 4135
gen 4136
gen 4137
gen 4138
mp 120 4055 4139
intro 4140
= 1450 0
spec 100 1 340
= 1408 0
subst 4144 8 0 340 1452
mp 4142 4143 4145
intro 4146
intro 4147
gen 4148
gen 4149
mp 105 4141 4150
intro 4151
= 3143 166
spec 94 54 340
= 0 9
subst 4155 166 231 3161 3590
subst 3148 231 166 4156 3145
mp 4153 4154 4157
intro 4158
gen 4159
mp 97 4152 4160
intro 4161
spec 89 0 340
mp 6 4163 3128
intro 4164
gen 4165
mp 92 4162 4166
intro 4167
spec 84 1 340
mp 3 4169 1498
intro 4170
gen 4171
mp 87 4168 4172
intro 4173
* 223 8
= 4175 0
* 0 21
* 8 223
= 4178 0
* 0 20
+ 4180 64
* 8 106
* 8 20
+ 4182 4183
= 4184 0
+ 70 64
+ 2928 4183
= 4187 2930
spec 66 0 340
spec 65 8 4189
refl 4186
law 4191
subst 4188 64 59 4190 4192
+ 0 4183
= 4184 4194
spec 65 20 4189
refl 4181
law 4197
subst 4195 4180 70 4196 4198
subst 4185 4186 77 4193 4199
* 8 107
+ 4182 59
= 4201 4202
spec 74 0 340
spec 73 20 4204
spec 4203 8 4205
subst 4179 4181 77 4200 4206
* 223 0
* 0 223
= 4208 4209
spec 66 21 340
spec 4210 0 4211
subst 4176 4177 77 4207 4212
gen 4213
gen 4214
gen 4215
mp 81 4174 4216
intro 4217
* 20 3601
* 20 166
+ 69 4220
= 4219 4221
imp 72 4222
all 4223
* 8 2
* 8 1
+ 59 4226
= 4225 4227
ind 72
* 20 1450
= 4230 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4234 4235
* 20 1
= 0 4237
mul0 8
law 4239
refl 4226
law 4241
subst 4238 4226 1 4240 4242
refl 4233
law 4244
subst 4236 1 4226 4243 4245
= 0 4234
add0 59
law 4248
subst 4247 4233 59 4249 4245
subst 4232 4233 4227 4246 4250
= 4230 70
refl 4225
law 4253
subst 4252 2 0 1498 4254
subst 4231 59 4227 4251 4255
mp 4228 4229 4256
* 106 3615
= 4258 0
* 20 12
* 106 765
= 4261 0
+ 68 20
* 106 21
+ 4264 106
= 4265 0
+ 71 20
* 106 20
+ 4268 2928
+ 4269 106
= 4270 0
+ 70 20
+ 69 4272
+ 2928 106
+ 4268 4274
+ 4268 0
= 4275 4276
* 106 9
= 0 4278
mulS 20 0
law 4280
refl 4220
law 4282
subst 4279 4220 4272 4281 4283
refl 4273
law 4285
subst 4277 4272 4220 4284 4286
+ 4269 0
+ 4268 2930
= 4288 4289
* 121 106
+ 4291 8
+ 4292 0
+ 4291 11
= 4293 4294
all 4295
spec 26 69 340
spec 4296 70 4297
spec 4290 20 4298
subst 4271 4273 4221 4287 4299
= 4265 3171
refl 4263
law 4302
subst 4301 68 71 340 4303
subst 4266 4267 4221 4300 4304
mulS 20 11
law 4306
subst 4262 4263 4221 4305 4307
* 106 0
= 4258 4309
addS 8 0
law 4311
refl 4219
law 4313
subst 4310 3601 12 4312 4314
subst 4259 4260 4221 4308 4315
intro 4316
gen 4317
mp 4224 4257 4318
gen 4319
gen 4320
mp 75 4218 4321
intro 4322
* 8 166
* 166 8
= 4324 4325
imp 65 4326
all 4327
* 0 1
= 4329 51
ind 65
= 4226 0
= 0 784
refl 51
law 4334
subst 4333 51 1 1433 4335
mul0 0
law 4337
subst 4332 1 51 4336 4338
mp 4330 4331 4339
* 20 9
= 4341 0
+ 59 8
+ 69 20
= 4344 0
+ 64 8
* 9 20
= 0 4347
spec 62 0 340
spec 61 8 4349
refl 4325
law 4351
subst 4348 4325 4346 4350 4352
= 4344 45
refl 4343
law 4355
subst 4354 59 64 340 4356
subst 4345 4346 4325 4353 4357
mulS 8 0
law 4359
subst 4342 4343 4325 4358 4360
intro 4361
gen 4362
mp 4328 4340 4363
gen 4364
mp 67 4323 4365
intro 4366
* 9 166
+ 4324 166
= 4368 4369
imp 61 4370
all 4371
* 166 1
+ 4329 1
= 4373 4374
ind 61
* 9 1
= 4377 0
+ 4226 1
= 0 4379
add0 4329
law 4381
refl 4374
law 4383
subst 4380 4374 4329 4382 4384
= 0 4226
refl 4329
law 4387
subst 4386 4329 1 4338 4388
subst 1573 4329 4374 4385 4389
mul0 166
law 4391
subst 4378 1 4374 4390 4392
mp 4375 4376 4393
* 149 9
= 4395 0
+ 58 9
* 149 8
+ 4398 149
= 4399 0
+ 60 9
+ 69 8
+ 4402 149
= 4403 0
+ 60 8
s 4405
+ 4402 20
s 4407
= 4408 0
+ 4343 0
s 4410
+ 4344 8
s 4412
= 4413 0
+ 4343 166
+ 4344 9
= 4416 3603
= 0 4341
refl 4324
law 4419
subst 4418 4324 4343 4360 4420
refl 4415
law 4422
subst 4417 4343 4324 4421 4423
= 0 4416
addS 4343 0
law 4426
subst 4425 4415 4411 4427 4423
subst 4414 4415 4369 4424 4428
= 4408 166
+ 4402 0
+ 4235 8
= 4431 4432
+ 4268 8
+ 4434 0
+ 4276 8
= 4435 4436
all 4437
spec 32 59 340
spec 4438 0 4439
spec 4433 8 4440
refl 4406
law 4442
subst 4430 4405 4410 4441 4443
subst 4409 4411 4369 4429 4444
addS 60 8
law 4446
subst 4404 4406 4369 4445 4447
= 4399 3607
refl 4397
law 4450
subst 4449 58 60 340 4451
subst 4400 4401 4369 4448 4452
mulS 9 0
law 4454
subst 4396 4397 4369 4453 4455
intro 4456
gen 4457
mp 4372 4394 4458
gen 4459
mp 63 4367 4460
intro 4461
* 54 166
= 4463 166
imp 56 4464
all 4465
* 54 1
= 4467 1
ind 56
mul0 54
law 4470
mp 4468 4469 4471
* 54 9
= 4473 0
= 2629 0
s 1147
s 2637
= 4477 0
s 55
s 776
= 4480 166
refl 4479
law 4482
subst 4481 55 0 340 4483
= 4477 166
add0 55
law 4486
refl 4476
law 4488
subst 4485 1147 55 4487 4489
subst 4478 4479 166 4484 4490
addS 55 1
law 4492
subst 4475 4476 166 4491 4493
mulS 54 0
law 4495
subst 4474 956 166 4494 4496
intro 4497
gen 4498
mp 4466 4472 4499
mp 57 4462 4500
intro 4501
* 1 166
= 4503 1
imp 52 4504
all 4505
* 1 1
= 4507 1
ind 52
mul0 1
law 4510
mp 4508 4509 4511
* 1 9
= 4513 0
= 2699 0
add0 51
law 4516
subst 4515 51 1 340 4517
mulS 1 0
law 4519
subst 4514 957 1 4518 4520
intro 4521
gen 4522
mp 4506 4512 4523
mp 53 4502 4524
intro 4525
= 107 28
= 106 20
imp 4527 4528
= 122 11
imp 4530 1380
all 4531
spec 43 20 340
spec 4532 8 4533
spec 4529 0 4534
= 3690 0
spec 17 8 3144
subst 4536 16 11 4537 340
subst 1706 45 11 4538 3733
mp 39 4535 4539
intro 4540
gen 4541
gen 4542
gen 4543
mp 50 4526 4544
intro 4545
+ 20 166
= 4547 3601
imp 4548 40
imp 41 4549
all 4550
= 1450 2
imp 4552 98
ind 41
subst 4144 2 0 1498 340
subst 222 1450 0 4555 3620
intro 4556
mp 4553 4554 4557
= 3685 12
inj 28 11
law 4560
+ 106 9
= 4562 0
subst 4563 3601 12 4312 340
= 0 4562
addS 20 0
law 4566
refl 4547
law 4568
subst 4565 4547 3685 4567 4569
subst 3688 4547 12 4564 4570
mp 4559 4561 4571
mp 39 340 4572
intro 4573
intro 4574
gen 4575
mp 4551 4558 4576
gen 4577
gen 4578
mp 44 4546 4579
intro 4580
+ 106 21
= 4582 0
+ 223 8
= 4584 0
+ 3165 0
+ 3166 0
+ 20 107
= 4587 4588
spec 3819 20 3820
spec 4589 0 4590
= 4584 16
spec 3701 8 3702
refl 22
law 4594
subst 4592 21 3165 4593 4595
subst 4585 4586 34 4591 4596
= 0 4584
+ 223 0
+ 106 28
= 4599 4600
= 3241 3986
all 4602
spec 26 20 340
spec 4603 8 4604
spec 4601 0 4605
subst 4598 22 23 4606 4595
subst 4583 22 34 4597 4607
gen 4608
gen 4609
gen 4610
mp 38 4581 4611
intro 4612
+ 20 16
= 0 713
spec 4603 0 4604
spec 3818 8 4616
refl 29
law 4618
subst 4615 29 4614 4617 4619
= 4582 107
refl 23
law 4622
subst 4621 11 16 3627 4623
subst 4583 4614 29 4620 4624
subst 4585 23 29 4625 4606
gen 4626
gen 4627
gen 4628
mp 33 4613 4629
intro 4630
+ 21 166
+ 20 3601
= 4632 4633
imp 24 4634
all 4635
+ 11 1
+ 8 2
= 4637 4638
ind 24
+ 21 1
= 4641 0
= 21 28
= 0 1450
refl 2
law 4645
subst 4644 2 0 1498 4646
refl 11
law 4648
subst 4643 0 2 4647 4649
add0 11
law 4651
subst 4642 11 4638 4650 4652
mp 4639 4640 4653
+ 223 9
= 4655 0
s 22
s 4584
= 4658 0
s 23
s 4582
= 4661 0
+ 20 12
+ 106 765
= 4664 107
= 0 3615
subst 4666 3601 12 4312 3658
refl 4663
law 4668
subst 4665 12 3601 4667 4669
= 0 4664
addS 20 11
law 4672
subst 4671 4663 4660 4673 4669
subst 4662 4663 4633 4670 4674
= 4658 166
refl 4657
law 4677
subst 4676 22 23 340 4678
subst 4659 4660 4633 4675 4679
addS 21 0
law 4681
subst 4656 4657 4633 4680 4682
intro 4683
gen 4684
mp 4636 4654 4685
gen 4686
gen 4687
mp 27 4631 4688
intro 4689
+ 166 8
= 3601 4691
imp 17 4692
all 4693
= 2 5
ind 17
= 0 1444
refl 5
law 4698
subst 4697 5 0 3128 4699
subst 4142 0 5 4700 1498
mp 4695 4696 4701
s 16
+ 9 20
= 0 4704
spec 14 0 340
spec 13 8 4706
refl 4691
law 4708
subst 4705 4691 4703 4707 4709
= 765 166
subst 4711 11 16 340 2801
subst 2632 4703 4691 4710 4712
subst 3616 12 4691 4713 4312
intro 4714
gen 4715
mp 4694 4702 4716
gen 4717
mp 19 4690 4718
intro 4719
+ 9 166
s 3601
= 4721 4722
imp 13 4723
all 4724
+ 166 1
= 4726 3149
ind 13
+ 9 1
= 4729 0
subst 3568 0 2 4647 3590
add0 166
law 4732
subst 4730 166 3149 4731 4733
mp 4727 4728 4734
+ 149 9
= 4736 0
s 10
s 2627
= 4739 0
s 12
s 765
= 4742 166
refl 4741
law 4744
subst 4743 12 3601 4667 4745
= 4739 166
refl 4738
law 4748
subst 4747 10 12 340 4749
subst 4740 4741 4722 4746 4750
addS 9 0
law 4752
subst 4737 4738 4722 4751 4753
intro 4754
gen 4755
mp 4725 4735 4756
gen 4757
mp 15 4720 4758
intro 4759
+ 1 166
= 4761 166
imp 6 4762
all 4763
ind 6
mp 1030 4765 1458
+ 1 9
= 4767 0
s 5
s 1444
= 4770 166
refl 4769
law 4772
subst 4771 5 0 340 4773
addS 1 0
law 4775
subst 4768 4769 166 4774 4776
intro 4777
gen 4778
mp 4764 4766 4779
mp 7 4760 4780
intro 4781
gen 1498
mp 4 4782 4783"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 3 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((((((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((n3 = (n0 + n4)) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n0)) → False)) → False) → False)) → False) → (n3 = n0)) → (((n3 = n0) → ((((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((n3 = (n0 + n4)) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = 0))) → ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((((∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (n3 = (n0 + n4)))) ∧ (∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n0)))) → (n3 = n0)) ∧ ((n3 = n0) → ((∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (n3 = (n0 + n4)))) ∧ (∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n0)))))))))))) :=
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
