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
  peanis_table% "v n5
v n0
+ 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 3 9
v n3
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
v n1
s 25
+ 26 1
= 27 3
imp 28 5
all 29
imp 30 5
= 25 2
imp 32 5
imp 31 33
imp 34 5
imp 35 5
all 36
imp 37 5
= 14 9
imp 39 5
all 40
imp 41 5
+ 9 1
= 43 25
imp 44 5
all 45
imp 46 5
imp 47 5
imp 42 48
imp 38 49
imp 24 50
all 51
all 52
all 53
all 54
all 55"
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
+ 221 0
= 297 8
imp 298 83
all 299
imp 300 83
= 10 116
imp 302 83
all 303
imp 304 83
imp 305 83
imp 301 306
imp 307 83
hyp
spec 148 0 309
= 136 221
imp 311 83
all 312
imp 313 83
imp 301 171
imp 314 315
s 101
+ 317 0
= 318 20
imp 319 83
all 320
imp 321 83
= 318 8
imp 323 83
all 324
imp 325 83
imp 97 326
imp 322 327
all 328
spec 114 152 309
spec 329 101 330
spec 316 0 331
mp 305 332 309
= 117 20
imp 334 83
all 335
imp 336 83
= 297 101
imp 338 83
all 339
imp 340 83
imp 110 301
imp 341 342
+ 220 0
= 344 20
imp 345 83
all 346
imp 347 83
= 344 8
imp 349 83
all 350
imp 351 83
imp 97 352
imp 348 353
all 354
spec 114 101 309
spec 355 8 356
spec 343 0 357
mp 337 358 309
mp 97 359 309
mp 287 333 360
mp 147 310 361
intro 362
intro 363
mp 305 309 309
intro 365
intro 366
mp 307 309 367
intro 368
dne 369
mp 305 364 370
intro 371
mp 301 309 309
intro 373
intro 374
mp 307 309 375
intro 376
dne 377
mp 301 372 378
intro 379
= 8 297
imp 381 83
imp 305 382
imp 383 83
imp 384 83
all 385
imp 386 83
= 297 116
imp 388 83
all 389
imp 390 83
= 122 101
imp 391 392
= 117 221
imp 394 83
all 395
imp 396 83
= 20 1
imp 397 398
imp 399 83
imp 393 400
imp 401 83
= 344 221
imp 403 83
all 404
imp 405 83
+ 221 101
= 407 116
imp 406 408
= 297 220
imp 410 83
all 411
imp 412 83
= 101 1
imp 413 414
imp 415 83
imp 409 416
imp 417 83
= 10 221
imp 419 83
all 420
imp 421 83
= 8 344
imp 423 83
imp 422 424
imp 425 83
imp 426 83
all 427
imp 428 83
imp 422 83
imp 352 430
imp 431 83
imp 429 432
imp 418 433
v n7
+ 435 0
= 436 220
imp 437 83
all 438
imp 439 83
+ 220 8
= 441 221
imp 440 442
= 344 435
imp 444 83
all 445
imp 446 83
imp 447 268
imp 448 83
imp 443 449
imp 450 83
= 8 436
imp 452 83
imp 276 453
imp 454 83
imp 455 83
all 456
imp 457 83
= 436 8
imp 459 83
all 460
imp 461 83
= 10 220
imp 463 83
all 464
imp 465 83
imp 466 83
imp 462 467
imp 468 83
imp 458 469
imp 451 470
all 471
v n8
+ 473 0
= 474 101
imp 475 83
all 476
imp 477 83
+ 435 8
= 479 20
imp 478 480
= 102 473
imp 482 83
all 483
imp 484 83
imp 485 268
imp 486 83
imp 481 487
imp 488 83
= 8 474
imp 490 83
imp 276 491
imp 492 83
imp 493 83
all 494
imp 495 83
= 474 8
imp 497 83
all 498
imp 499 83
imp 500 288
imp 501 83
imp 496 502
imp 489 503
all 504
all 505
spec 295 116 309
spec 506 101 507
spec 472 20 508
spec 434 0 509
mp 402 510 309
mp 387 511 309
mp 308 380 512
intro 513
intro 514
intro 515
gen 516
gen 517
gen 518
gen 519
gen 520
intro 521
= 297 20
imp 523 83
all 524
imp 525 83
= 136 116
imp 527 83
all 528
imp 529 83
imp 530 83
imp 526 531
imp 532 83
imp 397 83
= 0 20
refl 8
law 536
subst 535 8 117 309 537
= 344 441
imp 539 83
all 540
imp 541 83
spec 246 116 309
spec 542 0 543
subst 352 117 8 538 544
mp 526 309 545
+ 220 116
= 10 547
imp 548 83
all 549
imp 550 83
+ 220 20
s 552
+ 553 0
= 554 441
imp 555 83
all 556
imp 557 83
imp 171 558
+ 435 20
s 560
+ 561 0
= 562 479
imp 563 83
all 564
imp 565 83
imp 171 566
all 567
spec 256 116 309
spec 568 0 569
spec 559 20 570
mp 276 571 309
subst 551 117 8 538 572
subst 326 122 101 309 573
mp 530 546 574
intro 575
intro 576
imp 406 388
imp 413 150
imp 579 83
imp 578 580
imp 581 83
imp 582 578
= 28 220
imp 584 83
all 585
imp 586 83
= 11 221
imp 587 588
imp 348 150
imp 590 83
imp 589 591
imp 592 83
imp 593 589
all 594
spec 187 101 309
spec 595 116 596
spec 583 20 597
mp 402 598 309
s 221
+ 600 0
= 601 116
imp 602 83
all 603
imp 604 83
= 297 600
imp 606 83
all 607
imp 608 83
s 220
= 344 610
imp 611 83
all 612
imp 613 83
+ 610 0
= 615 8
imp 616 83
all 617
imp 618 83
imp 619 352
imp 614 620
= 436 20
imp 622 83
all 623
imp 624 83
imp 97 462
imp 625 626
all 627
s 116
spec 114 116 309
spec 628 629 630
spec 621 101 631
spec 91 116 309
mp 609 632 633
imp 301 83
imp 635 422
spec 194 101 309
spec 636 116 637
mp 534 638 309
mp 605 634 639
mp 391 599 640
mp 392 577 641
mp 533 309 642
intro 643
= 10 1
imp 645 83
all 646
imp 647 83
= 136 1
imp 649 83
all 650
imp 651 83
imp 86 171
imp 652 653
spec 329 1 330
spec 654 0 655
imp 582 579
imp 593 590
all 658
spec 260 101 309
spec 659 116 660
spec 657 20 661
mp 402 662 309
mp 397 663 309
subst 171 20 1 664 309
mp 648 656 665
spec 86 0 309
mp 86 666 667
mp 147 310 668
intro 669
dne 670
mp 533 309 671
intro 672
mp 534 644 673
intro 674
dne 675
intro 676
mp 277 309 309
intro 678
intro 679
mp 279 309 680
intro 681
dne 682
mp 277 677 683
intro 684
mp 276 309 309
intro 686
intro 687
mp 279 309 688
intro 689
dne 690
mp 276 685 691
mp 533 309 692
intro 693
gen 694
mp 282 309 695
intro 696
dne 697
intro 698
intro 699
gen 700
gen 701
gen 702
gen 703
mp 296 522 704
intro 705
mp 181 309 309
intro 707
intro 708
mp 183 309 709
intro 710
dne 711
mp 106 712 309
intro 713
intro 714
gen 715
gen 716
gen 717
mp 261 706 718
intro 719
+ 124 0
= 721 202
imp 722 83
all 723
imp 724 83
imp 725 83
= 123 8
imp 727 83
all 728
imp 729 83
imp 730 83
= 10 122
imp 732 83
all 733
imp 734 83
imp 731 735
spec 194 28 309
spec 736 21 737
+ 8 202
s 739
+ 740 0
= 741 739
imp 742 83
all 743
imp 744 83
+ 0 21
spec 148 746 309
+ 135 124
+ 748 0
= 749 739
imp 750 83
all 751
imp 752 83
= 741 748
imp 754 83
all 755
imp 756 83
+ 20 224
s 758
+ 759 0
+ 317 122
= 760 761
imp 762 83
all 763
imp 764 83
+ 761 0
= 766 8
imp 767 83
all 768
imp 769 83
= 760 8
imp 771 83
all 772
imp 773 83
imp 770 774
imp 765 775
+ 221 116
+ 101 777
s 778
+ 779 0
= 780 20
imp 781 83
all 782
imp 783 83
= 780 8
imp 785 83
all 786
imp 787 83
imp 97 788
imp 784 789
all 790
+ 9 28
s 746
spec 114 793 309
spec 791 792 794
spec 776 746 795
+ 793 1
= 797 792
spec 755 1 309
+ 740 1
= 800 0
* 54 8
* 54 20
+ 803 54
+ 802 804
+ 55 805
= 0 748
= 748 0
+ 213 54
+ 802 809
+ 51 810
* 1 8
+ 803 1
+ 812 813
+ 55 814
+ 811 815
+ 810 814
= 817 805
+ 1 54
= 819 54
* 1 101
+ 821 54
+ 803 822
* 54 101
+ 824 1
+ 213 825
+ 823 826
+ 824 54
+ 803 828
= 827 829
+ 51 823
+ 55 826
+ 831 832
+ 55 829
= 833 834
imp 830 835
imp 820 836
* 1 116
+ 838 54
+ 824 839
* 54 116
+ 841 1
+ 821 842
+ 840 843
= 844 8
+ 51 840
+ 55 843
+ 846 847
+ 55 8
= 848 849
imp 845 850
imp 820 851
all 852
= 819 20
* 1 221
+ 855 54
+ 841 856
* 54 221
+ 858 1
+ 838 859
+ 857 860
= 861 8
+ 51 857
+ 55 860
+ 863 864
= 865 231
imp 862 866
imp 854 867
all 868
all 869
* 1 220
+ 871 54
+ 858 872
+ 873 101
= 874 8
+ 51 873
+ 55 101
+ 876 877
= 878 231
imp 875 879
imp 854 880
all 881
all 882
all 883
+ 51 116
+ 885 877
= 886 231
imp 225 887
imp 854 888
all 889
all 890
all 891
all 892
+ 1 221
= 894 20
+ 885 229
= 896 231
imp 225 897
imp 895 898
all 899
all 900
all 901
all 902
all 903
spec 240 1 309
spec 904 54 905
spec 893 810 906
spec 884 814 907
spec 870 54 908
spec 853 805 909
spec 837 0 910
spec 6 54 309
mp 820 911 912
+ 809 813
= 914 804
+ 54 1
= 916 54
+ 822 825
= 918 828
+ 55 822
+ 51 825
+ 920 921
+ 55 828
= 922 923
imp 919 924
imp 917 925
+ 839 842
= 927 8
+ 55 839
+ 51 842
+ 929 930
= 931 849
imp 928 932
imp 917 933
all 934
= 916 20
+ 856 859
= 937 8
+ 55 856
+ 51 859
+ 939 940
= 941 231
imp 938 942
imp 936 943
all 944
all 945
+ 872 101
= 947 8
+ 55 872
+ 51 101
+ 949 950
= 951 231
imp 948 952
imp 936 953
all 954
all 955
all 956
+ 55 116
+ 958 950
= 959 231
imp 225 960
imp 936 961
all 962
all 963
all 964
all 965
+ 54 221
= 967 20
+ 958 229
= 969 231
imp 225 970
imp 968 971
all 972
all 973
all 974
all 975
all 976
spec 240 54 309
spec 977 1 978
spec 966 809 979
spec 957 813 980
spec 946 54 981
spec 935 804 982
spec 926 8 983
spec 3 54 309
mp 917 984 985
+ 51 54
+ 55 1
+ 987 988
+ 55 54
= 989 990
imp 917 991
imp 820 992
= 916 8
= 989 849
imp 994 995
imp 820 996
all 997
= 989 231
imp 994 999
imp 854 1000
all 1001
all 1002
+ 54 101
= 1004 8
+ 987 877
= 1006 231
imp 1005 1007
imp 854 1008
all 1009
all 1010
all 1011
spec 893 54 906
spec 1012 1 1013
spec 1003 54 1014
spec 998 54 1015
spec 993 20 1016
mp 820 1017 912
mp 917 1018 985
mp 915 986 1019
mp 818 913 1020
= 28 815
= 9 811
+ 812 823
= 135 1024
= 124 0
+ 1024 0
= 748 1027
imp 1026 1028
imp 1025 1029
= 317 8
= 122 0
= 761 11
imp 1032 1033
imp 1031 1034
all 1035
= 629 8
+ 629 20
= 1038 11
imp 201 1039
imp 1037 1040
all 1041
all 1042
spec 208 9 309
spec 1043 28 1044
spec 1036 811 1045
spec 1030 815 1046
= 135 0
+ 54 8
+ 54 20
= 1050 0
+ 812 809
+ 51 1052
+ 213 1
+ 802 1054
+ 51 1055
+ 1053 1056
+ 1052 1055
= 1058 810
+ 1 1
= 1060 1
+ 213 822
+ 821 1
+ 803 1063
+ 1062 1064
= 1065 823
+ 51 1062
+ 51 1064
+ 1067 1068
= 1069 831
imp 1066 1070
imp 1061 1071
+ 821 839
+ 838 1
+ 824 1074
+ 1073 1075
= 1076 8
+ 51 1073
+ 51 1075
+ 1078 1079
+ 51 8
= 1080 1081
imp 1077 1082
imp 1061 1083
all 1084
= 1060 20
+ 838 856
+ 855 1
+ 841 1088
+ 1087 1089
= 1090 8
+ 51 1087
+ 51 1089
+ 1092 1093
= 1094 231
imp 1091 1095
imp 1086 1096
all 1097
all 1098
+ 855 872
+ 1100 101
= 1101 8
+ 51 1100
+ 1103 950
= 1104 231
imp 1102 1105
imp 1086 1106
all 1107
all 1108
all 1109
+ 885 950
= 1111 231
imp 225 1112
imp 1086 1113
all 1114
all 1115
all 1116
all 1117
spec 904 1 905
spec 1118 1052 1119
spec 1110 1055 1120
spec 1099 1 1121
spec 1085 810 1122
spec 1072 0 1123
spec 3 1 309
mp 1061 1124 1125
+ 809 1054
= 1127 809
+ 822 1063
= 1129 822
+ 51 822
+ 55 1063
+ 1131 1132
= 1133 920
imp 1130 1134
imp 820 1135
+ 839 1074
= 1137 8
+ 51 839
+ 55 1074
+ 1139 1140
= 1141 849
imp 1138 1142
imp 820 1143
all 1144
+ 856 1088
= 1146 8
+ 51 856
+ 55 1088
+ 1148 1149
= 1150 231
imp 1147 1151
imp 854 1152
all 1153
all 1154
+ 51 872
+ 1156 877
= 1157 231
imp 948 1158
imp 854 1159
all 1160
all 1161
all 1162
spec 893 809 906
spec 1163 1054 1164
spec 1155 54 1165
spec 1145 809 1166
spec 1136 8 1167
mp 820 1168 912
+ 51 1
+ 987 1170
= 1171 987
imp 917 1172
imp 1061 1173
= 1171 1081
imp 994 1175
imp 1061 1176
all 1177
= 1171 231
imp 994 1179
imp 1086 1180
all 1181
all 1182
+ 987 950
= 1184 231
imp 1005 1185
imp 1086 1186
all 1187
all 1188
all 1189
spec 1118 54 1119
spec 1190 1 1191
spec 1183 1 1192
spec 1178 54 1193
spec 1174 20 1194
mp 1061 1195 1125
mp 917 1196 985
mp 1128 1169 1197
mp 1059 1126 1198
= 8 1056
= 54 1053
+ 812 1062
= 54 1202
+ 1202 0
= 1050 1204
imp 201 1205
imp 1203 1206
= 54 8
= 101 0
= 1004 11
imp 1209 1210
imp 1208 1211
all 1212
= 1050 11
imp 201 1214
imp 1208 1215
all 1216
all 1217
spec 208 54 309
spec 1218 8 1219
spec 1213 1053 1220
spec 1207 1056 1221
= 54 1052
= 54 0
+ 812 0
= 54 1225
imp 1224 1226
spec 218 0 309
spec 217 54 1228
spec 1227 1052 1229
= 54 809
= 54 214
imp 1224 1232
+ 821 0
= 8 1234
imp 93 1235
all 1236
spec 218 8 309
spec 1237 54 1238
spec 1233 809 1239
= 54 54
= 54 1234
imp 1224 1242
+ 838 0
= 8 1244
imp 93 1245
all 1246
spec 218 20 309
spec 1247 54 1248
spec 1243 54 1249
refl 54
law 1251
mp 1241 1250 1252
mp 1231 1240 1253
mp 1223 1230 1254
mp 1201 1222 1255
+ 812 1064
= 0 1257
= 1257 0
+ 1 8
spec 6 8 309
+ 1 1055
+ 1 1064
= 1263 5
= 1064 0
+ 8 1
add0 8
law 1267
+ 8 1054
+ 20 1063
= 1270 28
= 1063 0
add0 1
law 1273
= 1063 2
spec 52 20 309
refl 1054
law 1277
subst 1275 213 1 1276 1278
subst 1272 1060 1 1274 1279
refl 1269
law 1281
subst 1271 1054 1 1280 1282
+ 0 1063
= 1064 1284
spec 56 8 309
refl 1055
law 1287
subst 1285 802 8 1286 1288
subst 1265 1269 1266 1283 1289
subst 1265 1266 8 1268 1290
refl 1262
law 1292
subst 1264 1055 8 1291 1293
+ 0 1064
= 1257 1295
spec 52 0 309
refl 1056
law 1298
subst 1296 51 1 1297 1299
subst 1259 1262 1260 1294 1300
subst 1259 1260 8 1261 1301
subst 1258 1056 8 1302 1299
mp 1200 1256 1303
subst 1051 1057 811 1199 1304
spec 211 8 309
subst 1048 1049 811 1305 1306
mp 1023 1047 1307
+ 51 814
+ 812 1054
+ 55 1310
+ 1309 1311
+ 814 1310
= 1313 814
+ 213 1063
+ 826 1315
= 1316 826
+ 51 826
+ 55 1315
+ 1318 1319
= 1320 832
imp 1317 1321
imp 820 1322
+ 821 1074
+ 843 1324
= 1325 8
+ 51 843
+ 55 1324
+ 1327 1328
= 1329 849
imp 1326 1330
imp 820 1331
all 1332
+ 838 1088
+ 860 1334
= 1335 8
+ 51 860
+ 55 1334
+ 1337 1338
= 1339 231
imp 1336 1340
imp 854 1341
all 1342
all 1343
* 54 220
+ 1345 1
+ 855 1346
+ 1347 101
= 1348 8
+ 51 1347
+ 1350 877
= 1351 231
imp 1349 1352
imp 854 1353
all 1354
all 1355
all 1356
spec 893 814 906
spec 1357 1310 1358
spec 1344 54 1359
spec 1333 814 1360
spec 1323 0 1361
mp 820 1362 912
+ 813 1054
= 1364 813
+ 825 1063
= 1366 825
+ 51 1063
+ 921 1368
= 1369 921
imp 1367 1370
imp 1061 1371
+ 842 1074
= 1373 8
+ 51 1074
+ 930 1375
= 1376 1081
imp 1374 1377
imp 1061 1378
all 1379
+ 859 1088
= 1381 8
+ 51 1088
+ 940 1383
= 1384 231
imp 1382 1385
imp 1086 1386
all 1387
all 1388
+ 1346 101
= 1390 8
+ 51 1346
+ 1392 950
= 1393 231
imp 1391 1394
imp 1086 1395
all 1396
all 1397
all 1398
spec 1118 813 1119
spec 1399 1054 1400
spec 1389 1 1401
spec 1380 813 1402
spec 1372 8 1403
mp 1061 1404 1125
+ 988 1170
= 1406 988
imp 1061 1407
imp 917 1408
= 1060 8
= 1406 849
imp 1410 1411
imp 917 1412
all 1413
= 1406 231
imp 1410 1415
imp 936 1416
all 1417
all 1418
+ 1 101
= 1420 8
+ 988 950
= 1422 231
imp 1421 1423
imp 936 1424
all 1425
all 1426
all 1427
spec 966 1 979
spec 1428 1 1429
spec 1419 54 1430
spec 1414 1 1431
spec 1409 20 1432
mp 917 1433 985
mp 1061 1434 1125
mp 1365 1405 1435
mp 1314 1363 1436
= 0 1311
= 20 1309
+ 812 826
= 101 1440
+ 1440 0
= 124 1442
imp 93 1443
imp 1441 1444
= 116 8
= 122 11
imp 201 1447
imp 1446 1448
all 1449
= 221 8
+ 221 20
= 1452 11
imp 201 1453
imp 1451 1454
all 1455
all 1456
spec 208 20 309
spec 1457 0 1458
spec 1450 1309 1459
spec 1445 1311 1460
= 0 1440
= 1440 0
+ 1 20
spec 6 20 309
+ 1 814
+ 1 826
= 1467 5
= 826 0
+ 1 813
+ 1 825
= 1471 5
= 825 0
+ 20 1
add0 20
law 1475
= 825 2
spec 56 20 309
refl 813
law 1479
subst 1477 803 20 1478 1480
subst 1473 1474 20 1476 1481
refl 1470
law 1483
subst 1472 813 20 1482 1484
+ 0 825
= 826 1486
spec 52 8 309
refl 814
law 1489
subst 1487 812 1 1488 1490
subst 1469 1470 1464 1485 1491
subst 1469 1464 20 1465 1492
refl 1466
law 1494
subst 1468 814 20 1493 1495
+ 0 826
= 1440 1497
refl 1309
law 1499
subst 1498 51 1 1297 1500
subst 1463 1466 1464 1496 1501
subst 1463 1464 20 1465 1502
subst 1462 1309 20 1503 1500
mp 1439 1461 1504
+ 802 1315
= 0 1506
= 1506 0
add0 0
law 1509
+ 0 1310
+ 8 1315
= 1512 11
= 1315 0
+ 1 1054
+ 1 1063
= 1516 5
refl 1515
law 1518
subst 1517 1054 1 1280 1519
= 1315 1284
refl 1310
law 1522
subst 1521 812 1 1488 1523
subst 1514 1515 1060 1520 1524
subst 1514 1060 1 1274 1525
refl 1511
law 1527
subst 1513 1310 1 1526 1528
+ 0 1315
= 1506 1530
spec 56 0 309
refl 1311
law 1533
subst 1531 55 0 1532 1534
subst 1508 1511 2 1529 1535
subst 1508 2 0 1510 1536
subst 1507 1311 0 1537 1534
mp 1438 1505 1538
subst 1026 1312 815 1437 1539
mp 1022 1308 1540
subst 808 816 806 1021 1541
refl 792
law 1543
subst 807 792 806 1542 1544
+ 51 1310
+ 806 1546
+ 805 1310
= 1548 805
+ 829 1315
= 1550 829
+ 51 1315
+ 834 1552
= 1553 834
imp 1551 1554
imp 917 1555
+ 841 54
+ 824 1557
+ 1558 1324
= 1559 8
+ 55 1558
+ 51 1324
+ 1561 1562
= 1563 849
imp 1560 1564
imp 917 1565
all 1566
+ 858 54
+ 841 1568
+ 1569 1334
= 1570 8
+ 55 1569
+ 51 1334
+ 1572 1573
= 1574 231
imp 1571 1575
imp 936 1576
all 1577
all 1578
+ 1345 54
+ 858 1580
+ 1581 101
= 1582 8
+ 55 1581
+ 1584 950
= 1585 231
imp 1583 1586
imp 936 1587
all 1588
all 1589
all 1590
spec 966 805 979
spec 1591 1310 1592
spec 1579 54 1593
spec 1567 805 1594
spec 1556 0 1595
mp 917 1596 985
+ 804 1054
= 1598 804
+ 828 1063
= 1600 828
+ 923 1368
= 1602 923
imp 1601 1603
imp 917 1604
+ 1557 1074
= 1606 8
+ 55 1557
+ 1608 1375
= 1609 849
imp 1607 1610
imp 917 1611
all 1612
+ 1568 1088
= 1614 8
+ 55 1568
+ 1616 1383
= 1617 231
imp 1615 1618
imp 936 1619
all 1620
all 1621
+ 1580 101
= 1623 8
+ 55 1580
+ 1625 950
= 1626 231
imp 1624 1627
imp 936 1628
all 1629
all 1630
all 1631
spec 966 804 979
spec 1632 1054 1633
spec 1622 54 1634
spec 1613 804 1635
spec 1605 8 1636
mp 917 1637 985
+ 990 1170
= 1639 990
imp 917 1640
imp 917 1641
= 1639 849
imp 994 1643
imp 917 1644
all 1645
= 1639 231
imp 994 1647
imp 936 1648
all 1649
all 1650
+ 990 950
= 1652 231
imp 1005 1653
imp 936 1654
all 1655
all 1656
all 1657
spec 966 54 979
spec 1658 1 1659
spec 1651 54 1660
spec 1646 54 1661
spec 1642 20 1662
mp 917 1663 985
mp 917 1664 985
mp 1599 1638 1665
mp 1549 1597 1666
= 1 1546
= 793 806
+ 802 829
= 740 1670
= 1 0
+ 1670 0
= 800 1673
imp 1672 1674
imp 1671 1675
= 759 8
+ 759 1
= 1678 11
imp 1672 1679
imp 1677 1680
all 1681
= 779 8
+ 779 20
= 1684 11
imp 201 1685
imp 1683 1686
all 1687
all 1688
spec 208 793 309
spec 1689 1 1690
spec 1682 806 1691
spec 1676 1546 1692
= 740 0
+ 54 746
+ 54 739
= 1696 0
+ 802 813
+ 55 1698
+ 1053 1699
+ 1052 1698
= 1701 805
+ 803 825
+ 1062 1703
= 1704 829
+ 55 1703
+ 1067 1706
= 1707 834
imp 1705 1708
imp 820 1709
+ 824 842
+ 1073 1711
= 1712 8
+ 55 1711
+ 1078 1714
= 1715 849
imp 1713 1716
imp 820 1717
all 1718
+ 841 859
+ 1087 1720
= 1721 8
+ 55 1720
+ 1092 1723
= 1724 231
imp 1722 1725
imp 854 1726
all 1727
all 1728
+ 1103 877
= 1730 231
imp 1102 1731
imp 854 1732
all 1733
all 1734
all 1735
spec 893 1052 906
spec 1736 1698 1737
spec 1729 54 1738
spec 1719 805 1739
spec 1710 0 1740
mp 820 1741 912
+ 55 825
+ 1131 1743
= 1744 923
imp 919 1745
imp 820 1746
+ 55 842
+ 1139 1748
= 1749 849
imp 928 1750
imp 820 1751
all 1752
+ 55 859
+ 1148 1754
= 1755 231
imp 938 1756
imp 854 1757
all 1758
all 1759
spec 1163 813 1164
spec 1760 54 1761
spec 1753 804 1762
spec 1747 8 1763
mp 820 1764 912
mp 915 1765 1019
mp 1702 1742 1766
= 746 1699
= 739 0
= 1696 1204
imp 1769 1770
imp 1203 1771
= 758 0
+ 54 758
= 1774 11
imp 1773 1775
imp 1208 1776
all 1777
spec 1218 746 1219
spec 1778 1053 1779
spec 1772 1699 1780
mp 1201 1781 1255
+ 51 1698
+ 1311 1783
+ 1310 1698
= 1785 1698
+ 1315 1703
= 1787 1703
+ 51 1703
+ 1319 1789
= 1790 1706
imp 1788 1791
imp 917 1792
+ 1324 1711
= 1794 8
+ 51 1711
+ 1328 1796
= 1797 849
imp 1795 1798
imp 917 1799
all 1800
+ 1334 1720
= 1802 8
+ 51 1720
+ 1338 1804
= 1805 231
imp 1803 1806
imp 936 1807
all 1808
all 1809
+ 871 1
+ 855 1811
+ 1812 101
= 1813 8
+ 55 1812
+ 1815 950
= 1816 231
imp 1814 1817
imp 936 1818
all 1819
all 1820
all 1821
spec 966 1310 979
spec 1822 1698 1823
spec 1810 54 1824
spec 1801 1698 1825
spec 1793 0 1826
mp 917 1827 985
+ 1054 813
= 1829 813
+ 1063 825
= 1831 825
+ 1368 1743
= 1833 1743
imp 1832 1834
imp 820 1835
+ 1074 842
= 1837 8
+ 1375 1748
= 1839 849
imp 1838 1840
imp 820 1841
all 1842
+ 1088 859
= 1844 8
+ 1383 1754
= 1846 231
imp 1845 1847
imp 854 1848
all 1849
all 1850
+ 1811 101
= 1852 8
+ 51 1811
+ 1854 877
= 1855 231
imp 1853 1856
imp 854 1857
all 1858
all 1859
all 1860
spec 893 1054 906
spec 1861 813 1862
spec 1851 54 1863
spec 1843 813 1864
spec 1836 8 1865
mp 820 1866 912
+ 1170 988
= 1868 988
imp 1061 1869
imp 820 1870
= 1868 849
imp 1410 1872
imp 820 1873
all 1874
= 1868 231
imp 1410 1876
imp 854 1877
all 1878
all 1879
+ 1170 877
= 1881 231
imp 1421 1882
imp 854 1883
all 1884
all 1885
all 1886
spec 893 1 906
spec 1887 1 1888
spec 1880 54 1889
spec 1875 1 1890
spec 1871 20 1891
mp 820 1892 912
mp 1061 1893 1125
mp 1830 1867 1894
mp 1786 1828 1895
= 21 1783
= 8 1506
= 202 0
+ 1506 0
= 739 1900
imp 1899 1901
imp 1898 1902
= 224 0
= 758 11
imp 1904 1905
imp 40 1906
all 1907
spec 208 0 309
spec 207 21 1909
spec 1908 1311 1910
spec 1903 1783 1911
mp 1438 1912 1538
+ 1309 1056
+ 814 1055
= 1915 1698
+ 826 1064
= 1917 1703
+ 1318 1068
= 1919 1789
imp 1918 1920
imp 1061 1921
+ 843 1075
= 1923 8
+ 1327 1079
= 1925 1081
imp 1924 1926
imp 1061 1927
all 1928
+ 860 1089
= 1930 8
+ 1337 1093
= 1932 231
imp 1931 1933
imp 1086 1934
all 1935
all 1936
+ 1350 950
= 1938 231
imp 1349 1939
imp 1086 1940
all 1941
all 1942
all 1943
spec 1118 814 1119
spec 1944 1055 1945
spec 1937 1 1946
spec 1929 1698 1947
spec 1922 0 1948
mp 1061 1949 1125
+ 921 1132
= 1951 1743
imp 1367 1952
imp 820 1953
+ 930 1140
= 1955 849
imp 1374 1956
imp 820 1957
all 1958
+ 940 1149
= 1960 231
imp 1382 1961
imp 854 1962
all 1963
all 1964
+ 1392 877
= 1966 231
imp 1391 1967
imp 854 1968
all 1969
all 1970
all 1971
spec 893 813 906
spec 1972 1054 1973
spec 1965 54 1974
spec 1959 813 1975
spec 1954 8 1976
mp 820 1977 912
mp 1365 1978 1435
mp 1916 1950 1979
= 202 1442
imp 201 1981
imp 1441 1982
= 224 11
imp 1209 1984
imp 1446 1985
all 1986
spec 1457 8 1458
spec 1987 1309 1988
spec 1983 1056 1989
mp 1439 1990 1504
mp 1200 1991 1303
subst 1899 1914 1783 1980 1992
mp 1897 1913 1993
subst 1769 1784 1699 1896 1994
mp 1768 1782 1995
subst 1697 1700 806 1767 1996
spec 211 746 309
subst 1694 1695 806 1997 1998
mp 1669 1693 1999
= 1 1310
= 1 1225
imp 1672 2002
spec 217 1 1228
spec 2003 1310 2004
= 1 1054
= 1 214
imp 1672 2007
spec 1237 1 1238
spec 2008 1054 2009
= 1 1
= 1 1234
imp 1672 2012
spec 1247 1 1248
spec 2013 1 2014
refl 1
law 2016
mp 2011 2015 2017
mp 2006 2010 2018
mp 2001 2005 2019
mp 1668 2000 2020
subst 801 1547 806 1667 2021
subst 801 806 792 1545 2022
mp 798 799 2023
intro 2024
mp 757 796 2025
= 766 21
imp 2027 83
all 2028
imp 2029 83
imp 730 2030
imp 322 2031
+ 629 0
= 2033 101
imp 2034 83
all 2035
imp 2036 83
+ 1038 0
= 2038 124
imp 2039 83
all 2040
imp 2041 83
imp 97 2042
imp 2037 2043
all 2044
= 601 101
imp 2046 83
all 2047
imp 2048 83
+ 600 20
+ 2050 0
= 2051 124
imp 2052 83
all 2053
imp 2054 83
imp 97 2055
imp 2049 2056
all 2057
all 2058
spec 133 9 309
spec 2059 0 2060
spec 2045 28 2061
spec 2032 21 2062
mp 171 2063 309
mp 725 2064 309
mp 753 2026 2065
mp 745 747 2066
intro 2067
mp 726 738 2068
intro 2069
gen 2070
gen 2071
gen 2072
mp 257 720 2073
intro 2074
s 21
+ 2076 0
= 2077 20
imp 2078 83
all 2079
imp 2080 83
imp 2081 83
= 249 8
imp 2083 83
all 2084
imp 2085 83
imp 2086 83
= 11 202
imp 2088 83
all 2089
imp 2090 83
imp 2087 2091
spec 198 11 309
spec 2092 8 2093
= 136 20
imp 2095 83
all 2096
imp 2097 83
spec 148 8 309
= 136 2076
imp 2100 83
all 2101
imp 2102 83
= 318 248
imp 2104 83
all 2105
imp 2106 83
imp 2086 326
imp 2107 2108
= 2033 20
imp 2110 83
all 2111
imp 2112 83
= 2033 8
imp 2114 83
all 2115
imp 2116 83
imp 97 2117
imp 2113 2118
all 2119
spec 114 9 309
spec 2120 12 2121
spec 2109 8 2122
spec 2101 0 309
+ 135 8
= 2125 0
+ 802 54
+ 55 2127
= 0 2076
= 2076 0
+ 54 11
+ 54 21
= 2132 0
+ 812 54
+ 51 2134
+ 802 1
+ 55 2136
+ 2135 2137
+ 2134 2136
= 2139 2127
+ 51 809
+ 55 813
+ 2141 2142
+ 55 804
= 2143 2144
imp 915 2145
imp 820 2146
= 918 8
= 1744 849
imp 2148 2149
imp 820 2150
all 2151
= 1749 231
imp 928 2153
imp 854 2154
all 2155
all 2156
+ 856 101
= 2158 8
+ 1148 877
= 2160 231
imp 2159 2161
imp 854 2162
all 2163
all 2164
all 2165
spec 893 2134 906
spec 2166 2136 2167
spec 2157 54 2168
spec 2152 2127 2169
spec 2147 0 2170
mp 820 2171 912
spec 993 8 1016
mp 820 2173 912
mp 917 2174 985
mp 2140 2172 2175
= 11 2137
= 54 2135
= 21 0
+ 1052 0
= 2132 2180
imp 2179 2181
imp 1223 2182
+ 54 202
= 2184 11
imp 1899 2185
imp 1208 2186
all 2187
spec 1218 11 1219
spec 2188 2135 2189
spec 2183 2137 2190
= 54 2134
spec 1227 2134 1229
spec 1233 54 1239
mp 1241 2194 1252
mp 2192 2193 2195
mp 2178 2191 2196
+ 51 2136
+ 812 1
+ 55 2199
+ 2198 2200
+ 2136 2199
= 2202 2136
+ 51 813
+ 55 1054
+ 2204 2205
= 2206 2142
imp 1365 2207
imp 820 2208
= 1366 8
= 1951 849
imp 2210 2211
imp 820 2212
all 2213
= 1955 231
imp 1374 2215
imp 854 2216
all 2217
all 2218
+ 859 101
= 2220 8
+ 940 877
= 2222 231
imp 2221 2223
imp 854 2224
all 2225
all 2226
all 2227
spec 893 2136 906
spec 2228 2199 2229
spec 2219 54 2230
spec 2214 2136 2231
spec 2209 0 2232
mp 820 2233 912
spec 1409 8 1432
mp 917 2235 985
mp 1061 2236 1125
mp 2203 2234 2237
= 0 2200
= 8 2198
= 20 814
+ 814 0
= 21 2242
imp 93 2243
imp 2241 2244
all 1450
spec 208 8 309
spec 2246 0 2247
spec 206 2198 2248
spec 2245 2200 2249
= 0 814
= 814 0
+ 1 2136
= 1470 5
= 813 0
= 813 2
refl 2136
law 2257
subst 2256 802 8 1286 2258
subst 2255 1266 8 1268 2259
refl 2253
law 2261
subst 2254 2136 8 2260 2262
+ 0 813
= 814 2264
refl 2198
law 2266
subst 2265 51 1 1297 2267
subst 2252 2253 1260 2263 2268
subst 2252 1260 8 1261 2269
subst 2251 2198 8 2270 2267
mp 2240 2250 2271
= 0 1055
= 1055 0
+ 0 2199
= 1269 11
= 1054 0
= 1054 2
refl 2199
law 2279
subst 2278 812 1 1488 2280
subst 2277 1060 1 1274 2281
refl 2275
law 2283
subst 2276 2199 1 2282 2284
+ 0 1054
= 1055 2286
refl 2200
law 2288
subst 2287 55 0 1532 2289
subst 2274 2275 2 2285 2290
subst 2274 2 0 1510 2291
subst 2273 2200 0 2292 2289
mp 2239 2272 2293
subst 2179 2201 2137 2238 2294
mp 2177 2197 2295
subst 2133 2138 2128 2176 2296
spec 211 11 309
subst 2130 2131 2128 2297 2298
refl 12
law 2300
subst 2129 12 2128 2299 2301
+ 51 2127
+ 2303 2200
+ 2127 2199
= 2305 2127
+ 51 804
+ 2307 2205
= 2308 2144
imp 1599 2309
imp 820 2310
= 1600 8
+ 51 828
+ 2313 1132
= 2314 849
imp 2312 2315
imp 820 2316
all 2317
+ 51 1557
+ 2319 1140
= 2320 231
imp 1607 2321
imp 854 2322
all 2323
all 2324
+ 1568 101
= 2326 8
+ 51 1568
+ 2328 877
= 2329 231
imp 2327 2330
imp 854 2331
all 2332
all 2333
all 2334
spec 893 2127 906
spec 2335 2199 2336
spec 2325 54 2337
spec 2318 2127 2338
spec 2311 0 2339
mp 820 2340 912
spec 1642 8 1662
mp 917 2342 985
mp 917 2343 985
mp 2306 2341 2344
= 9 2303
+ 812 804
= 135 2347
+ 2347 0
= 2125 2349
imp 93 2350
imp 2348 2351
+ 317 20
= 2353 11
imp 201 2354
imp 1031 2355
all 2356
spec 1043 0 1044
spec 2357 2303 2358
spec 2352 2200 2359
+ 2135 2198
+ 2141 2204
= 2362 2307
imp 915 2363
imp 1061 2364
+ 1131 921
= 2366 1081
imp 2148 2367
imp 1061 2368
all 2369
+ 1139 930
= 2371 231
imp 928 2372
imp 1086 2373
all 2374
all 2375
+ 1148 950
= 2377 231
imp 2159 2378
imp 1086 2379
all 2380
all 2381
all 2382
spec 1118 2134 1119
spec 2383 2136 2384
spec 2376 1 2385
spec 2370 2127 2386
spec 2365 0 2387
mp 1061 2388 1125
mp 2140 2389 2175
= 1050 2180
imp 201 2391
imp 1223 2392
spec 1213 2135 1220
spec 2393 2198 2394
mp 2178 2395 2196
mp 2240 2396 2271
subst 1051 2361 2303 2390 2397
subst 1048 1049 2303 2398 1306
mp 2346 2360 2399
mp 2239 2400 2293
subst 2126 2304 2128 2345 2401
subst 2126 2128 12 2302 2402
mp 13 2124 2403
intro 2404
mp 2103 2123 2405
mp 2081 2406 309
mp 2098 2099 2407
intro 2408
mp 2082 2094 2409
gen 2410
gen 2411
mp 247 2075 2412
intro 2413
* 435 8
+ 2415 221
* 220 8
+ 2417 116
+ 2416 2418
= 2419 0
* 222 0
+ 2421 224
+ 435 220
* 2423 8
+ 2424 777
= 2425 0
+ 70 224
* 101 8
+ 2428 777
+ 2428 0
= 2429 2430
refl 2427
law 2432
subst 2431 224 8 309 2433
+ 64 777
= 2425 2435
refl 2422
law 2437
subst 2436 222 20 309 2438
subst 2426 2427 231 2434 2439
* 0 221
* 0 220
+ 101 116
+ 2442 2443
+ 2441 2444
= 0 2425
+ 2441 2442
+ 2447 2443
* 8 220
* 8 435
+ 2449 2450
+ 2451 0
+ 2450 0
+ 2449 2453
= 2452 2454
* 20 435
+ 2456 8
+ 2457 0
+ 2456 11
= 2458 2459
all 2460
spec 26 2441 309
spec 2461 2442 2462
spec 2455 2443 2463
+ 2447 224
+ 2451 777
= 2466 2452
+ 0 221
= 297 2468
spec 18 116 309
spec 2469 101 2470
refl 2465
law 2472
subst 2467 224 2443 2471 2473
+ 0 777
= 2425 2475
= 2424 0
+ 221 220
* 2478 0
+ 220 435
* 2480 8
= 2481 0
+ 228 226
+ 2417 2415
= 2484 0
+ 2441 226
+ 2449 2415
+ 2449 0
= 2487 2488
* 435 0
* 0 435
= 2490 2491
spec 66 220 309
spec 2492 0 2493
refl 2486
law 2495
subst 2489 226 2442 2494 2496
+ 0 2415
= 2484 2498
= 226 2442
spec 66 221 309
spec 2500 0 2501
refl 2483
law 2503
subst 2499 228 2441 2502 2504
subst 2485 2486 2447 2497 2505
* 2480 0
+ 226 2490
= 2507 2508
* 479 0
+ 2490 59
= 2510 2511
all 2512
spec 80 221 309
spec 2513 220 2514
spec 2509 0 2515
subst 2482 2483 2447 2506 2516
= 2424 64
+ 0 435
= 436 2519
spec 18 220 309
spec 2520 221 2521
refl 2421
law 2523
subst 2518 222 2478 2522 2524
subst 2477 2479 2447 2517 2525
subst 2476 2421 2447 2526 2438
subst 2426 2465 2448 2474 2527
subst 2426 2448 2445 2464 2528
subst 2446 2422 2445 2529 2438
+ 2442 116
+ 2441 101
+ 2531 2532
+ 2450 221
+ 2449 116
+ 2534 2535
= 2536 0
+ 2441 2443
+ 2442 2538
+ 2450 2488
= 2540 2454
* 20 473
+ 2542 11
+ 2542 0
+ 8 2544
= 2543 2545
all 2546
spec 37 2442 309
spec 2547 2441 2548
spec 2541 2443 2549
+ 116 2532
+ 2442 2551
+ 221 2535
+ 2450 2553
= 2554 2453
= 2553 0
+ 2441 224
+ 2449 777
= 2558 2488
refl 2557
law 2560
subst 2559 224 2443 2471 2561
+ 221 2488
+ 2449 297
= 2563 2564
+ 220 11
+ 8 344
= 2566 2567
all 2568
spec 37 116 309
spec 2569 2441 2570
spec 2565 101 2571
subst 2556 2557 2538 2562 2572
refl 2552
law 2574
subst 2555 2551 2538 2573 2575
+ 2534 0
+ 2450 297
= 2577 2578
+ 2542 8
+ 2580 0
= 2581 2543
all 2582
spec 26 2442 309
spec 2583 116 2584
spec 2579 2532 2585
subst 2537 2552 2539 2576 2586
subst 2537 2539 2445 2550 2587
+ 2531 229
+ 2534 2418
= 2590 2577
+ 0 116
= 2418 2592
refl 229
law 2594
subst 2593 228 2441 2502 2595
refl 2589
law 2597
subst 2591 229 2532 2596 2598
+ 0 2418
= 2419 2600
= 2416 2468
refl 227
law 2603
subst 2602 226 2442 2494 2604
refl 230
law 2606
subst 2601 227 2531 2605 2607
subst 2420 2589 2533 2599 2608
subst 2420 2533 2445 2588 2609
subst 2420 2445 2422 2530 2610
subst 2420 2422 231 2440 2611
intro 2612
intro 2613
gen 2614
gen 2615
gen 2616
gen 2617
gen 2618
gen 2619
gen 2620
mp 241 2414 2621
intro 2622
+ 821 8
= 0 2624
= 2624 0
spec 6 0 309
= 2624 16
refl 214
law 2629
subst 2628 213 1 1276 2630
subst 2626 5 0 2627 2631
subst 2625 214 0 2632 2630
subst 201 0 214 2633 309
intro 2634
gen 2635
gen 2636
gen 2637
mp 219 2623 2638
intro 2639
= 9 0
+ 0 54
spec 18 0 309
spec 17 54 2643
+ 8 54
= 0 2645
= 2645 0
s 2
s 1266
= 2649 152
refl 2648
law 2651
subst 2650 2 0 1510 2652
addS 0 1
law 2654
subst 2647 2648 152 2653 2655
refl 2642
law 2657
subst 2646 2642 152 2656 2658
subst 2641 2642 210 2644 2659
gen 2660
mp 212 2640 2661
intro 2662
+ 8 20
+ 20 101
= 2665 28
refl 2664
law 2667
subst 2666 20 0 309 2668
+ 0 101
= 224 2670
refl 202
law 2672
subst 2671 101 8 309 2673
subst 1904 2664 11 2669 2674
intro 2675
intro 2676
gen 2677
gen 2678
gen 2679
gen 2680
mp 209 2663 2681
intro 2682
imp 163 83
spec 194 0 309
spec 193 8 2685
mp 2684 2686 309
mp 171 309 2687
intro 2688
dne 2689
intro 2690
gen 2691
gen 2692
mp 199 2683 2693
intro 2694
= 0 8
imp 2696 83
spec 174 0 309
spec 173 8 2698
imp 110 83
= 11 101
imp 2701 83
all 2702
imp 2703 83
imp 2700 2704
spec 165 8 309
spec 2705 0 2706
mp 159 2707 309
mp 163 2699 2708
imp 201 110
spec 99 8 309
spec 2710 0 2711
refl 0
law 2713
subst 2696 0 8 309 2714
mp 93 2712 2715
mp 97 309 2716
intro 2717
mp 2697 2709 2718
intro 2719
gen 2720
gen 2721
mp 195 2695 2722
intro 2723
mp 180 309 309
intro 2725
intro 2726
mp 183 309 2727
intro 2728
dne 2729
mp 179 2730 309
intro 2731
intro 2732
gen 2733
gen 2734
gen 2735
mp 188 2724 2736
intro 2737
spec 157 0 309
mp 151 2739 309
spec 2035 0 309
+ 629 8
= 2742 0
= 0 101
= 0 122
refl 124
law 2746
subst 2745 124 20 309 2747
refl 20
law 2749
subst 2744 20 124 2748 2750
= 2742 117
subst 535 8 152 309 537
+ 54 2670
+ 101 152
+ 116 9
= 0 2756
= 2756 0
+ 101 210
+ 116 1049
= 2760 0
+ 54 102
+ 116 8
+ 54 2763
= 2764 210
= 117 2592
spec 18 101 309
spec 2766 0 2767
refl 2762
law 2769
subst 2765 102 2670 2768 2770
+ 116 210
+ 54 117
= 2772 2773
+ 221 11
+ 8 297
= 2775 2776
all 2777
spec 37 101 309
spec 2778 54 2779
spec 2774 0 2780
subst 2761 2762 2754 2771 2781
= 2756 117
refl 2755
law 2784
subst 2783 152 210 2660 2785
subst 2758 2759 2754 2782 2786
subst 2757 2755 2754 2787 2785
+ 1004 0
+ 54 116
+ 2790 8
= 2791 0
+ 2790 0
= 2793 2773
+ 1049 0
= 2795 2131
all 2796
spec 26 54 309
spec 2797 101 2798
spec 2794 0 2799
subst 2792 2762 2754 2771 2800
= 2742 16
= 629 0
+ 101 54
spec 2766 54 2767
+ 116 54
= 0 2806
= 2806 0
+ 101 1
s 2809
+ 116 1
s 2811
= 2812 152
add0 101
law 2814
refl 2810
law 2816
subst 2813 2809 101 2815 2817
addS 101 1
law 2819
subst 2808 2810 317 2818 2820
refl 2804
law 2822
subst 2807 2804 317 2821 2823
subst 2803 2804 1004 2805 2824
refl 318
law 2826
subst 2802 317 1004 2825 2827
subst 2743 2789 2754 2801 2828
subst 2743 2754 2755 2788 2829
subst 2752 152 8 2753 2830
subst 2743 124 20 2751 2831
mp 319 2741 2832
intro 2833
mp 2037 309 2834
intro 2835
gen 2836
mp 155 2740 2837
intro 2838
dne 2839
mp 322 309 2840
intro 2841
= 101 102
subst 2696 0 1 309 2714
= 0 2809
refl 1474
law 2846
subst 2845 1474 20 1476 2847
subst 2843 1 0 2844 2848
subst 1209 28 8 309 2849
mp 40 309 2850
intro 2851
dne 2852
mp 322 309 2853
intro 2854
mp 151 2842 2855
intro 2856
dne 2857
mp 322 309 2858
intro 2859
gen 2860
mp 96 309 2861
intro 2862
dne 2863
intro 2864
intro 2865
gen 2866
gen 2867
mp 175 2738 2868
intro 2869
= 11 135
imp 2871 83
all 2872
imp 2873 83
imp 196 2874
all 2875
imp 165 2876
all 2877
imp 86 83
= 11 1
imp 2880 83
all 2881
imp 2882 83
imp 2879 2883
all 2884
ind 165
mp 86 309 667
intro 2887
dne 2888
intro 2889
gen 2890
mp 2885 2886 2891
= 28 317
imp 2893 83
all 2894
imp 2895 83
= 11 629
imp 2897 83
all 2898
imp 2899 83
spec 142 0 309
spec 141 20 2901
imp 287 83
= 11 116
imp 2904 83
all 2905
imp 2906 83
imp 2903 2907
spec 2908 0 309
= 2033 9
imp 2910 83
all 2911
imp 2912 83
imp 287 2913
spec 142 20 309
spec 2914 0 2915
mp 110 2916 309
subst 2117 152 8 2753 2917
mp 322 309 2918
intro 2919
mp 2700 2909 2920
mp 2704 2902 2921
subst 2900 152 8 2753 2922
mp 2896 309 2923
intro 2924
gen 2925
mp 155 2740 2926
intro 2927
dne 2928
mp 2874 309 2929
intro 2930
= 11 317
imp 2932 83
all 2933
imp 2934 83
spec 86 9 309
subst 2935 1 0 2844 2936
mp 2874 309 2937
intro 2938
mp 151 2931 2939
intro 2940
dne 2941
intro 2942
gen 2943
intro 2944
gen 2945
mp 2878 2892 2946
mp 166 2870 2947
intro 2948
= 152 1
imp 2950 83
= 9 152
imp 2952 83
all 2953
imp 2954 83
imp 2951 2955
imp 157 2956
all 2957
imp 2011 83
= 1 152
imp 2960 83
all 2961
imp 2962 83
imp 2959 2963
ind 157
mp 2011 309 2017
intro 2966
dne 2967
intro 2968
mp 2964 2965 2969
= 152 152
spec 2953 0 309
refl 152
law 2973
mp 2971 2972 2974
intro 2975
intro 2976
intro 2977
gen 2978
mp 2958 2970 2979
mp 158 2949 2980
intro 2981
nz 0
law 2983
+ 8 152
= 2985 1266
+ 0 9
= 2987 2
= 9 1
imp 2988 2989
+ 0 135
= 2991 16
= 135 8
imp 2992 2993
all 2994
spec 49 152 309
spec 2995 1 2996
spec 2990 8 2997
+ 20 9
= 2999 0
= 0 1474
refl 1266
law 3002
subst 3001 1266 8 1268 3003
subst 2126 8 1266 3004 309
+ 54 16
= 0 2125
+ 1050 8
= 3008 0
= 2132 210
= 28 45
spec 18 8 309
spec 3011 0 3012
refl 2131
law 3014
subst 3010 11 16 3013 3015
+ 1050 0
+ 54 28
= 3017 3018
spec 2797 8 2798
spec 3019 0 3020
subst 3009 2131 3006 3016 3021
= 2125 16
spec 3011 54 3012
+ 20 54
= 0 3025
= 3025 0
s 1474
= 3028 152
refl 2649
law 3030
subst 3029 1266 8 1268 3031
addS 8 1
law 3033
subst 3027 2649 9 3032 3034
refl 2645
law 3036
subst 3026 2645 9 3035 3037
subst 1048 2645 1049 3024 3038
refl 10
law 3040
subst 3023 9 1049 3039 3041
subst 2126 2795 3006 3022 3042
subst 3007 10 3006 3043 3041
+ 8 210
+ 20 1049
= 3046 0
+ 20 210
= 3048 3018
+ 101 11
+ 8 102
= 3050 3051
all 3052
spec 37 8 309
spec 3053 54 3054
spec 3049 0 3055
subst 3047 2131 3006 3016 3056
= 2999 28
refl 2985
law 3059
subst 3058 152 210 2660 3060
subst 3000 3045 3006 3057 3061
subst 3000 3006 10 3044 3062
subst 3000 10 1266 3005 3063
mp 2986 2998 3064
mp 2950 2984 3065
mp 83 309 3066
intro 3067
gen 3068
mp 146 309 3069
intro 3070
dne 3071
intro 3072
gen 3073
mp 149 2982 3074
intro 3075
= 318 135
imp 3077 83
all 3078
imp 3079 83
spec 3078 0 309
+ 317 8
= 3082 152
= 0 124
refl 28
law 3085
subst 3084 28 8 309 3086
subst 535 8 28 3087 537
= 3082 0
+ 54 45
s 28
s 124
= 0 3092
= 3092 0
+ 45 54
+ 8 101
+ 3096 54
= 3097 0
+ 0 1050
= 3045 2131
spec 37 0 309
spec 36 54 3101
spec 3100 20 3102
+ 0 3025
+ 8 2804
= 3105 11
= 102 2670
spec 18 20 309
spec 3107 54 3108
refl 3104
law 3110
subst 3106 3025 1050 3109 3111
+ 3096 0
= 3113 3051
spec 26 0 309
spec 25 20 3115
spec 3114 54 3116
subst 3098 3104 3099 3112 3117
subst 3098 3099 3090 3103 3118
s 45
= 0 3097
+ 45 1
s 3122
+ 3096 1
s 3124
= 3125 152
add0 45
law 3127
refl 3123
law 3129
subst 3126 3122 45 3128 3130
addS 45 1
law 3132
subst 3098 3123 3120 3131 3133
refl 3095
law 3135
subst 3121 3095 3120 3134 3136
= 3092 152
spec 3107 0 3108
refl 3091
law 3140
subst 3138 28 45 3139 3141
subst 3094 3120 3095 3137 3142
subst 3094 3095 3090 3119 3143
subst 3093 3091 3090 3144 3141
+ 1004 8
= 3146 0
+ 54 124
= 3148 210
refl 3018
law 3150
subst 3149 28 45 3139 3151
= 2789 2762
spec 2797 20 2798
spec 3153 0 3154
subst 3147 3018 3090 3152 3155
= 3082 16
= 317 0
= 0 2804
= 2804 0
= 2810 152
refl 3028
law 3162
subst 3161 1474 20 1476 3163
addS 20 1
law 3165
subst 3160 3028 135 3164 3166
refl 3025
law 3168
subst 3159 3025 135 3167 3169
subst 3158 3025 1050 3109 3170
refl 136
law 3172
subst 3157 135 1050 3171 3173
subst 3089 3017 3090 3156 3174
subst 3089 3090 3091 3145 3175
subst 3083 28 8 3088 3176
mp 137 3081 3177
intro 3178
mp 3080 309 3179
intro 3180
gen 3181
mp 96 309 3182
intro 3183
dne 3184
intro 3185
gen 3186
gen 3187
mp 143 3076 3188
intro 3189
+ 407 0
= 3191 122
imp 3192 83
all 3193
imp 3194 83
+ 547 0
= 3196 407
imp 3197 83
all 3198
imp 3199 83
+ 407 11
= 3201 122
spec 3198 11 309
+ 547 21
= 3204 2670
+ 221 8
= 0 221
= 0 552
refl 3206
law 3209
subst 3208 3206 116 309 3210
refl 116
law 3212
subst 3207 116 3206 3211 3213
+ 552 0
= 3204 3215
= 0 2763
refl 102
law 3218
subst 3217 102 20 309 3219
subst 2744 20 102 3220 2750
= 3204 0
+ 101 221
+ 8 3223
+ 0 3224
+ 3206 102
+ 552 2763
= 0 3227
= 3227 0
+ 8 221
+ 3230 2670
+ 20 220
+ 8 116
+ 3232 3233
= 3234 0
+ 0 3223
+ 8 3236
spec 3053 0 3054
spec 35 3223 3238
+ 221 2670
+ 8 3240
+ 220 3233
+ 20 3242
= 3243 28
= 3242 0
+ 0 407
+ 8 547
= 3247 11
+ 0 220
= 344 3249
spec 18 221 309
spec 3250 101 3251
refl 3246
law 3253
subst 3248 407 3223 3252 3254
+ 435 11
+ 8 436
= 3256 3257
all 3258
spec 37 221 309
spec 3259 0 3260
spec 2568 101 3261
subst 3245 3246 3236 3255 3262
refl 3241
law 3264
subst 3244 3240 3236 3263 3265
+ 3232 0
+ 20 344
= 3267 3268
= 721 3050
all 3270
spec 26 8 309
spec 3271 221 3272
spec 3269 2670 3273
subst 3235 3241 3237 3266 3274
subst 3235 3237 3225 3239 3275
+ 3230 102
+ 3232 2763
= 3278 3267
refl 3277
law 3280
subst 3279 102 2670 2768 3281
+ 0 2763
= 3227 3283
spec 3250 8 3251
refl 3226
law 3286
subst 3284 3206 3230 3285 3287
subst 3229 3277 3231 3282 3288
subst 3229 3231 3225 3276 3289
subst 3228 3226 3225 3290 3287
+ 3223 16
+ 116 220
+ 3293 2664
= 3294 0
+ 0 3230
+ 101 3296
+ 8 3232
+ 116 3298
= 3299 0
+ 101 3230
+ 0 3301
+ 116 3232
+ 8 3303
= 3304 11
+ 116 28
+ 20 117
= 3306 3307
spec 2778 8 2779
spec 3308 221 3309
refl 3302
law 3311
subst 3305 3301 3224 3310 3312
+ 116 11
+ 8 117
= 3314 3315
spec 2778 0 2779
spec 3316 3230 3317
subst 3300 3302 3225 3313 3318
+ 221 16
+ 101 3320
+ 220 2664
+ 116 3322
= 3323 117
= 3322 0
+ 0 3206
+ 8 552
= 3327 11
refl 3326
law 3329
subst 3328 3206 3230 3285 3330
spec 2568 8 3261
subst 3325 3326 3296 3331 3332
refl 3321
law 3334
subst 3324 3320 3296 3333 3335
+ 3293 0
+ 116 344
= 3337 3338
+ 3206 0
= 3340 2775
all 3341
spec 26 101 309
spec 3342 221 3343
spec 3339 16 3344
subst 3295 3321 3297 3336 3345
subst 3295 3297 3225 3319 3346
+ 3223 11
+ 3293 21
= 3349 3337
refl 3348
law 3351
subst 3350 11 16 3013 3352
= 3204 746
refl 3201
law 3355
subst 3354 407 3223 3252 3356
subst 3222 3348 3292 3353 3357
subst 3222 3292 3225 3347 3358
subst 3222 3225 3226 3291 3359
subst 3216 102 20 3221 3360
subst 3205 3206 116 3214 3361
mp 3202 3203 3362
intro 3363
mp 3200 309 3364
intro 3365
gen 3366
mp 105 309 3367
intro 3368
dne 3369
mp 3195 309 3370
intro 3371
gen 3372
mp 120 309 3373
intro 3374
dne 3375
intro 3376
intro 3377
gen 3378
gen 3379
gen 3380
gen 3381
mp 134 3190 3382
intro 3383
= 3314 20
spec 339 11 309
+ 221 21
= 3387 0
= 3387 16
= 0 116
= 0 1452
refl 2763
law 3392
subst 3391 2763 101 309 3393
refl 101
law 3395
subst 3390 101 2763 3394 3396
+ 0 3233
+ 2763 0
+ 1452 8
= 0 3400
= 3400 0
+ 3233 0
+ 20 221
+ 3404 8
= 3405 0
+ 8 2592
spec 35 116 3238
+ 20 3206
= 3409 28
spec 2469 0 2470
refl 3315
law 3412
subst 3410 117 2592 3411 3413
+ 3404 0
+ 20 297
= 3415 3416
spec 3271 116 3272
spec 3417 0 3418
subst 3406 3315 3407 3414 3419
subst 3406 3407 3398 3408 3420
= 3400 16
spec 2469 8 2470
refl 3399
law 3424
subst 3422 2763 3233 3423 3425
subst 3402 3403 3398 3421 3426
subst 3401 3399 3398 3427 3425
+ 116 16
+ 221 2664
= 3430 0
+ 8 1452
= 3432 11
refl 3283
law 3434
subst 3433 2763 3233 3423 3435
spec 2569 0 2570
spec 2777 8 3437
subst 3431 3283 3398 3436 3438
= 3387 297
refl 3314
law 3441
subst 3440 11 16 3013 3442
subst 3388 3429 3398 3439 3443
subst 3388 3398 3399 3428 3444
subst 3389 2763 101 3397 3445
subst 3388 102 20 3221 3446
mp 3385 3386 3447
intro 3448
mp 341 309 3449
intro 3450
gen 3451
mp 105 309 3452
intro 3453
dne 3454
mp 337 309 3455
intro 3456
gen 3457
mp 105 309 3458
intro 3459
dne 3460
intro 3461
intro 3462
gen 3463
gen 3464
gen 3465
mp 115 3384 3466
intro 3467
= 1266 0
spec 95 1 309
= 1474 0
subst 3471 8 0 309 1268
mp 3469 3470 3472
intro 3473
intro 3474
gen 3475
gen 3476
mp 100 3468 3477
intro 3478
= 2642 152
spec 89 54 309
= 0 9
subst 3482 152 210 2660 2974
subst 2647 210 152 3483 2644
mp 3480 3481 3484
intro 3485
gen 3486
mp 92 3479 3487
intro 3488
spec 84 0 309
mp 6 3490 2627
intro 3491
gen 3492
mp 87 3489 3493
intro 3494
* 202 8
= 3496 0
* 0 21
* 8 202
= 3499 0
* 0 20
+ 3501 64
* 8 101
* 8 20
+ 3503 3504
= 3505 0
+ 70 64
+ 2428 3504
= 3508 2430
spec 66 0 309
spec 65 8 3510
refl 3507
law 3512
subst 3509 64 59 3511 3513
+ 0 3504
= 3505 3515
spec 65 20 3510
refl 3502
law 3518
subst 3516 3501 70 3517 3519
subst 3506 3507 77 3514 3520
* 8 102
+ 3503 59
= 3522 3523
spec 74 0 309
spec 73 20 3525
spec 3524 8 3526
subst 3500 3502 77 3521 3527
* 202 0
* 0 202
= 3529 3530
spec 66 21 309
spec 3531 0 3532
subst 3497 3498 77 3528 3533
gen 3534
gen 3535
gen 3536
mp 81 3495 3537
intro 3538
* 20 2985
* 20 152
+ 69 3541
= 3540 3542
imp 72 3543
all 3544
* 8 2
* 8 1
+ 59 3547
= 3546 3548
ind 72
* 20 1266
= 3551 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3555 3556
* 20 1
= 0 3558
mul0 8
law 3560
refl 3547
law 3562
subst 3559 3547 1 3561 3563
refl 3554
law 3565
subst 3557 1 3547 3564 3566
= 0 3555
add0 59
law 3569
subst 3568 3554 59 3570 3566
subst 3553 3554 3548 3567 3571
= 3551 70
refl 3546
law 3574
subst 3573 2 0 1510 3575
subst 3552 59 3548 3572 3576
mp 3549 3550 3577
* 101 2999
= 3579 0
* 20 12
* 101 2076
= 3582 0
+ 68 20
* 101 21
+ 3585 101
= 3586 0
+ 71 20
* 101 20
+ 3589 2428
+ 3590 101
= 3591 0
+ 70 20
+ 69 3593
+ 2428 101
+ 3589 3595
+ 3589 0
= 3596 3597
* 101 9
= 0 3599
mulS 20 0
law 3601
refl 3541
law 3603
subst 3600 3541 3593 3602 3604
refl 3594
law 3606
subst 3598 3593 3541 3605 3607
+ 3590 0
+ 3589 2430
= 3609 3610
* 116 101
+ 3612 8
+ 3613 0
+ 3612 11
= 3614 3615
all 3616
spec 26 69 309
spec 3617 70 3618
spec 3611 20 3619
subst 3592 3594 3542 3608 3620
= 3586 2670
refl 3584
law 3623
subst 3622 68 71 309 3624
subst 3587 3588 3542 3621 3625
mulS 20 11
law 3627
subst 3583 3584 3542 3626 3628
* 101 0
= 3579 3630
addS 8 0
law 3632
refl 3540
law 3634
subst 3631 2985 12 3633 3635
subst 3580 3581 3542 3629 3636
intro 3637
gen 3638
mp 3545 3578 3639
gen 3640
gen 3641
mp 75 3539 3642
intro 3643
* 8 152
* 152 8
= 3645 3646
imp 65 3647
all 3648
* 0 1
= 3650 51
ind 65
= 3547 0
= 0 812
refl 51
law 3655
subst 3654 51 1 1297 3656
mul0 0
law 3658
subst 3653 1 51 3657 3659
mp 3651 3652 3660
* 20 9
= 3662 0
+ 59 8
+ 69 20
= 3665 0
+ 64 8
* 9 20
= 0 3668
spec 62 0 309
spec 61 8 3670
refl 3646
law 3672
subst 3669 3646 3667 3671 3673
= 3665 45
refl 3664
law 3676
subst 3675 59 64 309 3677
subst 3666 3667 3646 3674 3678
mulS 8 0
law 3680
subst 3663 3664 3646 3679 3681
intro 3682
gen 3683
mp 3649 3661 3684
gen 3685
mp 67 3644 3686
intro 3687
* 9 152
+ 3645 152
= 3689 3690
imp 61 3691
all 3692
* 152 1
+ 3650 1
= 3694 3695
ind 61
* 9 1
= 3698 0
+ 3547 1
= 0 3700
add0 3650
law 3702
refl 3695
law 3704
subst 3701 3695 3650 3703 3705
= 0 3547
refl 3650
law 3708
subst 3707 3650 1 3659 3709
subst 1672 3650 3695 3706 3710
mul0 152
law 3712
subst 3699 1 3695 3711 3713
mp 3696 3697 3714
* 135 9
= 3716 0
+ 58 9
* 135 8
+ 3719 135
= 3720 0
+ 60 9
+ 69 8
+ 3723 135
= 3724 0
+ 60 8
s 3726
+ 3723 20
s 3728
= 3729 0
+ 3664 0
s 3731
+ 3665 8
s 3733
= 3734 0
+ 3664 152
+ 3665 9
= 3737 2987
= 0 3662
refl 3645
law 3740
subst 3739 3645 3664 3681 3741
refl 3736
law 3743
subst 3738 3664 3645 3742 3744
= 0 3737
addS 3664 0
law 3747
subst 3746 3736 3732 3748 3744
subst 3735 3736 3690 3745 3749
= 3729 152
+ 3723 0
+ 3556 8
= 3752 3753
+ 3589 8
+ 3755 0
+ 3597 8
= 3756 3757
all 3758
spec 32 59 309
spec 3759 0 3760
spec 3754 8 3761
refl 3727
law 3763
subst 3751 3726 3731 3762 3764
subst 3730 3732 3690 3750 3765
addS 60 8
law 3767
subst 3725 3727 3690 3766 3768
= 3720 2991
refl 3718
law 3771
subst 3770 58 60 309 3772
subst 3721 3722 3690 3769 3773
mulS 9 0
law 3775
subst 3717 3718 3690 3774 3776
intro 3777
gen 3778
mp 3693 3715 3779
gen 3780
mp 63 3688 3781
intro 3782
* 54 152
= 3784 152
imp 56 3785
all 3786
* 54 1
= 3788 1
ind 56
mul0 54
law 3791
mp 3789 3790 3792
* 54 9
= 3794 0
= 2127 0
s 988
s 2136
= 3798 0
s 55
s 802
= 3801 152
refl 3800
law 3803
subst 3802 55 0 309 3804
= 3798 152
add0 55
law 3807
refl 3797
law 3809
subst 3806 988 55 3808 3810
subst 3799 3800 152 3805 3811
addS 55 1
law 3813
subst 3796 3797 152 3812 3814
mulS 54 0
law 3816
subst 3795 990 152 3815 3817
intro 3818
gen 3819
mp 3787 3793 3820
mp 57 3783 3821
intro 3822
* 1 152
= 3824 1
imp 52 3825
all 3826
* 1 1
= 3828 1
ind 52
mul0 1
law 3831
mp 3829 3830 3832
* 1 9
= 3834 0
= 2199 0
add0 51
law 3837
subst 3836 51 1 309 3838
mulS 1 0
law 3840
subst 3835 1170 1 3839 3841
intro 3842
gen 3843
mp 3827 3833 3844
mp 53 3823 3845
intro 3846
= 102 28
= 101 20
imp 3848 3849
= 117 11
imp 3851 1446
all 3852
spec 43 20 309
spec 3853 8 3854
spec 3850 0 3855
= 3096 0
spec 17 8 2643
subst 3857 16 11 3858 309
subst 1026 45 11 3859 3139
mp 39 3856 3860
intro 3861
gen 3862
gen 3863
gen 3864
mp 50 3847 3865
intro 3866
+ 20 152
= 3868 2985
imp 3869 40
imp 41 3870
all 3871
= 1266 2
imp 3873 93
ind 41
subst 3471 2 0 1510 309
subst 201 1266 0 3876 3004
intro 3877
mp 3874 3875 3878
= 3091 12
inj 28 11
law 3881
+ 101 9
= 3883 0
subst 3884 2985 12 3633 309
= 0 3883
addS 20 0
law 3887
refl 3868
law 3889
subst 3886 3868 3091 3888 3890
subst 3094 3868 12 3885 3891
mp 3880 3882 3892
mp 39 309 3893
intro 3894
intro 3895
gen 3896
mp 3872 3879 3897
gen 3898
gen 3899
mp 44 3867 3900
intro 3901
+ 101 21
= 3903 0
+ 202 8
= 3905 0
+ 2664 0
+ 2665 0
+ 20 102
= 3908 3909
spec 3271 20 3272
spec 3910 0 3911
= 3905 16
spec 3107 8 3108
refl 22
law 3915
subst 3913 21 2664 3914 3916
subst 3906 3907 34 3912 3917
= 0 3905
+ 202 0
+ 101 28
= 3920 3921
= 3399 3314
all 3923
spec 26 20 309
spec 3924 8 3925
spec 3922 0 3926
subst 3919 22 23 3927 3916
subst 3904 22 34 3918 3928
gen 3929
gen 3930
gen 3931
mp 38 3902 3932
intro 3933
+ 20 16
+ 124 20
= 0 3936
spec 3924 0 3925
spec 3270 8 3938
refl 29
law 3940
subst 3937 29 3935 3939 3941
= 3903 102
refl 23
law 3944
subst 3943 11 16 3013 3945
subst 3904 3935 29 3942 3946
subst 3906 23 29 3947 3927
gen 3948
gen 3949
gen 3950
mp 33 3934 3951
intro 3952
+ 21 152
+ 20 2985
= 3954 3955
imp 24 3956
all 3957
+ 11 1
+ 8 2
= 3959 3960
ind 24
+ 21 1
= 3963 0
= 21 28
= 0 1266
refl 2
law 3967
subst 3966 2 0 1510 3968
refl 11
law 3970
subst 3965 0 2 3969 3971
add0 11
law 3973
subst 3964 11 3960 3972 3974
mp 3961 3962 3975
+ 202 9
= 3977 0
s 22
s 3905
= 3980 0
s 23
s 3903
= 3983 0
+ 20 12
+ 101 2076
= 3986 102
= 0 2999
subst 3988 2985 12 3633 3060
refl 3985
law 3990
subst 3987 12 2985 3989 3991
= 0 3986
addS 20 11
law 3994
subst 3993 3985 3982 3995 3991
subst 3984 3985 3955 3992 3996
= 3980 152
refl 3979
law 3999
subst 3998 22 23 309 4000
subst 3981 3982 3955 3997 4001
addS 21 0
law 4003
subst 3978 3979 3955 4002 4004
intro 4005
gen 4006
mp 3958 3976 4007
gen 4008
gen 4009
mp 27 3953 4010
intro 4011
+ 152 8
= 2985 4013
imp 17 4014
all 4015
= 2 5
ind 17
= 0 1260
refl 5
law 4020
subst 4019 5 0 2627 4021
subst 3469 0 5 4022 1510
mp 4017 4018 4023
s 16
+ 9 20
= 0 4026
spec 14 0 309
spec 13 8 4028
refl 4013
law 4030
subst 4027 4013 4025 4029 4031
= 2076 152
subst 4033 11 16 309 2301
subst 2130 4025 4013 4032 4034
subst 3000 12 4013 4035 3633
intro 4036
gen 4037
mp 4016 4024 4038
gen 4039
mp 19 4012 4040
intro 4041
+ 9 152
s 2985
= 4043 4044
imp 13 4045
all 4046
+ 152 1
= 4048 2648
ind 13
+ 9 1
= 4051 0
subst 2952 0 2 3969 2974
add0 152
law 4054
subst 4052 152 2648 4053 4055
mp 4049 4050 4056
+ 135 9
= 4058 0
s 10
s 2125
= 4061 0
s 12
s 2076
= 4064 152
refl 4063
law 4066
subst 4065 12 2985 3989 4067
= 4061 152
refl 4060
law 4070
subst 4069 10 12 309 4071
subst 4062 4063 4044 4068 4072
addS 9 0
law 4074
subst 4059 4060 4044 4073 4075
intro 4076
gen 4077
mp 4047 4057 4078
gen 4079
mp 15 4042 4080
intro 4081
+ 1 152
= 4083 152
imp 6 4084
all 4085
ind 6
mp 1061 4087 1274
+ 1 9
= 4089 0
s 5
s 1260
= 4092 152
refl 4091
law 4094
subst 4093 5 0 309 4095
addS 1 0
law 4097
subst 4090 4091 152 4096 4098
intro 4099
gen 4100
mp 4086 4088 4101
mp 7 4082 4102
intro 4103
gen 1510
mp 4 4104 4105"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((n4 = (n0 + n5)) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (n2 = 0))) → ((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (n4 = (n0 + n5)))) → ((∃ n5 : Nat, ((n1 + n5) = n3)) → ((∃ n5 : Nat, ((n3 + n5) = n4)) → False))))))))) :=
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
