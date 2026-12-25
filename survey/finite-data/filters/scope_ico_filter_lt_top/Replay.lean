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
= 27 9
imp 43 5
all 44
imp 45 5
imp 42 46
imp 38 47
imp 24 48
all 49
all 50
all 51
all 52
all 53"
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
= 117 20
imp 309 83
all 310
imp 311 83
= 136 221
imp 313 83
all 314
imp 315 83
imp 301 171
imp 316 317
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
hyp
spec 114 152 332
spec 331 101 333
spec 318 8 334
mp 305 335 332
mp 312 336 332
intro 337
mp 305 332 332
intro 339
intro 340
mp 307 332 341
intro 342
dne 343
mp 305 338 344
intro 345
mp 301 332 332
intro 347
intro 348
mp 307 332 349
intro 350
dne 351
mp 301 346 352
intro 353
= 8 297
imp 355 83
imp 305 356
imp 357 83
imp 358 83
all 359
imp 360 83
= 297 116
imp 362 83
all 363
imp 364 83
= 122 101
imp 365 366
= 117 221
imp 368 83
all 369
imp 370 83
= 20 1
imp 371 372
imp 373 83
imp 367 374
imp 375 83
+ 220 0
= 377 221
imp 378 83
all 379
imp 380 83
+ 221 101
= 382 116
imp 381 383
= 297 220
imp 385 83
all 386
imp 387 83
= 101 1
imp 388 389
imp 390 83
imp 384 391
imp 392 83
= 10 221
imp 394 83
all 395
imp 396 83
= 8 377
imp 398 83
imp 397 399
imp 400 83
imp 401 83
all 402
imp 403 83
= 377 8
imp 405 83
all 406
imp 407 83
imp 397 83
imp 408 409
imp 410 83
imp 404 411
imp 393 412
v n7
+ 414 0
= 415 220
imp 416 83
all 417
imp 418 83
+ 220 8
= 420 221
imp 419 421
= 377 414
imp 423 83
all 424
imp 425 83
imp 426 268
imp 427 83
imp 422 428
imp 429 83
= 8 415
imp 431 83
imp 276 432
imp 433 83
imp 434 83
all 435
imp 436 83
= 415 8
imp 438 83
all 439
imp 440 83
= 10 220
imp 442 83
all 443
imp 444 83
imp 445 83
imp 441 446
imp 447 83
imp 437 448
imp 430 449
all 450
v n8
+ 452 0
= 453 101
imp 454 83
all 455
imp 456 83
+ 414 8
= 458 20
imp 457 459
= 102 452
imp 461 83
all 462
imp 463 83
imp 464 268
imp 465 83
imp 460 466
imp 467 83
= 8 453
imp 469 83
imp 276 470
imp 471 83
imp 472 83
all 473
imp 474 83
= 453 8
imp 476 83
all 477
imp 478 83
imp 479 288
imp 480 83
imp 475 481
imp 468 482
all 483
all 484
spec 295 116 332
spec 485 101 486
spec 451 20 487
spec 413 0 488
mp 376 489 332
mp 361 490 332
mp 308 354 491
intro 492
intro 493
intro 494
gen 495
gen 496
gen 497
gen 498
gen 499
intro 500
= 297 20
imp 502 83
all 503
imp 504 83
= 136 116
imp 506 83
all 507
imp 508 83
imp 509 83
imp 505 510
imp 511 83
imp 371 83
= 0 20
refl 8
law 515
subst 514 8 117 332 516
= 377 420
imp 518 83
all 519
imp 520 83
spec 246 116 332
spec 521 0 522
subst 408 117 8 517 523
mp 505 332 524
+ 220 116
= 10 526
imp 527 83
all 528
imp 529 83
+ 220 20
s 531
+ 532 0
= 533 420
imp 534 83
all 535
imp 536 83
imp 171 537
+ 414 20
s 539
+ 540 0
= 541 458
imp 542 83
all 543
imp 544 83
imp 171 545
all 546
spec 256 116 332
spec 547 0 548
spec 538 20 549
mp 276 550 332
subst 530 117 8 517 551
subst 328 122 101 332 552
mp 509 525 553
intro 554
intro 555
imp 381 362
imp 388 150
imp 558 83
imp 557 559
imp 560 83
imp 561 557
= 28 220
imp 563 83
all 564
imp 565 83
= 11 221
imp 566 567
= 377 20
imp 569 83
all 570
imp 571 83
imp 572 150
imp 573 83
imp 568 574
imp 575 83
imp 576 568
all 577
spec 187 101 332
spec 578 116 579
spec 562 20 580
mp 376 581 332
s 221
+ 583 0
= 584 116
imp 585 83
all 586
imp 587 83
= 297 583
imp 589 83
all 590
imp 591 83
s 220
= 377 593
imp 594 83
all 595
imp 596 83
+ 593 0
= 598 8
imp 599 83
all 600
imp 601 83
imp 602 408
imp 597 603
= 415 20
imp 605 83
all 606
imp 607 83
imp 97 441
imp 608 609
all 610
s 116
spec 114 116 332
spec 611 612 613
spec 604 101 614
spec 91 116 332
mp 592 615 616
imp 301 83
imp 618 397
spec 194 101 332
spec 619 116 620
mp 513 621 332
mp 588 617 622
mp 365 582 623
mp 366 556 624
mp 512 332 625
intro 626
spec 148 0 332
= 10 1
imp 629 83
all 630
imp 631 83
= 136 1
imp 633 83
all 634
imp 635 83
imp 86 171
imp 636 637
spec 331 1 333
spec 638 0 639
imp 561 558
imp 576 573
all 642
spec 260 101 332
spec 643 116 644
spec 641 20 645
mp 376 646 332
mp 371 647 332
subst 171 20 1 648 332
mp 632 640 649
spec 86 0 332
mp 86 650 651
mp 147 628 652
intro 653
dne 654
mp 512 332 655
intro 656
mp 513 627 657
intro 658
dne 659
intro 660
mp 277 332 332
intro 662
intro 663
mp 279 332 664
intro 665
dne 666
mp 277 661 667
intro 668
mp 276 332 332
intro 670
intro 671
mp 279 332 672
intro 673
dne 674
mp 276 669 675
mp 512 332 676
intro 677
gen 678
mp 282 332 679
intro 680
dne 681
intro 682
intro 683
gen 684
gen 685
gen 686
gen 687
mp 296 501 688
intro 689
mp 181 332 332
intro 691
intro 692
mp 183 332 693
intro 694
dne 695
mp 106 696 332
intro 697
intro 698
gen 699
gen 700
gen 701
mp 261 690 702
intro 703
+ 124 0
= 705 202
imp 706 83
all 707
imp 708 83
imp 709 83
= 123 8
imp 711 83
all 712
imp 713 83
imp 714 83
= 10 122
imp 716 83
all 717
imp 718 83
imp 715 719
spec 194 28 332
spec 720 21 721
+ 8 202
s 723
+ 724 0
= 725 723
imp 726 83
all 727
imp 728 83
+ 0 21
spec 148 730 332
+ 135 124
+ 732 0
= 733 723
imp 734 83
all 735
imp 736 83
= 725 732
imp 738 83
all 739
imp 740 83
+ 20 224
s 742
+ 743 0
+ 319 122
= 744 745
imp 746 83
all 747
imp 748 83
+ 745 0
= 750 8
imp 751 83
all 752
imp 753 83
= 744 8
imp 755 83
all 756
imp 757 83
imp 754 758
imp 749 759
+ 221 116
+ 101 761
s 762
+ 763 0
= 764 20
imp 765 83
all 766
imp 767 83
= 764 8
imp 769 83
all 770
imp 771 83
imp 97 772
imp 768 773
all 774
+ 9 28
s 730
spec 114 777 332
spec 775 776 778
spec 760 730 779
+ 777 1
= 781 776
spec 739 1 332
+ 724 1
= 784 0
* 54 8
* 54 20
+ 787 54
+ 786 788
+ 55 789
= 0 732
= 732 0
+ 213 54
+ 786 793
+ 51 794
* 1 8
+ 787 1
+ 796 797
+ 55 798
+ 795 799
+ 794 798
= 801 789
+ 1 54
= 803 54
* 1 101
+ 805 54
+ 787 806
* 54 101
+ 808 1
+ 213 809
+ 807 810
+ 808 54
+ 787 812
= 811 813
+ 51 807
+ 55 810
+ 815 816
+ 55 813
= 817 818
imp 814 819
imp 804 820
* 1 116
+ 822 54
+ 808 823
* 54 116
+ 825 1
+ 805 826
+ 824 827
= 828 8
+ 51 824
+ 55 827
+ 830 831
+ 55 8
= 832 833
imp 829 834
imp 804 835
all 836
= 803 20
* 1 221
+ 839 54
+ 825 840
* 54 221
+ 842 1
+ 822 843
+ 841 844
= 845 8
+ 51 841
+ 55 844
+ 847 848
= 849 231
imp 846 850
imp 838 851
all 852
all 853
* 1 220
+ 855 54
+ 842 856
+ 857 101
= 858 8
+ 51 857
+ 55 101
+ 860 861
= 862 231
imp 859 863
imp 838 864
all 865
all 866
all 867
+ 51 116
+ 869 861
= 870 231
imp 225 871
imp 838 872
all 873
all 874
all 875
all 876
+ 1 221
= 878 20
+ 869 229
= 880 231
imp 225 881
imp 879 882
all 883
all 884
all 885
all 886
all 887
spec 240 1 332
spec 888 54 889
spec 877 794 890
spec 868 798 891
spec 854 54 892
spec 837 789 893
spec 821 0 894
spec 6 54 332
mp 804 895 896
+ 793 797
= 898 788
+ 54 1
= 900 54
+ 806 809
= 902 812
+ 55 806
+ 51 809
+ 904 905
+ 55 812
= 906 907
imp 903 908
imp 901 909
+ 823 826
= 911 8
+ 55 823
+ 51 826
+ 913 914
= 915 833
imp 912 916
imp 901 917
all 918
= 900 20
+ 840 843
= 921 8
+ 55 840
+ 51 843
+ 923 924
= 925 231
imp 922 926
imp 920 927
all 928
all 929
+ 856 101
= 931 8
+ 55 856
+ 51 101
+ 933 934
= 935 231
imp 932 936
imp 920 937
all 938
all 939
all 940
+ 55 116
+ 942 934
= 943 231
imp 225 944
imp 920 945
all 946
all 947
all 948
all 949
+ 54 221
= 951 20
+ 942 229
= 953 231
imp 225 954
imp 952 955
all 956
all 957
all 958
all 959
all 960
spec 240 54 332
spec 961 1 962
spec 950 793 963
spec 941 797 964
spec 930 54 965
spec 919 788 966
spec 910 8 967
spec 3 54 332
mp 901 968 969
+ 51 54
+ 55 1
+ 971 972
+ 55 54
= 973 974
imp 901 975
imp 804 976
= 900 8
= 973 833
imp 978 979
imp 804 980
all 981
= 973 231
imp 978 983
imp 838 984
all 985
all 986
+ 54 101
= 988 8
+ 971 861
= 990 231
imp 989 991
imp 838 992
all 993
all 994
all 995
spec 877 54 890
spec 996 1 997
spec 987 54 998
spec 982 54 999
spec 977 20 1000
mp 804 1001 896
mp 901 1002 969
mp 899 970 1003
mp 802 897 1004
= 28 799
= 9 795
+ 796 807
= 135 1008
= 124 0
+ 1008 0
= 732 1011
imp 1010 1012
imp 1009 1013
= 319 8
= 122 0
= 745 11
imp 1016 1017
imp 1015 1018
all 1019
= 612 8
+ 612 20
= 1022 11
imp 201 1023
imp 1021 1024
all 1025
all 1026
spec 208 9 332
spec 1027 28 1028
spec 1020 795 1029
spec 1014 799 1030
= 135 0
+ 54 8
+ 54 20
= 1034 0
+ 796 793
+ 51 1036
+ 213 1
+ 786 1038
+ 51 1039
+ 1037 1040
+ 1036 1039
= 1042 794
+ 1 1
= 1044 1
+ 213 806
+ 805 1
+ 787 1047
+ 1046 1048
= 1049 807
+ 51 1046
+ 51 1048
+ 1051 1052
= 1053 815
imp 1050 1054
imp 1045 1055
+ 805 823
+ 822 1
+ 808 1058
+ 1057 1059
= 1060 8
+ 51 1057
+ 51 1059
+ 1062 1063
+ 51 8
= 1064 1065
imp 1061 1066
imp 1045 1067
all 1068
= 1044 20
+ 822 840
+ 839 1
+ 825 1072
+ 1071 1073
= 1074 8
+ 51 1071
+ 51 1073
+ 1076 1077
= 1078 231
imp 1075 1079
imp 1070 1080
all 1081
all 1082
+ 839 856
+ 1084 101
= 1085 8
+ 51 1084
+ 1087 934
= 1088 231
imp 1086 1089
imp 1070 1090
all 1091
all 1092
all 1093
+ 869 934
= 1095 231
imp 225 1096
imp 1070 1097
all 1098
all 1099
all 1100
all 1101
spec 888 1 889
spec 1102 1036 1103
spec 1094 1039 1104
spec 1083 1 1105
spec 1069 794 1106
spec 1056 0 1107
spec 3 1 332
mp 1045 1108 1109
+ 793 1038
= 1111 793
+ 806 1047
= 1113 806
+ 51 806
+ 55 1047
+ 1115 1116
= 1117 904
imp 1114 1118
imp 804 1119
+ 823 1058
= 1121 8
+ 51 823
+ 55 1058
+ 1123 1124
= 1125 833
imp 1122 1126
imp 804 1127
all 1128
+ 840 1072
= 1130 8
+ 51 840
+ 55 1072
+ 1132 1133
= 1134 231
imp 1131 1135
imp 838 1136
all 1137
all 1138
+ 51 856
+ 1140 861
= 1141 231
imp 932 1142
imp 838 1143
all 1144
all 1145
all 1146
spec 877 793 890
spec 1147 1038 1148
spec 1139 54 1149
spec 1129 793 1150
spec 1120 8 1151
mp 804 1152 896
+ 51 1
+ 971 1154
= 1155 971
imp 901 1156
imp 1045 1157
= 1155 1065
imp 978 1159
imp 1045 1160
all 1161
= 1155 231
imp 978 1163
imp 1070 1164
all 1165
all 1166
+ 971 934
= 1168 231
imp 989 1169
imp 1070 1170
all 1171
all 1172
all 1173
spec 1102 54 1103
spec 1174 1 1175
spec 1167 1 1176
spec 1162 54 1177
spec 1158 20 1178
mp 1045 1179 1109
mp 901 1180 969
mp 1112 1153 1181
mp 1043 1110 1182
= 8 1040
= 54 1037
+ 796 1046
= 54 1186
+ 1186 0
= 1034 1188
imp 201 1189
imp 1187 1190
= 54 8
= 101 0
= 988 11
imp 1193 1194
imp 1192 1195
all 1196
= 1034 11
imp 201 1198
imp 1192 1199
all 1200
all 1201
spec 208 54 332
spec 1202 8 1203
spec 1197 1037 1204
spec 1191 1040 1205
= 54 1036
= 54 0
+ 796 0
= 54 1209
imp 1208 1210
spec 218 0 332
spec 217 54 1212
spec 1211 1036 1213
= 54 793
= 54 214
imp 1208 1216
+ 805 0
= 8 1218
imp 93 1219
all 1220
spec 218 8 332
spec 1221 54 1222
spec 1217 793 1223
= 54 54
= 54 1218
imp 1208 1226
+ 822 0
= 8 1228
imp 93 1229
all 1230
spec 218 20 332
spec 1231 54 1232
spec 1227 54 1233
refl 54
law 1235
mp 1225 1234 1236
mp 1215 1224 1237
mp 1207 1214 1238
mp 1185 1206 1239
+ 796 1048
= 0 1241
= 1241 0
+ 1 8
spec 6 8 332
+ 1 1039
+ 1 1048
= 1247 5
= 1048 0
+ 8 1
add0 8
law 1251
+ 8 1038
+ 20 1047
= 1254 28
= 1047 0
add0 1
law 1257
= 1047 2
spec 52 20 332
refl 1038
law 1261
subst 1259 213 1 1260 1262
subst 1256 1044 1 1258 1263
refl 1253
law 1265
subst 1255 1038 1 1264 1266
+ 0 1047
= 1048 1268
spec 56 8 332
refl 1039
law 1271
subst 1269 786 8 1270 1272
subst 1249 1253 1250 1267 1273
subst 1249 1250 8 1252 1274
refl 1246
law 1276
subst 1248 1039 8 1275 1277
+ 0 1048
= 1241 1279
spec 52 0 332
refl 1040
law 1282
subst 1280 51 1 1281 1283
subst 1243 1246 1244 1278 1284
subst 1243 1244 8 1245 1285
subst 1242 1040 8 1286 1283
mp 1184 1240 1287
subst 1035 1041 795 1183 1288
spec 211 8 332
subst 1032 1033 795 1289 1290
mp 1007 1031 1291
+ 51 798
+ 796 1038
+ 55 1294
+ 1293 1295
+ 798 1294
= 1297 798
+ 213 1047
+ 810 1299
= 1300 810
+ 51 810
+ 55 1299
+ 1302 1303
= 1304 816
imp 1301 1305
imp 804 1306
+ 805 1058
+ 827 1308
= 1309 8
+ 51 827
+ 55 1308
+ 1311 1312
= 1313 833
imp 1310 1314
imp 804 1315
all 1316
+ 822 1072
+ 844 1318
= 1319 8
+ 51 844
+ 55 1318
+ 1321 1322
= 1323 231
imp 1320 1324
imp 838 1325
all 1326
all 1327
* 54 220
+ 1329 1
+ 839 1330
+ 1331 101
= 1332 8
+ 51 1331
+ 1334 861
= 1335 231
imp 1333 1336
imp 838 1337
all 1338
all 1339
all 1340
spec 877 798 890
spec 1341 1294 1342
spec 1328 54 1343
spec 1317 798 1344
spec 1307 0 1345
mp 804 1346 896
+ 797 1038
= 1348 797
+ 809 1047
= 1350 809
+ 51 1047
+ 905 1352
= 1353 905
imp 1351 1354
imp 1045 1355
+ 826 1058
= 1357 8
+ 51 1058
+ 914 1359
= 1360 1065
imp 1358 1361
imp 1045 1362
all 1363
+ 843 1072
= 1365 8
+ 51 1072
+ 924 1367
= 1368 231
imp 1366 1369
imp 1070 1370
all 1371
all 1372
+ 1330 101
= 1374 8
+ 51 1330
+ 1376 934
= 1377 231
imp 1375 1378
imp 1070 1379
all 1380
all 1381
all 1382
spec 1102 797 1103
spec 1383 1038 1384
spec 1373 1 1385
spec 1364 797 1386
spec 1356 8 1387
mp 1045 1388 1109
+ 972 1154
= 1390 972
imp 1045 1391
imp 901 1392
= 1044 8
= 1390 833
imp 1394 1395
imp 901 1396
all 1397
= 1390 231
imp 1394 1399
imp 920 1400
all 1401
all 1402
+ 1 101
= 1404 8
+ 972 934
= 1406 231
imp 1405 1407
imp 920 1408
all 1409
all 1410
all 1411
spec 950 1 963
spec 1412 1 1413
spec 1403 54 1414
spec 1398 1 1415
spec 1393 20 1416
mp 901 1417 969
mp 1045 1418 1109
mp 1349 1389 1419
mp 1298 1347 1420
= 0 1295
= 20 1293
+ 796 810
= 101 1424
+ 1424 0
= 124 1426
imp 93 1427
imp 1425 1428
= 116 8
= 122 11
imp 201 1431
imp 1430 1432
all 1433
= 221 8
+ 221 20
= 1436 11
imp 201 1437
imp 1435 1438
all 1439
all 1440
spec 208 20 332
spec 1441 0 1442
spec 1434 1293 1443
spec 1429 1295 1444
= 0 1424
= 1424 0
+ 1 20
spec 6 20 332
+ 1 798
+ 1 810
= 1451 5
= 810 0
+ 1 797
+ 1 809
= 1455 5
= 809 0
+ 20 1
add0 20
law 1459
= 809 2
spec 56 20 332
refl 797
law 1463
subst 1461 787 20 1462 1464
subst 1457 1458 20 1460 1465
refl 1454
law 1467
subst 1456 797 20 1466 1468
+ 0 809
= 810 1470
spec 52 8 332
refl 798
law 1473
subst 1471 796 1 1472 1474
subst 1453 1454 1448 1469 1475
subst 1453 1448 20 1449 1476
refl 1450
law 1478
subst 1452 798 20 1477 1479
+ 0 810
= 1424 1481
refl 1293
law 1483
subst 1482 51 1 1281 1484
subst 1447 1450 1448 1480 1485
subst 1447 1448 20 1449 1486
subst 1446 1293 20 1487 1484
mp 1423 1445 1488
+ 786 1299
= 0 1490
= 1490 0
add0 0
law 1493
+ 0 1294
+ 8 1299
= 1496 11
= 1299 0
+ 1 1038
+ 1 1047
= 1500 5
refl 1499
law 1502
subst 1501 1038 1 1264 1503
= 1299 1268
refl 1294
law 1506
subst 1505 796 1 1472 1507
subst 1498 1499 1044 1504 1508
subst 1498 1044 1 1258 1509
refl 1495
law 1511
subst 1497 1294 1 1510 1512
+ 0 1299
= 1490 1514
spec 56 0 332
refl 1295
law 1517
subst 1515 55 0 1516 1518
subst 1492 1495 2 1513 1519
subst 1492 2 0 1494 1520
subst 1491 1295 0 1521 1518
mp 1422 1489 1522
subst 1010 1296 799 1421 1523
mp 1006 1292 1524
subst 792 800 790 1005 1525
refl 776
law 1527
subst 791 776 790 1526 1528
+ 51 1294
+ 790 1530
+ 789 1294
= 1532 789
+ 813 1299
= 1534 813
+ 51 1299
+ 818 1536
= 1537 818
imp 1535 1538
imp 901 1539
+ 825 54
+ 808 1541
+ 1542 1308
= 1543 8
+ 55 1542
+ 51 1308
+ 1545 1546
= 1547 833
imp 1544 1548
imp 901 1549
all 1550
+ 842 54
+ 825 1552
+ 1553 1318
= 1554 8
+ 55 1553
+ 51 1318
+ 1556 1557
= 1558 231
imp 1555 1559
imp 920 1560
all 1561
all 1562
+ 1329 54
+ 842 1564
+ 1565 101
= 1566 8
+ 55 1565
+ 1568 934
= 1569 231
imp 1567 1570
imp 920 1571
all 1572
all 1573
all 1574
spec 950 789 963
spec 1575 1294 1576
spec 1563 54 1577
spec 1551 789 1578
spec 1540 0 1579
mp 901 1580 969
+ 788 1038
= 1582 788
+ 812 1047
= 1584 812
+ 907 1352
= 1586 907
imp 1585 1587
imp 901 1588
+ 1541 1058
= 1590 8
+ 55 1541
+ 1592 1359
= 1593 833
imp 1591 1594
imp 901 1595
all 1596
+ 1552 1072
= 1598 8
+ 55 1552
+ 1600 1367
= 1601 231
imp 1599 1602
imp 920 1603
all 1604
all 1605
+ 1564 101
= 1607 8
+ 55 1564
+ 1609 934
= 1610 231
imp 1608 1611
imp 920 1612
all 1613
all 1614
all 1615
spec 950 788 963
spec 1616 1038 1617
spec 1606 54 1618
spec 1597 788 1619
spec 1589 8 1620
mp 901 1621 969
+ 974 1154
= 1623 974
imp 901 1624
imp 901 1625
= 1623 833
imp 978 1627
imp 901 1628
all 1629
= 1623 231
imp 978 1631
imp 920 1632
all 1633
all 1634
+ 974 934
= 1636 231
imp 989 1637
imp 920 1638
all 1639
all 1640
all 1641
spec 950 54 963
spec 1642 1 1643
spec 1635 54 1644
spec 1630 54 1645
spec 1626 20 1646
mp 901 1647 969
mp 901 1648 969
mp 1583 1622 1649
mp 1533 1581 1650
= 1 1530
= 777 790
+ 786 813
= 724 1654
= 1 0
+ 1654 0
= 784 1657
imp 1656 1658
imp 1655 1659
= 743 8
+ 743 1
= 1662 11
imp 1656 1663
imp 1661 1664
all 1665
= 763 8
+ 763 20
= 1668 11
imp 201 1669
imp 1667 1670
all 1671
all 1672
spec 208 777 332
spec 1673 1 1674
spec 1666 790 1675
spec 1660 1530 1676
= 724 0
+ 54 730
+ 54 723
= 1680 0
+ 786 797
+ 55 1682
+ 1037 1683
+ 1036 1682
= 1685 789
+ 787 809
+ 1046 1687
= 1688 813
+ 55 1687
+ 1051 1690
= 1691 818
imp 1689 1692
imp 804 1693
+ 808 826
+ 1057 1695
= 1696 8
+ 55 1695
+ 1062 1698
= 1699 833
imp 1697 1700
imp 804 1701
all 1702
+ 825 843
+ 1071 1704
= 1705 8
+ 55 1704
+ 1076 1707
= 1708 231
imp 1706 1709
imp 838 1710
all 1711
all 1712
+ 1087 861
= 1714 231
imp 1086 1715
imp 838 1716
all 1717
all 1718
all 1719
spec 877 1036 890
spec 1720 1682 1721
spec 1713 54 1722
spec 1703 789 1723
spec 1694 0 1724
mp 804 1725 896
+ 55 809
+ 1115 1727
= 1728 907
imp 903 1729
imp 804 1730
+ 55 826
+ 1123 1732
= 1733 833
imp 912 1734
imp 804 1735
all 1736
+ 55 843
+ 1132 1738
= 1739 231
imp 922 1740
imp 838 1741
all 1742
all 1743
spec 1147 797 1148
spec 1744 54 1745
spec 1737 788 1746
spec 1731 8 1747
mp 804 1748 896
mp 899 1749 1003
mp 1686 1726 1750
= 730 1683
= 723 0
= 1680 1188
imp 1753 1754
imp 1187 1755
= 742 0
+ 54 742
= 1758 11
imp 1757 1759
imp 1192 1760
all 1761
spec 1202 730 1203
spec 1762 1037 1763
spec 1756 1683 1764
mp 1185 1765 1239
+ 51 1682
+ 1295 1767
+ 1294 1682
= 1769 1682
+ 1299 1687
= 1771 1687
+ 51 1687
+ 1303 1773
= 1774 1690
imp 1772 1775
imp 901 1776
+ 1308 1695
= 1778 8
+ 51 1695
+ 1312 1780
= 1781 833
imp 1779 1782
imp 901 1783
all 1784
+ 1318 1704
= 1786 8
+ 51 1704
+ 1322 1788
= 1789 231
imp 1787 1790
imp 920 1791
all 1792
all 1793
+ 855 1
+ 839 1795
+ 1796 101
= 1797 8
+ 55 1796
+ 1799 934
= 1800 231
imp 1798 1801
imp 920 1802
all 1803
all 1804
all 1805
spec 950 1294 963
spec 1806 1682 1807
spec 1794 54 1808
spec 1785 1682 1809
spec 1777 0 1810
mp 901 1811 969
+ 1038 797
= 1813 797
+ 1047 809
= 1815 809
+ 1352 1727
= 1817 1727
imp 1816 1818
imp 804 1819
+ 1058 826
= 1821 8
+ 1359 1732
= 1823 833
imp 1822 1824
imp 804 1825
all 1826
+ 1072 843
= 1828 8
+ 1367 1738
= 1830 231
imp 1829 1831
imp 838 1832
all 1833
all 1834
+ 1795 101
= 1836 8
+ 51 1795
+ 1838 861
= 1839 231
imp 1837 1840
imp 838 1841
all 1842
all 1843
all 1844
spec 877 1038 890
spec 1845 797 1846
spec 1835 54 1847
spec 1827 797 1848
spec 1820 8 1849
mp 804 1850 896
+ 1154 972
= 1852 972
imp 1045 1853
imp 804 1854
= 1852 833
imp 1394 1856
imp 804 1857
all 1858
= 1852 231
imp 1394 1860
imp 838 1861
all 1862
all 1863
+ 1154 861
= 1865 231
imp 1405 1866
imp 838 1867
all 1868
all 1869
all 1870
spec 877 1 890
spec 1871 1 1872
spec 1864 54 1873
spec 1859 1 1874
spec 1855 20 1875
mp 804 1876 896
mp 1045 1877 1109
mp 1814 1851 1878
mp 1770 1812 1879
= 21 1767
= 8 1490
= 202 0
+ 1490 0
= 723 1884
imp 1883 1885
imp 1882 1886
= 224 0
= 742 11
imp 1888 1889
imp 40 1890
all 1891
spec 208 0 332
spec 207 21 1893
spec 1892 1295 1894
spec 1887 1767 1895
mp 1422 1896 1522
+ 1293 1040
+ 798 1039
= 1899 1682
+ 810 1048
= 1901 1687
+ 1302 1052
= 1903 1773
imp 1902 1904
imp 1045 1905
+ 827 1059
= 1907 8
+ 1311 1063
= 1909 1065
imp 1908 1910
imp 1045 1911
all 1912
+ 844 1073
= 1914 8
+ 1321 1077
= 1916 231
imp 1915 1917
imp 1070 1918
all 1919
all 1920
+ 1334 934
= 1922 231
imp 1333 1923
imp 1070 1924
all 1925
all 1926
all 1927
spec 1102 798 1103
spec 1928 1039 1929
spec 1921 1 1930
spec 1913 1682 1931
spec 1906 0 1932
mp 1045 1933 1109
+ 905 1116
= 1935 1727
imp 1351 1936
imp 804 1937
+ 914 1124
= 1939 833
imp 1358 1940
imp 804 1941
all 1942
+ 924 1133
= 1944 231
imp 1366 1945
imp 838 1946
all 1947
all 1948
+ 1376 861
= 1950 231
imp 1375 1951
imp 838 1952
all 1953
all 1954
all 1955
spec 877 797 890
spec 1956 1038 1957
spec 1949 54 1958
spec 1943 797 1959
spec 1938 8 1960
mp 804 1961 896
mp 1349 1962 1419
mp 1900 1934 1963
= 202 1426
imp 201 1965
imp 1425 1966
= 224 11
imp 1193 1968
imp 1430 1969
all 1970
spec 1441 8 1442
spec 1971 1293 1972
spec 1967 1040 1973
mp 1423 1974 1488
mp 1184 1975 1287
subst 1883 1898 1767 1964 1976
mp 1881 1897 1977
subst 1753 1768 1683 1880 1978
mp 1752 1766 1979
subst 1681 1684 790 1751 1980
spec 211 730 332
subst 1678 1679 790 1981 1982
mp 1653 1677 1983
= 1 1294
= 1 1209
imp 1656 1986
spec 217 1 1212
spec 1987 1294 1988
= 1 1038
= 1 214
imp 1656 1991
spec 1221 1 1222
spec 1992 1038 1993
= 1 1
= 1 1218
imp 1656 1996
spec 1231 1 1232
spec 1997 1 1998
refl 1
law 2000
mp 1995 1999 2001
mp 1990 1994 2002
mp 1985 1989 2003
mp 1652 1984 2004
subst 785 1531 790 1651 2005
subst 785 790 776 1529 2006
mp 782 783 2007
intro 2008
mp 741 780 2009
= 750 21
imp 2011 83
all 2012
imp 2013 83
imp 714 2014
imp 324 2015
+ 612 0
= 2017 101
imp 2018 83
all 2019
imp 2020 83
+ 1022 0
= 2022 124
imp 2023 83
all 2024
imp 2025 83
imp 97 2026
imp 2021 2027
all 2028
= 584 101
imp 2030 83
all 2031
imp 2032 83
+ 583 20
+ 2034 0
= 2035 124
imp 2036 83
all 2037
imp 2038 83
imp 97 2039
imp 2033 2040
all 2041
all 2042
spec 133 9 332
spec 2043 0 2044
spec 2029 28 2045
spec 2016 21 2046
mp 171 2047 332
mp 709 2048 332
mp 737 2010 2049
mp 729 731 2050
intro 2051
mp 710 722 2052
intro 2053
gen 2054
gen 2055
gen 2056
mp 257 704 2057
intro 2058
s 21
+ 2060 0
= 2061 20
imp 2062 83
all 2063
imp 2064 83
imp 2065 83
= 249 8
imp 2067 83
all 2068
imp 2069 83
imp 2070 83
= 11 202
imp 2072 83
all 2073
imp 2074 83
imp 2071 2075
spec 198 11 332
spec 2076 8 2077
= 136 20
imp 2079 83
all 2080
imp 2081 83
spec 148 8 332
= 136 2060
imp 2084 83
all 2085
imp 2086 83
= 320 248
imp 2088 83
all 2089
imp 2090 83
imp 2070 328
imp 2091 2092
= 2017 20
imp 2094 83
all 2095
imp 2096 83
= 2017 8
imp 2098 83
all 2099
imp 2100 83
imp 97 2101
imp 2097 2102
all 2103
spec 114 9 332
spec 2104 12 2105
spec 2093 8 2106
spec 2085 0 332
+ 135 8
= 2109 0
+ 786 54
+ 55 2111
= 0 2060
= 2060 0
+ 54 11
+ 54 21
= 2116 0
+ 796 54
+ 51 2118
+ 786 1
+ 55 2120
+ 2119 2121
+ 2118 2120
= 2123 2111
+ 51 793
+ 55 797
+ 2125 2126
+ 55 788
= 2127 2128
imp 899 2129
imp 804 2130
= 902 8
= 1728 833
imp 2132 2133
imp 804 2134
all 2135
= 1733 231
imp 912 2137
imp 838 2138
all 2139
all 2140
+ 840 101
= 2142 8
+ 1132 861
= 2144 231
imp 2143 2145
imp 838 2146
all 2147
all 2148
all 2149
spec 877 2118 890
spec 2150 2120 2151
spec 2141 54 2152
spec 2136 2111 2153
spec 2131 0 2154
mp 804 2155 896
spec 977 8 1000
mp 804 2157 896
mp 901 2158 969
mp 2124 2156 2159
= 11 2121
= 54 2119
= 21 0
+ 1036 0
= 2116 2164
imp 2163 2165
imp 1207 2166
+ 54 202
= 2168 11
imp 1883 2169
imp 1192 2170
all 2171
spec 1202 11 1203
spec 2172 2119 2173
spec 2167 2121 2174
= 54 2118
spec 1211 2118 1213
spec 1217 54 1223
mp 1225 2178 1236
mp 2176 2177 2179
mp 2162 2175 2180
+ 51 2120
+ 796 1
+ 55 2183
+ 2182 2184
+ 2120 2183
= 2186 2120
+ 51 797
+ 55 1038
+ 2188 2189
= 2190 2126
imp 1349 2191
imp 804 2192
= 1350 8
= 1935 833
imp 2194 2195
imp 804 2196
all 2197
= 1939 231
imp 1358 2199
imp 838 2200
all 2201
all 2202
+ 843 101
= 2204 8
+ 924 861
= 2206 231
imp 2205 2207
imp 838 2208
all 2209
all 2210
all 2211
spec 877 2120 890
spec 2212 2183 2213
spec 2203 54 2214
spec 2198 2120 2215
spec 2193 0 2216
mp 804 2217 896
spec 1393 8 1416
mp 901 2219 969
mp 1045 2220 1109
mp 2187 2218 2221
= 0 2184
= 8 2182
= 20 798
+ 798 0
= 21 2226
imp 93 2227
imp 2225 2228
all 1434
spec 208 8 332
spec 2230 0 2231
spec 206 2182 2232
spec 2229 2184 2233
= 0 798
= 798 0
+ 1 2120
= 1454 5
= 797 0
= 797 2
refl 2120
law 2241
subst 2240 786 8 1270 2242
subst 2239 1250 8 1252 2243
refl 2237
law 2245
subst 2238 2120 8 2244 2246
+ 0 797
= 798 2248
refl 2182
law 2250
subst 2249 51 1 1281 2251
subst 2236 2237 1244 2247 2252
subst 2236 1244 8 1245 2253
subst 2235 2182 8 2254 2251
mp 2224 2234 2255
= 0 1039
= 1039 0
+ 0 2183
= 1253 11
= 1038 0
= 1038 2
refl 2183
law 2263
subst 2262 796 1 1472 2264
subst 2261 1044 1 1258 2265
refl 2259
law 2267
subst 2260 2183 1 2266 2268
+ 0 1038
= 1039 2270
refl 2184
law 2272
subst 2271 55 0 1516 2273
subst 2258 2259 2 2269 2274
subst 2258 2 0 1494 2275
subst 2257 2184 0 2276 2273
mp 2223 2256 2277
subst 2163 2185 2121 2222 2278
mp 2161 2181 2279
subst 2117 2122 2112 2160 2280
spec 211 11 332
subst 2114 2115 2112 2281 2282
refl 12
law 2284
subst 2113 12 2112 2283 2285
+ 51 2111
+ 2287 2184
+ 2111 2183
= 2289 2111
+ 51 788
+ 2291 2189
= 2292 2128
imp 1583 2293
imp 804 2294
= 1584 8
+ 51 812
+ 2297 1116
= 2298 833
imp 2296 2299
imp 804 2300
all 2301
+ 51 1541
+ 2303 1124
= 2304 231
imp 1591 2305
imp 838 2306
all 2307
all 2308
+ 1552 101
= 2310 8
+ 51 1552
+ 2312 861
= 2313 231
imp 2311 2314
imp 838 2315
all 2316
all 2317
all 2318
spec 877 2111 890
spec 2319 2183 2320
spec 2309 54 2321
spec 2302 2111 2322
spec 2295 0 2323
mp 804 2324 896
spec 1626 8 1646
mp 901 2326 969
mp 901 2327 969
mp 2290 2325 2328
= 9 2287
+ 796 788
= 135 2331
+ 2331 0
= 2109 2333
imp 93 2334
imp 2332 2335
+ 319 20
= 2337 11
imp 201 2338
imp 1015 2339
all 2340
spec 1027 0 1028
spec 2341 2287 2342
spec 2336 2184 2343
+ 2119 2182
+ 2125 2188
= 2346 2291
imp 899 2347
imp 1045 2348
+ 1115 905
= 2350 1065
imp 2132 2351
imp 1045 2352
all 2353
+ 1123 914
= 2355 231
imp 912 2356
imp 1070 2357
all 2358
all 2359
+ 1132 934
= 2361 231
imp 2143 2362
imp 1070 2363
all 2364
all 2365
all 2366
spec 1102 2118 1103
spec 2367 2120 2368
spec 2360 1 2369
spec 2354 2111 2370
spec 2349 0 2371
mp 1045 2372 1109
mp 2124 2373 2159
= 1034 2164
imp 201 2375
imp 1207 2376
spec 1197 2119 1204
spec 2377 2182 2378
mp 2162 2379 2180
mp 2224 2380 2255
subst 1035 2345 2287 2374 2381
subst 1032 1033 2287 2382 1290
mp 2330 2344 2383
mp 2223 2384 2277
subst 2110 2288 2112 2329 2385
subst 2110 2112 12 2286 2386
mp 13 2108 2387
intro 2388
mp 2087 2107 2389
mp 2065 2390 332
mp 2082 2083 2391
intro 2392
mp 2066 2078 2393
gen 2394
gen 2395
mp 247 2059 2396
intro 2397
* 414 8
+ 2399 221
* 220 8
+ 2401 116
+ 2400 2402
= 2403 0
* 222 0
+ 2405 224
+ 414 220
* 2407 8
+ 2408 761
= 2409 0
+ 70 224
* 101 8
+ 2412 761
+ 2412 0
= 2413 2414
refl 2411
law 2416
subst 2415 224 8 332 2417
+ 64 761
= 2409 2419
refl 2406
law 2421
subst 2420 222 20 332 2422
subst 2410 2411 231 2418 2423
* 0 221
* 0 220
+ 101 116
+ 2426 2427
+ 2425 2428
= 0 2409
+ 2425 2426
+ 2431 2427
* 8 220
* 8 414
+ 2433 2434
+ 2435 0
+ 2434 0
+ 2433 2437
= 2436 2438
* 20 414
+ 2440 8
+ 2441 0
+ 2440 11
= 2442 2443
all 2444
spec 26 2425 332
spec 2445 2426 2446
spec 2439 2427 2447
+ 2431 224
+ 2435 761
= 2450 2436
+ 0 221
= 297 2452
spec 18 116 332
spec 2453 101 2454
refl 2449
law 2456
subst 2451 224 2427 2455 2457
+ 0 761
= 2409 2459
= 2408 0
+ 221 220
* 2462 0
+ 220 414
* 2464 8
= 2465 0
+ 228 226
+ 2401 2399
= 2468 0
+ 2425 226
+ 2433 2399
+ 2433 0
= 2471 2472
* 414 0
* 0 414
= 2474 2475
spec 66 220 332
spec 2476 0 2477
refl 2470
law 2479
subst 2473 226 2426 2478 2480
+ 0 2399
= 2468 2482
= 226 2426
spec 66 221 332
spec 2484 0 2485
refl 2467
law 2487
subst 2483 228 2425 2486 2488
subst 2469 2470 2431 2481 2489
* 2464 0
+ 226 2474
= 2491 2492
* 458 0
+ 2474 59
= 2494 2495
all 2496
spec 80 221 332
spec 2497 220 2498
spec 2493 0 2499
subst 2466 2467 2431 2490 2500
= 2408 64
+ 0 414
= 415 2503
spec 18 220 332
spec 2504 221 2505
refl 2405
law 2507
subst 2502 222 2462 2506 2508
subst 2461 2463 2431 2501 2509
subst 2460 2405 2431 2510 2422
subst 2410 2449 2432 2458 2511
subst 2410 2432 2429 2448 2512
subst 2430 2406 2429 2513 2422
+ 2426 116
+ 2425 101
+ 2515 2516
+ 2434 221
+ 2433 116
+ 2518 2519
= 2520 0
+ 2425 2427
+ 2426 2522
+ 2434 2472
= 2524 2438
* 20 452
+ 2526 11
+ 2526 0
+ 8 2528
= 2527 2529
all 2530
spec 37 2426 332
spec 2531 2425 2532
spec 2525 2427 2533
+ 116 2516
+ 2426 2535
+ 221 2519
+ 2434 2537
= 2538 2437
= 2537 0
+ 2425 224
+ 2433 761
= 2542 2472
refl 2541
law 2544
subst 2543 224 2427 2455 2545
+ 221 2472
+ 2433 297
= 2547 2548
+ 220 11
+ 8 377
= 2550 2551
all 2552
spec 37 116 332
spec 2553 2425 2554
spec 2549 101 2555
subst 2540 2541 2522 2546 2556
refl 2536
law 2558
subst 2539 2535 2522 2557 2559
+ 2518 0
+ 2434 297
= 2561 2562
+ 2526 8
+ 2564 0
= 2565 2527
all 2566
spec 26 2426 332
spec 2567 116 2568
spec 2563 2516 2569
subst 2521 2536 2523 2560 2570
subst 2521 2523 2429 2534 2571
+ 2515 229
+ 2518 2402
= 2574 2561
+ 0 116
= 2402 2576
refl 229
law 2578
subst 2577 228 2425 2486 2579
refl 2573
law 2581
subst 2575 229 2516 2580 2582
+ 0 2402
= 2403 2584
= 2400 2452
refl 227
law 2587
subst 2586 226 2426 2478 2588
refl 230
law 2590
subst 2585 227 2515 2589 2591
subst 2404 2573 2517 2583 2592
subst 2404 2517 2429 2572 2593
subst 2404 2429 2406 2514 2594
subst 2404 2406 231 2424 2595
intro 2596
intro 2597
gen 2598
gen 2599
gen 2600
gen 2601
gen 2602
gen 2603
gen 2604
mp 241 2398 2605
intro 2606
+ 805 8
= 0 2608
= 2608 0
spec 6 0 332
= 2608 16
refl 214
law 2613
subst 2612 213 1 1260 2614
subst 2610 5 0 2611 2615
subst 2609 214 0 2616 2614
subst 201 0 214 2617 332
intro 2618
gen 2619
gen 2620
gen 2621
mp 219 2607 2622
intro 2623
= 9 0
+ 0 54
spec 18 0 332
spec 17 54 2627
+ 8 54
= 0 2629
= 2629 0
s 2
s 1250
= 2633 152
refl 2632
law 2635
subst 2634 2 0 1494 2636
addS 0 1
law 2638
subst 2631 2632 152 2637 2639
refl 2626
law 2641
subst 2630 2626 152 2640 2642
subst 2625 2626 210 2628 2643
gen 2644
mp 212 2624 2645
intro 2646
+ 8 20
+ 20 101
= 2649 28
refl 2648
law 2651
subst 2650 20 0 332 2652
+ 0 101
= 224 2654
refl 202
law 2656
subst 2655 101 8 332 2657
subst 1888 2648 11 2653 2658
intro 2659
intro 2660
gen 2661
gen 2662
gen 2663
gen 2664
mp 209 2647 2665
intro 2666
imp 163 83
spec 194 0 332
spec 193 8 2669
mp 2668 2670 332
mp 171 332 2671
intro 2672
dne 2673
intro 2674
gen 2675
gen 2676
mp 199 2667 2677
intro 2678
= 0 8
imp 2680 83
spec 174 0 332
spec 173 8 2682
imp 110 83
= 11 101
imp 2685 83
all 2686
imp 2687 83
imp 2684 2688
spec 165 8 332
spec 2689 0 2690
mp 159 2691 332
mp 163 2683 2692
imp 201 110
spec 99 8 332
spec 2694 0 2695
refl 0
law 2697
subst 2680 0 8 332 2698
mp 93 2696 2699
mp 97 332 2700
intro 2701
mp 2681 2693 2702
intro 2703
gen 2704
gen 2705
mp 195 2679 2706
intro 2707
mp 180 332 332
intro 2709
intro 2710
mp 183 332 2711
intro 2712
dne 2713
mp 179 2714 332
intro 2715
intro 2716
gen 2717
gen 2718
gen 2719
mp 188 2708 2720
intro 2721
spec 157 0 332
mp 151 2723 332
spec 2019 0 332
+ 612 8
= 2726 0
= 0 101
= 0 122
refl 124
law 2730
subst 2729 124 20 332 2731
refl 20
law 2733
subst 2728 20 124 2732 2734
= 2726 117
subst 514 8 152 332 516
+ 54 2654
+ 101 152
+ 116 9
= 0 2740
= 2740 0
+ 101 210
+ 116 1033
= 2744 0
+ 54 102
+ 116 8
+ 54 2747
= 2748 210
= 117 2576
spec 18 101 332
spec 2750 0 2751
refl 2746
law 2753
subst 2749 102 2654 2752 2754
+ 116 210
+ 54 117
= 2756 2757
+ 221 11
+ 8 297
= 2759 2760
all 2761
spec 37 101 332
spec 2762 54 2763
spec 2758 0 2764
subst 2745 2746 2738 2755 2765
= 2740 117
refl 2739
law 2768
subst 2767 152 210 2644 2769
subst 2742 2743 2738 2766 2770
subst 2741 2739 2738 2771 2769
+ 988 0
+ 54 116
+ 2774 8
= 2775 0
+ 2774 0
= 2777 2757
+ 1033 0
= 2779 2115
all 2780
spec 26 54 332
spec 2781 101 2782
spec 2778 0 2783
subst 2776 2746 2738 2755 2784
= 2726 16
= 612 0
+ 101 54
spec 2750 54 2751
+ 116 54
= 0 2790
= 2790 0
+ 101 1
s 2793
+ 116 1
s 2795
= 2796 152
add0 101
law 2798
refl 2794
law 2800
subst 2797 2793 101 2799 2801
addS 101 1
law 2803
subst 2792 2794 319 2802 2804
refl 2788
law 2806
subst 2791 2788 319 2805 2807
subst 2787 2788 988 2789 2808
refl 320
law 2810
subst 2786 319 988 2809 2811
subst 2727 2773 2738 2785 2812
subst 2727 2738 2739 2772 2813
subst 2736 152 8 2737 2814
subst 2727 124 20 2735 2815
mp 321 2725 2816
intro 2817
mp 2021 332 2818
intro 2819
gen 2820
mp 155 2724 2821
intro 2822
dne 2823
mp 324 332 2824
intro 2825
= 101 102
subst 2680 0 1 332 2698
= 0 2793
refl 1458
law 2830
subst 2829 1458 20 1460 2831
subst 2827 1 0 2828 2832
subst 1193 28 8 332 2833
mp 40 332 2834
intro 2835
dne 2836
mp 324 332 2837
intro 2838
mp 151 2826 2839
intro 2840
dne 2841
mp 324 332 2842
intro 2843
gen 2844
mp 96 332 2845
intro 2846
dne 2847
intro 2848
intro 2849
gen 2850
gen 2851
mp 175 2722 2852
intro 2853
= 11 135
imp 2855 83
all 2856
imp 2857 83
imp 196 2858
all 2859
imp 165 2860
all 2861
imp 86 83
= 11 1
imp 2864 83
all 2865
imp 2866 83
imp 2863 2867
all 2868
ind 165
mp 86 332 651
intro 2871
dne 2872
intro 2873
gen 2874
mp 2869 2870 2875
= 28 319
imp 2877 83
all 2878
imp 2879 83
= 11 612
imp 2881 83
all 2882
imp 2883 83
spec 142 0 332
spec 141 20 2885
imp 287 83
= 11 116
imp 2888 83
all 2889
imp 2890 83
imp 2887 2891
spec 2892 0 332
= 2017 9
imp 2894 83
all 2895
imp 2896 83
imp 287 2897
spec 142 20 332
spec 2898 0 2899
mp 110 2900 332
subst 2101 152 8 2737 2901
mp 324 332 2902
intro 2903
mp 2684 2893 2904
mp 2688 2886 2905
subst 2884 152 8 2737 2906
mp 2880 332 2907
intro 2908
gen 2909
mp 155 2724 2910
intro 2911
dne 2912
mp 2858 332 2913
intro 2914
= 11 319
imp 2916 83
all 2917
imp 2918 83
spec 86 9 332
subst 2919 1 0 2828 2920
mp 2858 332 2921
intro 2922
mp 151 2915 2923
intro 2924
dne 2925
intro 2926
gen 2927
intro 2928
gen 2929
mp 2862 2876 2930
mp 166 2854 2931
intro 2932
= 152 1
imp 2934 83
= 9 152
imp 2936 83
all 2937
imp 2938 83
imp 2935 2939
imp 157 2940
all 2941
imp 1995 83
= 1 152
imp 2944 83
all 2945
imp 2946 83
imp 2943 2947
ind 157
mp 1995 332 2001
intro 2950
dne 2951
intro 2952
mp 2948 2949 2953
= 152 152
spec 2937 0 332
refl 152
law 2957
mp 2955 2956 2958
intro 2959
intro 2960
intro 2961
gen 2962
mp 2942 2954 2963
mp 158 2933 2964
intro 2965
nz 0
law 2967
+ 8 152
= 2969 1250
+ 0 9
= 2971 2
= 9 1
imp 2972 2973
+ 0 135
= 2975 16
= 135 8
imp 2976 2977
all 2978
spec 49 152 332
spec 2979 1 2980
spec 2974 8 2981
+ 20 9
= 2983 0
= 0 1458
refl 1250
law 2986
subst 2985 1250 8 1252 2987
subst 2110 8 1250 2988 332
+ 54 16
= 0 2109
+ 1034 8
= 2992 0
= 2116 210
= 28 45
spec 18 8 332
spec 2995 0 2996
refl 2115
law 2998
subst 2994 11 16 2997 2999
+ 1034 0
+ 54 28
= 3001 3002
spec 2781 8 2782
spec 3003 0 3004
subst 2993 2115 2990 3000 3005
= 2109 16
spec 2995 54 2996
+ 20 54
= 0 3009
= 3009 0
s 1458
= 3012 152
refl 2633
law 3014
subst 3013 1250 8 1252 3015
addS 8 1
law 3017
subst 3011 2633 9 3016 3018
refl 2629
law 3020
subst 3010 2629 9 3019 3021
subst 1032 2629 1033 3008 3022
refl 10
law 3024
subst 3007 9 1033 3023 3025
subst 2110 2779 2990 3006 3026
subst 2991 10 2990 3027 3025
+ 8 210
+ 20 1033
= 3030 0
+ 20 210
= 3032 3002
+ 101 11
+ 8 102
= 3034 3035
all 3036
spec 37 8 332
spec 3037 54 3038
spec 3033 0 3039
subst 3031 2115 2990 3000 3040
= 2983 28
refl 2969
law 3043
subst 3042 152 210 2644 3044
subst 2984 3029 2990 3041 3045
subst 2984 2990 10 3028 3046
subst 2984 10 1250 2989 3047
mp 2970 2982 3048
mp 2934 2968 3049
mp 83 332 3050
intro 3051
gen 3052
mp 146 332 3053
intro 3054
dne 3055
intro 3056
gen 3057
mp 149 2966 3058
intro 3059
= 320 135
imp 3061 83
all 3062
imp 3063 83
spec 3062 0 332
+ 319 8
= 3066 152
= 0 124
refl 28
law 3069
subst 3068 28 8 332 3070
subst 514 8 28 3071 516
= 3066 0
+ 54 45
s 28
s 124
= 0 3076
= 3076 0
+ 45 54
+ 8 101
+ 3080 54
= 3081 0
+ 0 1034
= 3029 2115
spec 37 0 332
spec 36 54 3085
spec 3084 20 3086
+ 0 3009
+ 8 2788
= 3089 11
= 102 2654
spec 18 20 332
spec 3091 54 3092
refl 3088
law 3094
subst 3090 3009 1034 3093 3095
+ 3080 0
= 3097 3035
spec 26 0 332
spec 25 20 3099
spec 3098 54 3100
subst 3082 3088 3083 3096 3101
subst 3082 3083 3074 3087 3102
s 45
= 0 3081
+ 45 1
s 3106
+ 3080 1
s 3108
= 3109 152
add0 45
law 3111
refl 3107
law 3113
subst 3110 3106 45 3112 3114
addS 45 1
law 3116
subst 3082 3107 3104 3115 3117
refl 3079
law 3119
subst 3105 3079 3104 3118 3120
= 3076 152
spec 3091 0 3092
refl 3075
law 3124
subst 3122 28 45 3123 3125
subst 3078 3104 3079 3121 3126
subst 3078 3079 3074 3103 3127
subst 3077 3075 3074 3128 3125
+ 988 8
= 3130 0
+ 54 124
= 3132 210
refl 3002
law 3134
subst 3133 28 45 3123 3135
= 2773 2746
spec 2781 20 2782
spec 3137 0 3138
subst 3131 3002 3074 3136 3139
= 3066 16
= 319 0
= 0 2788
= 2788 0
= 2794 152
refl 3012
law 3146
subst 3145 1458 20 1460 3147
addS 20 1
law 3149
subst 3144 3012 135 3148 3150
refl 3009
law 3152
subst 3143 3009 135 3151 3153
subst 3142 3009 1034 3093 3154
refl 136
law 3156
subst 3141 135 1034 3155 3157
subst 3073 3001 3074 3140 3158
subst 3073 3074 3075 3129 3159
subst 3067 28 8 3072 3160
mp 137 3065 3161
intro 3162
mp 3064 332 3163
intro 3164
gen 3165
mp 96 332 3166
intro 3167
dne 3168
intro 3169
gen 3170
gen 3171
mp 143 3060 3172
intro 3173
+ 382 0
= 3175 122
imp 3176 83
all 3177
imp 3178 83
+ 526 0
= 3180 382
imp 3181 83
all 3182
imp 3183 83
+ 382 11
= 3185 122
spec 3182 11 332
+ 526 21
= 3188 2654
+ 221 8
= 0 221
= 0 531
refl 3190
law 3193
subst 3192 3190 116 332 3194
refl 116
law 3196
subst 3191 116 3190 3195 3197
+ 531 0
= 3188 3199
= 0 2747
refl 102
law 3202
subst 3201 102 20 332 3203
subst 2728 20 102 3204 2734
= 3188 0
+ 101 221
+ 8 3207
+ 0 3208
+ 3190 102
+ 531 2747
= 0 3211
= 3211 0
+ 8 221
+ 3214 2654
+ 20 220
+ 8 116
+ 3216 3217
= 3218 0
+ 0 3207
+ 8 3220
spec 3037 0 3038
spec 35 3207 3222
+ 221 2654
+ 8 3224
+ 220 3217
+ 20 3226
= 3227 28
= 3226 0
+ 0 382
+ 8 526
= 3231 11
+ 0 220
= 377 3233
spec 18 221 332
spec 3234 101 3235
refl 3230
law 3237
subst 3232 382 3207 3236 3238
+ 414 11
+ 8 415
= 3240 3241
all 3242
spec 37 221 332
spec 3243 0 3244
spec 2552 101 3245
subst 3229 3230 3220 3239 3246
refl 3225
law 3248
subst 3228 3224 3220 3247 3249
+ 3216 0
+ 20 377
= 3251 3252
= 705 3034
all 3254
spec 26 8 332
spec 3255 221 3256
spec 3253 2654 3257
subst 3219 3225 3221 3250 3258
subst 3219 3221 3209 3223 3259
+ 3214 102
+ 3216 2747
= 3262 3251
refl 3261
law 3264
subst 3263 102 2654 2752 3265
+ 0 2747
= 3211 3267
spec 3234 8 3235
refl 3210
law 3270
subst 3268 3190 3214 3269 3271
subst 3213 3261 3215 3266 3272
subst 3213 3215 3209 3260 3273
subst 3212 3210 3209 3274 3271
+ 3207 16
+ 116 220
+ 3277 2648
= 3278 0
+ 0 3214
+ 101 3280
+ 8 3216
+ 116 3282
= 3283 0
+ 101 3214
+ 0 3285
+ 116 3216
+ 8 3287
= 3288 11
+ 116 28
+ 20 117
= 3290 3291
spec 2762 8 2763
spec 3292 221 3293
refl 3286
law 3295
subst 3289 3285 3208 3294 3296
+ 116 11
+ 8 117
= 3298 3299
spec 2762 0 2763
spec 3300 3214 3301
subst 3284 3286 3209 3297 3302
+ 221 16
+ 101 3304
+ 220 2648
+ 116 3306
= 3307 117
= 3306 0
+ 0 3190
+ 8 531
= 3311 11
refl 3310
law 3313
subst 3312 3190 3214 3269 3314
spec 2552 8 3245
subst 3309 3310 3280 3315 3316
refl 3305
law 3318
subst 3308 3304 3280 3317 3319
+ 3277 0
+ 116 377
= 3321 3322
+ 3190 0
= 3324 2759
all 3325
spec 26 101 332
spec 3326 221 3327
spec 3323 16 3328
subst 3279 3305 3281 3320 3329
subst 3279 3281 3209 3303 3330
+ 3207 11
+ 3277 21
= 3333 3321
refl 3332
law 3335
subst 3334 11 16 2997 3336
= 3188 730
refl 3185
law 3339
subst 3338 382 3207 3236 3340
subst 3206 3332 3276 3337 3341
subst 3206 3276 3209 3331 3342
subst 3206 3209 3210 3275 3343
subst 3200 102 20 3205 3344
subst 3189 3190 116 3198 3345
mp 3186 3187 3346
intro 3347
mp 3184 332 3348
intro 3349
gen 3350
mp 105 332 3351
intro 3352
dne 3353
mp 3179 332 3354
intro 3355
gen 3356
mp 120 332 3357
intro 3358
dne 3359
intro 3360
intro 3361
gen 3362
gen 3363
gen 3364
gen 3365
mp 134 3174 3366
intro 3367
= 297 101
imp 3369 83
all 3370
imp 3371 83
= 3298 20
spec 3370 11 332
+ 221 21
= 3375 0
= 3375 16
= 0 116
= 0 1436
refl 2747
law 3380
subst 3379 2747 101 332 3381
refl 101
law 3383
subst 3378 101 2747 3382 3384
+ 0 3217
+ 2747 0
+ 1436 8
= 0 3388
= 3388 0
+ 3217 0
+ 20 221
+ 3392 8
= 3393 0
+ 8 2576
spec 35 116 3222
+ 20 3190
= 3397 28
spec 2453 0 2454
refl 3299
law 3400
subst 3398 117 2576 3399 3401
+ 3392 0
+ 20 297
= 3403 3404
spec 3255 116 3256
spec 3405 0 3406
subst 3394 3299 3395 3402 3407
subst 3394 3395 3386 3396 3408
= 3388 16
spec 2453 8 2454
refl 3387
law 3412
subst 3410 2747 3217 3411 3413
subst 3390 3391 3386 3409 3414
subst 3389 3387 3386 3415 3413
+ 116 16
+ 221 2648
= 3418 0
+ 8 1436
= 3420 11
refl 3267
law 3422
subst 3421 2747 3217 3411 3423
spec 2553 0 2554
spec 2761 8 3425
subst 3419 3267 3386 3424 3426
= 3375 297
refl 3298
law 3429
subst 3428 11 16 2997 3430
subst 3376 3417 3386 3427 3431
subst 3376 3386 3387 3416 3432
subst 3377 2747 101 3385 3433
subst 3376 102 20 3205 3434
mp 3373 3374 3435
intro 3436
mp 3372 332 3437
intro 3438
gen 3439
mp 105 332 3440
intro 3441
dne 3442
mp 312 332 3443
intro 3444
gen 3445
mp 105 332 3446
intro 3447
dne 3448
intro 3449
intro 3450
gen 3451
gen 3452
gen 3453
mp 115 3368 3454
intro 3455
= 1250 0
spec 95 1 332
= 1458 0
subst 3459 8 0 332 1252
mp 3457 3458 3460
intro 3461
intro 3462
gen 3463
gen 3464
mp 100 3456 3465
intro 3466
= 2626 152
spec 89 54 332
= 0 9
subst 3470 152 210 2644 2958
subst 2631 210 152 3471 2628
mp 3468 3469 3472
intro 3473
gen 3474
mp 92 3467 3475
intro 3476
spec 84 0 332
mp 6 3478 2611
intro 3479
gen 3480
mp 87 3477 3481
intro 3482
* 202 8
= 3484 0
* 0 21
* 8 202
= 3487 0
* 0 20
+ 3489 64
* 8 101
* 8 20
+ 3491 3492
= 3493 0
+ 70 64
+ 2412 3492
= 3496 2414
spec 66 0 332
spec 65 8 3498
refl 3495
law 3500
subst 3497 64 59 3499 3501
+ 0 3492
= 3493 3503
spec 65 20 3498
refl 3490
law 3506
subst 3504 3489 70 3505 3507
subst 3494 3495 77 3502 3508
* 8 102
+ 3491 59
= 3510 3511
spec 74 0 332
spec 73 20 3513
spec 3512 8 3514
subst 3488 3490 77 3509 3515
* 202 0
* 0 202
= 3517 3518
spec 66 21 332
spec 3519 0 3520
subst 3485 3486 77 3516 3521
gen 3522
gen 3523
gen 3524
mp 81 3483 3525
intro 3526
* 20 2969
* 20 152
+ 69 3529
= 3528 3530
imp 72 3531
all 3532
* 8 2
* 8 1
+ 59 3535
= 3534 3536
ind 72
* 20 1250
= 3539 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3543 3544
* 20 1
= 0 3546
mul0 8
law 3548
refl 3535
law 3550
subst 3547 3535 1 3549 3551
refl 3542
law 3553
subst 3545 1 3535 3552 3554
= 0 3543
add0 59
law 3557
subst 3556 3542 59 3558 3554
subst 3541 3542 3536 3555 3559
= 3539 70
refl 3534
law 3562
subst 3561 2 0 1494 3563
subst 3540 59 3536 3560 3564
mp 3537 3538 3565
* 101 2983
= 3567 0
* 20 12
* 101 2060
= 3570 0
+ 68 20
* 101 21
+ 3573 101
= 3574 0
+ 71 20
* 101 20
+ 3577 2412
+ 3578 101
= 3579 0
+ 70 20
+ 69 3581
+ 2412 101
+ 3577 3583
+ 3577 0
= 3584 3585
* 101 9
= 0 3587
mulS 20 0
law 3589
refl 3529
law 3591
subst 3588 3529 3581 3590 3592
refl 3582
law 3594
subst 3586 3581 3529 3593 3595
+ 3578 0
+ 3577 2414
= 3597 3598
* 116 101
+ 3600 8
+ 3601 0
+ 3600 11
= 3602 3603
all 3604
spec 26 69 332
spec 3605 70 3606
spec 3599 20 3607
subst 3580 3582 3530 3596 3608
= 3574 2654
refl 3572
law 3611
subst 3610 68 71 332 3612
subst 3575 3576 3530 3609 3613
mulS 20 11
law 3615
subst 3571 3572 3530 3614 3616
* 101 0
= 3567 3618
addS 8 0
law 3620
refl 3528
law 3622
subst 3619 2969 12 3621 3623
subst 3568 3569 3530 3617 3624
intro 3625
gen 3626
mp 3533 3566 3627
gen 3628
gen 3629
mp 75 3527 3630
intro 3631
* 8 152
* 152 8
= 3633 3634
imp 65 3635
all 3636
* 0 1
= 3638 51
ind 65
= 3535 0
= 0 796
refl 51
law 3643
subst 3642 51 1 1281 3644
mul0 0
law 3646
subst 3641 1 51 3645 3647
mp 3639 3640 3648
* 20 9
= 3650 0
+ 59 8
+ 69 20
= 3653 0
+ 64 8
* 9 20
= 0 3656
spec 62 0 332
spec 61 8 3658
refl 3634
law 3660
subst 3657 3634 3655 3659 3661
= 3653 45
refl 3652
law 3664
subst 3663 59 64 332 3665
subst 3654 3655 3634 3662 3666
mulS 8 0
law 3668
subst 3651 3652 3634 3667 3669
intro 3670
gen 3671
mp 3637 3649 3672
gen 3673
mp 67 3632 3674
intro 3675
* 9 152
+ 3633 152
= 3677 3678
imp 61 3679
all 3680
* 152 1
+ 3638 1
= 3682 3683
ind 61
* 9 1
= 3686 0
+ 3535 1
= 0 3688
add0 3638
law 3690
refl 3683
law 3692
subst 3689 3683 3638 3691 3693
= 0 3535
refl 3638
law 3696
subst 3695 3638 1 3647 3697
subst 1656 3638 3683 3694 3698
mul0 152
law 3700
subst 3687 1 3683 3699 3701
mp 3684 3685 3702
* 135 9
= 3704 0
+ 58 9
* 135 8
+ 3707 135
= 3708 0
+ 60 9
+ 69 8
+ 3711 135
= 3712 0
+ 60 8
s 3714
+ 3711 20
s 3716
= 3717 0
+ 3652 0
s 3719
+ 3653 8
s 3721
= 3722 0
+ 3652 152
+ 3653 9
= 3725 2971
= 0 3650
refl 3633
law 3728
subst 3727 3633 3652 3669 3729
refl 3724
law 3731
subst 3726 3652 3633 3730 3732
= 0 3725
addS 3652 0
law 3735
subst 3734 3724 3720 3736 3732
subst 3723 3724 3678 3733 3737
= 3717 152
+ 3711 0
+ 3544 8
= 3740 3741
+ 3577 8
+ 3743 0
+ 3585 8
= 3744 3745
all 3746
spec 32 59 332
spec 3747 0 3748
spec 3742 8 3749
refl 3715
law 3751
subst 3739 3714 3719 3750 3752
subst 3718 3720 3678 3738 3753
addS 60 8
law 3755
subst 3713 3715 3678 3754 3756
= 3708 2975
refl 3706
law 3759
subst 3758 58 60 332 3760
subst 3709 3710 3678 3757 3761
mulS 9 0
law 3763
subst 3705 3706 3678 3762 3764
intro 3765
gen 3766
mp 3681 3703 3767
gen 3768
mp 63 3676 3769
intro 3770
* 54 152
= 3772 152
imp 56 3773
all 3774
* 54 1
= 3776 1
ind 56
mul0 54
law 3779
mp 3777 3778 3780
* 54 9
= 3782 0
= 2111 0
s 972
s 2120
= 3786 0
s 55
s 786
= 3789 152
refl 3788
law 3791
subst 3790 55 0 332 3792
= 3786 152
add0 55
law 3795
refl 3785
law 3797
subst 3794 972 55 3796 3798
subst 3787 3788 152 3793 3799
addS 55 1
law 3801
subst 3784 3785 152 3800 3802
mulS 54 0
law 3804
subst 3783 974 152 3803 3805
intro 3806
gen 3807
mp 3775 3781 3808
mp 57 3771 3809
intro 3810
* 1 152
= 3812 1
imp 52 3813
all 3814
* 1 1
= 3816 1
ind 52
mul0 1
law 3819
mp 3817 3818 3820
* 1 9
= 3822 0
= 2183 0
add0 51
law 3825
subst 3824 51 1 332 3826
mulS 1 0
law 3828
subst 3823 1154 1 3827 3829
intro 3830
gen 3831
mp 3815 3821 3832
mp 53 3811 3833
intro 3834
= 102 28
= 101 20
imp 3836 3837
= 117 11
imp 3839 1430
all 3840
spec 43 20 332
spec 3841 8 3842
spec 3838 0 3843
= 3080 0
spec 17 8 2627
subst 3845 16 11 3846 332
subst 1010 45 11 3847 3123
mp 39 3844 3848
intro 3849
gen 3850
gen 3851
gen 3852
mp 50 3835 3853
intro 3854
+ 20 152
= 3856 2969
imp 3857 40
imp 41 3858
all 3859
= 1250 2
imp 3861 93
ind 41
subst 3459 2 0 1494 332
subst 201 1250 0 3864 2988
intro 3865
mp 3862 3863 3866
= 3075 12
inj 28 11
law 3869
+ 101 9
= 3871 0
subst 3872 2969 12 3621 332
= 0 3871
addS 20 0
law 3875
refl 3856
law 3877
subst 3874 3856 3075 3876 3878
subst 3078 3856 12 3873 3879
mp 3868 3870 3880
mp 39 332 3881
intro 3882
intro 3883
gen 3884
mp 3860 3867 3885
gen 3886
gen 3887
mp 44 3855 3888
intro 3889
+ 101 21
= 3891 0
+ 202 8
= 3893 0
+ 2648 0
+ 2649 0
+ 20 102
= 3896 3897
spec 3255 20 3256
spec 3898 0 3899
= 3893 16
spec 3091 8 3092
refl 22
law 3903
subst 3901 21 2648 3902 3904
subst 3894 3895 34 3900 3905
= 0 3893
+ 202 0
+ 101 28
= 3908 3909
= 3387 3298
all 3911
spec 26 20 332
spec 3912 8 3913
spec 3910 0 3914
subst 3907 22 23 3915 3904
subst 3892 22 34 3906 3916
gen 3917
gen 3918
gen 3919
mp 38 3890 3920
intro 3921
+ 20 16
+ 124 20
= 0 3924
spec 3912 0 3913
spec 3254 8 3926
refl 29
law 3928
subst 3925 29 3923 3927 3929
= 3891 102
refl 23
law 3932
subst 3931 11 16 2997 3933
subst 3892 3923 29 3930 3934
subst 3894 23 29 3935 3915
gen 3936
gen 3937
gen 3938
mp 33 3922 3939
intro 3940
+ 21 152
+ 20 2969
= 3942 3943
imp 24 3944
all 3945
+ 11 1
+ 8 2
= 3947 3948
ind 24
+ 21 1
= 3951 0
= 21 28
= 0 1250
refl 2
law 3955
subst 3954 2 0 1494 3956
refl 11
law 3958
subst 3953 0 2 3957 3959
add0 11
law 3961
subst 3952 11 3948 3960 3962
mp 3949 3950 3963
+ 202 9
= 3965 0
s 22
s 3893
= 3968 0
s 23
s 3891
= 3971 0
+ 20 12
+ 101 2060
= 3974 102
= 0 2983
subst 3976 2969 12 3621 3044
refl 3973
law 3978
subst 3975 12 2969 3977 3979
= 0 3974
addS 20 11
law 3982
subst 3981 3973 3970 3983 3979
subst 3972 3973 3943 3980 3984
= 3968 152
refl 3967
law 3987
subst 3986 22 23 332 3988
subst 3969 3970 3943 3985 3989
addS 21 0
law 3991
subst 3966 3967 3943 3990 3992
intro 3993
gen 3994
mp 3946 3964 3995
gen 3996
gen 3997
mp 27 3941 3998
intro 3999
+ 152 8
= 2969 4001
imp 17 4002
all 4003
= 2 5
ind 17
= 0 1244
refl 5
law 4008
subst 4007 5 0 2611 4009
subst 3457 0 5 4010 1494
mp 4005 4006 4011
s 16
+ 9 20
= 0 4014
spec 14 0 332
spec 13 8 4016
refl 4001
law 4018
subst 4015 4001 4013 4017 4019
= 2060 152
subst 4021 11 16 332 2285
subst 2114 4013 4001 4020 4022
subst 2984 12 4001 4023 3621
intro 4024
gen 4025
mp 4004 4012 4026
gen 4027
mp 19 4000 4028
intro 4029
+ 9 152
s 2969
= 4031 4032
imp 13 4033
all 4034
+ 152 1
= 4036 2632
ind 13
+ 9 1
= 4039 0
subst 2936 0 2 3957 2958
add0 152
law 4042
subst 4040 152 2632 4041 4043
mp 4037 4038 4044
+ 135 9
= 4046 0
s 10
s 2109
= 4049 0
s 12
s 2060
= 4052 152
refl 4051
law 4054
subst 4053 12 2969 3977 4055
= 4049 152
refl 4048
law 4058
subst 4057 10 12 332 4059
subst 4050 4051 4032 4056 4060
addS 9 0
law 4062
subst 4047 4048 4032 4061 4063
intro 4064
gen 4065
mp 4035 4045 4066
gen 4067
mp 15 4030 4068
intro 4069
+ 1 152
= 4071 152
imp 6 4072
all 4073
ind 6
mp 1045 4075 1258
+ 1 9
= 4077 0
s 5
s 1244
= 4080 152
refl 4079
law 4082
subst 4081 5 0 332 4083
addS 1 0
law 4085
subst 4078 4079 152 4084 4086
intro 4087
gen 4088
mp 4074 4076 4089
mp 7 4070 4090
intro 4091
gen 1494
mp 4 4092 4093"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((n4 = (n0 + n5)) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n3) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (n2 = 0))) → ((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (n4 = (n0 + n5)))) → ((∃ n5 : Nat, ((n1 + n5) = n3)) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)))))))))) :=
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
