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
s 9
+ 25 1
= 26 0
imp 27 5
all 28
imp 29 5
imp 30 5
= 14 9
imp 32 5
all 33
imp 34 5
imp 35 5
= 26 3
imp 37 5
all 38
imp 39 5
= 9 2
imp 41 5
imp 40 42
imp 43 5
imp 44 5
all 45
imp 46 5
imp 36 47
imp 31 48
imp 24 49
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
+ 217 0
= 285 116
imp 286 83
all 287
imp 288 83
= 122 101
imp 289 290
= 117 217
imp 292 83
all 293
imp 294 83
= 20 1
imp 295 296
imp 297 83
imp 291 298
imp 299 83
= 285 8
imp 301 83
all 302
imp 303 83
= 10 116
imp 305 83
all 306
imp 307 83
= 8 285
imp 309 83
imp 308 310
imp 311 83
imp 312 83
all 313
imp 314 83
imp 308 315
imp 304 316
imp 300 317
+ 216 0
= 319 217
imp 320 83
all 321
imp 322 83
+ 217 8
= 324 116
imp 323 325
= 285 216
imp 327 83
all 328
imp 329 83
imp 330 254
imp 331 83
imp 326 332
imp 333 83
= 319 8
imp 335 83
all 336
imp 337 83
= 10 217
imp 339 83
all 340
imp 341 83
= 8 319
imp 343 83
imp 266 344
imp 345 83
imp 346 83
all 347
imp 348 83
imp 342 349
imp 338 350
imp 334 351
all 352
v n7
+ 354 0
= 355 101
imp 356 83
all 357
imp 358 83
+ 216 8
= 360 20
imp 359 361
= 102 354
imp 363 83
all 364
imp 365 83
imp 366 254
imp 367 83
imp 362 368
imp 369 83
= 355 8
imp 371 83
all 372
imp 373 83
= 8 355
imp 375 83
imp 266 376
imp 377 83
imp 378 83
all 379
imp 380 83
imp 266 381
imp 374 382
imp 370 383
all 384
all 385
hyp
spec 279 101 387
spec 386 20 388
spec 353 8 389
spec 318 0 390
mp 258 391 387
imp 308 83
spec 283 0 387
spec 282 101 394
mp 393 395 387
mp 262 392 396
imp 110 83
imp 262 83
imp 399 308
spec 194 20 387
spec 400 0 401
mp 398 402 387
mp 266 397 403
intro 404
intro 405
intro 406
gen 407
gen 408
gen 409
gen 410
intro 411
imp 163 83
spec 194 0 387
spec 193 8 414
mp 413 415 387
mp 171 387 416
intro 417
dne 418
intro 419
gen 420
gen 421
mp 284 412 422
intro 423
= 20 285
imp 425 83
imp 308 426
imp 427 83
imp 428 83
all 429
imp 430 83
spec 429 0 387
s 324
+ 433 0
+ 217 101
= 434 435
imp 436 83
all 437
imp 438 83
+ 216 20
s 440
+ 441 0
= 442 360
imp 443 83
all 444
imp 445 83
imp 446 171
+ 354 20
s 448
+ 449 0
+ 354 8
= 450 451
imp 452 83
all 453
imp 454 83
imp 455 171
all 456
spec 246 116 387
spec 457 0 458
spec 447 20 459
= 442 8
imp 461 83
all 462
imp 463 83
= 0 435
refl 122
law 466
subst 465 122 101 387 467
= 0 324
refl 117
law 470
subst 469 117 8 387 471
subst 342 8 117 472 387
subst 464 101 122 468 473
mp 439 460 474
mp 266 387 475
mp 267 476 472
intro 477
mp 270 432 478
intro 479
mp 431 387 480
intro 481
gen 482
mp 261 387 483
intro 484
dne 485
intro 486
imp 289 118
imp 295 150
imp 489 83
imp 488 490
imp 491 83
imp 492 488
= 28 217
imp 494 83
all 495
imp 496 83
= 11 116
imp 497 498
= 285 20
imp 500 83
all 501
imp 502 83
imp 503 150
imp 504 83
imp 499 505
imp 506 83
imp 507 499
all 508
spec 187 20 387
spec 509 101 510
spec 493 8 511
mp 258 512 387
s 116
+ 514 0
= 515 101
imp 516 83
all 517
imp 518 83
= 117 514
imp 520 83
all 521
imp 522 83
s 217
= 285 524
imp 525 83
all 526
imp 527 83
+ 524 0
= 529 8
imp 530 83
all 531
imp 532 83
imp 533 304
imp 528 534
= 319 20
imp 536 83
all 537
imp 538 83
imp 97 338
imp 539 540
all 541
s 101
spec 114 101 387
spec 542 543 544
spec 535 20 545
spec 91 101 387
mp 523 546 547
= 515 9
imp 549 83
all 550
imp 551 83
= 529 135
imp 553 83
all 554
imp 555 83
imp 171 533
imp 556 557
s 216
+ 559 0
= 560 20
imp 561 83
all 562
imp 563 83
= 560 8
imp 565 83
all 566
imp 567 83
imp 97 568
imp 564 569
all 570
spec 114 543 387
spec 571 152 572
spec 558 20 573
= 529 9
imp 575 83
all 576
imp 577 83
imp 304 578
spec 142 101 387
spec 579 0 580
mp 262 581 387
mp 552 574 582
mp 266 583 387
mp 519 548 584
mp 121 513 585
mp 248 487 586
intro 587
intro 588
intro 589
gen 590
gen 591
gen 592
gen 593
mp 280 424 594
intro 595
+ 124 20
s 597
+ 598 0
= 599 597
imp 600 83
all 601
imp 602 83
spec 148 29 387
+ 238 8
+ 605 0
= 606 597
imp 607 83
all 608
imp 609 83
= 599 605
imp 611 83
all 612
imp 613 83
+ 122 101
s 615
+ 616 0
s 220
+ 618 20
= 617 619
imp 620 83
all 621
imp 622 83
+ 619 0
= 624 8
imp 625 83
all 626
imp 627 83
= 617 8
imp 629 83
all 630
imp 631 83
imp 628 632
imp 623 633
+ 435 116
s 635
+ 636 0
= 637 20
imp 638 83
all 639
imp 640 83
= 637 8
imp 642 83
all 643
imp 644 83
imp 97 645
imp 641 646
all 647
s 21
+ 649 0
s 29
spec 114 651 387
spec 648 650 652
spec 634 29 653
+ 651 1
= 655 650
spec 612 1 387
+ 598 1
= 658 0
* 54 8
* 54 20
+ 661 54
+ 660 662
+ 55 663
= 0 605
= 605 0
+ 51 663
* 1 8
+ 209 1
+ 668 669
+ 55 670
+ 667 671
+ 663 670
= 673 663
+ 1 54
= 675 54
* 54 101
+ 677 54
+ 661 678
* 1 101
+ 680 1
+ 209 681
+ 679 682
= 683 679
+ 51 679
+ 55 682
+ 685 686
+ 55 679
= 687 688
imp 684 689
imp 676 690
* 54 116
+ 692 54
+ 677 693
* 1 116
+ 695 1
+ 680 696
+ 694 697
= 698 8
+ 51 694
+ 55 697
+ 700 701
+ 55 8
= 702 703
imp 699 704
imp 676 705
all 706
= 675 20
* 54 217
+ 709 54
+ 692 710
* 1 217
+ 712 1
+ 695 713
+ 711 714
= 715 8
+ 51 711
+ 55 714
+ 717 718
= 719 227
imp 716 720
imp 708 721
all 722
all 723
* 54 216
+ 725 54
+ 709 726
+ 727 101
= 728 8
+ 51 727
+ 55 101
+ 730 731
= 732 227
imp 729 733
imp 708 734
all 735
all 736
all 737
+ 51 116
+ 739 731
= 740 227
imp 221 741
imp 708 742
all 743
all 744
all 745
all 746
+ 1 217
= 748 20
+ 739 225
= 750 227
imp 221 751
imp 749 752
all 753
all 754
all 755
all 756
all 757
spec 236 1 387
spec 758 54 759
spec 747 663 760
spec 738 670 761
spec 724 54 762
spec 707 663 763
spec 691 0 764
spec 6 54 387
mp 676 765 766
+ 662 669
= 768 662
+ 54 1
= 770 54
+ 678 681
= 772 678
+ 55 678
+ 51 681
+ 774 775
= 776 774
imp 773 777
imp 771 778
+ 693 696
= 780 8
+ 55 693
+ 51 696
+ 782 783
= 784 703
imp 781 785
imp 771 786
all 787
= 770 20
+ 710 713
= 790 8
+ 55 710
+ 51 713
+ 792 793
= 794 227
imp 791 795
imp 789 796
all 797
all 798
+ 726 101
= 800 8
+ 55 726
+ 51 101
+ 802 803
= 804 227
imp 801 805
imp 789 806
all 807
all 808
all 809
+ 55 116
+ 811 803
= 812 227
imp 221 813
imp 789 814
all 815
all 816
all 817
all 818
+ 54 217
= 820 20
+ 811 225
= 822 227
imp 221 823
imp 821 824
all 825
all 826
all 827
all 828
all 829
spec 236 54 387
spec 830 1 831
spec 819 662 832
spec 810 669 833
spec 799 54 834
spec 788 662 835
spec 779 8 836
spec 3 54 387
mp 771 837 838
+ 55 54
+ 51 1
+ 840 841
= 842 840
imp 771 843
imp 771 844
= 770 8
= 842 703
imp 846 847
imp 771 848
all 849
= 842 227
imp 846 851
imp 789 852
all 853
all 854
+ 54 101
= 856 8
+ 840 803
= 858 227
imp 857 859
imp 789 860
all 861
all 862
all 863
spec 819 54 832
spec 864 1 865
spec 855 54 866
spec 850 54 867
spec 845 20 868
mp 771 869 838
mp 771 870 838
mp 769 839 871
mp 674 767 872
= 0 671
= 649 667
+ 668 679
= 238 876
+ 876 0
= 605 878
imp 93 879
imp 877 880
= 618 8
= 619 11
imp 197 883
imp 882 884
all 885
+ 217 116
s 887
= 888 8
+ 888 20
= 890 11
imp 197 891
imp 889 892
all 893
all 894
spec 204 649 387
spec 895 0 896
spec 886 667 897
spec 881 671 898
= 238 0
+ 54 21
+ 54 198
= 902 0
+ 209 54
+ 668 904
+ 51 905
+ 661 1
+ 660 907
+ 51 908
+ 906 909
+ 905 908
= 911 663
+ 1 1
= 913 1
+ 680 54
+ 209 915
+ 677 1
+ 661 917
+ 916 918
= 919 679
+ 51 916
+ 51 918
+ 921 922
= 923 685
imp 920 924
imp 914 925
+ 695 54
+ 680 927
+ 692 1
+ 677 929
+ 928 930
= 931 8
+ 51 928
+ 51 930
+ 933 934
+ 51 8
= 935 936
imp 932 937
imp 914 938
all 939
= 913 20
+ 712 54
+ 695 942
+ 709 1
+ 692 944
+ 943 945
= 946 8
+ 51 943
+ 51 945
+ 948 949
= 950 227
imp 947 951
imp 941 952
all 953
all 954
* 1 216
+ 956 54
+ 712 957
+ 958 101
= 959 8
+ 51 958
+ 961 803
= 962 227
imp 960 963
imp 941 964
all 965
all 966
all 967
+ 739 803
= 969 227
imp 221 970
imp 941 971
all 972
all 973
all 974
all 975
spec 758 1 759
spec 976 905 977
spec 968 908 978
spec 955 1 979
spec 940 663 980
spec 926 0 981
spec 3 1 387
mp 914 982 983
+ 904 907
= 985 662
+ 915 917
= 987 678
+ 51 915
+ 55 917
+ 989 990
= 991 774
imp 988 992
imp 676 993
+ 927 929
= 995 8
+ 51 927
+ 55 929
+ 997 998
= 999 703
imp 996 1000
imp 676 1001
all 1002
+ 942 944
= 1004 8
+ 51 942
+ 55 944
+ 1006 1007
= 1008 227
imp 1005 1009
imp 708 1010
all 1011
all 1012
+ 957 101
= 1014 8
+ 51 957
+ 1016 731
= 1017 227
imp 1015 1018
imp 708 1019
all 1020
all 1021
all 1022
spec 747 904 760
spec 1023 907 1024
spec 1013 54 1025
spec 1003 662 1026
spec 994 8 1027
mp 676 1028 766
+ 51 54
+ 55 1
+ 1030 1031
= 1032 840
imp 771 1033
imp 676 1034
= 1032 703
imp 846 1036
imp 676 1037
all 1038
= 1032 227
imp 846 1040
imp 708 1041
all 1042
all 1043
+ 1030 731
= 1045 227
imp 857 1046
imp 708 1047
all 1048
all 1049
all 1050
spec 747 54 760
spec 1051 1 1052
spec 1044 54 1053
spec 1039 54 1054
spec 1035 20 1055
mp 676 1056 766
mp 771 1057 838
mp 986 1029 1058
mp 912 984 1059
= 21 909
= 54 906
+ 668 916
= 54 1063
= 198 0
+ 1063 0
= 902 1066
imp 1065 1067
imp 1064 1068
= 54 8
= 220 0
+ 54 220
= 1072 11
imp 1071 1073
imp 1070 1074
all 1075
+ 54 20
= 1077 11
imp 197 1078
imp 1070 1079
all 1080
all 1081
spec 204 54 387
spec 1082 21 1083
spec 1076 906 1084
spec 1069 909 1085
= 54 905
= 54 0
+ 668 0
= 54 1089
imp 1088 1090
spec 214 0 387
spec 213 54 1092
spec 1091 905 1093
= 54 904
= 54 210
imp 1088 1096
+ 680 0
= 8 1098
imp 93 1099
all 1100
spec 214 8 387
spec 1101 54 1102
spec 1097 904 1103
= 54 54
= 54 1098
imp 1088 1106
+ 695 0
= 8 1108
imp 93 1109
all 1110
spec 214 20 387
spec 1111 54 1112
spec 1107 54 1113
refl 54
law 1115
mp 1105 1114 1116
mp 1095 1104 1117
mp 1087 1094 1118
mp 1062 1086 1119
+ 668 907
+ 51 1121
+ 660 669
+ 51 1123
+ 1122 1124
+ 1121 1123
= 1126 908
+ 209 917
+ 661 681
+ 1128 1129
= 1130 918
+ 51 1128
+ 51 1129
+ 1132 1133
= 1134 922
imp 1131 1135
imp 914 1136
+ 680 929
+ 677 696
+ 1138 1139
= 1140 8
+ 51 1138
+ 51 1139
+ 1142 1143
= 1144 936
imp 1141 1145
imp 914 1146
all 1147
+ 695 944
+ 692 713
+ 1149 1150
= 1151 8
+ 51 1149
+ 51 1150
+ 1153 1154
= 1155 227
imp 1152 1156
imp 941 1157
all 1158
all 1159
+ 725 1
+ 712 1161
+ 1162 101
= 1163 8
+ 51 1162
+ 1165 803
= 1166 227
imp 1164 1167
imp 941 1168
all 1169
all 1170
all 1171
spec 976 1121 977
spec 1172 1123 1173
spec 1160 1 1174
spec 1148 908 1175
spec 1137 0 1176
mp 914 1177 983
+ 907 669
= 1179 907
+ 917 681
= 1181 917
+ 51 917
+ 55 681
+ 1183 1184
= 1185 990
imp 1182 1186
imp 676 1187
+ 929 696
= 1189 8
+ 51 929
+ 55 696
+ 1191 1192
= 1193 703
imp 1190 1194
imp 676 1195
all 1196
+ 944 713
= 1198 8
+ 51 944
+ 55 713
+ 1200 1201
= 1202 227
imp 1199 1203
imp 708 1204
all 1205
all 1206
+ 1161 101
= 1208 8
+ 51 1161
+ 1210 731
= 1211 227
imp 1209 1212
imp 708 1213
all 1214
all 1215
all 1216
spec 747 907 760
spec 1217 669 1218
spec 1207 54 1219
spec 1197 907 1220
spec 1188 8 1221
mp 676 1222 766
+ 1031 841
= 1224 1031
imp 914 1225
imp 771 1226
= 913 8
= 1224 703
imp 1228 1229
imp 771 1230
all 1231
= 1224 227
imp 1228 1233
imp 789 1234
all 1235
all 1236
+ 1 101
= 1238 8
+ 1031 803
= 1240 227
imp 1239 1241
imp 789 1242
all 1243
all 1244
all 1245
spec 819 1 832
spec 1246 1 1247
spec 1237 54 1248
spec 1232 1 1249
spec 1227 20 1250
mp 771 1251 838
mp 914 1252 983
mp 1180 1223 1253
mp 1127 1178 1254
= 8 1124
= 20 1122
+ 668 1128
= 101 1258
+ 1258 0
= 198 1260
imp 197 1261
imp 1259 1262
= 116 8
= 101 0
= 220 11
imp 1265 1266
imp 1264 1267
all 1268
= 217 8
+ 217 20
= 1271 11
imp 197 1272
imp 1270 1273
all 1274
all 1275
spec 204 20 387
spec 1276 8 1277
spec 1269 1122 1278
spec 1263 1124 1279
= 0 1258
= 1258 0
+ 1 20
spec 6 20 387
+ 1 1121
+ 1 1128
= 1286 5
= 1128 0
+ 1 907
+ 1 917
= 1290 5
= 917 0
+ 20 1
add0 20
law 1294
= 917 2
spec 56 20 387
refl 907
law 1298
subst 1296 661 20 1297 1299
subst 1292 1293 20 1295 1300
refl 1289
law 1302
subst 1291 907 20 1301 1303
+ 0 917
= 1128 1305
spec 52 8 387
refl 1121
law 1308
subst 1306 668 1 1307 1309
subst 1288 1289 1283 1304 1310
subst 1288 1283 20 1284 1311
refl 1285
law 1313
subst 1287 1121 20 1312 1314
+ 0 1128
= 1258 1316
spec 52 0 387
refl 1122
law 1319
subst 1317 51 1 1318 1320
subst 1282 1285 1283 1315 1321
subst 1282 1283 20 1284 1322
subst 1281 1122 20 1323 1320
mp 1257 1280 1324
+ 668 1129
= 0 1326
= 1326 0
+ 1 8
spec 6 8 387
+ 1 1123
+ 1 1129
= 1332 5
= 1129 0
+ 8 1
add0 8
law 1336
+ 8 669
+ 20 681
= 1339 28
= 681 0
add0 1
law 1342
= 681 2
spec 52 20 387
refl 669
law 1346
subst 1344 209 1 1345 1347
subst 1341 913 1 1343 1348
refl 1338
law 1350
subst 1340 669 1 1349 1351
+ 0 681
= 1129 1353
spec 56 8 387
refl 1123
law 1356
subst 1354 660 8 1355 1357
subst 1334 1338 1335 1352 1358
subst 1334 1335 8 1337 1359
refl 1331
law 1361
subst 1333 1123 8 1360 1362
+ 0 1129
= 1326 1364
refl 1124
law 1366
subst 1365 51 1 1318 1367
subst 1328 1331 1329 1363 1368
subst 1328 1329 8 1330 1369
subst 1327 1124 8 1370 1367
mp 1256 1325 1371
subst 1065 1125 909 1255 1372
mp 1061 1120 1373
subst 903 910 667 1060 1374
spec 207 21 387
subst 900 901 667 1375 1376
mp 875 899 1377
+ 660 682
= 0 1379
= 1379 0
add0 0
law 1382
+ 0 670
+ 8 682
= 1385 11
= 682 0
+ 1 669
+ 1 681
= 1389 5
refl 1388
law 1391
subst 1390 669 1 1349 1392
= 682 1353
refl 670
law 1395
subst 1394 668 1 1307 1396
subst 1387 1388 913 1393 1397
subst 1387 913 1 1343 1398
refl 1384
law 1400
subst 1386 670 1 1399 1401
+ 0 682
= 1379 1403
spec 56 0 387
refl 671
law 1406
subst 1404 55 0 1405 1407
subst 1381 1384 2 1402 1408
subst 1381 2 0 1383 1409
subst 1380 671 0 1410 1407
mp 874 1378 1411
subst 666 672 664 873 1412
refl 650
law 1414
subst 665 650 664 1413 1415
+ 51 670
+ 664 1417
+ 51 682
+ 688 1419
= 1420 688
imp 684 1421
imp 771 1422
+ 55 694
+ 51 697
+ 1424 1425
= 1426 703
imp 699 1427
imp 771 1428
all 1429
+ 55 711
+ 51 714
+ 1431 1432
= 1433 227
imp 716 1434
imp 789 1435
all 1436
all 1437
+ 55 727
+ 1439 803
= 1440 227
imp 729 1441
imp 789 1442
all 1443
all 1444
all 1445
spec 819 663 832
spec 1446 670 1447
spec 1438 54 1448
spec 1430 663 1449
spec 1423 0 1450
mp 771 1451 838
mp 674 1452 872
= 1 1417
= 651 664
+ 660 679
= 598 1456
= 1 0
+ 1456 0
= 658 1459
imp 1458 1460
imp 1457 1461
= 616 8
+ 616 1
= 1464 11
imp 1458 1465
imp 1463 1466
all 1467
= 636 8
+ 636 20
= 1470 11
imp 197 1471
imp 1469 1472
all 1473
all 1474
spec 204 651 387
spec 1475 1 1476
spec 1468 664 1477
spec 1462 1417 1478
= 598 0
+ 54 29
+ 54 597
= 1482 0
+ 55 908
+ 906 1484
+ 55 918
+ 921 1486
= 1487 688
imp 920 1488
imp 676 1489
+ 55 930
+ 933 1491
= 1492 703
imp 932 1493
imp 676 1494
all 1495
+ 55 945
+ 948 1497
= 1498 227
imp 947 1499
imp 708 1500
all 1501
all 1502
+ 961 731
= 1504 227
imp 960 1505
imp 708 1506
all 1507
all 1508
all 1509
spec 747 905 760
spec 1510 908 1511
spec 1503 54 1512
spec 1496 663 1513
spec 1490 0 1514
mp 676 1515 766
mp 912 1516 1059
= 29 1484
= 597 0
= 1482 1066
imp 1519 1520
imp 1064 1521
= 615 0
+ 54 615
= 1524 11
imp 1523 1525
imp 1070 1526
all 1527
spec 1082 29 1083
spec 1528 906 1529
spec 1522 1484 1530
mp 1062 1531 1119
+ 55 1121
+ 1533 1124
+ 55 1128
+ 1535 1133
= 1536 1486
imp 1131 1537
imp 771 1538
+ 55 1138
+ 1540 1143
= 1541 703
imp 1141 1542
imp 771 1543
all 1544
+ 55 1149
+ 1546 1154
= 1547 227
imp 1152 1548
imp 789 1549
all 1550
all 1551
+ 55 1162
+ 1553 803
= 1554 227
imp 1164 1555
imp 789 1556
all 1557
all 1558
all 1559
spec 819 1121 832
spec 1560 1123 1561
spec 1552 54 1562
spec 1545 908 1563
spec 1539 0 1564
mp 771 1565 838
mp 1127 1566 1254
= 28 1533
+ 660 1128
= 124 1569
+ 1569 0
= 597 1571
imp 197 1572
imp 1570 1573
= 122 8
= 615 11
imp 1265 1576
imp 1575 1577
all 1578
= 435 8
+ 435 20
= 1581 11
imp 197 1582
imp 1580 1583
all 1584
all 1585
spec 204 28 387
spec 1586 8 1587
spec 1579 1533 1588
spec 1574 1124 1589
= 124 0
+ 1122 671
+ 1121 670
= 1593 1121
+ 1128 682
= 1595 1128
+ 1132 686
= 1597 1535
imp 1596 1598
imp 676 1599
+ 1138 697
= 1601 8
+ 1142 701
= 1603 703
imp 1602 1604
imp 676 1605
all 1606
+ 1149 714
= 1608 8
+ 1153 718
= 1610 227
imp 1609 1611
imp 708 1612
all 1613
all 1614
+ 1165 731
= 1616 227
imp 1164 1617
imp 708 1618
all 1619
all 1620
all 1621
spec 747 1121 760
spec 1622 670 1623
spec 1615 54 1624
spec 1607 1121 1625
spec 1600 0 1626
mp 676 1627 766
+ 1183 775
= 1629 1183
imp 1182 1630
imp 914 1631
+ 1191 783
= 1633 936
imp 1190 1634
imp 914 1635
all 1636
+ 1200 793
= 1638 227
imp 1199 1639
imp 941 1640
all 1641
all 1642
+ 1210 803
= 1644 227
imp 1209 1645
imp 941 1646
all 1647
all 1648
all 1649
spec 976 907 977
spec 1650 669 1651
spec 1643 1 1652
spec 1637 907 1653
spec 1632 8 1654
mp 914 1655 983
mp 1180 1656 1253
mp 1594 1628 1657
= 124 1260
imp 93 1659
imp 1259 1660
= 122 11
imp 197 1662
imp 1264 1663
all 1664
spec 1276 0 1277
spec 1665 1122 1666
spec 1661 671 1667
mp 1257 1668 1324
mp 874 1669 1411
subst 1591 1592 1533 1658 1670
mp 1568 1590 1671
mp 1256 1672 1371
subst 1519 1534 1484 1567 1673
mp 1518 1532 1674
subst 1483 1485 664 1517 1675
spec 207 29 387
subst 1480 1481 664 1676 1677
mp 1455 1479 1678
= 1 670
= 1 1089
imp 1458 1681
spec 213 1 1092
spec 1682 670 1683
= 1 669
= 1 210
imp 1458 1686
spec 1101 1 1102
spec 1687 669 1688
= 1 1
= 1 1098
imp 1458 1691
spec 1111 1 1112
spec 1692 1 1693
refl 1
law 1695
mp 1690 1694 1696
mp 1685 1689 1697
mp 1680 1684 1698
mp 1454 1679 1699
subst 659 1418 664 1453 1700
subst 659 664 650 1416 1701
mp 656 657 1702
intro 1703
mp 614 654 1704
+ 618 0
= 1706 122
imp 1707 83
all 1708
imp 1709 83
+ 122 8
= 624 1711
imp 1712 83
all 1713
imp 1714 83
imp 97 1715
imp 1710 1716
+ 888 0
= 1718 435
imp 1719 83
all 1720
imp 1721 83
+ 890 0
+ 435 8
= 1723 1724
imp 1725 83
all 1726
imp 1727 83
imp 97 1728
imp 1722 1729
all 1730
s 218
+ 1732 0
= 1733 101
imp 1734 83
all 1735
imp 1736 83
+ 1732 20
+ 1738 0
= 1739 124
imp 1740 83
all 1741
imp 1742 83
imp 97 1743
imp 1737 1744
all 1745
all 1746
spec 133 649 387
spec 1747 28 1748
spec 1731 0 1749
spec 1717 8 1750
mp 243 1751 387
mp 163 1752 387
mp 610 1705 1753
mp 603 604 1754
intro 1755
mp 413 415 1756
intro 1757
gen 1758
gen 1759
gen 1760
mp 247 596 1761
intro 1762
* 354 8
+ 1764 217
* 216 8
+ 1766 116
+ 1765 1767
= 1768 0
* 218 0
+ 1770 220
+ 354 216
* 1772 8
+ 1773 887
= 1774 0
+ 70 220
* 101 8
+ 1777 887
+ 1777 0
= 1778 1779
refl 1776
law 1781
subst 1780 220 8 387 1782
+ 64 887
= 1774 1784
refl 1771
law 1786
subst 1785 218 20 387 1787
subst 1775 1776 227 1783 1788
* 0 217
* 0 216
+ 101 116
+ 1791 1792
+ 1790 1793
= 0 1774
+ 1790 1791
+ 1796 1792
* 8 216
* 8 354
+ 1798 1799
+ 1800 0
+ 1799 0
+ 1798 1802
= 1801 1803
* 20 354
+ 1805 8
+ 1806 0
+ 1805 11
= 1807 1808
all 1809
spec 26 1790 387
spec 1810 1791 1811
spec 1804 1792 1812
+ 1796 220
+ 1800 887
= 1815 1801
+ 0 217
= 285 1817
spec 18 116 387
spec 1818 101 1819
refl 1814
law 1821
subst 1816 220 1792 1820 1822
+ 0 887
= 1774 1824
= 1773 0
+ 217 216
* 1827 0
+ 216 354
* 1829 8
= 1830 0
+ 224 222
+ 1766 1764
= 1833 0
+ 1790 222
+ 1798 1764
+ 1798 0
= 1836 1837
* 354 0
* 0 354
= 1839 1840
spec 66 216 387
spec 1841 0 1842
refl 1835
law 1844
subst 1838 222 1791 1843 1845
+ 0 1764
= 1833 1847
= 222 1791
spec 66 217 387
spec 1849 0 1850
refl 1832
law 1852
subst 1848 224 1790 1851 1853
subst 1834 1835 1796 1846 1854
* 1829 0
+ 222 1839
= 1856 1857
* 451 0
+ 1839 59
= 1859 1860
all 1861
spec 80 217 387
spec 1862 216 1863
spec 1858 0 1864
subst 1831 1832 1796 1855 1865
= 1773 64
+ 0 354
= 355 1868
spec 18 216 387
spec 1869 217 1870
refl 1770
law 1872
subst 1867 218 1827 1871 1873
subst 1826 1828 1796 1866 1874
subst 1825 1770 1796 1875 1787
subst 1775 1814 1797 1823 1876
subst 1775 1797 1794 1813 1877
subst 1795 1771 1794 1878 1787
+ 1791 116
+ 1790 101
+ 1880 1881
+ 1799 217
+ 1798 116
+ 1883 1884
= 1885 0
+ 1790 1792
+ 1791 1887
+ 1799 1837
= 1889 1803
v n8
* 20 1891
+ 1892 11
+ 1892 0
+ 8 1894
= 1893 1895
all 1896
spec 37 1791 387
spec 1897 1790 1898
spec 1890 1792 1899
+ 116 1881
+ 1791 1901
+ 217 1884
+ 1799 1903
= 1904 1802
= 1903 0
+ 1790 220
+ 1798 887
= 1908 1837
refl 1907
law 1910
subst 1909 220 1792 1820 1911
+ 217 1837
+ 1798 285
= 1913 1914
+ 216 11
+ 8 319
= 1916 1917
all 1918
spec 37 116 387
spec 1919 1790 1920
spec 1915 101 1921
subst 1906 1907 1887 1912 1922
refl 1902
law 1924
subst 1905 1901 1887 1923 1925
+ 1883 0
+ 1799 285
= 1927 1928
+ 1892 8
+ 1930 0
= 1931 1893
all 1932
spec 26 1791 387
spec 1933 116 1934
spec 1929 1881 1935
subst 1886 1902 1888 1926 1936
subst 1886 1888 1794 1900 1937
+ 1880 225
+ 1883 1767
= 1940 1927
+ 0 116
= 1767 1942
refl 225
law 1944
subst 1943 224 1790 1851 1945
refl 1939
law 1947
subst 1941 225 1881 1946 1948
+ 0 1767
= 1768 1950
= 1765 1817
refl 223
law 1953
subst 1952 222 1791 1843 1954
refl 226
law 1956
subst 1951 223 1880 1955 1957
subst 1769 1939 1882 1949 1958
subst 1769 1882 1794 1938 1959
subst 1769 1794 1771 1879 1960
subst 1769 1771 227 1789 1961
intro 1962
intro 1963
gen 1964
gen 1965
gen 1966
gen 1967
gen 1968
gen 1969
gen 1970
mp 237 1763 1971
intro 1972
+ 680 8
= 0 1974
= 1974 0
spec 6 0 387
= 1974 16
refl 210
law 1979
subst 1978 209 1 1345 1980
subst 1976 5 0 1977 1981
subst 1975 210 0 1982 1980
subst 197 0 210 1983 387
intro 1984
gen 1985
gen 1986
gen 1987
mp 215 1973 1988
intro 1989
= 9 0
+ 0 54
spec 18 0 387
spec 17 54 1993
+ 8 54
= 0 1995
= 1995 0
s 2
s 1335
= 1999 152
refl 1998
law 2001
subst 2000 2 0 1383 2002
addS 0 1
law 2004
subst 1997 1998 152 2003 2005
refl 1992
law 2007
subst 1996 1992 152 2006 2008
subst 1991 1992 206 1994 2009
gen 2010
mp 208 1990 2011
intro 2012
+ 8 20
+ 20 101
= 2015 28
refl 2014
law 2017
subst 2016 20 0 387 2018
+ 0 101
= 220 2020
refl 198
law 2022
subst 2021 101 8 387 2023
subst 1071 2014 11 2019 2024
intro 2025
intro 2026
gen 2027
gen 2028
gen 2029
gen 2030
mp 205 2013 2031
intro 2032
= 0 8
imp 2034 83
spec 174 0 387
spec 173 8 2036
= 11 101
imp 2038 83
all 2039
imp 2040 83
imp 398 2041
spec 165 8 387
spec 2042 0 2043
mp 159 2044 387
mp 163 2037 2045
imp 197 110
spec 99 8 387
spec 2047 0 2048
refl 0
law 2050
subst 2034 0 8 387 2051
mp 93 2049 2052
mp 97 387 2053
intro 2054
mp 2035 2046 2055
intro 2056
gen 2057
gen 2058
mp 195 2033 2059
intro 2060
mp 180 387 387
intro 2062
intro 2063
mp 183 387 2064
intro 2065
dne 2066
mp 179 2067 387
intro 2068
intro 2069
gen 2070
gen 2071
gen 2072
mp 188 2061 2073
intro 2074
+ 543 0
= 2076 20
imp 2077 83
all 2078
imp 2079 83
spec 157 0 387
mp 151 2081 387
spec 517 0 387
+ 514 8
= 2084 0
= 0 101
= 0 122
refl 124
law 2088
subst 2087 124 20 387 2089
refl 20
law 2091
subst 2086 20 124 2090 2092
= 2084 117
= 0 20
refl 8
law 2096
subst 2095 8 152 387 2097
+ 54 2020
+ 101 152
+ 116 9
= 0 2101
= 2101 0
+ 101 206
+ 54 8
+ 116 2105
= 2106 0
+ 54 102
+ 116 8
+ 54 2109
= 2110 206
= 117 1942
spec 18 101 387
spec 2112 0 2113
refl 2108
law 2115
subst 2111 102 2020 2114 2116
+ 116 206
+ 54 117
= 2118 2119
+ 217 11
+ 8 285
= 2121 2122
all 2123
spec 37 101 387
spec 2124 54 2125
spec 2120 0 2126
subst 2107 2108 2099 2117 2127
= 2101 117
refl 2100
law 2130
subst 2129 152 206 2010 2131
subst 2103 2104 2099 2128 2132
subst 2102 2100 2099 2133 2131
+ 856 0
+ 54 116
+ 2136 8
= 2137 0
+ 2136 0
= 2139 2119
+ 2105 0
+ 54 11
= 2141 2142
all 2143
spec 26 54 387
spec 2144 101 2145
spec 2140 0 2146
subst 2138 2108 2099 2117 2147
= 2084 16
= 514 0
+ 101 54
spec 2112 54 2113
+ 116 54
= 0 2153
= 2153 0
+ 101 1
s 2156
+ 116 1
s 2158
= 2159 152
add0 101
law 2161
refl 2157
law 2163
subst 2160 2156 101 2162 2164
addS 101 1
law 2166
subst 2155 2157 543 2165 2167
refl 2151
law 2169
subst 2154 2151 543 2168 2170
subst 2150 2151 856 2152 2171
refl 2076
law 2173
subst 2149 543 856 2172 2174
subst 2085 2135 2099 2148 2175
subst 2085 2099 2100 2134 2176
subst 2094 152 8 2098 2177
subst 2085 124 20 2093 2178
mp 2077 2083 2179
intro 2180
mp 519 387 2181
intro 2182
gen 2183
mp 155 2082 2184
intro 2185
dne 2186
mp 2080 387 2187
intro 2188
= 101 102
subst 2034 0 1 387 2051
= 0 2156
refl 1293
law 2193
subst 2192 1293 20 1295 2194
subst 2190 1 0 2191 2195
subst 1265 28 8 387 2196
mp 40 387 2197
intro 2198
dne 2199
mp 2080 387 2200
intro 2201
mp 151 2189 2202
intro 2203
dne 2204
mp 2080 387 2205
intro 2206
gen 2207
mp 96 387 2208
intro 2209
dne 2210
intro 2211
intro 2212
gen 2213
gen 2214
mp 175 2075 2215
intro 2216
= 11 135
imp 2218 83
all 2219
imp 2220 83
imp 281 2221
all 2222
imp 165 2223
all 2224
imp 86 83
= 11 1
imp 2227 83
all 2228
imp 2229 83
imp 2226 2230
all 2231
ind 165
spec 86 0 387
mp 86 387 2234
intro 2235
dne 2236
intro 2237
gen 2238
mp 2232 2233 2239
= 28 543
imp 2241 83
all 2242
imp 2243 83
= 11 514
imp 2245 83
all 2246
imp 2247 83
spec 142 0 387
spec 141 20 2249
imp 498 83
all 2251
imp 2252 83
imp 399 2253
spec 2254 0 387
= 515 8
imp 2256 83
all 2257
imp 2258 83
imp 262 552
spec 142 20 387
spec 2260 0 2261
mp 110 2262 387
subst 2259 152 8 2098 2263
mp 2080 387 2264
intro 2265
mp 398 2255 2266
mp 2041 2250 2267
subst 2248 152 8 2098 2268
mp 2244 387 2269
intro 2270
gen 2271
mp 155 2082 2272
intro 2273
dne 2274
mp 2221 387 2275
intro 2276
= 11 543
imp 2278 83
all 2279
imp 2280 83
spec 86 9 387
subst 2281 1 0 2191 2282
mp 2221 387 2283
intro 2284
mp 151 2277 2285
intro 2286
dne 2287
intro 2288
gen 2289
intro 2290
gen 2291
mp 2225 2240 2292
mp 166 2217 2293
intro 2294
= 152 1
imp 2296 83
= 9 152
imp 2298 83
all 2299
imp 2300 83
imp 2297 2301
imp 157 2302
all 2303
imp 1690 83
= 1 152
imp 2306 83
all 2307
imp 2308 83
imp 2305 2309
ind 157
mp 1690 387 1696
intro 2312
dne 2313
intro 2314
mp 2310 2311 2315
= 152 152
spec 2299 0 387
refl 152
law 2319
mp 2317 2318 2320
intro 2321
intro 2322
intro 2323
gen 2324
mp 2304 2316 2325
mp 158 2295 2326
intro 2327
nz 0
law 2329
+ 8 152
= 2331 1335
+ 0 9
= 2333 2
= 9 1
imp 2334 2335
+ 0 135
= 2337 16
= 135 8
imp 2338 2339
all 2340
spec 49 152 387
spec 2341 1 2342
spec 2336 8 2343
+ 20 9
= 2345 0
+ 135 8
= 2347 0
= 0 1293
refl 1335
law 2350
subst 2349 1335 8 1337 2351
subst 2348 8 1335 2352 387
+ 54 16
= 0 2347
+ 1077 8
= 2356 0
= 901 206
= 28 45
spec 18 8 387
spec 2359 0 2360
refl 2142
law 2362
subst 2358 11 16 2361 2363
+ 1077 0
+ 54 28
= 2365 2366
spec 2144 8 2145
spec 2367 0 2368
subst 2357 2142 2354 2364 2369
= 2347 16
= 135 0
spec 2359 54 2360
+ 20 54
= 0 2374
= 2374 0
s 1293
= 2377 152
refl 1999
law 2379
subst 2378 1335 8 1337 2380
addS 8 1
law 2382
subst 2376 1999 9 2381 2383
refl 1995
law 2385
subst 2375 1995 9 2384 2386
subst 2372 1995 2105 2373 2387
refl 10
law 2389
subst 2371 9 2105 2388 2390
subst 2348 2141 2354 2370 2391
subst 2355 10 2354 2392 2390
+ 8 206
+ 20 2105
= 2395 0
+ 20 206
= 2397 2366
+ 101 11
+ 8 102
= 2399 2400
all 2401
spec 37 8 387
spec 2402 54 2403
spec 2398 0 2404
subst 2396 2142 2354 2364 2405
= 2345 28
refl 2331
law 2408
subst 2407 152 206 2010 2409
subst 2346 2394 2354 2406 2410
subst 2346 2354 10 2393 2411
subst 2346 10 1335 2353 2412
mp 2332 2344 2413
mp 2296 2330 2414
mp 83 387 2415
intro 2416
gen 2417
mp 146 387 2418
intro 2419
dne 2420
intro 2421
gen 2422
mp 149 2328 2423
intro 2424
= 2076 135
imp 2426 83
all 2427
imp 2428 83
spec 2427 0 387
+ 543 8
= 2431 152
= 0 124
refl 28
law 2434
subst 2433 28 8 387 2435
subst 2095 8 28 2436 2097
= 2431 0
+ 54 45
s 28
s 124
= 0 2441
= 2441 0
+ 45 54
+ 8 101
+ 2445 54
= 2446 0
+ 0 1077
= 2394 2142
spec 37 0 387
spec 36 54 2450
spec 2449 20 2451
+ 0 2374
+ 8 2151
= 2454 11
= 102 2020
spec 18 20 387
spec 2456 54 2457
refl 2453
law 2459
subst 2455 2374 1077 2458 2460
+ 2445 0
= 2462 2400
spec 26 0 387
spec 25 20 2464
spec 2463 54 2465
subst 2447 2453 2448 2461 2466
subst 2447 2448 2439 2452 2467
s 45
= 0 2446
+ 45 1
s 2471
+ 2445 1
s 2473
= 2474 152
add0 45
law 2476
refl 2472
law 2478
subst 2475 2471 45 2477 2479
addS 45 1
law 2481
subst 2447 2472 2469 2480 2482
refl 2444
law 2484
subst 2470 2444 2469 2483 2485
= 2441 152
spec 2456 0 2457
refl 2440
law 2489
subst 2487 28 45 2488 2490
subst 2443 2469 2444 2486 2491
subst 2443 2444 2439 2468 2492
subst 2442 2440 2439 2493 2490
+ 856 8
= 2495 0
+ 54 124
= 2497 206
refl 2366
law 2499
subst 2498 28 45 2488 2500
= 2135 2108
spec 2144 20 2145
spec 2502 0 2503
subst 2496 2366 2439 2501 2504
= 2431 16
= 543 0
= 0 2151
= 2151 0
= 2157 152
refl 2377
law 2511
subst 2510 1293 20 1295 2512
addS 20 1
law 2514
subst 2509 2377 135 2513 2515
refl 2374
law 2517
subst 2508 2374 135 2516 2518
subst 2507 2374 1077 2458 2519
refl 136
law 2521
subst 2506 135 1077 2520 2522
subst 2438 2365 2439 2505 2523
subst 2438 2439 2440 2494 2524
subst 2432 28 8 2437 2525
mp 137 2430 2526
intro 2527
mp 2429 387 2528
intro 2529
gen 2530
mp 96 387 2531
intro 2532
dne 2533
intro 2534
gen 2535
gen 2536
mp 143 2425 2537
intro 2538
+ 435 0
= 2540 122
imp 2541 83
all 2542
imp 2543 83
+ 216 116
+ 2545 0
= 2546 435
imp 2547 83
all 2548
imp 2549 83
+ 435 11
= 2551 122
spec 2548 11 387
+ 2545 21
= 2554 2020
= 0 217
= 0 440
refl 324
law 2558
subst 2557 324 116 387 2559
refl 116
law 2561
subst 2556 116 324 2560 2562
+ 440 0
= 2554 2564
= 0 2109
refl 102
law 2567
subst 2566 102 20 387 2568
subst 2086 20 102 2569 2092
= 2554 0
+ 101 217
+ 8 2572
+ 0 2573
+ 324 102
+ 440 2109
= 0 2576
= 2576 0
+ 8 217
+ 2579 2020
+ 20 216
+ 8 116
+ 2581 2582
= 2583 0
+ 0 2572
+ 8 2585
spec 2402 0 2403
spec 35 2572 2587
+ 217 2020
+ 8 2589
+ 216 2582
+ 20 2591
= 2592 28
= 2591 0
+ 0 435
+ 8 2545
= 2596 11
+ 0 216
= 319 2598
spec 18 217 387
spec 2599 101 2600
refl 2595
law 2602
subst 2597 435 2572 2601 2603
+ 354 11
+ 8 355
= 2605 2606
all 2607
spec 37 217 387
spec 2608 0 2609
spec 1918 101 2610
subst 2594 2595 2585 2604 2611
refl 2590
law 2613
subst 2593 2589 2585 2612 2614
+ 2581 0
+ 20 319
= 2616 2617
+ 124 0
= 2619 2399
all 2620
spec 26 8 387
spec 2621 217 2622
spec 2618 2020 2623
subst 2584 2590 2586 2615 2624
subst 2584 2586 2574 2588 2625
+ 2579 102
+ 2581 2109
= 2628 2616
refl 2627
law 2630
subst 2629 102 2020 2114 2631
+ 0 2109
= 2576 2633
spec 2599 8 2600
refl 2575
law 2636
subst 2634 324 2579 2635 2637
subst 2578 2627 2580 2632 2638
subst 2578 2580 2574 2626 2639
subst 2577 2575 2574 2640 2637
+ 2572 16
+ 116 216
+ 2643 2014
= 2644 0
+ 0 2579
+ 101 2646
+ 8 2581
+ 116 2648
= 2649 0
+ 101 2579
+ 0 2651
+ 116 2581
+ 8 2653
= 2654 11
+ 116 28
+ 20 117
= 2656 2657
spec 2124 8 2125
spec 2658 217 2659
refl 2652
law 2661
subst 2655 2651 2573 2660 2662
+ 116 11
+ 8 117
= 2664 2665
spec 2124 0 2125
spec 2666 2579 2667
subst 2650 2652 2574 2663 2668
+ 217 16
+ 101 2670
+ 216 2014
+ 116 2672
= 2673 117
= 2672 0
+ 0 324
+ 8 440
= 2677 11
refl 2676
law 2679
subst 2678 324 2579 2635 2680
spec 1918 8 2610
subst 2675 2676 2646 2681 2682
refl 2671
law 2684
subst 2674 2670 2646 2683 2685
+ 2643 0
+ 116 319
= 2687 2688
+ 324 0
= 2690 2121
all 2691
spec 26 101 387
spec 2692 217 2693
spec 2689 16 2694
subst 2645 2671 2647 2686 2695
subst 2645 2647 2574 2669 2696
+ 2572 11
+ 2643 21
= 2699 2687
refl 2698
law 2701
subst 2700 11 16 2361 2702
+ 0 21
= 2554 2704
refl 2551
law 2706
subst 2705 435 2572 2601 2707
subst 2571 2698 2642 2703 2708
subst 2571 2642 2574 2697 2709
subst 2571 2574 2575 2641 2710
subst 2565 102 20 2570 2711
subst 2555 324 116 2563 2712
mp 2552 2553 2713
intro 2714
mp 2550 387 2715
intro 2716
gen 2717
mp 105 387 2718
intro 2719
dne 2720
mp 2544 387 2721
intro 2722
gen 2723
mp 120 387 2724
intro 2725
dne 2726
intro 2727
intro 2728
gen 2729
gen 2730
gen 2731
gen 2732
mp 134 2539 2733
intro 2734
= 117 20
imp 2736 83
all 2737
imp 2738 83
= 285 101
imp 2740 83
all 2741
imp 2742 83
= 2664 20
spec 2741 11 387
+ 217 21
= 2746 0
= 2746 16
= 0 116
= 0 1271
refl 2109
law 2751
subst 2750 2109 101 387 2752
refl 101
law 2754
subst 2749 101 2109 2753 2755
+ 0 2582
+ 2109 0
+ 1271 8
= 0 2759
= 2759 0
+ 2582 0
+ 20 217
+ 2763 8
= 2764 0
+ 8 1942
spec 35 116 2587
+ 20 324
= 2768 28
spec 1818 0 1819
refl 2665
law 2771
subst 2769 117 1942 2770 2772
+ 2763 0
+ 20 285
= 2774 2775
spec 2621 116 2622
spec 2776 0 2777
subst 2765 2665 2766 2773 2778
subst 2765 2766 2757 2767 2779
= 2759 16
spec 1818 8 1819
refl 2758
law 2783
subst 2781 2109 2582 2782 2784
subst 2761 2762 2757 2780 2785
subst 2760 2758 2757 2786 2784
+ 116 16
+ 217 2014
= 2789 0
+ 8 1271
= 2791 11
refl 2633
law 2793
subst 2792 2109 2582 2782 2794
spec 1919 0 1920
spec 2123 8 2796
subst 2790 2633 2757 2795 2797
= 2746 285
refl 2664
law 2800
subst 2799 11 16 2361 2801
subst 2747 2788 2757 2798 2802
subst 2747 2757 2758 2787 2803
subst 2748 2109 101 2756 2804
subst 2747 102 20 2570 2805
mp 2744 2745 2806
intro 2807
mp 2743 387 2808
intro 2809
gen 2810
mp 105 387 2811
intro 2812
dne 2813
mp 2739 387 2814
intro 2815
gen 2816
mp 105 387 2817
intro 2818
dne 2819
intro 2820
intro 2821
gen 2822
gen 2823
gen 2824
mp 115 2735 2825
intro 2826
= 1335 0
spec 95 1 387
= 1293 0
subst 2830 8 0 387 1337
mp 2828 2829 2831
intro 2832
intro 2833
gen 2834
gen 2835
mp 100 2827 2836
intro 2837
= 1992 152
spec 89 54 387
= 0 9
subst 2841 152 206 2010 2320
subst 1997 206 152 2842 1994
mp 2839 2840 2843
intro 2844
gen 2845
mp 92 2838 2846
intro 2847
spec 84 0 387
mp 6 2849 1977
intro 2850
gen 2851
mp 87 2848 2852
intro 2853
* 198 8
= 2855 0
* 0 21
* 8 198
= 2858 0
* 0 20
+ 2860 64
* 8 101
* 8 20
+ 2862 2863
= 2864 0
+ 70 64
+ 1777 2863
= 2867 1779
spec 66 0 387
spec 65 8 2869
refl 2866
law 2871
subst 2868 64 59 2870 2872
+ 0 2863
= 2864 2874
spec 65 20 2869
refl 2861
law 2877
subst 2875 2860 70 2876 2878
subst 2865 2866 77 2873 2879
* 8 102
+ 2862 59
= 2881 2882
spec 74 0 387
spec 73 20 2884
spec 2883 8 2885
subst 2859 2861 77 2880 2886
* 198 0
* 0 198
= 2888 2889
spec 66 21 387
spec 2890 0 2891
subst 2856 2857 77 2887 2892
gen 2893
gen 2894
gen 2895
mp 81 2854 2896
intro 2897
* 20 2331
* 20 152
+ 69 2900
= 2899 2901
imp 72 2902
all 2903
* 8 2
* 8 1
+ 59 2906
= 2905 2907
ind 72
* 20 1335
= 2910 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2914 2915
* 20 1
= 0 2917
mul0 8
law 2919
refl 2906
law 2921
subst 2918 2906 1 2920 2922
refl 2913
law 2924
subst 2916 1 2906 2923 2925
= 0 2914
add0 59
law 2928
subst 2927 2913 59 2929 2925
subst 2912 2913 2907 2926 2930
= 2910 70
refl 2905
law 2933
subst 2932 2 0 1383 2934
subst 2911 59 2907 2931 2935
mp 2908 2909 2936
* 101 2345
= 2938 0
* 20 12
* 101 649
= 2941 0
+ 68 20
* 101 21
+ 2944 101
= 2945 0
+ 71 20
* 101 20
+ 2948 1777
+ 2949 101
= 2950 0
+ 70 20
+ 69 2952
+ 1777 101
+ 2948 2954
+ 2948 0
= 2955 2956
* 101 9
= 0 2958
mulS 20 0
law 2960
refl 2900
law 2962
subst 2959 2900 2952 2961 2963
refl 2953
law 2965
subst 2957 2952 2900 2964 2966
+ 2949 0
+ 2948 1779
= 2968 2969
* 116 101
+ 2971 8
+ 2972 0
+ 2971 11
= 2973 2974
all 2975
spec 26 69 387
spec 2976 70 2977
spec 2970 20 2978
subst 2951 2953 2901 2967 2979
= 2945 2020
refl 2943
law 2982
subst 2981 68 71 387 2983
subst 2946 2947 2901 2980 2984
mulS 20 11
law 2986
subst 2942 2943 2901 2985 2987
* 101 0
= 2938 2989
addS 8 0
law 2991
refl 2899
law 2993
subst 2990 2331 12 2992 2994
subst 2939 2940 2901 2988 2995
intro 2996
gen 2997
mp 2904 2937 2998
gen 2999
gen 3000
mp 75 2898 3001
intro 3002
* 8 152
* 152 8
= 3004 3005
imp 65 3006
all 3007
* 0 1
= 3009 51
ind 65
= 2906 0
= 0 668
refl 51
law 3014
subst 3013 51 1 1318 3015
mul0 0
law 3017
subst 3012 1 51 3016 3018
mp 3010 3011 3019
* 20 9
= 3021 0
+ 59 8
+ 69 20
= 3024 0
+ 64 8
* 9 20
= 0 3027
spec 62 0 387
spec 61 8 3029
refl 3005
law 3031
subst 3028 3005 3026 3030 3032
= 3024 45
refl 3023
law 3035
subst 3034 59 64 387 3036
subst 3025 3026 3005 3033 3037
mulS 8 0
law 3039
subst 3022 3023 3005 3038 3040
intro 3041
gen 3042
mp 3008 3020 3043
gen 3044
mp 67 3003 3045
intro 3046
* 9 152
+ 3004 152
= 3048 3049
imp 61 3050
all 3051
* 152 1
+ 3009 1
= 3053 3054
ind 61
* 9 1
= 3057 0
+ 2906 1
= 0 3059
add0 3009
law 3061
refl 3054
law 3063
subst 3060 3054 3009 3062 3064
= 0 2906
refl 3009
law 3067
subst 3066 3009 1 3018 3068
subst 1458 3009 3054 3065 3069
mul0 152
law 3071
subst 3058 1 3054 3070 3072
mp 3055 3056 3073
* 135 9
= 3075 0
+ 58 9
* 135 8
+ 3078 135
= 3079 0
+ 60 9
+ 69 8
+ 3082 135
= 3083 0
+ 60 8
s 3085
+ 3082 20
s 3087
= 3088 0
+ 3023 0
s 3090
+ 3024 8
s 3092
= 3093 0
+ 3023 152
+ 3024 9
= 3096 2333
= 0 3021
refl 3004
law 3099
subst 3098 3004 3023 3040 3100
refl 3095
law 3102
subst 3097 3023 3004 3101 3103
= 0 3096
addS 3023 0
law 3106
subst 3105 3095 3091 3107 3103
subst 3094 3095 3049 3104 3108
= 3088 152
+ 3082 0
+ 2915 8
= 3111 3112
+ 2948 8
+ 3114 0
+ 2956 8
= 3115 3116
all 3117
spec 32 59 387
spec 3118 0 3119
spec 3113 8 3120
refl 3086
law 3122
subst 3110 3085 3090 3121 3123
subst 3089 3091 3049 3109 3124
addS 60 8
law 3126
subst 3084 3086 3049 3125 3127
= 3079 2337
refl 3077
law 3130
subst 3129 58 60 387 3131
subst 3080 3081 3049 3128 3132
mulS 9 0
law 3134
subst 3076 3077 3049 3133 3135
intro 3136
gen 3137
mp 3052 3074 3138
gen 3139
mp 63 3047 3140
intro 3141
* 54 152
= 3143 152
imp 56 3144
all 3145
* 54 1
= 3147 1
ind 56
mul0 54
law 3150
mp 3148 3149 3151
* 54 9
= 3153 0
+ 660 54
= 3155 0
s 1031
+ 660 1
s 3158
= 3159 0
s 55
s 660
= 3162 152
refl 3161
law 3164
subst 3163 55 0 387 3165
= 3159 152
add0 55
law 3168
refl 3157
law 3170
subst 3167 1031 55 3169 3171
subst 3160 3161 152 3166 3172
addS 55 1
law 3174
subst 3156 3157 152 3173 3175
mulS 54 0
law 3177
subst 3154 840 152 3176 3178
intro 3179
gen 3180
mp 3146 3152 3181
mp 57 3142 3182
intro 3183
* 1 152
= 3185 1
imp 52 3186
all 3187
* 1 1
= 3189 1
ind 52
mul0 1
law 3192
mp 3190 3191 3193
* 1 9
= 3195 0
+ 668 1
= 3197 0
add0 51
law 3199
subst 3198 51 1 387 3200
mulS 1 0
law 3202
subst 3196 841 1 3201 3203
intro 3204
gen 3205
mp 3188 3194 3206
mp 53 3184 3207
intro 3208
= 102 28
= 101 20
imp 3210 3211
= 117 11
imp 3213 1264
all 3214
spec 43 20 387
spec 3215 8 3216
spec 3212 0 3217
= 2445 0
spec 17 8 1993
subst 3219 16 11 3220 387
subst 1591 45 11 3221 2488
mp 39 3218 3222
intro 3223
gen 3224
gen 3225
gen 3226
mp 50 3209 3227
intro 3228
+ 20 152
= 3230 2331
imp 3231 40
imp 41 3232
all 3233
= 1335 2
imp 3235 93
ind 41
subst 2830 2 0 1383 387
subst 197 1335 0 3238 2352
intro 3239
mp 3236 3237 3240
= 2440 12
inj 28 11
law 3243
+ 101 9
= 3245 0
subst 3246 2331 12 2992 387
= 0 3245
addS 20 0
law 3249
refl 3230
law 3251
subst 3248 3230 2440 3250 3252
subst 2443 3230 12 3247 3253
mp 3242 3244 3254
mp 39 387 3255
intro 3256
intro 3257
gen 3258
mp 3234 3241 3259
gen 3260
gen 3261
mp 44 3229 3262
intro 3263
+ 101 21
= 3265 0
+ 198 8
= 3267 0
+ 2014 0
+ 2015 0
+ 20 102
= 3270 3271
spec 2621 20 2622
spec 3272 0 3273
= 3267 16
spec 2456 8 2457
refl 22
law 3277
subst 3275 21 2014 3276 3278
subst 3268 3269 34 3274 3279
= 0 3267
+ 198 0
+ 101 28
= 3282 3283
= 2758 2664
all 3285
spec 26 20 387
spec 3286 8 3287
spec 3284 0 3288
subst 3281 22 23 3289 3278
subst 3266 22 34 3280 3290
gen 3291
gen 3292
gen 3293
mp 38 3264 3294
intro 3295
+ 20 16
= 0 597
spec 3286 0 3287
spec 2620 8 3299
refl 29
law 3301
subst 3298 29 3297 3300 3302
= 3265 102
refl 23
law 3305
subst 3304 11 16 2361 3306
subst 3266 3297 29 3303 3307
subst 3268 23 29 3308 3289
gen 3309
gen 3310
gen 3311
mp 33 3296 3312
intro 3313
+ 21 152
+ 20 2331
= 3315 3316
imp 24 3317
all 3318
+ 11 1
+ 8 2
= 3320 3321
ind 24
+ 21 1
= 3324 0
= 21 28
= 0 1335
refl 2
law 3328
subst 3327 2 0 1383 3329
refl 11
law 3331
subst 3326 0 2 3330 3332
add0 11
law 3334
subst 3325 11 3321 3333 3335
mp 3322 3323 3336
+ 198 9
= 3338 0
s 22
s 3267
= 3341 0
s 23
s 3265
= 3344 0
+ 20 12
+ 101 649
= 3347 102
= 0 2345
subst 3349 2331 12 2992 2409
refl 3346
law 3351
subst 3348 12 2331 3350 3352
= 0 3347
addS 20 11
law 3355
subst 3354 3346 3343 3356 3352
subst 3345 3346 3316 3353 3357
= 3341 152
refl 3340
law 3360
subst 3359 22 23 387 3361
subst 3342 3343 3316 3358 3362
addS 21 0
law 3364
subst 3339 3340 3316 3363 3365
intro 3366
gen 3367
mp 3319 3337 3368
gen 3369
gen 3370
mp 27 3314 3371
intro 3372
+ 152 8
= 2331 3374
imp 17 3375
all 3376
= 2 5
ind 17
= 0 1329
refl 5
law 3381
subst 3380 5 0 1977 3382
subst 2828 0 5 3383 1383
mp 3378 3379 3384
= 649 0
s 16
+ 9 20
= 0 3388
spec 14 0 387
spec 13 8 3390
refl 3374
law 3392
subst 3389 3374 3387 3391 3393
= 649 152
refl 12
law 3396
subst 3395 11 16 387 3397
subst 3386 3387 3374 3394 3398
subst 2346 12 3374 3399 2992
intro 3400
gen 3401
mp 3377 3385 3402
gen 3403
mp 19 3373 3404
intro 3405
+ 9 152
s 2331
= 3407 3408
imp 13 3409
all 3410
+ 152 1
= 3412 1998
ind 13
+ 9 1
= 3415 0
subst 2298 0 2 3330 2320
add0 152
law 3418
subst 3416 152 1998 3417 3419
mp 3413 3414 3420
+ 135 9
= 3422 0
s 10
s 2347
= 3425 0
s 12
s 649
= 3428 152
refl 3427
law 3430
subst 3429 12 2331 3350 3431
= 3425 152
refl 3424
law 3434
subst 3433 10 12 387 3435
subst 3426 3427 3408 3432 3436
addS 9 0
law 3438
subst 3423 3424 3408 3437 3439
intro 3440
gen 3441
mp 3411 3421 3442
gen 3443
mp 15 3406 3444
intro 3445
+ 1 152
= 3447 152
imp 6 3448
all 3449
ind 6
mp 914 3451 1343
+ 1 9
= 3453 0
s 5
s 1329
= 3456 152
refl 3455
law 3458
subst 3457 5 0 387 3459
addS 1 0
law 3461
subst 3454 3455 152 3460 3462
intro 3463
gen 3464
mp 3450 3452 3465
mp 7 3446 3466
intro 3467
gen 1383
mp 4 3468 3469"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 7 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → False) → ((((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((n3 = (n0 + n4)) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = 0))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → False) → (((∃ n4 : Nat, ((n1 + n4) = n3)) → False) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (n3 = (n0 + n4))))))))))) :=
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
