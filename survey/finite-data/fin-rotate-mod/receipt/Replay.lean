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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
+ 4 10
= 3 11
imp 12 6
all 13
imp 14 6
imp 9 15
all 16
all 17
all 18
= 3 10
imp 20 6
all 21
imp 22 6
+ 4 0
s 24
+ 25 2
= 26 11
imp 27 6
all 28
imp 29 6
imp 23 30
all 31
all 32
all 33
+ 10 2
+ 10 0
= 35 36
imp 37 6
all 38
imp 39 6
all 40
all 41
+ 4 2
= 43 0
s 10
+ 45 2
v n4
+ 47 4
= 46 48
imp 49 6
all 50
imp 51 6
imp 52 9
imp 44 53
all 54
all 55
all 56
all 57
= 36 35
= 0 2
imp 59 60
all 61
all 62
all 63
= 3 45
imp 65 6
all 66
imp 67 6
+ 0 2
= 69 10
imp 70 6
all 71
imp 72 6
imp 68 73
all 74
all 75
= 35 0
imp 77 6
all 78
imp 79 6
= 2 0
imp 80 81
imp 68 82
all 83
all 84
s 1
+ 86 2
= 87 45
imp 88 6
all 89
imp 90 6
imp 23 91
all 92
all 93
= 3 1
imp 95 6
all 96
imp 97 6
all 98
imp 99 6
imp 94 100
imp 101 6
imp 102 6
imp 85 103
imp 104 6
imp 105 6
imp 76 106
imp 107 6
imp 108 6
imp 64 109
imp 110 6
imp 111 6
imp 58 112
imp 113 6
imp 114 6
imp 42 115
imp 116 6
imp 117 6
imp 34 118
imp 119 6
imp 120 6
imp 19 121
imp 122 6
z
= 10 124
imp 125 81
s 124
+ 127 2
= 128 4
imp 129 6
all 130
imp 131 6
* 4 2
+ 133 0
= 134 10
imp 135 6
all 136
imp 137 6
imp 138 6
imp 9 139
imp 140 6
imp 132 141
imp 142 6
imp 126 143
imp 144 6
= 46 4
imp 146 6
all 147
imp 148 6
imp 149 81
imp 145 150
all 151
all 152
all 153
= 0 124
imp 155 81
= 128 10
imp 157 6
all 158
imp 159 6
* 10 2
+ 161 0
= 162 10
imp 163 6
all 164
imp 165 6
imp 166 6
imp 23 167
imp 168 6
imp 160 169
imp 170 6
imp 156 171
imp 172 6
= 2 124
imp 160 174
imp 173 175
all 176
all 177
= 2 36
imp 125 179
= 134 11
imp 181 6
all 182
imp 183 6
imp 184 6
imp 9 185
imp 186 6
imp 132 187
imp 188 6
imp 180 189
imp 190 6
imp 191 150
all 192
all 193
all 194
imp 155 174
= 162 124
imp 197 6
all 198
imp 199 6
imp 200 6
imp 23 201
imp 202 6
imp 160 203
imp 204 6
imp 196 205
imp 206 6
imp 207 174
all 208
all 209
imp 210 6
imp 195 211
imp 212 6
imp 213 6
imp 178 214
imp 215 6
imp 216 6
imp 154 217
imp 218 6
imp 219 6
imp 123 220
imp 221 6"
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
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
= 11 8
bot
imp 85 86
all 87
imp 88 86
all 89
= 5 8
imp 91 86
all 92
imp 93 86
all 94
= 8 0
= 28 8
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 0
= 105 20
imp 106 86
all 107
imp 108 86
= 105 8
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 0
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 20
+ 125 0
+ 104 8
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 20
+ 138 0
* 104 8
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
s 20
+ 151 0
= 152 9
imp 153 86
all 154
imp 155 86
imp 100 156
all 157
all 158
= 10 8
imp 160 86
all 161
imp 162 86
imp 163 86
all 164
= 152 8
imp 166 86
all 167
imp 168 86
imp 96 86
imp 169 170
all 171
all 172
= 0 1
imp 174 86
s 0
= 8 176
imp 177 86
all 178
imp 179 86
imp 175 180
all 181
imp 100 86
= 11 20
imp 184 86
all 185
imp 186 86
imp 183 187
all 188
all 189
imp 170 169
imp 100 191
all 192
all 193
imp 187 96
imp 100 195
all 196
all 197
= 10 20
imp 199 86
all 200
imp 201 86
imp 183 202
all 203
all 204
= 104 8
= 20 0
+ 104 20
= 208 11
imp 207 209
imp 206 210
all 211
all 212
all 213
all 214
+ 54 0
= 176 216
all 217
* 1 20
+ 219 0
= 8 220
imp 96 221
all 222
all 223
all 224
v n6
v n5
+ 226 227
= 228 20
+ 119 104
= 230 8
* 226 0
+ 232 119
* 227 0
+ 234 104
+ 233 235
+ 73 8
= 236 237
imp 231 238
imp 229 239
all 240
all 241
all 242
all 243
all 244
all 245
all 246
imp 169 86
imp 248 187
all 249
all 250
= 216 8
imp 252 86
all 253
imp 254 86
imp 255 180
all 256
s 119
+ 258 0
s 227
= 259 260
imp 261 86
all 262
imp 263 86
* 258 8
+ 265 104
= 266 227
* 258 0
+ 268 20
= 269 227
imp 270 187
imp 267 271
imp 264 272
all 273
all 274
all 275
all 276
all 277
all 278
s 104
+ 280 0
= 281 227
imp 282 86
all 283
imp 284 86
* 119 104
+ 286 20
= 287 227
imp 288 86
imp 285 289
imp 290 86
= 10 227
imp 292 86
all 293
imp 294 86
* 119 8
+ 296 0
= 297 227
imp 298 86
imp 295 299
imp 300 86
imp 207 86
imp 206 302
imp 303 86
imp 301 304
imp 291 305
all 306
all 307
all 308
all 309
all 310
all 311
= 20 1
= 8 104
imp 313 314
= 216 104
imp 316 86
all 317
imp 318 86
= 152 104
imp 320 86
all 321
imp 322 86
* 104 0
+ 324 20
= 325 119
imp 326 86
all 327
imp 328 86
imp 329 86
imp 323 330
imp 331 86
imp 319 332
imp 333 86
imp 315 334
imp 335 86
= 0 104
imp 313 337
= 10 104
imp 339 86
all 340
imp 341 86
+ 324 8
= 343 119
imp 344 86
all 345
imp 346 86
imp 347 86
imp 342 348
imp 349 86
imp 319 350
imp 351 86
imp 338 352
imp 353 86
imp 354 96
imp 336 355
all 356
all 357
all 358
all 359
= 0 8
imp 313 361
= 343 20
imp 363 86
all 364
imp 365 86
imp 366 86
imp 342 367
imp 368 86
imp 319 369
imp 370 86
imp 362 371
imp 372 86
imp 323 361
imp 373 374
all 375
all 376
all 377
= 8 1
imp 379 361
= 216 20
imp 381 86
all 382
imp 383 86
= 237 20
imp 385 86
all 386
imp 387 86
imp 388 86
imp 202 389
imp 390 86
imp 384 391
imp 392 86
imp 380 393
imp 394 86
imp 384 174
imp 395 396
all 397
all 398
= 0 21
imp 313 400
= 343 208
imp 402 86
all 403
imp 404 86
imp 405 86
imp 342 406
imp 407 86
imp 319 408
imp 409 86
imp 401 410
imp 411 86
imp 412 374
all 413
all 414
all 415
imp 379 174
= 237 1
imp 418 86
all 419
imp 420 86
imp 421 86
imp 202 422
imp 423 86
imp 384 424
imp 425 86
imp 417 426
imp 427 86
imp 428 174
all 429
all 430
imp 431 86
imp 416 432
imp 433 86
imp 434 86
imp 399 435
imp 436 86
imp 437 86
imp 378 438
imp 439 86
= 10 208
imp 441 86
all 442
imp 443 86
imp 342 444
all 445
all 446
all 447
s 127
+ 449 0
= 450 208
imp 451 86
all 452
imp 453 86
imp 202 454
all 455
all 456
all 457
= 28 21
imp 459 86
all 460
imp 461 86
all 462
all 463
= 152 230
imp 465 86
all 466
imp 467 86
imp 468 342
imp 110 469
all 470
all 471
all 472
all 473
= 21 28
imp 475 96
all 476
all 477
all 478
= 10 151
imp 480 86
all 481
imp 482 86
imp 483 187
all 484
all 485
imp 100 361
imp 483 487
all 488
all 489
s 9
+ 491 0
= 492 151
imp 493 86
all 494
imp 495 86
imp 202 496
all 497
all 498
= 10 9
imp 500 86
all 501
imp 502 86
all 503
imp 504 86
imp 499 505
imp 506 86
imp 507 86
imp 490 508
imp 509 86
imp 510 86
imp 486 511
imp 512 86
imp 513 86
imp 479 514
imp 515 86
imp 516 86
imp 474 517
imp 518 86
imp 519 86
imp 464 520
imp 521 86
imp 522 86
imp 458 523
imp 524 86
imp 525 86
imp 448 526
imp 527 86
hyp
+ 208 0
= 530 8
imp 531 86
all 532
imp 533 86
imp 534 86
+ 230 0
= 536 8
imp 537 86
all 538
imp 539 86
imp 540 86
= 10 230
imp 542 86
all 543
imp 544 86
imp 541 545
spec 204 21 529
spec 546 0 547
= 450 127
imp 549 86
all 550
imp 551 86
spec 164 28 529
+ 9 208
+ 554 0
= 555 127
imp 556 86
all 557
imp 558 86
= 450 554
imp 560 86
all 561
imp 562 86
s 125
+ 564 0
+ 151 230
= 565 566
imp 567 86
all 568
imp 569 86
+ 566 0
= 571 8
imp 572 86
all 573
imp 574 86
= 565 8
imp 576 86
all 577
imp 578 86
imp 575 579
imp 570 580
+ 227 104
s 582
+ 583 0
= 584 20
imp 585 86
all 586
imp 587 86
= 584 8
imp 589 86
all 590
imp 591 86
imp 100 592
imp 588 593
all 594
+ 176 21
s 28
spec 117 597 529
spec 595 596 598
spec 581 28 599
+ 597 8
= 601 596
spec 561 8 529
+ 449 20
= 604 0
* 54 8
* 54 20
+ 607 54
+ 606 608
+ 58 609
= 0 554
= 554 0
* 1 8
+ 219 54
+ 613 614
+ 58 615
+ 607 1
+ 606 617
+ 51 618
+ 616 619
+ 615 618
= 621 609
+ 54 1
= 623 54
* 1 104
+ 625 54
+ 219 626
* 54 104
+ 628 1
+ 607 629
+ 627 630
+ 628 54
+ 607 632
= 631 633
+ 58 627
+ 51 630
+ 635 636
+ 58 633
= 637 638
imp 634 639
imp 624 640
* 1 119
+ 642 54
+ 625 643
* 54 119
+ 645 1
+ 628 646
+ 644 647
= 648 8
+ 58 644
+ 51 647
+ 650 651
+ 58 8
= 652 653
imp 649 654
imp 624 655
all 656
= 623 20
* 1 227
+ 659 54
+ 642 660
* 54 227
+ 662 1
+ 645 663
+ 661 664
= 665 8
+ 58 661
+ 51 664
+ 667 668
= 669 237
imp 666 670
imp 658 671
all 672
all 673
* 1 226
+ 675 54
+ 659 676
+ 677 104
= 678 8
+ 58 677
+ 51 104
+ 680 681
= 682 237
imp 679 683
imp 658 684
all 685
all 686
all 687
+ 58 119
+ 689 681
= 690 237
imp 231 691
imp 658 692
all 693
all 694
all 695
all 696
+ 54 227
= 698 20
+ 689 235
= 700 237
imp 231 701
imp 699 702
all 703
all 704
all 705
all 706
all 707
spec 246 54 529
spec 708 1 709
spec 697 615 710
spec 688 618 711
spec 674 54 712
spec 657 609 713
spec 641 0 714
spec 3 54 529
mp 624 715 716
+ 614 617
= 718 608
+ 1 54
= 720 54
+ 626 629
= 722 632
+ 51 626
+ 58 629
+ 724 725
+ 58 632
= 726 727
imp 723 728
imp 721 729
+ 643 646
= 731 8
+ 51 643
+ 58 646
+ 733 734
= 735 653
imp 732 736
imp 721 737
all 738
= 720 20
+ 660 663
= 741 8
+ 51 660
+ 58 663
+ 743 744
= 745 237
imp 742 746
imp 740 747
all 748
all 749
+ 676 104
= 751 8
+ 51 676
+ 58 104
+ 753 754
= 755 237
imp 752 756
imp 740 757
all 758
all 759
all 760
+ 51 119
+ 762 754
= 763 237
imp 231 764
imp 740 765
all 766
all 767
all 768
all 769
+ 1 227
= 771 20
+ 762 235
= 773 237
imp 231 774
imp 772 775
all 776
all 777
all 778
all 779
all 780
spec 246 1 529
spec 781 54 782
spec 770 614 783
spec 761 617 784
spec 750 54 785
spec 739 608 786
spec 730 8 787
spec 6 54 529
mp 721 788 789
+ 51 54
+ 58 1
+ 791 792
+ 58 54
= 793 794
imp 624 795
imp 721 796
= 623 8
= 793 653
imp 798 799
imp 721 800
all 801
= 793 237
imp 798 803
imp 740 804
all 805
all 806
+ 54 104
= 808 8
+ 791 754
= 810 237
imp 809 811
imp 740 812
all 813
all 814
all 815
spec 770 54 783
spec 816 1 817
spec 807 54 818
spec 802 54 819
spec 797 20 820
mp 721 821 789
mp 624 822 716
mp 719 790 823
mp 622 717 824
= 21 619
= 176 616
+ 606 627
= 9 828
= 208 0
+ 828 0
= 554 831
imp 830 832
imp 829 833
= 151 8
= 230 0
= 566 11
imp 836 837
imp 835 838
all 839
= 280 8
+ 280 20
= 842 11
imp 207 843
imp 841 844
all 845
all 846
spec 214 176 529
spec 847 21 848
spec 840 616 849
spec 834 619 850
= 9 0
+ 54 8
= 853 0
+ 51 615
+ 219 1
+ 613 856
+ 58 857
+ 855 858
+ 615 857
= 860 615
+ 625 1
+ 219 862
+ 627 863
= 864 627
+ 51 627
+ 58 863
+ 866 867
= 868 635
imp 865 869
imp 721 870
+ 642 1
+ 625 872
+ 644 873
= 874 8
+ 51 644
+ 58 873
+ 876 877
= 878 653
imp 875 879
imp 721 880
all 881
+ 659 1
+ 642 883
+ 661 884
= 885 8
+ 51 661
+ 58 884
+ 887 888
= 889 237
imp 886 890
imp 740 891
all 892
all 893
+ 51 677
+ 895 754
= 896 237
imp 679 897
imp 740 898
all 899
all 900
all 901
spec 770 615 783
spec 902 857 903
spec 894 54 904
spec 882 615 905
spec 871 0 906
mp 721 907 789
+ 614 856
= 909 614
+ 1 1
= 911 1
+ 626 862
= 913 626
+ 51 862
+ 724 915
= 916 724
imp 914 917
imp 912 918
+ 643 872
= 920 8
+ 51 872
+ 733 922
+ 51 8
= 923 924
imp 921 925
imp 912 926
all 927
= 911 20
+ 660 883
= 930 8
+ 51 883
+ 743 932
= 933 237
imp 931 934
imp 929 935
all 936
all 937
+ 753 681
= 939 237
imp 752 940
imp 929 941
all 942
all 943
all 944
+ 762 681
= 946 237
imp 231 947
imp 929 948
all 949
all 950
all 951
all 952
spec 781 1 782
spec 953 614 954
spec 945 856 955
spec 938 1 956
spec 928 614 957
spec 919 8 958
spec 3 1 529
mp 912 959 960
+ 51 1
+ 791 962
= 963 791
imp 624 964
imp 912 965
= 963 924
imp 798 967
imp 912 968
all 969
= 963 237
imp 798 971
imp 929 972
all 973
all 974
+ 791 681
= 976 237
imp 809 977
imp 929 978
all 979
all 980
all 981
spec 953 54 954
spec 982 1 983
spec 975 1 984
spec 970 54 985
spec 966 20 986
mp 912 987 960
mp 624 988 716
mp 910 961 989
mp 861 908 990
= 0 858
= 54 855
+ 613 627
= 54 994
+ 994 0
= 853 996
imp 96 997
imp 995 998
= 54 8
+ 54 20
= 1001 11
imp 207 1002
imp 1000 1003
all 1004
all 1005
spec 214 54 529
spec 1006 0 1007
spec 1005 855 1008
spec 999 858 1009
= 54 615
= 54 0
+ 613 0
= 54 1013
imp 1012 1014
spec 224 0 529
spec 223 54 1016
spec 1015 615 1017
= 54 614
= 54 220
imp 1012 1020
+ 625 0
= 8 1022
imp 96 1023
all 1024
spec 224 8 529
spec 1025 54 1026
spec 1021 614 1027
= 54 54
= 54 1022
imp 1012 1030
+ 642 0
= 8 1032
imp 96 1033
all 1034
spec 224 20 529
spec 1035 54 1036
spec 1031 54 1037
refl 54
law 1039
mp 1029 1038 1040
mp 1019 1028 1041
mp 1011 1018 1042
mp 993 1010 1043
+ 606 863
= 0 1045
= 1045 0
add0 0
law 1048
+ 0 857
+ 8 863
= 1051 11
= 863 0
add0 1
law 1054
+ 1 856
+ 1 862
= 1057 5
= 862 0
= 862 2
spec 52 20 529
refl 856
law 1062
subst 1060 219 1 1061 1063
subst 1059 911 1 1055 1064
refl 1056
law 1066
subst 1058 856 1 1065 1067
+ 0 862
= 863 1069
spec 52 8 529
refl 857
law 1072
subst 1070 613 1 1071 1073
subst 1053 1056 911 1068 1074
subst 1053 911 1 1055 1075
refl 1050
law 1077
subst 1052 857 1 1076 1078
+ 0 863
= 1045 1080
spec 59 0 529
refl 858
law 1083
subst 1081 58 0 1082 1084
subst 1047 1050 2 1079 1085
subst 1047 2 0 1049 1086
subst 1046 858 0 1087 1084
mp 992 1044 1088
subst 854 859 616 991 1089
spec 217 0 529
subst 852 216 616 1090 1091
mp 827 851 1092
+ 613 617
+ 51 1094
+ 606 856
+ 51 1096
+ 1095 1097
+ 1094 1096
= 1099 618
+ 219 629
+ 607 862
+ 1101 1102
= 1103 630
+ 51 1101
+ 51 1102
+ 1105 1106
= 1107 636
imp 1104 1108
imp 912 1109
+ 625 646
+ 628 872
+ 1111 1112
= 1113 8
+ 51 1111
+ 51 1112
+ 1115 1116
= 1117 924
imp 1114 1118
imp 912 1119
all 1120
+ 642 663
+ 645 883
+ 1122 1123
= 1124 8
+ 51 1122
+ 51 1123
+ 1126 1127
= 1128 237
imp 1125 1129
imp 929 1130
all 1131
all 1132
* 54 226
+ 1134 1
+ 659 1135
+ 1136 104
= 1137 8
+ 51 1136
+ 1139 681
= 1140 237
imp 1138 1141
imp 929 1142
all 1143
all 1144
all 1145
spec 953 1094 954
spec 1146 1096 1147
spec 1133 1 1148
spec 1121 618 1149
spec 1110 0 1150
mp 912 1151 960
+ 617 856
= 1153 617
+ 629 862
= 1155 629
+ 51 629
+ 58 862
+ 1157 1158
= 1159 725
imp 1156 1160
imp 721 1161
+ 646 872
= 1163 8
+ 51 646
+ 58 872
+ 1165 1166
= 1167 653
imp 1164 1168
imp 721 1169
all 1170
+ 663 883
= 1172 8
+ 51 663
+ 58 883
+ 1174 1175
= 1176 237
imp 1173 1177
imp 740 1178
all 1179
all 1180
+ 1135 104
= 1182 8
+ 51 1135
+ 1184 754
= 1185 237
imp 1183 1186
imp 740 1187
all 1188
all 1189
all 1190
spec 770 617 783
spec 1191 856 1192
spec 1181 54 1193
spec 1171 617 1194
spec 1162 8 1195
mp 721 1196 789
+ 792 962
= 1198 792
imp 912 1199
imp 624 1200
= 911 8
= 1198 653
imp 1202 1203
imp 624 1204
all 1205
= 1198 237
imp 1202 1207
imp 658 1208
all 1209
all 1210
+ 1 104
= 1212 8
+ 792 681
= 1214 237
imp 1213 1215
imp 658 1216
all 1217
all 1218
all 1219
spec 697 1 710
spec 1220 1 1221
spec 1211 54 1222
spec 1206 1 1223
spec 1201 20 1224
mp 624 1225 716
mp 912 1226 960
mp 1154 1197 1227
mp 1100 1152 1228
= 8 1097
= 20 1095
+ 613 1101
= 104 1232
+ 1232 0
= 208 1234
imp 207 1235
imp 1233 1236
= 119 8
= 104 0
= 230 11
imp 1239 1240
imp 1238 1241
all 1242
= 227 8
+ 227 20
= 1245 11
imp 207 1246
imp 1244 1247
all 1248
all 1249
spec 214 20 529
spec 1250 8 1251
spec 1243 1095 1252
spec 1237 1097 1253
= 0 1232
= 1232 0
+ 1 20
spec 6 20 529
+ 1 1094
+ 1 1101
= 1260 5
= 1101 0
+ 1 617
+ 1 629
= 1264 5
= 629 0
+ 20 1
add0 20
law 1268
= 629 2
spec 59 20 529
refl 617
law 1272
subst 1270 607 20 1271 1273
subst 1266 1267 20 1269 1274
refl 1263
law 1276
subst 1265 617 20 1275 1277
+ 0 629
= 1101 1279
refl 1094
law 1281
subst 1280 613 1 1071 1282
subst 1262 1263 1257 1278 1283
subst 1262 1257 20 1258 1284
refl 1259
law 1286
subst 1261 1094 20 1285 1287
+ 0 1101
= 1232 1289
spec 52 0 529
refl 1095
law 1292
subst 1290 51 1 1291 1293
subst 1256 1259 1257 1288 1294
subst 1256 1257 20 1258 1295
subst 1255 1095 20 1296 1293
mp 1231 1254 1297
+ 613 1102
= 0 1299
= 1299 0
+ 1 8
spec 6 8 529
+ 1 1096
+ 1 1102
= 1305 5
= 1102 0
+ 8 1
add0 8
law 1309
+ 8 856
+ 20 862
= 1312 28
refl 1311
law 1314
subst 1313 856 1 1065 1315
= 1102 1069
spec 59 8 529
refl 1096
law 1319
subst 1317 606 8 1318 1320
subst 1307 1311 1308 1316 1321
subst 1307 1308 8 1310 1322
refl 1304
law 1324
subst 1306 1096 8 1323 1325
+ 0 1102
= 1299 1327
refl 1097
law 1329
subst 1328 51 1 1291 1330
subst 1301 1304 1302 1326 1331
subst 1301 1302 8 1303 1332
subst 1300 1097 8 1333 1330
mp 1230 1298 1334
subst 830 1098 619 1229 1335
mp 826 1093 1336
subst 612 620 610 825 1337
refl 596
law 1339
subst 611 596 610 1338 1340
+ 613 608
+ 58 1342
+ 1343 1097
+ 1342 1096
= 1345 609
+ 219 632
+ 1347 1102
= 1348 633
+ 58 1347
+ 1350 1106
= 1351 638
imp 1349 1352
imp 624 1353
+ 645 54
+ 625 1355
+ 1356 1112
= 1357 8
+ 58 1356
+ 1359 1116
= 1360 653
imp 1358 1361
imp 624 1362
all 1363
+ 662 54
+ 642 1365
+ 1366 1123
= 1367 8
+ 58 1366
+ 1369 1127
= 1370 237
imp 1368 1371
imp 658 1372
all 1373
all 1374
+ 1134 54
+ 659 1376
+ 1377 104
= 1378 8
+ 58 1377
+ 1380 681
= 1381 237
imp 1379 1382
imp 658 1383
all 1384
all 1385
all 1386
spec 697 1342 710
spec 1387 1096 1388
spec 1375 54 1389
spec 1364 609 1390
spec 1354 0 1391
mp 624 1392 716
+ 608 856
= 1394 608
+ 632 862
= 1396 632
+ 51 632
+ 1398 1158
= 1399 727
imp 1397 1400
imp 721 1401
+ 1355 872
= 1403 8
+ 51 1355
+ 1405 1166
= 1406 653
imp 1404 1407
imp 721 1408
all 1409
+ 1365 883
= 1411 8
+ 51 1365
+ 1413 1175
= 1414 237
imp 1412 1415
imp 740 1416
all 1417
all 1418
+ 1376 104
= 1420 8
+ 51 1376
+ 1422 754
= 1423 237
imp 1421 1424
imp 740 1425
all 1426
all 1427
all 1428
spec 770 608 783
spec 1429 856 1430
spec 1419 54 1431
spec 1410 608 1432
spec 1402 8 1433
mp 721 1434 789
+ 794 962
= 1436 794
imp 624 1437
imp 624 1438
= 1436 653
imp 798 1440
imp 624 1441
all 1442
= 1436 237
imp 798 1444
imp 658 1445
all 1446
all 1447
+ 794 681
= 1449 237
imp 809 1450
imp 658 1451
all 1452
all 1453
all 1454
spec 697 54 710
spec 1455 1 1456
spec 1448 54 1457
spec 1443 54 1458
spec 1439 20 1459
mp 624 1460 716
mp 624 1461 716
mp 1395 1435 1462
mp 1346 1393 1463
= 597 1343
+ 606 1347
= 449 1466
+ 1466 0
= 604 1468
imp 207 1469
imp 1467 1470
= 564 8
+ 564 104
= 1473 11
imp 1239 1474
imp 1472 1475
all 1476
= 583 8
+ 583 20
= 1479 11
imp 207 1480
imp 1478 1481
all 1482
all 1483
spec 214 597 529
spec 1484 8 1485
spec 1477 1343 1486
spec 1471 1097 1487
= 449 0
+ 54 28
+ 54 127
= 1491 0
+ 58 1094
+ 855 1493
+ 615 1094
= 1495 1342
+ 627 1101
= 1497 1347
+ 58 1101
+ 866 1499
= 1500 1350
imp 1498 1501
imp 721 1502
+ 644 1111
= 1504 8
+ 58 1111
+ 876 1506
= 1507 653
imp 1505 1508
imp 721 1509
all 1510
+ 661 1122
= 1512 8
+ 58 1122
+ 887 1514
= 1515 237
imp 1513 1516
imp 740 1517
all 1518
all 1519
spec 902 1094 903
spec 1520 54 1521
spec 1511 1342 1522
spec 1503 0 1523
mp 721 1524 789
+ 724 1157
= 1526 1398
imp 723 1527
imp 912 1528
+ 733 1165
= 1530 924
imp 732 1531
imp 912 1532
all 1533
+ 743 1174
= 1535 237
imp 742 1536
imp 929 1537
all 1538
all 1539
spec 945 617 955
spec 1540 1 1541
spec 1534 608 1542
spec 1529 8 1543
mp 912 1544 960
mp 719 1545 823
mp 1496 1525 1546
= 28 1493
= 127 0
= 1491 996
imp 1549 1550
imp 995 1551
= 125 0
+ 54 125
= 1554 11
imp 1553 1555
imp 1000 1556
all 1557
spec 1006 28 1007
spec 1558 855 1559
spec 1552 1493 1560
mp 993 1561 1043
+ 1095 858
+ 1094 857
= 1564 1094
+ 1101 863
= 1566 1101
+ 1105 867
= 1568 1499
imp 1567 1569
imp 721 1570
+ 1111 873
= 1572 8
+ 1115 877
= 1574 653
imp 1573 1575
imp 721 1576
all 1577
+ 1122 884
= 1579 8
+ 1126 888
= 1581 237
imp 1580 1582
imp 740 1583
all 1584
all 1585
+ 1139 754
= 1587 237
imp 1138 1588
imp 740 1589
all 1590
all 1591
all 1592
spec 770 1094 783
spec 1593 857 1594
spec 1586 54 1595
spec 1578 1094 1596
spec 1571 0 1597
mp 721 1598 789
+ 1157 915
= 1600 1157
imp 1156 1601
imp 912 1602
+ 1165 922
= 1604 924
imp 1164 1605
imp 912 1606
all 1607
+ 1174 932
= 1609 237
imp 1173 1610
imp 929 1611
all 1612
all 1613
+ 1184 681
= 1615 237
imp 1183 1616
imp 929 1617
all 1618
all 1619
all 1620
spec 953 617 954
spec 1621 856 1622
spec 1614 1 1623
spec 1608 617 1624
spec 1603 8 1625
mp 912 1626 960
mp 1154 1627 1227
mp 1565 1599 1628
= 127 1234
imp 96 1630
imp 1233 1631
= 125 11
imp 207 1633
imp 1238 1634
all 1635
spec 1250 0 1251
spec 1636 1095 1637
spec 1632 858 1638
mp 1231 1639 1297
mp 992 1640 1088
subst 1549 1563 1493 1629 1641
mp 1548 1562 1642
subst 1492 1494 1343 1547 1643
spec 217 28 529
subst 1489 1490 1343 1644 1645
mp 1465 1488 1646
mp 1230 1647 1334
subst 605 1344 610 1464 1648
subst 605 610 596 1341 1649
mp 602 603 1650
intro 1651
mp 563 600 1652
= 152 119
imp 1654 86
all 1655
imp 1656 86
+ 119 8
= 571 1658
imp 1659 86
all 1660
imp 1661 86
imp 540 1662
imp 1657 1663
+ 842 0
+ 227 8
= 1665 1666
imp 1667 86
all 1668
imp 1669 86
imp 100 1670
imp 285 1671
all 1672
= 259 104
imp 1674 86
all 1675
imp 1676 86
+ 258 20
+ 1678 0
= 1679 127
imp 1680 86
all 1681
imp 1682 86
imp 100 1683
imp 1677 1684
all 1685
all 1686
spec 136 176 529
spec 1687 20 1688
spec 1673 21 1689
spec 1664 0 1690
mp 342 1691 529
mp 534 1692 529
mp 559 1653 1693
mp 552 553 1694
intro 1695
mp 535 548 1696
intro 1697
gen 1698
gen 1699
gen 1700
mp 448 529 1701
= 530 127
imp 1703 86
all 1704
imp 1705 86
imp 1706 86
spec 546 28 547
+ 20 127
s 1709
+ 1710 0
= 1711 1709
imp 1712 86
all 1713
imp 1714 86
spec 164 34 529
= 555 1709
imp 1717 86
all 1718
imp 1719 86
= 1711 554
imp 1721 86
all 1722
imp 1723 86
+ 104 125
s 1725
+ 1726 0
= 1727 566
imp 1728 86
all 1729
imp 1730 86
= 1727 8
imp 1732 86
all 1733
imp 1734 86
imp 575 1735
imp 1731 1736
+ 119 582
s 1738
+ 1739 0
= 1740 20
imp 1741 86
all 1742
imp 1743 86
= 1740 8
imp 1745 86
all 1746
imp 1747 86
imp 100 1748
imp 1744 1749
all 1750
s 34
spec 117 1752 529
spec 1751 596 1753
spec 1737 34 1754
+ 1752 1
= 1756 596
spec 1722 1 529
+ 1710 1
= 1759 0
+ 51 857
+ 610 1761
+ 609 857
= 1763 609
+ 633 863
= 1765 633
+ 51 863
+ 638 1767
= 1768 638
imp 1766 1769
imp 624 1770
+ 628 1355
+ 1772 873
= 1773 8
+ 58 1772
+ 51 873
+ 1775 1776
= 1777 653
imp 1774 1778
imp 624 1779
all 1780
+ 645 1365
+ 1782 884
= 1783 8
+ 58 1782
+ 51 884
+ 1785 1786
= 1787 237
imp 1784 1788
imp 658 1789
all 1790
all 1791
+ 662 1376
+ 1793 104
= 1794 8
+ 58 1793
+ 1796 681
= 1797 237
imp 1795 1798
imp 658 1799
all 1800
all 1801
all 1802
spec 697 609 710
spec 1803 857 1804
spec 1792 54 1805
spec 1781 609 1806
spec 1771 0 1807
mp 624 1808 716
+ 727 915
= 1810 727
imp 1397 1811
imp 624 1812
+ 58 1355
+ 1814 922
= 1815 653
imp 1404 1816
imp 624 1817
all 1818
+ 58 1365
+ 1820 932
= 1821 237
imp 1412 1822
imp 658 1823
all 1824
all 1825
+ 58 1376
+ 1827 681
= 1828 237
imp 1421 1829
imp 658 1830
all 1831
all 1832
all 1833
spec 697 608 710
spec 1834 856 1835
spec 1826 54 1836
spec 1819 608 1837
spec 1813 8 1838
mp 624 1839 716
mp 1395 1840 1462
mp 1764 1809 1841
= 1 1761
= 1752 610
+ 606 633
= 1710 1845
= 1 0
+ 1845 0
= 1759 1848
imp 1847 1849
imp 1846 1850
= 1726 8
+ 1726 1
= 1853 11
imp 1847 1854
imp 1852 1855
all 1856
= 1739 8
+ 1739 20
= 1859 11
imp 207 1860
imp 1858 1861
all 1862
all 1863
spec 214 1752 529
spec 1864 1 1865
spec 1857 610 1866
spec 1851 1761 1867
= 1710 0
+ 54 34
+ 54 1709
= 1871 0
+ 58 618
+ 855 1873
+ 58 630
+ 866 1875
= 1876 638
imp 634 1877
imp 721 1878
+ 58 647
+ 876 1880
= 1881 653
imp 649 1882
imp 721 1883
all 1884
+ 58 664
+ 887 1886
= 1887 237
imp 666 1888
imp 740 1889
all 1890
all 1891
spec 902 618 903
spec 1892 54 1893
spec 1885 609 1894
spec 1879 0 1895
mp 721 1896 789
mp 622 1897 824
= 34 1873
= 1709 0
= 1871 996
imp 1900 1901
imp 995 1902
= 1725 0
+ 54 1725
= 1905 11
imp 1904 1906
imp 1000 1907
all 1908
spec 1006 34 1007
spec 1909 855 1910
spec 1903 1873 1911
mp 993 1912 1043
+ 1097 1493
+ 1096 1094
= 1915 618
+ 1102 1101
= 1917 630
+ 1106 1499
= 1919 1875
imp 1918 1920
imp 721 1921
+ 1112 1111
= 1923 8
+ 1116 1506
= 1925 653
imp 1924 1926
imp 721 1927
all 1928
+ 1123 1122
= 1930 8
+ 1127 1514
= 1932 237
imp 1931 1933
imp 740 1934
all 1935
all 1936
+ 675 1
+ 662 1938
+ 1939 104
= 1940 8
+ 51 1939
+ 1942 754
= 1943 237
imp 1941 1944
imp 740 1945
all 1946
all 1947
all 1948
spec 770 1096 783
spec 1949 1094 1950
spec 1937 54 1951
spec 1929 618 1952
spec 1922 0 1953
mp 721 1954 789
+ 856 617
= 1956 617
+ 862 629
= 1958 629
+ 1158 1157
= 1960 725
imp 1959 1961
imp 624 1962
+ 872 646
= 1964 8
+ 1166 1165
= 1966 653
imp 1965 1967
imp 624 1968
all 1969
+ 883 663
= 1971 8
+ 1175 1174
= 1973 237
imp 1972 1974
imp 658 1975
all 1976
all 1977
+ 1938 104
= 1979 8
+ 58 1938
+ 1981 681
= 1982 237
imp 1980 1983
imp 658 1984
all 1985
all 1986
all 1987
spec 697 856 710
spec 1988 617 1989
spec 1978 54 1990
spec 1970 617 1991
spec 1963 8 1992
mp 624 1993 716
+ 962 792
= 1995 792
imp 912 1996
imp 721 1997
= 1995 653
imp 1202 1999
imp 721 2000
all 2001
= 1995 237
imp 1202 2003
imp 740 2004
all 2005
all 2006
+ 962 754
= 2008 237
imp 1213 2009
imp 740 2010
all 2011
all 2012
all 2013
spec 770 1 783
spec 2014 1 2015
spec 2007 54 2016
spec 2002 1 2017
spec 1998 20 2018
mp 721 2019 789
mp 912 2020 960
mp 1957 1994 2021
mp 1916 1955 2022
= 20 1299
+ 1299 0
= 1709 2025
imp 1549 2026
imp 2024 2027
= 1725 11
imp 1553 2029
imp 206 2030
all 2031
all 1636
spec 214 8 529
spec 2033 28 2034
spec 2032 1097 2035
spec 2028 1493 2036
mp 1230 2037 1334
mp 1548 2038 1642
subst 1900 1914 1873 2023 2039
mp 1899 1913 2040
subst 1872 1874 610 1898 2041
spec 217 34 529
subst 1869 1870 610 2042 2043
mp 1844 1868 2044
= 1 857
= 1 1013
imp 1847 2047
spec 223 1 1016
spec 2048 857 2049
= 1 856
= 1 220
imp 1847 2052
spec 1025 1 1026
spec 2053 856 2054
= 1 1
= 1 1022
imp 1847 2057
spec 1035 1 1036
spec 2058 1 2059
refl 1
law 2061
mp 2056 2060 2062
mp 2051 2055 2063
mp 2046 2050 2064
mp 1843 2045 2065
subst 1760 1762 610 1842 2066
subst 1760 610 596 1341 2067
mp 1757 1758 2068
intro 2069
mp 1724 1755 2070
= 571 127
imp 2072 86
all 2073
imp 2074 86
imp 540 2075
imp 323 2076
= 281 119
imp 2078 86
all 2079
imp 2080 86
= 1665 1658
imp 2082 86
all 2083
imp 2084 86
imp 100 2085
imp 2081 2086
all 2087
spec 1687 8 1688
spec 2088 21 2089
spec 2077 28 2090
mp 202 2091 529
mp 1706 2092 529
mp 1720 2071 2093
mp 1715 1716 2094
intro 2095
mp 1707 1708 2096
intro 2097
gen 2098
gen 2099
gen 2100
mp 458 529 2101
s 21
+ 2103 0
= 2104 20
imp 2105 86
all 2106
imp 2107 86
imp 2108 86
s 208
+ 2110 0
= 2111 8
imp 2112 86
all 2113
imp 2114 86
imp 2115 86
= 11 208
imp 2117 86
all 2118
imp 2119 86
imp 2116 2120
spec 250 11 529
spec 2121 8 2122
= 152 20
imp 2124 86
all 2125
imp 2126 86
spec 164 8 529
= 152 2103
imp 2129 86
all 2130
imp 2131 86
= 281 2110
imp 2133 86
all 2134
imp 2135 86
= 281 8
imp 2137 86
all 2138
imp 2139 86
imp 2115 2140
imp 2136 2141
= 259 20
imp 2143 86
all 2144
imp 2145 86
= 259 8
imp 2147 86
all 2148
imp 2149 86
imp 100 2150
imp 2146 2151
all 2152
spec 117 9 529
spec 2153 12 2154
spec 2142 8 2155
spec 2130 0 529
+ 151 8
= 2158 0
+ 606 54
+ 58 2160
= 0 2103
= 2103 0
+ 54 11
+ 54 21
= 2165 0
+ 613 54
+ 51 2167
+ 606 1
+ 58 2169
+ 2168 2170
+ 2167 2169
= 2172 2160
+ 51 614
+ 58 617
+ 2174 2175
+ 58 608
= 2176 2177
imp 719 2178
imp 721 2179
= 722 8
= 726 653
imp 2181 2182
imp 721 2183
all 2184
= 735 237
imp 732 2186
imp 740 2187
all 2188
all 2189
+ 660 104
= 2191 8
+ 743 754
= 2193 237
imp 2192 2194
imp 740 2195
all 2196
all 2197
all 2198
spec 770 2167 783
spec 2199 2169 2200
spec 2190 54 2201
spec 2185 2160 2202
spec 2180 0 2203
mp 721 2204 789
spec 797 8 820
mp 721 2206 789
mp 624 2207 716
mp 2173 2205 2208
= 11 2170
= 54 2168
= 21 0
+ 615 0
= 2165 2213
imp 2212 2214
imp 1011 2215
+ 54 208
= 2217 11
imp 830 2218
imp 1000 2219
all 2220
spec 1006 11 1007
spec 2221 2168 2222
spec 2216 2170 2223
= 54 2167
spec 1015 2167 1017
spec 1021 54 1027
mp 1029 2227 1040
mp 2225 2226 2228
mp 2211 2224 2229
+ 51 2169
+ 613 1
+ 58 2232
+ 2231 2233
+ 2169 2232
= 2235 2169
+ 51 617
+ 58 856
+ 2237 2238
= 2239 2175
imp 1154 2240
imp 721 2241
= 1155 8
= 1159 653
imp 2243 2244
imp 721 2245
all 2246
= 1167 237
imp 1164 2248
imp 740 2249
all 2250
all 2251
+ 663 104
= 2253 8
+ 1174 754
= 2255 237
imp 2254 2256
imp 740 2257
all 2258
all 2259
all 2260
spec 770 2169 783
spec 2261 2232 2262
spec 2252 54 2263
spec 2247 2169 2264
spec 2242 0 2265
mp 721 2266 789
spec 1201 8 1224
mp 624 2268 716
mp 912 2269 960
mp 2236 2267 2270
= 0 2233
= 8 2231
= 20 1094
+ 1094 0
= 21 2275
imp 96 2276
imp 2274 2277
spec 2033 0 2034
spec 212 2231 2279
spec 2278 2233 2280
= 0 1094
= 1094 0
+ 1 2169
= 1263 5
= 617 0
= 617 2
refl 2169
law 2288
subst 2287 606 8 1318 2289
subst 2286 1308 8 1310 2290
refl 2284
law 2292
subst 2285 2169 8 2291 2293
+ 0 617
= 1094 2295
refl 2231
law 2297
subst 2296 51 1 1291 2298
subst 2283 2284 1302 2294 2299
subst 2283 1302 8 1303 2300
subst 2282 2231 8 2301 2298
mp 2273 2281 2302
= 0 1096
= 1096 0
+ 0 2232
= 1311 11
= 856 0
= 856 2
refl 2232
law 2310
subst 2309 613 1 1071 2311
subst 2308 911 1 1055 2312
refl 2306
law 2314
subst 2307 2232 1 2313 2315
+ 0 856
= 1096 2317
refl 2233
law 2319
subst 2318 58 0 1082 2320
subst 2305 2306 2 2316 2321
subst 2305 2 0 1049 2322
subst 2304 2233 0 2323 2320
mp 2272 2303 2324
subst 2212 2234 2170 2271 2325
mp 2210 2230 2326
subst 2166 2171 2161 2209 2327
spec 217 11 529
subst 2163 2164 2161 2328 2329
refl 12
law 2331
subst 2162 12 2161 2330 2332
+ 51 2160
+ 2334 2233
+ 2160 2232
= 2336 2160
+ 51 608
+ 2338 2238
= 2339 2177
imp 1395 2340
imp 721 2341
= 1396 8
= 1399 653
imp 2343 2344
imp 721 2345
all 2346
= 1406 237
imp 1404 2348
imp 740 2349
all 2350
all 2351
+ 1365 104
= 2353 8
+ 1413 754
= 2355 237
imp 2354 2356
imp 740 2357
all 2358
all 2359
all 2360
spec 770 2160 783
spec 2361 2232 2362
spec 2352 54 2363
spec 2347 2160 2364
spec 2342 0 2365
mp 721 2366 789
spec 1439 8 1459
mp 624 2368 716
mp 624 2369 716
mp 2337 2367 2370
= 9 2334
= 151 1342
+ 1342 0
= 2158 2374
imp 96 2375
imp 2373 2376
= 258 8
= 1678 11
imp 207 2379
imp 2378 2380
all 2381
all 2382
spec 214 9 529
spec 2383 0 2384
spec 846 2334 2385
spec 2377 2233 2386
= 151 0
= 1001 0
+ 2168 2231
+ 2174 2237
= 2391 2338
imp 719 2392
imp 912 2393
= 1526 924
imp 2181 2395
imp 912 2396
all 2397
= 1530 237
imp 732 2399
imp 929 2400
all 2401
all 2402
+ 743 681
= 2404 237
imp 2192 2405
imp 929 2406
all 2407
all 2408
all 2409
spec 953 2167 954
spec 2410 2169 2411
spec 2403 1 2412
spec 2398 2160 2413
spec 2394 0 2414
mp 912 2415 960
mp 2173 2416 2208
= 1001 2213
imp 207 2418
imp 1011 2419
= 808 11
imp 1239 2421
imp 1000 2422
all 2423
spec 1006 8 1007
spec 2424 2168 2425
spec 2420 2231 2426
mp 2211 2427 2229
mp 2273 2428 2302
subst 2389 2390 2334 2417 2429
spec 217 8 529
subst 2388 853 2334 2430 2431
mp 2372 2387 2432
mp 2272 2433 2324
subst 2159 2335 2161 2371 2434
subst 2159 2161 12 2333 2435
mp 13 2157 2436
intro 2437
mp 2132 2156 2438
mp 2108 2439 529
mp 2127 2128 2440
intro 2441
mp 2109 2123 2442
gen 2443
gen 2444
mp 464 529 2445
imp 113 86
= 120 8
imp 2448 86
all 2449
imp 2450 86
imp 2451 86
= 10 119
imp 2453 86
all 2454
imp 2455 86
imp 2452 2456
spec 204 20 529
spec 2457 0 2458
+ 20 230
+ 2460 8
s 2461
+ 2462 0
= 2463 2461
imp 2464 86
all 2465
imp 2466 86
+ 8 208
+ 2468 0
spec 164 2469 529
+ 1658 151
+ 2471 104
+ 2472 0
= 2473 2461
imp 2474 86
all 2475
imp 2476 86
= 2463 2472
imp 2478 86
all 2479
imp 2480 86
+ 227 119
+ 104 2482
+ 2483 20
s 2484
+ 2485 0
+ 1245 280
+ 2487 119
= 2486 2488
imp 2489 86
all 2490
imp 2491 86
+ 2488 0
= 2493 8
imp 2494 86
all 2495
imp 2496 86
= 2486 8
imp 2498 86
all 2499
imp 2500 86
imp 2497 2501
imp 2492 2502
+ 119 228
+ 2504 104
s 2505
+ 2506 0
= 2507 20
imp 2508 86
all 2509
imp 2510 86
= 2507 8
imp 2512 86
all 2513
imp 2514 86
imp 100 2515
imp 2511 2516
all 2517
+ 105 9
+ 2519 20
s 2469
spec 117 2521 529
spec 2518 2520 2522
spec 2503 2469 2523
+ 2521 1
= 2525 2520
spec 2479 1 529
+ 2462 1
= 2528 0
+ 58 1845
= 0 2472
= 2472 0
+ 58 1466
+ 51 1299
+ 2533 2534
+ 1466 1299
= 2536 1845
+ 607 1356
+ 219 1112
+ 2538 2539
+ 607 1772
= 2540 2541
+ 58 2538
+ 51 2539
+ 2543 2544
+ 58 2541
= 2545 2546
imp 2542 2547
imp 624 2548
+ 628 1366
+ 625 1123
+ 2550 2551
= 2552 8
+ 58 2550
+ 51 2551
+ 2554 2555
= 2556 653
imp 2553 2557
imp 624 2558
all 2559
+ 645 1377
+ 642 1939
+ 2561 2562
= 2563 8
+ 58 2561
+ 51 2562
+ 2565 2566
= 2567 237
imp 2564 2568
imp 658 2569
all 2570
all 2571
v n7
* 54 2573
+ 2574 54
+ 675 2575
+ 662 2576
+ 2577 104
= 2578 8
+ 58 2577
+ 2580 681
= 2581 237
imp 2579 2582
imp 658 2583
all 2584
all 2585
all 2586
spec 697 1466 710
spec 2587 1299 2588
spec 2572 54 2589
spec 2560 1845 2590
spec 2549 0 2591
mp 624 2592 716
= 1357 1772
= 1360 1775
imp 2594 2595
imp 624 2596
= 1370 653
imp 1368 2598
imp 624 2599
all 2600
+ 1377 1939
= 2602 8
+ 1380 1942
= 2604 237
imp 2603 2605
imp 658 2606
all 2607
all 2608
+ 2576 104
= 2610 8
+ 58 2576
+ 2612 681
= 2613 237
imp 2611 2614
imp 658 2615
all 2616
all 2617
all 2618
spec 697 1347 710
spec 2619 1102 2620
spec 2609 54 2621
spec 2601 633 2622
spec 2597 8 2623
mp 624 2624 716
= 1403 1355
= 1406 1814
imp 2626 2627
imp 721 2628
= 1414 653
imp 1412 2630
imp 721 2631
all 2632
+ 1376 1938
= 2634 8
+ 1422 1981
= 2636 237
imp 2635 2637
imp 740 2638
all 2639
all 2640
+ 2575 104
= 2642 8
+ 51 2575
+ 2644 754
= 2645 237
imp 2643 2646
imp 740 2647
all 2648
all 2649
all 2650
spec 770 632 783
spec 2651 862 2652
spec 2641 54 2653
spec 2633 632 2654
spec 2629 20 2655
mp 721 2656 789
spec 1439 104 1459
mp 624 2658 716
mp 624 2659 716
mp 1397 2657 2660
mp 1349 2625 2661
mp 2537 2593 2662
= 20 2534
= 2519 2533
+ 606 2538
= 2471 2666
+ 2666 0
= 2472 2668
imp 1239 2669
imp 2667 2670
= 2487 8
= 119 0
= 2488 11
imp 2673 2674
imp 2672 2675
all 2676
+ 226 104
+ 2678 258
= 2679 8
+ 2679 20
= 2681 11
imp 207 2682
imp 2680 2683
all 2684
all 2685
spec 214 2519 529
spec 2686 20 2687
spec 2677 2533 2688
spec 2671 2534 2689
= 2471 0
+ 58 1232
+ 51 828
+ 2692 2693
+ 1232 828
= 2695 1466
+ 219 1111
+ 607 644
+ 2697 2698
= 2699 2538
+ 58 2697
+ 51 2698
+ 2701 2702
= 2703 2543
imp 2700 2704
imp 624 2705
+ 625 1122
+ 628 661
+ 2707 2708
= 2709 8
+ 58 2707
+ 51 2708
+ 2711 2712
= 2713 653
imp 2710 2714
imp 624 2715
all 2716
+ 642 1136
+ 645 677
+ 2718 2719
= 2720 8
+ 58 2718
+ 51 2719
+ 2722 2723
= 2724 237
imp 2721 2725
imp 658 2726
all 2727
all 2728
+ 2574 1
+ 675 2730
+ 659 2731
+ 2732 104
= 2733 8
+ 58 2732
+ 2735 681
= 2736 237
imp 2734 2737
imp 658 2738
all 2739
all 2740
all 2741
spec 697 1232 710
spec 2742 828 2743
spec 2729 54 2744
spec 2717 1466 2745
spec 2706 0 2746
mp 624 2747 716
+ 1101 627
= 2749 1347
+ 1111 644
= 2751 1356
+ 1115 650
= 2753 1359
imp 2752 2754
imp 721 2755
+ 1122 661
= 2757 8
+ 1126 667
= 2759 653
imp 2758 2760
imp 721 2761
all 2762
+ 1136 677
= 2764 8
+ 1139 680
= 2766 237
imp 2765 2767
imp 740 2768
all 2769
all 2770
+ 2731 104
= 2772 8
+ 51 2731
+ 2774 754
= 2775 237
imp 2773 2776
imp 740 2777
all 2778
all 2779
all 2780
spec 770 1101 783
spec 2781 627 2782
spec 2771 54 2783
spec 2763 1347 2784
spec 2756 8 2785
mp 721 2786 789
+ 629 626
= 2788 632
+ 646 643
= 2790 1355
+ 1165 733
= 2792 1405
imp 2791 2793
imp 912 2794
+ 663 660
= 2796 8
+ 1174 743
= 2798 924
imp 2797 2799
imp 912 2800
all 2801
+ 1135 676
= 2803 8
+ 1184 753
= 2805 237
imp 2804 2806
imp 929 2807
all 2808
all 2809
+ 2730 104
= 2811 8
+ 51 2730
+ 2813 681
= 2814 237
imp 2812 2815
imp 929 2816
all 2817
all 2818
all 2819
spec 953 629 954
spec 2820 626 2821
spec 2810 1 2822
spec 2802 632 2823
spec 2795 20 2824
mp 912 2825 960
+ 792 791
= 2827 794
imp 721 2828
imp 624 2829
= 720 8
= 2827 653
imp 2831 2832
imp 624 2833
all 2834
= 2827 237
imp 2831 2836
imp 658 2837
all 2838
all 2839
spec 1220 54 1221
spec 2840 54 2841
spec 2835 54 2842
spec 2830 104 2843
mp 624 2844 716
mp 721 2845 789
mp 2789 2826 2846
mp 2750 2787 2847
mp 2696 2748 2848
= 9 2693
= 105 2692
+ 606 2697
= 1658 2852
+ 2852 0
= 2471 2854
imp 2388 2855
imp 2853 2856
= 1245 8
= 280 0
= 2487 11
imp 2859 2860
imp 2858 2861
all 2862
= 2678 8
+ 2678 20
= 2865 11
imp 207 2866
imp 2864 2867
all 2868
all 2869
spec 214 105 529
spec 2870 9 2871
spec 2863 2692 2872
spec 2857 2693 2873
= 1658 0
+ 51 1232
+ 613 863
+ 58 2877
+ 2876 2878
+ 1232 2877
= 2880 1232
+ 219 873
+ 2697 2882
= 2883 2697
+ 51 2697
+ 58 2882
+ 2885 2886
= 2887 2701
imp 2884 2888
imp 721 2889
+ 625 884
+ 2707 2891
= 2892 8
+ 51 2707
+ 58 2891
+ 2894 2895
= 2896 653
imp 2893 2897
imp 721 2898
all 2899
+ 659 1938
+ 642 2901
+ 2718 2902
= 2903 8
+ 51 2718
+ 58 2902
+ 2905 2906
= 2907 237
imp 2904 2908
imp 740 2909
all 2910
all 2911
+ 51 2732
+ 2913 754
= 2914 237
imp 2734 2915
imp 740 2916
all 2917
all 2918
all 2919
spec 770 1232 783
spec 2920 2877 2921
spec 2912 54 2922
spec 2900 1232 2923
spec 2890 0 2924
mp 721 2925 789
= 1572 1111
+ 1115 1776
= 2928 1115
imp 2927 2929
imp 912 2930
+ 1126 1786
= 2932 924
imp 1580 2933
imp 912 2934
all 2935
+ 1136 2901
= 2937 8
+ 51 2901
+ 1139 2939
= 2940 237
imp 2938 2941
imp 929 2942
all 2943
all 2944
+ 2774 681
= 2946 237
imp 2773 2947
imp 929 2948
all 2949
all 2950
all 2951
spec 953 1101 954
spec 2952 863 2953
spec 2945 1 2954
spec 2936 1101 2955
spec 2931 8 2956
mp 912 2957 960
= 1163 646
= 1604 1165
imp 2959 2960
imp 912 2961
= 1609 924
imp 1173 2963
imp 912 2964
all 2965
+ 1135 1938
= 2967 8
+ 51 1938
+ 1184 2969
= 2970 237
imp 2968 2971
imp 929 2972
all 2973
all 2974
spec 2820 862 2821
spec 2975 1 2976
spec 2966 629 2977
spec 2962 20 2978
mp 912 2979 960
spec 1201 104 1224
mp 624 2981 716
mp 912 2982 960
mp 1156 2980 2983
mp 1567 2958 2984
mp 2881 2926 2985
= 0 2878
= 104 2876
+ 613 2697
= 119 2989
+ 2989 0
= 1658 2991
imp 96 2992
imp 2990 2993
= 226 8
+ 226 20
= 2996 11
imp 207 2997
imp 2995 2998
all 2999
all 3000
spec 214 104 529
spec 3001 0 3002
spec 1249 2876 3003
spec 2994 2878 3004
= 0 2989
= 2989 0
spec 6 104 529
+ 1 1232
+ 1 2697
= 3010 5
= 2697 0
+ 1 1111
= 3013 5
= 1111 0
+ 1 646
= 3016 5
= 646 0
+ 104 1
add0 104
law 3020
= 646 2
spec 59 104 529
refl 629
law 3024
subst 3022 628 104 3023 3025
subst 3018 3019 104 3021 3026
refl 1264
law 3028
subst 3017 629 104 3027 3029
+ 0 646
= 1111 3031
refl 1101
law 3033
subst 3032 219 1 1061 3034
subst 3015 1264 1212 3030 3035
subst 3015 1212 104 3008 3036
refl 1260
law 3038
subst 3014 1101 104 3037 3039
+ 0 1111
= 2697 3041
refl 1232
law 3043
subst 3042 613 1 1071 3044
subst 3012 1260 1212 3040 3045
subst 3012 1212 104 3008 3046
refl 3009
law 3048
subst 3011 1232 104 3047 3049
+ 0 2697
= 2989 3051
refl 2876
law 3053
subst 3052 51 1 1291 3054
subst 3007 3009 1212 3050 3055
subst 3007 1212 104 3008 3056
subst 3006 2876 104 3057 3054
mp 2988 3005 3058
+ 606 2882
= 0 3060
= 3060 0
+ 0 2877
+ 8 2882
= 3064 11
= 2882 0
+ 1 863
+ 1 873
= 3068 5
= 873 0
+ 1 872
= 3071 5
= 872 0
= 872 2
spec 52 104 529
refl 862
law 3076
subst 3074 625 1 3075 3077
subst 3073 911 1 1055 3078
refl 1057
law 3080
subst 3072 862 1 3079 3081
+ 0 872
= 873 3083
refl 863
law 3085
subst 3084 219 1 1061 3086
subst 3070 1057 911 3082 3087
subst 3070 911 1 1055 3088
refl 3067
law 3090
subst 3069 863 1 3089 3091
+ 0 873
= 2882 3093
refl 2877
law 3095
subst 3094 613 1 1071 3096
subst 3066 3067 911 3092 3097
subst 3066 911 1 1055 3098
refl 3063
law 3100
subst 3065 2877 1 3099 3101
+ 0 2882
= 3060 3103
refl 2878
law 3105
subst 3104 58 0 1082 3106
subst 3062 3063 2 3102 3107
subst 3062 2 0 1049 3108
subst 3061 2878 0 3109 3106
mp 2987 3059 3110
subst 2875 2879 2692 2986 3111
mp 2851 2874 3112
+ 51 994
+ 51 1045
+ 3114 3115
+ 994 1045
= 3117 828
+ 219 644
+ 607 873
+ 3119 3120
= 3121 2698
+ 51 3119
+ 51 3120
+ 3123 3124
= 3125 2702
imp 3122 3126
imp 912 3127
+ 625 661
+ 628 884
+ 3129 3130
= 3131 8
+ 51 3129
+ 51 3130
+ 3133 3134
= 3135 924
imp 3132 3136
imp 912 3137
all 3138
+ 642 677
+ 645 2901
+ 3140 3141
= 3142 8
+ 51 3140
+ 51 3141
+ 3144 3145
= 3146 237
imp 3143 3147
imp 929 3148
all 3149
all 3150
* 1 2573
+ 3152 54
+ 675 3153
+ 659 3154
+ 3155 104
= 3156 8
+ 51 3155
+ 3158 681
= 3159 237
imp 3157 3160
imp 929 3161
all 3162
all 3163
all 3164
spec 953 994 954
spec 3165 1045 3166
spec 3151 1 3167
spec 3139 828 3168
spec 3128 0 3169
mp 912 3170 960
= 874 644
= 878 650
imp 3172 3173
imp 721 3174
= 889 653
imp 886 3176
imp 721 3177
all 3178
+ 677 2901
= 3180 8
+ 58 2901
+ 895 3182
= 3183 237
imp 3181 3184
imp 740 3185
all 3186
all 3187
+ 3154 104
= 3189 8
+ 51 3154
+ 3191 754
= 3192 237
imp 3190 3193
imp 740 3194
all 3195
all 3196
all 3197
spec 770 627 783
spec 3198 863 3199
spec 3188 54 3200
spec 3179 627 3201
spec 3175 8 3202
mp 721 3203 789
= 920 643
= 923 733
imp 3205 3206
imp 912 3207
= 933 924
imp 931 3209
imp 912 3210
all 3211
+ 676 1938
= 3213 8
+ 753 2969
= 3215 237
imp 3214 3216
imp 929 3217
all 3218
all 3219
+ 3153 104
= 3221 8
+ 51 3153
+ 3223 681
= 3224 237
imp 3222 3225
imp 929 3226
all 3227
all 3228
all 3229
spec 953 626 954
spec 3230 862 3231
spec 3220 1 3232
spec 3212 626 3233
spec 3208 20 3234
mp 912 3235 960
spec 966 104 986
mp 912 3237 960
mp 624 3238 716
mp 914 3236 3239
mp 865 3204 3240
mp 3118 3171 3241
= 8 3115
= 54 3114
+ 613 3119
= 54 3245
+ 3245 0
= 1001 3247
imp 207 3248
imp 3246 3249
spec 2424 3114 2425
spec 3250 3115 3251
spec 1015 994 1017
= 54 627
spec 1021 627 1027
= 54 626
spec 1031 626 1037
= 54 1032
imp 1012 3258
+ 659 0
= 8 3260
imp 96 3261
all 3262
spec 224 104 529
spec 3263 54 3264
spec 3259 54 3265
mp 1029 3266 1040
mp 3256 3257 3267
mp 3254 3255 3268
mp 995 3253 3269
mp 3244 3252 3270
+ 613 3120
= 0 3272
= 3272 0
+ 1 1045
+ 1 3120
= 3276 5
= 3120 0
+ 20 873
= 3279 28
refl 1051
law 3281
subst 3280 863 1 3089 3282
= 3120 3093
refl 1045
law 3285
subst 3284 606 8 1318 3286
subst 3278 1051 1308 3283 3287
subst 3278 1308 8 1310 3288
refl 3275
law 3290
subst 3277 1045 8 3289 3291
+ 0 3120
= 3272 3293
refl 3115
law 3295
subst 3294 51 1 1291 3296
subst 3274 3275 1302 3292 3297
subst 3274 1302 8 1303 3298
subst 3273 3115 8 3299 3296
mp 3243 3271 3300
subst 2389 3116 2693 3242 3301
subst 2388 853 2693 3302 2431
mp 2850 3113 3303
subst 2691 2694 2533 2849 3304
mp 2665 2690 3305
+ 613 2539
= 0 3307
= 3307 0
+ 1 1299
+ 1 2539
= 3311 5
= 2539 0
+ 1 1112
= 3314 5
= 1112 0
+ 104 872
= 3317 105
refl 1312
law 3319
subst 3318 862 1 3079 3320
= 1112 3083
refl 1102
law 3323
subst 3322 607 20 1271 3324
subst 3316 1312 1267 3321 3325
subst 3316 1267 20 1269 3326
refl 1305
law 3328
subst 3315 1102 20 3327 3329
+ 0 1112
= 2539 3331
refl 1299
law 3333
subst 3332 613 1 1071 3334
subst 3313 1305 1257 3330 3335
subst 3313 1257 20 1258 3336
refl 3310
law 3338
subst 3312 1299 20 3337 3339
+ 0 2539
= 3307 3341
refl 2534
law 3343
subst 3342 51 1 1291 3344
subst 3309 3310 1257 3340 3345
subst 3309 1257 20 1258 3346
subst 3308 2534 20 3347 3344
mp 2664 3306 3348
subst 2532 2535 2530 2663 3349
refl 2520
law 3351
subst 2531 2520 2530 3350 3352
+ 51 2877
+ 2530 3354
+ 1845 2877
= 3356 1845
+ 2541 2882
= 3358 2541
+ 51 2882
+ 2546 3360
= 3361 2546
imp 3359 3362
imp 624 3363
+ 628 1782
+ 3365 2891
= 3366 8
+ 58 3365
+ 51 2891
+ 3368 3369
= 3370 653
imp 3367 3371
imp 624 3372
all 3373
+ 645 1793
+ 3375 2902
= 3376 8
+ 58 3375
+ 51 2902
+ 3378 3379
= 3380 237
imp 3377 3381
imp 658 3382
all 3383
all 3384
+ 1134 2575
+ 662 3386
+ 3387 104
= 3388 8
+ 58 3387
+ 3390 681
= 3391 237
imp 3389 3392
imp 658 3393
all 3394
all 3395
all 3396
spec 697 1845 710
spec 3397 2877 3398
spec 3385 54 3399
spec 3374 1845 3400
spec 3364 0 3401
mp 624 3402 716
= 1773 1772
= 1777 1775
imp 3404 3405
imp 624 3406
= 1787 653
imp 1784 3408
imp 624 3409
all 3410
+ 1793 2901
= 3412 8
+ 1796 2939
= 3414 237
imp 3413 3415
imp 658 3416
all 3417
all 3418
+ 3386 104
= 3420 8
+ 58 3386
+ 3422 681
= 3423 237
imp 3421 3424
imp 658 3425
all 3426
all 3427
all 3428
spec 697 633 710
spec 3429 863 3430
spec 3419 54 3431
spec 3411 633 3432
spec 3407 8 3433
mp 624 3434 716
= 1815 1814
imp 2626 3436
imp 624 3437
= 1821 653
imp 1412 3439
imp 624 3440
all 3441
+ 1827 2969
= 3443 237
imp 2635 3444
imp 658 3445
all 3446
all 3447
+ 58 2575
+ 3449 681
= 3450 237
imp 2643 3451
imp 658 3452
all 3453
all 3454
all 3455
spec 697 632 710
spec 3456 862 3457
spec 3448 54 3458
spec 3442 632 3459
spec 3438 20 3460
mp 624 3461 716
mp 1397 3462 2660
mp 1766 3435 3463
mp 3357 3403 3464
= 1 3354
= 2521 2530
+ 606 2541
= 2462 3468
+ 3468 0
= 2528 3470
imp 1847 3471
imp 3469 3472
= 2485 8
+ 2485 1
= 3475 11
imp 1847 3476
imp 3474 3477
all 3478
= 2506 8
+ 2506 20
= 3481 11
imp 207 3482
imp 3480 3483
all 3484
all 3485
spec 214 2521 529
spec 3486 1 3487
spec 3479 2530 3488
spec 3473 3354 3489
= 2462 0
+ 54 2469
+ 54 2461
= 3493 0
+ 606 630
+ 58 3495
+ 3114 3496
+ 994 3495
= 3498 1845
+ 607 647
+ 3119 3500
= 3501 2541
+ 58 3500
+ 3123 3503
= 3504 2546
imp 3502 3505
imp 721 3506
+ 628 664
+ 3129 3508
= 3509 8
+ 58 3508
+ 3133 3511
= 3512 653
imp 3510 3513
imp 721 3514
all 3515
+ 662 1135
+ 645 3517
+ 3140 3518
= 3519 8
+ 58 3518
+ 3144 3521
= 3522 237
imp 3520 3523
imp 740 3524
all 3525
all 3526
+ 3158 754
= 3528 237
imp 3157 3529
imp 740 3530
all 3531
all 3532
all 3533
spec 770 994 783
spec 3534 3495 3535
spec 3527 54 3536
spec 3516 1845 3537
spec 3507 0 3538
mp 721 3539 789
= 648 1772
= 1881 1775
imp 3541 3542
imp 721 3543
= 1887 653
imp 666 3545
imp 721 3546
all 3547
+ 677 3517
= 3549 8
+ 58 3517
+ 895 3551
= 3552 237
imp 3550 3553
imp 740 3554
all 3555
all 3556
spec 3198 630 3199
spec 3557 54 3558
spec 3548 633 3559
spec 3544 8 3560
mp 721 3561 789
= 731 1355
= 735 1814
imp 3563 3564
imp 721 3565
= 745 653
imp 742 3567
imp 721 3568
all 3569
+ 676 1135
= 3571 8
+ 58 1135
+ 753 3573
= 3574 237
imp 3572 3575
imp 740 3576
all 3577
all 3578
+ 3223 754
= 3580 237
imp 3222 3581
imp 740 3582
all 3583
all 3584
all 3585
spec 770 626 783
spec 3586 629 3587
spec 3579 54 3588
spec 3570 632 3589
spec 3566 20 3590
mp 721 3591 789
spec 797 104 820
mp 721 3593 789
mp 624 3594 716
mp 723 3592 3595
mp 634 3562 3596
mp 3499 3540 3597
= 2469 3496
= 2461 0
= 3493 3247
imp 3600 3601
imp 3246 3602
= 2484 0
+ 54 2484
= 3605 11
imp 3604 3606
imp 1000 3607
all 3608
spec 1006 2469 1007
spec 3609 3114 3610
spec 3603 3496 3611
mp 3244 3612 3270
+ 51 3495
+ 3614 2878
+ 3495 2877
= 3616 3495
+ 3500 2882
= 3618 3500
+ 51 3500
+ 3620 2886
= 3621 3503
imp 3619 3622
imp 721 3623
+ 3508 2891
= 3625 8
+ 51 3508
+ 3627 2895
= 3628 653
imp 3626 3629
imp 721 3630
all 3631
+ 3518 2902
= 3633 8
+ 51 3518
+ 3635 2906
= 3636 237
imp 3634 3637
imp 740 3638
all 3639
all 3640
+ 1134 2730
+ 662 3642
+ 3643 104
= 3644 8
+ 51 3643
+ 3646 754
= 3647 237
imp 3645 3648
imp 740 3649
all 3650
all 3651
all 3652
spec 770 3495 783
spec 3653 2877 3654
spec 3641 54 3655
spec 3632 3495 3656
spec 3624 0 3657
mp 721 3658 789
+ 630 863
= 3660 630
+ 647 873
= 3662 647
+ 1880 1776
= 3664 1880
imp 3663 3665
imp 624 3666
+ 664 884
= 3668 8
+ 1886 1786
= 3670 653
imp 3669 3671
imp 624 3672
all 3673
+ 3517 2901
= 3675 8
+ 3551 2939
= 3677 237
imp 3676 3678
imp 658 3679
all 3680
all 3681
+ 3642 104
= 3683 8
+ 58 3642
+ 3685 681
= 3686 237
imp 3684 3687
imp 658 3688
all 3689
all 3690
all 3691
spec 697 630 710
spec 3692 863 3693
spec 3682 54 3694
spec 3674 630 3695
spec 3667 8 3696
mp 624 3697 716
+ 734 922
= 3699 734
imp 2959 3700
imp 624 3701
+ 744 932
= 3703 653
imp 1173 3704
imp 624 3705
all 3706
+ 3573 2969
= 3708 237
imp 2968 3709
imp 658 3710
all 3711
all 3712
+ 58 2730
+ 3714 681
= 3715 237
imp 2812 3716
imp 658 3717
all 3718
all 3719
all 3720
spec 697 629 710
spec 3721 862 3722
spec 3713 54 3723
spec 3707 629 3724
spec 3702 20 3725
mp 624 3726 716
mp 1156 3727 2983
mp 3661 3698 3728
mp 3617 3659 3729
= 2468 3614
+ 613 3500
= 2460 3732
+ 3732 0
= 2461 3734
imp 96 3735
imp 3733 3736
= 2483 8
= 2484 11
imp 207 3739
imp 3738 3740
all 3741
= 2504 8
+ 2504 20
= 3744 11
imp 207 3745
imp 3743 3746
all 3747
all 3748
spec 214 2468 529
spec 3749 0 3750
spec 3742 3614 3751
spec 3737 2878 3752
= 2460 0
+ 613 630
+ 51 3755
+ 3115 3756
+ 1045 3755
= 3758 3495
+ 219 647
+ 3120 3760
= 3761 3500
+ 51 3760
+ 3124 3763
= 3764 3620
imp 3762 3765
imp 912 3766
+ 625 664
+ 3130 3768
= 3769 8
+ 51 3768
+ 3134 3771
= 3772 924
imp 3770 3773
imp 912 3774
all 3775
+ 642 3517
+ 3141 3777
= 3778 8
+ 51 3777
+ 3145 3780
= 3781 237
imp 3779 3782
imp 929 3783
all 3784
all 3785
+ 3152 1
+ 675 3787
+ 662 3788
+ 3789 104
= 3790 8
+ 51 3789
+ 3792 681
= 3793 237
imp 3791 3794
imp 929 3795
all 3796
all 3797
all 3798
spec 953 1045 954
spec 3799 3755 3800
spec 3786 1 3801
spec 3776 3495 3802
spec 3767 0 3803
mp 912 3804 960
+ 863 630
= 3806 630
+ 873 647
= 3808 647
+ 877 651
= 3810 1880
imp 3809 3811
imp 624 3812
+ 884 664
= 3814 8
+ 888 668
= 3816 653
imp 3815 3817
imp 624 3818
all 3819
+ 2901 3517
= 3821 8
+ 51 3517
+ 3182 3823
= 3824 237
imp 3822 3825
imp 658 3826
all 3827
all 3828
+ 3788 104
= 3830 8
+ 58 3788
+ 3832 681
= 3833 237
imp 3831 3834
imp 658 3835
all 3836
all 3837
all 3838
spec 697 863 710
spec 3839 630 3840
spec 3829 54 3841
spec 3820 630 3842
spec 3813 8 3843
mp 624 3844 716
= 1964 646
+ 922 734
= 3847 734
imp 3846 3848
imp 721 3849
+ 932 744
= 3851 653
imp 1972 3852
imp 721 3853
all 3854
+ 1938 1135
= 3856 8
+ 2969 3573
= 3858 237
imp 3857 3859
imp 740 3860
all 3861
all 3862
+ 3787 104
= 3864 8
+ 51 3787
+ 3866 754
= 3867 237
imp 3865 3868
imp 740 3869
all 3870
all 3871
all 3872
spec 770 862 783
spec 3873 629 3874
spec 3863 54 3875
spec 3855 629 3876
spec 3850 20 3877
mp 721 3878 789
spec 1998 104 2018
mp 721 3880 789
mp 912 3881 960
mp 1959 3879 3882
mp 3807 3845 3883
mp 3759 3805 3884
= 208 3756
= 20 3272
+ 3272 0
= 2460 3888
imp 836 3889
imp 3887 3890
= 2482 0
= 2483 11
imp 3892 3893
imp 206 3894
all 3895
spec 2033 208 2034
spec 3896 3115 3897
spec 3891 3756 3898
mp 3243 3899 3300
+ 2876 2534
+ 1232 1299
= 3902 3755
+ 2697 2539
= 3904 3760
+ 2885 2544
= 3906 3763
imp 3905 3907
imp 912 3908
+ 2707 2551
= 3910 8
+ 2894 2555
= 3912 924
imp 3911 3913
imp 912 3914
all 3915
+ 2718 2562
= 3917 8
+ 2905 2566
= 3919 237
imp 3918 3920
imp 929 3921
all 3922
all 3923
+ 2913 681
= 3925 237
imp 2734 3926
imp 929 3927
all 3928
all 3929
all 3930
spec 953 1232 954
spec 3931 1299 3932
spec 3924 1 3933
spec 3916 3755 3934
spec 3909 0 3935
mp 912 3936 960
= 1113 647
= 1117 651
imp 3938 3939
imp 912 3940
= 1128 924
imp 1125 3942
imp 912 3943
all 3944
+ 1136 1939
= 3946 8
+ 1139 1942
= 3948 237
imp 3947 3949
imp 929 3950
all 3951
all 3952
spec 2952 1102 2953
spec 3953 1 3954
spec 3945 630 3955
spec 3941 8 3956
mp 912 3957 960
= 1167 734
imp 2959 3959
imp 721 3960
= 1176 653
imp 1173 3962
imp 721 3963
all 3964
+ 1184 1981
= 3966 237
imp 2968 3967
imp 740 3968
all 3969
all 3970
+ 2813 754
= 3972 237
imp 2812 3973
imp 740 3974
all 3975
all 3976
all 3977
spec 770 629 783
spec 3978 862 3979
spec 3971 54 3980
spec 3965 629 3981
spec 3961 20 3982
mp 721 3983 789
mp 1156 3984 2983
mp 1104 3958 3985
mp 3903 3937 3986
= 230 2991
imp 1239 3988
imp 2990 3989
= 2482 11
imp 2673 3991
imp 1244 3992
all 3993
spec 3001 20 3002
spec 3994 2876 3995
spec 3990 2534 3996
mp 2988 3997 3058
mp 2664 3998 3348
subst 836 3901 3756 3987 3999
mp 3886 3900 4000
subst 3754 3757 3614 3885 4001
mp 3731 3753 4002
mp 2987 4003 3110
subst 3600 3615 3496 3730 4004
mp 3599 3613 4005
subst 3494 3497 2530 3598 4006
spec 217 2469 529
subst 3491 3492 2530 4007 4008
mp 3467 3490 4009
= 1 2877
spec 2048 2877 2049
= 1 863
spec 2053 863 2054
= 1 862
spec 2058 862 2059
= 1 1032
imp 1847 4017
spec 3263 1 3264
spec 4018 1 4019
mp 2056 4020 2062
mp 4015 4016 4021
mp 4013 4014 4022
mp 4011 4012 4023
mp 3466 4010 4024
subst 2529 3355 2530 3465 4025
subst 2529 2530 2520 3353 4026
mp 2526 2527 4027
intro 4028
mp 2481 2524 4029
+ 2471 0
= 4031 2460
imp 4032 86
all 4033
imp 4034 86
+ 2487 0
= 4036 2483
imp 4037 86
all 4038
imp 4039 86
+ 2483 8
= 2493 4041
imp 4042 86
all 4043
imp 4044 86
imp 2451 4045
imp 4040 4046
+ 2679 0
= 4048 2504
imp 4049 86
all 4050
imp 4051 86
+ 2681 0
+ 2504 8
= 4053 4054
imp 4055 86
all 4056
imp 4057 86
imp 100 4058
imp 4052 4059
all 4060
+ 2573 119
+ 4062 260
+ 4063 0
= 4064 104
imp 4065 86
all 4066
imp 4067 86
+ 4063 20
+ 4069 0
= 4070 127
imp 4071 86
all 4072
imp 4073 86
imp 100 4074
imp 4068 4075
all 4076
all 4077
spec 136 2519 529
spec 4078 2468 4079
spec 4061 20 4080
spec 4047 0 4081
+ 1658 0
= 4083 20
imp 4084 86
all 4085
imp 4086 86
+ 1245 0
= 4088 104
imp 4089 86
all 4090
imp 4091 86
= 4036 127
imp 4093 86
all 4094
imp 4095 86
imp 2140 4096
imp 4092 4097
+ 2678 0
= 4099 119
imp 4100 86
all 4101
imp 4102 86
+ 2865 0
= 4104 1658
imp 4105 86
all 4106
imp 4107 86
imp 100 4108
imp 4103 4109
all 4110
+ 4062 0
= 4112 104
imp 4113 86
all 4114
imp 4115 86
+ 4062 20
+ 4117 0
= 4118 127
imp 4119 86
all 4120
imp 4121 86
imp 100 4122
imp 4116 4123
all 4124
all 4125
spec 136 105 529
spec 4126 8 4127
spec 4111 9 4128
spec 4098 208 4129
= 4088 8
imp 4131 86
all 4132
imp 4133 86
imp 2875 4134
spec 102 105 529
spec 4135 8 4136
mp 110 4137 529
mp 4087 4130 4138
mp 468 4139 529
mp 4035 4082 4140
mp 113 4141 529
mp 2477 4030 4142
mp 2467 2470 4143
intro 4144
mp 2447 2459 4145
intro 4146
intro 4147
gen 4148
gen 4149
gen 4150
gen 4151
mp 474 529 4152
= 11 104
imp 4154 86
all 4155
imp 4156 86
imp 4157 207
imp 113 4158
spec 197 8 529
spec 4159 0 4160
imp 202 86
spec 250 0 529
spec 249 8 4163
+ 127 20
s 4165
+ 4166 0
= 4167 4165
imp 4168 86
all 4169
imp 4170 86
spec 164 29 529
+ 208 9
+ 4173 0
= 4174 4165
imp 4175 86
all 4176
imp 4177 86
= 4167 4173
imp 4179 86
all 4180
imp 4181 86
+ 125 104
s 4183
+ 4184 0
+ 230 151
= 4185 4186
imp 4187 86
all 4188
imp 4189 86
+ 4186 0
= 4191 8
imp 4192 86
all 4193
imp 4194 86
= 4185 8
imp 4196 86
all 4197
imp 4198 86
imp 4195 4199
imp 4190 4200
+ 582 119
s 4202
+ 4203 0
= 4204 20
imp 4205 86
all 4206
imp 4207 86
= 4204 8
imp 4209 86
all 4210
imp 4211 86
imp 100 4212
imp 4208 4213
all 4214
+ 21 176
s 29
spec 117 4217 529
spec 4215 4216 4218
spec 4201 29 4219
+ 4217 1
= 4221 4216
spec 4180 1 529
+ 4166 1
= 4224 0
= 0 4173
= 4173 0
+ 619 616
+ 618 615
= 4229 609
+ 630 627
= 4231 633
+ 636 635
= 4233 638
imp 4232 4234
imp 721 4235
+ 647 644
= 4237 8
+ 651 650
= 4239 653
imp 4238 4240
imp 721 4241
all 4242
+ 664 661
= 4244 8
+ 668 667
= 4246 237
imp 4245 4247
imp 740 4248
all 4249
all 4250
+ 3517 104
= 4252 8
+ 3823 754
= 4254 237
imp 4253 4255
imp 740 4256
all 4257
all 4258
all 4259
spec 770 618 783
spec 4260 615 4261
spec 4251 54 4262
spec 4243 609 4263
spec 4236 0 4264
mp 721 4265 789
+ 617 614
= 4267 608
+ 725 724
= 4269 727
imp 2789 4270
imp 624 4271
= 2790 8
+ 734 733
= 4274 653
imp 4273 4275
imp 624 4276
all 4277
+ 744 743
= 4279 237
imp 2797 4280
imp 658 4281
all 4282
all 4283
+ 3573 681
= 4285 237
imp 1183 4286
imp 658 4287
all 4288
all 4289
all 4290
spec 697 617 710
spec 4291 614 4292
spec 4284 54 4293
spec 4278 608 4294
spec 4272 8 4295
mp 624 4296 716
spec 2830 20 2843
mp 624 4298 716
mp 721 4299 789
mp 4268 4297 4300
mp 4230 4266 4301
= 208 3755
+ 3755 0
= 4173 4304
imp 852 4305
imp 4303 4306
= 4186 11
imp 2388 4308
imp 231 4309
all 4310
= 2482 8
+ 2482 20
= 4313 11
imp 207 4314
imp 4312 4315
all 4316
all 4317
spec 214 21 529
spec 4318 176 4319
spec 4311 619 4320
spec 4307 616 4321
mp 826 4322 1336
mp 827 4323 1092
subst 4227 4228 610 4302 4324
refl 4216
law 4326
subst 4226 4216 610 4325 4327
= 4217 610
= 4166 1845
= 4224 1848
imp 1847 4331
imp 4330 4332
= 4184 8
+ 4184 1
= 4335 11
imp 1847 4336
imp 4334 4337
all 4338
= 4203 8
+ 4203 20
= 4341 11
imp 207 4342
imp 4340 4343
all 4344
all 4345
spec 214 4217 529
spec 4346 1 4347
spec 4339 610 4348
spec 4333 1761 4349
= 4166 0
+ 54 29
+ 54 4165
= 4353 0
= 29 1873
= 4165 0
= 4353 996
imp 4356 4357
imp 995 4358
= 4183 0
+ 54 4183
= 4361 11
imp 4360 4362
imp 1000 4363
all 4364
spec 1006 29 1007
spec 4365 855 4366
spec 4359 1873 4367
mp 993 4368 1043
+ 1493 1097
+ 1499 1106
= 4371 1875
imp 1104 4372
imp 624 4373
+ 1506 1116
= 4375 653
imp 1114 4376
imp 624 4377
all 4378
+ 1514 1127
= 4380 237
imp 1125 4381
imp 658 4382
all 4383
all 4384
+ 58 1136
+ 4386 681
= 4387 237
imp 1138 4388
imp 658 4389
all 4390
all 4391
all 4392
spec 697 1094 710
spec 4393 1096 4394
spec 4385 54 4395
spec 4379 618 4396
spec 4374 0 4397
mp 624 4398 716
mp 1100 4399 1228
+ 606 1101
= 127 4401
+ 4401 0
= 4165 4403
imp 207 4404
imp 4402 4405
= 125 8
= 4183 11
imp 1239 4408
imp 4407 4409
all 4410
= 582 8
+ 582 20
= 4413 11
imp 207 4414
imp 4412 4415
all 4416
all 4417
spec 214 28 529
spec 4418 8 4419
spec 4411 1493 4420
spec 4406 1097 4421
mp 1548 4422 1642
mp 1230 4423 1334
subst 4356 4370 1873 4400 4424
mp 4355 4369 4425
subst 4354 1874 610 1898 4426
spec 217 29 529
subst 4351 4352 610 4427 4428
mp 4329 4350 4429
mp 1843 4430 2065
subst 4225 1762 610 1842 4431
subst 4225 610 4216 4328 4432
mp 4222 4223 4433
intro 4434
mp 4182 4220 4435
= 536 125
imp 4437 86
all 4438
imp 4439 86
+ 125 8
= 4191 4441
imp 4442 86
all 4443
imp 4444 86
imp 169 4445
imp 4440 4446
+ 2482 0
= 4448 582
imp 4449 86
all 4450
imp 4451 86
+ 4313 0
+ 582 8
= 4453 4454
imp 4455 86
all 4456
imp 4457 86
imp 100 4458
imp 4452 4459
all 4460
+ 228 0
= 4462 104
imp 4463 86
all 4464
imp 4465 86
+ 228 20
+ 4467 0
= 4468 127
imp 4469 86
all 4470
imp 4471 86
imp 100 4472
imp 4466 4473
all 4474
all 4475
spec 136 21 529
spec 4476 28 4477
spec 4461 176 4478
spec 4447 8 4479
imp 830 540
spec 102 21 529
spec 4481 28 4482
mp 475 4483 529
mp 1706 4480 4484
mp 202 4485 529
mp 4178 4436 4486
mp 4171 4172 4487
intro 4488
mp 4162 4164 4489
mp 100 4161 4490
imp 2140 86
imp 4492 4157
spec 250 8 529
spec 4493 0 4494
+ 208 8
s 4496
+ 4497 0
= 4498 4496
imp 4499 86
all 4500
imp 4501 86
spec 164 22 529
+ 127 151
+ 4504 0
= 4505 4496
imp 4506 86
all 4507
imp 4508 86
= 4498 4504
imp 4510 86
all 4511
imp 4512 86
+ 230 20
s 4514
+ 4515 0
+ 125 280
= 4516 4517
imp 4518 86
all 4519
imp 4520 86
+ 4517 0
= 4522 8
imp 4523 86
all 4524
imp 4525 86
= 4516 8
imp 4527 86
all 4528
imp 4529 86
imp 4526 4530
imp 4521 4531
+ 2482 104
s 4533
+ 4534 0
= 4535 20
imp 4536 86
all 4537
imp 4538 86
= 4535 8
imp 4540 86
all 4541
imp 4542 86
imp 100 4543
imp 4539 4544
all 4545
+ 28 9
s 22
spec 117 4548 529
spec 4546 4547 4549
spec 4532 22 4550
+ 4548 1
= 4552 4547
spec 4511 1 529
+ 4497 1
= 4555 0
= 0 4504
= 4504 0
+ 606 614
+ 51 4559
+ 1493 4560
+ 1094 4559
= 4562 609
+ 607 626
+ 1101 4564
= 4565 633
+ 51 4564
+ 1499 4567
= 4568 638
imp 4566 4569
imp 624 4570
+ 628 643
+ 1111 4572
= 4573 8
+ 51 4572
+ 1506 4575
= 4576 653
imp 4574 4577
imp 624 4578
all 4579
+ 645 660
+ 1122 4581
= 4582 8
+ 51 4581
+ 1514 4584
= 4585 237
imp 4583 4586
imp 658 4587
all 4588
all 4589
spec 4393 4559 4394
spec 4590 54 4591
spec 4580 609 4592
spec 4571 0 4593
mp 624 4594 716
+ 58 626
+ 1157 4596
= 4597 727
imp 2789 4598
imp 721 4599
+ 58 643
+ 1165 4601
= 4602 653
imp 4273 4603
imp 721 4604
all 4605
+ 58 660
+ 1174 4607
= 4608 237
imp 2797 4609
imp 740 4610
all 4611
all 4612
spec 1191 614 1192
spec 4613 54 4614
spec 4606 608 4615
spec 4600 8 4616
mp 721 4617 789
mp 4268 4618 4300
mp 4563 4595 4619
= 9 4560
= 4504 4403
imp 2388 4622
imp 4402 4623
= 4517 11
imp 2859 4625
imp 4407 4626
all 4627
spec 4418 9 4419
spec 4628 1493 4629
spec 4624 4560 4630
mp 1548 4631 1642
+ 855 1097
+ 615 1096
= 4634 4559
+ 627 1102
= 4636 4564
+ 866 1106
= 4638 4567
imp 4637 4639
imp 912 4640
+ 644 1112
= 4642 8
+ 876 1116
= 4644 924
imp 4643 4645
imp 912 4646
all 4647
+ 661 1123
= 4649 8
+ 887 1127
= 4651 237
imp 4650 4652
imp 929 4653
all 4654
all 4655
+ 895 681
= 4657 237
imp 679 4658
imp 929 4659
all 4660
all 4661
all 4662
spec 953 615 954
spec 4663 1096 4664
spec 4656 1 4665
spec 4648 4559 4666
spec 4641 0 4667
mp 912 4668 960
+ 724 1158
= 4670 4596
imp 914 4671
imp 721 4672
+ 733 1166
= 4674 653
imp 921 4675
imp 721 4676
all 4677
+ 743 1175
= 4679 237
imp 931 4680
imp 740 4681
all 4682
all 4683
spec 761 856 784
spec 4684 54 4685
spec 4678 614 4686
spec 4673 8 4687
mp 721 4688 789
mp 910 4689 989
mp 4635 4669 4690
= 1001 996
imp 207 4692
imp 995 4693
spec 2424 855 2425
spec 4694 1097 4695
mp 993 4696 1043
mp 1230 4697 1334
subst 2389 4633 4560 4691 4698
subst 2388 853 4560 4699 2431
mp 4621 4632 4700
subst 4558 4561 610 4620 4701
refl 4547
law 4703
subst 4557 4547 610 4702 4704
= 4548 610
= 4497 1845
= 4555 1848
imp 1847 4708
imp 4707 4709
= 4515 8
+ 4515 1
= 4712 11
imp 1847 4713
imp 4711 4714
all 4715
= 4534 8
+ 4534 20
= 4718 11
imp 207 4719
imp 4717 4720
all 4721
all 4722
spec 214 4548 529
spec 4723 1 4724
spec 4716 610 4725
spec 4710 1761 4726
= 4497 0
+ 54 22
+ 54 4496
= 4730 0
= 22 1873
= 4496 0
= 4730 996
imp 4733 4734
imp 995 4735
= 4514 0
+ 54 4514
= 4738 11
imp 4737 4739
imp 1000 4740
all 4741
spec 1006 22 1007
spec 4742 855 4743
spec 4736 1873 4744
mp 993 4745 1043
+ 619 858
+ 618 857
= 4748 618
+ 636 867
= 4750 1875
imp 3661 4751
imp 721 4752
= 3662 8
+ 651 877
= 4755 653
imp 4754 4756
imp 721 4757
all 4758
+ 668 888
= 4760 237
imp 3669 4761
imp 740 4762
all 4763
all 4764
spec 4260 857 4261
spec 4765 54 4766
spec 4759 618 4767
spec 4753 0 4768
mp 721 4769 789
+ 725 915
= 4771 725
imp 1156 4772
imp 624 4773
= 3699 653
imp 1164 4775
imp 624 4776
all 4777
= 3703 237
imp 1173 4779
imp 658 4780
all 4781
all 4782
spec 4291 856 4292
spec 4783 54 4784
spec 4778 617 4785
spec 4774 8 4786
mp 624 4787 716
mp 1154 4788 1227
mp 4749 4770 4789
= 4496 4304
imp 96 4791
imp 4303 4792
= 4514 11
imp 207 4794
imp 231 4795
all 4796
spec 4318 0 4319
spec 4797 619 4798
spec 4793 858 4799
mp 826 4800 1336
mp 992 4801 1088
subst 4733 4747 1873 4790 4802
mp 4732 4746 4803
subst 4731 1874 610 1898 4804
spec 217 22 529
subst 4728 4729 610 4805 4806
mp 4706 4727 4807
mp 1843 4808 2065
subst 4556 1762 610 1842 4809
subst 4556 610 4547 4705 4810
mp 4553 4554 4811
intro 4812
mp 4513 4551 4813
+ 127 0
= 4815 208
imp 4816 86
all 4817
imp 4818 86
= 126 230
imp 4820 86
all 4821
imp 4822 86
+ 230 8
= 4522 4824
imp 4825 86
all 4826
imp 4827 86
imp 2140 4828
imp 4823 4829
+ 582 0
= 4831 2482
imp 4832 86
all 4833
imp 4834 86
+ 4413 0
+ 2482 8
= 4836 4837
imp 4838 86
all 4839
imp 4840 86
imp 100 4841
imp 4835 4842
all 4843
+ 226 119
+ 4845 0
= 4846 104
imp 4847 86
all 4848
imp 4849 86
+ 4845 20
+ 4851 0
= 4852 127
imp 4853 86
all 4854
imp 4855 86
imp 100 4856
imp 4850 4857
all 4858
all 4859
spec 136 28 529
spec 4860 21 4861
spec 4844 9 4862
spec 4830 0 4863
= 126 8
imp 4865 86
all 4866
imp 4867 86
imp 1549 4868
spec 102 28 529
spec 4869 21 4870
= 0 208
refl 21
law 4873
subst 4872 21 28 529 4874
mp 459 4871 4875
mp 4819 4864 4876
mp 169 4877 529
mp 4509 4814 4878
mp 4502 4503 4879
intro 4880
mp 248 4495 4881
mp 187 4491 4882
intro 4883
gen 4884
gen 4885
gen 4886
mp 479 529 4887
s 2158
+ 4889 0
= 4890 2158
imp 4891 86
all 4892
imp 4893 86
spec 164 10 529
+ 9 151
+ 4896 0
= 4897 2158
imp 4898 86
all 4899
imp 4900 86
= 4890 4896
imp 4902 86
all 4903
imp 4904 86
s 842
+ 4906 0
+ 151 280
= 4907 4908
imp 4909 86
all 4910
imp 4911 86
+ 4908 0
= 4913 8
imp 4914 86
all 4915
imp 4916 86
= 4907 8
imp 4918 86
all 4919
imp 4920 86
imp 4917 4921
imp 4912 4922
+ 258 104
s 4924
+ 4925 0
= 4926 20
imp 4927 86
all 4928
imp 4929 86
= 4926 8
imp 4931 86
all 4932
imp 4933 86
imp 100 4934
imp 4930 4935
all 4936
+ 176 9
s 10
spec 117 4939 529
spec 4937 4938 4940
spec 4923 10 4941
+ 4939 1
= 4943 4938
spec 4903 1 529
+ 4889 1
= 4946 0
s 54
+ 606 4948
+ 58 4949
= 0 4896
= 4896 0
+ 58 2167
+ 4953 2334
+ 2167 2160
= 4955 4949
+ 614 608
+ 607 4948
= 4957 4958
+ 58 614
+ 4960 2338
+ 58 4958
= 4961 4962
imp 4959 4963
imp 624 4964
+ 626 632
= 4966 8
+ 4596 1398
= 4968 653
imp 4967 4969
imp 624 4970
all 4971
+ 643 1355
= 4973 8
+ 4601 1405
= 4975 237
imp 4974 4976
imp 658 4977
all 4978
all 4979
+ 4607 681
= 4981 237
imp 2192 4982
imp 658 4983
all 4984
all 4985
all 4986
spec 697 2167 710
spec 4987 2160 4988
spec 4980 54 4989
spec 4972 4949 4990
spec 4965 0 4991
mp 624 4992 716
+ 54 54
= 4994 4948
+ 791 794
+ 58 4948
= 4996 4997
imp 4995 4998
imp 721 4999
= 4994 8
= 4996 653
imp 5001 5002
imp 721 5003
all 5004
= 4996 237
imp 5001 5006
imp 740 5007
all 5008
all 5009
spec 816 54 817
spec 5010 54 5011
spec 5005 4948 5012
spec 5000 8 5013
mp 721 5014 789
= 4994 0
s 623
= 5017 176
refl 5017
law 5019
subst 5018 623 54 716 5020
addS 54 1
law 5022
subst 5016 5017 4948 5021 5023
mp 4995 5015 5024
mp 4956 4993 5025
= 176 4953
= 9 4559
+ 4559 0
= 4896 5029
imp 2388 5030
imp 5028 5031
= 4908 11
imp 2859 5033
imp 835 5034
all 5035
spec 847 9 848
spec 5036 4953 5037
spec 5032 2334 5038
+ 2168 2233
+ 2167 2232
= 5041 2167
+ 2174 2238
= 5043 4960
imp 910 5044
imp 721 5045
= 913 8
= 4670 653
imp 5047 5048
imp 721 5049
all 5050
= 4674 237
imp 921 5052
imp 740 5053
all 5054
all 5055
spec 2199 2232 2200
spec 5056 54 5057
spec 5051 2167 5058
spec 5046 0 5059
mp 721 5060 789
spec 966 8 986
mp 912 5062 960
mp 624 5063 716
mp 5042 5061 5064
= 853 2213
imp 96 5066
imp 1011 5067
spec 1005 2168 1008
spec 5068 2233 5069
mp 2211 5070 2229
mp 2272 5071 2324
subst 854 5040 4953 5065 5072
subst 852 216 4953 5073 1091
mp 5027 5039 5074
mp 2372 5075 2432
subst 4952 4954 4950 5026 5076
refl 4938
law 5078
subst 4951 4938 4950 5077 5079
+ 51 2232
+ 4950 5081
+ 4949 2232
= 5083 4949
+ 4958 856
= 5085 4958
+ 51 856
+ 4962 5087
= 5088 4962
imp 5086 5089
imp 624 5090
+ 628 4948
+ 5092 862
= 5093 8
+ 58 5092
+ 5095 915
= 5096 653
imp 5094 5097
imp 624 5098
all 5099
+ 645 4948
+ 5101 872
= 5102 8
+ 58 5101
+ 5104 922
= 5105 237
imp 5103 5106
imp 658 5107
all 5108
all 5109
+ 662 4948
+ 5111 104
= 5112 8
+ 58 5111
+ 5114 681
= 5115 237
imp 5113 5116
imp 658 5117
all 5118
all 5119
all 5120
spec 697 4949 710
spec 5121 2232 5122
spec 5110 54 5123
spec 5100 4949 5124
spec 5091 0 5125
mp 624 5126 716
+ 4948 1
= 5128 4948
+ 4997 962
= 5130 4997
imp 5129 5131
imp 624 5132
= 5128 8
= 5130 653
imp 5134 5135
imp 624 5136
all 5137
= 5130 237
imp 5134 5139
imp 658 5140
all 5141
all 5142
+ 4948 104
= 5144 8
+ 4997 681
= 5146 237
imp 5145 5147
imp 658 5148
all 5149
all 5150
all 5151
spec 697 4948 710
spec 5152 1 5153
spec 5143 54 5154
spec 5138 4948 5155
spec 5133 8 5156
mp 624 5157 716
spec 3 4948 529
mp 5129 5158 5159
mp 5084 5127 5160
= 1 5081
= 4939 4950
+ 606 4958
= 4889 5164
+ 5164 0
= 4946 5166
imp 1847 5167
imp 5165 5168
= 4906 8
+ 4906 1
= 5171 11
imp 1847 5172
imp 5170 5173
all 5174
= 4925 8
+ 4925 20
= 5177 11
imp 207 5178
imp 5176 5179
all 5180
all 5181
spec 214 4939 529
spec 5182 1 5183
spec 5175 4950 5184
spec 5169 5081 5185
= 4889 0
+ 54 10
+ 54 2158
= 5189 0
+ 2168 2161
+ 2174 2177
= 5192 4962
imp 4959 5193
imp 721 5194
+ 724 727
= 5196 653
imp 4967 5197
imp 721 5198
all 5199
+ 733 1814
= 5201 237
imp 4974 5202
imp 740 5203
all 5204
all 5205
spec 2199 2160 2200
spec 5206 54 5207
spec 5200 4949 5208
spec 5195 0 5209
mp 721 5210 789
mp 4956 5211 5025
= 10 2161
= 5189 2213
imp 2159 5214
imp 1011 5215
= 842 0
+ 54 842
= 5218 11
imp 5217 5219
imp 1000 5220
all 5221
spec 1006 10 1007
spec 5222 2168 5223
spec 5216 2161 5224
mp 2211 5225 2229
mp 5213 5226 2435
subst 5190 5191 4950 5212 5227
spec 217 10 529
subst 5187 5188 4950 5228 5229
mp 5163 5186 5230
= 1 2232
spec 2048 2232 2049
spec 2053 1 2054
mp 2056 5234 2062
mp 5232 5233 5235
mp 5162 5231 5236
subst 4947 5082 4950 5161 5237
subst 4947 4950 4938 5080 5238
mp 4944 4945 5239
intro 5240
mp 4905 4942 5241
= 152 280
imp 5243 86
all 5244
imp 5245 86
+ 280 8
= 4913 5247
imp 5248 86
all 5249
imp 5250 86
imp 2140 5251
imp 5246 5252
= 281 258
imp 5254 86
all 5255
imp 5256 86
+ 258 8
= 1665 5258
imp 5259 86
all 5260
imp 5261 86
imp 100 5262
imp 5257 5263
all 5264
spec 1687 9 1688
spec 5265 9 5266
spec 5253 0 5267
mp 483 5268 529
mp 169 5269 529
mp 4901 5242 5270
mp 4894 4895 5271
intro 5272
mp 248 4495 5273
intro 5274
gen 5275
gen 5276
mp 486 529 5277
spec 197 0 529
spec 196 8 5279
mp 187 5280 5274
+ 8 20
s 5282
+ 5283 0
= 5284 5282
imp 5285 86
all 5286
imp 5287 86
spec 164 16 529
+ 20 9
+ 5290 0
= 5291 5282
imp 5292 86
all 5293
imp 5294 86
= 5284 5290
imp 5296 86
all 5297
imp 5298 86
+ 20 104
s 5300
+ 5301 0
+ 104 151
= 5302 5303
imp 5304 86
all 5305
imp 5306 86
+ 5303 0
= 5308 8
imp 5309 86
all 5310
imp 5311 86
= 5302 8
imp 5313 86
all 5314
imp 5315 86
imp 5312 5316
imp 5307 5317
+ 104 119
s 5319
+ 5320 0
= 5321 20
imp 5322 86
all 5323
imp 5324 86
= 5321 8
imp 5326 86
all 5327
imp 5328 86
imp 100 5329
imp 5325 5330
all 5331
+ 8 176
s 16
spec 117 5334 529
spec 5332 5333 5335
spec 5318 16 5336
+ 5334 1
= 5338 5333
spec 5297 1 529
+ 5283 1
= 5341 0
= 0 5290
= 5290 0
+ 2231 4953
+ 2169 2167
= 5346 2160
+ 2237 4960
= 5348 2177
imp 4268 5349
imp 721 5350
= 2788 8
= 4597 653
imp 5352 5353
imp 721 5354
all 5355
= 4602 237
imp 4273 5357
imp 740 5358
all 5359
all 5360
spec 2261 2167 2262
spec 5361 54 5362
spec 5356 2160 5363
spec 5351 0 5364
mp 721 5365 789
spec 2830 8 2843
mp 624 5367 716
mp 721 5368 789
mp 5347 5366 5369
= 5290 2275
imp 852 5371
imp 2274 5372
= 5303 11
imp 2388 5374
imp 206 5375
all 5376
spec 2033 176 2034
spec 5377 2231 5378
spec 5373 4953 5379
mp 2273 5380 2302
mp 5027 5381 5074
subst 5344 5345 2161 5370 5382
refl 5333
law 5384
subst 5343 5333 2161 5383 5385
+ 2161 5081
+ 2177 5087
= 5388 2177
imp 1395 5389
imp 624 5390
= 1810 653
imp 2343 5392
imp 624 5393
all 5394
= 1815 237
imp 1404 5396
imp 658 5397
all 5398
all 5399
+ 1820 681
= 5401 237
imp 2354 5402
imp 658 5403
all 5404
all 5405
all 5406
spec 697 2160 710
spec 5407 2232 5408
spec 5400 54 5409
spec 5395 2160 5410
spec 5391 0 5411
mp 624 5412 716
mp 2337 5413 2370
= 5334 2161
= 5283 609
+ 609 0
= 5341 5417
imp 1847 5418
imp 5416 5419
= 5301 8
+ 5301 1
= 5422 11
imp 1847 5423
imp 5421 5424
all 5425
= 5320 8
+ 5320 20
= 5428 11
imp 207 5429
imp 5427 5430
all 5431
all 5432
spec 214 5334 529
spec 5433 1 5434
spec 5426 2161 5435
spec 5420 5081 5436
= 5283 0
+ 54 16
+ 54 5282
= 5440 0
= 16 2170
= 5282 0
= 5440 2213
imp 5443 5444
imp 1011 5445
= 5300 0
+ 54 5300
= 5448 11
imp 5447 5449
imp 1000 5450
all 5451
spec 1006 16 1007
spec 5452 2168 5453
spec 5446 2170 5454
mp 2211 5455 2229
+ 2233 2231
+ 2232 2169
= 5458 2169
+ 2238 2237
= 5460 2175
imp 1957 5461
imp 624 5462
= 1958 8
= 1960 653
imp 5464 5465
imp 624 5466
all 5467
= 1966 237
imp 1965 5469
imp 658 5470
all 5471
all 5472
+ 883 104
= 5474 8
+ 1175 681
= 5476 237
imp 5475 5477
imp 658 5478
all 5479
all 5480
all 5481
spec 697 2232 710
spec 5482 2169 5483
spec 5473 54 5484
spec 5468 2169 5485
spec 5463 0 5486
mp 624 5487 716
spec 1998 8 2018
mp 721 5489 789
mp 912 5490 960
mp 5459 5488 5491
= 8 1096
+ 1096 0
= 5282 5494
imp 207 5495
imp 5493 5496
= 5300 11
imp 1239 5498
imp 40 5499
all 5500
spec 214 0 529
spec 213 8 5502
spec 5501 2233 5503
spec 5497 2231 5504
mp 2272 5505 2324
mp 2273 5506 2302
subst 5443 5457 2170 5492 5507
mp 5442 5456 5508
subst 5441 2171 2161 2209 5509
spec 217 16 529
subst 5438 5439 2161 5510 5511
mp 5415 5437 5512
mp 5162 5513 5236
subst 5342 5387 2161 5414 5514
subst 5342 2161 5333 5386 5515
mp 5339 5340 5516
intro 5517
mp 5299 5337 5518
= 5308 21
imp 5520 86
all 5521
imp 5522 86
imp 169 5523
imp 109 5524
+ 227 0
= 5526 104
imp 5527 86
all 5528
imp 5529 86
= 4088 127
imp 5531 86
all 5532
imp 5533 86
imp 100 5534
imp 5530 5535
all 5536
all 5537
spec 136 8 529
spec 5538 0 5539
spec 134 176 5540
spec 5525 8 5541
mp 100 5542 529
mp 202 5543 529
mp 5295 5519 5544
mp 5288 5289 5545
intro 5546
mp 4162 4164 5547
mp 100 5281 5548
intro 5549
intro 5550
gen 5551
gen 5552
mp 490 529 5553
imp 156 86
= 10 280
imp 5556 86
all 5557
imp 5558 86
imp 4492 5559
spec 204 9 529
spec 5560 176 5561
s 5290
+ 5563 0
= 5564 5290
imp 5565 86
all 5566
imp 5567 86
spec 164 5333 529
= 4897 5290
imp 5570 86
all 5571
imp 5572 86
= 5564 4896
imp 5574 86
all 5575
imp 5576 86
s 5303
+ 5578 0
= 5579 4908
imp 5580 86
all 5581
imp 5582 86
= 5579 8
imp 5584 86
all 5585
imp 5586 86
imp 4917 5587
imp 5583 5588
+ 119 280
s 5590
+ 5591 0
= 5592 20
imp 5593 86
all 5594
imp 5595 86
= 5592 8
imp 5597 86
all 5598
imp 5599 86
imp 100 5600
imp 5596 5601
all 5602
s 5333
spec 117 5604 529
spec 5603 4938 5605
spec 5589 5333 5606
+ 5604 1
= 5608 4938
spec 5575 1 529
+ 5563 1
= 5611 0
= 5604 4950
= 5563 5164
= 5611 5166
imp 1847 5615
imp 5614 5616
= 5578 8
+ 5578 1
= 5619 11
imp 1847 5620
imp 5618 5621
all 5622
= 5591 8
+ 5591 20
= 5625 11
imp 207 5626
imp 5624 5627
all 5628
all 5629
spec 214 5604 529
spec 5630 1 5631
spec 5623 4950 5632
spec 5617 5081 5633
= 5563 0
+ 54 5333
+ 54 5290
= 5637 0
= 5333 2161
= 5637 2213
imp 5344 5640
imp 1011 5641
= 5303 0
+ 54 5303
= 5644 11
imp 5643 5645
imp 1000 5646
all 5647
spec 1006 5333 1007
spec 5648 2168 5649
spec 5642 2161 5650
mp 2211 5651 2229
mp 5639 5652 5383
subst 5638 5191 4950 5212 5653
spec 217 5333 529
subst 5635 5636 4950 5654 5655
mp 5613 5634 5656
mp 5162 5657 5236
subst 5612 5082 4950 5161 5658
subst 5612 4950 4938 5080 5659
mp 5609 5610 5660
intro 5661
mp 5577 5607 5662
= 4913 127
imp 5664 86
all 5665
imp 5666 86
imp 2140 5667
imp 323 5668
spec 2088 9 2089
spec 5669 176 5670
mp 202 5671 529
mp 156 5672 529
mp 5573 5663 5673
mp 5568 5569 5674
intro 5675
mp 5555 5562 5676
intro 5677
gen 5678
gen 5679
mp 499 529 5680
imp 248 483
spec 204 176 529
spec 5682 0 5683
spec 164 0 529
= 152 151
imp 5686 86
all 5687
imp 5688 86
imp 169 169
imp 5689 5690
= 281 20
imp 5692 86
all 5693
imp 5694 86
imp 100 2140
imp 5695 5696
all 5697
spec 117 176 529
spec 5698 176 5699
spec 5691 0 5700
+ 176 1
= 5702 176
spec 501 1 529
+ 9 1
= 5705 0
= 0 9
spec 797 0 820
mp 721 5708 789
mp 624 5709 716
= 0 792
= 54 791
+ 2167 0
= 853 5713
imp 96 5714
imp 2225 5715
spec 1005 791 1008
spec 5716 792 5717
spec 1015 54 1017
mp 1029 5719 1040
mp 5712 5718 5720
= 0 2169
= 2169 0
= 2169 2
refl 792
law 5725
subst 5724 58 0 1082 5726
subst 5723 2 0 1049 5727
subst 5722 792 0 5728 5726
mp 5711 5721 5729
subst 854 793 794 5710 5730
subst 852 216 794 5731 1091
refl 176
law 5733
subst 5707 176 794 5732 5734
spec 1439 0 1459
mp 624 5736 716
mp 624 5737 716
= 1 962
= 176 794
= 9 2160
+ 2160 0
= 5705 5742
imp 1847 5743
imp 5741 5744
+ 151 1
= 5746 11
imp 1847 5747
imp 835 5748
all 5749
spec 847 1 848
spec 5750 794 5751
spec 5745 962 5752
mp 5740 5753 5732
spec 2048 1 2049
mp 2056 5755 2062
mp 5739 5754 5756
subst 5706 1436 794 5738 5757
subst 5706 794 176 5735 5758
mp 5703 5704 5759
intro 5760
mp 503 5701 5761
mp 163 5762 529
mp 163 5685 5763
intro 5764
mp 164 5684 5765
gen 5766
mp 504 5681 5767
intro 5768
mp 507 5554 5769
intro 5770
mp 510 5278 5771
intro 5772
mp 513 4888 5773
intro 5774
mp 516 4153 5775
intro 5776
mp 519 2446 5777
intro 5778
mp 522 2102 5779
intro 5780
mp 525 1702 5781
intro 5782
mp 528 529 5783
= 8 8
imp 313 5785
= 325 20
imp 5787 86
all 5788
imp 5789 86
imp 5790 86
imp 323 5791
imp 5792 86
imp 319 5793
imp 5794 86
imp 5786 5795
imp 5796 86
= 104 1
= 8 20
imp 5798 5799
= 216 119
imp 5801 86
all 5802
imp 5803 86
* 119 0
+ 5805 20
= 5806 104
imp 5807 86
all 5808
imp 5809 86
imp 5810 86
imp 1657 5811
imp 5812 86
imp 5804 5813
imp 5814 86
imp 5800 5815
imp 5816 86
= 0 20
imp 5798 5818
+ 5805 8
= 5820 104
imp 5821 86
all 5822
imp 5823 86
imp 5824 86
imp 2456 5825
imp 5826 86
imp 5804 5827
imp 5828 86
imp 5819 5829
imp 5830 86
imp 5831 96
imp 5817 5832
= 119 1
imp 5834 314
= 216 227
imp 5836 86
all 5837
imp 5838 86
= 152 227
imp 5840 86
all 5841
imp 5842 86
+ 234 20
= 5844 119
imp 5845 86
all 5846
imp 5847 86
imp 5848 86
imp 5843 5849
imp 5850 86
imp 5839 5851
imp 5852 86
imp 5835 5853
imp 5854 86
imp 5834 337
+ 234 8
= 5857 119
imp 5858 86
all 5859
imp 5860 86
imp 5861 86
imp 295 5862
imp 5863 86
imp 5839 5864
imp 5865 86
imp 5856 5866
imp 5867 86
imp 5868 96
imp 5855 5869
all 5870
= 8 119
imp 313 5872
= 325 227
imp 5874 86
all 5875
imp 5876 86
imp 5877 86
imp 323 5878
imp 5879 86
imp 319 5880
imp 5881 86
imp 5873 5882
imp 5883 86
= 0 119
imp 313 5885
= 343 227
imp 5887 86
all 5888
imp 5889 86
imp 5890 86
imp 342 5891
imp 5892 86
imp 319 5893
imp 5894 86
imp 5886 5895
imp 5896 86
imp 5897 96
imp 5884 5898
all 5899
all 5900
spec 359 8 529
spec 5901 20 5902
spec 5871 0 5903
spec 5833 8 5904
mp 373 5905 529
refl 8
law 5907
intro 5908
mp 5786 529 5909
mp 323 529 529
* 20 1
+ 5912 8
= 5913 8
spec 5788 1 529
* 104 1
+ 5916 20
= 5917 0
= 5917 45
mul0 20
law 5920
refl 5913
law 5922
subst 5919 5912 1 5921 5923
subst 5918 1302 8 1303 5924
mp 5914 5915 5925
intro 5926
mp 5790 5911 5927
intro 5928
intro 5929
mp 5794 5910 5930
intro 5931
mp 5797 5906 5932
intro 5933
intro 5934
gen 5935
gen 5936
gen 5937
mp 378 529 5938
= 1 8
imp 379 5940
+ 73 1
= 5942 20
imp 5943 86
all 5944
imp 5945 86
imp 5946 86
imp 384 5947
imp 5948 86
imp 384 5949
imp 5950 86
imp 5941 5951
imp 5952 86
imp 313 5799
= 325 104
imp 5955 86
all 5956
imp 5957 86
imp 5958 86
imp 323 5959
imp 5960 86
imp 319 5961
imp 5962 86
imp 5954 5963
imp 5964 86
imp 313 5818
= 343 104
imp 5967 86
all 5968
imp 5969 86
imp 5970 86
imp 342 5971
imp 5972 86
imp 319 5973
imp 5974 86
imp 5966 5975
imp 5976 86
imp 5977 96
imp 5965 5978
imp 5798 314
= 5806 119
imp 5981 86
all 5982
imp 5983 86
imp 5984 86
imp 1657 5985
imp 5986 86
imp 5804 5987
imp 5988 86
imp 5980 5989
imp 5990 86
imp 5798 337
= 5820 119
imp 5993 86
all 5994
imp 5995 86
imp 5996 86
imp 2456 5997
imp 5998 86
imp 5804 5999
imp 6000 86
imp 5992 6001
imp 6002 86
imp 6003 96
imp 5991 6004
all 6005
spec 5901 8 5902
spec 6006 0 6007
spec 5979 1 6008
mp 395 6009 529
subst 5818 8 1 529 5908
intro 6011
mp 5941 529 6012
mp 384 529 529
* 8 54
+ 6015 1
= 6016 8
spec 5944 54 529
* 20 54
+ 6019 1
= 6020 0
= 6020 2
spec 56 8 529
refl 6016
law 6024
subst 6022 6015 8 6023 6025
subst 6021 1308 8 1310 6026
mp 6017 6018 6027
intro 6028
mp 5946 6014 6029
intro 6030
intro 6031
mp 5950 6013 6032
intro 6033
mp 5953 6010 6034
intro 6035
intro 6036
gen 6037
gen 6038
mp 399 529 6039
= 8 21
imp 313 6041
= 325 208
imp 6043 86
all 6044
imp 6045 86
imp 6046 86
imp 323 6047
imp 6048 86
imp 319 6049
imp 6050 86
imp 6042 6051
imp 6052 86
= 8 208
imp 5798 6054
= 5806 230
imp 6056 86
all 6057
imp 6058 86
imp 6059 86
imp 1657 6060
imp 6061 86
imp 5804 6062
imp 6063 86
imp 6055 6064
imp 6065 86
imp 5798 4872
= 5820 230
imp 6068 86
all 6069
imp 6070 86
imp 6071 86
imp 2456 6072
imp 6073 86
imp 5804 6074
imp 6075 86
imp 6067 6076
imp 6077 86
imp 6078 96
imp 6066 6079
= 8 230
imp 5834 6081
= 5844 2482
imp 6083 86
all 6084
imp 6085 86
imp 6086 86
imp 5843 6087
imp 6088 86
imp 5839 6089
imp 6090 86
imp 6082 6091
imp 6092 86
= 0 230
imp 5834 6094
= 5857 2482
imp 6096 86
all 6097
imp 6098 86
imp 6099 86
imp 295 6100
imp 6101 86
imp 5839 6102
imp 6103 86
imp 6095 6104
imp 6105 86
imp 6106 96
imp 6093 6107
all 6108
= 8 2482
imp 313 6110
= 325 228
imp 6112 86
all 6113
imp 6114 86
imp 6115 86
imp 323 6116
imp 6117 86
imp 319 6118
imp 6119 86
imp 6111 6120
imp 6121 86
= 0 2482
imp 313 6123
= 343 228
imp 6125 86
all 6126
imp 6127 86
imp 6128 86
imp 342 6129
imp 6130 86
imp 319 6131
imp 6132 86
imp 6124 6133
imp 6134 86
imp 6135 96
imp 6122 6136
all 6137
all 6138
spec 359 21 529
spec 6139 20 6140
spec 6109 0 6141
spec 6080 8 6142
mp 412 6143 529
= 1257 45
refl 20
law 6146
subst 337 20 1 529 6147
refl 1302
law 6149
subst 6145 1 20 6148 6150
= 0 1257
subst 6152 1302 8 1303 6150
subst 207 1302 21 6151 6153
intro 6154
mp 6042 529 6155
+ 6019 8
= 6157 21
spec 6044 54 529
* 104 54
+ 6160 20
= 6161 0
+ 0 104
= 105 6163
spec 18 20 529
spec 6164 8 6165
subst 4872 21 5282 6166 4874
= 6161 45
spec 56 20 529
refl 6157
law 6170
subst 6168 6019 20 6169 6171
subst 6162 21 5282 6166 6172
subst 6162 5282 21 6167 6173
mp 6158 6159 6174
intro 6175
mp 6046 5911 6176
intro 6177
intro 6178
mp 6050 6156 6179
intro 6180
mp 6053 6144 6181
intro 6182
intro 6183
gen 6184
gen 6185
gen 6186
mp 416 529 6187
imp 379 2056
= 5942 1
imp 6190 86
all 6191
imp 6192 86
imp 6193 86
imp 384 6194
imp 6195 86
imp 384 6196
imp 6197 86
imp 6189 6198
imp 6199 86
imp 313 379
= 325 1
imp 6202 86
all 6203
imp 6204 86
imp 6205 86
imp 323 6206
imp 6207 86
imp 319 6208
imp 6209 86
imp 6201 6210
imp 6211 86
imp 313 174
= 343 1
imp 6214 86
all 6215
imp 6216 86
imp 6217 86
imp 342 6218
imp 6219 86
imp 319 6220
imp 6221 86
imp 6213 6222
imp 6223 86
imp 6224 96
imp 6212 6225
imp 5798 379
= 5806 1
imp 6228 86
all 6229
imp 6230 86
imp 6231 86
imp 1657 6232
imp 6233 86
imp 5804 6234
imp 6235 86
imp 6227 6236
imp 6237 86
imp 5798 174
= 5820 1
imp 6240 86
all 6241
imp 6242 86
imp 6243 86
imp 2456 6244
imp 6245 86
imp 5804 6246
imp 6247 86
imp 6239 6248
imp 6249 86
imp 6250 96
imp 6238 6251
all 6252
all 6226
all 6254
spec 359 1 529
spec 6255 8 6256
spec 6253 0 6257
spec 6226 1 6258
mp 428 6259 529
intro 2062
mp 6189 529 6261
* 8 1
+ 6263 1
= 6264 1
spec 6191 1 529
+ 5912 1
= 6267 0
= 6267 2
mul0 8
law 6270
refl 6264
law 6272
subst 6269 6263 1 6271 6273
subst 6268 911 1 1055 6274
mp 6265 6266 6275
intro 6276
mp 6193 6014 6277
intro 6278
intro 6279
mp 6197 6262 6280
intro 6281
mp 6200 6260 6282
intro 6283
gen 6284
gen 6285
mp 431 6188 6286
intro 6287
mp 434 6040 6288
intro 6289
mp 437 5939 6290
intro 6291
mp 440 5784 6292
intro 6293
intro 6294
imp 313 86
imp 2081 327
imp 6297 86
= 5806 227
imp 6299 86
all 6300
imp 6301 86
imp 6302 86
imp 1657 6303
imp 6304 86
= 104 20
imp 285 6300
imp 6307 86
imp 6306 86
imp 96 6309
= 259 227
imp 6311 86
all 6312
imp 6313 86
+ 296 104
= 6315 227
imp 6316 86
imp 6314 6317
imp 6318 86
+ 260 0
= 6320 226
imp 6321 86
all 6322
imp 6323 86
* 227 20
+ 6325 119
= 6326 226
imp 6327 86
imp 6324 6328
imp 6329 86
= 10 226
imp 6331 86
all 6332
imp 6333 86
* 227 8
+ 6335 0
= 6336 226
imp 6337 86
imp 6334 6338
imp 6339 86
imp 2673 86
imp 40 6341
imp 6342 86
imp 6340 6343
imp 6330 6344
s 226
+ 6346 0
= 6347 2573
imp 6348 86
all 6349
imp 6350 86
* 226 104
+ 6352 227
= 6353 2573
imp 6354 86
imp 6351 6355
imp 6356 86
= 10 2573
imp 6358 86
all 6359
imp 6360 86
* 226 8
+ 6362 0
= 6363 2573
imp 6364 86
imp 6361 6365
imp 6366 86
= 227 0
imp 6368 86
imp 206 6369
imp 6370 86
imp 6367 6371
imp 6357 6372
all 6373
v n8
= 281 6375
imp 6376 86
all 6377
imp 6378 86
* 2573 119
+ 6380 20
= 6381 6375
imp 6382 86
imp 6379 6383
imp 6384 86
= 10 6375
imp 6386 86
all 6387
imp 6388 86
* 2573 8
+ 6390 0
= 6391 6375
imp 6392 86
imp 6389 6393
imp 6394 86
imp 1238 302
imp 6396 86
imp 6395 6397
imp 6385 6398
all 6399
all 6400
v n9
= 281 6402
imp 6403 86
all 6404
imp 6405 86
* 6375 104
+ 6407 20
= 6408 6402
imp 6409 86
imp 6406 6410
imp 6411 86
= 10 6402
imp 6413 86
all 6414
imp 6415 86
* 6375 8
+ 6417 0
= 6418 6402
imp 6419 86
imp 6416 6420
imp 6421 86
imp 6422 304
imp 6412 6423
all 6424
all 6425
all 6426
v n10
= 287 6428
imp 6429 86
imp 285 6430
imp 6431 86
= 297 6428
imp 6433 86
imp 295 6434
imp 6435 86
imp 6436 304
imp 6432 6437
all 6438
all 6439
all 6440
all 6441
spec 311 227 529
spec 6442 119 6443
spec 6427 8 6444
spec 6401 104 6445
spec 6374 0 6446
spec 6345 20 6447
mp 6319 6448 529
mp 6308 6449 529
mp 6306 529 529
intro 6451
intro 6452
mp 6310 6450 6453
intro 6454
dne 6455
intro 6456
mp 285 529 529
mp 6299 6458 529
intro 6459
mp 6308 6457 6460
mp 6306 529 6461
intro 6462
gen 6463
mp 6301 529 6464
intro 6465
dne 6466
intro 6467
mp 6302 529 529
intro 6469
intro 6470
mp 6304 529 6471
intro 6472
dne 6473
mp 6302 6468 6474
intro 6475
mp 1657 529 529
intro 6477
intro 6478
mp 6304 529 6479
intro 6480
dne 6481
mp 1657 6476 6482
intro 6483
imp 5798 5872
imp 5804 6305
imp 6486 86
imp 6485 6487
mp 6486 529 529
intro 6489
intro 6490
mp 6488 529 6491
intro 6492
dne 6493
= 1 104
imp 6495 86
= 5 119
imp 6497 86
all 6498
imp 6499 86
imp 1847 86
imp 6501 255
imp 94 6502
spec 193 1 529
spec 6503 104 6504
spec 94 104 529
mp 6500 6505 6506
subst 174 1 104 529 2062
mp 5798 529 6508
intro 6509
mp 6496 6507 6510
mp 5804 6494 6511
mp 6305 6484 6512
intro 6513
mp 2081 529 529
mp 326 6515 529
intro 6516
mp 6298 6514 6517
mp 40 529 6518
intro 6519
gen 6520
mp 328 529 6521
intro 6522
dne 6523
intro 6524
mp 329 529 529
intro 6526
intro 6527
mp 331 529 6528
intro 6529
dne 6530
mp 329 6525 6531
intro 6532
intro 5911
intro 6534
mp 331 529 6535
intro 6536
dne 6537
mp 323 6533 6538
intro 6539
mp 333 529 529
intro 6541
intro 6542
mp 335 529 6543
intro 6544
dne 6545
= 1 20
imp 6547 86
= 5 104
imp 6549 86
all 6550
imp 6551 86
spec 6503 20 6504
spec 94 20 529
mp 6552 6553 6554
subst 174 1 20 529 2062
mp 313 529 6556
intro 6557
mp 6548 6555 6558
mp 319 6546 6559
mp 332 6540 6560
mp 96 529 6561
intro 6562
mp 338 529 529
intro 6564
intro 6565
mp 353 529 6566
intro 6567
dne 6568
mp 313 6569 529
refl 0
law 6571
subst 361 0 104 6570 6572
mp 315 529 529
intro 6574
intro 6575
mp 335 529 6576
intro 6577
dne 6578
mp 313 6579 529
subst 207 104 0 6573 6580
mp 96 529 6581
intro 6582
mp 6296 6563 6583
intro 6584
dne 6585
intro 6586
intro 6587
gen 6588
gen 6589
gen 6590
gen 6591
mp 360 6295 6592
intro 6593
= 227 176
imp 6595 86
all 6596
spec 256 119 529
= 216 280
imp 6599 86
all 6600
imp 6601 86
= 216 258
imp 6603 86
all 6604
imp 6605 86
imp 2150 255
imp 6606 6607
imp 100 255
imp 384 6609
all 6610
spec 117 54 529
spec 6611 151 6612
spec 6608 119 6613
= 216 9
imp 6615 86
all 6616
imp 6617 86
imp 94 6618
spec 158 1 529
spec 6619 20 6620
mp 6552 6621 6554
mp 6602 6614 6622
intro 6458
intro 6624
mp 290 529 6625
intro 6626
dne 6627
mp 285 6623 6628
mp 5839 6598 6629
= 119 20
imp 206 86
imp 6631 6632
imp 6633 86
= 259 9
imp 6635 86
all 6636
imp 6637 86
* 176 119
+ 6639 104
= 6640 226
imp 6641 86
imp 6638 6642
imp 6643 86
* 176 20
+ 6645 8
= 6646 226
imp 6647 86
imp 156 6648
imp 6649 86
= 105 227
imp 6651 86
all 6652
imp 6653 86
+ 226 0
= 6655 8
imp 6656 86
all 6657
imp 6658 86
= 11 226
imp 6660 86
all 6661
imp 6662 86
imp 6663 6368
imp 6659 6664
spec 197 119 529
spec 6665 20 6666
= 281 151
imp 6668 86
all 6669
imp 6670 86
* 9 104
+ 6672 20
= 6673 2573
+ 61 119
= 6675 2573
= 11 119
imp 6677 86
all 6678
imp 6679 86
imp 6676 6680
imp 6674 6681
imp 6671 6682
= 259 280
imp 6684 86
all 6685
imp 6686 86
* 151 8
+ 6688 104
= 6689 6375
* 151 0
+ 6691 227
= 6692 6375
imp 6693 187
imp 6690 6694
imp 6687 6695
all 6696
= 6320 258
imp 6698 86
all 6699
imp 6700 86
* 280 8
+ 6702 119
= 6703 6402
* 280 0
+ 6705 20
= 6706 6402
imp 6707 187
imp 6704 6708
imp 6701 6709
all 6710
all 6711
= 266 6428
= 269 6428
imp 6714 187
imp 6713 6715
imp 264 6716
all 6717
all 6718
all 6719
v n11
= 266 6721
= 269 6721
imp 6723 187
imp 6722 6724
imp 264 6725
all 6726
all 6727
all 6728
all 6729
spec 278 226 529
spec 6730 0 6731
spec 6720 8 6732
spec 6712 104 6733
spec 6697 20 6734
spec 6683 119 6735
mp 156 6736 529
mp 6647 6737 529
mp 6641 6738 529
mp 5530 6667 6739
= 6320 151
imp 6741 86
all 6742
imp 6743 86
* 9 227
+ 6745 119
= 6746 2573
+ 61 20
= 6748 2573
imp 6749 6663
imp 6747 6750
imp 6744 6751
= 6347 280
imp 6753 86
all 6754
imp 6755 86
+ 6688 227
= 6757 6375
+ 6691 104
= 6759 6375
imp 6760 187
imp 6758 6761
imp 6756 6762
all 6763
s 2573
+ 6765 0
= 6766 258
imp 6767 86
all 6768
imp 6769 86
+ 6702 226
= 6771 6402
imp 6772 6708
imp 6770 6773
all 6774
all 6775
spec 6720 104 6732
spec 6776 8 6777
spec 6764 119 6778
spec 6752 20 6779
mp 6638 6780 529
mp 6641 6781 529
mp 6647 6782 529
mp 6654 6740 6783
mp 6631 529 6784
+ 6639 8
= 6640 6786
+ 0 119
= 6788 45
imp 6789 6631
+ 0 227
= 6791 16
imp 6792 1244
all 6793
spec 49 104 529
spec 6794 8 6795
spec 6790 6639 6796
= 6746 0
= 2573 0
= 6673 6748
= 0 227
refl 119
law 6802
subst 6801 119 20 6784 6803
refl 6646
law 6805
subst 6800 20 119 6804 6806
= 0 6673
subst 6808 6646 226 529 6806
subst 6799 6646 6786 6807 6809
subst 6798 226 6786 6810 529
mp 6787 6797 6811
mp 206 6785 6812
intro 6813
intro 6814
mp 6647 529 529
intro 6816
intro 6817
mp 6649 529 6818
intro 6819
dne 6820
mp 6647 6815 6821
intro 6822
mp 156 529 529
intro 6824
intro 6825
mp 6649 529 6826
intro 6827
dne 6828
mp 156 6823 6829
intro 6830
* 0 104
+ 6832 20
= 6833 2573
imp 6834 86
imp 2140 6835
imp 6836 86
subst 6837 227 176 529 529
mp 6650 6831 6838
intro 6839
mp 6641 529 529
intro 6841
intro 6842
mp 6643 529 6843
intro 6844
dne 6845
mp 6641 6840 6846
intro 6847
mp 6638 529 529
intro 6849
intro 6850
mp 6643 529 6851
intro 6852
dne 6853
mp 6638 6848 6854
intro 6855
= 6320 8
imp 6857 86
all 6858
imp 6859 86
* 0 227
+ 6861 119
= 6862 2573
imp 6863 86
imp 6860 6864
imp 6865 86
subst 6866 227 176 529 529
mp 6644 6856 6867
mp 6634 529 6868
intro 6869
gen 6870
mp 6597 6630 6871
intro 6872
dne 6873
intro 6874
intro 6875
gen 6876
gen 6877
gen 6878
gen 6879
gen 6880
gen 6881
mp 312 6594 6882
intro 6883
* 260 20
+ 6885 119
s 6886
+ 6887 0
= 6888 6886
imp 6889 86
all 6890
imp 6891 86
spec 164 266 529
* 260 8
+ 6894 104
+ 6895 0
= 6896 6886
imp 6897 86
all 6898
imp 6899 86
= 6888 6895
imp 6901 86
all 6902
imp 6903 86
* 6346 104
+ 6905 227
s 6906
+ 6907 0
* 6346 20
+ 6909 119
= 6908 6910
imp 6911 86
all 6912
imp 6913 86
+ 6910 0
= 6915 8
imp 6916 86
all 6917
imp 6918 86
= 6908 8
imp 6920 86
all 6921
imp 6922 86
imp 6919 6923
imp 6914 6924
* 6765 119
+ 6926 226
s 6927
+ 6928 0
= 6929 20
imp 6930 86
all 6931
imp 6932 86
= 6929 8
imp 6934 86
all 6935
imp 6936 86
imp 100 6937
imp 6933 6938
all 6939
s 266
spec 117 6941 529
spec 6940 269 6942
spec 6925 266 6943
+ 6885 260
+ 6945 0
= 6946 6895
imp 6947 86
all 6948
imp 6949 86
= 6888 6945
imp 6951 86
all 6952
imp 6953 86
+ 6905 6346
= 6908 6955
imp 6956 86
all 6957
imp 6958 86
+ 6955 0
= 6960 8
imp 6961 86
all 6962
imp 6963 86
imp 6964 6923
imp 6959 6965
+ 265 258
spec 6940 6967 6942
spec 6966 269 6968
+ 6885 258
+ 6970 0
= 6971 6945
imp 6972 86
all 6973
imp 6974 86
= 6888 6970
imp 6976 86
all 6977
imp 6978 86
+ 6905 260
= 6908 6980
imp 6981 86
all 6982
imp 6983 86
+ 6980 0
= 6985 8
imp 6986 86
all 6987
imp 6988 86
imp 6989 6923
imp 6984 6990
+ 265 280
spec 6940 6992 6942
spec 6991 6967 6993
= 6941 6992
= 6887 0
imp 6996 6923
spec 102 6941 529
spec 6997 6992 6998
= 0 6970
addS 265 104
law 7001
refl 6992
law 7003
subst 7000 6992 6941 7002 7004
mp 6995 6999 7005
mp 6979 6994 7006
+ 6885 0
= 7008 6885
imp 7009 86
all 7010
imp 7011 86
+ 6905 0
= 7013 6905
imp 7014 86
all 7015
imp 7016 86
+ 6905 8
= 6985 7018
imp 7019 86
all 7020
imp 7021 86
imp 6860 7022
imp 7017 7023
+ 6926 0
= 7025 6926
imp 7026 86
all 7027
imp 7028 86
+ 6926 20
+ 7030 0
+ 6926 8
= 7031 7032
imp 7033 86
all 7034
imp 7035 86
imp 100 7036
imp 7029 7037
all 7038
s 6375
* 7040 227
+ 7041 0
= 7042 104
imp 7043 86
all 7044
imp 7045 86
+ 7041 20
+ 7047 0
= 7048 127
imp 7049 86
all 7050
imp 7051 86
imp 100 7052
imp 7046 7053
all 7054
all 7055
spec 136 265 529
spec 7056 265 7057
spec 7039 280 7058
spec 7024 258 7059
spec 89 265 529
mp 7012 7060 7061
mp 264 7062 529
mp 6975 7007 7063
mp 6954 6969 7064
+ 6894 0
= 7066 6895
imp 7067 86
all 7068
imp 7069 86
= 6946 6894
imp 7071 86
all 7072
imp 7073 86
= 6960 6909
imp 7075 86
all 7076
imp 7077 86
+ 6909 0
= 7079 8
imp 7080 86
all 7081
imp 7082 86
imp 7083 6964
imp 7078 7084
+ 6926 6765
+ 7086 0
= 7087 20
imp 7088 86
all 7089
imp 7090 86
= 7087 8
imp 7092 86
all 7093
imp 7094 86
imp 100 7095
imp 7091 7096
all 7097
spec 117 6967 529
spec 7098 268 7099
spec 7085 269 7100
* 260 151
+ 7102 0
= 7103 6894
imp 7104 86
all 7105
imp 7106 86
= 6946 7102
imp 7108 86
all 7109
imp 7110 86
* 6346 280
= 6960 7112
imp 7113 86
all 7114
imp 7115 86
+ 7112 0
= 7117 8
imp 7118 86
all 7119
imp 7120 86
imp 7121 6964
imp 7116 7122
* 258 9
spec 7098 7124 7099
spec 7123 268 7125
= 6967 7124
= 6945 0
imp 7128 6964
spec 102 6967 529
spec 7129 7124 7130
= 0 7102
mulS 258 8
law 7133
refl 7124
law 7135
subst 7132 7124 6967 7134 7136
mp 7127 7131 7137
mp 7111 7126 7138
= 6320 260
imp 7140 86
all 7141
imp 7142 86
= 6347 6346
imp 7144 86
all 7145
imp 7146 86
* 6346 8
= 7117 7148
imp 7149 86
all 7150
imp 7151 86
imp 2140 7152
imp 7147 7153
= 6766 6765
imp 7155 86
all 7156
imp 7157 86
* 6765 20
+ 7159 0
* 6765 8
= 7160 7161
imp 7162 86
all 7163
imp 7164 86
imp 100 7165
imp 7158 7166
all 7167
+ 7040 0
= 7169 104
imp 7170 86
all 7171
imp 7172 86
* 7040 20
+ 7174 0
= 7175 140
imp 7176 86
all 7177
imp 7178 86
imp 100 7179
imp 7173 7180
all 7181
all 7182
spec 149 258 529
spec 7183 258 7184
spec 7168 9 7185
spec 7154 0 7186
spec 89 258 529
mp 7143 7187 7188
mp 169 7189 529
mp 7107 7139 7190
mp 7074 7101 7191
= 269 269
spec 7068 20 529
refl 269
law 7195
mp 7193 7194 7196
intro 7197
mp 7070 7192 7198
mp 6950 7065 7199
mp 6904 6944 7200
= 269 266
= 6895 0
imp 7203 6919
spec 102 269 529
spec 7204 266 7205
= 0 6886
refl 266
law 7208
subst 7207 266 227 529 7209
subst 7203 227 266 7210 529
mp 7202 7206 7211
mp 6900 7201 7212
mp 6892 6893 7213
intro 7214
imp 187 86
spec 204 0 529
spec 203 8 7217
mp 7216 7218 529
mp 169 7215 7219
intro 7220
dne 7221
intro 7222
intro 7223
intro 7224
gen 7225
gen 7226
gen 7227
gen 7228
gen 7229
gen 7230
mp 279 6884 7231
intro 7232
spec 181 0 529
imp 255 6501
spec 172 1 529
spec 7235 0 7236
mp 255 7237 529
subst 361 0 1 529 6572
mp 1847 7238 7239
intro 7240
mp 175 7234 7241
intro 7242
gen 7243
mp 257 7233 7244
intro 7245
mp 169 529 7219
intro 7247
dne 7248
intro 7249
gen 7250
gen 7251
mp 251 7246 7252
intro 7253
+ 6390 227
+ 6362 119
+ 7255 7256
= 7257 0
* 228 0
+ 7259 230
+ 2573 226
* 7261 8
+ 7262 2482
= 7263 0
+ 73 230
+ 140 2482
+ 140 0
= 7266 7267
refl 7265
law 7269
subst 7268 230 8 529 7270
+ 67 2482
= 7263 7272
refl 7260
law 7274
subst 7273 228 20 529 7275
subst 7264 7265 237 7271 7276
* 0 226
+ 7278 5319
+ 6861 7279
= 0 7263
+ 6861 7278
+ 7282 5319
* 8 226
* 8 2573
+ 7284 7285
+ 7286 0
+ 7285 0
+ 7284 7288
= 7287 7289
* 20 2573
+ 7291 8
+ 7292 0
+ 7291 11
= 7293 7294
all 7295
spec 26 6861 529
spec 7296 7278 7297
spec 7290 5319 7298
+ 7282 230
+ 7286 2482
= 7301 7287
= 5526 6791
spec 18 119 529
spec 7303 104 7304
refl 7300
law 7306
subst 7302 230 5319 7305 7307
+ 0 2482
= 7263 7309
= 7262 0
+ 227 226
* 7312 0
+ 226 2573
* 7314 8
= 7315 0
+ 234 232
+ 6362 6390
= 7318 0
+ 6861 232
+ 7284 6390
+ 7284 0
= 7321 7322
* 2573 0
* 0 2573
= 7324 7325
spec 69 226 529
spec 7326 0 7327
refl 7320
law 7329
subst 7323 232 7278 7328 7330
+ 0 6390
= 7318 7332
= 232 7278
spec 69 227 529
spec 7334 0 7335
refl 7317
law 7337
subst 7333 234 6861 7336 7338
subst 7319 7320 7282 7331 7339
* 7314 0
+ 232 7324
= 7341 7342
+ 2573 8
* 7344 0
+ 7324 62
= 7345 7346
all 7347
spec 83 227 529
spec 7348 226 7349
spec 7343 0 7350
subst 7316 7317 7282 7340 7351
= 7262 67
+ 2573 0
+ 0 2573
= 7354 7355
spec 18 226 529
spec 7356 227 7357
refl 7259
law 7359
subst 7353 228 7312 7358 7360
subst 7311 7313 7282 7352 7361
subst 7310 7259 7282 7362 7275
subst 7264 7300 7283 7308 7363
subst 7264 7283 7280 7299 7364
subst 7281 7260 7280 7365 7275
+ 7278 119
+ 6861 104
+ 7367 7368
+ 7285 227
+ 7284 119
+ 7370 7371
= 7372 0
+ 6861 5319
+ 7278 7374
+ 7285 7322
= 7376 7289
* 20 6375
+ 7378 11
+ 7378 0
+ 8 7380
= 7379 7381
all 7382
spec 37 7278 529
spec 7383 6861 7384
spec 7377 5319 7385
+ 119 7368
+ 7278 7387
+ 227 7371
+ 7285 7389
= 7390 7288
= 7389 0
+ 6861 230
+ 7284 2482
= 7394 7322
refl 7393
law 7396
subst 7395 230 5319 7305 7397
+ 227 7322
+ 7284 5526
= 7399 7400
+ 226 11
+ 8 6655
= 7402 7403
all 7404
spec 37 119 529
spec 7405 6861 7406
spec 7401 104 7407
subst 7392 7393 7374 7398 7408
refl 7388
law 7410
subst 7391 7387 7374 7409 7411
+ 7370 0
+ 7285 5526
= 7413 7414
+ 7378 8
+ 7416 0
= 7417 7379
all 7418
spec 26 7278 529
spec 7419 119 7420
spec 7415 7368 7421
subst 7373 7388 7375 7412 7422
subst 7373 7375 7280 7386 7423
+ 7367 235
+ 7370 7256
= 7426 7413
= 7256 6788
refl 235
law 7429
subst 7428 234 6861 7336 7430
refl 7425
law 7432
subst 7427 235 7368 7431 7433
+ 0 7256
= 7257 7435
= 7255 6791
refl 233
law 7438
subst 7437 232 7278 7328 7439
refl 236
law 7441
subst 7436 233 7367 7440 7442
subst 7258 7425 7369 7434 7443
subst 7258 7369 7280 7424 7444
subst 7258 7280 7260 7366 7445
subst 7258 7260 237 7277 7446
intro 7447
intro 7448
gen 7449
gen 7450
gen 7451
gen 7452
gen 7453
gen 7454
gen 7455
mp 247 7254 7456
intro 7457
+ 625 8
= 0 7459
= 7459 0
spec 6 0 529
= 7459 16
refl 220
law 7464
subst 7463 219 1 1061 7465
subst 7461 5 0 7462 7466
subst 7460 220 0 7467 7465
subst 207 0 220 7468 529
intro 7469
gen 7470
gen 7471
gen 7472
mp 225 7458 7473
intro 7474
+ 0 54
spec 18 0 529
spec 17 54 7477
+ 8 54
= 0 7479
= 7479 0
s 2
s 1308
= 7483 176
refl 7482
law 7485
subst 7484 2 0 1049 7486
addS 0 1
law 7488
subst 7481 7482 176 7487 7489
refl 7476
law 7491
subst 7480 7476 176 7490 7492
subst 852 7476 216 7478 7493
gen 7494
mp 218 7475 7495
intro 7496
= 5300 28
refl 5282
law 7499
subst 7498 20 0 529 7500
= 230 6163
refl 208
law 7503
subst 7502 104 8 529 7504
subst 836 5282 11 7501 7505
intro 7506
intro 7507
gen 7508
gen 7509
gen 7510
gen 7511
mp 215 7497 7512
intro 7513
imp 361 86
spec 193 0 529
spec 192 8 7516
imp 2447 4157
spec 189 8 529
spec 7518 0 7519
mp 183 7520 529
mp 187 7517 7521
imp 207 113
spec 102 8 529
spec 7523 0 7524
subst 361 0 8 529 6572
mp 96 7525 7526
mp 100 529 7527
intro 7528
mp 7515 7522 7529
intro 7530
gen 7531
gen 7532
mp 205 7514 7533
intro 7534
spec 2153 0 2154
spec 5697 8 7536
imp 302 2140
imp 113 7538
spec 193 8 529
spec 7539 0 7540
mp 100 7541 529
mp 170 7542 529
mp 169 7537 7543
mp 187 7544 529
mp 2127 2128 7545
intro 7546
dne 7547
intro 7548
intro 7549
gen 7550
gen 7551
mp 198 7535 7552
intro 7553
mp 175 7234 529
spec 1675 0 529
= 5258 0
= 0 125
refl 127
law 7559
subst 7558 127 20 529 7560
subst 337 20 127 7561 6147
= 5258 120
subst 5818 8 176 529 5908
+ 54 6163
+ 104 176
+ 119 9
= 0 7567
= 7567 0
+ 104 216
+ 119 853
= 7571 0
+ 54 105
+ 54 1658
= 7574 216
= 120 6788
spec 18 104 529
spec 7576 0 7577
refl 7573
law 7579
subst 7575 105 6163 7578 7580
+ 119 216
+ 54 120
= 7582 7583
+ 227 11
+ 8 5526
= 7585 7586
all 7587
spec 37 104 529
spec 7588 54 7589
spec 7584 0 7590
subst 7572 7573 7565 7581 7591
= 7567 120
refl 7566
law 7594
subst 7593 176 216 7494 7595
subst 7569 7570 7565 7592 7596
subst 7568 7566 7565 7597 7595
+ 808 0
+ 54 119
+ 7600 8
= 7601 0
+ 7600 0
= 7603 7583
+ 853 0
= 7605 2164
all 7606
spec 26 54 529
spec 7607 104 7608
spec 7604 0 7609
subst 7602 7573 7565 7581 7610
= 5258 16
= 258 0
+ 104 54
spec 7576 54 7577
+ 119 54
= 0 7616
= 7616 0
s 3019
+ 119 1
s 7620
= 7621 176
refl 7619
law 7623
subst 7622 3019 104 3021 7624
addS 104 1
law 7626
subst 7618 7619 280 7625 7627
refl 7614
law 7629
subst 7617 7614 280 7628 7630
subst 7613 7614 808 7615 7631
refl 281
law 7633
subst 7612 280 808 7632 7634
subst 7557 7599 7565 7611 7635
subst 7557 7565 7566 7598 7636
subst 7563 176 8 7564 7637
subst 7557 127 20 7562 7638
mp 5692 7556 7639
intro 7640
mp 1677 529 7641
intro 7642
gen 7643
mp 179 7555 7644
intro 7645
dne 7646
mp 5695 529 7647
intro 7648
= 104 105
= 0 3019
refl 1267
law 7652
subst 7651 1267 20 1269 7653
subst 7650 1 0 7239 7654
subst 1239 28 8 529 7655
mp 40 529 7656
intro 7657
dne 7658
mp 5695 529 7659
intro 7660
mp 175 7649 7661
intro 7662
dne 7663
mp 5695 529 7664
intro 7665
gen 7666
mp 99 529 7667
intro 7668
dne 7669
intro 7670
intro 7671
gen 7672
gen 7673
mp 194 7554 7674
intro 7675
= 11 151
imp 7677 86
all 7678
imp 7679 86
imp 248 7680
all 7681
imp 189 7682
all 7683
imp 94 86
= 11 1
imp 7686 86
all 7687
imp 7688 86
imp 7685 7689
all 7690
ind 189
spec 94 0 529
mp 94 529 7693
intro 7694
dne 7695
intro 7696
gen 7697
mp 7691 7692 7698
= 28 280
imp 7700 86
all 7701
imp 7702 86
= 11 258
imp 7704 86
all 7705
imp 7706 86
spec 158 0 529
spec 157 20 7708
imp 2452 6680
spec 7710 0 529
imp 2451 6638
spec 158 20 529
spec 7712 0 7713
mp 113 7714 529
subst 2150 176 8 7564 7715
mp 5695 529 7716
intro 7717
mp 2447 7711 7718
mp 4157 7709 7719
subst 7707 176 8 7564 7720
mp 7703 529 7721
intro 7722
gen 7723
mp 179 7555 7724
intro 7725
dne 7726
mp 7680 529 7727
intro 7728
= 11 280
imp 7730 86
all 7731
imp 7732 86
spec 94 9 529
subst 7733 1 0 7239 7734
mp 7680 529 7735
intro 7736
mp 175 7729 7737
intro 7738
dne 7739
intro 7740
gen 7741
intro 7742
gen 7743
mp 7684 7699 7744
mp 190 7676 7745
intro 7746
= 176 1
imp 7748 86
= 9 176
imp 7750 86
all 7751
imp 7752 86
imp 7749 7753
imp 181 7754
all 7755
imp 2056 86
= 1 176
imp 7758 86
all 7759
imp 7760 86
imp 7757 7761
ind 181
mp 2056 529 2062
intro 7764
dne 7765
intro 7766
mp 7762 7763 7767
= 176 176
spec 7751 0 529
mp 7769 7770 5734
intro 7771
intro 7772
intro 7773
gen 7774
mp 7756 7768 7775
mp 182 7747 7776
intro 7777
mp 169 7537 529
spec 102 0 529
spec 101 8 7780
subst 5818 8 0 529 5908
mp 361 7781 7782
mp 187 7779 7783
mp 2127 2128 7784
intro 7785
intro 7786
gen 7787
gen 7788
mp 173 7778 7789
intro 7790
nz 0
law 7792
= 5333 1308
+ 0 9
= 7795 2
= 9 1
imp 7796 7797
+ 0 151
= 7799 16
imp 7800 835
all 7801
spec 49 176 529
spec 7802 1 7803
spec 7798 8 7804
= 0 1267
refl 1308
law 7807
subst 7806 1308 8 1310 7808
subst 2159 8 1308 7809 529
= 0 2158
+ 1001 8
= 7812 0
= 2165 216
= 28 45
spec 18 8 529
spec 7815 0 7816
refl 2164
law 7818
subst 7814 11 16 7817 7819
+ 1001 0
= 7821 1490
spec 7607 8 7608
spec 7822 0 7823
subst 7813 2164 5439 7820 7824
= 2158 16
spec 7815 54 7816
+ 20 54
= 0 7828
= 7828 0
s 1267
= 7831 176
refl 7483
law 7833
subst 7832 1308 8 1310 7834
addS 8 1
law 7836
subst 7830 7483 9 7835 7837
refl 7479
law 7839
subst 7829 7479 9 7838 7840
subst 2388 7479 853 7827 7841
refl 10
law 7843
subst 7826 9 853 7842 7844
subst 2159 7605 5439 7825 7845
subst 7811 10 5439 7846 7844
+ 8 216
+ 20 853
= 7849 0
+ 20 216
= 7851 1490
+ 104 11
+ 8 105
= 7853 7854
all 7855
spec 37 8 529
spec 7856 54 7857
spec 7852 0 7858
subst 7850 2164 5439 7820 7859
= 5290 28
subst 7861 176 216 7494 5385
subst 5344 7848 5439 7860 7862
subst 5344 5439 10 7847 7863
subst 5344 10 1308 7810 7864
mp 7794 7805 7865
mp 7748 7793 7866
mp 86 529 7867
intro 7868
gen 7869
mp 162 529 7870
intro 7871
dne 7872
intro 7873
gen 7874
mp 165 7791 7875
intro 7876
spec 6669 0 529
= 5247 176
= 0 127
refl 28
law 7881
subst 7880 28 8 529 7882
subst 5818 8 28 7883 5908
= 5247 0
+ 54 45
= 0 449
+ 45 54
+ 8 104
+ 7889 54
= 7890 0
+ 0 1001
= 7848 2164
spec 37 0 529
spec 36 54 7894
spec 7893 20 7895
+ 0 7828
+ 8 7614
= 7898 11
spec 6164 54 6165
refl 7897
law 7901
subst 7899 7828 1001 7900 7902
+ 7889 0
= 7904 7854
spec 26 0 529
spec 25 20 7906
spec 7905 54 7907
subst 7891 7897 7892 7903 7908
subst 7891 7892 7886 7896 7909
s 45
= 0 7890
+ 45 1
s 7913
+ 7889 1
s 7915
= 7916 176
add0 45
law 7918
refl 7914
law 7920
subst 7917 7913 45 7919 7921
addS 45 1
law 7923
subst 7891 7914 7911 7922 7924
refl 7888
law 7926
subst 7912 7888 7911 7925 7927
= 449 176
spec 6164 0 6165
refl 597
law 7931
subst 7929 28 45 7930 7932
subst 1489 7911 7888 7928 7933
subst 1489 7888 7886 7910 7934
subst 7887 597 7886 7935 7932
+ 808 8
= 7937 0
= 1491 216
refl 1490
law 7940
subst 7939 28 45 7930 7941
= 7599 7573
spec 7607 20 7608
spec 7943 0 7944
subst 7938 1490 7886 7942 7945
= 5247 16
= 0 7614
= 7614 0
= 7619 176
refl 7831
law 7951
subst 7950 1267 20 1269 7952
addS 20 1
law 7954
subst 7949 7831 151 7953 7955
refl 7828
law 7957
subst 7948 7828 151 7956 7958
subst 2859 7828 1001 7900 7959
refl 152
law 7961
subst 7947 151 1001 7960 7962
subst 7885 7821 7886 7946 7963
subst 7885 7886 597 7936 7964
subst 7879 28 8 7884 7965
mp 153 7878 7966
intro 7967
mp 6671 529 7968
intro 7969
gen 7970
mp 99 529 7971
intro 7972
dne 7973
intro 7974
gen 7975
gen 7976
mp 159 7877 7977
intro 7978
* 227 104
+ 7980 0
= 7981 138
imp 7982 86
all 7983
imp 7984 86
* 226 119
+ 7986 0
= 7987 7980
imp 7988 86
all 7989
imp 7990 86
* 8 104
+ 7992 5805
+ 7980 7993
= 7994 138
spec 7989 7993 529
* 20 119
+ 7997 67
+ 7986 7998
= 7999 6832
= 0 2996
refl 1666
law 8002
subst 8001 1666 119 529 8003
subst 6801 119 1666 8004 6803
* 2996 8
+ 7997 8006
+ 7986 8007
* 2996 0
= 8008 8009
= 0 1658
refl 105
law 8012
subst 8011 105 20 529 8013
subst 337 20 105 8014 6147
= 8008 0
* 104 227
+ 7992 8017
+ 6861 8018
+ 67 8019
* 1666 105
* 2996 1658
= 0 8022
= 8022 0
+ 8 227
* 8025 6163
+ 20 226
+ 8 119
* 8027 8028
= 8029 0
+ 67 7992
+ 6861 8017
+ 8031 8032
* 8 20
+ 8034 7997
* 119 226
+ 7284 8036
+ 8035 8037
= 8038 0
+ 7992 8032
+ 67 8040
+ 7997 8037
+ 8034 8042
+ 8034 0
= 8043 8044
+ 7997 7322
+ 7997 0
+ 7284 8047
= 8046 8048
+ 8017 11
+ 8017 0
+ 8 8051
= 8050 8052
all 8053
spec 37 7992 529
spec 8054 6861 8055
spec 8049 8017 8056
refl 8041
law 8058
subst 8045 8040 8019 8057 8059
+ 8035 0
+ 8034 8047
= 8061 8062
* 20 104
+ 8064 8
+ 8065 0
+ 8064 11
= 8066 8067
all 8068
spec 26 67 529
spec 8069 7992 8070
spec 8063 8032 8071
subst 8039 8041 8020 8060 8072
* 8 6163
* 227 6163
+ 8074 8075
* 20 8028
* 226 8028
+ 8077 8078
= 8079 0
+ 8031 8075
+ 8035 8078
= 8082 8061
= 8078 0
+ 234 7980
+ 6362 7986
= 8086 0
+ 6861 7980
+ 7284 7986
= 8089 7322
spec 7334 104 7335
refl 8088
law 8092
subst 8090 7980 8017 8091 8093
+ 0 7986
= 8086 8095
refl 8085
law 8097
subst 8096 234 6861 7336 8098
subst 8087 8088 8032 8094 8099
* 226 11
+ 6362 232
= 8101 8102
* 2573 11
+ 6390 7324
= 8104 8105
all 8106
spec 77 227 529
spec 8107 0 8108
spec 8103 104 8109
subst 8084 8085 8032 8100 8110
refl 8081
law 8112
subst 8083 8075 8032 8111 8113
+ 0 8078
= 8079 8115
= 8077 0
+ 62 7992
+ 72 7997
+ 0 7997
= 8119 8120
* 0 20
= 73 8122
spec 69 8 529
spec 8123 0 8124
refl 8118
law 8126
subst 8121 62 67 8125 8127
* 104 11
+ 140 324
= 8129 8130
all 8131
spec 77 8 529
spec 8132 0 8133
spec 75 104 8134
subst 8117 8118 8031 8128 8135
refl 8076
law 8137
subst 8116 8074 8031 8136 8138
subst 8080 8081 8033 8114 8139
* 8027 0
+ 73 232
= 8141 8142
* 127 0
+ 324 62
= 8144 8145
all 8146
spec 83 8 529
spec 8147 227 8148
spec 8143 6163 8149
subst 8030 8076 8033 8140 8150
subst 8030 8033 8020 8073 8151
* 8025 105
* 8027 1658
= 8154 8141
refl 8153
law 8156
subst 8155 105 6163 7578 8157
* 0 1658
= 8022 8159
+ 0 226
= 6655 8161
spec 18 227 529
spec 8162 8 8163
refl 8021
law 8165
subst 8160 1666 8025 8164 8166
subst 8024 8153 8026 8158 8167
subst 8024 8026 8020 8152 8168
subst 8023 8021 8020 8169 8166
+ 6861 7992
+ 67 8171
+ 8017 8172
+ 7284 7997
+ 8034 8174
+ 8036 8175
= 8176 0
+ 8017 8171
+ 67 8178
+ 8036 8174
+ 8034 8180
= 8181 8044
= 8180 0
+ 8017 7992
+ 6861 8184
+ 8036 7997
+ 7284 8186
= 8187 7322
+ 8036 0
+ 0 8036
= 8189 8190
spec 18 8017 529
spec 8191 7992 8192
refl 8185
law 8194
subst 8188 8184 8018 8193 8195
+ 8036 7322
+ 7284 8189
= 8197 8198
* 227 2573
+ 8200 11
+ 8200 0
+ 8 8202
= 8201 8203
all 8204
spec 37 8017 529
spec 8205 6861 8206
spec 8199 7992 8207
subst 8183 8185 8019 8196 8208
refl 8179
law 8210
subst 8182 8178 8019 8209 8211
+ 8036 8044
+ 8034 8189
= 8213 8214
spec 8205 67 8206
spec 8215 8171 8216
subst 8177 8179 8020 8212 8217
* 1666 0
+ 7992 8219
+ 8017 8220
+ 8036 8007
= 8222 8189
= 8007 0
+ 67 6861
+ 7992 8225
+ 8034 7284
+ 7997 8227
= 8228 0
+ 7992 6861
+ 67 8230
+ 7997 7284
+ 8034 8232
= 8233 8044
= 8047 8120
spec 18 7992 529
spec 8235 6861 8236
refl 8231
law 8238
subst 8234 8230 8171 8237 8239
+ 7997 8044
= 8241 8062
spec 8054 67 8055
spec 8242 6861 8243
subst 8229 8231 8172 8240 8244
= 8007 8047
= 8006 0
* 8025 0
* 8027 8
= 8249 0
+ 62 234
+ 72 6362
= 8252 0
+ 67 234
+ 8034 6362
= 8255 8044
refl 8254
law 8257
subst 8256 234 6861 7336 8258
+ 0 6362
= 8252 8260
refl 8251
law 8262
subst 8261 62 67 8125 8263
subst 8253 8254 8225 8259 8264
spec 8143 0 8149
subst 8250 8251 8225 8265 8266
= 8006 67
refl 8219
law 8269
subst 8268 1666 8025 8164 8270
subst 8247 8248 8225 8267 8271
refl 8220
law 8273
subst 8246 8219 8225 8272 8274
subst 8224 8226 8172 8245 8275
refl 8221
law 8277
subst 8223 8220 8172 8276 8278
+ 0 8007
= 8008 8280
+ 7980 8220
refl 8282
law 8283
subst 8281 7980 8017 8091 8284
subst 8016 8221 8173 8279 8285
subst 8016 8173 8020 8218 8286
subst 8016 8020 8021 8170 8287
subst 8010 105 20 8015 8288
subst 8000 1666 119 8005 8289
mp 7995 7996 8290
intro 8291
mp 7991 529 8292
intro 8293
gen 8294
mp 108 529 8295
intro 8296
dne 8297
mp 7985 529 8298
intro 8299
gen 8300
mp 123 529 8301
intro 8302
dne 8303
intro 8304
intro 8305
gen 8306
gen 8307
gen 8308
gen 8309
mp 150 7979 8310
intro 8311
= 4831 125
imp 8313 86
all 8314
imp 8315 86
= 4846 582
imp 8317 86
all 8318
imp 8319 86
+ 582 11
= 8321 125
spec 8318 11 529
+ 4845 21
= 8324 6163
+ 2996 0
= 8324 8326
= 8324 0
+ 104 227
+ 8 8329
+ 0 8330
+ 1666 105
+ 2996 1658
= 0 8333
= 8333 0
+ 8025 6163
+ 8027 8028
= 8337 0
+ 0 8329
+ 8 8339
spec 7856 0 7857
spec 35 8329 8341
+ 227 6163
+ 8 8343
+ 226 8028
+ 20 8345
= 8346 28
= 8345 0
+ 0 582
+ 8 4845
= 8350 11
spec 8162 104 8163
refl 8349
law 8353
subst 8351 582 8329 8352 8354
+ 2573 11
+ 8 7354
= 8356 8357
all 8358
spec 37 227 529
spec 8359 0 8360
spec 7404 104 8361
subst 8348 8349 8339 8355 8362
refl 8344
law 8364
subst 8347 8343 8339 8363 8365
+ 8027 0
+ 20 6655
= 8367 8368
= 4815 7853
all 8370
spec 26 8 529
spec 8371 227 8372
spec 8369 6163 8373
subst 8338 8344 8340 8366 8374
subst 8338 8340 8331 8342 8375
+ 8025 105
+ 8027 1658
= 8378 8367
refl 8377
law 8380
subst 8379 105 6163 7578 8381
+ 0 1658
= 8333 8383
refl 8332
law 8385
subst 8384 1666 8025 8164 8386
subst 8335 8377 8336 8382 8387
subst 8335 8336 8331 8376 8388
subst 8334 8332 8331 8389 8386
+ 8329 16
+ 119 226
+ 8392 5282
= 8393 0
+ 0 8025
+ 104 8395
+ 8 8027
+ 119 8397
= 8398 0
+ 104 8025
+ 0 8400
+ 119 8027
+ 8 8402
= 8403 11
+ 119 28
+ 20 120
= 8405 8406
spec 7588 8 7589
spec 8407 227 8408
refl 8401
law 8410
subst 8404 8400 8330 8409 8411
+ 119 11
+ 8 120
= 8413 8414
spec 7588 0 7589
spec 8415 8025 8416
subst 8399 8401 8331 8412 8417
+ 227 16
+ 104 8419
+ 226 5282
+ 119 8421
= 8422 120
= 8421 0
+ 0 1666
+ 8 2996
= 8426 11
refl 8425
law 8428
subst 8427 1666 8025 8164 8429
spec 7404 8 8361
subst 8424 8425 8395 8430 8431
refl 8420
law 8433
subst 8423 8419 8395 8432 8434
+ 8392 0
+ 119 6655
= 8436 8437
+ 1666 0
= 8439 7585
all 8440
spec 26 104 529
spec 8441 227 8442
spec 8438 16 8443
subst 8394 8420 8396 8435 8444
subst 8394 8396 8331 8418 8445
+ 8329 11
+ 8392 21
= 8448 8436
refl 8447
law 8450
subst 8449 11 16 7817 8451
+ 0 21
= 8324 8453
refl 8321
law 8455
subst 8454 582 8329 8352 8456
subst 8328 8447 8391 8452 8457
subst 8328 8391 8331 8446 8458
subst 8328 8331 8332 8390 8459
subst 8327 105 20 8015 8460
subst 8325 1666 119 8005 8461
mp 8322 8323 8462
intro 8463
mp 8320 529 8464
intro 8465
gen 8466
mp 108 529 8467
intro 8468
dne 8469
mp 8316 529 8470
intro 8471
gen 8472
mp 123 529 8473
intro 8474
dne 8475
intro 8476
intro 8477
gen 8478
gen 8479
gen 8480
gen 8481
mp 137 8312 8482
intro 8483
= 120 20
imp 8485 86
all 8486
imp 8487 86
= 8413 20
spec 5528 11 529
+ 227 21
= 8491 0
= 8491 16
= 0 1245
refl 1658
law 8495
subst 8494 1658 104 529 8496
refl 104
law 8498
subst 5885 104 1658 8497 8499
+ 0 8028
+ 1245 8
= 0 8502
= 8502 0
+ 8028 0
+ 20 227
+ 8506 8
= 8507 0
+ 8 6788
spec 35 119 8341
+ 20 1666
= 8511 28
spec 7303 0 7304
refl 8414
law 8514
subst 8512 120 6788 8513 8515
+ 8506 0
+ 20 5526
= 8517 8518
spec 8371 119 8372
spec 8519 0 8520
subst 8508 8414 8509 8516 8521
subst 8508 8509 8501 8510 8522
= 8502 16
spec 7303 8 7304
refl 4083
law 8526
subst 8524 1658 8028 8525 8527
subst 8504 8505 8501 8523 8528
subst 8503 4083 8501 8529 8527
+ 119 16
+ 227 5282
= 8532 0
+ 8 1245
= 8534 11
refl 8383
law 8536
subst 8535 1658 8028 8525 8537
spec 7405 0 7406
spec 7587 8 8539
subst 8533 8383 8501 8538 8540
= 8491 5526
refl 8413
law 8543
subst 8542 11 16 7817 8544
subst 8492 8531 8501 8541 8545
subst 8492 8501 4083 8530 8546
subst 8493 1658 104 8500 8547
subst 8492 105 20 8015 8548
mp 8489 8490 8549
intro 8550
mp 5530 529 8551
intro 8552
gen 8553
mp 108 529 8554
intro 8555
dne 8556
mp 8488 529 8557
intro 8558
gen 8559
mp 108 529 8560
intro 8561
dne 8562
intro 8563
intro 8564
gen 8565
gen 8566
gen 8567
mp 118 8484 8568
intro 8569
= 1308 0
spec 98 1 529
= 1267 0
subst 8573 8 0 529 1310
mp 8571 8572 8574
intro 8575
intro 8576
gen 8577
gen 8578
mp 103 8570 8579
intro 8580
spec 92 0 529
mp 6 8582 7462
intro 8583
gen 8584
mp 95 8581 8585
intro 8586
spec 87 1 529
mp 3 8588 1049
intro 8589
gen 8590
mp 90 8587 8591
intro 8592
* 208 8
= 8594 0
* 0 21
* 8 208
= 8597 0
+ 8122 67
+ 7992 8034
= 8600 0
+ 73 67
+ 140 8034
= 8603 7267
spec 69 0 529
spec 68 8 8605
refl 8602
law 8607
subst 8604 67 62 8606 8608
+ 0 8034
= 8600 8610
spec 68 20 8605
refl 8599
law 8613
subst 8611 8122 73 8612 8614
subst 8601 8602 80 8609 8615
* 8 105
+ 7992 62
= 8617 8618
spec 77 0 529
spec 76 20 8620
spec 8619 8 8621
subst 8598 8599 80 8616 8622
* 208 0
* 0 208
= 8624 8625
spec 69 21 529
spec 8626 0 8627
subst 8595 8596 80 8623 8628
gen 8629
gen 8630
gen 8631
mp 84 8593 8632
intro 8633
* 20 5333
* 20 176
+ 72 8636
= 8635 8637
imp 75 8638
all 8639
* 8 2
+ 62 6263
= 8641 8642
ind 75
* 20 1308
= 8645 0
= 72 0
+ 62 1
+ 72 1
+ 72 0
= 8649 8650
= 0 5912
refl 6263
law 8653
subst 8652 6263 1 6271 8654
refl 8648
law 8656
subst 8651 1 6263 8655 8657
= 0 8649
add0 62
law 8660
subst 8659 8648 62 8661 8657
subst 8647 8648 8642 8658 8662
= 8645 73
refl 8641
law 8665
subst 8664 2 0 1049 8666
subst 8646 62 8642 8663 8667
mp 8643 8644 8668
* 104 5290
= 8670 0
* 20 12
* 104 2103
= 8673 0
+ 71 20
* 104 21
+ 8676 104
= 8677 0
+ 74 20
* 104 20
+ 8680 140
+ 8681 104
= 8682 0
+ 73 20
+ 72 8684
+ 140 104
+ 8680 8686
+ 8680 0
= 8687 8688
* 104 9
= 0 8690
mulS 20 0
law 8692
refl 8636
law 8694
subst 8691 8636 8684 8693 8695
refl 8685
law 8697
subst 8689 8684 8636 8696 8698
+ 8681 0
+ 8680 7267
= 8700 8701
+ 286 8
+ 8703 0
+ 286 11
= 8704 8705
all 8706
spec 26 72 529
spec 8707 73 8708
spec 8702 20 8709
subst 8683 8685 8637 8699 8710
= 8677 6163
refl 8675
law 8713
subst 8712 71 74 529 8714
subst 8678 8679 8637 8711 8715
mulS 20 11
law 8717
subst 8674 8675 8637 8716 8718
= 8670 324
addS 8 0
law 8721
refl 8635
law 8723
subst 8720 5333 12 8722 8724
subst 8671 8672 8637 8719 8725
intro 8726
gen 8727
mp 8640 8669 8728
gen 8729
gen 8730
mp 78 8634 8731
intro 8732
* 8 176
* 176 8
= 8734 8735
imp 68 8736
all 8737
* 0 1
= 8739 51
ind 68
= 6263 0
= 0 613
refl 51
law 8744
subst 8743 51 1 1291 8745
mul0 0
law 8747
subst 8742 1 51 8746 8748
mp 8740 8741 8749
* 20 9
= 8751 0
+ 62 8
+ 72 20
= 8754 0
+ 67 8
* 9 20
= 0 8757
spec 65 0 529
spec 64 8 8759
refl 8735
law 8761
subst 8758 8735 8756 8760 8762
= 8754 45
refl 8753
law 8765
subst 8764 62 67 529 8766
subst 8755 8756 8735 8763 8767
mulS 8 0
law 8769
subst 8752 8753 8735 8768 8770
intro 8771
gen 8772
mp 8738 8750 8773
gen 8774
mp 70 8733 8775
intro 8776
* 9 176
+ 8734 176
= 8778 8779
imp 64 8780
all 8781
* 176 1
+ 8739 1
= 8783 8784
ind 64
* 9 1
= 8787 0
= 0 6264
add0 8739
law 8790
refl 8784
law 8792
subst 8789 8784 8739 8791 8793
= 0 6263
refl 8739
law 8796
subst 8795 8739 1 8748 8797
subst 1847 8739 8784 8794 8798
mul0 176
law 8800
subst 8788 1 8784 8799 8801
mp 8785 8786 8802
* 151 9
= 8804 0
+ 61 9
+ 6688 151
= 8807 0
+ 63 9
+ 72 8
+ 8810 151
= 8811 0
+ 63 8
s 8813
+ 8810 20
s 8815
= 8816 0
+ 8753 0
s 8818
+ 8754 8
s 8820
= 8821 0
+ 8753 176
+ 8754 9
= 8824 7795
= 0 8751
refl 8734
law 8827
subst 8826 8734 8753 8770 8828
refl 8823
law 8830
subst 8825 8753 8734 8829 8831
= 0 8824
addS 8753 0
law 8834
subst 8833 8823 8819 8835 8831
subst 8822 8823 8779 8832 8836
= 8816 176
+ 8810 0
+ 8650 8
= 8839 8840
+ 8680 8
+ 8842 0
+ 8688 8
= 8843 8844
all 8845
spec 32 62 529
spec 8846 0 8847
spec 8841 8 8848
refl 8814
law 8850
subst 8838 8813 8818 8849 8851
subst 8817 8819 8779 8837 8852
addS 63 8
law 8854
subst 8812 8814 8779 8853 8855
= 8807 7799
refl 8806
law 8858
subst 8857 61 63 529 8859
subst 8808 8809 8779 8856 8860
mulS 9 0
law 8862
subst 8805 8806 8779 8861 8863
intro 8864
gen 8865
mp 8782 8803 8866
gen 8867
mp 66 8777 8868
intro 8869
* 54 176
= 8871 176
imp 59 8872
all 8873
* 54 1
= 8875 1
ind 59
mul0 54
law 8878
mp 8876 8877 8879
* 54 9
= 8881 0
= 2160 0
s 792
s 2169
= 8885 0
s 58
s 606
= 8888 176
refl 8887
law 8890
subst 8889 58 0 529 8891
= 8885 176
add0 58
law 8894
refl 8884
law 8896
subst 8893 792 58 8895 8897
subst 8886 8887 176 8892 8898
addS 58 1
law 8900
subst 8883 8884 176 8899 8901
mulS 54 0
law 8903
subst 8882 794 176 8902 8904
intro 8905
gen 8906
mp 8874 8880 8907
mp 60 8870 8908
intro 8909
= 6015 0
+ 8739 0
+ 6263 8
= 8913 0
= 8913 16
refl 8912
law 8916
subst 8915 8739 1 8748 8917
subst 8914 5 0 7462 8918
mulS 0 1
law 8920
subst 8911 8912 0 8919 8921
gen 8922
mp 57 8910 8923
intro 8924
* 1 176
= 8926 1
imp 52 8927
all 8928
* 1 1
= 8930 1
ind 52
mul0 1
law 8933
mp 8931 8932 8934
* 1 9
= 8936 0
= 2232 0
add0 51
law 8939
subst 8938 51 1 529 8940
mulS 1 0
law 8942
subst 8937 962 1 8941 8943
intro 8944
gen 8945
mp 8929 8935 8946
mp 53 8925 8947
intro 8948
= 105 28
imp 8950 6306
= 120 11
imp 8952 1238
all 8953
spec 43 20 529
spec 8954 8 8955
spec 8951 0 8956
= 7889 0
spec 17 8 7477
subst 8958 16 11 8959 529
subst 1549 45 11 8960 7930
mp 39 8957 8961
intro 8962
gen 8963
gen 8964
gen 8965
mp 50 8949 8966
intro 8967
+ 20 176
= 8969 5333
imp 8970 40
imp 41 8971
all 8972
= 1308 2
imp 8974 96
ind 41
subst 8573 2 0 1049 529
subst 207 1308 0 8977 7809
intro 8978
mp 8975 8976 8979
= 597 12
inj 28 11
law 8982
+ 104 9
= 8984 0
subst 8985 5333 12 8722 529
= 0 8984
addS 20 0
law 8988
refl 8969
law 8990
subst 8987 8969 597 8989 8991
subst 1489 8969 12 8986 8992
mp 8981 8983 8993
mp 39 529 8994
intro 8995
intro 8996
gen 8997
mp 8973 8980 8998
gen 8999
gen 9000
mp 44 8968 9001
intro 9002
+ 104 21
= 9004 0
+ 5282 0
+ 5300 0
+ 20 105
= 9007 9008
spec 8371 20 8372
spec 9009 0 9010
= 4496 16
refl 22
law 9013
subst 9012 21 5282 6166 9014
subst 4733 9006 34 9011 9015
= 0 4496
+ 104 28
= 530 9018
= 4083 8413
all 9020
spec 26 20 529
spec 9021 8 9022
spec 9019 0 9023
subst 9017 22 23 9024 9014
subst 9005 22 34 9016 9025
gen 9026
gen 9027
gen 9028
mp 38 9003 9029
intro 9030
+ 20 16
= 0 4165
spec 9021 0 9022
spec 8370 8 9034
refl 29
law 9036
subst 9033 29 9032 9035 9037
= 9004 105
refl 23
law 9040
subst 9039 11 16 7817 9041
subst 9005 9032 29 9038 9042
subst 4733 23 29 9043 9024
gen 9044
gen 9045
gen 9046
mp 33 9031 9047
intro 9048
+ 20 5333
= 4216 9050
imp 24 9051
all 9052
+ 11 1
+ 8 2
= 9054 9055
ind 24
+ 21 1
= 9058 0
= 0 1308
refl 2
law 9061
subst 9060 2 0 1049 9062
refl 11
law 9064
subst 475 0 2 9063 9065
add0 11
law 9067
subst 9059 11 9055 9066 9068
mp 9056 9057 9069
s 23
s 9004
= 9072 0
+ 20 12
+ 104 2103
= 9075 105
subst 5343 5333 12 8722 5385
refl 9074
law 9078
subst 9076 12 5333 9077 9079
= 0 9075
addS 20 11
law 9082
subst 9081 9074 9071 9083 9079
subst 9073 9074 9050 9080 9084
= 4497 176
refl 4548
law 9087
subst 9086 22 23 529 9088
subst 4728 9071 9050 9085 9089
addS 21 0
law 9091
subst 4227 4548 9050 9090 9092
intro 9093
gen 9094
mp 9053 9070 9095
gen 9096
gen 9097
mp 27 9049 9098
intro 9099
+ 176 8
= 5333 9101
imp 17 9102
all 9103
= 2 5
ind 17
= 0 1302
refl 5
law 9108
subst 9107 5 0 7462 9109
subst 8571 0 5 9110 1049
mp 9105 9106 9111
+ 9 20
= 0 9113
spec 14 0 529
spec 13 8 9115
refl 9101
law 9117
subst 9114 9101 5334 9116 9118
= 2103 176
subst 9120 11 16 529 2332
subst 2163 5334 9101 9119 9121
subst 5344 12 9101 9122 8722
intro 9123
gen 9124
mp 9104 9112 9125
gen 9126
mp 19 9100 9127
intro 9128
+ 9 176
= 9130 5604
imp 13 9131
all 9132
= 5702 7482
ind 13
subst 7750 0 2 9063 5734
add0 176
law 9137
subst 5706 176 7482 9136 9138
mp 9134 9135 9139
+ 151 9
= 9141 0
s 12
s 2103
= 9144 176
refl 9143
law 9146
subst 9145 12 5333 9077 9147
= 4889 176
refl 4939
law 9150
subst 9149 10 12 529 9151
subst 5187 9143 5604 9148 9152
addS 9 0
law 9154
subst 9142 4939 5604 9153 9155
intro 9156
gen 9157
mp 9133 9140 9158
gen 9159
mp 15 9129 9160
intro 9161
+ 1 176
= 9163 176
imp 6 9164
all 9165
ind 6
mp 912 9167 1055
+ 1 9
= 9169 0
s 5
s 1302
= 9172 176
refl 9171
law 9174
subst 9173 5 0 529 9175
addS 1 0
law 9177
subst 9170 9171 176 9176 9178
intro 9179
gen 9180
mp 9166 9168 9181
mp 7 9162 9182
intro 9183
gen 1049
mp 4 9184 9185"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 + n2)) + n3) = (n0 + n1)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((n0 + n2) = (n0 + n1)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) = n2) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = (n0 + n2)) → (n1 = n2))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (n1 = n0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False)))) → ((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ n0)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (n1 = 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = (n0 + n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ (n0 + n2)) + n3) = (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((n0 + n2) = (n0 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) = n2) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + n1))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = (n0 + n2)) → (n1 = n2))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, ((n1 + n2) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) → ((∃ n2 : Nat, ((n0 + n2) = n1)) → (n1 = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ n0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = n1))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = n0))))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (n1 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = (n0 + n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = (n0 + n1)))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = 0))))) → (n1 = 0)))))))) :=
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
